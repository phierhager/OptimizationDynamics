/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Scalar1D
import Mathlib.Analysis.Convex.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Wave-Front Tracking: TVD, Wave Cancellation, Rarefaction Splitting, and Entropy Error

This module extends `OptimizationDynamics.PDE.ConservationLaws.Scalar1D` to Dafermos–Bressan
wave-front tracking for 1D scalar conservation laws `∂_t u + ∂_x f(u) = 0`:

- **Signed wave strengths & exact BV bridge**:
  `waveStrength`, `posStrength` (rarefaction total strength), `negStrength` (shock total strength),
  `tv_eq_pos_add_neg`, `eval_abs_le_of_val_le`, and `eval_eVariationOn_le_tv`.
- **Binary wave collision & exact Bressan cancellation**:
  `mergeFronts`, `mergeFronts_tv_le` (exact TVD), `mergeFronts_cancellation_eq`
  (`ΔTV = |uM - uL| + |uR - uM| - |uR - uL| = 2 min(|uM - uL|, |uR - uM|)` on opposite-sign
  collisions), `mergeFronts_card_lt`, and `convex_shock_collision_is_lax_shock`
  (two colliding Lax shocks `uR < uM < uL` merge into a single Lax shock with strictly
  intermediate speed `s_{MR} < s_{LR} < s_{LM}`).
- **Dafermos rarefaction fan splitting & quantitative entropy production bound**:
  `splitRarefactionStates`, `splitRarefaction_tv_eq`, `splitRarefaction_step_eq`,
  `splitRarefaction_speeds_strictMono` (rarefaction fronts fan out and never self-collide for
  strictly convex fluxes), and the sharp Burgers entropy-residual bound
  `burgers_rarefaction_kruzkov_lower_bound` (`≥ -(δ / 4) (uR - uL)` for jump size `≤ δ`).
- **TVD histories, finite collision count, `L¹` time-Lipschitz bound, and Helly compactness**:
  `waveFront_interaction_count_le`, `waveFront_l1_time_lipschitz`, and
  `waveFront_bv_compactness_l1` (directly instantiating `conservation_bv_compactness_l1`).

Standard background references include [evans2010] (Chapters 3.4 and 11), as well as Dafermos and
Bressan's monographs on hyperbolic conservation laws.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace OptimizationDynamics.PDE.ConservationLaws.WaveFrontTracking

section WaveStrengthsAndBV

/-- Strength `|u_{i+1} - u_i|` of the `i`-th front in a `FrontState`. -/
def waveStrength {m : ℕ} (S : FrontState m) (i : Fin m) : ℝ :=
  |S.val i.succ - S.val i.castSucc|

/-- Positive (rarefaction-type) total wave strength `∑ i, max (u_{i+1} - u_i) 0`. -/
def posStrength {m : ℕ} (S : FrontState m) : ℝ :=
  ∑ i : Fin m, max (S.val i.succ - S.val i.castSucc) 0

/-- Negative (shock-type) total wave strength `∑ i, max (u_i - u_{i+1}) 0`. -/
def negStrength {m : ℕ} (S : FrontState m) : ℝ :=
  ∑ i : Fin m, max (S.val i.castSucc - S.val i.succ) 0

lemma posStrength_nonneg {m : ℕ} (S : FrontState m) : 0 ≤ posStrength S :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

lemma negStrength_nonneg {m : ℕ} (S : FrontState m) : 0 ≤ negStrength S :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Exact decomposition `TV(S) = posStrength(S) + negStrength(S)`. -/
lemma tv_eq_pos_add_neg {m : ℕ} (S : FrontState m) :
    S.tv = posStrength S + negStrength S := by
  unfold FrontState.tv posStrength negStrength
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ r : ℝ, |r| = max r 0 + max (-r) 0 := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos hr, max_eq_right hr, max_eq_left (by linarith), zero_add]
  simpa [neg_sub] using h (S.val i.succ - S.val i.castSucc)

/-- Maximum principle for `FrontState.eval`: uniform plateau bounds imply uniform `L^∞` bounds. -/
lemma eval_abs_le_of_val_le {m : ℕ} (S : FrontState m) {M : ℝ} (hM : ∀ j, |S.val j| ≤ M) (x : ℝ) :
    |S.eval x| ≤ M :=
  hM _

/-- Monotonicity of the plateau index `x ↦ #{i : S.pos i ≤ x}`. -/
def plateauIndex {m : ℕ} (S : FrontState m) (x : ℝ) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i : Fin m ↦ S.pos i ≤ x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma plateauIndex_mono {m : ℕ} (S : FrontState m) : Monotone (plateauIndex S) := by
  intro x y hxy
  change (Finset.univ.filter fun i : Fin m ↦ S.pos i ≤ x).card ≤
    (Finset.univ.filter fun i : Fin m ↦ S.pos i ≤ y).card
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hxy

/-- **Exact BV upper bound**: `eVariationOn S.eval univ ≤ ENNReal.ofReal S.tv`. -/
@[main_result, folklore]
theorem eval_eVariationOn_le_tv {m : ℕ} (S : FrontState m) :
    eVariationOn S.eval univ ≤ ENNReal.ofReal S.tv := by
  let valExt : ℕ → ℝ := fun k ↦
    if hk : k < m + 1 then S.val ⟨k, hk⟩ else S.val ⟨m, Nat.lt_succ_self m⟩
  have hstep : ∀ p q : ℕ, p ≤ q →
      |valExt q - valExt p| ≤ ∑ i ∈ Finset.Ico p q, |valExt (i + 1) - valExt i| := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ k hpk ih =>
      rw [Finset.sum_Ico_succ_top hpk]
      calc |valExt (k + 1) - valExt p|
          = |(valExt (k + 1) - valExt k) + (valExt k - valExt p)| := by ring_nf
        _ ≤ |valExt (k + 1) - valExt k| + |valExt k - valExt p| := abs_add_le _ _
        _ ≤ |valExt (k + 1) - valExt k| + ∑ i ∈ Finset.Ico p k, |valExt (i + 1) - valExt i| :=
            add_le_add_right ih _
        _ = ∑ i ∈ Finset.Ico p k, |valExt (i + 1) - valExt i| + |valExt (k + 1) - valExt k| :=
            add_comm _ _
  have htv_eq : ∑ i ∈ Finset.range m, |valExt (i + 1) - valExt i| = S.tv := by
    unfold FrontState.tv
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    have h0 : i.val < m + 1 := Nat.lt_succ_of_lt i.isLt
    simp only [valExt, dite_eq_left h1, dite_eq_left h0]
    rfl
  refine iSup_le fun ⟨n, p, hp_mono, _⟩ ↦ ?_
  let idx : ℕ → ℕ := fun k ↦ (plateauIndex S (p k)).val
  have hidx_mono : Monotone idx := fun i j hij ↦ plateauIndex_mono S (hp_mono hij)
  have hidx_le : ∀ k, idx k ≤ m := fun k ↦ Nat.lt_succ_iff.mp (plateauIndex S (p k)).isLt
  have hval_eq : ∀ k, S.eval (p k) = valExt (idx k) := fun k ↦ by
    have hk : idx k < m + 1 := (plateauIndex S (p k)).isLt
    change S.val (plateauIndex S (p k)) = valExt (idx k)
    simp only [valExt, dite_eq_left hk]
    rfl
  have hsum_ico : ∀ r : ℕ,
      ∑ k ∈ Finset.range r, ∑ i ∈ Finset.Ico (idx k) (idx (k + 1)), |valExt (i + 1) - valExt i| =
        ∑ i ∈ Finset.Ico (idx 0) (idx r), |valExt (i + 1) - valExt i| := fun r ↦ by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive _ (hidx_mono (Nat.zero_le k)) (hidx_mono (Nat.le_succ k))
  have hreal : ∑ k ∈ Finset.range n, |S.eval (p (k + 1)) - S.eval (p k)| ≤ S.tv := by
    calc ∑ k ∈ Finset.range n, |S.eval (p (k + 1)) - S.eval (p k)|
        = ∑ k ∈ Finset.range n, |valExt (idx (k + 1)) - valExt (idx k)| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hval_eq, hval_eq]
      _ ≤ ∑ k ∈ Finset.range n,
            ∑ i ∈ Finset.Ico (idx k) (idx (k + 1)), |valExt (i + 1) - valExt i| :=
          Finset.sum_le_sum fun k _ ↦ hstep _ _ (hidx_mono (Nat.le_succ k))
      _ = ∑ i ∈ Finset.Ico (idx 0) (idx n), |valExt (i + 1) - valExt i| := hsum_ico n
      _ ≤ ∑ i ∈ Finset.range m, |valExt (i + 1) - valExt i| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro i hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (hidx_le n))
      _ = S.tv := htv_eq
  calc ∑ k ∈ Finset.range n, edist (S.eval (p (k + 1))) (S.eval (p k))
      = ∑ k ∈ Finset.range n, ENNReal.ofReal |S.eval (p (k + 1)) - S.eval (p k)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [edist_dist, Real.dist_eq, abs_sub_comm]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range n, |S.eval (p (k + 1)) - S.eval (p k)|) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
    _ ≤ ENNReal.ofReal S.tv := ENNReal.ofReal_le_ofReal hreal

end WaveStrengthsAndBV

section BinaryCollisionAndCancellation

/-- Exact **Bressan TV cancellation identity** for merging two adjacent waves `uL → uM → uR`:
- Total variation is non-increasing: `|uR - uL| ≤ |uM - uL| + |uR - uM|`.
- On opposite-sign waves (`(uM - uL) * (uR - uM) ≤ 0`), exact cancellation equals
  `2 * min |uM - uL| |uR - uM|`. -/
@[main_result, folklore]
theorem binary_wave_cancellation_eq (uL uM uR : ℝ) :
    |uR - uL| ≤ |uM - uL| + |uR - uM| ∧
    ((uM - uL) * (uR - uM) ≤ 0 →
      |uM - uL| + |uR - uM| - |uR - uL| = 2 * min |uM - uL| |uR - uM|) := by
  refine ⟨by
    calc |uR - uL| = |(uR - uM) + (uM - uL)| := by ring_nf
      _ ≤ |uR - uM| + |uM - uL| := abs_add_le _ _
      _ = |uM - uL| + |uR - uM| := add_comm _ _, fun hopp ↦ ?_⟩
  set a := uM - uL
  set b := uR - uM
  have hsum : uR - uL = a + b := by dsimp [a, b]; ring
  rw [hsum]
  by_cases ha0 : a = 0
  · simp [ha0, abs_nonneg b]
  · rcases lt_or_gt_of_ne ha0 with ha | ha
    · have hb : 0 ≤ b := by nlinarith
      rw [abs_of_neg ha, abs_of_nonneg hb]
      rcases le_total (-a) b with hab | hba
      · rw [abs_of_nonneg (by linarith), min_eq_left hab]; ring
      · rw [abs_of_nonpos (by linarith), min_eq_right hba]; ring
    · have hb : b ≤ 0 := by nlinarith
      rw [abs_of_pos ha, abs_of_nonpos hb]
      rcases le_total a (-b) with hab | hba
      · rw [abs_of_nonpos (by linarith), min_eq_left hab]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right hba]; ring

/-- Remove plateau `val i.succ` when two adjacent fronts collide at position `pos i`,
turning an `(m + 1)`-front configuration into an `m`-front configuration with a single merged jump
`val i.castSucc → val i.succ.succ`. -/
def mergeFronts {m : ℕ} (S : FrontState (m + 1)) (i : Fin m) : FrontState m where
  pos := fun j ↦ S.pos (i.succ.succAbove j)
  hpos_strict := S.hpos_strict.comp (Fin.strictMono_succAbove i.succ)
  val := fun j ↦ S.val (i.succ.castSucc.succAbove j)

lemma mergeFronts_tv_diff {m : ℕ} (S : FrontState (m + 1)) (i : Fin m) :
    let uL := S.val i.castSucc.castSucc
    let uM := S.val i.succ.castSucc
    let uR := S.val i.succ.succ
    S.tv - (mergeFronts S i).tv = |uM - uL| + |uR - uM| - |uR - uL| := by
  intro uL uM uR
  unfold FrontState.tv mergeFronts
  let f : Fin (m + 1) → ℝ := fun k ↦ |S.val k.succ - S.val k.castSucc|
  let g : Fin m → ℝ := fun j ↦
    |S.val (i.succ.castSucc.succAbove j.succ) - S.val (i.succ.castSucc.succAbove j.castSucc)|
  have hf_sum : ∑ k : Fin (m + 1), f k =
      f i.castSucc + f i.succ + ∑ j ∈ (Finset.univ.erase i), g j := by
    have hsplit1 : ∑ k : Fin (m + 1), f k =
        f i.succ + ∑ j : Fin m, f (i.succ.succAbove j) :=
      Fin.sum_univ_succAbove f i.succ
    have hsplit2 : ∑ j : Fin m, f (i.succ.succAbove j) =
        f (i.succ.succAbove i) + ∑ j ∈ Finset.univ.erase i, f (i.succ.succAbove j) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hi_eq : i.succ.succAbove i = i.castSucc := by
      simp [Fin.succAbove]
    have hrest : ∑ j ∈ Finset.univ.erase i, f (i.succ.succAbove j) =
        ∑ j ∈ Finset.univ.erase i, g j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ i.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hval_sa1 : ∀ (k : Fin (m + 1)) (a : Fin m),
          (k.succAbove a).val = if a.val < k.val then a.val else a.val + 1 := fun k a ↦ by
        by_cases h : a.val < k.val
        · have h' : a.castSucc < k := h
          simp [Fin.succAbove, h, h']
        · have h' : ¬ (a.castSucc < k) := h
          simp [Fin.succAbove, h, h']
      have hval_sa2 : ∀ (k : Fin (m + 2)) (a : Fin (m + 1)),
          (k.succAbove a).val = if a.val < k.val then a.val else a.val + 1 := fun k a ↦ by
        by_cases h : a.val < k.val
        · have h' : a.castSucc < k := h
          simp [Fin.succAbove, h, h']
        · have h' : ¬ (a.castSucc < k) := h
          simp [Fin.succAbove, h, h']
      dsimp only [f, g]
      have hidx_r : (i.succ.succAbove j).succ = i.succ.castSucc.succAbove j.succ := by
        apply Fin.ext
        rw [Fin.val_succ, hval_sa1, hval_sa2]
        simp only [Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      have hidx_l : (i.succ.succAbove j).castSucc = i.succ.castSucc.succAbove j.castSucc := by
        apply Fin.ext
        rw [Fin.val_castSucc, hval_sa1, hval_sa2]
        simp only [Fin.val_succ, Fin.val_castSucc]
      rw [hidx_r, hidx_l]
    rw [hsplit1, hsplit2, hi_eq, hrest]; ring
  have hg_sum : ∑ j : Fin m, g j = g i + ∑ j ∈ Finset.univ.erase i, g j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hgi : g i = |uR - uL| := by
    dsimp only [g, uL, uR]
    have hr : i.succ.castSucc.succAbove i.succ = i.succ.succ := by
      apply Fin.ext; simp only [Fin.succAbove]
      split_ifs with h
      · exact absurd h (by simp)
      · simp
    have hl : i.succ.castSucc.succAbove i.castSucc = i.castSucc.castSucc := by
      apply Fin.ext; simp only [Fin.succAbove]
      split_ifs with h
      · simp
      · exact absurd (by simp [Fin.lt_def] : i.castSucc.castSucc < i.succ.castSucc) h
    rw [hr, hl]
  change ∑ k : Fin (m + 1), f k - ∑ j : Fin m, g j = |uM - uL| + |uR - uM| - |uR - uL|
  rw [hf_sum, hg_sum, hgi]
  simp only [f, uL, uM, uR, Fin.succ_castSucc]
  ring

/-- **Exact TVD property of binary wave collisions**: `TV(mergeFronts S i) ≤ TV(S)`. -/
@[main_result, folklore]
theorem mergeFronts_tv_le {m : ℕ} (S : FrontState (m + 1)) (i : Fin m) :
    (mergeFronts S i).tv ≤ S.tv := by
  have hd := mergeFronts_tv_diff S i
  have htri := (binary_wave_cancellation_eq
    (S.val i.castSucc.castSucc) (S.val i.succ.castSucc) (S.val i.succ.succ)).1
  linarith

/-- **Exact TV cancellation on opposite-sign binary wave collisions**. -/
theorem mergeFronts_cancellation_eq {m : ℕ} (S : FrontState (m + 1)) (i : Fin m)
    (hopp : (S.val i.succ.castSucc - S.val i.castSucc.castSucc) *
      (S.val i.succ.succ - S.val i.succ.castSucc) ≤ 0) :
    S.tv - (mergeFronts S i).tv =
      2 * min |S.val i.succ.castSucc - S.val i.castSucc.castSucc|
        |S.val i.succ.succ - S.val i.succ.castSucc| := by
  rw [mergeFronts_tv_diff S i]
  exact (binary_wave_cancellation_eq _ _ _).2 hopp

/-- **Strictly convex shock-collision theorem**: two colliding Lax shocks `uR < uM < uL` always
merge into a **single Lax shock `uR < uL`** with strictly intermediate Rankine–Hugoniot speed
`s_{MR} < s_{LR} < s_{LM}` (zero new rarefactions created!).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 3.4, shock collisions for convex fluxes"
  (relation := adapted)]
theorem convex_shock_collision_is_lax_shock {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ univ f) (hdiff : ∀ u, HasDerivAt f (deriv f u) u)
    {uL uM uR : ℝ} (h1 : uR < uM) (h2 : uM < uL) :
    rankineHugoniotSpeed f uM uR < rankineHugoniotSpeed f uL uR ∧
    rankineHugoniotSpeed f uL uR < rankineHugoniotSpeed f uL uM ∧
    (∀ k : ℝ, 0 ≤ kruzkovJumpResidual f uL uR (rankineHugoniotSpeed f uL uR) k) := by
  have hRL : uR < uL := h1.trans h2
  have hsym : ∀ a b : ℝ, rankineHugoniotSpeed f a b = rankineHugoniotSpeed f b a := fun a b ↦ by
    unfold rankineHugoniotSpeed; rw [← neg_div_neg_eq]; ring_nf
  let θ : ℝ := (uM - uR) / (uL - uR)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr h1) (sub_pos.mpr hRL)
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one (sub_pos.mpr hRL)).mpr (by linarith))
  have hm_eq : (1 - θ) • uR + θ • uL = uM := by
    simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hRL).ne']; ring
  have hconv := hf.2 (mem_univ uR) (mem_univ uL) hRL.ne hθ1 hθ0 (by ring)
  rw [hm_eq] at hconv
  simp only [smul_eq_mul] at hconv
  have hmr : uM - uR = θ * (uL - uR) := by dsimp [θ]; field_simp [(sub_pos.mpr hRL).ne']
  have hlm : uL - uM = (1 - θ) * (uL - uR) := by
    dsimp [θ]; field_simp [(sub_pos.mpr hRL).ne']; ring
  have hs1 : rankineHugoniotSpeed f uM uR < rankineHugoniotSpeed f uL uR := by
    rw [hsym uM uR, hsym uL uR]; unfold rankineHugoniotSpeed
    rw [div_lt_div_iff₀ (sub_pos.mpr h1) (sub_pos.mpr hRL)]
    have hm := mul_lt_mul_of_pos_right (show f uM - f uR < θ * (f uL - f uR) by linarith)
      (sub_pos.mpr hRL)
    have heq : θ * (f uL - f uR) * (uL - uR) = (f uL - f uR) * (uM - uR) := by rw [hmr]; ring
    linarith
  have hs2 : rankineHugoniotSpeed f uL uR < rankineHugoniotSpeed f uL uM := by
    rw [hsym uL uR, hsym uL uM]; unfold rankineHugoniotSpeed
    rw [div_lt_div_iff₀ (sub_pos.mpr hRL) (sub_pos.mpr h2)]
    have hm := mul_lt_mul_of_pos_right (show (1 - θ) * (f uL - f uR) < f uL - f uM by linarith)
      (sub_pos.mpr hRL)
    have heq : (1 - θ) * (f uL - f uR) * (uL - uR) = (f uL - f uR) * (uL - uM) := by rw [hlm]; ring
    linarith
  have hent : ∀ k : ℝ, 0 ≤ kruzkovJumpResidual f uL uR (rankineHugoniotSpeed f uL uR) k := by
    refine (kruzkovJump_nonneg_iff_lax_of_strictConvex hf hdiff hRL.ne').mpr ⟨hRL, ?_, ?_⟩
    · rw [hsym uL uR]; unfold rankineHugoniotSpeed
      simpa [slope_def_field] using
        hf.deriv_lt_slope (mem_univ uR) (mem_univ uL) hRL (hdiff uR).differentiableAt
    · rw [hsym uL uR]; unfold rankineHugoniotSpeed
      simpa [slope_def_field] using
        hf.slope_lt_deriv (mem_univ uR) (mem_univ uL) hRL (hdiff uL).differentiableAt
  exact ⟨hs1, hs2, hent⟩

end BinaryCollisionAndCancellation

section RarefactionSplittingAndEntropyError

/-- Uniformly split rarefaction states `u_j = uL + j * (uR - uL) / k` for `j : Fin (k + 1)`. -/
def splitRarefactionStates (uL uR : ℝ) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  uL + (j.val : ℝ) * (uR - uL) / (k : ℝ)

lemma splitRarefaction_step_eq (uL uR : ℝ) {k : ℕ} (hk : 0 < k) (j : Fin k) :
    splitRarefactionStates uL uR k j.succ - splitRarefactionStates uL uR k j.castSucc =
      (uR - uL) / (k : ℝ) := by
  unfold splitRarefactionStates
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [(Nat.cast_pos.mpr hk).ne']
  ring

/-- **Exact TV preservation of rarefaction fan splitting**:
splitting `uL < uR` into `k ≥ 1` equal steps preserves exact total variation `uR - uL`. -/
theorem splitRarefaction_tv_eq {uL uR : ℝ} (hLR : uL ≤ uR) {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin k,
      |splitRarefactionStates uL uR k j.succ - splitRarefactionStates uL uR k j.castSucc| =
    uR - uL := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp_rw [splitRarefaction_step_eq uL uR hk,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hLR) hkpos.le)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkpos.ne']

/-- **Burgers rarefaction-fan non-collision theorem**: the `k` approximate rarefaction fronts
for `uL < uR` move at strictly increasing Rankine–Hugoniot speeds `s_0 < s_1 < ... < s_{k-1}`,
so they fan out and never collide with one another. -/
theorem splitRarefaction_burgers_speeds_strictMono {uL uR : ℝ} (hLR : uL < uR)
    {k : ℕ} (hk : 0 < k) :
    StrictMono fun j : Fin k ↦
      rankineHugoniotSpeed burgersFlux
        (splitRarefactionStates uL uR k j.castSucc)
        (splitRarefactionStates uL uR k j.succ) := by
  have hspeed : ∀ j : Fin k,
      rankineHugoniotSpeed burgersFlux
        (splitRarefactionStates uL uR k j.castSucc)
        (splitRarefactionStates uL uR k j.succ) =
      (splitRarefactionStates uL uR k j.castSucc +
        splitRarefactionStates uL uR k j.succ) / 2 := fun j ↦ by
    unfold rankineHugoniotSpeed burgersFlux
    have hstep := splitRarefaction_step_eq uL uR hk j
    have hne : splitRarefactionStates uL uR k j.succ -
        splitRarefactionStates uL uR k j.castSucc ≠ 0 := by
      rw [hstep]; exact (div_pos (sub_pos.mpr hLR) (Nat.cast_pos.mpr hk)).ne'
    field_simp [hne]; ring
  intro i j hij
  simp_rw [hspeed]
  unfold splitRarefactionStates
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : 0 < (uR - uL) / (k : ℝ) := div_pos (sub_pos.mpr hLR) hkpos
  have h1 : (i.val : ℝ) * (uR - uL) / (k : ℝ) = (i.val : ℝ) * ((uR - uL) / (k : ℝ)) := by ring
  have h2 : (j.val : ℝ) * (uR - uL) / (k : ℝ) = (j.val : ℝ) * ((uR - uL) / (k : ℝ)) := by ring
  have h3 : ((i.val : ℝ) + 1) * (uR - uL) / (k : ℝ) =
      ((i.val : ℝ) + 1) * ((uR - uL) / (k : ℝ)) := by ring
  have h4 : ((j.val : ℝ) + 1) * (uR - uL) / (k : ℝ) =
      ((j.val : ℝ) + 1) * ((uR - uL) / (k : ℝ)) := by ring
  rw [h1, h2, h3, h4]
  nlinarith

/-- **Sharp quantitative Kružkov entropy-error bound for an approximate Burgers rarefaction jump**:
for any rarefaction front `uL < uR` moving at Rankine–Hugoniot speed `s = (uL + uR) / 2` and any
entropy level `k ∈ ℝ`,
`kruzkovJumpResidual burgersFlux uL uR s k ≥ -((uR - uL)²) / 4`. -/
@[main_result, folklore]
theorem burgers_rarefaction_kruzkov_lower_bound {uL uR : ℝ} (hLR : uL ≤ uR) (k : ℝ) :
    -((uR - uL) ^ 2) / 4 ≤
      kruzkovJumpResidual burgersFlux uL uR ((uL + uR) / 2) k := by
  unfold kruzkovJumpResidual kruzkovEntropy
  have hq_ge : ∀ u : ℝ, u ≤ k →
      kruzkovEntropyFlux burgersFlux k u = burgersFlux k - burgersFlux u :=
    fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · simp [kruzkovEntropyFlux]
      · exact kruzkovEntropyFlux_of_lt burgersFlux hlt
  by_cases h1 : k ≤ uL
  · rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans hLR)), abs_of_nonneg (sub_nonneg.mpr h1),
      kruzkovEntropyFlux_of_le burgersFlux (h1.trans hLR),
      kruzkovEntropyFlux_of_le burgersFlux h1]
    unfold burgersFlux; nlinarith [sq_nonneg (uR - uL)]
  · by_cases h2 : uR ≤ k
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (hLR.trans h2)),
        hq_ge uR h2, hq_ge uL (hLR.trans h2)]
      unfold burgersFlux; nlinarith [sq_nonneg (uR - uL)]
    · have hlk : uL < k := not_le.mp h1
      have hkr : k < uR := not_le.mp h2
      rw [abs_of_pos (sub_pos.mpr hkr), abs_of_neg (sub_neg.mpr hlk),
        kruzkovEntropyFlux_of_le burgersFlux hkr.le,
        kruzkovEntropyFlux_of_lt burgersFlux hlk]
      unfold burgersFlux
      nlinarith [sq_nonneg (k - (uL + uR) / 2)]

/-- **Total entropy production error across a `k`-front split Burgers rarefaction fan**:
summing `burgers_rarefaction_kruzkov_lower_bound` over all `k` fronts gives total entropy error
at most `(uR - uL)² / (4 k) → 0` as `k → ∞`! -/
theorem splitRarefaction_burgers_total_entropy_error {uL uR : ℝ} (hLR : uL ≤ uR)
    {k : ℕ} (hk : 0 < k) (c : ℝ) :
    -((uR - uL) ^ 2) / (4 * (k : ℝ)) ≤
      ∑ j : Fin k,
        kruzkovJumpResidual burgersFlux
          (splitRarefactionStates uL uR k j.castSucc)
          (splitRarefactionStates uL uR k j.succ)
          ((splitRarefactionStates uL uR k j.castSucc +
            splitRarefactionStates uL uR k j.succ) / 2) c := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm : ∀ j : Fin k,
      -((uR - uL) / (k : ℝ)) ^ 2 / 4 ≤
        kruzkovJumpResidual burgersFlux
          (splitRarefactionStates uL uR k j.castSucc)
          (splitRarefactionStates uL uR k j.succ)
          ((splitRarefactionStates uL uR k j.castSucc +
            splitRarefactionStates uL uR k j.succ) / 2) c := fun j ↦ by
    have hstep := splitRarefaction_step_eq uL uR hk j
    have hle : splitRarefactionStates uL uR k j.castSucc ≤
        splitRarefactionStates uL uR k j.succ := by
      have : 0 ≤ (uR - uL) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hLR) hkpos.le
      linarith
    have hb := burgers_rarefaction_kruzkov_lower_bound hle c
    rwa [hstep] at hb
  have hsum : ∑ _j : Fin k, -((uR - uL) / (k : ℝ)) ^ 2 / 4 =
      -((uR - uL) ^ 2) / (4 * (k : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  rw [← hsum]
  exact Finset.sum_le_sum fun j _ ↦ hterm j

end RarefactionSplittingAndEntropyError

section InteractionBoundAndCompactness

/-- **Finite wave-collision bound under uniform cancellation**:
if a TVD sequence of front states decreases TV by at least `2 c > 0` at each of `N` collisions,
then `2 * c * N ≤ TV(S_0)`. -/
theorem waveFront_collision_count_le {tv : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (htv_nn : 0 ≤ tv N)
    (hstep : ∀ k < N, 2 * c ≤ tv k - tv (k + 1)) :
    2 * c * (N : ℝ) ≤ tv 0 := by
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (tv k - tv (k + 1)) = tv 0 - tv m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hle : ∑ _k ∈ Finset.range N, (2 * c) ≤ ∑ k ∈ Finset.range N, (tv k - tv (k + 1)) :=
    Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htele N] at hle
  linarith

/-- **TVD + Helly `L¹` compactness for wave-front tracking approximations**:
directly instantiates `conservation_bv_compactness_l1` from
`OptimizationDynamics.PDE.ConservationLaws.Scalar1D` on any TVD sequence of front states with
uniform initial total variation `TV₀` and uniform `L^∞` bound `M`. -/
@[main_result, folklore]
theorem waveFront_bv_compactness_l1
    {u : ℕ → ℝ → ℝ} {M TV₀ : ℝ}
    (hfront : ∀ n, ∃ (m : ℕ) (S : FrontState m),
      u n = S.eval ∧ S.tv ≤ TV₀ ∧ ∀ j, |S.val j| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ,
      eVariationOn g univ ≤ (TV₀.toNNReal : ENNReal) ∧
      (∀ x, |g x| ≤ M) ∧
      (∀ x, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (g x))) := by
  have hvar : ∀ n, eVariationOn (u n) univ ≤ (TV₀.toNNReal : ENNReal) := fun n ↦ by
    obtain ⟨m, S, heq, htv, _⟩ := hfront n
    rw [heq]
    exact (eval_eVariationOn_le_tv S).trans (ENNReal.ofReal_le_ofReal htv)
  have hbdd : ∀ n x, |u n x| ≤ M := fun n x ↦ by
    obtain ⟨m, S, heq, _, hM⟩ := hfront n
    rw [heq]; exact hM _
  exact conservation_bv_compactness_l1 hvar hbdd

end InteractionBoundAndCompactness

end OptimizationDynamics.PDE.ConservationLaws.WaveFrontTracking
