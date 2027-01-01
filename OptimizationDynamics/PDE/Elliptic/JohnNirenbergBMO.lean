/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
public import OptimizationDynamics.PDE.Elliptic.MoserHarnack
public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovRegularity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-! # Dyadic John–Nirenberg inequality, Giaquinta iteration, and zero-`hbmo` Moser Harnack

Completes the full De Giorgi–Nash–Moser regularity theory (John–Nirenberg 1961; Giaquinta 1983;
Gilbarg–Trudinger Theorems 8.17 and 8.20) with ZERO `hbmo` hypothesis and ALL `p₀ > 0`:

1. **Unconditional dyadic John–Nirenberg inequality (`john_nirenberg_level_decay`,
   `john_nirenberg_exp_tail`, `john_nirenberg_exp_integrable`)**:
   for ALL `d : ℕ`, ALL `M_bmo > 0`, and ANY integrable `g` on `unitCube d` with dyadic BMO bound
   `M_bmo`, setting `α := 2^(d + 1) * M_bmo`:
   - `∀ m : ℕ, ∀ k idx, volume {x ∈ Q | m * α < |g x - avg_Q g|} ≤ ofReal ((1/2)^m) * volume Q`;
   - `∀ t ≥ 0, volume {x ∈ unitCube d | t < |g x - avg g|} ≤ ofReal (2 * exp(-(log 2 / α) * t))`;
   - `∀ p ∈ Ioo 0 (log 2 / α), ∫⁻_{unitCube d} exp(p |g - avg g|) ≤
      ofReal (1 + 2 * (p * α) / (log 2 - p * α))`.
2. **Unconditional Giaquinta iteration lemma (`giaquinta_iteration_lemma`)**:
   for ALL `0 ≤ θ < 1`, `0 < γ`, `0 ≤ A`, `0 ≤ B`, `r₀ ≤ R₀`, and any bounded nonnegative `φ` with
   `φ r ≤ θ * φ s + A * (s - r)^(-γ) + B` (`r₀ ≤ r < s ≤ R₀`), yields
   `φ r ≤ C(θ, γ) * (A * (R₀ - r)^(-γ) + B)`.
3. **Small-exponent Moser local boundedness (`moser_sup_bound_small_p0`)**:
   extends `DeGiorgiMoserIteration.moser_local_boundedness_ball` from `p₀ ≥ 2` to **ALL `p₀ > 0`**
   via `giaquinta_iteration_lemma` + weighted AM–GM!
4. **Zero-`hbmo` full Moser Harnack inequality (`moser_full_harnack_zero_hbmo`)**:
   fuses `log_supersol_bmo_l2_box` + Cauchy–Schwarz + `john_nirenberg_exp_integrable` +
   `moser_sup_bound_small_p0` + `moser_inf_bound_ball` + `exp_bmo_crossover` to prove
   `∀ x ∈ euclBall x₀ (L / 4), ∀ y ∈ euclBall x₀ (L / 4), u x ≤ C_H(d, Λ / λ) * u y`
   for **ALL `d = n + 3 ≥ 3`, ALL `x₀ : Fin d → ℝ`, ALL `L > 0`**, and measurable discontinuous
   non-symmetric uniformly elliptic `A`, with **ZERO `hbmo` assumption**!
5. **General axis-parallel cube & Euclidean ball John–Nirenberg (`john_nirenberg_cube_*`,
   `john_nirenberg_ball_exp_integrable`)**: extends the dyadic estimates on `unitCube d` to
   arbitrary cubes `axisCube a L` (`a : Fin d → ℝ`, `L > 0`), all `L^q` moments (`q : ℕ`), and
   arbitrary Euclidean balls `euclBall x₀ R` (`d ≥ 1`, centered at `cubeAvg (euclBall x₀ R) g`).
6. **Arbitrary-ball & `d ≥ 2` zero-`hbmo` Harnack (`moser_full_harnack_zero_hbmo_ball_d3`,
   `moser_full_harnack_zero_hbmo_ball_d2`, `moser_full_harnack_zero_hbmo_any_ball`)**:
   extends `moser_full_harnack_zero_hbmo` to all `d ≥ 2`, all centers `x₀`, and all radii `R > 0`
   via affine rescaling and a `d = 2 → 3` dummy-variable lift. (For the full `W^{1,2}_loc(B)`
   weak-solution / local-PDE generalizations, see `DeGiorgiNashMoserComplete.lean`:
   `moser_sup_small_p0_w12_d3`, `moser_local_harnack_ball`, and `moser_full_harnack_any_ball`.)

## References

* [johnnirenberg1961]
* [giaquinta1983]
* [gilbargtrudinger2001]
* [moser1961]
-/

@[expose] public section

noncomputable section

set_option linter.style.longFile 2500

open MeasureTheory Set Filter Finset Matrix
open scoped Topology ENNReal NNReal BigOperators Matrix Pointwise
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.MoserHarnack
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Viscosity hiding euclBall isOpen_euclBall

namespace OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO

section JohnNirenberg

/-- Integral average `(volume s).toReal⁻¹ * ∫ x in s, g x` on a set `s ⊆ ℝ^d`. -/
def cubeAvg {d : ℕ} (s : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) : ℝ :=
  (volume s).toReal⁻¹ * ∫ x in s, g x

lemma volume_dyadicCube_toReal {d : ℕ} (k : ℕ) (idx : Fin d → Fin (2 ^ k)) :
    (volume (dyadicCube k idx)).toReal = ((2 : ℝ) ^ k)⁻¹ ^ d := by
  rw [volume_dyadicCube, ENNReal.toReal_ofReal (by positivity)]

lemma isDyadicAncestor_eq_self {d j : ℕ} {p c : Fin d → Fin (2 ^ j)}
    (h : isDyadicAncestor le_rfl p c) : p = c := by
  cases j with
  | zero => exact h
  | succ j => simpa [isDyadicAncestor] using h

lemma isDyadicAncestor_parent_of_lt {d j p : ℕ} (hjp : j ≤ p)
    {idx₀ : Fin d → Fin (2 ^ j)} {c : Fin d → Fin (2 ^ (p + 1))}
    (h : isDyadicAncestor (hjp.trans (Nat.le_succ p)) idx₀ c) :
    isDyadicAncestor hjp idx₀ (dyadicParent c) := by
  unfold isDyadicAncestor at h
  have hne : j ≠ p + 1 := by omega
  simp only [hne, ↓reduceDIte] at h
  exact h

lemma volume_dyadicCube_pos_real {d : ℕ} (k : ℕ) (idx : Fin d → Fin (2 ^ k)) :
    0 < (volume (dyadicCube k idx)).toReal := by
  rw [volume_dyadicCube_toReal]; positivity

lemma volume_dyadicParent_eq {d k : ℕ} (idx : Fin d → Fin (2 ^ (k + 1))) :
    (volume (dyadicCube k (dyadicParent idx))).toReal =
      (2 : ℝ) ^ d * (volume (dyadicCube (k + 1) idx)).toReal := by
  rw [volume_dyadicCube_toReal, volume_dyadicCube_toReal, pow_succ, mul_inv, mul_pow]
  have h2 : ((2 : ℝ)⁻¹) ^ d = ((2 : ℝ) ^ d)⁻¹ := inv_pow 2 d
  rw [h2]
  field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Exact dyadic John–Nirenberg level-set decay (John–Nirenberg 1961)** for ALL `d : ℕ`,
ALL `M_bmo > 0`, ALL `m : ℕ`, and ALL dyadic cubes `Q = dyadicCube k₀ idx₀`:
setting `α := 2 ^ (d + 1) * M_bmo`,
`volume {x ∈ Q | m * α < |g x - cubeAvg Q g|} ≤ ofReal ((1 / 2) ^ m) * volume Q`.
Adapted from [johnnirenberg1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := adapted)]
theorem john_nirenberg_level_decay {d : ℕ} {M_bmo : ℝ} (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (unitCube d) volume)
    (hBMO : ∀ (k : ℕ) (idx : Fin d → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |g x - cubeAvg (dyadicCube k idx) g| ≤ M_bmo) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∀ (m : ℕ) (k₀ : ℕ) (idx₀ : Fin d → Fin (2 ^ k₀)),
      volume {x ∈ dyadicCube k₀ idx₀ | (m : ℝ) * α < |g x - cubeAvg (dyadicCube k₀ idx₀) g|} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (dyadicCube k₀ idx₀) := by
  intro α
  let α_stop : ℝ := 2 * M_bmo
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hstop_pos : 0 < α_stop := by dsimp [α_stop]; positivity
  have hα_eq : α = (2 : ℝ) ^ d * α_stop := by dsimp [α, α_stop]; ring
  intro m
  induction m with
  | zero =>
    intro k₀ idx₀
    simp only [Nat.cast_zero, zero_mul, pow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono fun x hx ↦ hx.1
  | succ m ih =>
    intro k₀ idx₀
    let Q₀ : Set (Fin d → ℝ) := dyadicCube k₀ idx₀
    let c₀ : ℝ := cubeAvg Q₀ g
    have hQ₀_meas : MeasurableSet Q₀ := measurableSet_dyadicCube k₀ idx₀
    have hQ₀_sub : Q₀ ⊆ unitCube d := dyadicCube_subset_unitCube k₀ idx₀
    have hg_Q₀ : IntegrableOn g Q₀ volume := hg_int.mono_set hQ₀_sub
    have hvol_Q₀_pos : 0 < (volume Q₀).toReal := volume_dyadicCube_pos_real k₀ idx₀
    have hvol_Q₀_ne0 : volume Q₀ ≠ 0 := (volume_dyadicCube_pos k₀ idx₀).ne'
    have hvol_Q₀_top : volume Q₀ ≠ ⊤ := (volume_dyadicCube_lt_top k₀ idx₀).ne
    have hdev_int : IntegrableOn (fun x ↦ |g x - c₀|) Q₀ volume :=
      (hg_Q₀.sub (integrableOn_const (hs := hvol_Q₀_top))).abs
    -- Define bad dyadic subcubes of `Q₀` at stopping threshold `α_stop = 2 * M_bmo`.
    let isBad : ∀ (j : ℕ), (Fin d → Fin (2 ^ j)) → Prop := fun j idx ↦
      ∃ hkj : k₀ ≤ j, isDyadicAncestor hkj idx₀ idx ∧
        α_stop < (volume (dyadicCube j idx)).toReal⁻¹ *
          ∫ x in dyadicCube j idx, |g x - c₀|
    have hnot_bad0 : ¬ isBad k₀ idx₀ := by
      rintro ⟨_, _, hlt⟩
      have h1 := hBMO k₀ idx₀
      dsimp only [Q₀, c₀, α_stop] at hlt h1
      linarith
    let isMinBad : ∀ (j : ℕ), (Fin d → Fin (2 ^ j)) → Prop := fun j idx ↦
      isBad j idx ∧ ∀ (l : ℕ) (hlj : l < j) (q : Fin d → Fin (2 ^ l)),
        isDyadicAncestor hlj.le q idx → ¬ isBad l q
    -- Every bad cube has a minimal-level bad ancestor (still inside `Q₀`).
    have hex_min : ∀ (j : ℕ) (idx : Fin d → Fin (2 ^ j)), isBad j idx →
        ∃ (l : ℕ) (hlj : l ≤ j) (q : Fin d → Fin (2 ^ l)),
          isDyadicAncestor hlj q idx ∧ isMinBad l q := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro idx hbad
        by_cases hex : ∃ (l : ℕ) (hlj : l < j) (q : Fin d → Fin (2 ^ l)),
            isDyadicAncestor hlj.le q idx ∧ isBad l q
        · obtain ⟨l, hlj, q, hanc, hbl⟩ := hex
          obtain ⟨p, hpl, r, hranc, hrmin⟩ := ihj l hlj q hbl
          refine ⟨p, hpl.trans hlj.le, r, ?_, hrmin⟩
          by_contra hnot
          have hdisj := dyadicCube_disjoint_of_ne_no_ancestor (hpl.trans hlj.le) hnot
          have hne : (dyadicCube j idx).Nonempty :=
            ⟨fun i ↦ ((idx i).1 : ℝ) / (2 : ℝ) ^ j, fun i _ ↦
              ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩⟩
          obtain ⟨y, hy⟩ := hne
          exact Set.disjoint_left.mp hdisj
            (dyadicCube_subset_of_isAncestor hpl hranc
              (dyadicCube_subset_of_isAncestor hlj.le hanc hy)) hy
        · push Not at hex
          refine ⟨j, le_rfl, idx, ?_, hbad, hex⟩
          cases j with
          | zero => rfl
          | succ j => simp [isDyadicAncestor]
    -- Countable index type for minimal bad subcubes.
    let MinIdx := Σ j : ℕ, { idx : Fin d → Fin (2 ^ j) // isMinBad j idx }
    let Qm : MinIdx → Set (Fin d → ℝ) := fun s ↦ dyadicCube s.1 s.2.1
    let G : Set (Fin d → ℝ) := ⋃ s : MinIdx, Qm s
    have hQm_meas : ∀ s : MinIdx, MeasurableSet (Qm s) :=
      fun s ↦ measurableSet_dyadicCube s.1 s.2.1
    have hQm_sub : ∀ s : MinIdx, Qm s ⊆ Q₀ := fun s ↦ by
      obtain ⟨hkj, hanc, _⟩ := s.2.2.1
      exact dyadicCube_subset_of_isAncestor hkj hanc
    -- Pairwise disjointness of minimal bad cubes.
    have hQm_disj : Pairwise (Function.onFun Disjoint Qm) := fun s₁ s₂ hne ↦ by
      by_contra hnd
      rcases le_or_gt s₁.1 s₂.1 with hle | hgt
      · by_cases hanc : isDyadicAncestor hle s₁.2.1 s₂.2.1
        · rcases eq_or_lt_of_le hle with heq | hlt
          · cases s₁ with | mk j₁ i₁ =>
            cases s₂ with | mk j₂ i₂ =>
            dsimp only at heq hanc; subst heq
            have hi : i₁.1 = i₂.1 := by
              cases j₁ with
              | zero => exact hanc
              | succ j₁ => simpa [isDyadicAncestor] using hanc
            exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hi)))
          · exact s₂.2.2.2 s₁.1 hlt s₁.2.1 hanc s₁.2.2.1
        · exact hnd (dyadicCube_disjoint_of_ne_no_ancestor hle hanc)
      · by_cases hanc : isDyadicAncestor hgt.le s₂.2.1 s₁.2.1
        · exact s₁.2.2.2 s₂.1 hgt s₂.2.1 hanc s₂.2.2.1
        · exact hnd (dyadicCube_disjoint_of_ne_no_ancestor hgt.le hanc).symm
    -- Measure sum bound: `∑' s, volume (Qm s) ≤ (1 / 2) * volume Q₀`.
    have hsum_vol : ∑' s : MinIdx, volume (Qm s) ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume Q₀ := by
      have hfin : ∀ F : Finset MinIdx,
          ∑ s ∈ F, volume (Qm s) ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume Q₀ := fun F ↦ by
        have h1 : ∀ s ∈ F, (volume (Qm s)).toReal ≤ α_stop⁻¹ * ∫ x in Qm s, |g x - c₀| :=
          fun s _ ↦ by
            obtain ⟨_, _, hlt⟩ := s.2.2.1
            have hvp := volume_dyadicCube_pos_real s.1 s.2.1
            have hm : (volume (Qm s)).toReal * α_stop < ∫ x in Qm s, |g x - c₀| := by
              have hmul := mul_lt_mul_of_pos_left hlt hvp
              have heq_r : (volume (Qm s)).toReal *
                  ((volume (Qm s)).toReal⁻¹ * ∫ x in Qm s, |g x - c₀|) =
                  ∫ x in Qm s, |g x - c₀| := by
                rw [← mul_assoc, mul_inv_cancel₀ hvp.ne', one_mul]
              linarith
            have := mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hstop_pos.le)
            rwa [mul_comm (volume (Qm s)).toReal α_stop, ← mul_assoc,
              inv_mul_cancel₀ hstop_pos.ne', one_mul] at this
        have hsum_real : ∑ s ∈ F, (volume (Qm s)).toReal ≤ (1 / 2 : ℝ) * (volume Q₀).toReal := by
          have hunion_sub : (⋃ s ∈ F, Qm s) ⊆ Q₀ := Set.iUnion₂_subset fun s _ ↦ hQm_sub s
          have hdisj_F : (F : Set MinIdx).PairwiseDisjoint Qm := fun s₁ _ s₂ _ hne ↦ hQm_disj hne
          calc ∑ s ∈ F, (volume (Qm s)).toReal
              ≤ ∑ s ∈ F, α_stop⁻¹ * ∫ x in Qm s, |g x - c₀| := Finset.sum_le_sum h1
            _ = α_stop⁻¹ * ∑ s ∈ F, ∫ x in Qm s, |g x - c₀| := (Finset.mul_sum _ _ _).symm
            _ = α_stop⁻¹ * ∫ x in ⋃ s ∈ F, Qm s, |g x - c₀| := by
                rw [integral_biUnion_finset F (fun s _ ↦ hQm_meas s) hdisj_F
                  (fun s _ ↦ hdev_int.mono_set (hQm_sub s))]
            _ ≤ α_stop⁻¹ * ∫ x in Q₀, |g x - c₀| :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set hdev_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
                    hunion_sub.eventuallyLE) (inv_nonneg.mpr hstop_pos.le)
            _ ≤ α_stop⁻¹ * (M_bmo * (volume Q₀).toReal) := by
                have hb := hBMO k₀ idx₀
                have hm : ∫ x in Q₀, |g x - c₀| ≤ M_bmo * (volume Q₀).toReal := by
                  have := mul_le_mul_of_nonneg_left hb hvol_Q₀_pos.le
                  rwa [← mul_assoc, mul_inv_cancel₀ hvol_Q₀_pos.ne', one_mul,
                    mul_comm (volume Q₀).toReal M_bmo] at this
                exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hstop_pos.le)
            _ = (1 / 2 : ℝ) * (volume Q₀).toReal := by
                dsimp [α_stop]; field_simp [hM.ne']
        rw [show ∑ s ∈ F, volume (Qm s) = ENNReal.ofReal (∑ s ∈ F, (volume (Qm s)).toReal) by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
            exact Finset.sum_congr rfl fun s _ ↦
              (ENNReal.ofReal_toReal (volume_dyadicCube_lt_top s.1 s.2.1).ne).symm,
          ← ENNReal.ofReal_toReal hvol_Q₀_top, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hsum_real
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le hfin
    -- Average jump bound on every minimal bad cube: `|cubeAvg (Qm s) g - c₀| ≤ α`.
    have hjump : ∀ s : MinIdx, |cubeAvg (Qm s) g - c₀| ≤ α := fun s ↦ by
      rcases s with ⟨j, idx, hbad_j, hmin_j⟩
      have ⟨hkj, hanc, _⟩ := hbad_j
      cases j with
      | zero =>
        have hk0 : k₀ = 0 := Nat.eq_zero_of_le_zero hkj
        subst hk0
        have hi : idx = idx₀ := (isDyadicAncestor_eq_self hanc).symm
        exact absurd (hi ▸ hbad_j) hnot_bad0
      | succ p =>
        have hne_k0 : k₀ ≠ p + 1 := by
          intro heq; subst heq
          have hi : idx = idx₀ := (isDyadicAncestor_eq_self hanc).symm
          exact hnot_bad0 (hi ▸ hbad_j)
        have hkp : k₀ ≤ p := Nat.le_of_lt_succ (lt_of_le_of_ne hkj hne_k0)
        have hanc_p : isDyadicAncestor hkp idx₀ (dyadicParent idx) :=
          isDyadicAncestor_parent_of_lt hkp hanc
        have hnot_bp : ¬ isBad p (dyadicParent idx) :=
          hmin_j p (Nat.lt_succ_self p) (dyadicParent idx) (by
            unfold isDyadicAncestor
            have hne : p ≠ p + 1 := by omega
            simp only [hne, ↓reduceDIte]
            cases p with
            | zero => rfl
            | succ p => unfold isDyadicAncestor; simp)
        have hP_le : (volume (dyadicCube p (dyadicParent idx))).toReal⁻¹ *
            ∫ x in dyadicCube p (dyadicParent idx), |g x - c₀| ≤ α_stop := by
          by_contra hlt; push Not at hlt
          exact hnot_bp ⟨hkp, hanc_p, hlt⟩
        have hQ_pos : 0 < (volume (dyadicCube (p + 1) idx)).toReal :=
          volume_dyadicCube_pos_real (p + 1) idx
        have hQ_sub_P : dyadicCube (p + 1) idx ⊆ dyadicCube p (dyadicParent idx) :=
          dyadicCube_subset_parent idx
        have hP_sub_Q0 : dyadicCube p (dyadicParent idx) ⊆ Q₀ :=
          dyadicCube_subset_of_isAncestor hkp hanc_p
        have hvol_rel : (volume (dyadicCube p (dyadicParent idx))).toReal =
            (2 : ℝ) ^ d * (volume (dyadicCube (p + 1) idx)).toReal :=
          volume_dyadicParent_eq idx
        have hdiff_eq : cubeAvg (dyadicCube (p + 1) idx) g - c₀ =
            (volume (dyadicCube (p + 1) idx)).toReal⁻¹ *
              ∫ x in dyadicCube (p + 1) idx, (g x - c₀) := by
          unfold cubeAvg
          have hgQ := hg_Q₀.mono_set (dyadicCube_subset_of_isAncestor hkj hanc)
          have htop_Q : volume (dyadicCube (p + 1) idx) ≠ ⊤ :=
            (volume_dyadicCube_lt_top (p + 1) idx).ne
          rw [integral_sub hgQ (integrableOn_const (hs := htop_Q)),
            setIntegral_const, smul_eq_mul, Measure.real, mul_sub,
            ← mul_assoc, inv_mul_cancel₀ hQ_pos.ne', one_mul]
        change |cubeAvg (dyadicCube (p + 1) idx) g - c₀| ≤ α
        calc |cubeAvg (dyadicCube (p + 1) idx) g - c₀|
            = (volume (dyadicCube (p + 1) idx)).toReal⁻¹ *
                |∫ x in dyadicCube (p + 1) idx, (g x - c₀)| := by
              rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hQ_pos)]
          _ ≤ (volume (dyadicCube (p + 1) idx)).toReal⁻¹ *
                ∫ x in dyadicCube (p + 1) idx, |g x - c₀| :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hQ_pos.le)
          _ ≤ (volume (dyadicCube (p + 1) idx)).toReal⁻¹ *
                ∫ x in dyadicCube p (dyadicParent idx), |g x - c₀| :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set (hdev_int.mono_set hP_sub_Q0)
                  (Eventually.of_forall fun _ ↦ abs_nonneg _) hQ_sub_P.eventuallyLE)
                (inv_nonneg.mpr hQ_pos.le)
          _ = (2 : ℝ) ^ d * ((volume (dyadicCube p (dyadicParent idx))).toReal⁻¹ *
                ∫ x in dyadicCube p (dyadicParent idx), |g x - c₀|) := by
              rw [hvol_rel]; field_simp [hQ_pos.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ (2 : ℝ) ^ d * α_stop := mul_le_mul_of_nonneg_left hP_le (by positivity)
          _ = α := hα_eq.symm
    -- Good-point Lebesgue differentiation bound: for a.e. `x ∈ Q₀ \ G`, `|g x - c₀| ≤ α_stop`.
    have hgood_null : volume {x ∈ Q₀ \ G | α_stop < |g x - c₀|} = 0 := by
      let f : (Fin d → ℝ) → ℝ := Q₀.indicator fun y ↦ |g y - c₀|
      have hf_loc : LocallyIntegrable f volume :=
        ((integrable_indicator_iff hQ₀_meas).mpr hdev_int).locallyIntegrable
      have hae := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hf_loc (1 : ℝ)
      have hbad_ae : ∀ᵐ x ∂volume, x ∉ {x ∈ Q₀ \ G | α_stop < |g x - c₀|} := by
        filter_upwards [hae] with x hx hmem
        obtain ⟨⟨hxQ0, hxG⟩, hxgt⟩ := hmem
        have hxU : x ∈ unitCube d := hQ₀_sub hxQ0
        let w : ℕ → (Fin d → ℝ) := fun k i ↦
          ((dyadicIdx (k₀ + k) x hxU i).1 : ℝ) / (2 : ℝ) ^ (k₀ + k) +
            1 / (2 : ℝ) ^ (k₀ + k + 1)
        let r : ℕ → ℝ := fun k ↦ 1 / (2 : ℝ) ^ (k₀ + k + 1)
        have hr_tend : Tendsto r atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity)⟩
          have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine (h.comp (tendsto_add_atTop_nat (k₀ + 1))).congr fun k ↦ ?_
          dsimp [r]; rw [_root_.one_div_pow, show k + (k₀ + 1) = k₀ + k + 1 by omega]
        have hx_cb : ∀ᶠ k in atTop, x ∈ Metric.closedBall (w k) (1 * r k) :=
          Eventually.of_forall fun k ↦ by
            rw [one_mul, Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
            intro i
            have hi := mem_dyadicCube_dyadicIdx (k₀ + k) hxU i (Set.mem_univ i)
            rw [Real.dist_eq, abs_le]; dsimp [w, r]
            have hps : (2 : ℝ) ^ (k₀ + k + 1) = (2 : ℝ) ^ (k₀ + k) * 2 := pow_succ 2 (k₀ + k)
            have h1 : 1 / (2 : ℝ) ^ (k₀ + k + 1) + 1 / (2 : ℝ) ^ (k₀ + k + 1) =
                1 / (2 : ℝ) ^ (k₀ + k) := by
              rw [hps]; field_simp [pow_ne_zero (k₀ + k) (by norm_num : (2 : ℝ) ≠ 0)]; ring
            have h2 : (((dyadicIdx (k₀ + k) x hxU i).1 : ℝ) + 1) / (2 : ℝ) ^ (k₀ + k) =
                ((dyadicIdx (k₀ + k) x hxU i).1 : ℝ) / (2 : ℝ) ^ (k₀ + k) +
                  1 / (2 : ℝ) ^ (k₀ + k) := by rw [add_div]
            constructor <;> linarith [hi.1, hi.2, h1, h2]
        have hlim := hx w r hr_tend hx_cb
        have hfx : f x = |g x - c₀| := indicator_of_mem hxQ0 _
        rw [hfx] at hlim
        have hle_stop : ∀ k : ℕ, ⨍ y in Metric.closedBall (w k) (r k), f y ≤ α_stop := fun k ↦ by
          let j := k₀ + k
          let q := dyadicIdx j x hxU
          have hanc : isDyadicAncestor (Nat.le_add_right k₀ k) idx₀ q := by
            by_contra hnot
            have hdisj := dyadicCube_disjoint_of_ne_no_ancestor (Nat.le_add_right k₀ k) hnot
            exact Set.disjoint_left.mp hdisj hxQ0 (mem_dyadicCube_dyadicIdx j hxU)
          have hnot_b : ¬ isBad j q := fun hb ↦ by
            obtain ⟨l, hlj, p, hpanc, hpmin⟩ := hex_min j q hb
            exact hxG (mem_iUnion.mpr ⟨⟨l, ⟨p, hpmin⟩⟩,
              dyadicCube_subset_of_isAncestor hlj hpanc (mem_dyadicCube_dyadicIdx j hxU)⟩)
          have hq_le : (volume (dyadicCube j q)).toReal⁻¹ * ∫ y in dyadicCube j q, |g y - c₀| ≤
              α_stop := by
            by_contra hlt; push Not at hlt
            exact hnot_b ⟨Nat.le_add_right k₀ k, hanc, hlt⟩
          have hcb_eq : Metric.closedBall (w k) (r k) =
              Set.univ.pi fun i : Fin d ↦
                Icc (((q i).1 : ℝ) / (2 : ℝ) ^ j) ((((q i).1 : ℝ) + 1) / (2 : ℝ) ^ j) := by
            ext y; simp only [Metric.mem_closedBall, dist_pi_le_iff (by positivity : 0 ≤ r k),
              Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Real.dist_eq, abs_le]
            refine forall_congr' fun i ↦ ?_
            dsimp [w, r, q, j]
            have hps : (2 : ℝ) ^ (k₀ + k + 1) = (2 : ℝ) ^ (k₀ + k) * 2 := pow_succ 2 (k₀ + k)
            have h1 : 1 / (2 : ℝ) ^ (k₀ + k + 1) + 1 / (2 : ℝ) ^ (k₀ + k + 1) =
                1 / (2 : ℝ) ^ (k₀ + k) := by
              rw [hps]; field_simp [pow_ne_zero (k₀ + k) (by norm_num : (2 : ℝ) ≠ 0)]; ring
            have h2 : (((dyadicIdx (k₀ + k) x hxU i).1 : ℝ) + 1) / (2 : ℝ) ^ (k₀ + k) =
                ((dyadicIdx (k₀ + k) x hxU i).1 : ℝ) / (2 : ℝ) ^ (k₀ + k) +
                  1 / (2 : ℝ) ^ (k₀ + k) := by rw [add_div]
            constructor <;> intro h <;> constructor <;> linarith [h.1, h.2, h1, h2]
          have hq_sub_cb : dyadicCube j q ⊆ Metric.closedBall (w k) (r k) := by
            rw [hcb_eq]; exact Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self
          have hvol_cb : volume (Metric.closedBall (w k) (r k)) = volume (dyadicCube j q) := by
            have hvol_d : volume (dyadicCube j q) = ENNReal.ofReal ((1 / (2 : ℝ) ^ j) ^ d) := by
              rw [volume_dyadicCube]; congr 1; simp [one_div]
            rw [hvol_d, hcb_eq,
              show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
              Measure.pi_pi]
            simp_rw [Real.volume_Icc, show ∀ i : Fin d,
              (((q i).1 : ℝ) + 1) / (2 : ℝ) ^ j - ((q i).1 : ℝ) / (2 : ℝ) ^ j =
                1 / (2 : ℝ) ^ j from fun i ↦ by rw [add_div]; ring]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by positivity)]
          have hdiff_null : volume (Metric.closedBall (w k) (r k) \ dyadicCube j q) = 0 := by
            have := measure_sdiff hq_sub_cb (measurableSet_dyadicCube j q).nullMeasurableSet
              (volume_dyadicCube_lt_top j q).ne
            rw [hvol_cb, tsub_self] at this
            exact this
          have hae_eq : Metric.closedBall (w k) (r k) =ᵐ[volume] dyadicCube j q :=
            ae_eq_set.mpr ⟨hdiff_null, by rw [sdiff_eq_empty.mpr hq_sub_cb, measure_empty]⟩
          have havg_eq : ⨍ y in Metric.closedBall (w k) (r k), f y =
              (volume (dyadicCube j q)).toReal⁻¹ * ∫ y in dyadicCube j q, |g y - c₀| := by
            rw [setAverage_eq, smul_eq_mul, Measure.real, hvol_cb, setIntegral_congr_set hae_eq]
            congr 1
            exact setIntegral_congr_fun (measurableSet_dyadicCube j q) fun y hy ↦
              indicator_of_mem (dyadicCube_subset_of_isAncestor (Nat.le_add_right k₀ k) hanc hy) _
          rw [havg_eq]; exact hq_le
        have hlim_le : |g x - c₀| ≤ α_stop :=
          le_of_tendsto hlim (Eventually.of_forall hle_stop)
        linarith
      have hnull := ae_iff.mp hbad_ae
      have heq_set : {x ∈ Q₀ \ G | α_stop < |g x - c₀|} =
          {a | ¬ a ∉ {x ∈ Q₀ \ G | α_stop < |g x - c₀|}} := by
        ext x; simp only [mem_ofPred_eq, not_not]
      rw [heq_set]
      exact hnull
    -- Combine good points (measure 0) with maximal bad cubes via the inductive hypothesis!
    have hα_ge_stop : α_stop ≤ α := by
      rw [hα_eq]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    have hsplit : {x ∈ Q₀ | ((m + 1 : ℕ) : ℝ) * α < |g x - c₀|} ⊆
        {x ∈ Q₀ \ G | α_stop < |g x - c₀|} ∪
          ⋃ s : MinIdx, {x ∈ Qm s | (m : ℝ) * α < |g x - cubeAvg (Qm s) g|} := by
      intro x ⟨hxQ0, hxgt⟩
      by_cases hxG : x ∈ G
      · right
        obtain ⟨s, hxs⟩ := mem_iUnion.mp hxG
        refine mem_iUnion.mpr ⟨s, hxs, ?_⟩
        have htri : |g x - c₀| ≤ |g x - cubeAvg (Qm s) g| + |cubeAvg (Qm s) g - c₀| := by
          have := abs_add_le (g x - cubeAvg (Qm s) g) (cubeAvg (Qm s) g - c₀)
          simpa only [sub_add_sub_cancel] using this
        push_cast at hxgt
        linarith [hjump s, htri, hxgt]
      · left
        refine ⟨⟨hxQ0, hxG⟩, ?_⟩
        push_cast at hxgt
        have hm_nn : 0 ≤ (m : ℝ) * α := mul_nonneg (Nat.cast_nonneg m) hα_pos.le
        linarith
    calc volume {x ∈ Q₀ | ((m + 1 : ℕ) : ℝ) * α < |g x - c₀|}
        ≤ volume {x ∈ Q₀ \ G | α_stop < |g x - c₀|} +
            volume (⋃ s : MinIdx, {x ∈ Qm s | (m : ℝ) * α < |g x - cubeAvg (Qm s) g|}) :=
          (measure_mono hsplit).trans (measure_union_le _ _)
      _ ≤ 0 + ∑' s : MinIdx,
            volume {x ∈ Qm s | (m : ℝ) * α < |g x - cubeAvg (Qm s) g|} := by
          rw [hgood_null]; gcongr; exact measure_iUnion_le _
      _ = ∑' s : MinIdx, volume {x ∈ Qm s | (m : ℝ) * α < |g x - cubeAvg (Qm s) g|} := zero_add _
      _ ≤ ∑' s : MinIdx, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (Qm s) :=
          ENNReal.tsum_le_tsum fun s ↦ ih s.1 s.2.1
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ∑' s : MinIdx, volume (Qm s) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * (ENNReal.ofReal (1 / 2 : ℝ) * volume Q₀) := by gcongr
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) * volume Q₀ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **John–Nirenberg exponential tail bound** on `unitCube d` (all `d : ℕ`, all `t ≥ 0`):
`volume {x ∈ unitCube d | t < |g x - avg g|} ≤ ofReal (2 * exp(-(log 2 / α) * t))`.
Adapted from [johnnirenberg1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := adapted)]
theorem john_nirenberg_exp_tail {d : ℕ} {M_bmo : ℝ} (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (unitCube d) volume)
    (hBMO : ∀ (k : ℕ) (idx : Fin d → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |g x - cubeAvg (dyadicCube k idx) g| ≤ M_bmo) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∀ t : ℝ, 0 ≤ t →
      volume {x ∈ unitCube d | t < |g x - cubeAvg (unitCube d) g|} ≤
        ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / α) * t)) := by
  intro α t ht
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℕ := Nat.floor (t / α)
  have hm_le : (m : ℝ) * α ≤ t := (le_div_iff₀ hα_pos).mp (Nat.floor_le (div_nonneg ht hα_pos.le))
  have ht_lt : t / α < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / α)
  have hQ0 : dyadicCube 0 (fun _ : Fin d ↦ (0 : Fin (2 ^ 0))) = unitCube d := by
    ext x; simp [dyadicCube, unitCube]
  have hdec := john_nirenberg_level_decay hM hg_int hBMO m 0 (fun _ ↦ 0)
  rw [hQ0, volume_unitCube, mul_one] at hdec
  have hsub : {x ∈ unitCube d | t < |g x - cubeAvg (unitCube d) g|} ⊆
      {x ∈ unitCube d | (m : ℝ) * α < |g x - cubeAvg (unitCube d) g|} :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, lt_of_le_of_lt hm_le hx2⟩
  refine (measure_mono hsub).trans (hdec.trans (ENNReal.ofReal_le_ofReal ?_))
  have hpow : (1 / 2 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 2) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [hhalf, ← Real.exp_nat_mul]
    congr 1; ring
  have h2 : (2 : ℝ) * Real.exp (-(Real.log 2 / α) * t) =
      Real.exp (Real.log 2 - (Real.log 2 / α) * t) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show -(Real.log 2 / α) * t = -((Real.log 2 / α) * t) by ring]
  rw [hpow, h2]
  exact Real.exp_le_exp.mpr (by
    have hmul := mul_le_mul_of_nonneg_left ht_lt.le hlog2.le
    have hdiv_eq : Real.log 2 * (t / α) = (Real.log 2 / α) * t := by ring
    have hmul_eq : Real.log 2 * ((m : ℝ) + 1) = (m : ℝ) * Real.log 2 + Real.log 2 := by ring
    linarith [hmul, hdiv_eq, hmul_eq])

/-- **John–Nirenberg exponential `L¹` integrability** on `unitCube d` (all `d : ℕ`,
all `p ∈ (0, log 2 / α)`):
`∫⁻ x in unitCube d, exp(p |g x - avg g|) ≤ ofReal (1 + 2 (p α) / (log 2 - p α))`!
Adapted from [johnnirenberg1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := adapted)]
theorem john_nirenberg_exp_integrable {d : ℕ} {M_bmo p : ℝ} (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (unitCube d) volume)
    (hBMO : ∀ (k : ℕ) (idx : Fin d → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |g x - cubeAvg (dyadicCube k idx) g| ≤ M_bmo)
    (hp_pos : 0 < p) (hp_lt : p < Real.log 2 / ((2 : ℝ) ^ (d + 1) * M_bmo)) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∫⁻ x in unitCube d, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (unitCube d) g|)) ≤
      ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) := by
  intro α
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hc_pos : 0 < Real.log 2 / α - p := sub_pos.mpr hp_lt
  let h : (Fin d → ℝ) → ℝ := fun x ↦ |g x - cubeAvg (unitCube d) g|
  have hh_ae : AEMeasurable h (volume.restrict (unitCube d)) :=
    ((hg_int.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable).norm
  let hm : (Fin d → ℝ) → ℝ := hh_ae.mk h
  have hhm_meas : Measurable hm := hh_ae.measurable_mk
  have hhm_eq : h =ᵐ[volume.restrict (unitCube d)] hm := hh_ae.ae_eq_mk
  -- Fundamental identity: `exp(p y) = 1 + ∫₀^∞ p exp(p s) 1_{s < y} ds` for all `y ≥ 0`.
  have hftc_exp : ∀ y : ℝ, 0 ≤ y →
      ENNReal.ofReal (Real.exp (p * y)) =
        1 + ∫⁻ s in Set.Ioi (0 : ℝ),
          if s < y then ENNReal.ofReal (p * Real.exp (p * s)) else 0 := fun y hy ↦ by
    have hsplit : ∫⁻ s in Set.Ioi (0 : ℝ),
          (if s < y then ENNReal.ofReal (p * Real.exp (p * s)) else 0) =
        ∫⁻ s in Set.Ioo (0 : ℝ) y, ENNReal.ofReal (p * Real.exp (p * s)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases h1 : 0 < s <;> by_cases h2 : s < y <;> simp [h1, h2]
    have hval : ∫⁻ s in Set.Ioo (0 : ℝ) y, ENNReal.ofReal (p * Real.exp (p * s)) =
        ENNReal.ofReal (Real.exp (p * y) - 1) := by
      have hi : IntegrableOn (fun s : ℝ ↦ p * Real.exp (p * s)) (Set.Ioc 0 y) volume :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ by positivity),
        ← intervalIntegral.integral_of_le hy]
      congr 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.exp (p * s)) (f' := fun s : ℝ ↦ p * Real.exp (p * s))
        (a := 0) (b := y)
        (fun s _ ↦ ((Real.hasDerivAt_exp (p * s)).comp s
          ((hasDerivAt_id s).const_mul p)).congr_deriv (by ring))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr hi)
      simpa only [mul_zero, Real.exp_zero] using hftc
    rw [hsplit, hval, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
    congr 1; ring
  have htonelli : ∫⁻ x in unitCube d,
        ∫⁻ s in Set.Ioi (0 : ℝ),
          (if s < hm x then ENNReal.ofReal (p * Real.exp (p * s)) else 0) =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (p * Real.exp (p * s)) * volume {x ∈ unitCube d | s < h x} := by
    have hmeas_prod : Measurable (fun z : (Fin d → ℝ) × ℝ ↦
        if z.2 < hm z.1 then ENNReal.ofReal (p * Real.exp (p * z.2)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd (hhm_meas.comp measurable_fst))
        (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_snd)))) measurable_const
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have hrew : ∫⁻ x in unitCube d,
          (if s < hm x then ENNReal.ofReal (p * Real.exp (p * s)) else 0) =
        ∫⁻ x in unitCube d,
          {x | s < hm x}.indicator (fun _ ↦ ENNReal.ofReal (p * Real.exp (p * s))) x :=
      lintegral_congr fun x ↦ by by_cases hx : s < hm x <;> simp [hx]
    have hsm : MeasurableSet {x | s < hm x} := measurableSet_lt measurable_const hhm_meas
    rw [hrew, lintegral_indicator hsm, Measure.restrict_restrict hsm, setLIntegral_const]
    congr 1
    have hae_set : ({x | s < hm x} ∩ unitCube d : Set (Fin d → ℝ)) =ᵐ[volume]
        {x ∈ unitCube d | s < h x} := by
      have hsub_ae := (ae_restrict_iff' (measurableSet_unitCube d)).mp hhm_eq
      filter_upwards [hsub_ae] with x hx
      by_cases hxU : x ∈ unitCube d
      · simp only [mem_inter_iff, mem_ofPred_eq, hxU, and_true, true_and, hx hxU]
      · simp [hxU]
    exact measure_congr hae_set
  have hint_exp : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(Real.log 2 / α - p) * s)) =
      ENNReal.ofReal (Real.log 2 / α - p)⁻¹ := by
    have hi := integrableOn_exp_mul_Ioi (by linarith : -(Real.log 2 / α - p) < 0) 0
    have hv := integral_exp_mul_Ioi (by linarith : -(Real.log 2 / α - p) < 0) 0
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hv]
    congr 1
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  calc ∫⁻ x in unitCube d, ENNReal.ofReal (Real.exp (p * h x))
      = ∫⁻ x in unitCube d, ENNReal.ofReal (Real.exp (p * hm x)) :=
        lintegral_congr_ae (hhm_eq.mono fun x hx ↦ by dsimp only; rw [hx])
    _ = ∫⁻ x in unitCube d,
          (1 + ∫⁻ s in Set.Ioi (0 : ℝ),
            if s < hm x then ENNReal.ofReal (p * Real.exp (p * s)) else 0) :=
        lintegral_congr_ae (hhm_eq.mono fun x hx ↦
          hftc_exp (hm x) (by rw [← hx]; exact abs_nonneg _))
    _ = volume (unitCube d) + ∫⁻ x in unitCube d,
          ∫⁻ s in Set.Ioi (0 : ℝ),
            if s < hm x then ENNReal.ofReal (p * Real.exp (p * s)) else 0 := by
        rw [lintegral_add_left (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const,
          lintegral_one, Measure.restrict_apply_univ]
    _ = 1 + ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (p * Real.exp (p * s)) * volume {x ∈ unitCube d | s < h x} := by
        rw [volume_unitCube, htonelli]
    _ ≤ 1 + ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (p * Real.exp (p * s)) *
            ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / α) * s)) := by
        refine add_le_add_right (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono
          fun s hs ↦ ?_)) 1
        exact mul_le_mul_of_nonneg_left (john_nirenberg_exp_tail hM hg_int hBMO s (le_of_lt hs))
          zero_le
    _ = 1 + ENNReal.ofReal (2 * p) *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(Real.log 2 / α - p) * s)) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc p * Real.exp (p * s) * (2 * Real.exp (-(Real.log 2 / α) * s))
            = 2 * p * (Real.exp (p * s) * Real.exp (-(Real.log 2 / α) * s)) := by ring
          _ = 2 * p * Real.exp (-(Real.log 2 / α - p) * s) := by
              rw [← Real.exp_add]; congr 2; ring
    _ = ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) := by
        rw [hint_exp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        have hden : Real.log 2 - p * α ≠ 0 := by
          have := mul_pos hc_pos hα_pos
          have heq : (Real.log 2 / α - p) * α = Real.log 2 - p * α := by field_simp [hα_pos.ne']
          linarith
        field_simp [hα_pos.ne', hc_pos.ne', hden]

end JohnNirenberg

section GeneralCubeAndBallJohnNirenberg

/-- Half-open axis-parallel cube `∏ᵢ [aᵢ, aᵢ + L)` in `ℝ^d`. -/
def axisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Ico (a i) (a i + L)

lemma measurableSet_axisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) :
    MeasurableSet (axisCube a L) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma volume_axisCube {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (axisCube a L) = ENNReal.ofReal (L ^ d) := by
  rw [axisCube, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    Measure.pi_pi]
  simp_rw [Real.volume_Ico, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hL]

lemma volume_axisCube_toReal {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (volume (axisCube a L)).toReal = L ^ d := by
  rw [volume_axisCube a hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

lemma volume_axisCube_pos_real {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) :
    0 < (volume (axisCube a L)).toReal := by
  rw [volume_axisCube_toReal a hL.le]; positivity

/-- Affine rescaling `y ↦ a + L • y` mapping `unitCube d` onto `axisCube a L`. -/
def affineMapCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  a + L • y

lemma affineMapCube_apply {d : ℕ} (a : Fin d → ℝ) (L : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    affineMapCube a L y i = a i + L * y i := rfl

lemma affineMapCube_injective {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (affineMapCube a L) := fun y₁ y₂ h ↦ funext fun i ↦ by
  have hi := congrFun h i
  simp only [affineMapCube_apply] at hi
  exact mul_left_cancel₀ hL (add_left_cancel hi)

lemma hasFDerivAt_affineMapCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) (y : Fin d → ℝ) :
    HasFDerivAt (affineMapCube a L) (L • ContinuousLinearMap.id ℝ (Fin d → ℝ)) y := by
  have h1 : HasFDerivAt (fun z : Fin d → ℝ ↦ L • z)
      (L • ContinuousLinearMap.id ℝ (Fin d → ℝ)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul L
  exact h1.const_add a

lemma det_affineMapCube_fderiv {d : ℕ} (L : ℝ) :
    (L • ContinuousLinearMap.id ℝ (Fin d → ℝ)).det = L ^ d := by
  rw [ContinuousLinearMap.det]
  change LinearMap.det (L • LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = L ^ d
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

lemma affineMapCube_image_unitCube {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) :
    affineMapCube a L '' unitCube d = axisCube a L := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i _
    have hi := hy i (Set.mem_univ i)
    simp only [affineMapCube_apply, Set.mem_Ico] at hi ⊢
    exact ⟨by nlinarith [hi.1], by nlinarith [hi.2]⟩
  · intro hx
    refine ⟨fun i ↦ (x i - a i) / L, fun i _ ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := hx i (Set.mem_univ i)
      simp only [Set.mem_Ico] at hi ⊢
      exact ⟨div_nonneg (by linarith [hi.1]) hL.le, (div_lt_one hL).mpr (by linarith [hi.2])⟩
    · simp only [affineMapCube_apply]; field_simp [hL.ne']; ring

lemma affineMapCube_image_dyadicCube {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (k : ℕ) (idx : Fin d → Fin (2 ^ k)) :
    affineMapCube a L '' dyadicCube k idx =
      axisCube (fun i ↦ a i + L * ((idx i).1 : ℝ) / (2 : ℝ) ^ k) (L / (2 : ℝ) ^ k) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i _
    have hi : ((idx i).1 : ℝ) / (2 : ℝ) ^ k ≤ y i ∧
        y i < (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k := hy i (Set.mem_univ i)
    simp only [affineMapCube_apply, Set.mem_Ico]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hi.1 hL.le
      rw [← mul_div_assoc] at h1; linarith
    · have h2 := mul_lt_mul_of_pos_left hi.2 hL
      rw [show L * ((((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k) =
        L * ((idx i).1 : ℝ) / (2 : ℝ) ^ k + L / (2 : ℝ) ^ k by ring] at h2
      linarith
  · intro hx
    refine ⟨fun i ↦ (x i - a i) / L, fun i _ ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := hx i (Set.mem_univ i)
      simp only [Set.mem_Ico] at hi ⊢
      constructor
      · rw [div_le_div_iff₀ hp hL]
        have h1 := mul_le_mul_of_nonneg_right hi.1 hp.le
        have h2 : (a i + L * ((idx i).1 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
            a i * (2 : ℝ) ^ k + L * ((idx i).1 : ℝ) := by field_simp [hp.ne']
        linarith
      · rw [div_lt_div_iff₀ hL hp]
        have h1 := mul_lt_mul_of_pos_right hi.2 hp
        have h2 : (a i + L * ((idx i).1 : ℝ) / (2 : ℝ) ^ k + L / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
            a i * (2 : ℝ) ^ k + L * (((idx i).1 : ℝ) + 1) := by field_simp [hp.ne']; ring
        linarith
    · simp only [affineMapCube_apply]; field_simp [hL.ne']; ring

/-- Volume scaling under `affineMapCube` for ANY set `s` (no measurability needed). -/
lemma volume_affineMapCube_image {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (s : Set (Fin d → ℝ)) :
    volume (affineMapCube a L '' s) = ENNReal.ofReal (L ^ d) * volume s := by
  have heq : affineMapCube a L '' s = (fun z ↦ (-a) + z) ⁻¹' (L • s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by dsimp [affineMapCube]; abel⟩
    · rintro ⟨y, hy, hyeq⟩
      refine ⟨y, hy, ?_⟩
      dsimp [affineMapCube]
      have h1 := congrArg (fun z ↦ a + z) hyeq
      simpa [add_assoc, neg_add_cancel_left] using h1
  rw [heq, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hL.le,
    Module.finrank_fin_fun]

lemma lintegral_affineMapCube_image {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) (h : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x in affineMapCube a L '' s, h x =
      ENNReal.ofReal (L ^ d) * ∫⁻ y in s, h (affineMapCube a L y) := by
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hs
    (fun y _ ↦ (hasFDerivAt_affineMapCube a L y).hasFDerivWithinAt)
    (affineMapCube_injective a hL.ne').injOn h
  rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [det_affineMapCube_fderiv, abs_of_pos (pow_pos hL d)]

lemma integrableOn_affineMapCube_iff {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) (h : (Fin d → ℝ) → ℝ) :
    IntegrableOn h (affineMapCube a L '' s) volume ↔
      IntegrableOn (fun y ↦ h (affineMapCube a L y)) s volume := by
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume) hs
    (fun y _ ↦ (hasFDerivAt_affineMapCube a L y).hasFDerivWithinAt)
    (affineMapCube_injective a hL.ne').injOn h
  rw [hiff]
  have hdet : ∀ y : Fin d → ℝ,
      |(L • ContinuousLinearMap.id ℝ (Fin d → ℝ)).det| • h (affineMapCube a L y) =
        L ^ d * h (affineMapCube a L y) := fun y ↦ by
    rw [det_affineMapCube_fderiv, abs_of_pos (pow_pos hL d), smul_eq_mul]
  simp_rw [hdet]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_pos hL d).ne') _

lemma setIntegral_affineMapCube_image {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) (h : (Fin d → ℝ) → ℝ) :
    ∫ x in affineMapCube a L '' s, h x = L ^ d * ∫ y in s, h (affineMapCube a L y) := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hs
    (fun y _ ↦ (hasFDerivAt_affineMapCube a L y).hasFDerivWithinAt)
    (affineMapCube_injective a hL.ne').injOn h
  rw [hcov, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [det_affineMapCube_fderiv, abs_of_pos (pow_pos hL d), smul_eq_mul]

lemma cubeAvg_affineMapCube_image {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) (h : (Fin d → ℝ) → ℝ) :
    cubeAvg (affineMapCube a L '' s) h = cubeAvg s (fun y ↦ h (affineMapCube a L y)) := by
  unfold cubeAvg
  rw [volume_affineMapCube_image a hL s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hL.le d), setIntegral_affineMapCube_image a hL hs h]
  field_simp [(pow_pos hL d).ne']

/-- Pullback of a subcube BMO bound on `axisCube a L` to dyadic BMO on `unitCube d`. -/
private lemma dyadic_bmo_of_cube_bmo {d : ℕ} (a : Fin d → ℝ) {L M_bmo : ℝ} (hL : 0 < L)
    {g : (Fin d → ℝ) → ℝ}
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → axisCube b ℓ ⊆ axisCube a L →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo) :
    ∀ (k : ℕ) (idx : Fin d → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ y in dyadicCube k idx,
          |g (affineMapCube a L y) -
            cubeAvg (dyadicCube k idx) (fun z ↦ g (affineMapCube a L z))|
        ≤ M_bmo := fun k idx ↦ by
  let b : Fin d → ℝ := fun i ↦ a i + L * ((idx i).1 : ℝ) / (2 : ℝ) ^ k
  let ℓ : ℝ := L / (2 : ℝ) ^ k
  have hℓ : 0 < ℓ := div_pos hL (by positivity)
  have him := affineMapCube_image_dyadicCube a hL k idx
  have hsub : axisCube b ℓ ⊆ axisCube a L := by
    rw [← him, ← affineMapCube_image_unitCube a hL]
    exact Set.image_mono (dyadicCube_subset_unitCube k idx)
  have h := hBMO b ℓ hℓ hsub
  have havg : cubeAvg (axisCube b ℓ) g =
      cubeAvg (dyadicCube k idx) (fun z ↦ g (affineMapCube a L z)) := by
    rw [← him]
    exact cubeAvg_affineMapCube_image a hL (measurableSet_dyadicCube k idx) g
  rw [havg, ← him, volume_affineMapCube_image a hL (dyadicCube k idx),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le d),
    setIntegral_affineMapCube_image a hL (measurableSet_dyadicCube k idx)] at h
  have hcan : (L ^ d * (volume (dyadicCube k idx)).toReal)⁻¹ *
      (L ^ d * ∫ y in dyadicCube k idx,
        |g (affineMapCube a L y) -
          cubeAvg (dyadicCube k idx) (fun z ↦ g (affineMapCube a L z))|) =
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ y in dyadicCube k idx,
          |g (affineMapCube a L y) -
            cubeAvg (dyadicCube k idx) (fun z ↦ g (affineMapCube a L z))| := by
    field_simp [(pow_pos hL d).ne']
  rwa [hcan] at h

/-- **John–Nirenberg level-set decay on arbitrary axis-parallel cubes** (John–Nirenberg 1961,
Lemma 1): for ALL `d : ℕ`, ALL `a : Fin d → ℝ`, ALL `L > 0`, ALL `M_bmo > 0`, and ANY integrable
`g` on `axisCube a L` with BMO bound `M_bmo` over all axis-parallel subcubes `Q ⊆ axisCube a L`.
Ref: [johnnirenberg1961]. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := exact)]
theorem john_nirenberg_cube_level_decay {d : ℕ} (a : Fin d → ℝ) {L M_bmo : ℝ}
    (hL : 0 < L) (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (axisCube a L) volume)
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → axisCube b ℓ ⊆ axisCube a L →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∀ m : ℕ,
      volume {x ∈ axisCube a L | (m : ℝ) * α < |g x - cubeAvg (axisCube a L) g|} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (axisCube a L) := by
  intro α m
  let g' : (Fin d → ℝ) → ℝ := fun y ↦ g (affineMapCube a L y)
  have hg'_int : IntegrableOn g' (unitCube d) volume :=
    (integrableOn_affineMapCube_iff a hL (measurableSet_unitCube d) g).mp
      (by rwa [affineMapCube_image_unitCube a hL])
  have hBMO' := dyadic_bmo_of_cube_bmo a hL hBMO
  have hQ0 : dyadicCube 0 (fun _ : Fin d ↦ (0 : Fin (2 ^ 0))) = unitCube d := by
    ext y; simp [dyadicCube, unitCube]
  have hdec := john_nirenberg_level_decay hM hg'_int hBMO' m 0 (fun _ ↦ 0)
  rw [hQ0, volume_unitCube, mul_one] at hdec
  have havg0 : cubeAvg (axisCube a L) g = cubeAvg (unitCube d) g' := by
    rw [← affineMapCube_image_unitCube a hL]
    exact cubeAvg_affineMapCube_image a hL (measurableSet_unitCube d) g
  let S : Set (Fin d → ℝ) := {y ∈ unitCube d | (m : ℝ) * α < |g' y - cubeAvg (unitCube d) g'|}
  have hset_eq : {x ∈ axisCube a L | (m : ℝ) * α < |g x - cubeAvg (axisCube a L) g|} =
      affineMapCube a L '' S := by
    rw [havg0, ← affineMapCube_image_unitCube a hL]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hgt⟩; exact ⟨y, ⟨hy, hgt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hgt⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hgt⟩
  rw [hset_eq, volume_affineMapCube_image a hL S,
    ← affineMapCube_image_unitCube a hL, volume_affineMapCube_image a hL (unitCube d),
    volume_unitCube, mul_one]
  calc ENNReal.ofReal (L ^ d) * volume S
      ≤ ENNReal.ofReal (L ^ d) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by gcongr
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ENNReal.ofReal (L ^ d) := mul_comm _ _

/-- **John–Nirenberg exponential tail bound on arbitrary axis-parallel cubes** (John–Nirenberg
1961, Lemma 1): for ALL `d : ℕ`, `a : Fin d → ℝ`, `L > 0`, `M_bmo > 0`, and `t ≥ 0`.
Ref: [johnnirenberg1961]. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := exact)]
theorem john_nirenberg_cube_exp_tail {d : ℕ} (a : Fin d → ℝ) {L M_bmo : ℝ}
    (hL : 0 < L) (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (axisCube a L) volume)
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → axisCube b ℓ ⊆ axisCube a L →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∀ t : ℝ, 0 ≤ t →
      volume {x ∈ axisCube a L | t < |g x - cubeAvg (axisCube a L) g|} ≤
        ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / α) * t)) * volume (axisCube a L) := by
  intro α t ht
  let g' : (Fin d → ℝ) → ℝ := fun y ↦ g (affineMapCube a L y)
  have hg'_int : IntegrableOn g' (unitCube d) volume :=
    (integrableOn_affineMapCube_iff a hL (measurableSet_unitCube d) g).mp
      (by rwa [affineMapCube_image_unitCube a hL])
  have htail := john_nirenberg_exp_tail hM hg'_int (dyadic_bmo_of_cube_bmo a hL hBMO) t ht
  have havg0 : cubeAvg (axisCube a L) g = cubeAvg (unitCube d) g' := by
    rw [← affineMapCube_image_unitCube a hL]
    exact cubeAvg_affineMapCube_image a hL (measurableSet_unitCube d) g
  let S : Set (Fin d → ℝ) := {y ∈ unitCube d | t < |g' y - cubeAvg (unitCube d) g'|}
  have hset_eq : {x ∈ axisCube a L | t < |g x - cubeAvg (axisCube a L) g|} =
      affineMapCube a L '' S := by
    rw [havg0, ← affineMapCube_image_unitCube a hL]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hgt⟩; exact ⟨y, ⟨hy, hgt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hgt⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hgt⟩
  rw [hset_eq, volume_affineMapCube_image a hL S,
    ← affineMapCube_image_unitCube a hL, volume_affineMapCube_image a hL (unitCube d),
    volume_unitCube, mul_one]
  calc ENNReal.ofReal (L ^ d) * volume S
      ≤ ENNReal.ofReal (L ^ d) * ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / α) * t)) := by
        gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / α) * t)) * ENNReal.ofReal (L ^ d) :=
        mul_comm _ _

/-- **John–Nirenberg exponential `L¹` integrability on arbitrary axis-parallel cubes**
(John–Nirenberg 1961, Lemma 1): for ALL `d : ℕ`, `a : Fin d → ℝ`, `L > 0`, `M_bmo > 0`, and
ALL `p ∈ (0, log 2 / α)`. Ref: [johnnirenberg1961]. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := exact)]
theorem john_nirenberg_cube_exp_integrable {d : ℕ} (a : Fin d → ℝ) {L M_bmo p : ℝ}
    (hL : 0 < L) (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (axisCube a L) volume)
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → axisCube b ℓ ⊆ axisCube a L →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo)
    (hp_pos : 0 < p) (hp_lt : p < Real.log 2 / ((2 : ℝ) ^ (d + 1) * M_bmo)) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∫⁻ x in axisCube a L, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (axisCube a L) g|)) ≤
      ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) * volume (axisCube a L) := by
  intro α
  let g' : (Fin d → ℝ) → ℝ := fun y ↦ g (affineMapCube a L y)
  have hg'_int : IntegrableOn g' (unitCube d) volume :=
    (integrableOn_affineMapCube_iff a hL (measurableSet_unitCube d) g).mp
      (by rwa [affineMapCube_image_unitCube a hL])
  have hjn := john_nirenberg_exp_integrable hM hg'_int
    (dyadic_bmo_of_cube_bmo a hL hBMO) hp_pos hp_lt
  have havg0 : cubeAvg (axisCube a L) g = cubeAvg (unitCube d) g' := by
    rw [← affineMapCube_image_unitCube a hL]
    exact cubeAvg_affineMapCube_image a hL (measurableSet_unitCube d) g
  rw [havg0, ← affineMapCube_image_unitCube a hL,
    lintegral_affineMapCube_image a hL (measurableSet_unitCube d),
    volume_affineMapCube_image a hL (unitCube d), volume_unitCube, mul_one]
  calc ENNReal.ofReal (L ^ d) *
        ∫⁻ y in unitCube d, ENNReal.ofReal (Real.exp (p * |g' y - cubeAvg (unitCube d) g'|))
      ≤ ENNReal.ofReal (L ^ d) *
          ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) := by gcongr
    _ = ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) * ENNReal.ofReal (L ^ d) :=
        mul_comm _ _

/-- **John–Nirenberg `BMO ↪ L^q` moment bound on arbitrary axis-parallel cubes**
(John–Nirenberg 1961, Lemma 1 corollary): for ALL `q : ℕ`, ALL `a : Fin d → ℝ`, and ALL `L > 0`.
Ref: [johnnirenberg1961]. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := exact)]
theorem john_nirenberg_cube_lp_bound {d : ℕ} (a : Fin d → ℝ) {L M_bmo : ℝ}
    (hL : 0 < L) (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ} (hg_int : IntegrableOn g (axisCube a L) volume)
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ → axisCube b ℓ ⊆ axisCube a L →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo)
    (q : ℕ) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    ∫⁻ x in axisCube a L, ENNReal.ofReal (|g x - cubeAvg (axisCube a L) g| ^ q) ≤
      ENNReal.ofReal (3 * (q.factorial : ℝ) * (2 * α / Real.log 2) ^ q) *
        volume (axisCube a L) := by
  intro α
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p : ℝ := Real.log 2 / (2 * α)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt : p < Real.log 2 / α := by
    dsimp [p]; rw [div_lt_div_iff₀ (by positivity) hα_pos]; nlinarith
  have hjn := john_nirenberg_cube_exp_integrable a hL hM hg_int hBMO hp_pos hp_lt
  have hjn3 : ∫⁻ x in axisCube a L,
        ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (axisCube a L) g|)) ≤
      ENNReal.ofReal 3 * volume (axisCube a L) := by
    refine hjn.trans_eq ?_
    congr 2
    have hpα : p * α = Real.log 2 / 2 := by dsimp [p]; field_simp [hα_pos.ne']
    rw [hpα]; field_simp [hlog2.ne']; ring
  have hpt : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (|g x - cubeAvg (axisCube a L) g| ^ q) ≤
        ENNReal.ofReal ((q.factorial : ℝ) * p⁻¹ ^ q) *
          ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (axisCube a L) g|)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_nn : 0 ≤ p * |g x - cubeAvg (axisCube a L) g| := by positivity
    have hterm : (p * |g x - cubeAvg (axisCube a L) g|) ^ q / (q.factorial : ℝ) ≤
        Real.exp (p * |g x - cubeAvg (axisCube a L) g|) := by
      have hsingle : (p * |g x - cubeAvg (axisCube a L) g|) ^ q / (q.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (q + 1),
            (p * |g x - cubeAvg (axisCube a L) g|) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i ↦
          (p * |g x - cubeAvg (axisCube a L) g|) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))
      exact hsingle.trans (Real.sum_le_exp_of_nonneg ht_nn (q + 1))
    have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hmul := mul_le_mul_of_nonneg_left hterm
      (by positivity : 0 ≤ (q.factorial : ℝ) * p⁻¹ ^ q)
    have hlhs : (q.factorial : ℝ) * p⁻¹ ^ q *
        ((p * |g x - cubeAvg (axisCube a L) g|) ^ q / (q.factorial : ℝ)) =
        |g x - cubeAvg (axisCube a L) g| ^ q := by
      rw [mul_pow, inv_pow]
      field_simp [hfact_pos.ne', pow_ne_zero q hp_pos.ne']
    linarith
  calc ∫⁻ x in axisCube a L, ENNReal.ofReal (|g x - cubeAvg (axisCube a L) g| ^ q)
      ≤ ∫⁻ x in axisCube a L, ENNReal.ofReal ((q.factorial : ℝ) * p⁻¹ ^ q) *
          ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (axisCube a L) g|)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((q.factorial : ℝ) * p⁻¹ ^ q) *
          ∫⁻ x in axisCube a L,
            ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (axisCube a L) g|)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((q.factorial : ℝ) * p⁻¹ ^ q) *
          (ENNReal.ofReal 3 * volume (axisCube a L)) := by gcongr
    _ = ENNReal.ofReal (3 * (q.factorial : ℝ) * (2 * α / Real.log 2) ^ q) *
          volume (axisCube a L) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [p]; rw [inv_div]; ring

/-- **John–Nirenberg exponential `L¹` integrability on arbitrary Euclidean balls**
(John–Nirenberg 1961, Lemma 1 on balls `B_R(x₀)`): for ALL `d ≥ 1`, ALL centers `x₀ : Fin d → ℝ`,
ALL radii `R > 0`, and ALL `p ∈ (0, log 2 / α)`, centered at `cubeAvg (euclBall x₀ R) g` itself,
assuming BMO bound `M_bmo` on all axis-parallel subcubes of the circumscribing cube
`axisCube (fun i ↦ x₀ i - R) (2 * R)`.
Adapted from [johnnirenberg1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite johnnirenberg1961 "Lemma 1" (relation := adapted)]
theorem john_nirenberg_ball_exp_integrable {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ)
    {R M_bmo p : ℝ} (hR : 0 < R) (hM : 0 < M_bmo)
    {g : (Fin d → ℝ) → ℝ}
    (hg_int : IntegrableOn g (axisCube (fun i ↦ x₀ i - R) (2 * R)) volume)
    (hBMO : ∀ (b : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      axisCube b ℓ ⊆ axisCube (fun i ↦ x₀ i - R) (2 * R) →
      (volume (axisCube b ℓ)).toReal⁻¹ *
        ∫ x in axisCube b ℓ, |g x - cubeAvg (axisCube b ℓ) g| ≤ M_bmo)
    (hp_pos : 0 < p) (hp_lt : p < Real.log 2 / ((2 : ℝ) ^ (d + 1) * M_bmo)) :
    let α : ℝ := (2 : ℝ) ^ (d + 1) * M_bmo
    let C_shift : ℝ := Real.exp (p * (2 * Real.sqrt (d : ℝ)) ^ d * M_bmo)
    ∫⁻ x in euclBall x₀ R, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg (euclBall x₀ R) g|)) ≤
      ENNReal.ofReal (C_shift * (2 * Real.sqrt (d : ℝ)) ^ d *
        (1 + 2 * (p * α) / (Real.log 2 - p * α))) * volume (euclBall x₀ R) := by
  intro α C_shift
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let a : Fin d → ℝ := fun i ↦ x₀ i - R
  let L : ℝ := 2 * R
  have hL : 0 < L := by dsimp [L]; positivity
  let Q : Set (Fin d → ℝ) := axisCube a L
  let B : Set (Fin d → ℝ) := euclBall x₀ R
  have hB_sub_Q : B ⊆ Q := fun x hx i _ ↦ by
    have hsq : (x i - x₀ i) ^ 2 < R ^ 2 :=
      lt_of_le_of_lt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)) hx
    have habs : |x i - x₀ i| < R := by
      nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
    have hlt := abs_lt.mp habs
    dsimp [a, L]
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  have hvol_B_ge : ENNReal.ofReal ((R / Real.sqrt (d : ℝ)) ^ d) ≤ volume B := by
    let δ : ℝ := R / (2 * Real.sqrt (d : ℝ))
    let boxIn : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Icc (x₀ i - δ) (x₀ i + δ)
    have hsub_in : boxIn ⊆ B := fun x hx ↦ by
      have hc : ∀ i : Fin d, (x i - x₀ i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
        have hi := hx i (Set.mem_univ i)
        have habs : |x i - x₀ i| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
      change euclNormSq (x - x₀) < R ^ 2
      calc euclNormSq (x - x₀) ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hc i
        _ = (d : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
        _ = R ^ 2 / 4 := by
            dsimp [δ]; rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hd_pos.ne']; ring
        _ < R ^ 2 := by nlinarith [sq_pos_of_pos hR]
    calc ENNReal.ofReal ((R / Real.sqrt (d : ℝ)) ^ d)
        = volume boxIn := by
          rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
            Measure.pi_pi]
          have hlen : ∀ i : Fin d, (x₀ i + δ) - (x₀ i - δ) = R / Real.sqrt (d : ℝ) := fun i ↦ by
            dsimp [δ]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']; ring
          simp_rw [Real.volume_Icc, hlen]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity)]
      _ ≤ volume B := measure_mono hsub_in
  have hvol_Q_le : volume Q ≤ ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ d) * volume B := by
    have hprod_eq : (2 * Real.sqrt (d : ℝ)) ^ d * (R / Real.sqrt (d : ℝ)) ^ d = L ^ d := by
      rw [← mul_pow]; congr 1; dsimp [L]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
    calc volume Q = ENNReal.ofReal (L ^ d) := volume_axisCube a hL.le
      _ = ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ d) *
            ENNReal.ofReal ((R / Real.sqrt (d : ℝ)) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity), hprod_eq]
      _ ≤ ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ d) * volume B := by gcongr
  have hvol_B_pos_real : 0 < (volume B).toReal := by
    have hpos : 0 < (R / Real.sqrt (d : ℝ)) ^ d := by positivity
    have hle := ENNReal.toReal_mono
      (lt_of_le_of_lt (measure_mono hB_sub_Q)
        (by rw [volume_axisCube a hL.le]; exact ENNReal.ofReal_lt_top)).ne hvol_B_ge
    rw [ENNReal.toReal_ofReal hpos.le] at hle
    exact lt_of_lt_of_le hpos hle
  have hvol_Q_top : volume Q ≠ ⊤ := by
    rw [volume_axisCube a hL.le]; exact ENNReal.ofReal_ne_top
  have hvol_B_top : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hB_sub_Q) hvol_Q_top.lt_top).ne
  have hshift : |cubeAvg B g - cubeAvg Q g| ≤ (2 * Real.sqrt (d : ℝ)) ^ d * M_bmo := by
    have hdiff_eq : cubeAvg B g - cubeAvg Q g =
        (volume B).toReal⁻¹ * ∫ x in B, (g x - cubeAvg Q g) := by
      unfold cubeAvg
      rw [integral_sub (hg_int.mono_set hB_sub_Q) (integrableOn_const (hs := hvol_B_top)),
        setIntegral_const, smul_eq_mul, Measure.real, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hvol_B_pos_real.ne', one_mul]
    have hdev_Q : IntegrableOn (fun x ↦ |g x - cubeAvg Q g|) Q volume :=
      (hg_int.sub (integrableOn_const (hs := hvol_Q_top))).abs
    have hQ_le : ∫ x in Q, |g x - cubeAvg Q g| ≤ M_bmo * (volume Q).toReal := by
      have hb := hBMO a L hL Subset.rfl
      have hQp := volume_axisCube_pos_real a hL
      have := mul_le_mul_of_nonneg_left hb hQp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hQp.ne', one_mul,
        mul_comm (volume Q).toReal M_bmo] at this
    have hQ_real_le : (volume Q).toReal ≤ (2 * Real.sqrt (d : ℝ)) ^ d * (volume B).toReal := by
      have := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_B_top) hvol_Q_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    calc |cubeAvg B g - cubeAvg Q g|
        = (volume B).toReal⁻¹ * |∫ x in B, (g x - cubeAvg Q g)| := by
          rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_B_pos_real)]
      _ ≤ (volume B).toReal⁻¹ * ∫ x in B, |g x - cubeAvg Q g| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
            (inv_nonneg.mpr hvol_B_pos_real.le)
      _ ≤ (volume B).toReal⁻¹ * ∫ x in Q, |g x - cubeAvg Q g| :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hdev_Q (Eventually.of_forall fun _ ↦ abs_nonneg _)
              hB_sub_Q.eventuallyLE) (inv_nonneg.mpr hvol_B_pos_real.le)
      _ ≤ (volume B).toReal⁻¹ * (M_bmo * (volume Q).toReal) :=
          mul_le_mul_of_nonneg_left hQ_le (inv_nonneg.mpr hvol_B_pos_real.le)
      _ ≤ (volume B).toReal⁻¹ * (M_bmo * ((2 * Real.sqrt (d : ℝ)) ^ d * (volume B).toReal)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ_real_le hM.le) (inv_nonneg.mpr hvol_B_pos_real.le)
      _ = (2 * Real.sqrt (d : ℝ)) ^ d * M_bmo := by
          field_simp [hvol_B_pos_real.ne']
  have hjn_Q := john_nirenberg_cube_exp_integrable a hL hM hg_int hBMO hp_pos hp_lt
  calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg B g|))
      ≤ ∫⁻ x in B, ENNReal.ofReal C_shift *
          ENNReal.ofReal (Real.exp (p * |g x - cubeAvg Q g|)) := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |g x - cubeAvg B g| ≤ |g x - cubeAvg Q g| + |cubeAvg B g - cubeAvg Q g| := by
          have h := abs_add_le (g x - cubeAvg Q g) (cubeAvg Q g - cubeAvg B g)
          rw [sub_add_sub_cancel, abs_sub_comm (cubeAvg Q g) (cubeAvg B g)] at h
          exact h
        have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hshift _)) hp_pos.le
        linarith
    _ = ENNReal.ofReal C_shift *
          ∫⁻ x in B, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg Q g|)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C_shift *
          ∫⁻ x in Q, ENNReal.ofReal (Real.exp (p * |g x - cubeAvg Q g|)) := by
        gcongr
    _ ≤ ENNReal.ofReal C_shift *
          (ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) * volume Q) := by gcongr
    _ ≤ ENNReal.ofReal C_shift *
          (ENNReal.ofReal (1 + 2 * (p * α) / (Real.log 2 - p * α)) *
            (ENNReal.ofReal ((2 * Real.sqrt (d : ℝ)) ^ d) * volume B)) := by gcongr
    _ = ENNReal.ofReal (C_shift * (2 * Real.sqrt (d : ℝ)) ^ d *
          (1 + 2 * (p * α) / (Real.log 2 - p * α))) * volume B := by
        have hpos1 : 0 ≤ C_shift := (Real.exp_pos _).le
        have hpos2 : 0 ≤ (2 * Real.sqrt (d : ℝ)) ^ d := by positivity
        have hden : 0 < Real.log 2 - p * α := by
          have := (lt_div_iff₀ (by dsimp [α]; positivity : 0 < α)).mp hp_lt; linarith
        have hpos3 : 0 ≤ 1 + 2 * (p * α) / (Real.log 2 - p * α) := by positivity
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hpos1,
          ← ENNReal.ofReal_mul (mul_nonneg hpos1 hpos3)]
        congr 2; ring

end GeneralCubeAndBallJohnNirenberg

section GiaquintaAndSmallP0

/-- **Giaquinta iteration lemma (Giaquinta 1983, Lemma 3.1 / Giusti, Lemma 6.1)**:
for ANY `0 ≤ θ < 1`, `0 < γ`, `0 ≤ A`, `0 ≤ B`, `r₀ ≤ R₀`, and any bounded nonnegative
`φ : ℝ → ℝ` on `[r₀, R₀]` satisfying `φ r ≤ θ * φ s + A * (s - r)^(-γ) + B` (`r₀ ≤ r < s ≤ R₀`),
gives `φ r ≤ ((θ + 1) / (1 - θ)) * (1 - ((θ + 1) / 2)^(γ⁻¹))^(-γ) * (A * (R₀ - r)^(-γ) + B)`.
Ref: [giaquinta1983]. -/
@[main_result, cite giaquinta1983 "Chapter V, Lemma 3.1" (relation := exact)]
theorem giaquinta_iteration_lemma {θ γ A B r₀ R₀ : ℝ} {φ : ℝ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∃ M : ℝ, ∀ t ∈ Icc r₀ R₀, 0 ≤ φ t ∧ φ t ≤ M)
    (hstep : ∀ r s, r₀ ≤ r → r < s → s ≤ R₀ →
      φ r ≤ θ * φ s + A * (s - r) ^ (-γ) + B) :
    let τ : ℝ := ((θ + 1) / 2) ^ γ⁻¹
    let C : ℝ := ((θ + 1) / (1 - θ)) * (1 - τ) ^ (-γ)
    ∀ r ∈ Ico r₀ R₀, φ r ≤ C * (A * (R₀ - r) ^ (-γ) + B) := by
  intro τ C r hr
  obtain ⟨M, hM⟩ := hbd
  have hθ1_pos : 0 < (θ + 1) / 2 := by linarith
  have hθ1_lt1 : (θ + 1) / 2 < 1 := by linarith
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hθ1_pos _
  have hτ_lt1 : τ < 1 := Real.rpow_lt_one hθ1_pos.le hθ1_lt1 (inv_pos.mpr hγ)
  have h1τ_pos : 0 < 1 - τ := by linarith
  have hτγ : τ ^ γ = (θ + 1) / 2 := by
    dsimp [τ]; rw [← Real.rpow_mul hθ1_pos.le, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  let ρ : ℝ := θ * τ ^ (-γ)
  have hρ_eq : ρ = 2 * θ / (θ + 1) := by
    dsimp [ρ]; rw [Real.rpow_neg hτ_pos.le, hτγ]; field_simp [(by linarith : θ + 1 ≠ 0)]
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; positivity
  have hρ_lt1 : ρ < 1 := by rw [hρ_eq, div_lt_one (by linarith)]; linarith
  have hR_pos : 0 < R₀ - r := sub_pos.mpr hr.2
  have hτ_neg_ge1 : 1 ≤ τ ^ (-γ) := by
    rw [Real.rpow_neg hτ_pos.le, hτγ]
    exact (one_le_inv₀ hθ1_pos).mpr hθ1_lt1.le
  let s : ℕ → ℝ := fun k ↦ R₀ - τ ^ k * (R₀ - r)
  have hs0 : s 0 = r := by dsimp [s]; ring
  have hs_mem : ∀ k : ℕ, s k ∈ Ico r₀ R₀ := fun k ↦ by
    have hpow_le : τ ^ k ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt1.le
    have hpow_pos : 0 < τ ^ k := pow_pos hτ_pos k
    exact ⟨by dsimp [s]; nlinarith [hr.1], by dsimp [s]; nlinarith⟩
  have hs_gap : ∀ k : ℕ, s (k + 1) - s k = (1 - τ) * (R₀ - r) * τ ^ k := fun k ↦ by
    dsimp [s]; ring
  have hs_lt : ∀ k : ℕ, s k < s (k + 1) := fun k ↦ by
    have : 0 < (1 - τ) * (R₀ - r) * τ ^ k := by positivity
    linarith [hs_gap k]
  let K0 : ℝ := A * ((1 - τ) * (R₀ - r)) ^ (-γ) + B
  have hK0_nn : 0 ≤ K0 := by dsimp [K0]; positivity
  have hind : ∀ k : ℕ,
      φ r ≤ θ ^ k * φ (s k) + K0 * ∑ j ∈ Finset.range k, ρ ^ j := by
    intro k
    induction k with
    | zero => simp [hs0]
    | succ k ih =>
      have hst := hstep (s k) (s (k + 1)) (hs_mem k).1 (hs_lt k) (hs_mem (k + 1)).2.le
      have hpow_eq : (s (k + 1) - s k) ^ (-γ) =
          ((1 - τ) * (R₀ - r)) ^ (-γ) * (τ ^ (-γ)) ^ k := by
        rw [hs_gap k, Real.mul_rpow (by positivity) (pow_nonneg hτ_pos.le k),
          ← Real.rpow_natCast τ k, ← Real.rpow_mul hτ_pos.le,
          mul_comm (k : ℝ) (-γ), Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
      have hB_le : B ≤ B * (τ ^ (-γ)) ^ k := by
        have : 1 ≤ (τ ^ (-γ)) ^ k := one_le_pow₀ hτ_neg_ge1
        nlinarith
      have hterm : A * (s (k + 1) - s k) ^ (-γ) + B ≤ K0 * (τ ^ (-γ)) ^ k := by
        rw [hpow_eq]; dsimp [K0]
        have heq : (A * ((1 - τ) * (R₀ - r)) ^ (-γ) + B) * (τ ^ (-γ)) ^ k =
            A * (((1 - τ) * (R₀ - r)) ^ (-γ) * (τ ^ (-γ)) ^ k) + B * (τ ^ (-γ)) ^ k := by ring
        linarith
      have hstep_le : θ * φ (s (k + 1)) + A * (s (k + 1) - s k) ^ (-γ) + B ≤
          θ * φ (s (k + 1)) + K0 * (τ ^ (-γ)) ^ k := by linarith [hterm]
      have hmul := mul_le_mul_of_nonneg_left (hst.trans hstep_le) (pow_nonneg hθ0 k)
      have hρk : θ ^ k * (K0 * (τ ^ (-γ)) ^ k) = K0 * ρ ^ k := by
        dsimp [ρ]; rw [mul_pow]; ring
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      linarith [ih, hmul, hρk]
  have hsum_le : ∀ k : ℕ, ∑ j ∈ Finset.range k, ρ ^ j ≤ (θ + 1) / (1 - θ) := fun k ↦ by
    have hg := geom_partial_sum_eq ρ k
    have h1ρ : 0 < 1 - ρ := by linarith
    have hpow_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_nn k
    have hle : ∑ j ∈ Finset.range k, ρ ^ j ≤ (1 - ρ)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left
        (show (1 - ρ) * ∑ j ∈ Finset.range k, ρ ^ j ≤ 1 by linarith) (inv_nonneg.mpr h1ρ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1ρ.ne', one_mul, mul_one] at hm
    have heq : (1 - ρ)⁻¹ = (θ + 1) / (1 - θ) := by
      rw [hρ_eq, show 1 - 2 * θ / (θ + 1) = (1 - θ) / (θ + 1) by
        field_simp [(by linarith : θ + 1 ≠ 0)]; ring, inv_div]
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ θ ^ k * M + K0 * ((θ + 1) / (1 - θ))) atTop
      (𝓝 (K0 * ((θ + 1) / (1 - θ)))) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M
    simpa only [zero_mul, zero_add] using h0.add tendsto_const_nhds
  have hbound : φ r ≤ ((θ + 1) / (1 - θ)) * K0 := by
    have hle := ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      have hM_k := (hM (s k) ⟨(hs_mem k).1, (hs_mem k).2.le⟩).2
      have h1 := mul_le_mul_of_nonneg_left hM_k (pow_nonneg hθ0 k)
      have h2 := mul_le_mul_of_nonneg_left (hsum_le k) hK0_nn
      exact (hind k).trans (add_le_add h1 h2))
    have hcomm : K0 * ((θ + 1) / (1 - θ)) = ((θ + 1) / (1 - θ)) * K0 := mul_comm _ _
    linarith [hle, hcomm]
  have h1τ_ge1 : 1 ≤ (1 - τ) ^ (-γ) := by
    rw [Real.rpow_neg h1τ_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1τ_pos γ)).mpr
      (Real.rpow_le_one h1τ_pos.le (by linarith) hγ.le)
  have hK0_rw : K0 = (1 - τ) ^ (-γ) * (A * (R₀ - r) ^ (-γ)) + B := by
    dsimp [K0]; rw [Real.mul_rpow h1τ_pos.le hR_pos.le]; ring
  rw [hK0_rw] at hbound
  dsimp [C]
  have hc_pos : 0 ≤ (θ + 1) / (1 - θ) := by positivity
  nlinarith [mul_nonneg hc_pos (mul_nonneg hB (sub_nonneg.mpr h1τ_ge1))]

/-- **De Giorgi–Nash–Moser `L^{p₀} → L^∞` local boundedness for ALL `p₀ > 0`**
(Gilbarg–Trudinger Theorem 8.17 — extending `DeGiorgiMoserIteration.moser_local_boundedness_ball`
to ALL `p₀ ∈ (0, 2]` via `giaquinta_iteration_lemma` + weighted AM–GM)!
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.17" (relation := adapted)]
theorem moser_sup_bound_small_p0 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam p₀ R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 2) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hsub : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    let d : ℝ := (n + 3 : ℕ)
    let C₁ : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let C₂ : ℝ := C₁ ^ (d / 4) * (4 : ℝ) ^ (d * (d - 2) / 8)
    let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (d / p₀)⁻¹
    let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(d / p₀))
    let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (d / p₀)
    ∀ x ∈ euclBall x₀ (R / 2),
      ENNReal.ofReal (u x) ≤
        ENNReal.ofReal (C_sup * R ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀) ^ p₀⁻¹ := by
  intro d C₁ C₂ τ C_g C_sup
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  have hC₂_pos : 0 < C₂ := by dsimp [C₂, C₁]; positivity
  have hC_g_pos : 0 < C_g := by
    have hτ_lt1 : τ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
    dsimp [C_g]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  -- Helper: pointwise `p₀ = 2` Moser bound on any ball `euclBall x δ` by continuity of `u`.
  have hpt2 : ∀ (x : Fin (n + 3) → ℝ) (δ : ℝ), 0 < δ →
      ENNReal.ofReal (u x) ≤
        ENNReal.ofReal (C₂ * δ ^ (-d / 2)) *
          (∫⁻ y in euclBall x δ, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
    fun x δ hδ ↦ by
      have hae := moser_local_boundedness_ball x hlam hLam (p₀ := 2) le_rfl hδ
        hA_meas hA_ell hA_bd hu hu_nn hsub
      set rhs : ℝ≥0∞ := ENNReal.ofReal (C₂ * δ ^ (-d / 2)) *
        (∫⁻ y in euclBall x δ, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      have hrhs_ae : ∀ᵐ z ∂(volume.restrict (euclBall x (δ / 2))),
          ENNReal.ofReal (u z) ≤ rhs := by
        filter_upwards [hae] with z hz
        refine hz.trans_eq ?_
        dsimp only [rhs, C₂, C₁, d]; norm_num
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {z | rhs < ENNReal.ofReal (u z) ∧ z ∈ euclBall x (δ / 2)} :=
        (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hu.continuous)).inter
          (isOpen_euclBall x (δ / 2))
      have hx_mem : x ∈ {z | rhs < ENNReal.ofReal (u z) ∧ z ∈ euclBall x (δ / 2)} :=
        ⟨hlt, by
          change euclNormSq (x - x) < (δ / 2) ^ 2
          simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, Finset.sum_const_zero]
          exact sq_pos_of_pos (by linarith)⟩
      have hpos := hopen.measure_pos volume ⟨x, hx_mem⟩
      have hnull := ae_iff.mp hrhs_ae
      rw [Measure.restrict_apply' (isOpen_euclBall x (δ / 2)).measurableSet] at hnull
      have hzero : volume {z | rhs < ENNReal.ofReal (u z) ∧ z ∈ euclBall x (δ / 2)} = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hnull
        exact ⟨not_le.mpr hz.1, hz.2⟩
      exact hpos.ne' hzero
  -- Check `I₀ = ∫⁻_{B_R(x₀)} u^{p₀} < ⊤` (`u` is continuous on compact `closedBall x₀ R`).
  have hI0_ne_top : ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀ ≠ ⊤ := by
    have hsub_cb : euclBall x₀ R ⊆ Metric.closedBall x₀ R := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]; intro i
      have hsq : (y i - x₀ i) ^ 2 ≤ R ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j - x₀ j)) (Finset.mem_univ i)).trans hy.le
      rw [Real.dist_eq]; nlinarith [sq_abs (y i - x₀ i), abs_nonneg (y i - x₀ i)]
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    have hvol_lt : volume (Metric.closedBall x₀ R) < ⊤ :=
      (isCompact_closedBall x₀ R).measure_lt_top
    refine (lt_of_le_of_lt (b := ENNReal.ofReal M ^ p₀ * volume (Metric.closedBall x₀ R)) ?_
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp₀.le ENNReal.ofReal_ne_top) hvol_lt)).ne
    calc ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀
        ≤ ∫⁻ y in Metric.closedBall x₀ R, ENNReal.ofReal (u y) ^ p₀ := lintegral_mono_set hsub_cb
      _ ≤ ∫⁻ _y in Metric.closedBall x₀ R, ENNReal.ofReal M ^ p₀ :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono fun y hy ↦
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
              ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy))) hp₀.le)
      _ = ENNReal.ofReal M ^ p₀ * volume (Metric.closedBall x₀ R) := setLIntegral_const _ _
  set I₀ : ℝ := (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀).toReal
  have hI0_eq : ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀ = ENNReal.ofReal I₀ :=
    (ENNReal.ofReal_toReal hI0_ne_top).symm
  -- Define `φ t := sSup (u '' euclBall x₀ t)` on `[R/2, R]`.
  let φ : ℝ → ℝ := fun t ↦ sSup (u '' euclBall x₀ t)
  obtain ⟨M_u, hM_u⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  have hsub_cb : ∀ t, 0 ≤ t → t ≤ R → euclBall x₀ t ⊆ Metric.closedBall x₀ R :=
    fun t ht0 ht y hy ↦ by
      rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]; intro i
      have hsq : (y i - x₀ i) ^ 2 ≤ R ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j - x₀ j)) (Finset.mem_univ i)).trans
          (hy.le.trans (pow_le_pow_left₀ ht0 ht 2))
      rw [Real.dist_eq]; nlinarith [sq_abs (y i - x₀ i), abs_nonneg (y i - x₀ i)]
  have hbd_u : ∀ t ∈ Icc (R / 2) R, ∀ y ∈ euclBall x₀ t, u y ≤ M_u := fun t ht y hy ↦
    (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hM_u y (hsub_cb t (by linarith [ht.1]) ht.2 hy))
  have hbdd_above : ∀ t ∈ Icc (R / 2) R, BddAbove (u '' euclBall x₀ t) := fun t ht ↦
    ⟨M_u, by rintro _ ⟨y, hy, rfl⟩; exact hbd_u t ht y hy⟩
  have hx0_mem : ∀ t : ℝ, 0 < t → x₀ ∈ euclBall x₀ t := fun t ht ↦ by
    change euclNormSq (x₀ - x₀) < t ^ 2
    simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact sq_pos_of_pos ht
  have hφ_bd : ∀ t ∈ Icc (R / 2) R, 0 ≤ φ t ∧ φ t ≤ M_u := fun t ht ↦
    ⟨(hu_nn x₀).trans (le_csSup (hbdd_above t ht) ⟨x₀, hx0_mem t (by linarith [ht.1]), rfl⟩),
     csSup_le ⟨u x₀, x₀, hx0_mem t (by linarith [ht.1]), rfl⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact hbd_u t ht y hy)⟩
  -- Handle `p₀ = 2` directly from `hpt2` or uniformly via Giaquinta (`p₀ < 2`).
  have hφ_half : φ (R / 2) ≤ C_sup * R ^ (-d / p₀) * I₀ ^ p₀⁻¹ := by
    rcases eq_or_lt_of_le hp₀_le with rfl | hp₀_lt2
    · have hle_r : ∀ x ∈ euclBall x₀ (R / 2), u x ≤ C_sup * R ^ (-d / 2) * I₀ ^ (2 : ℝ)⁻¹ :=
        fun x hx ↦ by
          have hball_sub : euclBall x (R / 2) ⊆ euclBall x₀ R := fun y hy ↦ by
            have htri : Real.sqrt (euclNormSq (y - x₀)) ≤
                Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀)) := by
              have hsq : euclNormSq (y - x₀) ≤
                  (Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y - x) (x - x₀)
                have hdot_le : ∑ i, (y i - x i) * (x i - x₀ i) ≤
                    Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀)) := by
                  have h1 : (∑ i, (y i - x i) * (x i - x₀ i)) ^ 2 ≤
                      (Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _),
                      Real.sq_sqrt (euclNormSq_nonneg _)]
                    exact hcs
                  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
                    (by rwa [sq_abs]))
                have hexp : euclNormSq (y - x₀) =
                    euclNormSq (y - x) + euclNormSq (x - x₀) +
                      2 * ∑ i, (y i - x i) * (x i - x₀ i) := by
                  unfold euclNormSq
                  simp_rw [Pi.sub_apply]
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ ↦ by ring
                rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _),
                  Real.sq_sqrt (euclNormSq_nonneg _)]
                linarith
              exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
            have h1 : Real.sqrt (euclNormSq (y - x)) < R / 2 :=
              (Real.sqrt_lt' (by linarith)).mpr hy
            have h2 : Real.sqrt (euclNormSq (x - x₀)) < R / 2 :=
              (Real.sqrt_lt' (by linarith)).mpr hx
            have h3 : Real.sqrt (euclNormSq (y - x₀)) < R := by linarith
            change euclNormSq (y - x₀) < R ^ 2
            have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
          have h := hpt2 x (R / 2) (by linarith)
          have hmono := lintegral_mono_set (μ := volume)
            (f := fun y ↦ ENNReal.ofReal (u y) ^ (2 : ℝ)) hball_sub
          have h1 : ENNReal.ofReal (u x) ≤
              ENNReal.ofReal (C₂ * (R / 2) ^ (-d / 2)) * ENNReal.ofReal I₀ ^ (2 : ℝ)⁻¹ :=
            h.trans (mul_le_mul_of_nonneg_left
              (ENNReal.rpow_le_rpow (hmono.trans_eq hI0_eq) (by positivity)) zero_le)
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul (by positivity)] at h1
          have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
          have hhalf : (R / 2) ^ (-d / 2) = (2 : ℝ) ^ (d / 2) * R ^ (-d / 2) := by
            rw [div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            ring_nf
          have hC_ge : 1 ≤ C_g := by
            have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
            have hτ_lt1 : τ < 1 :=
              Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
            have h1τ : 1 ≤ (1 - τ) ^ (-(d / 2)) := by
              rw [Real.rpow_neg (by linarith)]
              exact (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
                (Real.rpow_le_one (by linarith) (by linarith) (by positivity))
            dsimp [C_g]; nlinarith
          have hsup_ge : C₂ * (2 : ℝ) ^ (d / 2) ≤ C_sup := by
            dsimp [C_sup]; norm_num
            have hmul := mul_le_mul_of_nonneg_right hC_ge
              (by positivity : 0 ≤ C₂ * (2 : ℝ) ^ (d / 2))
            linarith
          rw [hhalf] at hr
          exact hr.trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsup_ge (by positivity)) (by positivity))
      exact csSup_le ⟨u x₀, x₀, by
          change euclNormSq (x₀ - x₀) < (R / 2) ^ 2
          simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, Finset.sum_const_zero]
          exact sq_pos_of_pos (by linarith), rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hle_r x hx)
    · -- `0 < p₀ < 2`: apply `giaquinta_iteration_lemma` with `θ = 1/2, γ = d / p₀, B = 0`!
      let A_g : ℝ := (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I₀ ^ p₀⁻¹
      have hA_g_nn : 0 ≤ A_g := by dsimp [A_g]; positivity
      have hstep : ∀ r s, R / 2 ≤ r → r < s → s ≤ R →
          φ r ≤ (1 / 2 : ℝ) * φ s + A_g * (s - r) ^ (-(d / p₀)) + 0 := fun r s hr0 hrs hsR ↦ by
        let δ : ℝ := s - r
        have hδ_pos : 0 < δ := sub_pos.mpr hrs
        have hφs_nn : 0 ≤ φ s := (hφ_bd s ⟨by linarith, hsR⟩).1
        have hpt_r : ∀ x ∈ euclBall x₀ r,
            u x ≤ (1 / 2 : ℝ) * φ s + A_g * δ ^ (-(d / p₀)) := fun x hx ↦ by
          have hball_sub : euclBall x δ ⊆ euclBall x₀ s := fun y hy ↦ by
            have hsq : euclNormSq (y - x₀) ≤
                (Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y - x) (x - x₀)
              have hdot_le : ∑ i, (y i - x i) * (x i - x₀ i) ≤
                  Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀)) := by
                have h1 : (∑ i, (y i - x i) * (x i - x₀ i)) ^ 2 ≤
                    (Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _),
                    Real.sq_sqrt (euclNormSq_nonneg _)]
                  exact hcs
                exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
                  (by rwa [sq_abs]))
              have hexp : euclNormSq (y - x₀) =
                  euclNormSq (y - x) + euclNormSq (x - x₀) +
                    2 * ∑ i, (y i - x i) * (x i - x₀ i) := by
                unfold euclNormSq; simp_rw [Pi.sub_apply]
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _),
                Real.sq_sqrt (euclNormSq_nonneg _)]
              linarith
            have h1 : Real.sqrt (euclNormSq (y - x)) < δ := (Real.sqrt_lt' hδ_pos).mpr hy
            have h2 : Real.sqrt (euclNormSq (x - x₀)) < r :=
              (Real.sqrt_lt' (by linarith)).mpr hx
            have h3 : Real.sqrt (euclNormSq (y - x₀)) < s := by
              calc Real.sqrt (euclNormSq (y - x₀))
                  ≤ Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀)) :=
                    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
                _ < δ + r := add_lt_add h1 h2
                _ = s := by dsimp [δ]; ring
            change euclNormSq (y - x₀) < s ^ 2
            have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
          have hs_sub_R : euclBall x₀ s ⊆ euclBall x₀ R := fun y hy ↦
            lt_of_lt_of_le hy (pow_le_pow_left₀ (by linarith) hsR 2)
          have hL2_le : ∫⁻ y in euclBall x δ, ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
              ENNReal.ofReal (φ s ^ (2 - p₀) * I₀) := by
            calc ∫⁻ y in euclBall x δ, ENNReal.ofReal (u y) ^ (2 : ℝ)
                ≤ ∫⁻ y in euclBall x₀ s, ENNReal.ofReal (u y) ^ (2 : ℝ) :=
                  lintegral_mono_set hball_sub
              _ ≤ ∫⁻ y in euclBall x₀ s,
                    ENNReal.ofReal (φ s) ^ (2 - p₀) * ENNReal.ofReal (u y) ^ p₀ :=
                  lintegral_mono_ae ((ae_restrict_mem (isOpen_euclBall x₀ s).measurableSet).mono
                    fun y hy ↦ by
                      have huy_le : u y ≤ φ s :=
                        le_csSup (hbdd_above s ⟨by linarith, hsR⟩) ⟨y, hy, rfl⟩
                      have h2mp0 : 0 ≤ 2 - p₀ := by linarith [hp₀_lt2]
                      have hsplit : ENNReal.ofReal (u y) ^ (2 : ℝ) =
                          ENNReal.ofReal (u y) ^ (2 - p₀) * ENNReal.ofReal (u y) ^ p₀ := by
                        rw [← ENNReal.rpow_add_of_nonneg _ _ h2mp0 hp₀.le]
                        congr 1; ring
                      rw [hsplit]
                      exact mul_le_mul_of_nonneg_right
                        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huy_le) h2mp0)
                        zero_le)
              _ = ENNReal.ofReal (φ s) ^ (2 - p₀) *
                    ∫⁻ y in euclBall x₀ s, ENNReal.ofReal (u y) ^ p₀ :=
                  lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
                    ENNReal.ofReal_ne_top)
              _ ≤ ENNReal.ofReal (φ s) ^ (2 - p₀) * ENNReal.ofReal I₀ := by
                  rw [← hI0_eq]; gcongr
              _ = ENNReal.ofReal (φ s ^ (2 - p₀) * I₀) := by
                  rw [ENNReal.ofReal_rpow_of_nonneg hφs_nn (by linarith),
                    ← ENNReal.ofReal_mul (Real.rpow_nonneg hφs_nn _)]
          have hux_le : u x ≤ C₂ * δ ^ (-d / 2) * (φ s ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ := by
            have h1 : ENNReal.ofReal (u x) ≤
                ENNReal.ofReal (C₂ * δ ^ (-d / 2)) *
                  ENNReal.ofReal (φ s ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ :=
              (hpt2 x δ hδ_pos).trans
                (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hL2_le (by positivity)) zero_le)
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)] at h1
            exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
          -- Weighted AM–GM: `X^η * Y^(1 - η) ≤ η X + (1 - η) Y ≤ X + Y` (`η = (2 - p₀) / 2`).
          let η : ℝ := (2 - p₀) / 2
          have hη0 : 0 < η := by dsimp [η]; linarith
          have hη1 : 0 < 1 - η := by dsimp [η]; linarith
          have h1η_eq : 1 - η = p₀ / 2 := by dsimp [η]; ring
          let X : ℝ := (1 / 2 : ℝ) * φ s
          let Y : ℝ := A_g * δ ^ (-(d / p₀))
          have hX_nn : 0 ≤ X := by dsimp [X]; positivity
          have hY_nn : 0 ≤ Y := by dsimp [Y]; positivity
          have hamgm := Real.geom_mean_le_arith_mean2_weighted hη0.le hη1.le hX_nn hY_nn
            (add_sub_cancel η 1)
          have hlhs_eq : X ^ η * Y ^ (1 - η) =
              C₂ * δ ^ (-d / 2) * (φ s ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ := by
            have hI0_nn : 0 ≤ I₀ := ENNReal.toReal_nonneg
            dsimp [X, Y, A_g]
            rw [Real.mul_rpow (by norm_num) hφs_nn,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ_pos.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hI0_nn _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hC₂_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hφs_nn _) hI0_nn]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul hC₂_pos.le,
              ← Real.rpow_mul hI0_nn,
              ← Real.rpow_mul hδ_pos.le,
              ← Real.rpow_mul hφs_nn]
            have h2_c : (1 / 2 : ℝ) ^ η * (2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η)) = 1 := by
              rw [h1η_eq, show (2 - p₀) / p₀ * (p₀ / 2) = η by
                  dsimp [η]; field_simp [hp₀.ne'],
                one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
            have hC_e : 2 / p₀ * (1 - η) = 1 := by rw [h1η_eq]; field_simp [hp₀.ne']
            have hI_e : p₀⁻¹ * (1 - η) = (2 : ℝ)⁻¹ := by rw [h1η_eq]; field_simp [hp₀.ne']
            have hδ_e : -(d / p₀) * (1 - η) = -d / 2 := by rw [h1η_eq]; field_simp [hp₀.ne']
            have hφ_e : (2 - p₀) * (2 : ℝ)⁻¹ = η := by dsimp [η]; ring
            rw [hC_e, hI_e, hδ_e, hφ_e, Real.rpow_one]
            calc (1 / 2 : ℝ) ^ η * φ s ^ η *
                  ((2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η)) * C₂ * I₀ ^ (2 : ℝ)⁻¹ * δ ^ (-d / 2))
                = ((1 / 2 : ℝ) ^ η * (2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η))) *
                    (C₂ * δ ^ (-d / 2) * (φ s ^ η * I₀ ^ (2 : ℝ)⁻¹)) := by ring
              _ = C₂ * δ ^ (-d / 2) * (φ s ^ η * I₀ ^ (2 : ℝ)⁻¹) := by rw [h2_c, one_mul]
          have hlin : η * X + (1 - η) * Y ≤ X + Y := by nlinarith
          dsimp only [X, Y] at hamgm hlin
          linarith [hux_le, hlhs_eq, hamgm, hlin]
        have hsup : φ r ≤ (1 / 2 : ℝ) * φ s + A_g * δ ^ (-(d / p₀)) :=
          csSup_le ⟨u x₀, x₀, hx0_mem r (by linarith), rfl⟩
            (by rintro _ ⟨x, hx, rfl⟩; exact hpt_r x hx)
        linarith
      have hgi := giaquinta_iteration_lemma (θ := 1 / 2) (γ := d / p₀) (A := A_g) (B := 0)
        (r₀ := R / 2) (R₀ := R) (φ := φ)
        (by norm_num) (by norm_num) (by positivity) hA_g_nn le_rfl ⟨M_u, hφ_bd⟩ hstep
        (R / 2) ⟨le_rfl, by linarith⟩
      rw [add_zero, show R - R / 2 = R / 2 by ring,
        show (R / 2) ^ (-(d / p₀)) = R ^ (-(d / p₀)) * (2 : ℝ) ^ (d / p₀) by
          rw [div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num),
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]] at hgi
      have hrew : C_g * (A_g * (R ^ (-(d / p₀)) * (2 : ℝ) ^ (d / p₀))) =
          C_sup * R ^ (-d / p₀) * I₀ ^ p₀⁻¹ := by
        dsimp [C_sup, A_g, C_g]
        rw [show -(d / p₀) = -d / p₀ by ring]; ring
      exact hgi.trans_eq hrew
  intro x hx
  have hux : u x ≤ φ (R / 2) := le_csSup (hbdd_above (R / 2) ⟨le_rfl, by linarith⟩) ⟨x, hx, rfl⟩
  rw [hI0_eq, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hp₀.le),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hux.trans hφ_half)

end GiaquintaAndSmallP0

section ZeroHBMOHarnack

/-- **Zero-`hbmo` full De Giorgi–Nash–Moser Harnack inequality (Gilbarg–Trudinger Theorem 8.20)**
for ALL `d = n + 3 ≥ 3`, measurable discontinuous non-symmetric uniformly elliptic `A`, and ANY
strictly positive `C¹` weak solution `u` of `-div(A ∇u) = 0` on `ℝ^d`:
fuses `log_supersol_bmo_l2_box` + Cauchy–Schwarz + `john_nirenberg_exp_integrable` +
`moser_sup_bound_small_p0` + `moser_inf_bound_ball` + `exp_bmo_crossover` to eliminate `hbmo`
COMPLETELY!
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_full_harnack_zero_hbmo {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    let d : ℝ := (n + 3 : ℕ)
    let M₂ : ℝ := (18 / d) * (4 * Real.sqrt d) ^ (n + 3) * (Lam / lam) ^ 2
    let α : ℝ := (2 : ℝ) ^ (n + 4) * Real.sqrt M₂
    let p₀ : ℝ := Real.log 2 / (2 * α)
    let M_c : ℝ := 3 * (2 * Real.sqrt d) ^ (n + 3)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    let C₂ : ℝ := cS ^ (d / 4) * (4 : ℝ) ^ (d * (d - 2) / 8)
    let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (d / p₀)⁻¹
    let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(d / p₀))
    let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (d / p₀)
    let C_inf : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
    let C_H : ℝ := C_sup * C_inf * ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀)
    let x₀ : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
    ∀ x ∈ euclBall x₀ (1 / 4), ∀ y ∈ euclBall x₀ (1 / 4), u x ≤ C_H * u y := by
  intro d M₂ α p₀ M_c cS cI C₂ τ C_g C_sup C_inf C_H x₀
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hM_bmo_pos : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le2 : p₀ ≤ 2 := by
    have h4sqrt : 1 ≤ 4 * Real.sqrt d := by
      have : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hratio_ge : 1 ≤ Lam / lam := by
      rw [one_le_div hlam]
      have h := hA_ell 0 (Pi.single 0 1)
      have hsq1 : euclNormSq (Pi.single (0 : Fin (n + 3)) (1 : ℝ)) = 1 := by
        unfold euclNormSq
        rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
          (fun hm ↦ absurd (Finset.mem_univ 0) hm)]; simp
      have hdot_le : dotProduct (A 0 *ᵥ Pi.single 0 1) (Pi.single 0 1) ≤ Lam :=
        (le_abs_self _).trans ((matrix_dot_abs_le hLam.le hA_bd 0 _ _).trans_eq (by
          rw [hsq1, Real.sqrt_one, mul_one, mul_one]))
      rw [hsq1, mul_one] at h; linarith
    have hM₂_ge : 1 ≤ M₂ := by
      have h1 : (18 / d) * (4 * Real.sqrt d) ^ (n + 3) ≥ 1 := by
        have h3 : (4 * Real.sqrt d) ^ 3 ≤ (4 * Real.sqrt d) ^ (n + 3) :=
          pow_le_pow_right₀ h4sqrt (by omega)
        have hcb : (4 * Real.sqrt d) ^ 3 = 64 * d * Real.sqrt d := by
          rw [mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num,
            show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
            Real.sq_sqrt hd_pos.le]; ring
        have hs1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        rw [hcb] at h3
        have : (18 / d) * (64 * d * Real.sqrt d) = 1152 * Real.sqrt d := by
          field_simp [hd_pos.ne']; ring
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 18 / d)]
      dsimp [M₂]
      have hsq : 1 ≤ (Lam / lam) ^ 2 := by nlinarith
      nlinarith
    have hsqM : 1 ≤ Real.sqrt M₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₂_ge
    have hα_ge : 1 ≤ α := by
      dsimp [α]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := one_le_pow₀ (by norm_num); nlinarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [p₀]; rw [div_le_iff₀ (by positivity)]; linarith
  -- 1. Dyadic `L¹` BMO bound for `log u` on every dyadic cube via `log_supersol_bmo_l2_box` + CS!
  have hlog_c1 : ContDiff ℝ 1 (fun x ↦ Real.log (u x)) := contDiff_pos_log hu hu_pos
  have hBMO : ∀ (k : ℕ) (idx : Fin (n + 3) → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx,
          |Real.log (u x) - cubeAvg (dyadicCube k idx) (fun y ↦ Real.log (u y))|
        ≤ Real.sqrt M₂ := fun k idx ↦ by
    let L : ℝ := 1 / (2 : ℝ) ^ k
    have hL_pos : 0 < L := by positivity
    let cQ : Fin (n + 3) → ℝ := fun i ↦ ((idx i).1 : ℝ) / (2 : ℝ) ^ k + L / 2
    let a : Fin (n + 3) → ℝ := fun i ↦ cQ i - L / 2
    let b : Fin (n + 3) → ℝ := fun i ↦ cQ i + L / 2
    have hQ_ae : dyadicCube k idx =ᵐ[volume] pwBox a b := by
      have ha_eq : ∀ i, a i = ((idx i).1 : ℝ) / (2 : ℝ) ^ k := fun i ↦ by dsimp [a, cQ]; ring
      have hb_eq : ∀ i, b i = (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k := fun i ↦ by
        dsimp [b, cQ, L]; rw [add_div]; ring
      have hlen : ∀ i : Fin (n + 3), b i - a i = 1 / (2 : ℝ) ^ k := fun i ↦ by
        rw [ha_eq, hb_eq, add_div]; ring
      have hvol_eq : volume (dyadicCube k idx) = volume (pwBox a b) := by
        have hvd : volume (dyadicCube k idx) = ENNReal.ofReal ((1 / (2 : ℝ) ^ k) ^ (n + 3)) := by
          rw [volume_dyadicCube]; congr 1; simp [one_div]
        rw [hvd,
          show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          pwBox, Measure.pi_pi]
        simp_rw [Real.volume_Ioc, hlen]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]
      let boxCC : Set (Fin (n + 3) → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
      have h1 : dyadicCube k idx ⊆ boxCC := fun y hy i _ ↦ by
        have hi : ((idx i).1 : ℝ) / (2 : ℝ) ^ k ≤ y i ∧
            y i < (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k := hy i (Set.mem_univ i)
        change a i ≤ y i ∧ y i ≤ b i
        rw [ha_eq, hb_eq]; exact ⟨hi.1, hi.2.le⟩
      have h2 : pwBox a b ⊆ boxCC := Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
      have hvol_cc : volume boxCC = volume (dyadicCube k idx) := by
        have hvd : volume (dyadicCube k idx) = ENNReal.ofReal ((1 / (2 : ℝ) ^ k) ^ (n + 3)) := by
          rw [volume_dyadicCube]; congr 1; simp [one_div]
        rw [hvd, show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          Measure.pi_pi]
        simp_rw [Real.volume_Icc, hlen]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]
      have hae1 : boxCC =ᵐ[volume] dyadicCube k idx := ae_eq_set.mpr
        ⟨by have := measure_sdiff h1 (measurableSet_dyadicCube k idx).nullMeasurableSet
              (volume_dyadicCube_lt_top k idx).ne
            rw [hvol_cc, tsub_self] at this; exact this,
         by rw [sdiff_eq_empty.mpr h1, measure_empty]⟩
      have hae2 : boxCC =ᵐ[volume] pwBox a b := ae_eq_set.mpr
        ⟨by have := measure_sdiff h2
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet
              (hvol_eq ▸ (volume_dyadicCube_lt_top k idx).ne)
            rw [hvol_cc, hvol_eq, tsub_self] at this; exact this,
         by rw [sdiff_eq_empty.mpr h2, measure_empty]⟩
      exact hae1.symm.trans hae2
    have hL2 := log_supersol_bmo_l2_box (d := n + 3) (by omega) cQ hL_pos
      hlam hLam.le hA_meas hA_ell hA_bd hu hu_pos (fun φ h1 h2 h3 ↦ (hsol φ h1 h2 h3).ge)
    dsimp only at hL2
    have hvol_L : (volume (dyadicCube k idx)).toReal = L ^ (n + 3) := by
      rw [volume_dyadicCube_toReal]; dsimp [L]; rw [one_div]
    have havg_eq : cubeAvg (dyadicCube k idx) (fun y ↦ Real.log (u y)) =
        (L ^ (n + 3))⁻¹ * ∫ x in pwBox a b, Real.log (u x) := by
      unfold cubeAvg; rw [hvol_L, setIntegral_congr_set hQ_ae]
    let f : (Fin (n + 3) → ℝ) → ℝ :=
      fun x ↦ Real.log (u x) - (L ^ (n + 3))⁻¹ * ∫ y in pwBox a b, Real.log (u y)
    have hf_i1 : IntegrableOn (fun x ↦ |f x|) (pwBox a b) volume :=
      (((hlog_c1.continuous.sub continuous_const).abs).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hf_i2 : IntegrableOn (fun x ↦ f x ^ 2) (pwBox a b) volume :=
      (((hlog_c1.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hcs : ((L ^ (n + 3))⁻¹ * ∫ x in pwBox a b, |f x|) ^ 2 ≤
        (L ^ (n + 3))⁻¹ * ∫ x in pwBox a b, f x ^ 2 := by
      set avg := (L ^ (n + 3))⁻¹ * ∫ x in pwBox a b, |f x|
      have hvol_pw : (volume (pwBox a b)).toReal = L ^ (n + 3) := by
        rw [← measure_congr hQ_ae, hvol_L]
      have hnn : 0 ≤ ∫ x in pwBox a b, (|f x| - avg) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x in pwBox a b, (|f x| - avg) ^ 2 =
          (∫ x in pwBox a b, f x ^ 2) - L ^ (n + 3) * avg ^ 2 := by
        have hI1 : IntegrableOn (fun x ↦ f x ^ 2) (pwBox a b) volume := hf_i2
        have hI2 : IntegrableOn (fun x ↦ 2 * avg * |f x|) (pwBox a b) volume :=
          hf_i1.const_mul _
        have hI12 : IntegrableOn (fun x ↦ f x ^ 2 - 2 * avg * |f x|) (pwBox a b) volume :=
          hI1.sub hI2
        have hI3 : IntegrableOn (fun _x : Fin (n + 3) → ℝ ↦ avg ^ 2) (pwBox a b) volume :=
          integrableOn_const (hs := by
            rw [← measure_congr hQ_ae]; exact (volume_dyadicCube_lt_top k idx).ne)
        have hrew : (fun x ↦ (|f x| - avg) ^ 2) = fun x ↦ (f x ^ 2 - 2 * avg * |f x|) + avg ^ 2 :=
          funext fun x ↦ by have := sq_abs (f x); nlinarith
        rw [hrew, integral_add hI12 hI3, integral_sub hI1 hI2,
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hvol_pw]
        dsimp [avg]; field_simp [pow_ne_zero (n + 3) hL_pos.ne']; ring
      have h1 : L ^ (n + 3) * avg ^ 2 ≤ ∫ x in pwBox a b, f x ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hL_pos.le (n + 3)))
      field_simp [pow_ne_zero (n + 3) hL_pos.ne'] at this ⊢; linarith
    have hsq_le : ((volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |Real.log (u x) -
          cubeAvg (dyadicCube k idx) (fun y ↦ Real.log (u y))|) ^ 2 ≤ M₂ := by
      rw [havg_eq, hvol_L, setIntegral_congr_set hQ_ae]
      exact hcs.trans (by convert hL2 using 2)
    have hnn_l : 0 ≤ (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |Real.log (u x) -
          cubeAvg (dyadicCube k idx) (fun y ↦ Real.log (u y))| :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)
    exact (Real.le_sqrt hnn_l hM₂_pos.le).mpr hsq_le
  -- 2. Invoke John–Nirenberg on `unitCube (n + 3)` at `p₀ = log 2 / (2 α)` → constant `3`!
  have hg_int : IntegrableOn (fun y ↦ Real.log (u y)) (unitCube (n + 3)) volume :=
    (hlog_c1.continuous.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hjn := john_nirenberg_exp_integrable hM_bmo_pos hg_int hBMO hp₀_pos (by
    dsimp [p₀, α]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hjn_3 : ∫⁻ x in unitCube (n + 3),
        ENNReal.ofReal (Real.exp (p₀ * |Real.log (u x) -
          cubeAvg (unitCube (n + 3)) (fun y ↦ Real.log (u y))|)) ≤ ENNReal.ofReal 3 := by
    refine hjn.trans_eq ?_; congr 1
    have hpα : p₀ * α = Real.log 2 / 2 := by dsimp [p₀]; field_simp [hα_pos.ne']
    rw [hpα]; field_simp [hlog2.ne']; ring
  -- 3. Restrict from `unitCube (n + 3)` to `euclBall x₀ (1 / 2)` with explicit lower volume bound!
  let c₀ : ℝ := cubeAvg (unitCube (n + 3)) (fun y ↦ Real.log (u y))
  have hB_sub_U : euclBall x₀ (1 / 2) ⊆ unitCube (n + 3) := fun x hx i _ ↦ by
    have hsq : (x i - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      lt_of_le_of_lt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - 1 / 2)) (Finset.mem_univ i)) hx
    have habs : |x i - 1 / 2| < 1 / 2 := by
      nlinarith [sq_abs (x i - 1 / 2), abs_nonneg (x i - 1 / 2)]
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hvol_B_ge : ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) ≤
      volume (euclBall x₀ (1 / 2)) := by
    let δ : ℝ := (4 * Real.sqrt d)⁻¹
    let boxIn : Set (Fin (n + 3) → ℝ) :=
      Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (1 / 2 - δ) (1 / 2 + δ)
    have hsub_in : boxIn ⊆ euclBall x₀ (1 / 2) := fun x hx ↦ by
      have hc : ∀ i : Fin (n + 3), (x i - 1 / 2) ^ 2 ≤ δ ^ 2 := fun i ↦ by
        have hi := hx i (Set.mem_univ i)
        have : |x i - 1 / 2| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        nlinarith [sq_abs (x i - 1 / 2), abs_nonneg (x i - 1 / 2)]
      change euclNormSq (x - x₀) < (1 / 2 : ℝ) ^ 2
      calc euclNormSq (x - x₀) ≤ ∑ _i : Fin (n + 3), δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hc i
        _ = d * δ ^ 2 := by simp [d, nsmul_eq_mul]
        _ = (1 / 4 : ℝ) ^ 2 := by
            dsimp [δ]; rw [inv_pow, mul_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hd_pos.ne']
        _ < (1 / 2 : ℝ) ^ 2 := by norm_num
    calc ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3))
        = volume boxIn := by
          rw [show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
            Measure.pi_pi]
          simp_rw [Real.volume_Icc, show (1 / 2 : ℝ) + δ - (1 / 2 - δ) = (2 * Real.sqrt d)⁻¹ by
            dsimp [δ]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']; ring]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity)]
      _ ≤ volume (euclBall x₀ (1 / 2)) := measure_mono hsub_in
  have hbmo_B : ∫⁻ x in euclBall x₀ (1 / 2),
        ENNReal.ofReal (Real.exp (p₀ * |Real.log (u x) - c₀|)) ≤
      ENNReal.ofReal M_c * volume (euclBall x₀ (1 / 2)) := by
    have hprod_eq : ENNReal.ofReal M_c * ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) =
        ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_mul (by dsimp [M_c]; positivity)]
      congr 1; dsimp [M_c]; rw [inv_pow]
      field_simp [pow_ne_zero (n + 3) (by positivity : 2 * Real.sqrt d ≠ 0)]
    calc ∫⁻ x in euclBall x₀ (1 / 2), ENNReal.ofReal (Real.exp (p₀ * |Real.log (u x) - c₀|))
        ≤ ∫⁻ x in unitCube (n + 3), ENNReal.ofReal (Real.exp (p₀ * |Real.log (u x) - c₀|)) :=
          lintegral_mono_set hB_sub_U
      _ ≤ ENNReal.ofReal 3 := hjn_3
      _ = ENNReal.ofReal M_c * ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) := hprod_eq.symm
      _ ≤ ENNReal.ofReal M_c * volume (euclBall x₀ (1 / 2)) := by gcongr
  -- 4. Fuse `moser_sup_bound_small_p0` + `moser_inf_bound_ball` + `exp_bmo_crossover`!
  have hsup := moser_sup_bound_small_p0 x₀ hlam hLam.le hp₀_pos hp₀_le2
    (by norm_num : (0 : ℝ) < 1 / 2)
    hA_meas hA_ell hA_bd hu (fun z ↦ (hu_pos z).le) (fun φ h1 h2 h3 ↦ (hsol φ h1 h2 h3).le)
  have hinf_ae := moser_inf_bound_ball x₀ hlam hLam.le hp₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hA_meas hA_ell hA_bd hu hu_pos (fun φ h1 h2 h3 ↦ (hsol φ h1 h2 h3).ge)
  have hvol_pos : volume (euclBall x₀ (1 / 2)) ≠ 0 :=
    ((isOpen_euclBall x₀ (1 / 2)).measure_pos volume ⟨x₀, by
      change euclNormSq (x₀ - x₀) < (1 / 2 : ℝ) ^ 2
      simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      norm_num⟩).ne'
  have hvol_le1 : volume (euclBall x₀ (1 / 2)) ≤ 1 := by
    calc volume (euclBall x₀ (1 / 2)) ≤ volume (unitCube (n + 3)) := measure_mono hB_sub_U
      _ = 1 := volume_unitCube (n + 3)
  have hvol_top : volume (euclBall x₀ (1 / 2)) ≠ ⊤ :=
    (lt_of_le_of_lt hvol_le1 ENNReal.one_lt_top).ne
  have hcross := exp_bmo_crossover hp₀_pos hvol_pos hvol_top hbmo_B
  have hexp_p : ∀ z, ENNReal.ofReal (Real.exp (p₀ * Real.log (u z))) = ENNReal.ofReal (u z) ^ p₀ :=
    fun z ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hu_pos z).le hp₀_pos.le,
        mul_comm p₀, ← Real.rpow_def_of_pos (hu_pos z)]
  have hexp_m : ∀ z, ENNReal.ofReal (Real.exp (-p₀ * Real.log (u z))) =
      ENNReal.ofReal (u z)⁻¹ ^ p₀ := fun z ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos z).le) hp₀_pos.le,
      Real.inv_rpow (hu_pos z).le, ← Real.rpow_neg (hu_pos z).le,
      mul_comm (-p₀), ← Real.rpow_def_of_pos (hu_pos z)]
  simp_rw [hexp_p, hexp_m] at hcross
  have hprod_Lp : (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹ *
      (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹ ≤
      ENNReal.ofReal (M_c ^ (2 / p₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ volume (euclBall x₀ (1 / 2)) ^ (2 * p₀⁻¹) from zero_le)
    let Vp : ℝ≥0∞ := volume (euclBall x₀ (1 / 2)) ^ p₀⁻¹
    let Vi : ℝ≥0∞ := (volume (euclBall x₀ (1 / 2)))⁻¹ ^ p₀⁻¹
    let Ip : ℝ≥0∞ := (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹
    let Im : ℝ≥0∞ := (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹
    have hc1 : Vp * Vi = 1 := by
      dsimp [Vp, Vi]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        ENNReal.mul_inv_cancel hvol_pos hvol_top, ENNReal.one_rpow]
    have hcan : volume (euclBall x₀ (1 / 2)) ^ (2 * p₀⁻¹) *
        (((volume (euclBall x₀ (1 / 2)))⁻¹ *
          ∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹ *
         ((volume (euclBall x₀ (1 / 2)))⁻¹ *
          ∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹) = Ip * Im := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        show (2 : ℝ) * p₀⁻¹ = p₀⁻¹ + p₀⁻¹ by ring, ENNReal.rpow_add _ _ hvol_pos hvol_top]
      change (Vp * Vp) * ((Vi * Ip) * (Vi * Im)) = Ip * Im
      calc (Vp * Vp) * ((Vi * Ip) * (Vi * Im)) = (Vp * Vi) * (Vp * Vi) * (Ip * Im) := by ring
        _ = Ip * Im := by rw [hc1, one_mul, one_mul]
    rw [hcan] at hmul
    calc Ip * Im ≤ volume (euclBall x₀ (1 / 2)) ^ (2 * p₀⁻¹) * ENNReal.ofReal M_c ^ (2 * p₀⁻¹) :=
          hmul
      _ ≤ (1 : ℝ≥0∞) ^ (2 * p₀⁻¹) * ENNReal.ofReal M_c ^ (2 * p₀⁻¹) := by gcongr
      _ = ENNReal.ofReal (M_c ^ (2 / p₀)) := by
          rw [ENNReal.one_rpow, one_mul,
            ENNReal.ofReal_rpow_of_nonneg (by dsimp [M_c]; positivity) (by positivity),
            show (2 : ℝ) * p₀⁻¹ = 2 / p₀ by ring]
  have hC_sup_pos : 0 < C_sup := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    have hτ_lt1 : τ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
    have : 0 < C_g := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
    dsimp [C_sup, C₂, cS]; positivity
  have hC_inf_pos : 0 < C_inf := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    dsimp [C_inf, cI]; positivity
  have hC_H_pos : 0 < C_H := by dsimp [C_H, M_c]; positivity
  have hR_pow : (1 / 2 : ℝ) ^ (-d / p₀) * (1 / 2 : ℝ) ^ (-d / p₀) =
      ((2 : ℝ) ^ (n + 3)) ^ (2 / p₀) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      show -d / p₀ = -(d / p₀) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast (2 : ℝ) (n + 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; dsimp [d]; ring
  have hhalf_eq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have hinf_ae' : ∀ᵐ y ∂(volume.restrict (euclBall x₀ (1 / 4))),
      ENNReal.ofReal (u y)⁻¹ ≤
        ENNReal.ofReal (C_inf * (1 / 2 : ℝ) ^ (-d / p₀)) *
          (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹ := by
    rw [show (1 / 4 : ℝ) = (1 / 2) / 2 by norm_num]
    exact hinf_ae
  have hae_y : ∀ x ∈ euclBall x₀ (1 / 4),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ (1 / 4))), u x ≤ C_H * u y := fun x hx ↦ by
    have hux := hsup x (by rwa [hhalf_eq])
    filter_upwards [hinf_ae'] with y hy
    have hmul : ENNReal.ofReal (u x * (u y)⁻¹) ≤ ENNReal.ofReal C_H := by
      rw [ENNReal.ofReal_mul (hu_pos x).le]
      calc ENNReal.ofReal (u x) * ENNReal.ofReal (u y)⁻¹
          ≤ (ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹) *
            (ENNReal.ofReal (C_inf * (1 / 2 : ℝ) ^ (-d / p₀)) *
              (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹) := by gcongr
        _ = (ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              ENNReal.ofReal (C_inf * (1 / 2 : ℝ) ^ (-d / p₀))) *
            ((∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹ *
              (∫⁻ z in euclBall x₀ (1 / 2), ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹) := by ring
        _ ≤ ENNReal.ofReal ((C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              (C_inf * (1 / 2 : ℝ) ^ (-d / p₀))) *
            ENNReal.ofReal (M_c ^ (2 / p₀)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
        _ = ENNReal.ofReal C_H := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_eq : ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀) =
                ((2 : ℝ) ^ (n + 3)) ^ (2 / p₀) * M_c ^ (2 / p₀) :=
              Real.mul_rpow (by positivity) (by dsimp [M_c]; positivity)
            change (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) * (C_inf * (1 / 2 : ℝ) ^ (-d / p₀)) *
                M_c ^ (2 / p₀) = C_sup * C_inf * ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀)
            rw [hpow_eq, ← hR_pow]; ring
    have hreal : u x * (u y)⁻¹ ≤ C_H := (ENNReal.ofReal_le_ofReal_iff hC_H_pos.le).mp hmul
    calc u x = u x * (u y)⁻¹ * u y := by field_simp [(hu_pos y).ne']
      _ ≤ C_H * u y := mul_le_mul_of_nonneg_right hreal (hu_pos y).le
  intro x hx y hy
  by_contra hlt; push Not at hlt
  have hopen_y : IsOpen {w | C_H * u w < u x ∧ w ∈ euclBall x₀ (1 / 4)} :=
    (isOpen_lt (continuous_const.mul hu.continuous) continuous_const).inter
      (isOpen_euclBall x₀ (1 / 4))
  have hpy : 0 < volume {w | C_H * u w < u x ∧ w ∈ euclBall x₀ (1 / 4)} :=
    hopen_y.measure_pos volume ⟨y, ⟨hlt, hy⟩⟩
  have hnull_y : volume.restrict (euclBall x₀ (1 / 4)) {w | ¬ u x ≤ C_H * u w} = 0 :=
    ae_iff.mp (hae_y x hx)
  rw [Measure.restrict_apply' (isOpen_euclBall x₀ (1 / 4)).measurableSet] at hnull_y
  have heq_set : {w | C_H * u w < u x ∧ w ∈ euclBall x₀ (1 / 4)} =
      {w | ¬ u x ≤ C_H * u w} ∩ euclBall x₀ (1 / 4) := by ext w; simp [not_le]
  rw [heq_set] at hpy; exact hpy.ne' hnull_y

end ZeroHBMOHarnack

section MoserDim2AndAnyBallHarnack

/-- The explicit zero-`hbmo` Moser Harnack constant `C_H(d, lam, Lam)` for `d ≥ 3`
(completely independent of `u`, center `x₀`, and radius `R > 0`). -/
def moserZeroHBMOHarnackConst (d : ℕ) (lam Lam : ℝ) : ℝ :=
  let dr : ℝ := (d : ℝ)
  let M₂ : ℝ := (18 / dr) * (4 * Real.sqrt dr) ^ d * (Lam / lam) ^ 2
  let α : ℝ := (2 : ℝ) ^ (d + 1) * Real.sqrt M₂
  let p₀ : ℝ := Real.log 2 / (2 * α)
  let M_c : ℝ := 3 * (2 * Real.sqrt dr) ^ d
  let cS : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  let cI : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  let C₂ : ℝ := cS ^ (dr / 4) * (4 : ℝ) ^ (dr * (dr - 2) / 8)
  let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (dr / p₀)⁻¹
  let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(dr / p₀))
  let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (dr / p₀)
  let C_inf : ℝ := cI ^ (dr / (2 * p₀)) * (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀))
  C_sup * C_inf * ((2 : ℝ) ^ d * M_c) ^ (2 / p₀)

/-- **Zero-`hbmo` full Moser Harnack inequality on ANY ball `euclBall x₀ R` (`d = n + 3 ≥ 3`)**
(Gilbarg–Trudinger Theorem 8.20): obtained from `moser_full_harnack_zero_hbmo` by affine rescaling
`z ↦ x₀ + (4 * R) • (z - (1/2, …, 1/2))`, with constant `moserZeroHBMOHarnackConst (n + 3) lam Lam`
completely independent of `x₀`, `R`, and `u`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_full_harnack_zero_hbmo_ball_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ R, ∀ y ∈ euclBall x₀ R,
      u x ≤ moserZeroHBMOHarnackConst (n + 3) lam Lam * u y := by
  let xc : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
  let s : ℝ := 4 * R
  have hs : 0 < s := by dsimp [s]; positivity
  let T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun z ↦ x₀ + s • (z - xc)
  let Tinv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun w ↦ xc + s⁻¹ • (w - x₀)
  have hTTinv : ∀ w, T (Tinv w) = w := fun w ↦ funext fun i ↦ by
    dsimp [T, Tinv]; field_simp [hs.ne']; ring
  have hTinvT : ∀ z, Tinv (T z) = z := fun z ↦ funext fun i ↦ by
    dsimp [T, Tinv]; field_simp [hs.ne']; ring
  have hT_hd : ∀ z, HasFDerivAt T (s • ContinuousLinearMap.id ℝ (Fin (n + 3) → ℝ)) z := fun z ↦
    (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const xc).const_smul s).const_add x₀
  have hTinv_hd : ∀ w,
      HasFDerivAt Tinv (s⁻¹ • ContinuousLinearMap.id ℝ (Fin (n + 3) → ℝ)) w := fun w ↦
    (((hasFDerivAt_id (𝕜 := ℝ) w).sub_const x₀).const_smul s⁻¹).const_add xc
  have hT_c : ContDiff ℝ 1 T :=
    contDiff_const.add ((contDiff_const (c := s)).smul (contDiff_id.sub contDiff_const))
  have hTinv_c : ContDiff ℝ 1 Tinv :=
    contDiff_const.add ((contDiff_const (c := s⁻¹)).smul (contDiff_id.sub contDiff_const))
  let A' : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := fun z ↦ A (T z)
  let u' : (Fin (n + 3) → ℝ) → ℝ := fun z ↦ u (T z)
  have hA'_meas : ∀ i j, Measurable (fun z ↦ A' z i j) :=
    fun i j ↦ (hA_meas i j).comp hT_c.continuous.measurable
  have hu'_c : ContDiff ℝ 1 u' := hu.comp hT_c
  have hgrad_u' : ∀ z, gradVec u' z = s • gradVec u (T z) := fun z ↦ funext fun i ↦ by
    have hd := (hu.differentiable one_ne_zero (T z)).hasFDerivAt.comp z (hT_hd z)
    change fderiv ℝ (u ∘ T) z (Pi.single i 1) = s * fderiv ℝ u (T z) (Pi.single i 1)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hsol' : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z) →
      ∫ z, dotProduct (A' z *ᵥ gradVec u' z) (gradVec φ z) = 0 := fun φ hφ hφ_cs hφ_nn ↦ by
    let ψ : (Fin (n + 3) → ℝ) → ℝ := fun w ↦ φ (Tinv w)
    have hψ_c : ContDiff ℝ 1 ψ := hφ.comp hTinv_c
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hT_c.continuous)
        fun w hw ↦ ⟨Tinv w, subset_tsupport _ hw, hTTinv w⟩
    have hgrad_ψ : ∀ z, gradVec ψ (T z) = s⁻¹ • gradVec φ z := fun z ↦ funext fun i ↦ by
      have h1 : HasFDerivAt φ (fderiv ℝ φ z) (Tinv (T z)) := by
        simpa only [hTinvT z] using (hφ.differentiable one_ne_zero z).hasFDerivAt
      have hd := h1.comp (T z) (hTinv_hd (T z))
      change fderiv ℝ (φ ∘ Tinv) (T z) (Pi.single i 1) = s⁻¹ * fderiv ℝ φ z (Pi.single i 1)
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      (s := Set.univ) (f := T) (f' := fun _ ↦ s • ContinuousLinearMap.id ℝ (Fin (n + 3) → ℝ))
      MeasurableSet.univ (fun z _ ↦ (hT_hd z).hasFDerivWithinAt)
      (fun z₁ _ z₂ _ hz ↦ by
        have := congrArg Tinv hz; simpa only [hTinvT] using this)
      (fun w ↦ dotProduct (A w *ᵥ gradVec u w) (gradVec ψ w))
    have hT_univ : T '' Set.univ = Set.univ :=
      Set.image_univ_of_surjective fun w ↦ ⟨Tinv w, hTTinv w⟩
    rw [hT_univ, setIntegral_univ, setIntegral_univ] at hcov
    have h0 : ∫ w, dotProduct (A w *ᵥ gradVec u w) (gradVec ψ w) = 0 :=
      hsol ψ hψ_c hψ_cs (fun w ↦ hφ_nn (Tinv w))
    rw [h0] at hcov
    have hrew : ∫ z, |(s • ContinuousLinearMap.id ℝ (Fin (n + 3) → ℝ)).det| •
          dotProduct (A (T z) *ᵥ gradVec u (T z)) (gradVec ψ (T z)) =
        s ^ (n + 3) * s⁻¹ * s⁻¹ *
          ∫ z, dotProduct (A' z *ᵥ gradVec u' z) (gradVec φ z) := by
      have hdet : |(s • ContinuousLinearMap.id ℝ (Fin (n + 3) → ℝ)).det| = s ^ (n + 3) := by
        rw [det_affineMapCube_fderiv, abs_of_pos (pow_pos hs (n + 3))]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [hdet, smul_eq_mul, hgrad_u' z, hgrad_ψ z, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [A']; field_simp [hs.ne']
    rw [hrew] at hcov
    have hcoef : s ^ (n + 3) * s⁻¹ * s⁻¹ ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcov.symm).resolve_left hcoef
  have hH := moser_full_harnack_zero_hbmo hlam hLam hA'_meas
    (fun z ξ ↦ hA_ell (T z) ξ) (fun z ξ ↦ hA_bd (T z) ξ)
    hu'_c (fun z ↦ hu_pos (T z)) hsol'
  have hmem_ball : ∀ w ∈ euclBall x₀ R, Tinv w ∈ euclBall xc (1 / 4) := fun w hw ↦ by
    change euclNormSq (Tinv w - xc) < (1 / 4 : ℝ) ^ 2
    have hsub : Tinv w - xc = s⁻¹ • (w - x₀) := by dsimp [Tinv]; abel
    have hns : euclNormSq (s⁻¹ • (w - x₀)) = s⁻¹ ^ 2 * euclNormSq (w - x₀) := by
      unfold euclNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, hns]
    have hmul := mul_lt_mul_of_pos_left hw (sq_pos_of_pos (inv_pos.mpr hs))
    have hrhs : s⁻¹ ^ 2 * R ^ 2 = (1 / 4 : ℝ) ^ 2 := by dsimp [s]; field_simp [hR.ne']
    linarith
  intro x hx y hy
  have hres := hH (Tinv x) (hmem_ball x hx) (Tinv y) (hmem_ball y hy)
  dsimp only [u', moserZeroHBMOHarnackConst] at hres ⊢
  rwa [hTTinv x, hTTinv y] at hres

/-- **Zero-`hbmo` full Moser Harnack inequality in dimension `d = 2`** (Moser 1961, Theorem 1;
Gilbarg–Trudinger Theorem 8.20): proved by lifting `(A, u)` with a dummy third variable to
`d = 3` and applying `moser_full_harnack_zero_hbmo_ball_d3`.
Adapted from [moser1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite moser1961 "Theorem 1" (relation := adapted)]
theorem moser_full_harnack_zero_hbmo_ball_d2
    {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin 2 → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ R, ∀ y ∈ euclBall x₀ R,
      u x ≤ moserZeroHBMOHarnackConst 3 lam Lam * u y := by
  have hlam_le : lam ≤ Lam := by
    have h1 := hA_ell 0 (Pi.single 0 1)
    have hsq1 : euclNormSq (Pi.single (0 : Fin 2) (1 : ℝ)) = 1 := by
      unfold euclNormSq
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hm ↦ absurd (Finset.mem_univ 0) hm)]; simp
    have hdot_le : dotProduct (A 0 *ᵥ Pi.single 0 1) (Pi.single 0 1) ≤ Lam :=
      (le_abs_self _).trans ((matrix_dot_abs_le hLam.le hA_bd 0 _ _).trans_eq (by
        rw [hsq1, Real.sqrt_one, mul_one, mul_one]))
    rw [hsq1, mul_one] at h1; linarith
  let dropL : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc
  let A3 : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun z i j ↦
    Fin.lastCases
      (Fin.lastCases lam (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A (dropL z) i' j') j) i
  let u3 : (Fin 3 → ℝ) → ℝ := fun z ↦ u (dropL z)
  have hA3_meas : ∀ i j : Fin 3, Measurable (fun z ↦ A3 z i j) := fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [A3, Fin.lastCases_last]; exact measurable_const
    · simp only [A3, Fin.lastCases_last, Fin.lastCases_castSucc]; exact measurable_const
    · simp only [A3, Fin.lastCases_castSucc, Fin.lastCases_last]; exact measurable_const
    · simp only [A3, Fin.lastCases_castSucc]
      exact (hA_meas i' j').comp dropL.continuous.measurable
  have hmulVec_A3 : ∀ (z ξ : Fin 3 → ℝ),
      A3 z *ᵥ ξ = Fin.snoc (A (dropL z) *ᵥ dropL ξ) (lam * ξ (Fin.last 2)) := fun z ξ ↦
    funext fun i ↦ Fin.lastCases
      (by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, A3,
          Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero,
          zero_add, Fin.snoc_last])
      (fun i' ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, A3,
          Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero, Fin.snoc_castSucc,
          dropL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]) i
  have hnorm_split : ∀ ξ : Fin 3 → ℝ,
      euclNormSq ξ = euclNormSq (dropL ξ) + (ξ (Fin.last 2)) ^ 2 := fun ξ ↦ by
    unfold euclNormSq
    rw [Fin.sum_univ_castSucc]
    rfl
  have hA3_ell : ∀ z ξ, lam * euclNormSq ξ ≤ dotProduct (A3 z *ᵥ ξ) ξ := fun z ξ ↦ by
    rw [hmulVec_A3, hnorm_split, dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h2 := hA_ell (dropL z) (dropL ξ)
    have hdot_eq : ∑ i : Fin 2, (A (dropL z) *ᵥ dropL ξ) i * ξ i.castSucc =
        dotProduct (A (dropL z) *ᵥ dropL ξ) (dropL ξ) := rfl
    rw [hdot_eq]; linarith [h2]
  have hA3_bd : ∀ z ξ, euclNormSq (A3 z *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ := fun z ξ ↦ by
    rw [hmulVec_A3]
    rw [hnorm_split (Fin.snoc _ _)]
    have hdrop_sn : dropL (Fin.snoc (A (dropL z) *ᵥ dropL ξ) (lam * ξ (Fin.last 2))) =
        A (dropL z) *ᵥ dropL ξ := funext fun i ↦ by fin_cases i <;> simp [dropL, Fin.snoc]
    rw [hdrop_sn, Fin.snoc_last]
    have h2 := hA_bd (dropL z) (dropL ξ)
    have hsq_lam : lam ^ 2 ≤ Lam ^ 2 := pow_le_pow_left₀ hlam.le hlam_le 2
    have h3 : lam ^ 2 * ξ (Fin.last 2) ^ 2 ≤ Lam ^ 2 * ξ (Fin.last 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq_lam (sq_nonneg _)
    rw [mul_pow]
    calc euclNormSq (A (dropL z) *ᵥ dropL ξ) + lam ^ 2 * ξ (Fin.last 2) ^ 2
        ≤ Lam ^ 2 * euclNormSq (dropL ξ) + Lam ^ 2 * ξ (Fin.last 2) ^ 2 := add_le_add h2 h3
      _ = Lam ^ 2 * (euclNormSq (dropL ξ) + ξ (Fin.last 2) ^ 2) := by ring
      _ = Lam ^ 2 * euclNormSq ξ := by rw [← hnorm_split]
  have hu3_c : ContDiff ℝ 1 u3 := hu.comp dropL.contDiff
  have hgrad_u3 : ∀ z, gradVec u3 z = Fin.snoc (gradVec u (dropL z)) 0 := fun z ↦
    funext fun i ↦ by
      have hd := (hu.differentiable one_ne_zero (dropL z)).hasFDerivAt.comp z dropL.hasFDerivAt
      change fderiv ℝ (u ∘ dropL) z (Pi.single i 1) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have hz0 : dropL (Pi.single (Fin.last 2) 1) = 0 := funext fun j ↦ by
          fin_cases j <;> simp [dropL]
        change (fderiv ℝ u (dropL z)) (dropL (Pi.single (Fin.last 2) 1)) =
          Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) (gradVec u (dropL z)) 0 (Fin.last 2)
        rw [Fin.snoc_last, hz0, map_zero]
      · have hsi : dropL (Pi.single i'.castSucc 1) = Pi.single i' 1 := funext fun j ↦ by
          simp [dropL, Pi.single_apply]
        change (fderiv ℝ u (dropL z)) (dropL (Pi.single i'.castSucc 1)) =
          Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) (gradVec u (dropL z)) 0 i'.castSucc
        rw [Fin.snoc_castSucc, hsi]; rfl
  have hsol3 : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z) →
      ∫ z, dotProduct (A3 z *ᵥ gradVec u3 z) (gradVec φ z) = 0 := fun φ hφ hφ_cs hφ_nn ↦ by
    let F : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (A3 z *ᵥ gradVec u3 z) (gradVec φ z)
    have hF_eq : ∀ z : Fin 3 → ℝ,
        F z = ∑ i : Fin 2, (A (dropL z) *ᵥ gradVec u (dropL z)) i *
          fderiv ℝ φ z (Pi.single i.castSucc 1) := fun z ↦ by
      dsimp [F]
      rw [hgrad_u3 z, hmulVec_A3]
      simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        mul_zero, zero_mul, add_zero]
      have hdrop : dropL (Fin.snoc (gradVec u (dropL z)) 0) = gradVec u (dropL z) :=
        funext fun i ↦ by simp [dropL, Fin.snoc_castSucc]
      rw [hdrop]; rfl
    have hF_int : Integrable F volume := by
      obtain ⟨Mφ, hMφ⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_partialDeriv hφ i).pow 2)).continuousOn
      obtain ⟨Mu, hMu⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_partialDeriv hu3_c i).pow 2)).continuousOn
      have hmeas_F : AEStronglyMeasurable F volume := by
        refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
        exact (Finset.measurable_sum Finset.univ fun j _ ↦
          (hA3_meas i j).mul (continuous_partialDeriv hu3_c j).measurable).mul
          (continuous_partialDeriv hφ i).measurable
      have hbd_int : Integrable
          ((tsupport φ).indicator fun _ : Fin 3 → ℝ ↦ Lam * max Mu 0 * max Mφ 0) volume :=
        (integrable_indicator_iff hφ_cs.isClosed.measurableSet).mpr
          (integrableOn_const (hs := hφ_cs.isCompact.measure_lt_top.ne))
      refine hbd_int.mono' hmeas_F ?_
      · exact Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ tsupport φ
          · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
            exact (matrix_dot_abs_le hLam.le hA3_bd z _ _).trans
              (mul_le_mul
                (mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans (by
                    have h1 := hMu z hz; rw [Real.norm_eq_abs] at h1; exact h1)
                    |>.trans (le_max_left _ _)) hLam.le)
                ((le_abs_self _).trans (by
                  have h1 := hMφ z hz; rw [Real.norm_eq_abs] at h1; exact h1)
                  |>.trans (le_max_left _ _))
                (Real.sqrt_nonneg _) (by positivity))
          · have hev : φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hz)
                fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
            have hg0 : gradVec φ z = 0 := funext fun i ↦ by
              change fderiv ℝ φ z (Pi.single i 1) = 0
              rw [hev.fderiv_eq, fderiv_const_apply]; simp
            rw [Set.indicator_of_notMem hz]; simp [F, hg0]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
    have he_symm : ∀ p : ℝ × (Fin 2 → ℝ), e.symm p = Fin.snoc p.2 p.1 := fun p ↦
      funext fun i ↦ by
        fin_cases i <;> (
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snoc, Fin.insertNth];
          try rfl)
    have hprod_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ F (e.symm p)) (volume.prod volume) :=
      hmp.symm.integrable_comp_of_integrable hF_int
    rw [← hmp.symm.integral_comp' F]
    change ∫ p : ℝ × (Fin 2 → ℝ), F (e.symm p) ∂(volume.prod volume) = 0
    rw [integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    let φt : (Fin 2 → ℝ) → ℝ := fun x ↦ φ (Fin.snoc x t)
    let insL : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        Fin.lastCases 0 (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) i
    have hsnoc_eq : (fun x : Fin 2 → ℝ ↦ Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) x t) =
        fun x ↦ Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) (0 : Fin 2 → ℝ) t + insL x :=
      funext fun x ↦ funext fun i ↦ by
        fin_cases i <;> (simp [insL, Fin.snoc]; try rfl)
    have hsnoc_c : ContDiff ℝ 1
        (fun x : Fin 2 → ℝ ↦ Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) x t) := by
      rw [hsnoc_eq]; exact contDiff_const.add insL.contDiff
    have hφt_c : ContDiff ℝ 1 φt := hφ.comp hsnoc_c
    have hφt_cs : HasCompactSupport φt :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image dropL.continuous)
        fun x hx ↦ ⟨Fin.snoc x t, subset_tsupport _ hx,
          funext fun i ↦ by simp [dropL, Fin.snoc_castSucc]⟩
    have hgrad_φt : ∀ x i,
        gradVec φt x i = fderiv ℝ φ (Fin.snoc x t) (Pi.single i.castSucc 1) := fun x i ↦ by
      have hsd : HasFDerivAt (fun w : Fin 2 → ℝ ↦ Fin.snoc w t) insL x := by
        rw [hsnoc_eq]; exact insL.hasFDerivAt.const_add _
      have hd := (hφ.differentiable one_ne_zero (Fin.snoc x t)).hasFDerivAt.comp x hsd
      change fderiv ℝ (φ ∘ fun w ↦ Fin.snoc w t) x (Pi.single i 1) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply]
      congr 1; funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hne : Fin.last 2 ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
        change (Fin.lastCases (motive := fun _ : Fin 3 ↦ (Fin 2 → ℝ) →L[ℝ] ℝ) 0
          (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)
          (Fin.last 2)) (Pi.single i 1) =
          Pi.single (M := fun _ : Fin 3 ↦ ℝ) i.castSucc 1 (Fin.last 2)
        rw [Fin.lastCases_last, Pi.single_eq_of_ne hne]; rfl
      · simp [insL, Pi.single_apply]
    have heq_in : (fun x : Fin 2 → ℝ ↦ F (e.symm (t, x))) =
        fun x ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φt x) := funext fun x ↦ by
      rw [he_symm (t, x), hF_eq]
      have hdl : dropL (Fin.snoc x t) = x := funext fun i ↦ by simp [dropL, Fin.snoc_castSucc]
      rw [hdl]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_φt x i]
    dsimp only
    rw [heq_in]
    exact hsol φt hφt_c hφt_cs (fun x ↦ hφ_nn (Fin.snoc x t))
  have hH3 := moser_full_harnack_zero_hbmo_ball_d3 (n := 0) (Fin.snoc x₀ 0)
    hlam hLam hR hA3_meas hA3_ell hA3_bd hu3_c (fun z ↦ hu_pos (dropL z)) hsol3
  have hmem3 : ∀ w ∈ euclBall x₀ R, Fin.snoc w (0 : ℝ) ∈ euclBall (Fin.snoc x₀ 0) R :=
    fun w hw ↦ by
      change euclNormSq (Fin.snoc w (0 : ℝ) - Fin.snoc x₀ 0) < R ^ 2
      have heq_ns : euclNormSq (Fin.snoc w (0 : ℝ) - Fin.snoc x₀ 0) = euclNormSq (w - x₀) := by
        unfold euclNormSq; rw [Fin.sum_univ_castSucc]
        simp only [Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_last, sub_self,
          zero_pow two_ne_zero, add_zero]
      rwa [heq_ns]
  intro x hx y hy
  have hres := hH3 (Fin.snoc x 0) (hmem3 x hx) (Fin.snoc y 0) (hmem3 y hy)
  have hdx : dropL (Fin.snoc x 0) = x := funext fun i ↦ by simp [dropL, Fin.snoc_castSucc]
  have hdy : dropL (Fin.snoc y 0) = y := funext fun i ↦ by simp [dropL, Fin.snoc_castSucc]
  simpa only [u3, hdx, hdy] using hres

/-- **Zero-`hbmo` full Moser Harnack inequality on ANY ball `euclBall x₀ R` for ALL `d ≥ 2`**
(Gilbarg–Trudinger Theorem 8.20; Moser 1961, Theorem 1): unifies `d = 2` and `d ≥ 3` with a single
explicit constant depending only on `(d, lam, Lam)`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_full_harnack_zero_hbmo_any_ball {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ R, ∀ y ∈ euclBall x₀ R,
      u x ≤ moserZeroHBMOHarnackConst (max d 3) lam Lam * u y := by
  match d, hd with
  | 2, _ =>
    exact moser_full_harnack_zero_hbmo_ball_d2 x₀ hlam hLam hR hA_meas hA_ell hA_bd hu hu_pos hsol
  | n + 3, _ =>
    rw [show max (n + 3) 3 = n + 3 by omega]
    exact moser_full_harnack_zero_hbmo_ball_d3 (n := n) x₀ hlam hLam hR
      hA_meas hA_ell hA_bd hu hu_pos hsol

end MoserDim2AndAnyBallHarnack

end OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
