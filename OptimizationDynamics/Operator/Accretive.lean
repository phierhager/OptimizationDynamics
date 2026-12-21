/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
import OptimizationDynamics.Operator.Minty
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-! # Accretive and ω-m-accretive operators on real Banach spaces

A multivalued operator `A : E → Set E` on a real normed space is accretive when
`‖x - y‖ ≤ ‖(x - y) + λ • (u - v)‖` for all `u ∈ A x`, `v ∈ A y`, and `λ > 0`.
It is `ω`-accretive (`ω : ℝ`) when `A + ω • I` is accretive, and `ω`-m-accretive when
in addition `range (I + λ • A) = univ` for every `λ > 0` with `λ * ω < 1`.

This module proves:
- equivalence of the metric, Crandall–Liggett bracket, and Hahn–Banach duality-map
  characterizations of accretivity on arbitrary real normed spaces;
- equivalence of `ω`-accretivity and the scaled resolvent inequality for all `ω : ℝ`;
- single-step range maximality (`range (I + μ₀ B) = univ` implies `range (I + μ B) = univ`
  for all `μ > 0`) on arbitrary real Banach spaces;
- equivalence of `ω`-m-accretivity with m-accretivity of the shifted operator `A + ω • I`;
- well-definedness, Lipschitz bound `(1 - λ * ω)⁻¹`, Yosida approximation, and the
  Crandall–Liggett resolvent identity;
- embedding of Hilbert-space maximal-monotone operators as `0`-m-accretive operators.

## References

* [crandall1971]
* [barbu2010]
* [brezis1973]
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

section RealNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shift a set-valued operator by `ω • I`: `(A.shift ω) x = {u + ω • x | u ∈ A x}`. -/
def shift (A : SetValuedOperator E) (ω : ℝ) : SetValuedOperator E :=
  fun x ↦ (fun u ↦ u + ω • x) '' A x

/-- Domain of a set-valued operator on an arbitrary type. -/
def opDomain (A : SetValuedOperator E) : Set E := {x | (A x).Nonempty}

/-- Normalized duality map `J(x) = {x* ∈ E* | ‖x*‖ = ‖x‖ ∧ x* x = ‖x‖²}` on a real normed space. -/
def dualityMap (x : E) : Set (StrongDual ℝ E) :=
  {f | ‖f‖ = ‖x‖ ∧ f x = ‖x‖ ^ 2}

/-- The Crandall–Liggett upper bracket `[x, y]_+ = inf_{λ > 0} (‖x + λ • y‖ - ‖x‖) / λ`,
which equals `lim_{λ → 0⁺} (‖x + λ • y‖ - ‖x‖) / λ` by convexity of the norm. -/
noncomputable def normBracket (x y : E) : ℝ :=
  sInf {r : ℝ | ∃ lam : ℝ, 0 < lam ∧ r = (‖x + lam • y‖ - ‖x‖) / lam}

/-- Metric definition of accretivity: `‖x - y‖ ≤ ‖(x - y) + λ • (u - v)‖` for all `λ > 0`. -/
def IsAccretive (A : SetValuedOperator E) : Prop :=
  ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → ∀ lam : ℝ, 0 < lam →
    ‖x - y‖ ≤ ‖(x - y) + lam • (u - v)‖

/-- `ω`-accretivity for arbitrary `ω : ℝ`: `A + ω • I` is accretive. -/
def IsOmegaAccretive (A : SetValuedOperator E) (ω : ℝ) : Prop :=
  (A.shift ω).IsAccretive

/-- m-accretivity: accretive with surjective `I + λ • A` for every `λ > 0`. -/
def IsMAccretive (A : SetValuedOperator E) : Prop :=
  A.IsAccretive ∧ ∀ lam : ℝ, 0 < lam → ∀ z : E, ∃ x u : E, u ∈ A x ∧ x + lam • u = z

/-- `ω`-m-accretivity for arbitrary `ω : ℝ`: `ω`-accretive with surjective `I + λ • A`
for every `λ > 0` satisfying `λ * ω < 1`. -/
def IsOmegaMAccretive (A : SetValuedOperator E) (ω : ℝ) : Prop :=
  A.IsOmegaAccretive ω ∧
    ∀ lam : ℝ, 0 < lam → lam * ω < 1 → ∀ z : E, ∃ x u : E, u ∈ A x ∧ x + lam • u = z

/-- Monotonicity of the difference quotient `λ ↦ (‖x + λ • y‖ - ‖x‖) / λ` for `λ > 0`. -/
theorem norm_diff_quotient_mono (x y : E) {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam ≤ mu) :
    (‖x + lam • y‖ - ‖x‖) / lam ≤ (‖x + mu • y‖ - ‖x‖) / mu := by
  have hmu_pos : 0 < mu := hlam.trans_le hmu
  let θ : ℝ := lam / mu
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hmu_pos).mpr hmu
  have hcomb : x + lam • y = θ • (x + mu • y) + (1 - θ) • x := by
    have hθmu : θ * mu = lam := div_mul_cancel₀ lam hmu_pos.ne'
    calc x + lam • y = x + (θ * mu) • y := by rw [hθmu]
      _ = (θ + (1 - θ)) • x + θ • (mu • y) := by rw [add_sub_cancel, one_smul, mul_smul]
      _ = θ • (x + mu • y) + (1 - θ) • x := by rw [add_smul, smul_add]; abel
  have htri : ‖x + lam • y‖ ≤ θ * ‖x + mu • y‖ + (1 - θ) * ‖x‖ := by
    rw [hcomb]
    calc ‖θ • (x + mu • y) + (1 - θ) • x‖
        ≤ ‖θ • (x + mu • y)‖ + ‖(1 - θ) • x‖ := norm_add_le _ _
      _ = θ * ‖x + mu • y‖ + (1 - θ) * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0,
            Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
  rw [div_le_div_iff₀ hlam hmu_pos]
  have hmul := mul_le_mul_of_nonneg_right htri hmu_pos.le
  have hθmu : θ * mu = lam := div_mul_cancel₀ lam hmu_pos.ne'
  have hrhs : (θ * ‖x + mu • y‖ + (1 - θ) * ‖x‖) * mu =
      lam * ‖x + mu • y‖ + (mu - lam) * ‖x‖ := by
    calc (θ * ‖x + mu • y‖ + (1 - θ) * ‖x‖) * mu
        = (θ * mu) * ‖x + mu • y‖ + (mu - θ * mu) * ‖x‖ := by ring
      _ = lam * ‖x + mu • y‖ + (mu - lam) * ‖x‖ := by rw [hθmu]
  rw [hrhs] at hmul
  linarith

theorem bddBelow_normBracket_set (x y : E) :
    BddBelow {r : ℝ | ∃ lam : ℝ, 0 < lam ∧ r = (‖x + lam • y‖ - ‖x‖) / lam} := by
  refine ⟨-‖y‖, ?_⟩
  rintro r ⟨lam, hlam, rfl⟩
  have h : ‖x‖ - lam * ‖y‖ ≤ ‖x + lam • y‖ := by
    have h1 := norm_add_le (x + lam • y) (-(lam • y))
    rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le] at h1
    linarith
  exact (le_div_iff₀ hlam).mpr (by linarith)

theorem normBracket_nonneg_iff (x y : E) :
    0 ≤ normBracket x y ↔ ∀ lam : ℝ, 0 < lam → ‖x‖ ≤ ‖x + lam • y‖ := by
  have hne : {r : ℝ | ∃ lam : ℝ, 0 < lam ∧ r = (‖x + lam • y‖ - ‖x‖) / lam}.Nonempty :=
    ⟨(‖x + (1 : ℝ) • y‖ - ‖x‖) / 1, 1, zero_lt_one, rfl⟩
  rw [normBracket, le_csInf_iff (bddBelow_normBracket_set x y) hne]
  constructor
  · intro h lam hlam
    have hq := h _ ⟨lam, hlam, rfl⟩
    have := (le_div_iff₀ hlam).mp hq
    linarith
  · rintro h r ⟨lam, hlam, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (h lam hlam)) hlam.le

/-- Every vector admits an element of its normalized duality map (Hahn–Banach). -/
theorem dualityMap_nonempty (x : E) : (dualityMap x).Nonempty := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, by simp [dualityMap]⟩
  · obtain ⟨g, hgn, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    refine ⟨‖x‖ • g, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), hgn, mul_one]
    · simp only [smul_apply, smul_eq_mul, hgx, sq, RCLike.ofReal_real_eq_id, id_eq]

/-- **Duality-map characterization of accretivity** (Crandall–Liggett / Kato) on any real
normed space via Hahn–Banach and Banach–Alaoglu. -/
theorem isAccretive_iff_dualityMap (A : SetValuedOperator E) :
    A.IsAccretive ↔
      ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → ∃ f ∈ dualityMap (x - y), 0 ≤ f (u - v) := by
  constructor
  · intro hA x y u v hu hv
    let d : E := x - y
    let w : E := u - v
    by_cases hd : d = 0
    · refine ⟨0, by simp [dualityMap, d, hd], by simp⟩
    · have hpos : ∀ lam : ℝ, 0 < lam → ‖d‖ ≤ ‖d + lam • w‖ := fun lam hlam ↦
        hA hu hv lam hlam
      have hsub : ∀ n : ℕ, ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧
          g (d + ((n + 1 : ℝ)⁻¹) • w) = ‖d + ((n + 1 : ℝ)⁻¹) • w‖ := by
        intro n
        have hnz : ‖d + ((n + 1 : ℝ)⁻¹) • w‖ ≠ 0 := by
          intro h0
          have h := hpos ((n + 1 : ℝ)⁻¹) (by positivity)
          rw [h0] at h
          exact hd (norm_le_zero_iff.mp h)
        obtain ⟨g, hgn, hgx⟩ := exists_dual_vector ℝ (d + ((n + 1 : ℝ)⁻¹) • w) hnz
        exact ⟨g, hgn, by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hgx⟩
      choose g hgn hgx using hsub
      let K : Set (WeakDual ℝ E) := WeakDual.polar ℝ (Metric.ball (0 : E) 1)
      have hK_cpt : IsCompact K :=
        WeakDual.isCompact_polar ℝ (Metric.ball_mem_nhds 0 zero_lt_one)
      let gW : ℕ → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (g n)
      have hgW_mem : ∀ n : ℕ, gW n ∈ K := fun n ↦ by
        change gW n ∈ WeakDual.polar ℝ (Metric.ball (0 : E) 1)
        rw [WeakDual.polar_def]
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        change ‖(g n) z‖ ≤ 1
        calc ‖(g n) z‖ ≤ ‖g n‖ * ‖z‖ := (g n).le_opNorm z
          _ = ‖z‖ := by rw [hgn n, one_mul]
          _ ≤ 1 := hz.le
      have hle_p : Filter.map gW atTop ≤ 𝓟 K :=
        le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hgW_mem))
      obtain ⟨g₀, hg₀K, hcl⟩ := hK_cpt.exists_clusterPt hle_p
      have hg₀_norm_le : ‖g₀.toStrongDual‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        rw [one_mul]
        by_cases hz : z = 0
        · subst hz; simp
        · have hball : ∀ ε : ℝ, 0 < ε → ‖g₀ z‖ ≤ ‖z‖ + ε := fun ε hε ↦ by
            have hmem : ((‖z‖ + ε)⁻¹ • z) ∈ Metric.ball (0 : E) 1 := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [norm_nonneg z]))]
              exact (inv_mul_lt_iff₀ (by linarith [norm_nonneg z])).mpr (by linarith)
            have hp : ‖g₀ ((‖z‖ + ε)⁻¹ • z)‖ ≤ 1 := by
              change g₀ ∈ WeakDual.polar ℝ (Metric.ball (0 : E) 1) at hg₀K
              rw [WeakDual.polar_def] at hg₀K
              exact hg₀K _ hmem
            rw [map_smul, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [norm_nonneg z]))] at hp
            have := (inv_mul_le_iff₀ (by linarith [norm_nonneg z])).mp hp
            linarith
          by_contra hlt
          push Not at hlt
          change ‖z‖ < ‖g₀ z‖ at hlt
          linarith [hball ((‖g₀ z‖ - ‖z‖) / 2) (by linarith)]
      -- Evaluate cluster point at `d`: `g n d → ‖d‖`, so `g₀ d = ‖d‖`.
      have hgd_lim : Tendsto (fun n : ℕ ↦ (gW n) d) atTop (𝓝 ‖d‖) := by
        have hstep : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖d + ((n + 1 : ℝ)⁻¹) • w‖) atTop (𝓝 ‖d‖) := by
          have : Tendsto (fun n : ℕ ↦ d + ((n + 1 : ℝ)⁻¹) • w) atTop (𝓝 (d + (0 : ℝ) • w)) :=
            tendsto_const_nhds.add (hstep.smul_const w)
          simpa only [zero_smul, add_zero] using this.norm
        have hrem_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (g n) w) atTop (𝓝 0) :=
          squeeze_zero_norm
            (f := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (g n) w)
            (a := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖w‖)
            (fun n ↦ by
              rw [norm_mul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (((g n).le_opNorm w).trans (by rw [hgn n, one_mul])) (by positivity))
            (by simpa only [zero_mul] using hstep.mul_const ‖w‖)
        have heq : (fun n : ℕ ↦ (gW n) d) =
            fun n : ℕ ↦ ‖d + ((n + 1 : ℝ)⁻¹) • w‖ - (n + 1 : ℝ)⁻¹ * (g n) w := by
          ext n
          have h := hgx n
          rw [map_add, map_smul, smul_eq_mul] at h
          change (g n) d = _
          linarith
        rw [heq]
        simpa only [sub_zero] using hnorm_lim.sub hrem_lim
      have hcl_d : ClusterPt (g₀ d) (Filter.map (fun n ↦ (gW n) d) atTop) := by
        have hmap := hcl.map (WeakDual.eval_continuous d).continuousAt tendsto_map
        rw [Filter.map_map] at hmap
        exact hmap
      have hg₀d : g₀ d = ‖d‖ :=
        eq_of_nhds_neBot (hcl_d.mono hgd_lim)
      -- Hence `‖g₀‖ = 1`.
      have hg₀_norm : ‖g₀.toStrongDual‖ = 1 := by
        refine le_antisymm hg₀_norm_le ?_
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
        have h1 : ‖d‖ ≤ ‖g₀.toStrongDual‖ * ‖d‖ := by
          calc ‖d‖ = g₀.toStrongDual d := hg₀d.symm
            _ ≤ ‖g₀.toStrongDual d‖ := le_abs_self _
            _ ≤ ‖g₀.toStrongDual‖ * ‖d‖ := g₀.toStrongDual.le_opNorm d
        nlinarith only [h1, hd_pos]
      -- Evaluate cluster point at `w`: `(g n) w ≥ 0` for all `n`, so `g₀ w ≥ 0`.
      have hgw_nn : ∀ n : ℕ, 0 ≤ (gW n) w := fun n ↦ by
        have h1 := hpos ((n + 1 : ℝ)⁻¹) (by positivity)
        have h2 := hgx n
        rw [map_add, map_smul, smul_eq_mul] at h2
        have h3 : (g n) d ≤ ‖d‖ :=
          (le_abs_self _).trans (((g n).le_opNorm d).trans (by rw [hgn n, one_mul]))
        have h4 : 0 ≤ (n + 1 : ℝ)⁻¹ * (g n) w := by linarith
        exact nonneg_of_mul_nonneg_right h4 (by positivity)
      have hcl_w : ClusterPt (g₀ w) (Filter.map (fun n ↦ (gW n) w) atTop) := by
        have hmap := hcl.map (WeakDual.eval_continuous w).continuousAt tendsto_map
        rw [Filter.map_map] at hmap
        exact hmap
      have hg₀w : 0 ≤ g₀ w := by
        have hle_Ici : Filter.map (fun n ↦ (gW n) w) atTop ≤ 𝓟 (Ici 0) :=
          le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hgw_nn))
        exact isClosed_Ici.mem_of_nhdsWithin_neBot (hcl_w.mono hle_Ici)
      refine ⟨‖d‖ • g₀.toStrongDual, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg d), hg₀_norm, mul_one]
      · simp only [smul_apply, smul_eq_mul]; change ‖d‖ * g₀ d = ‖d‖ ^ 2; rw [hg₀d, sq]
      · simp only [smul_apply, smul_eq_mul]; exact mul_nonneg (norm_nonneg d) hg₀w
  · intro h x y u v hu hv lam hlam
    obtain ⟨f, ⟨hfn, hfx⟩, hfv⟩ := h hu hv
    by_cases hxy : x - y = 0
    · rw [hxy, norm_zero]; exact norm_nonneg _
    · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
      have h1 : ‖x - y‖ ^ 2 ≤ f ((x - y) + lam • (u - v)) := by
        rw [map_add, map_smul, smul_eq_mul, hfx]
        nlinarith only [hfv, hlam]
      have h2 : f ((x - y) + lam • (u - v)) ≤ ‖f‖ * ‖(x - y) + lam • (u - v)‖ :=
        (le_abs_self _).trans (f.le_opNorm _)
      rw [hfn] at h2
      nlinarith only [h1, h2, hnorm_pos]

/-- **Bracket characterization of accretivity** on any real normed space. -/
theorem isAccretive_iff_normBracket (A : SetValuedOperator E) :
    A.IsAccretive ↔ ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y → 0 ≤ normBracket (x - y) (u - v) := by
  simp only [IsAccretive, normBracket_nonneg_iff]

/-- Monotonicity of `IsOmegaAccretive` in `ω`. -/
theorem IsOmegaAccretive.mono {A : SetValuedOperator E} {ω₁ ω₂ : ℝ}
    (hA : A.IsOmegaAccretive ω₁) (hω : ω₁ ≤ ω₂) : A.IsOmegaAccretive ω₂ := by
  intro x y u v hu hv lam hlam
  rcases hu with ⟨u₀, hu₀, rfl⟩
  rcases hv with ⟨v₀, hv₀, rfl⟩
  let d := x - y
  let w₁ := (u₀ + ω₁ • x) - (v₀ + ω₁ • y)
  let w₂ := (u₀ + ω₂ • x) - (v₀ + ω₂ • y)
  have hw : w₂ = w₁ + (ω₂ - ω₁) • d := by
    dsimp only [w₁, w₂, d]
    rw [sub_smul]
    module
  have hbase := hA ⟨u₀, hu₀, rfl⟩ ⟨v₀, hv₀, rfl⟩ lam hlam
  change ‖d‖ ≤ ‖d + lam • w₁‖ at hbase
  have hgoal : d + lam • w₂ = (1 + lam * (ω₂ - ω₁)) • d + lam • w₁ := by
    rw [hw, smul_add, smul_smul, add_smul, one_smul]; abel
  change ‖d‖ ≤ ‖d + lam • w₂‖
  rw [hgoal]
  have hc : 0 ≤ lam * (ω₂ - ω₁) := mul_nonneg hlam.le (sub_nonneg.mpr hω)
  let α : ℝ := 1 + lam * (ω₂ - ω₁)
  have hα : 1 ≤ α := by dsimp [α]; linarith
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hrew : α • d + lam • w₁ = α • (d + (lam / α) • w₁) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hα_pos.ne']
  rw [hrew, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hbase' := hA ⟨u₀, hu₀, rfl⟩ ⟨v₀, hv₀, rfl⟩ (lam / α) (div_pos hlam hα_pos)
  change ‖d‖ ≤ ‖d + (lam / α) • w₁‖ at hbase'
  nlinarith only [hα, hbase', norm_nonneg d]

/-- **Metric characterization of `ω`-accretivity for arbitrary `ω : ℝ`.** -/
theorem isOmegaAccretive_iff (A : SetValuedOperator E) (ω : ℝ) :
    A.IsOmegaAccretive ω ↔
      ∀ ⦃x y u v : E⦄, u ∈ A x → v ∈ A y →
        ∀ lam : ℝ, 0 < lam → lam * ω < 1 →
          (1 - lam * ω) * ‖x - y‖ ≤ ‖(x - y) + lam • (u - v)‖ := by
  constructor
  · intro hA x y u v hu hv lam hlam hlamω
    have hdenom : 0 < 1 - lam * ω := sub_pos.mpr hlamω
    let mu : ℝ := lam / (1 - lam * ω)
    have hmu : 0 < mu := div_pos hlam hdenom
    have h := hA ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ mu hmu
    have heq : (x - y) + mu • ((u + ω • x) - (v + ω • y)) =
        (1 - lam * ω)⁻¹ • ((x - y) + lam • (u - v)) := by
      have h1 : 1 + mu * ω = (1 - lam * ω)⁻¹ := by
        dsimp only [mu]; field_simp [hdenom.ne']; ring
      have h2 : mu = (1 - lam * ω)⁻¹ * lam := by
        dsimp only [mu]; ring
      calc (x - y) + mu • ((u + ω • x) - (v + ω • y))
          = (x - y) + mu • ((u - v) + ω • (x - y)) := by congr 2; module
        _ = (1 + mu * ω) • (x - y) + mu • (u - v) := by
            rw [smul_add, smul_smul, add_smul, one_smul]; abel
        _ = (1 - lam * ω)⁻¹ • (x - y) + ((1 - lam * ω)⁻¹ * lam) • (u - v) := by rw [h1, h2]
        _ = (1 - lam * ω)⁻¹ • ((x - y) + lam • (u - v)) := by rw [smul_add, smul_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom.le)] at h
    have hm := mul_le_mul_of_nonneg_left h hdenom.le
    rw [← mul_assoc, mul_inv_cancel₀ hdenom.ne', one_mul] at hm
    exact hm
  · intro h x y u' v' hu' hv' mu hmu
    rcases hu' with ⟨u, hu, rfl⟩
    rcases hv' with ⟨v, hv, rfl⟩
    have hpos_case : ∀ t : ℝ, 0 < t → 0 < 1 + t * ω →
        ‖x - y‖ ≤ ‖(x - y) + t • ((u + ω • x) - (v + ω • y))‖ := by
      intro t ht h1t
      let lam : ℝ := t / (1 + t * ω)
      have hlam : 0 < lam := div_pos ht h1t
      have hlamω : 1 - lam * ω = (1 + t * ω)⁻¹ := by
        dsimp only [lam]; field_simp [h1t.ne']; ring
      have hlt : lam * ω < 1 := by
        have : 0 < 1 - lam * ω := by rw [hlamω]; positivity
        linarith
      have hb := h hu hv lam hlam hlt
      rw [hlamω] at hb
      have hm := mul_le_mul_of_nonneg_left hb h1t.le
      rw [← mul_assoc, mul_inv_cancel₀ h1t.ne', one_mul] at hm
      have heq : (1 + t * ω) • ((x - y) + lam • (u - v)) =
          (x - y) + t • ((u + ω • x) - (v + ω • y)) := by
        calc (1 + t * ω) • ((x - y) + lam • (u - v))
            = (1 + t * ω) • (x - y) + ((1 + t * ω) * lam) • (u - v) := by
              rw [smul_add, smul_smul]
          _ = (x - y) + (t * ω) • (x - y) + t • (u - v) := by
              rw [add_smul, one_smul, mul_div_cancel₀ _ h1t.ne']
          _ = (x - y) + t • ((u + ω • x) - (v + ω • y)) := by
              rw [add_assoc, ← smul_smul, ← smul_add]; congr 2; module
      calc ‖x - y‖ ≤ (1 + t * ω) * ‖(x - y) + lam • (u - v)‖ := hm
        _ = ‖(1 + t * ω) • ((x - y) + lam • (u - v))‖ := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le]
        _ = ‖(x - y) + t • ((u + ω • x) - (v + ω • y))‖ := by rw [heq]
    by_cases h1mu : 0 < 1 + mu * ω
    · exact hpos_case mu hmu h1mu
    · have hωneg : ω < 0 := by nlinarith only [hmu, h1mu]
      let t : ℝ := (-2 * ω)⁻¹
      have ht_pos : 0 < t := by dsimp [t]; exact inv_pos.mpr (by linarith)
      have h1t : 0 < 1 + t * ω := by
        dsimp [t]
        have : (-2 * ω)⁻¹ * ω = -(1 / 2 : ℝ) := by field_simp [hωneg.ne]
        linarith
      have ht_le : t ≤ mu := by
        have hmu_ge : 1 ≤ mu * (-ω) := by linarith
        have ht_eq : t * (-ω) = 1 / 2 := by dsimp [t]; field_simp [hωneg.ne]
        nlinarith only [hmu_ge, ht_eq, hωneg]
      have hbase := hpos_case t ht_pos h1t
      let d := x - y
      let w := (u + ω • x) - (v + ω • y)
      let θ : ℝ := t / mu
      have hθ0 : 0 < θ := div_pos ht_pos hmu
      have hθ1 : θ ≤ 1 := (div_le_one hmu).mpr ht_le
      have hcomb : d + t • w = θ • (d + mu • w) + (1 - θ) • d := by
        have hθmu : θ * mu = t := div_mul_cancel₀ t hmu.ne'
        calc d + t • w = (θ + (1 - θ)) • d + (θ * mu) • w := by
              rw [add_sub_cancel, one_smul, hθmu]
          _ = θ • (d + mu • w) + (1 - θ) • d := by
              rw [add_smul, mul_smul, smul_add]; abel
      have htri : ‖d + t • w‖ ≤ θ * ‖d + mu • w‖ + (1 - θ) * ‖d‖ := by
        rw [hcomb]
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0.le,
            Real.norm_of_nonneg (sub_nonneg.mpr hθ1)])
      nlinarith only [hbase, htri, hθ0]

/-- Rescaling lemma: solving `(I + λ • A) x = z` is equivalent to solving
`(I + μ • (A + ω • I)) x = (1 - λ * ω)⁻¹ • z` with `μ = λ / (1 - λ * ω)`. -/
theorem mem_add_smul_iff_shift (A : SetValuedOperator E) {ω lam : ℝ} (hlamω : lam * ω < 1)
    (x u z : E) :
    (u ∈ A x ∧ x + lam • u = z) ↔
      (u + ω • x ∈ A.shift ω x ∧
        x + (lam / (1 - lam * ω)) • (u + ω • x) = (1 - lam * ω)⁻¹ • z) := by
  have hd : 0 < 1 - lam * ω := sub_pos.mpr hlamω
  have heq : x + (lam / (1 - lam * ω)) • (u + ω • x) = (1 - lam * ω)⁻¹ • (x + lam • u) := by
    have h1 : 1 + (lam / (1 - lam * ω)) * ω = (1 - lam * ω)⁻¹ := by
      field_simp [hd.ne']; ring
    calc x + (lam / (1 - lam * ω)) • (u + ω • x)
        = (1 + (lam / (1 - lam * ω)) * ω) • x + (lam / (1 - lam * ω)) • u := by
          rw [smul_add, smul_smul, add_smul, one_smul]; abel
      _ = (1 - lam * ω)⁻¹ • x + ((1 - lam * ω)⁻¹ * lam) • u := by
          rw [h1, div_eq_inv_mul]
      _ = (1 - lam * ω)⁻¹ • (x + lam • u) := by rw [smul_add, smul_smul]
  constructor
  · rintro ⟨hu, hx⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rw [heq, hx]
  · rintro ⟨⟨u', hu', h⟩, hx⟩
    have hu_eq : u' = u := add_right_cancel h
    subst hu_eq
    refine ⟨hu', ?_⟩
    rw [heq] at hx
    have := congrArg ((1 - lam * ω) • ·) hx
    simpa only [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] using this

/-- Uniqueness of solutions to `x + λ • u = z`, `u ∈ A x` for `ω`-accretive operators
when `λ > 0` and `λ * ω < 1`. -/
theorem IsOmegaAccretive.eq_of_add_smul_eq {A : SetValuedOperator E} {ω lam : ℝ}
    (hA : A.IsOmegaAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1)
    {x y u v : E} (hu : u ∈ A x) (hv : v ∈ A y) (heq : x + lam • u = y + lam • v) :
    x = y := by
  have hb := (isOmegaAccretive_iff A ω).mp hA hu hv lam hlam hlamω
  have hz : (x - y) + lam • (u - v) = 0 := by
    calc (x - y) + lam • (u - v) = (x + lam • u) - (y + lam • v) := by rw [smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr heq
  rw [hz, norm_zero] at hb
  have hd : 0 < 1 - lam * ω := sub_pos.mpr hlamω
  have hle : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hb hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- `J` is the `λ`-resolvent `(I + λ • A)⁻¹` of a set-valued operator `A`. -/
def IsAccretiveResolvent (A : SetValuedOperator E) (lam : ℝ) (J : E → E) : Prop :=
  ∀ z : E, ∃ u ∈ A (J z), J z + lam • u = z

/-- The canonical `λ`-resolvent map of an `ω`-m-accretive operator. -/
noncomputable def IsOmegaMAccretive.resolvent {A : SetValuedOperator E} {ω : ℝ}
    (hA : A.IsOmegaMAccretive ω) (lam : ℝ) : E → E :=
  if h : 0 < lam ∧ lam * ω < 1 then
    fun z ↦ (hA.2 lam h.1 h.2 z).choose
  else id

theorem IsOmegaMAccretive.isAccretiveResolvent_resolvent {A : SetValuedOperator E} {ω lam : ℝ}
    (hA : A.IsOmegaMAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1) :
    A.IsAccretiveResolvent lam (hA.resolvent lam) := by
  intro z
  have hspec := (hA.2 lam hlam hlamω z).choose_spec
  have hres : hA.resolvent lam z = (hA.2 lam hlam hlamω z).choose := by
    dsimp only [IsOmegaMAccretive.resolvent]
    rw [dite_eq_left (And.intro hlam hlamω)]
  rw [hres]
  exact hspec

theorem IsOmegaMAccretive.resolvent_mem_opDomain {A : SetValuedOperator E} {ω lam : ℝ}
    (hA : A.IsOmegaMAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1) (z : E) :
    hA.resolvent lam z ∈ A.opDomain := by
  obtain ⟨u, hu, _⟩ := hA.isAccretiveResolvent_resolvent hlam hlamω z
  exact ⟨u, hu⟩

/-- **Yosida membership**: `λ⁻¹ • (z - J_λ z) ∈ A (J_λ z)`. -/
theorem IsAccretiveResolvent.yosida_mem {A : SetValuedOperator E} {lam : ℝ} {J : E → E}
    (hJ : A.IsAccretiveResolvent lam J) (hlam : lam ≠ 0) (z : E) :
    lam⁻¹ • (z - J z) ∈ A (J z) := by
  obtain ⟨u, hu, heq⟩ := hJ z
  have hsub : z - J z = lam • u := by
    calc z - J z = (J z + lam • u) - J z := by rw [heq]
      _ = lam • u := by abel
  rw [hsub, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  exact hu

/-- **Resolvent characterization**: if `u ∈ A x`, then `J_λ (x + λ • u) = x`. -/
theorem IsOmegaAccretive.resolvent_eq_of_mem {A : SetValuedOperator E} {ω lam : ℝ} {J : E → E}
    (hA : A.IsOmegaAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1)
    (hJ : A.IsAccretiveResolvent lam J) {x u : E} (hu : u ∈ A x) :
    J (x + lam • u) = x := by
  obtain ⟨v, hv, heq⟩ := hJ (x + lam • u)
  exact hA.eq_of_add_smul_eq hlam hlamω hv hu heq

/-- **Sharp `(1 - λ * ω)⁻¹`-Lipschitz estimate for resolvents of `ω`-accretive operators.** -/
theorem IsOmegaAccretive.norm_resolvent_sub_le {A : SetValuedOperator E} {ω lam : ℝ} {J : E → E}
    (hA : A.IsOmegaAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1)
    (hJ : A.IsAccretiveResolvent lam J) (x y : E) :
    ‖J x - J y‖ ≤ (1 - lam * ω)⁻¹ * ‖x - y‖ := by
  obtain ⟨u, hu, hux⟩ := hJ x
  obtain ⟨v, hv, hvy⟩ := hJ y
  have hb := (isOmegaAccretive_iff A ω).mp hA hu hv lam hlam hlamω
  have heq : (J x - J y) + lam • (u - v) = x - y := by
    calc (J x - J y) + lam • (u - v) = (J x + lam • u) - (J y + lam • v) := by
          rw [smul_sub]; abel
      _ = x - y := by rw [hux, hvy]
  rw [heq] at hb
  have hd : 0 < 1 - lam * ω := sub_pos.mpr hlamω
  have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at hm

/-- **One-step displacement estimate**: if `v ∈ A p`, then
`‖J_λ p - p‖ ≤ λ * (1 - λ * ω)⁻¹ * ‖v‖`. -/
theorem IsOmegaAccretive.norm_resolvent_sub_self_le {A : SetValuedOperator E} {ω lam : ℝ}
    {J : E → E} (hA : A.IsOmegaAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1)
    (hJ : A.IsAccretiveResolvent lam J) {p v : E} (hv : v ∈ A p) :
    ‖J p - p‖ ≤ lam * (1 - lam * ω)⁻¹ * ‖v‖ := by
  have hfix := hA.resolvent_eq_of_mem hlam hlamω hJ hv
  have hlip := hA.norm_resolvent_sub_le hlam hlamω hJ p (p + lam • v)
  rw [hfix, show p - (p + lam • v) = -(lam • v) by abel,
    norm_neg, norm_smul, Real.norm_of_nonneg hlam.le] at hlip
  linarith

/-- **Crandall–Liggett resolvent identity** (purely algebraic, no inner products):
`J_μ ((μ / λ) • x + (1 - μ / λ) • J_λ x) = J_λ x`. -/
theorem IsOmegaAccretive.resolvent_identity {A : SetValuedOperator E} {ω lam mu : ℝ}
    {J K : E → E} (hA : A.IsOmegaAccretive ω)
    (hlam : 0 < lam) (hmu : 0 < mu) (hmuω : mu * ω < 1)
    (hJ : A.IsAccretiveResolvent lam J) (hK : A.IsAccretiveResolvent mu K) (x : E) :
    K ((mu / lam) • x + (1 - mu / lam) • J x) = J x := by
  have hu : lam⁻¹ • (x - J x) ∈ A (J x) := hJ.yosida_mem hlam.ne' x
  have heq : J x + mu • (lam⁻¹ • (x - J x)) = (mu / lam) • x + (1 - mu / lam) • J x := by
    rw [smul_smul, show mu * lam⁻¹ = mu / lam by ring, smul_sub, sub_smul, one_smul]
    abel
  rw [← heq]
  exact hA.resolvent_eq_of_mem hmu hmuω hK hu

/-- **Yosida approximation** `A_λ(x) = λ⁻¹ • (x - J_λ x)` for an `ω`-m-accretive operator. -/
noncomputable def IsOmegaMAccretive.yosidaApprox {A : SetValuedOperator E} {ω : ℝ}
    (hA : A.IsOmegaMAccretive ω) (lam : ℝ) (x : E) : E :=
  lam⁻¹ • (x - hA.resolvent lam x)

/-- Lipschitz bound on the Yosida approximation `A_λ`. -/
theorem IsOmegaMAccretive.norm_yosidaApprox_sub_le {A : SetValuedOperator E} {ω lam : ℝ}
    (hA : A.IsOmegaMAccretive ω) (hlam : 0 < lam) (hlamω : lam * ω < 1) (x y : E) :
    ‖hA.yosidaApprox lam x - hA.yosidaApprox lam y‖ ≤
      lam⁻¹ * (1 + (1 - lam * ω)⁻¹) * ‖x - y‖ := by
  simp only [yosidaApprox, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  have hrew : (x - hA.resolvent lam x) - (y - hA.resolvent lam y) =
      (x - y) - (hA.resolvent lam x - hA.resolvent lam y) := by abel
  rw [hrew]
  have hlip := hA.1.norm_resolvent_sub_le hlam hlamω
    (hA.isAccretiveResolvent_resolvent hlam hlamω) x y
  have htri : ‖(x - y) - (hA.resolvent lam x - hA.resolvent lam y)‖ ≤
      ‖x - y‖ + ‖hA.resolvent lam x - hA.resolvent lam y‖ := norm_sub_le _ _
  have hsum : ‖x - y‖ + ‖hA.resolvent lam x - hA.resolvent lam y‖ ≤
      (1 + (1 - lam * ω)⁻¹) * ‖x - y‖ := by linarith
  calc lam⁻¹ * ‖(x - y) - (hA.resolvent lam x - hA.resolvent lam y)‖
      ≤ lam⁻¹ * ((1 + (1 - lam * ω)⁻¹) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ * (1 + (1 - lam * ω)⁻¹) * ‖x - y‖ := by ring

end RealNormed

section RealBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Single-step range theorem for accretive operators** (Banach contraction):
if `A` is accretive and `range (I + μ₀ • A) = univ` for some `μ₀ > 0`, then
`range (I + μ • A) = univ` for every `μ > 0`, so `A` is m-accretive ([crandall1971]). -/
@[main_result, cite crandall1971 "Range invariance for accretive operators"
  (relation := exact)]
theorem IsAccretive.isMAccretive_of_surjective {A : SetValuedOperator E} (hA : A.IsAccretive)
    {mu0 : ℝ} (hmu0 : 0 < mu0) (hsurj : ∀ z : E, ∃ x u : E, u ∈ A x ∧ x + mu0 • u = z) :
    A.IsMAccretive := by
  have hstep : ∀ {a b : ℝ}, 0 < a → (∀ z : E, ∃ x u : E, u ∈ A x ∧ x + a • u = z) →
      a / 2 < b → ∀ z : E, ∃ x u : E, u ∈ A x ∧ x + b • u = z := by
    intro a b ha hsurj_a hba z
    have hb : 0 < b := lt_trans (by linarith) hba
    let J : E → E := fun w ↦ (hsurj_a w).choose
    have hJ : A.IsAccretiveResolvent a J := fun w ↦ (hsurj_a w).choose_spec
    have hA0 : A.IsOmegaAccretive 0 := by
      rw [isOmegaAccretive_iff]
      intro x y u v hu hv lam hlam _
      simpa only [mul_zero, sub_zero, one_mul] using hA hu hv lam hlam
    have hJ_lip : LipschitzWith 1 J := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa only [mul_zero, sub_zero, inv_one, one_mul] using
        hA0.norm_resolvent_sub_le ha (by simp) hJ x y
    let κ : ℝ := |1 - a / b|
    have hκ_lt : κ < 1 := by
      dsimp only [κ]
      rw [abs_lt]
      constructor
      · have : a / b < 2 := (div_lt_iff₀ hb).mpr (by linarith)
        linarith
      · have : 0 < a / b := div_pos ha hb
        linarith
    let Φ : E → E := fun w ↦ J ((a / b) • z + (1 - a / b) • w)
    have hΦ_lip : ContractingWith ⟨κ, abs_nonneg _⟩ Φ := by
      refine ⟨by exact_mod_cast hκ_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ x - Φ y‖
          ≤ ‖((a / b) • z + (1 - a / b) • x) - ((a / b) • z + (1 - a / b) • y)‖ := by
            have := hJ_lip.dist_le_mul
              ((a / b) • z + (1 - a / b) • x) ((a / b) • z + (1 - a / b) • y)
            simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using this
        _ = ‖(1 - a / b) • (x - y)‖ := by congr 1; rw [smul_sub]; abel
        _ = κ * ‖x - y‖ := by rw [norm_smul, Real.norm_eq_abs]
    let x : E := hΦ_lip.fixedPoint Φ
    have hx : Φ x = x := hΦ_lip.fixedPoint_isFixedPt
    have hu : a⁻¹ • ((a / b) • z + (1 - a / b) • x - x) ∈ A x := by
      have hy := hJ.yosida_mem ha.ne' ((a / b) • z + (1 - a / b) • x)
      change a⁻¹ • ((a / b) • z + (1 - a / b) • x - Φ x) ∈ A (Φ x) at hy
      rwa [hx] at hy
    refine ⟨x, a⁻¹ • ((a / b) • z + (1 - a / b) • x - x), hu, ?_⟩
    rw [smul_smul, show b * a⁻¹ = b / a by ring]
    have hsimp : (a / b) • z + (1 - a / b) • x - x = (a / b) • (z - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsimp, smul_smul, div_mul_div_cancel₀ ha.ne', div_self hb.ne', one_smul]
    abel
  refine ⟨hA, fun lam hlam z ↦ ?_⟩
  by_cases hge : mu0 / 2 < lam
  · exact hstep hmu0 hsurj hge z
  · -- Shrink the parameter by `3 / 4` inductively until it drops below `2 * lam`.
    have hstep34 : ∀ n : ℕ, ∀ w : E, ∃ x u : E, u ∈ A x ∧ x + (mu0 * (3 / 4 : ℝ) ^ n) • u = w := by
      intro n
      induction n with
      | zero => simpa only [pow_zero, mul_one] using hsurj
      | succ n ih =>
        have ha : 0 < mu0 * (3 / 4 : ℝ) ^ n := mul_pos hmu0 (by positivity)
        refine hstep ha ih ?_
        rw [pow_succ]
        linarith
    have htend : Tendsto (fun n : ℕ ↦ mu0 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using hpow.const_mul mu0
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 2) hlam)))
    have ha : 0 < mu0 * (3 / 4 : ℝ) ^ n := mul_pos hmu0 (by positivity)
    exact hstep ha (hstep34 n) (by linarith [hn n le_rfl]) z

/-- **Equivalence of `ω`-m-accretivity and m-accretivity of `A + ω • I`** for all `ω : ℝ`
on a real Banach space ([crandall1971]). -/
@[main_result, cite crandall1971 "Shift characterization of ω-m-accretive operators"
  (relation := exact)]
theorem isOmegaMAccretive_iff_shift (A : SetValuedOperator E) (ω : ℝ) :
    A.IsOmegaMAccretive ω ↔ (A.shift ω).IsMAccretive := by
  constructor
  · rintro ⟨hA, hrange⟩
    by_cases hω : 0 ≤ ω
    · refine ⟨hA, fun mu hmu z ↦ ?_⟩
      have hd : 0 < 1 + mu * ω := by positivity
      let lam : ℝ := mu / (1 + mu * ω)
      have hlam : 0 < lam := div_pos hmu hd
      have hlamω : lam * ω < 1 := by
        dsimp only [lam]
        rw [div_mul_eq_mul_div, div_lt_one hd]
        linarith
      obtain ⟨x, u, hu, hx⟩ := hrange lam hlam hlamω ((1 - lam * ω) • z)
      have hmu_eq : lam / (1 - lam * ω) = mu := by
        dsimp only [lam]; field_simp [hd.ne']; ring
      have hmem := (mem_add_smul_iff_shift A hlamω x u ((1 - lam * ω) • z)).mp ⟨hu, hx⟩
      rw [hmu_eq, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hlamω).ne', one_smul] at hmem
      exact ⟨x, u + ω • x, hmem.1, hmem.2⟩
    · push Not at hω
      let mu0 : ℝ := 1 / (1 - ω)
      have hmu0 : 0 < mu0 := div_pos zero_lt_one (by linarith)
      have hsurj : ∀ z : E, ∃ x u' : E, u' ∈ A.shift ω x ∧ x + mu0 • u' = z := by
        intro z
        have hlamω : (1 : ℝ) * ω < 1 := by linarith
        obtain ⟨x, u, hu, hx⟩ := hrange 1 zero_lt_one hlamω ((1 - 1 * ω) • z)
        have hmem := (mem_add_smul_iff_shift A hlamω x u ((1 - 1 * ω) • z)).mp ⟨hu, hx⟩
        rw [smul_smul, inv_mul_cancel₀ (sub_pos.mpr hlamω).ne', one_smul] at hmem
        exact ⟨x, u + ω • x, hmem.1, by simpa only [mu0, one_mul] using hmem.2⟩
      exact hA.isMAccretive_of_surjective hmu0 hsurj
  · rintro ⟨hA, hrange⟩
    refine ⟨hA, fun lam hlam hlamω z ↦ ?_⟩
    have hd : 0 < 1 - lam * ω := sub_pos.mpr hlamω
    obtain ⟨x, u', hu', hx⟩ := hrange (lam / (1 - lam * ω)) (div_pos hlam hd) ((1 - lam * ω)⁻¹ • z)
    rcases hu' with ⟨u, hu, rfl⟩
    have hmem := (mem_add_smul_iff_shift A hlamω x u z).mpr ⟨⟨u, hu, rfl⟩, hx⟩
    exact ⟨x, u, hmem.1, hmem.2⟩

end RealBanach

section HilbertBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every monotone operator on a real inner product space is accretive. -/
theorem IsMonotone.isAccretive {A : SetValuedOperator H} (hA : A.IsMonotone) : A.IsAccretive := by
  intro x y u v hu hv lam hlam
  have hsq : ‖x - y‖ ^ 2 ≤ ‖(x - y) + lam • (u - v)‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le]
    have hm : 0 ≤ ⟪x - y, u - v⟫_ℝ := by
      rw [real_inner_comm]
      exact hA hu hv
    nlinarith only [hm, hlam, sq_nonneg (lam * ‖u - v‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Every maximal-monotone operator on a real Hilbert space is `0`-m-accretive. -/
theorem IsMaximallyMonotone.isOmegaMAccretive_zero [CompleteSpace H] {A : SetValuedOperator H}
    (hA : A.IsMaximallyMonotone) : A.IsOmegaMAccretive 0 := by
  refine ⟨?_, fun lam hlam _ z ↦ ?_⟩
  · have hshift : A.shift 0 = A := by
      ext x u
      simp [shift]
    rw [IsOmegaAccretive, hshift]
    exact hA.isMonotone.isAccretive
  · obtain ⟨x, hx⟩ := hA.exists_mem_resolvent hlam z
    rcases hx with ⟨u, hu, rfl⟩
    exact ⟨x, u, hu, rfl⟩

end HilbertBridge

end OptimizationDynamics.SetValuedOperator
