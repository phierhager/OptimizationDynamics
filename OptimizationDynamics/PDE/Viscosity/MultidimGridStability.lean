/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Multidim
public import OptimizationDynamics.PDE.Viscosity.MultidimComparison
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multidimensional half-relaxed-limit stability and Barles–Souganidis convergence

For first-order Hamilton–Jacobi equations `∂ₜu + F(x, u, Du) = 0` on a compact time–space
cylinder `[0, T] × K ⊆ ℝ × H` (`[FiniteDimensional ℝ H]`), monotonicity, stability, and
consistency of a time-marching scheme on finite refining spatial node sets imply that the
upper and lower half-relaxed limits are respectively a viscosity subsolution and a viscosity
supersolution. Together with a comparison principle ordering the two half-relaxed limits, this
yields continuity of the limit and uniform convergence on the grid nodes.

## Main results

* `relaxedUpper_upperSemicontinuousOn`, `relaxedLower_lowerSemicontinuousOn`,
  `relaxedLower_le_relaxedUpper`: basic regularity and ordering of half-relaxed limits.
* `upperHalfRelaxedLimit_isSubsolution`: Barles–Souganidis subsolution half-relaxed limit.
* `lowerHalfRelaxedLimit_isSupersolution`: Barles–Souganidis supersolution half-relaxed limit.
* `tendstoUniformlyOn_grid_of_relaxed_comparison`: uniform convergence once comparison holds.
* `barlesSouganidis_uniform_grid_convergence_multidim`: full multidimensional convergence
  theorem for monotone, stable, consistent schemes.

## References

* [barlessouganidis1991], Theorem 2.1.
* [bardi1997], Chapter VI, §1.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity.Multidim

open Set Filter Topology
open scoped InnerProductSpace

section GridDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- A refining sequence of finite spatial node sets covering a compact domain `K ⊆ H` with
vanishing mesh size `η j → 0` and positive time steps `h j → 0`. -/
structure IsRefiningMultidimGrid (K : Set H) (nodes : ℕ → Set H) (h : ℕ → ℝ) : Prop where
  /-- Every node lies in the spatial domain `K`. -/
  subset : ∀ j, nodes j ⊆ K
  /-- Each spatial grid level has finitely many nodes. -/
  finite : ∀ j, (nodes j).Finite
  /-- Positive time step at refinement level `j`. -/
  step_pos : ∀ j, 0 < h j
  /-- Vanishing time steps. -/
  step_tendsto : Tendsto h atTop (𝓝 0)
  /-- Asymptotic density in `K` with vanishing mesh size. -/
  mesh : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ j, ∀ x ∈ K, ∃ y ∈ nodes j, ‖y - x‖ ≤ η j

/-- Uniform `L^∞` stability of a discrete scheme `V j n x` up to horizon `T`. -/
def IsStable (T : ℝ) (nodes : ℕ → Set H) (h : ℕ → ℝ) (V : ℕ → ℕ → H → ℝ) : Prop :=
  ∃ R : ℝ, ∀ j n : ℕ, (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R

/-- Monotonicity (order preservation) of a one-step discrete update operator. -/
def IsMonotoneStep (nodes : ℕ → Set H) (step : ℕ → (H → ℝ) → H → ℝ) : Prop :=
  ∀ j (u v : H → ℝ), (∀ y ∈ nodes j, u y ≤ v y) → ∀ x ∈ nodes j, step j u x ≤ step j v x

/-- Discrete test residual for a one-step time-marching scheme on a `C¹` test function `φ`
shifted by `d`. -/
noncomputable def testResidual (h : ℕ → ℝ) (step : ℕ → (H → ℝ) → H → ℝ)
    (φ : ℝ → H → ℝ) (d : ℝ) (j n : ℕ) (x : H) : ℝ :=
  (φ (n * h j) x + d - step j (fun y ↦ φ ((n - 1 : ℕ) * h j) y + d) x) / h j

/-- Consistency of a discrete one-step scheme with `∂ₜu + F(x, u, Du) = 0` at all points of
`J ×ˢ X` along sequences of refining grid points and constant value shifts. -/
def IsConsistentOn [InnerProductSpace ℝ H] (F : H → ℝ → H → ℝ) (J : Set ℝ) (X : Set H)
    (nodes : ℕ → Set H) (h : ℕ → ℝ) (step : ℕ → (H → ℝ) → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H),
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    ∀ t ∈ J, ∀ x ∈ X, ∀ d : ℝ,
    ∀ (j n : ℕ → ℕ) (y : ℕ → H) (shift : ℕ → ℝ),
      Tendsto j atTop atTop →
      (∀ᶠ i in atTop, 0 < n i ∧ y i ∈ nodes (j i)) →
      Tendsto (fun i ↦ (n i : ℝ) * h (j i)) atTop (𝓝 t) →
      Tendsto y atTop (𝓝 x) →
      Tendsto shift atTop (𝓝 d) →
      Tendsto (fun i ↦ testResidual h step φ (shift i) (j i) (n i) (y i)) atTop
        (𝓝 (φt t x + F x (φ t x + d) (φx t x)))

/-- Upper half-relaxed limit `u*(t, x) = limsup_{(j, n h_j, y) → (∞, t, x)} V j n y` on
`[0, T] × K`. -/
noncomputable def relaxedUpper (T : ℝ) (nodes : ℕ → Set H) (h : ℕ → ℝ)
    (V : ℕ → ℕ → H → ℝ) (t : ℝ) (x : H) : ℝ :=
  ⨅ m : ℕ, sSup { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
    m ≤ j ∧ (n : ℝ) * h j ≤ T ∧ |(n : ℝ) * h j - t| < 1 / (m + 1 : ℝ) ∧
    ‖y - x‖ < 1 / (m + 1 : ℝ) ∧ r = V j n y }

/-- Lower half-relaxed limit `u_*(t, x) = liminf_{(j, n h_j, y) → (∞, t, x)} V j n y`,
defined by sign reversal. -/
noncomputable def relaxedLower (T : ℝ) (nodes : ℕ → Set H) (h : ℕ → ℝ)
    (V : ℕ → ℕ → H → ℝ) (t : ℝ) (x : H) : ℝ :=
  -relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x

private def nearbyVals (T : ℝ) (nodes : ℕ → Set H) (h : ℕ → ℝ) (V : ℕ → ℕ → H → ℝ)
    (t : ℝ) (x : H) (m : ℕ) : Set ℝ :=
  { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
    m ≤ j ∧ (n : ℝ) * h j ≤ T ∧ |(n : ℝ) * h j - t| < 1 / (m + 1 : ℝ) ∧
    ‖y - x‖ < 1 / (m + 1 : ℝ) ∧ r = V j n y }

private theorem nearbyVals_nonempty {K : Set H} {T : ℝ} {nodes : ℕ → Set H} {h : ℕ → ℝ}
    {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ K) (m : ℕ) :
    (nearbyVals T nodes h V t x m).Nonempty := by
  obtain ⟨η, hη_tend, hη_mesh⟩ := hg.mesh
  have hε : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
  have h1 : ∀ᶠ j in atTop, h j < 1 / (m + 1 : ℝ) :=
    hg.step_tendsto.eventually (Iio_mem_nhds hε)
  have h2 : ∀ᶠ j in atTop, η j < 1 / (m + 1 : ℝ) :=
    hη_tend.eventually (Iio_mem_nhds hε)
  obtain ⟨j, hj, hhj, hηj⟩ := ((eventually_ge_atTop m).and (h1.and h2)).exists
  obtain ⟨y, hy_mem, hy_dist⟩ := hη_mesh j x hx
  set n : ℕ := Nat.floor (t / h j)
  have hpos : 0 < h j := hg.step_pos j
  have hdiv_nn : 0 ≤ t / h j := div_nonneg ht.1 hpos.le
  have hn_le : (n : ℝ) * h j ≤ t := (le_div_iff₀ hpos).mp (Nat.floor_le hdiv_nn)
  have ht_lt : t < ((n : ℝ) + 1) * h j := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have htdist : |(n : ℝ) * h j - t| < 1 / (m + 1 : ℝ) := by
    rw [abs_lt]; constructor <;> linarith
  exact ⟨V j n y, j, n, y, hy_mem, hj, hn_le.trans ht.2, htdist,
    lt_of_le_of_lt hy_dist hηj, rfl⟩

private theorem nearbyVals_bddAbove {T R : ℝ} {nodes : ℕ → Set H} {h : ℕ → ℝ}
    {V : ℕ → ℕ → H → ℝ} (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R)
    (t : ℝ) (x : H) (m : ℕ) : BddAbove (nearbyVals T nodes h V t x m) := by
  refine ⟨R, ?_⟩
  rintro _ ⟨j, n, y, hy, _, hnt, _, _, rfl⟩
  exact (le_abs_self _).trans (hV j n hnt y hy)

private theorem nearbyVals_sSup_ge {K : Set H} {T R : ℝ} {nodes : ℕ → Set H} {h : ℕ → ℝ}
    {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ K) (m : ℕ) :
    -R ≤ sSup (nearbyVals T nodes h V t x m) := by
  obtain ⟨_, j, n, y, hy, hjm, hnt, htd, hwd, rfl⟩ := nearbyVals_nonempty hg ht hx (V := V) m
  have hlb : -R ≤ V j n y := by linarith [(abs_le.mp (hV j n hnt y hy)).1]
  exact hlb.trans (le_csSup (nearbyVals_bddAbove hV t x m) ⟨j, n, y, hy, hjm, hnt, htd, hwd, rfl⟩)

/-- Upper semicontinuity of the upper half-relaxed limit on `[0, T] × K`. -/
theorem relaxedUpper_upperSemicontinuousOn {K : Set H} {T R : ℝ} {nodes : ℕ → Set H}
    {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R) :
    UpperSemicontinuousOn (Function.uncurry (relaxedUpper T nodes h V)) (Icc 0 T ×ˢ K) := by
  intro q hq y hy
  change relaxedUpper T nodes h V q.1 q.2 < y at hy
  obtain ⟨m, hm⟩ : ∃ m : ℕ, sSup (nearbyVals T nodes h V q.1 q.2 m) < y := by
    by_contra hcon
    push Not at hcon
    exact not_le.mpr hy (le_ciInf hcon)
  have hδ : (0 : ℝ) < 1 / (2 * (m + 1 : ℝ)) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q hδ), self_mem_nhdsWithin]
    with z hz hzQ
  set k : ℕ := 2 * m + 1
  have hkm : m ≤ k := by omega
  have hkval : (1 : ℝ) / (k + 1 : ℝ) = 1 / (2 * (m + 1 : ℝ)) := by
    dsimp [k]; push_cast; ring_nf
  have hsub : nearbyVals T nodes h V z.1 z.2 k ⊆ nearbyVals T nodes h V q.1 q.2 m := by
    rintro r ⟨j, n, w, hw, hjk, hnt, htd, hwd, rfl⟩
    have hdist : dist z q < 1 / (2 * (m + 1 : ℝ)) := Metric.mem_ball.mp hz
    have hzt : |z.1 - q.1| < 1 / (2 * (m + 1 : ℝ)) := by
      rw [Prod.dist_eq, Real.dist_eq] at hdist
      exact lt_of_le_of_lt (le_max_left _ _) hdist
    have hzx : ‖z.2 - q.2‖ < 1 / (2 * (m + 1 : ℝ)) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
      exact lt_of_le_of_lt (le_max_right _ _) hdist
    have hhalf : (1 : ℝ) / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) = 1 / (m + 1 : ℝ) := by
      field_simp; ring
    refine ⟨j, n, w, hw, hkm.trans hjk, hnt, ?_, ?_, rfl⟩
    · rw [hkval] at htd
      have := abs_add_le ((n : ℝ) * h j - z.1) (z.1 - q.1)
      have heq : (n : ℝ) * h j - z.1 + (z.1 - q.1) = (n : ℝ) * h j - q.1 := by ring
      rw [heq] at this
      linarith
    · rw [hkval] at hwd
      have := norm_add_le (w - z.2) (z.2 - q.2)
      have heq : w - z.2 + (z.2 - q.2) = w - q.2 := by abel
      rw [heq] at this
      linarith
  have hmono : sSup (nearbyVals T nodes h V z.1 z.2 k) ≤
      sSup (nearbyVals T nodes h V q.1 q.2 m) :=
    csSup_le (nearbyVals_nonempty hg hzQ.1 hzQ.2 k) fun r hr ↦
      le_csSup (nearbyVals_bddAbove hV q.1 q.2 m) (hsub hr)
  have hbddb : BddBelow (range fun i : ℕ ↦ sSup (nearbyVals T nodes h V z.1 z.2 i)) :=
    ⟨-R, by rintro _ ⟨i, rfl⟩; exact nearbyVals_sSup_ge hg hV hzQ.1 hzQ.2 i⟩
  change relaxedUpper T nodes h V z.1 z.2 < y
  exact lt_of_le_of_lt ((ciInf_le hbddb k).trans hmono) hm

/-- Lower semicontinuity of the lower half-relaxed limit on `[0, T] × K`. -/
theorem relaxedLower_lowerSemicontinuousOn {K : Set H} {T R : ℝ} {nodes : ℕ → Set H}
    {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R) :
    LowerSemicontinuousOn (Function.uncurry (relaxedLower T nodes h V)) (Icc 0 T ×ˢ K) := by
  have hneg : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |-V j n x| ≤ R :=
    fun j n hnt x hx ↦ by simpa using hV j n hnt x hx
  intro q hq y hy
  exact (relaxedUpper_upperSemicontinuousOn hg hneg).neg q hq y hy

/-- `relaxedLower ≤ relaxedUpper` everywhere on `[0, T] × K`. -/
theorem relaxedLower_le_relaxedUpper {K : Set H} {T R : ℝ} {nodes : ℕ → Set H}
    {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : H} (hx : x ∈ K) :
    relaxedLower T nodes h V t x ≤ relaxedUpper T nodes h V t x := by
  have hneg : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ y ∈ nodes j, |-V j n y| ≤ R :=
    fun j n hnt y hy ↦ by simpa using hV j n hnt y hy
  change -relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x ≤ relaxedUpper T nodes h V t x
  have hmono_a : ∀ m₁ m₂, m₁ ≤ m₂ →
      sSup (nearbyVals T nodes h V t x m₂) ≤ sSup (nearbyVals T nodes h V t x m₁) := by
    intro m₁ m₂ hm
    refine csSup_le (nearbyVals_nonempty hg ht hx m₂) ?_
    rintro _ ⟨j, n, y, hy, hj, hnt, htd, hwd, rfl⟩
    have hdiv : (1 : ℝ) / (m₂ + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    exact le_csSup (nearbyVals_bddAbove hV t x m₁)
      ⟨j, n, y, hy, hm.trans hj, hnt, htd.trans_le hdiv, hwd.trans_le hdiv, rfl⟩
  have hmono_b : ∀ m₁ m₂, m₁ ≤ m₂ →
      sSup (nearbyVals T nodes h (fun j n y ↦ -V j n y) t x m₂) ≤
        sSup (nearbyVals T nodes h (fun j n y ↦ -V j n y) t x m₁) := by
    intro m₁ m₂ hm
    refine csSup_le (nearbyVals_nonempty hg ht hx m₂) ?_
    rintro _ ⟨j, n, y, hy, hj, hnt, htd, hwd, rfl⟩
    have hdiv : (1 : ℝ) / (m₂ + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    exact le_csSup (nearbyVals_bddAbove hneg t x m₁)
      ⟨j, n, y, hy, hm.trans hj, hnt, htd.trans_le hdiv, hwd.trans_le hdiv, rfl⟩
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (-relaxedUpper T nodes h V t x -
    relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h1 : ∃ m₁, sSup (nearbyVals T nodes h V t x m₁) < relaxedUpper T nodes h V t x + ε := by
    by_contra hc; push Not at hc
    have hle : relaxedUpper T nodes h V t x + ε ≤ relaxedUpper T nodes h V t x := le_ciInf hc
    linarith
  have h2 : ∃ m₂, sSup (nearbyVals T nodes h (fun j n y ↦ -V j n y) t x m₂) <
      relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x + ε := by
    by_contra hc; push Not at hc
    have hle : relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x + ε ≤
        relaxedUpper T nodes h (fun j n y ↦ -V j n y) t x := le_ciInf hc
    linarith
  obtain ⟨m₁, hm₁⟩ := h1
  obtain ⟨m₂, hm₂⟩ := h2
  set m : ℕ := max m₁ m₂
  obtain ⟨_, j, n, y, hy, hjm, hnt, htd, hwd, rfl⟩ := nearbyVals_nonempty hg ht hx (V := V) m
  have ha := le_csSup (nearbyVals_bddAbove hV t x m) ⟨j, n, y, hy, hjm, hnt, htd, hwd, rfl⟩
  have hb := le_csSup (nearbyVals_bddAbove hneg t x m) ⟨j, n, y, hy, hjm, hnt, htd, hwd, rfl⟩
  dsimp only at hb
  have h1' := hm₁; have h2' := hm₂
  dsimp [ε] at h1' h2'
  linarith [hmono_a m₁ m (le_max_left _ _), hmono_b m₂ m (le_max_right _ _)]

/-- Uniform upper bound of grid values by any continuous function strictly above `relaxedUpper`
on a compact set `S ⊆ [0, T] × K`. -/
theorem relaxedUpper_uniform {K : Set H} {T R : ℝ} {nodes : ℕ → Set H} {h : ℕ → ℝ}
    {V : ℕ → ℕ → H → ℝ} (hg : IsRefiningMultidimGrid K nodes h)
    (hV : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ x ∈ nodes j, |V j n x| ≤ R)
    {S : Set (ℝ × H)} (hSc : IsCompact S) (hSK : S ⊆ Icc 0 T ×ˢ K)
    {g : ℝ × H → ℝ} (hgcont : ContinuousOn g S) {C : ℝ}
    (hlt : ∀ z ∈ S, relaxedUpper T nodes h V z.1 z.2 - g z < C) :
    ∃ J : ℕ, ∀ j n : ℕ, ∀ y ∈ nodes j, J ≤ j → (n : ℝ) * h j ≤ T →
      ((n : ℝ) * h j, y) ∈ S → V j n y - g ((n : ℝ) * h j, y) < C := by
  have hopen : ∀ z ∈ S, ∃ m : ℕ, ∀ w ∈ S, dist w z < 1 / (2 * (m + 1 : ℝ)) →
      sSup (nearbyVals T nodes h V z.1 z.2 m) - g w < C := by
    intro z hz
    have hgap : 0 < C - (relaxedUpper T nodes h V z.1 z.2 - g z) := sub_pos.mpr (hlt z hz)
    set ε : ℝ := (C - (relaxedUpper T nodes h V z.1 z.2 - g z)) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, sSup (nearbyVals T nodes h V z.1 z.2 m₁) <
        relaxedUpper T nodes h V z.1 z.2 + ε := by
      by_contra hc; push Not at hc
      have hle : relaxedUpper T nodes h V z.1 z.2 + ε ≤ relaxedUpper T nodes h V z.1 z.2 :=
        le_ciInf hc
      linarith
    obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousWithinAt_iff.mp (hgcont z hz) ε hε
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hδ
    refine ⟨max m₁ m₂, fun w hw hdw ↦ ?_⟩
    have hdw' : dist w z < δ := by
      have hdiv : (1 : ℝ) / (2 * ((max m₁ m₂ : ℕ) + 1 : ℝ)) ≤ 1 / (m₂ + 1 : ℝ) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (m₂ : ℝ) ≤ max m₁ m₂ := by exact_mod_cast le_max_right m₁ m₂
        linarith
      linarith
    have hgw := abs_lt.mp (by simpa [Real.dist_eq] using hδspec hw hdw')
    have hmono : sSup (nearbyVals T nodes h V z.1 z.2 (max m₁ m₂)) ≤
        sSup (nearbyVals T nodes h V z.1 z.2 m₁) := by
      refine csSup_le (nearbyVals_nonempty hg (hSK hz).1 (hSK hz).2 _) ?_
      rintro _ ⟨j, n, y, hy, hj, hnt, htd, hwd, rfl⟩
      have hdiv : (1 : ℝ) / ((max m₁ m₂ : ℕ) + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (le_max_left m₁ m₂))
      exact le_csSup (nearbyVals_bddAbove hV z.1 z.2 m₁)
        ⟨j, n, y, hy, (le_max_left m₁ m₂).trans hj, hnt, htd.trans_le hdiv, hwd.trans_le hdiv, rfl⟩
    dsimp [ε] at hm₁ hgw
    linarith
  choose m hm using fun z : S ↦ hopen z.1 z.2
  have hcover : S ⊆ ⋃ z : S, Metric.ball z.1 (1 / (2 * (m z + 1 : ℝ))) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨F, hF⟩ := hSc.elim_finite_subcover
    (fun z : S ↦ Metric.ball z.1 (1 / (2 * (m z + 1 : ℝ))))
    (fun _ ↦ Metric.isOpen_ball) hcover
  refine ⟨F.sup (fun z ↦ 2 * m z + 1), fun j n y hy hJ hnt hmem ↦ ?_⟩
  obtain ⟨z, hzF, hball⟩ := mem_iUnion₂.mp (hF hmem)
  have hj : m z ≤ j := by
    have : 2 * m z + 1 ≤ j := (Finset.le_sup (f := fun z ↦ 2 * m z + 1) hzF).trans hJ
    omega
  have hd : dist ((n : ℝ) * h j, y) z.1 < 1 / (2 * (m z + 1 : ℝ)) := Metric.mem_ball.mp hball
  have hhalf : (1 : ℝ) / (2 * (m z + 1 : ℝ)) ≤ 1 / (m z + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have htd : |(n : ℝ) * h j - z.1.1| < 1 / (m z + 1 : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq] at hd
    exact lt_of_le_of_lt (le_max_left _ _) (hd.trans_le hhalf)
  have hwd : ‖y - z.1.2‖ < 1 / (m z + 1 : ℝ) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
    exact lt_of_le_of_lt (le_max_right _ _) (hd.trans_le hhalf)
  have hle_sup : V j n y ≤ sSup (nearbyVals T nodes h V z.1.1 z.1.2 (m z)) :=
    le_csSup (nearbyVals_bddAbove hV z.1.1 z.1.2 (m z)) ⟨j, n, y, hy, hj, hnt, htd, hwd, rfl⟩
  linarith [hm z ((n : ℝ) * h j, y) hmem hd]

end GridDefs

section HalfRelaxedStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem testFun_add_sq_penalty {φ φt : ℝ → H → ℝ} {φx : ℝ → H → H}
    (hφt : ∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s)
    (hφx : ∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y)
    (hφtc : Continuous (Function.uncurry φt))
    (hφxc : Continuous (Function.uncurry φx)) (t : ℝ) (x : H) :
    let ψ : ℝ → H → ℝ := fun s y ↦ φ s y + ((s - t) ^ 2 + ‖y - x‖ ^ 2)
    let ψt : ℝ → H → ℝ := fun s y ↦ φt s y + 2 * (s - t)
    let ψx : ℝ → H → H := fun s y ↦ φx s y + (2 : ℝ) • (y - x)
    (∀ s y, HasDerivAt (fun σ ↦ ψ σ y) (ψt s y) s) ∧
    (∀ s y, HasFDerivAt (fun z ↦ ψ s z) (innerSL ℝ (ψx s y)) y) ∧
    Continuous (Function.uncurry ψt) ∧
    Continuous (Function.uncurry ψx) := by
  refine ⟨?_, ?_, hφtc.add (by fun_prop), hφxc.add (by fun_prop)⟩
  · intro s y
    have h0 : HasDerivAt (fun σ : ℝ ↦ σ - t) 1 s := (hasDerivAt_id s).sub_const t
    have hsq : HasDerivAt (fun σ : ℝ ↦ (σ - t) ^ 2) (2 * (s - t)) s :=
      (HasDerivAt.pow h0 2).congr_deriv (by simp)
    exact (hφt s y).add (hsq.add_const _)
  · intro s y
    have h1 : HasFDerivAt (fun z : H ↦ z - x) (ContinuousLinearMap.id ℝ H) y :=
      (hasFDerivAt_id y).sub_const x
    have h2 : HasFDerivAt (fun z : H ↦ ‖z - x‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (y - x))) y := by
      refine ((HasFDerivAt.inner ℝ h1 h1).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq (z - x)).symm)
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm (y - x) v]
      ring
    refine ((hφx s y).add (h2.const_add ((s - t) ^ 2))).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]

/-- **Upper half-relaxed limit is a viscosity subsolution** for a stable, monotone, consistent
one-step scheme on a compact cylinder `[0, T] × K`.
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[cite barlessouganidis1991 "Theorem 2.1, upper half-relaxed limit" (relation := adapted)]
theorem upperHalfRelaxedLimit_isSubsolution {K : Set H} {T : ℝ} {J : Set ℝ} {X : Set H}
    {nodes : ℕ → Set H} {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ}
    {F : H → ℝ → H → ℝ} {step : ℕ → (H → ℝ) → H → ℝ}
    (hg : IsRefiningMultidimGrid K nodes h) (hKc : IsCompact K)
    (hJK : J ⊆ Ioc 0 T) (hXK : X ⊆ K)
    (hV : IsStable T nodes h V) (hm : IsMonotoneStep nodes step)
    (hc : IsConsistentOn F J X nodes h step)
    (hstep : ∀ j n, ∀ y ∈ nodes j, V j (n + 1) y = step j (V j n) y) :
    IsSubsolutionOn F (Icc 0 T ×ˢ K) J X (relaxedUpper T nodes h V) := by
  obtain ⟨R, hR⟩ := hV
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  obtain ⟨hψt, hψx, hψtc, hψxc⟩ := testFun_add_sq_penalty hφt hφx hφtc hφxc t x
  let ψ : ℝ → H → ℝ := fun s y ↦ φ s y + ((s - t) ^ 2 + ‖y - x‖ ^ 2)
  let ψt : ℝ → H → ℝ := fun s y ↦ φt s y + 2 * (s - t)
  let ψx : ℝ → H → H := fun s y ↦ φx s y + (2 : ℝ) • (y - x)
  have hψc : Continuous (Function.uncurry ψ) := testFun_continuous hψt hψx hψtc hψxc
  have hstrict : ∀ z ∈ Icc 0 T ×ˢ K,
      relaxedUpper T nodes h V z.1 z.2 - ψ z.1 z.2 + ((z.1 - t) ^ 2 + ‖z.2 - x‖ ^ 2) ≤
        relaxedUpper T nodes h V t x - ψ t x := by
    intro z hz
    have hm_z := hmax hz
    change relaxedUpper T nodes h V z.1 z.2 - φ z.1 z.2 ≤
      relaxedUpper T nodes h V t x - φ t x at hm_z
    dsimp [ψ]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      add_zero]
    linarith
  have ht_cc : t ∈ Icc 0 T := ⟨(hJK ht).1.le, (hJK ht).2⟩
  have hx_K : x ∈ K := hXK hx
  set U := relaxedUpper T nodes h V t x
  have harg_seq : ∀ i : ℕ, ∃ j n : ℕ, ∃ y ∈ nodes j, i ≤ j ∧ (n : ℝ) * h j ≤ T ∧
      |(n : ℝ) * h j - t| < 1 / (i + 1 : ℝ) ∧ ‖y - x‖ < 1 / (i + 1 : ℝ) ∧
      |V j n y - U| < 1 / (i + 1 : ℝ) ∧
      ∀ n' : ℕ, ∀ y' ∈ nodes j, (n' : ℝ) * h j ≤ T →
        V j n' y' - ψ ((n' : ℝ) * h j) y' ≤ V j n y - ψ ((n : ℝ) * h j) y := by
    intro i
    set ε : ℝ := 1 / (i + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have husc_at := (relaxedUpper_upperSemicontinuousOn hg hR) (t, x) ⟨ht_cc, hx_K⟩
      (U + ε / 2) (by change relaxedUpper T nodes h V t x < U + ε / 2; linarith)
    obtain ⟨ρ₁, hρ₁, hρ₁spec⟩ := Metric.mem_nhdsWithin_iff.mp husc_at
    obtain ⟨ρ₂, hρ₂, hρ₂spec⟩ := Metric.continuousAt_iff.mp (hψc.continuousAt (x := (t, x)))
      (ε / 4) (by linarith)
    set ρ : ℝ := min ε (min (ρ₁ / 2) ρ₂)
    have hρ : 0 < ρ := lt_min hε (lt_min (by linarith) hρ₂)
    have hρ_ε : ρ ≤ ε := min_le_left _ _
    have hρ_1 : ρ < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hρ_2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
    set S_out : Set (ℝ × H) := (Icc 0 T ×ˢ K) ∩ (Metric.ball (t, x) ρ)ᶜ
    have hS_out_c : IsCompact S_out :=
      (isCompact_Icc.prod hKc).inter_right Metric.isOpen_ball.isClosed_compl
    have hout_lt : ∀ z ∈ S_out,
        relaxedUpper T nodes h V z.1 z.2 - ψ z.1 z.2 < U - ψ t x - ρ ^ 2 / 2 := by
      intro z hz
      have hd : ρ ≤ dist z (t, x) := not_lt.mp (by simpa [Metric.mem_ball] using hz.2)
      have hsq : ρ ^ 2 ≤ (z.1 - t) ^ 2 + ‖z.2 - x‖ ^ 2 := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hd
        rcases le_max_iff.mp hd with h1 | h2
        · nlinarith [sq_abs (z.1 - t), sq_nonneg ‖z.2 - x‖]
        · nlinarith [sq_nonneg (z.1 - t), norm_nonneg (z.2 - x)]
      linarith [hstrict z hz.1, sq_pos_of_pos hρ]
    obtain ⟨J₁, hJ₁⟩ := relaxedUpper_uniform hg hR hS_out_c inter_subset_left hψc.continuousOn
      hout_lt
    set S_in : Set (ℝ × H) := (Icc 0 T ×ˢ K) ∩ Metric.closedBall (t, x) ρ
    have hS_in_c : IsCompact S_in :=
      (isCompact_Icc.prod hKc).inter_right Metric.isClosed_closedBall
    have hin_lt : ∀ z ∈ S_in,
        relaxedUpper T nodes h V z.1 z.2 - (fun _ ↦ (0 : ℝ)) z < U + ε := by
      intro z hz
      have hball : z ∈ Metric.ball (t, x) ρ₁ :=
        Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) hρ_1)
      have h := hρ₁spec ⟨hball, hz.1⟩
      dsimp [Function.uncurry] at h ⊢
      linarith
    obtain ⟨J₂, hJ₂⟩ := relaxedUpper_uniform hg hR hS_in_c inter_subset_left continuousOn_const
      hin_lt
    set δ₀ : ℝ := min (ρ ^ 2 / 4) (ε / 4)
    have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by linarith)
    obtain ⟨ρ₃, hρ₃, hρ₃spec⟩ := Metric.continuousAt_iff.mp (hψc.continuousAt (x := (t, x)))
      (min (ρ ^ 2 / 4) (ε / 4)) hδ₀
    obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt (lt_min hρ hρ₃)
    set M : ℕ := max (max i (max J₁ J₂)) m1
    have hne := nearbyVals_nonempty hg ht_cc hx_K (V := V) M
    have hS_ge : U - δ₀ < sSup (nearbyVals T nodes h V t x M) := by
      have hbddb : BddBelow (range fun k : ℕ ↦ sSup (nearbyVals T nodes h V t x k)) :=
        ⟨-R, by rintro _ ⟨k, rfl⟩; exact nearbyVals_sSup_ge hg hR ht_cc hx_K k⟩
      have hle : U ≤ sSup (nearbyVals T nodes h V t x M) := ciInf_le hbddb M
      linarith
    obtain ⟨_, ⟨j, n₀, y₀, hy₀, hjM, hn₀t, ht₀d, hy₀d, rfl⟩, hVgt⟩ :=
      exists_lt_of_lt_csSup hne hS_ge
    have hj_i : i ≤ j := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hjM
    have hj_1 : J₁ ≤ j :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hjM
    have hj_2 : J₂ ≤ j :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hjM
    have hM_div : (1 : ℝ) / (M + 1 : ℝ) < min ρ ρ₃ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_right _ _))) hm1
    have hd₀ : dist ((n₀ : ℝ) * h j, y₀) (t, x) < min ρ ρ₃ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt (ht₀d.trans hM_div) (hy₀d.trans hM_div)
    have hψ₀_close : |ψ ((n₀ : ℝ) * h j) y₀ - ψ t x| < δ₀ := by
      have h := hρ₃spec (lt_of_lt_of_le hd₀ (min_le_right _ _))
      rw [Real.dist_eq] at h
      exact lt_min (lt_of_lt_of_le h (min_le_left _ _)) (lt_of_lt_of_le h (min_le_right _ _))
    let Gset : Set (ℕ × H) := { p | (p.1 : ℝ) * h j ≤ T ∧ p.2 ∈ nodes j }
    have hG_fin : Gset.Finite := by
      refine ((Set.finite_Iic (Nat.floor (T / h j))).prod (hg.finite j)).subset ?_
      rintro ⟨n', y'⟩ ⟨hn', hy'⟩
      refine ⟨?_, hy'⟩
      exact Nat.le_floor ((le_div_iff₀ (hg.step_pos j)).mpr hn')
    have hG_ne : hG_fin.toFinset.Nonempty := ⟨(n₀, y₀), hG_fin.mem_toFinset.mpr ⟨hn₀t, hy₀⟩⟩
    obtain ⟨⟨n, y⟩, hny_mem, hmax_fin⟩ :=
      hG_fin.toFinset.exists_max_image
        (fun p : ℕ × H ↦ V j p.1 p.2 - ψ ((p.1 : ℝ) * h j) p.2) hG_ne
    obtain ⟨hnt, hy⟩ := hG_fin.mem_toFinset.mp hny_mem
    have hmax_j : ∀ p ∈ Gset, V j p.1 p.2 - ψ ((p.1 : ℝ) * h j) p.2 ≤
        V j n y - ψ ((n : ℝ) * h j) y :=
      fun p hp ↦ hmax_fin p (hG_fin.mem_toFinset.mpr hp)
    have hge_witness : U - ψ t x - ρ ^ 2 / 2 < V j n y - ψ ((n : ℝ) * h j) y := by
      have hw := hmax_j (n₀, y₀) ⟨hn₀t, hy₀⟩
      have hδ₀_r : δ₀ ≤ ρ ^ 2 / 4 := min_le_left _ _
      linarith [(abs_lt.mp hψ₀_close).2]
    have hmem_ball : ((n : ℝ) * h j, y) ∈ Metric.ball (t, x) ρ := by
      by_contra hnot
      have hmem_out : ((n : ℝ) * h j, y) ∈ S_out :=
        ⟨⟨⟨mul_nonneg n.cast_nonneg (hg.step_pos j).le, hnt⟩, hg.subset j hy⟩, hnot⟩
      have hlt_out := hJ₁ j n y hy hj_1 hnt hmem_out
      dsimp [Function.uncurry] at hlt_out
      linarith
    have hd_ny : dist ((n : ℝ) * h j, y) (t, x) < ρ := Metric.mem_ball.mp hmem_ball
    have htd_ny : |(n : ℝ) * h j - t| < ε := by
      rw [Prod.dist_eq, Real.dist_eq] at hd_ny
      exact lt_of_le_of_lt (le_max_left _ _) (hd_ny.trans_le hρ_ε)
    have hwd_ny : ‖y - x‖ < ε := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd_ny
      exact lt_of_le_of_lt (le_max_right _ _) (hd_ny.trans_le hρ_ε)
    have hV_upper : V j n y < U + ε := by
      have hmem_in : ((n : ℝ) * h j, y) ∈ S_in :=
        ⟨⟨⟨mul_nonneg n.cast_nonneg (hg.step_pos j).le, hnt⟩, hg.subset j hy⟩,
          Metric.ball_subset_closedBall hmem_ball⟩
      simpa using hJ₂ j n y hy hj_2 hnt hmem_in
    have hψ_ny : |ψ ((n : ℝ) * h j) y - ψ t x| < ε / 4 := by
      simpa [Real.dist_eq] using hρ₂spec (hd_ny.trans_le hρ_2)
    have hV_lower : U - ε < V j n y := by
      have hw := hmax_j (n₀, y₀) ⟨hn₀t, hy₀⟩
      have hδ₀_e : δ₀ ≤ ε / 4 := min_le_right _ _
      linarith [(abs_lt.mp hψ₀_close).2, (abs_lt.mp hψ_ny).1]
    refine ⟨j, n, y, hy, hj_i, hnt, htd_ny, hwd_ny, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    intro n' y' hy' hn'
    exact hmax_j (n', y') ⟨hn', hy'⟩
  choose j n y hy hj hnt htn hxn hval hmax_j using harg_seq
  have htl : Tendsto (fun i ↦ (n i : ℝ) * h (j i)) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiv : (1 : ℝ) / (i + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)
    exact (htn i).trans (hdiv.trans_lt hN)
  have hxl : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiv : (1 : ℝ) / (i + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)
    exact (hxn i).trans (hdiv.trans_lt hN)
  have hvl : Tendsto (fun i ↦ V (j i) (n i) (y i)) atTop (𝓝 U) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiv : (1 : ℝ) / (i + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)
    exact (hval i).trans (hdiv.trans_lt hN)
  let shift (i : ℕ) : ℝ := V (j i) (n i) (y i) - ψ ((n i : ℝ) * h (j i)) (y i)
  have hs : Tendsto shift atTop (𝓝 (U - ψ t x)) :=
    hvl.sub ((hψc.tendsto (t, x)).comp (htl.prodMk_nhds hxl))
  have hn_pos : ∀ᶠ i in atTop, 0 < n i := by
    filter_upwards [htl.eventually_const_lt (hJK ht).1] with i hi
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hi
  have hlim := hc ψ ψt ψx hψt hψx hψtc hψxc t ht x hx (U - ψ t x) j n y shift
    (tendsto_atTop_mono hj tendsto_id)
    (hn_pos.and (Eventually.of_forall hy)) htl hxl hs
  have hres : ∀ᶠ i in atTop, testResidual h step ψ (shift i) (j i) (n i) (y i) ≤ 0 := by
    filter_upwards [hn_pos] with i hi
    have hprev : ∀ z ∈ nodes (j i), V (j i) (n i - 1) z ≤
        ψ ((n i - 1 : ℕ) * h (j i)) z + shift i := by
      intro z hz
      have hle : ((n i - 1 : ℕ) : ℝ) * h (j i) ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n i) 1)
          (hg.step_pos (j i)).le).trans (hnt i)
      have hm_i := hmax_j i (n i - 1) z hz hle
      dsimp [shift]
      linarith
    have hineq := hm (j i) (V (j i) (n i - 1)) _ hprev (y i) (hy i)
    rw [← hstep (j i) (n i - 1) (y i) (hy i), Nat.sub_add_cancel hi] at hineq
    refine div_nonpos_of_nonpos_of_nonneg ?_ (hg.step_pos (j i)).le
    dsimp [shift]
    linarith
  have hfin := le_of_tendsto hlim hres
  simpa [U, ψ, ψt, ψx] using hfin

/-- **Lower half-relaxed limit is a viscosity supersolution**, by sign reversal of the scheme
and PDE.
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[cite barlessouganidis1991 "Theorem 2.1, lower half-relaxed limit" (relation := adapted)]
theorem lowerHalfRelaxedLimit_isSupersolution {K : Set H} {T : ℝ} {J : Set ℝ} {X : Set H}
    {nodes : ℕ → Set H} {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ}
    {F : H → ℝ → H → ℝ} {step : ℕ → (H → ℝ) → H → ℝ}
    (hg : IsRefiningMultidimGrid K nodes h) (hKc : IsCompact K)
    (hJK : J ⊆ Ioc 0 T) (hXK : X ⊆ K)
    (hV : IsStable T nodes h V) (hm : IsMonotoneStep nodes step)
    (hc : IsConsistentOn F J X nodes h step)
    (hstep : ∀ j n, ∀ y ∈ nodes j, V j (n + 1) y = step j (V j n) y) :
    IsSupersolutionOn F (Icc 0 T ×ˢ K) J X (relaxedLower T nodes h V) := by
  let W : ℕ → ℕ → H → ℝ := fun j n y ↦ -V j n y
  let S : ℕ → (H → ℝ) → H → ℝ := fun j u y ↦ -step j (fun z ↦ -u z) y
  let G : H → ℝ → H → ℝ := fun x z p ↦ -F x (-z) (-p)
  have hW : IsStable T nodes h W := by
    obtain ⟨R, hR⟩ := hV
    exact ⟨R, fun j n hnt y hy ↦ by simpa [W] using hR j n hnt y hy⟩
  have hmono : IsMonotoneStep nodes S := fun j u v huv y hy ↦
    neg_le_neg (hm j _ _ (fun z hz ↦ neg_le_neg (huv z hz)) y hy)
  have hcons : IsConsistentOn G J X nodes h S := by
    intro φ φt φx hφt hφx hφtc hφxc t ht x hx d j n y shift hj hn htl hxl hs
    have hneg_t : ∀ s z, HasDerivAt (fun σ ↦ -φ σ z) (-φt s z) s := fun s z ↦
      HasDerivAt.neg (hφt s z)
    have hneg_x : ∀ s z, HasFDerivAt (fun w ↦ -φ s w) (innerSL ℝ (-φx s z)) z := fun s z ↦ by
      refine (hφx s z).neg.congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]
    have hh := hc (fun s z ↦ -φ s z) (fun s z ↦ -φt s z) (fun s z ↦ -φx s z)
      hneg_t hneg_x hφtc.neg hφxc.neg
      t ht x hx (-d) j n y (fun i ↦ -shift i) hj hn htl hxl hs.neg
    have hh' := hh.neg
    convert hh' using 1
    · funext i
      unfold testResidual S
      simp only [← neg_add, ← neg_div]
      ring
    · dsimp [G]
      ring_nf
  have hupdate : ∀ j n, ∀ y ∈ nodes j, W j (n + 1) y = S j (W j n) y := fun j n y hy ↦ by
    simp [W, S, hstep j n y hy]
  have hu := upperHalfRelaxedLimit_isSubsolution hg hKc hJK hXK hW hmono hcons hupdate
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  have hmax : IsMaxOn (fun z : ℝ × H ↦ relaxedUpper T nodes h W z.1 z.2 - (-φ z.1 z.2))
      (Icc 0 T ×ˢ K) (t, x) := by
    intro z hz
    have hh := hmin hz
    change -relaxedUpper T nodes h W t x - φ t x ≤
      -relaxedUpper T nodes h W z.1 z.2 - φ z.1 z.2 at hh
    change relaxedUpper T nodes h W z.1 z.2 - (-φ z.1 z.2) ≤
      relaxedUpper T nodes h W t x - (-φ t x)
    linarith
  have hneg_t : ∀ s z, HasDerivAt (fun σ ↦ -φ σ z) (-φt s z) s := fun s z ↦
    HasDerivAt.neg (hφt s z)
  have hneg_x : ∀ s z, HasFDerivAt (fun w ↦ -φ s w) (innerSL ℝ (-φx s z)) z := fun s z ↦ by
    refine (hφx s z).neg.congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hh := hu (fun s z ↦ -φ s z) (fun s z ↦ -φt s z) (fun s z ↦ -φx s z)
    t x ht hx hneg_t hneg_x hφtc.neg hφxc.neg hmax
  simp only [G, neg_neg] at hh
  change 0 ≤ φt t x + F x (-relaxedUpper T nodes h W t x) (φx t x)
  linarith

omit [InnerProductSpace ℝ H] in
/-- Uniform convergence on grid nodes once comparison orders `relaxedUpper ≤ relaxedLower`
on `[0, T] × K`. -/
theorem tendstoUniformlyOn_grid_of_relaxed_comparison {K : Set H} {T : ℝ}
    {nodes : ℕ → Set H} {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ}
    (hg : IsRefiningMultidimGrid K nodes h) (hKc : IsCompact K) (hV : IsStable T nodes h V)
    (hcomp : ∀ z ∈ Icc 0 T ×ˢ K,
      relaxedUpper T nodes h V z.1 z.2 ≤ relaxedLower T nodes h V z.1 z.2) :
    ContinuousOn (Function.uncurry (relaxedUpper T nodes h V)) (Icc 0 T ×ˢ K) ∧
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ n : ℕ, (n : ℝ) * h j ≤ T → ∀ y ∈ nodes j,
      |V j n y - relaxedUpper T nodes h V ((n : ℝ) * h j) y| < ε := by
  obtain ⟨R, hR⟩ := hV
  let u := relaxedUpper T nodes h V
  have heq : ∀ z ∈ Icc 0 T ×ˢ K, u z.1 z.2 = relaxedLower T nodes h V z.1 z.2 :=
    fun z hz ↦ le_antisymm (hcomp z hz) (relaxedLower_le_relaxedUpper hg hR hz.1 hz.2)
  have huc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K) := by
    rw [continuousOn_iff_lower_upperSemicontinuousOn]
    refine ⟨?_, relaxedUpper_upperSemicontinuousOn hg hR⟩
    intro z hz
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq
      ((relaxedLower_lowerSemicontinuousOn hg hR) z hz) hz
      (eventually_nhdsWithin_of_forall fun z' hz' ↦ (heq z' hz').symm)
  refine ⟨huc, fun ε hε ↦ ?_⟩
  have hSc : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod hKc
  obtain ⟨J₁, hJ₁⟩ := relaxedUpper_uniform hg hR hSc subset_rfl huc (C := ε)
    (fun z _ ↦ by dsimp [Function.uncurry, u]; linarith)
  have hnR : ∀ j (n : ℕ), (n : ℝ) * h j ≤ T → ∀ y ∈ nodes j, |-V j n y| ≤ R :=
    fun j n hnt y hy ↦ by simpa using hR j n hnt y hy
  obtain ⟨J₂, hJ₂⟩ := relaxedUpper_uniform hg hnR hSc subset_rfl huc.neg (C := ε)
    (fun z hz ↦ by
      have hh := heq z hz
      change u z.1 z.2 = -relaxedUpper T nodes h (fun j n y ↦ -V j n y) z.1 z.2 at hh
      dsimp [Function.uncurry]
      linarith)
  refine ⟨max J₁ J₂, fun j hj n hnt y hy ↦ ?_⟩
  have hmem : ((n : ℝ) * h j, y) ∈ Icc 0 T ×ˢ K :=
    ⟨⟨mul_nonneg n.cast_nonneg (hg.step_pos j).le, hnt⟩, hg.subset j hy⟩
  have h1 := hJ₁ j n y hy ((le_max_left _ _).trans hj) hnt hmem
  have h2 := hJ₂ j n y hy ((le_max_right _ _).trans hj) hnt hmem
  dsimp [Function.uncurry] at h1 h2
  rw [abs_lt]
  exact ⟨by linarith, h1⟩

/-- **Multidimensional Barles–Souganidis convergence theorem** for stable, monotone, consistent
time-marching schemes on a compact cylinder `[0, T] × K ⊆ ℝ × H`.
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991 "Theorem 2.1, convergence of monotone schemes"
  (relation := adapted)]
theorem barlesSouganidis_uniform_grid_convergence_multidim {K : Set H} {T : ℝ}
    {J : Set ℝ} {X : Set H} {nodes : ℕ → Set H} {h : ℕ → ℝ} {V : ℕ → ℕ → H → ℝ}
    {F : H → ℝ → H → ℝ} {step : ℕ → (H → ℝ) → H → ℝ}
    (hg : IsRefiningMultidimGrid K nodes h) (hKc : IsCompact K)
    (hJK : J ⊆ Ioc 0 T) (hXK : X ⊆ K)
    (hV : IsStable T nodes h V) (hm : IsMonotoneStep nodes step)
    (hc : IsConsistentOn F J X nodes h step)
    (hstep : ∀ j n, ∀ y ∈ nodes j, V j (n + 1) y = step j (V j n) y)
    (hcomp : IsSubsolutionOn F (Icc 0 T ×ˢ K) J X (relaxedUpper T nodes h V) →
      IsSupersolutionOn F (Icc 0 T ×ˢ K) J X (relaxedLower T nodes h V) →
      ∀ z ∈ Icc 0 T ×ˢ K,
        relaxedUpper T nodes h V z.1 z.2 ≤ relaxedLower T nodes h V z.1 z.2) :
    IsSolutionOn F (Icc 0 T ×ˢ K) J X (relaxedUpper T nodes h V) ∧
    ContinuousOn (Function.uncurry (relaxedUpper T nodes h V)) (Icc 0 T ×ˢ K) ∧
    ∀ ε > 0, ∃ J₀ : ℕ, ∀ j ≥ J₀, ∀ n : ℕ, (n : ℝ) * h j ≤ T → ∀ y ∈ nodes j,
      |V j n y - relaxedUpper T nodes h V ((n : ℝ) * h j) y| < ε := by
  have hsub := upperHalfRelaxedLimit_isSubsolution hg hKc hJK hXK hV hm hc hstep
  have hsuper := lowerHalfRelaxedLimit_isSupersolution hg hKc hJK hXK hV hm hc hstep
  have horder := hcomp hsub hsuper
  refine ⟨⟨hsub, ?_⟩, tendstoUniformlyOn_grid_of_relaxed_comparison hg hKc hV horder⟩
  obtain ⟨R, hR⟩ := hV
  have heq : ∀ z ∈ Icc 0 T ×ˢ K,
      relaxedUpper T nodes h V z.1 z.2 = relaxedLower T nodes h V z.1 z.2 :=
    fun z hz ↦ le_antisymm (horder z hz) (relaxedLower_le_relaxedUpper hg hR hz.1 hz.2)
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  have hz : (t, x) ∈ Icc 0 T ×ˢ K := ⟨⟨(hJK ht).1.le, (hJK ht).2⟩, hXK hx⟩
  rw [heq (t, x) hz]
  refine hsuper φ φt φx t x ht hx hφt hφx hφtc hφxc fun z' hz' ↦ ?_
  change relaxedLower T nodes h V t x - φ t x ≤ relaxedLower T nodes h V z'.1 z'.2 - φ z'.1 z'.2
  rw [← heq (t, x) hz, ← heq z' hz']
  exact hmin hz'

end HalfRelaxedStability

end OptimizationDynamics.PDE.Viscosity.Multidim
