/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.MultidimComparison
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multidimensional Perron's method for first-order Hamilton–Jacobi equations

This module lifts the envelope, lattice, and upper-envelope stability results of
`OptimizationDynamics.PDE.Viscosity.{Stability,Perron}` to arbitrary real inner-product spaces
`H`, and proves Perron's bump lemma and full Perron existence theorem for first-order
viscosity solutions of `∂ₜu + F(x, u, Du) = 0`.

## Main results

* `max_isSubsolutionOn`, `min_isSupersolutionOn` (and local versions): finite lattice closure.
* `isUscEnvelope_uscEnv`, `isLscEnvelope_lscEnv`: relative semicontinuous envelopes on `Q ⊆ ℝ × H`.
* `uscEnvelope_sSup_isSubsolutionOn`: upper envelope of a supremum of subsolutions is a subsolution.
* `perron_exists_solution`: full Perron existence of a viscosity solution between ordered
  bounded sub- and supersolutions on a compact contact set `Q` (and continuous unique solution
  when comparison holds).

## References

* [crandallishii1992], Section 4, Theorem 4.1 and Lemma 4.2.
* [bardi1997], Chapter II, Theorem 2.12.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity.Multidim

open Set Filter Topology
open scoped InnerProductSpace

section Lattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pointwise maximum of two global-contact viscosity subsolutions is a subsolution. -/
theorem max_isSubsolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    {u v : ℝ → H → ℝ} (hu : IsSubsolutionOn F Q J X u) (hv : IsSubsolutionOn F Q J X v) :
    IsSubsolutionOn F Q J X (fun t x ↦ max (u t x) (v t x)) := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  dsimp only
  rcases max_cases (u t x) (v t x) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]
    refine hu φ φt φx t x ht hx hφt hφx hφtc hφxc fun q hq ↦ ?_
    have h1 : u q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_left _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 ≤ max (u t x) (v t x) - φ t x := hmax hq
    change u q.1 q.2 - φ q.1 q.2 ≤ u t x - φ t x
    rw [← heq]; linarith
  · rw [heq]
    refine hv φ φt φx t x ht hx hφt hφx hφtc hφxc fun q hq ↦ ?_
    have h1 : v q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_right _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 ≤ max (u t x) (v t x) - φ t x := hmax hq
    change v q.1 q.2 - φ q.1 q.2 ≤ v t x - φ t x
    rw [← heq]; linarith

/-- The pointwise minimum of two global-contact viscosity supersolutions is a supersolution. -/
theorem min_isSupersolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    {u v : ℝ → H → ℝ} (hu : IsSupersolutionOn F Q J X u) (hv : IsSupersolutionOn F Q J X v) :
    IsSupersolutionOn F Q J X (fun t x ↦ min (u t x) (v t x)) := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  dsimp only
  rcases min_cases (u t x) (v t x) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]
    refine hu φ φt φx t x ht hx hφt hφx hφtc hφxc fun q hq ↦ ?_
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ u q.1 q.2 := min_le_left _ _
    have h2 : min (u t x) (v t x) - φ t x ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change u t x - φ t x ≤ u q.1 q.2 - φ q.1 q.2
    rw [← heq]; linarith
  · rw [heq]
    refine hv φ φt φx t x ht hx hφt hφx hφtc hφxc fun q hq ↦ ?_
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ v q.1 q.2 := min_le_right _ _
    have h2 : min (u t x) (v t x) - φ t x ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change v t x - φ t x ≤ v q.1 q.2 - φ q.1 q.2
    rw [← heq]; linarith

/-- The pointwise maximum of two local viscosity subsolutions is a local subsolution. -/
theorem max_isLocalSubsolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    {u v : ℝ → H → ℝ} (hu : IsLocalSubsolutionOn F Q J X u) (hv : IsLocalSubsolutionOn F Q J X v) :
    IsLocalSubsolutionOn F Q J X (fun t x ↦ max (u t x) (v t x)) := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
  dsimp only
  rcases max_cases (u t x) (v t x) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]
    refine hu φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, fun q hq ↦ ?_⟩
    have h1 : u q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_left _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 ≤ max (u t x) (v t x) - φ t x := hmax hq
    change u q.1 q.2 - φ q.1 q.2 ≤ u t x - φ t x
    rw [← heq]; linarith
  · rw [heq]
    refine hv φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, fun q hq ↦ ?_⟩
    have h1 : v q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_right _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 ≤ max (u t x) (v t x) - φ t x := hmax hq
    change v q.1 q.2 - φ q.1 q.2 ≤ v t x - φ t x
    rw [← heq]; linarith

/-- The pointwise minimum of two local viscosity supersolutions is a local supersolution. -/
theorem min_isLocalSupersolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    {u v : ℝ → H → ℝ}
    (hu : IsLocalSupersolutionOn F Q J X u) (hv : IsLocalSupersolutionOn F Q J X v) :
    IsLocalSupersolutionOn F Q J X (fun t x ↦ min (u t x) (v t x)) := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
  dsimp only
  rcases min_cases (u t x) (v t x) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]
    refine hu φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, fun q hq ↦ ?_⟩
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ u q.1 q.2 := min_le_left _ _
    have h2 : min (u t x) (v t x) - φ t x ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change u t x - φ t x ≤ u q.1 q.2 - φ q.1 q.2
    rw [← heq]; linarith
  · rw [heq]
    refine hv φ φt φx t x ht hx hφt hφx hφtc hφxc ⟨r, hr, fun q hq ↦ ?_⟩
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ v q.1 q.2 := min_le_right _ _
    have h2 : min (u t x) (v t x) - φ t x ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change v t x - φ t x ≤ v q.1 q.2 - φ q.1 q.2
    rw [← heq]; linarith

end Lattice

section Envelopes

variable {H : Type*} [NormedAddCommGroup H]

/-- Defining properties of the upper semicontinuous envelope of `u` relative to `Q ⊆ ℝ × H`. -/
def IsUscEnvelope (Q : Set (ℝ × H)) (u ubar : ℝ → H → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry ubar) Q ∧
  (∀ q ∈ Q, u q.1 q.2 ≤ ubar q.1 q.2) ∧
  (∀ q ∈ Q, ∀ ε > 0, ∃ q' ∈ Q, dist q' q < ε ∧ ubar q.1 q.2 - ε < u q'.1 q'.2)

/-- Defining properties of the lower semicontinuous envelope of `u` relative to `Q ⊆ ℝ × H`. -/
def IsLscEnvelope (Q : Set (ℝ × H)) (u v : ℝ → H → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry v) Q ∧
  (∀ q ∈ Q, v q.1 q.2 ≤ u q.1 q.2) ∧
  (∀ q ∈ Q, ∀ ε > 0, ∃ q' ∈ Q, dist q' q < ε ∧ u q'.1 q'.2 < v q.1 q.2 + ε)

/-- Upper semicontinuous envelope of `u` relative to `Q ⊆ ℝ × H`. -/
noncomputable def uscEnv (Q : Set (ℝ × H)) (u : ℝ → H → ℝ) : ℝ → H → ℝ :=
  fun t x ↦ ⨅ n : ℕ, sSup (Function.uncurry u '' (Q ∩ Metric.ball (t, x) (1 / (n + 1 : ℝ))))

/-- Lower semicontinuous envelope of `u` relative to `Q ⊆ ℝ × H`, defined by reflection. -/
noncomputable def lscEnv (Q : Set (ℝ × H)) (u : ℝ → H → ℝ) : ℝ → H → ℝ :=
  fun t x ↦ -(uscEnv Q (fun s y ↦ -u s y) t x)

/-- `uscEnv Q u` is an upper semicontinuous envelope for every function bounded above on `Q`. -/
theorem isUscEnvelope_uscEnv {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {B : ℝ}
    (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B) :
    IsUscEnvelope Q u (uscEnv Q u) := by
  set S : ℝ × H → ℕ → ℝ := fun q n ↦
    sSup (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (n + 1 : ℝ))))
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n ↦ by positivity
  have hbdd : ∀ (q : ℝ × H) (n : ℕ),
      BddAbove (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (n + 1 : ℝ)))) := by
    intro q n
    exact ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hub z hz.1⟩
  have hne : ∀ (q : ℝ × H), q ∈ Q → ∀ n : ℕ,
      (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (n + 1 : ℝ)))).Nonempty :=
    fun q hq n ↦ ⟨u q.1 q.2, ⟨q, ⟨hq, Metric.mem_ball_self (hpos n)⟩, rfl⟩⟩
  have hSge : ∀ (q : ℝ × H), q ∈ Q → ∀ n : ℕ, u q.1 q.2 ≤ S q n :=
    fun q hq n ↦ le_csSup (hbdd q n) ⟨q, ⟨hq, Metric.mem_ball_self (hpos n)⟩, rfl⟩
  have hbddb : ∀ (q : ℝ × H), q ∈ Q → BddBelow (range (S q)) :=
    fun q hq ↦ ⟨u q.1 q.2, by rintro _ ⟨n, rfl⟩; exact hSge q hq n⟩
  have henvle : ∀ (q : ℝ × H), q ∈ Q → ∀ n : ℕ, uscEnv Q u q.1 q.2 ≤ S q n :=
    fun q hq n ↦ ciInf_le (hbddb q hq) n
  refine ⟨?_, ?_, ?_⟩
  · intro q hq y hy
    change uscEnv Q u q.1 q.2 < y at hy
    obtain ⟨n, hn⟩ : ∃ n : ℕ, S q n < y := by
      by_contra hcon
      push Not at hcon
      exact not_le.mpr hy (le_ciInf hcon)
    have hδ : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q hδ), self_mem_nhdsWithin]
      with z hz hzQ
    set k : ℕ := 2 * n + 1
    have hkval : (1 : ℝ) / (k + 1 : ℝ) = 1 / (2 * (n + 1 : ℝ)) := by
      dsimp [k]; push_cast; ring_nf
    have hsub : Q ∩ Metric.ball z (1 / (k + 1 : ℝ)) ⊆ Q ∩ Metric.ball q (1 / (n + 1 : ℝ)) := by
      intro w hw
      refine ⟨hw.1, Metric.mem_ball.mpr ?_⟩
      have h1 : dist w z < 1 / (2 * (n + 1 : ℝ)) := by
        rw [← hkval]; exact Metric.mem_ball.mp hw.2
      have h2 : dist z q < 1 / (2 * (n + 1 : ℝ)) := Metric.mem_ball.mp hz
      have h3 := dist_triangle w z q
      have hhalf : (1 : ℝ) / (2 * (n + 1 : ℝ)) + 1 / (2 * (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by
        field_simp; ring
      linarith
    have hmono : S z k ≤ S q n :=
      csSup_le (hne z hzQ k) (by
        rintro _ ⟨x, hx, rfl⟩
        exact le_csSup (hbdd q n) ⟨x, hsub hx, rfl⟩)
    change uscEnv Q u z.1 z.2 < y
    linarith [henvle z hzQ k]
  · intro q hq
    exact le_ciInf (hSge q hq)
  · intro q hq ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hne q hq n) (show S q n - ε < S q n by
      linarith)
    refine ⟨z, hz.1, lt_trans (Metric.mem_ball.mp hz.2) hn, ?_⟩
    dsimp [Function.uncurry] at hy
    linarith [henvle q hq n]

/-- `lscEnv Q u` is a lower semicontinuous envelope for every function bounded below on `Q`. -/
theorem isLscEnvelope_lscEnv {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {A : ℝ}
    (hlb : ∀ q ∈ Q, A ≤ u q.1 q.2) :
    IsLscEnvelope Q u (lscEnv Q u) := by
  obtain ⟨husc, hle, happrox⟩ :=
    isUscEnvelope_uscEnv (Q := Q) (u := fun s x ↦ -u s x) (B := -A)
      (fun q hq ↦ neg_le_neg (hlb q hq))
  refine ⟨?_, ?_, ?_⟩
  · intro q hq y hy
    exact husc.neg q hq y hy
  · intro q hq
    simp only [lscEnv]
    linarith [hle q hq]
  · intro q hq ε hε
    obtain ⟨q', hq'Q, hdist, hgt⟩ := happrox q hq ε hε
    refine ⟨q', hq'Q, hdist, ?_⟩
    simp only [lscEnv]
    linarith

/-- On `Q`, `uscEnv` is bounded above by the same constant as `u`. -/
theorem uscEnv_le_of_le {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {B : ℝ}
    (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B) {q : ℝ × H} (hq : q ∈ Q) :
    uscEnv Q u q.1 q.2 ≤ B := by
  have hS0 : sSup (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (0 + 1 : ℝ)))) ≤ B :=
    csSup_le ⟨u q.1 q.2, ⟨q, ⟨hq, Metric.mem_ball_self (by norm_num)⟩, rfl⟩⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact hub z hz.1)
  have hbddb : BddBelow (range fun n : ℕ ↦
      sSup (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (n + 1 : ℝ))))) :=
    ⟨u q.1 q.2, by
      rintro _ ⟨n, rfl⟩
      exact le_csSup ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hub z hz.1⟩
        ⟨q, ⟨hq, Metric.mem_ball_self (by positivity)⟩, rfl⟩⟩
  exact (ciInf_le hbddb 0).trans (by simpa using hS0)

/-- On `Q`, `lscEnv` is bounded below by the same constant as `u`. -/
theorem le_lscEnv_of_le {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {A : ℝ}
    (hlb : ∀ q ∈ Q, A ≤ u q.1 q.2) {q : ℝ × H} (hq : q ∈ Q) :
    A ≤ lscEnv Q u q.1 q.2 := by
  simp only [lscEnv]
  linarith [uscEnv_le_of_le (Q := Q) (u := fun s x ↦ -u s x) (B := -A)
    (fun z hz ↦ neg_le_neg (hlb z hz)) hq]

/-- Monotonicity of `uscEnv`. -/
theorem uscEnv_mono {Q : Set (ℝ × H)} {u v : ℝ → H → ℝ} {B : ℝ}
    (huv : ∀ q ∈ Q, u q.1 q.2 ≤ v q.1 q.2) (hvb : ∀ q ∈ Q, v q.1 q.2 ≤ B)
    {q : ℝ × H} (hq : q ∈ Q) :
    uscEnv Q u q.1 q.2 ≤ uscEnv Q v q.1 q.2 := by
  have hub : ∀ z ∈ Q, u z.1 z.2 ≤ B := fun z hz ↦ (huv z hz).trans (hvb z hz)
  refine le_ciInf fun n ↦ ?_
  have hbddb : BddBelow (range fun m : ℕ ↦
      sSup (Function.uncurry u '' (Q ∩ Metric.ball q (1 / (m + 1 : ℝ))))) :=
    ⟨u q.1 q.2, by
      rintro _ ⟨m, rfl⟩
      exact le_csSup ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hub z hz.1⟩
        ⟨q, ⟨hq, Metric.mem_ball_self (by positivity)⟩, rfl⟩⟩
  refine (ciInf_le hbddb n).trans (csSup_le ?_ ?_)
  · exact ⟨u q.1 q.2, ⟨q, ⟨hq, Metric.mem_ball_self (by positivity)⟩, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (huv z hz.1).trans (le_csSup ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact hvb w hw.1⟩
      ⟨z, hz, rfl⟩)

/-- An upper semicontinuous function equals its own `uscEnv` on `Q`. -/
theorem uscEnv_eq_self_of_usc {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {B : ℝ}
    (husc : UpperSemicontinuousOn (Function.uncurry u) Q)
    (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B) {q : ℝ × H} (hq : q ∈ Q) :
    uscEnv Q u q.1 q.2 = u q.1 q.2 := by
  have henv := isUscEnvelope_uscEnv hub
  refine le_antisymm ?_ (henv.2.1 q hq)
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (uscEnv Q u q.1 q.2 - u q.1 q.2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hnhds := husc q hq (u q.1 q.2 + ε) (by dsimp [Function.uncurry]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨q', hq'Q, hdist, hgt⟩ := henv.2.2 q hq (min ε δ) (lt_min hε hδ)
  have hlt' : u q'.1 q'.2 < u q.1 q.2 + ε :=
    hball ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)), hq'Q⟩
  have hmin_e : min ε δ ≤ ε := min_le_left ε δ
  dsimp [ε] at hmin_e hlt'
  linarith

/-- `lscEnv Q u ≤ u ≤ uscEnv Q u` on `Q`. -/
theorem lscEnv_le_uscEnv {Q : Set (ℝ × H)} {u : ℝ → H → ℝ} {A B : ℝ}
    (hlb : ∀ q ∈ Q, A ≤ u q.1 q.2) (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B)
    {q : ℝ × H} (hq : q ∈ Q) :
    lscEnv Q u q.1 q.2 ≤ uscEnv Q u q.1 q.2 :=
  ((isLscEnvelope_lscEnv hlb).2.1 q hq).trans ((isUscEnvelope_uscEnv hub).2.1 q hq)

/-- For bounded `u` and continuous bounded `ψ` on `Q`, `uscEnv Q (max u ψ) = max (uscEnv Q u) ψ`. -/
theorem uscEnv_max_continuous {Q : Set (ℝ × H)} {u ψ : ℝ → H → ℝ} {B : ℝ}
    (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B) (hψb : ∀ q ∈ Q, ψ q.1 q.2 ≤ B)
    (hψ : Continuous (Function.uncurry ψ)) {q : ℝ × H} (hq : q ∈ Q) :
    uscEnv Q (fun s x ↦ max (u s x) (ψ s x)) q.1 q.2 = max (uscEnv Q u q.1 q.2) (ψ q.1 q.2) := by
  have hmaxb : ∀ z ∈ Q, max (u z.1 z.2) (ψ z.1 z.2) ≤ B :=
    fun z hz ↦ max_le (hub z hz) (hψb z hz)
  have heq_ψ : uscEnv Q ψ q.1 q.2 = ψ q.1 q.2 :=
    uscEnv_eq_self_of_usc hψ.continuousOn.upperSemicontinuousOn hψb hq
  refine le_antisymm ?_ ?_
  · let rhs : ℝ → H → ℝ := fun s x ↦ max (uscEnv Q u s x) (ψ s x)
    have h_rhs_usc : UpperSemicontinuousOn (Function.uncurry rhs) Q := by
      intro z hz y hy
      have hy1 : uscEnv Q u z.1 z.2 < y := lt_of_le_of_lt (le_max_left _ _) hy
      have hy2 : ψ z.1 z.2 < y := lt_of_le_of_lt (le_max_right _ _) hy
      filter_upwards [(isUscEnvelope_uscEnv hub).1 z hz y hy1,
        hψ.continuousOn.upperSemicontinuousOn z hz y hy2] with w hw1 hw2
      exact max_lt hw1 hw2
    have h_le : ∀ z ∈ Q, max (u z.1 z.2) (ψ z.1 z.2) ≤ rhs z.1 z.2 :=
      fun z hz ↦ max_le_max ((isUscEnvelope_uscEnv hub).2.1 z hz) le_rfl
    have h_rhs_b : ∀ z ∈ Q, rhs z.1 z.2 ≤ B :=
      fun z hz ↦ max_le (uscEnv_le_of_le hub hz) (hψb z hz)
    have h1 := uscEnv_mono (u := fun s x ↦ max (u s x) (ψ s x)) (v := rhs) h_le h_rhs_b hq
    rwa [uscEnv_eq_self_of_usc h_rhs_usc h_rhs_b hq] at h1
  · refine max_le (uscEnv_mono (fun _ _ ↦ le_max_left _ _) hmaxb hq) ?_
    rw [← heq_ψ]
    exact uscEnv_mono (fun _ _ ↦ le_max_right _ _) hmaxb hq

end Envelopes

section RecoveryAndPerron

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasDerivAt_sq_sub' (a s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (σ - a) ^ 2) (2 * (s - a)) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ σ - a) 1 s := (hasDerivAt_id s).sub_const a
  exact (HasDerivAt.pow h0 2).congr_deriv (by simp)

private theorem hasFDerivAt_norm_sq_sub' (b x : H) :
    HasFDerivAt (fun y : H ↦ ‖y - b‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (x - b))) x := by
  have h1 : HasFDerivAt (fun y : H ↦ y - b) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const b
  have h2 := HasFDerivAt.inner ℝ h1 h1
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (x - b) v]
    ring
  · exact (real_inner_self_eq_norm_sq (z - b)).symm

/-- **Analytic core of Perron's method in arbitrary inner-product spaces** (for compact `Q`
and Hamiltonians continuous at tested points): if `u` is upper semicontinuous on `Q`, dominates
every member of a family `ℱ` of usc viscosity subsolutions, and is approximated from below by
members of `ℱ` at nearby points, then `u` is a viscosity subsolution. -/
theorem isSubsolutionOn_of_recovery (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (hQc : IsCompact Q) (htest : J ×ˢ X ⊆ Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hF : ∀ x ∈ X, ∀ z : ℝ, ∀ p : H,
      ContinuousAt (fun q : H × ℝ × H ↦ F q.1 q.2.1 q.2.2) (x, z, p))
    (ℱ : Set (ℝ → H → ℝ)) (u : ℝ → H → ℝ)
    (hFsub : ∀ w ∈ ℱ, IsSubsolutionOn F Q J X w)
    (hFusc : ∀ w ∈ ℱ, UpperSemicontinuousOn (Function.uncurry w) Q)
    (hFle : ∀ w ∈ ℱ, ∀ q ∈ Q, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ Q, ∀ ε > 0, ∃ w ∈ ℱ, ∃ q' ∈ Q,
      dist q' q < ε ∧ u q.1 q.2 - ε < w q'.1 q'.2)
    (huusc : UpperSemicontinuousOn (Function.uncurry u) Q) :
    IsSubsolutionOn F Q J X u := by
  intro φ φt φx tb xb htb hxb hφt hφx hφtc hφxc hmax
  have hpbQ : (tb, xb) ∈ Q := htest ⟨htb, hxb⟩
  set ψ : ℝ → H → ℝ := fun t x ↦ φ t x + ((t - tb) ^ 2 + ‖x - xb‖ ^ 2)
  set ψt : ℝ → H → ℝ := fun t x ↦ φt t x + 2 * (t - tb)
  set ψx : ℝ → H → H := fun t x ↦ φx t x + (2 : ℝ) • (x - xb)
  have hψt : ∀ s y, HasDerivAt (fun σ ↦ ψ σ y) (ψt s y) s := fun s y ↦
    (hφt s y).add ((hasDerivAt_sq_sub' tb s).add_const (‖y - xb‖ ^ 2))
  have hψx : ∀ s y, HasFDerivAt (fun z ↦ ψ s z) (innerSL ℝ (ψx s y)) y := by
    intro s y
    have h := (hφx s y).add ((hasFDerivAt_norm_sq_sub' xb y).const_add ((s - tb) ^ 2))
    refine h.congr_fderiv ?_
    ext v
    simp [ψx, innerSL_apply_apply]
  have hψtc : Continuous (Function.uncurry ψt) := by
    exact hφtc.add (by fun_prop)
  have hψxc : Continuous (Function.uncurry ψx) := by
    exact hφxc.add (by fun_prop)
  have hψcont : Continuous (Function.uncurry ψ) :=
    testFun_continuous hψt hψx hψtc hψxc
  have hψt_at : ψt tb xb = φt tb xb := by simp [ψt]
  have hψx_at : ψx tb xb = φx tb xb := by simp [ψx]
  have hmaxψ : ∀ q ∈ Q, u q.1 q.2 - ψ q.1 q.2 ≤ u tb xb - ψ tb xb := by
    intro q hq
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb xb - φ tb xb := hmax hq
    have hsq : 0 ≤ (q.1 - tb) ^ 2 + ‖q.2 - xb‖ ^ 2 := by positivity
    dsimp [ψ]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      add_zero]
    linarith
  have hstrict : ∀ q ∈ Q, q ≠ (tb, xb) → u q.1 q.2 - ψ q.1 q.2 < u tb xb - ψ tb xb := by
    intro q hq hne
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb xb - φ tb xb := hmax hq
    have hsq : 0 < (q.1 - tb) ^ 2 + ‖q.2 - xb‖ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg (q.1 - tb)) with h1 | h1
      · rcases eq_or_lt_of_le (sq_nonneg ‖q.2 - xb‖) with h2 | h2
        · have ht_eq : q.1 = tb := by nlinarith [h1]
          have hx_eq : q.2 = xb := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [h2]))
          exact absurd (Prod.ext ht_eq hx_eq) hne
        · linarith [sq_nonneg (q.1 - tb)]
      · linarith [sq_nonneg ‖q.2 - xb‖]
    dsimp [ψ]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      add_zero]
    linarith
  have hchoice : ∀ n : ℕ, ∃ w ∈ ℱ, ∃ q' ∈ Q,
      dist q' (tb, xb) < 1 / (n + 1 : ℝ) ∧ u tb xb - 1 / (n + 1 : ℝ) < w q'.1 q'.2 :=
    fun n ↦ hFsup (tb, xb) hpbQ (1 / (n + 1 : ℝ)) (by positivity)
  choose w hwF q' hq'Q hq'dist hwgt using hchoice
  have hexmax : ∀ n : ℕ, ∃ q ∈ Q, IsMaxOn (fun z : ℝ × H ↦ w n z.1 z.2 - ψ z.1 z.2) Q q := by
    intro n
    have husc' : UpperSemicontinuousOn (fun z : ℝ × H ↦ w n z.1 z.2 - ψ z.1 z.2) Q := by
      have h := (hFusc (w n) (hwF n)).add hψcont.neg.continuousOn.upperSemicontinuousOn
      intro z hz y hy
      filter_upwards [h z hz y (by dsimp [Function.uncurry] at hy ⊢; linarith)] with r hr
      dsimp [Function.uncurry] at hr
      linarith
    exact husc'.exists_isMaxOn ⟨(tb, xb), hpbQ⟩ hQc
  choose p hpQ hpmax using hexmax
  have hεtend : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hq'tend : Tendsto q' atTop (𝓝 (tb, xb)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hεtend δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at h2
    exact lt_trans (hq'dist n) h2
  have hψq'tend : Tendsto (fun n ↦ ψ (q' n).1 (q' n).2) atTop (𝓝 (ψ tb xb)) :=
    (hψcont.tendsto (tb, xb)).comp hq'tend
  have hconv : ∀ ρ > 0, ∀ᶠ n in atTop, dist (p n) (tb, xb) < ρ := by
    intro ρ hρ
    rcases (Q ∩ (Metric.ball (tb, xb) ρ)ᶜ).eq_empty_or_nonempty with hK | hK
    · filter_upwards with n
      by_contra hcon
      have hmem : p n ∈ Q ∩ (Metric.ball (tb, xb) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      rw [hK] at hmem
      exact hmem
    · have hKc : IsCompact (Q ∩ (Metric.ball (tb, xb) ρ)ᶜ) :=
        hQc.inter_right Metric.isOpen_ball.isClosed_compl
      have huψ : UpperSemicontinuousOn (fun q : ℝ × H ↦ u q.1 q.2 - ψ q.1 q.2) Q := by
        have h := huusc.add hψcont.neg.continuousOn.upperSemicontinuousOn
        intro q hq y hy
        filter_upwards [h q hq y (by dsimp [Function.uncurry] at hy ⊢; linarith)] with r hr
        dsimp [Function.uncurry] at hr
        linarith
      obtain ⟨q₀, hq₀K, hq₀max⟩ := (huψ.mono inter_subset_left).exists_isMaxOn hK hKc
      have hne : q₀ ≠ (tb, xb) := fun h ↦ hq₀K.2 (by rw [h]; exact Metric.mem_ball_self hρ)
      have hgap := hstrict q₀ hq₀K.1 hne
      set η : ℝ := (u tb xb - ψ tb xb - (u q₀.1 q₀.2 - ψ q₀.1 q₀.2)) / 2
      have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hεtend η hη
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hψq'tend η hη
      filter_upwards [eventually_ge_atTop (max N1 N2)] with n hnN
      by_contra hcon
      have hmem : p n ∈ Q ∩ (Metric.ball (tb, xb) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2 ≤
          w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
      have h2 := hFle (w n) (hwF n) (p n) (hpQ n)
      have h3 : u (p n).1 (p n).2 - ψ (p n).1 (p n).2 ≤ u q₀.1 q₀.2 - ψ q₀.1 q₀.2 := hq₀max hmem
      have h4 : 1 / (n + 1 : ℝ) < η := by
        have h := hN1 n (le_trans (le_max_left _ _) hnN)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at h
      have h5 : |ψ (q' n).1 (q' n).2 - ψ tb xb| < η := by
        have h := hN2 n (le_trans (le_max_right _ _) hnN)
        rwa [Real.dist_eq] at h
      have h6 := hwgt n
      have h7 := abs_lt.mp h5
      dsimp [η] at h4 h7
      linarith
  have hptend : Tendsto p atTop (𝓝 (tb, xb)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    exact Filter.eventually_atTop.mp (hconv ε hε)
  have hpwithin : Tendsto p atTop (𝓝[Q] (tb, xb)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hptend (Eventually.of_forall hpQ)
  have hint : ∀ᶠ n in atTop, (p n).1 ∈ J ∧ (p n).2 ∈ X :=
    hpwithin.eventually (hopen (tb, xb) hpbQ ⟨htb, hxb⟩)
  have hineq : ∀ᶠ n in atTop,
      ψt (p n).1 (p n).2 + F (p n).2 (w n (p n).1 (p n).2) (ψx (p n).1 (p n).2) ≤ 0 := by
    filter_upwards [hint] with n hn
    exact hFsub (w n) (hwF n) ψ ψt ψx (p n).1 (p n).2 hn.1 hn.2 hψt hψx hψtc hψxc
      (by simpa only [Prod.mk.eta] using hpmax n)
  have hψtend : Tendsto (fun n ↦ ψ (p n).1 (p n).2) atTop (𝓝 (ψ tb xb)) :=
    (hψcont.tendsto (tb, xb)).comp hptend
  have hwtend : Tendsto (fun n ↦ w n (p n).1 (p n).2) atTop (𝓝 (u tb xb)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hψtend (δ / 3) (by linarith)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hεtend (δ / 3) (by linarith)
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hψq'tend (δ / 3) (by linarith)
    refine ⟨max N1 (max N2 N3), fun n hn ↦ ?_⟩
    have hn1 := hN1 n (le_trans (le_max_left _ _) hn)
    have hn2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2 ≤
        w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
    have h2 := hFle (w n) (hwF n) (p n) (hpQ n)
    have h3 := hmaxψ (p n) (hpQ n)
    have h6 := hwgt n
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at hn2
    rw [Real.dist_eq] at hn1 hn3 ⊢
    have h8 := abs_lt.mp hn1
    have h9 := abs_lt.mp hn3
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hFtend : Tendsto (fun n ↦ ψt (p n).1 (p n).2
      + F (p n).2 (w n (p n).1 (p n).2) (ψx (p n).1 (p n).2)) atTop
      (𝓝 (ψt tb xb + F xb (u tb xb) (ψx tb xb))) := by
    have h1 : Tendsto (fun n ↦ ψt (p n).1 (p n).2) atTop (𝓝 (ψt tb xb)) :=
      (hψtc.tendsto (tb, xb)).comp hptend
    have h2 : Tendsto (fun n ↦ ψx (p n).1 (p n).2) atTop (𝓝 (ψx tb xb)) :=
      (hψxc.tendsto (tb, xb)).comp hptend
    have h3 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 xb) :=
      (continuous_snd.tendsto (tb, xb)).comp hptend
    have h4 : Tendsto (fun n ↦ ((p n).2, w n (p n).1 (p n).2, ψx (p n).1 (p n).2)) atTop
        (𝓝 (xb, u tb xb, ψx tb xb)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact h3.prodMk (hwtend.prodMk h2)
    exact h1.add ((hF xb hxb (u tb xb) (ψx tb xb)).tendsto.comp h4)
  have hle := le_of_tendsto hFtend hineq
  rwa [hψt_at, hψx_at] at hle

/-- **The upper semicontinuous envelope of a supremum of viscosity subsolutions is a viscosity
subsolution** (Crandall–Ishii–Lions Lemma 4.2, lifted to arbitrary inner-product spaces `H`).
Ref: [crandallishii1992]. -/
@[main_result, cite crandallishii1992 "Lemma 4.2, upper envelope of subsolutions"
  (relation := specializes)]
theorem uscEnvelope_sSup_isSubsolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H))
    (J : Set ℝ) (X : Set H)
    (hQc : IsCompact Q) (htest : J ×ˢ X ⊆ Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hF : ∀ x ∈ X, ∀ z : ℝ, ∀ p : H,
      ContinuousAt (fun q : H × ℝ × H ↦ F q.1 q.2.1 q.2.2) (x, z, p))
    (ℱ : Set (ℝ → H → ℝ)) (u ubar : ℝ → H → ℝ)
    (hFsub : ∀ w ∈ ℱ, IsSubsolutionOn F Q J X w)
    (hFusc : ∀ w ∈ ℱ, UpperSemicontinuousOn (Function.uncurry w) Q)
    (hFle : ∀ w ∈ ℱ, ∀ q ∈ Q, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ Q, ∀ ε > 0, ∃ w ∈ ℱ, u q.1 q.2 - ε < w q.1 q.2)
    (henv : IsUscEnvelope Q u ubar) :
    IsSubsolutionOn F Q J X ubar := by
  obtain ⟨husc, hle, happrox⟩ := henv
  refine isSubsolutionOn_of_recovery F Q J X hQc htest hopen hF ℱ ubar hFsub hFusc
    (fun w hw q hq ↦ (hFle w hw q hq).trans (hle q hq)) ?_ husc
  intro q hq ε hε
  obtain ⟨q', hq'Q, hdist, hgt⟩ := happrox q hq (ε / 2) (by linarith)
  obtain ⟨w, hwF, hwgt⟩ := hFsup q' hq'Q (ε / 2) (by linarith)
  exact ⟨w, hwF, q', hq'Q, by linarith, by linarith⟩

private theorem partial_eq_of_isLocalMaxOn' {u φ : ℝ → H → ℝ} {ut φt : ℝ} {ux φx : H}
    {Q : Set (ℝ × H)} {t : ℝ} {x : H} {r : ℝ} (hr : 0 < r)
    (hQ : Q ∈ 𝓝 (t, x))
    (hu : HasFDerivAt (Function.uncurry u)
      ((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) (t, x))
    (hφ : HasFDerivAt (Function.uncurry φ)
      ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx)) (t, x))
    (hmax : IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2)
      (Q ∩ Metric.ball (t, x) r) (t, x)) :
    φt = ut ∧ φx = ux := by
  have hloc : IsLocalMax (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) (t, x) :=
    Filter.mem_of_superset (Filter.inter_mem hQ (Metric.ball_mem_nhds (t, x) hr)) fun _ hq ↦ hmax hq
  have hdiff : HasFDerivAt (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2)
      (((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) -
        ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx))) (t, x) :=
    hu.sub hφ
  have hzero : fderiv ℝ (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) (t, x) = 0 :=
    hloc.fderiv_eq_zero
  rw [hdiff.fderiv] at hzero
  have ht0 : (((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) -
      ((ContinuousLinearMap.toSpanSingleton ℝ φt).coprod (innerSL ℝ φx)))
      ((1 : ℝ), (0 : H)) = 0 := by simp [hzero]
  simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, inner_zero_right,
    add_zero, one_smul] at ht0
  refine ⟨by linarith, sub_eq_zero.mp ?_⟩
  have hx0 := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L ((0 : ℝ), φx - ux)) hzero
  simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, zero_smul, zero_add,
    _root_.zero_apply] at hx0
  exact inner_self_eq_zero (𝕜 := ℝ).mp (by rw [inner_sub_left]; linarith)

/-- **Perron's existence theorem** for first-order Hamilton–Jacobi equations on a compact
contact set `Q ⊆ ℝ × H` (Crandall–Ishii–Lions Theorem 4.1).

Given bounded sub- and supersolutions `u₀ ≤ v₀` on `Q` (with `u₀` upper semicontinuous,
`v₀` lower semicontinuous, and `J ×ˢ X` open in `ℝ × H`), the Perron supremum
`u(t, x) = sSup {w(t, x) | IsSubsolutionOn F Q J X (uscEnv Q w) ∧ u₀ ≤ w ≤ v₀}` satisfies:
1. `u₀ ≤ u ≤ v₀` pointwise on `Q`,
2. `uscEnv Q u` is a viscosity subsolution on `Q`,
3. `lscEnv Q u` is a viscosity supersolution on `Q` (proved via Perron's local bump).
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Theorem 4.1, Perron's method" (relation := adapted)]
theorem perron_exists_solution (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H))
    (J : Set ℝ) (X : Set H) (A B : ℝ)
    (hQc : IsCompact Q) (htest : J ×ˢ X ⊆ Q)
    (hopen : IsOpen (J ×ˢ X))
    (hF : ∀ x ∈ X, ∀ z : ℝ, ∀ p : H,
      ContinuousAt (fun q : H × ℝ × H ↦ F q.1 q.2.1 q.2.2) (x, z, p))
    (u₀ v₀ : ℝ → H → ℝ)
    (hu₀_lb : ∀ q ∈ Q, A ≤ u₀ q.1 q.2) (hv₀_ub : ∀ q ∈ Q, v₀ q.1 q.2 ≤ B)
    (hu₀_usc : UpperSemicontinuousOn (Function.uncurry u₀) Q)
    (hv₀_lsc : LowerSemicontinuousOn (Function.uncurry v₀) Q)
    (hu₀_sub : IsSubsolutionOn F Q J X u₀)
    (hv₀_sup : IsSupersolutionOn F Q J X v₀)
    (hord : ∀ q ∈ Q, u₀ q.1 q.2 ≤ v₀ q.1 q.2) :
    ∃ u : ℝ → H → ℝ,
      (∀ q ∈ Q, u₀ q.1 q.2 ≤ u q.1 q.2 ∧ u q.1 q.2 ≤ v₀ q.1 q.2) ∧
      IsSubsolutionOn F Q J X (uscEnv Q u) ∧
      IsSupersolutionOn F Q J X (lscEnv Q u) := by
  have hrelopen : TestDomainIsRelativelyOpen Q J X := fun q _ hq ↦
    nhdsWithin_le_nhds (hopen.mem_nhds hq)
  let 𝒲 : Set (ℝ → H → ℝ) := { w |
    (∀ q ∈ Q, u₀ q.1 q.2 ≤ w q.1 q.2 ∧ w q.1 q.2 ≤ v₀ q.1 q.2) ∧
    IsSubsolutionOn F Q J X (uscEnv Q w) }
  have hu₀_mem : u₀ ∈ 𝒲 := by
    refine ⟨fun q hq ↦ ⟨le_rfl, hord q hq⟩, ?_⟩
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    have heq : ∀ q ∈ Q, uscEnv Q u₀ q.1 q.2 = u₀ q.1 q.2 := fun q hq ↦
      uscEnv_eq_self_of_usc hu₀_usc (fun z hz ↦ (hord z hz).trans (hv₀_ub z hz)) hq
    rw [heq (t, x) (htest ⟨ht, hx⟩)]
    refine hu₀_sub φ φt φx t x ht hx hφt hφx hφtc hφxc fun q hq ↦ ?_
    have hm := hmax hq
    change uscEnv Q u₀ q.1 q.2 - φ q.1 q.2 ≤ uscEnv Q u₀ t x - φ t x at hm
    rwa [heq q hq, heq (t, x) (htest ⟨ht, hx⟩)] at hm
  let u : ℝ → H → ℝ := fun t x ↦ sSup ((fun w : ℝ → H → ℝ ↦ w t x) '' 𝒲)
  have hu_bdd : ∀ q ∈ Q, u₀ q.1 q.2 ≤ u q.1 q.2 ∧ u q.1 q.2 ≤ v₀ q.1 q.2 := by
    intro q hq
    have hne : ((fun w : ℝ → H → ℝ ↦ w q.1 q.2) '' 𝒲).Nonempty := ⟨u₀ q.1 q.2, ⟨u₀, hu₀_mem, rfl⟩⟩
    have hbd : BddAbove ((fun w : ℝ → H → ℝ ↦ w q.1 q.2) '' 𝒲) :=
      ⟨v₀ q.1 q.2, by rintro _ ⟨w, hw, rfl⟩; exact (hw.1 q hq).2⟩
    exact ⟨le_csSup hbd ⟨u₀, hu₀_mem, rfl⟩,
      csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; exact (hw.1 q hq).2)⟩
  have hu_lb : ∀ q ∈ Q, A ≤ u q.1 q.2 := fun q hq ↦ (hu₀_lb q hq).trans (hu_bdd q hq).1
  have hu_ub : ∀ q ∈ Q, u q.1 q.2 ≤ B := fun q hq ↦ (hu_bdd q hq).2.trans (hv₀_ub q hq)
  have hsub : IsSubsolutionOn F Q J X (uscEnv Q u) := by
    let ℱ : Set (ℝ → H → ℝ) := uscEnv Q '' 𝒲
    have hF_ub : ∀ w ∈ 𝒲, ∀ q ∈ Q, w q.1 q.2 ≤ B := fun w hw q hq ↦
      (hw.1 q hq).2.trans (hv₀_ub q hq)
    refine isSubsolutionOn_of_recovery F Q J X hQc htest hrelopen hF ℱ (uscEnv Q u)
      ?_ ?_ ?_ ?_ (isUscEnvelope_uscEnv hu_ub).1
    · rintro _ ⟨w, hw, rfl⟩; exact hw.2
    · rintro _ ⟨w, hw, rfl⟩
      exact (isUscEnvelope_uscEnv (hF_ub w hw)).1
    · rintro _ ⟨w, hw, rfl⟩ q hq
      refine uscEnv_mono (fun z hz ↦ ?_) hu_ub hq
      have hbd : BddAbove ((fun f : ℝ → H → ℝ ↦ f z.1 z.2) '' 𝒲) :=
        ⟨v₀ z.1 z.2, by rintro _ ⟨f, hf, rfl⟩; exact (hf.1 z hz).2⟩
      exact le_csSup hbd ⟨w, hw, rfl⟩
    · intro q hq ε hε
      obtain ⟨q', hq'Q, hdist, hgt1⟩ := (isUscEnvelope_uscEnv hu_ub).2.2 q hq (ε / 2) (by linarith)
      have hne : ((fun w : ℝ → H → ℝ ↦ w q'.1 q'.2) '' 𝒲).Nonempty :=
        ⟨u₀ q'.1 q'.2, ⟨u₀, hu₀_mem, rfl⟩⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, hgt2⟩ :=
        exists_lt_of_lt_csSup hne (show u q'.1 q'.2 - ε / 2 < u q'.1 q'.2 by linarith)
      have hle_env := (isUscEnvelope_uscEnv (hF_ub w hw)).2.1 q' hq'Q
      exact ⟨uscEnv Q w, ⟨w, hw, rfl⟩, q', hq'Q, by linarith, by linarith⟩
  refine ⟨u, hu_bdd, hsub, ?_⟩
  -- Supersolution property of `lscEnv Q u` via Perron's local bump.
  intro φ φt φx t₀ x₀ ht₀ hx₀ hφt hφx hφtc hφxc hmin
  by_contra hneg
  push Not at hneg
  have hp₀Q : (t₀, x₀) ∈ Q := htest ⟨ht₀, hx₀⟩
  set c : ℝ := lscEnv Q u t₀ x₀ - φ t₀ x₀
  let φ' : ℝ → H → ℝ := fun t x ↦ φ t x + c
  have hφ't : ∀ s y, HasDerivAt (fun σ ↦ φ' σ y) (φt s y) s := fun s y ↦ (hφt s y).add_const c
  have hφ'x : ∀ s y, HasFDerivAt (fun z ↦ φ' s z) (innerSL ℝ (φx s y)) y :=
    fun s y ↦ (hφx s y).add_const c
  have hφ'_eq : φ' t₀ x₀ = lscEnv Q u t₀ x₀ := by dsimp [φ', c]; ring
  have hφ'_le : ∀ q ∈ Q, φ' q.1 q.2 ≤ lscEnv Q u q.1 q.2 := by
    intro q hq
    have hm := hmin hq
    change lscEnv Q u t₀ x₀ - φ t₀ x₀ ≤ lscEnv Q u q.1 q.2 - φ q.1 q.2 at hm
    dsimp [φ', c]; linarith
  have hφ'_cont : Continuous (Function.uncurry φ') := testFun_continuous hφ't hφ'x hφtc hφxc
  -- Strict inequality `lscEnv Q u t₀ x₀ < v₀ t₀ x₀` (otherwise `φ'` touches `v₀` from below).
  have hlt_v₀ : lscEnv Q u t₀ x₀ < v₀ t₀ x₀ := by
    have hle_v₀ : lscEnv Q u t₀ x₀ ≤ v₀ t₀ x₀ :=
      ((isLscEnvelope_lscEnv hu_lb).2.1 (t₀, x₀) hp₀Q).trans (hu_bdd (t₀, x₀) hp₀Q).2
    refine lt_of_le_of_ne hle_v₀ fun heq ↦ ?_
    have hvmin : IsMinOn (fun q : ℝ × H ↦ v₀ q.1 q.2 - φ q.1 q.2) Q (t₀, x₀) := by
      intro q hq
      have h1 := ((isLscEnvelope_lscEnv hu_lb).2.1 q hq).trans (hu_bdd q hq).2
      have h2 := hmin hq
      change lscEnv Q u t₀ x₀ - φ t₀ x₀ ≤ lscEnv Q u q.1 q.2 - φ q.1 q.2 at h2
      change v₀ t₀ x₀ - φ t₀ x₀ ≤ v₀ q.1 q.2 - φ q.1 q.2
      linarith
    have hsup_ineq := hv₀_sup φ φt φx t₀ x₀ ht₀ hx₀ hφt hφx hφtc hφxc hvmin
    rw [← heq] at hsup_ineq
    linarith
  -- Choose `r > 0` and `γ > 0` so the quadratic bump stays strictly below `v₀` and is a strict
  -- subsolution inside `ball (t₀, x₀) r ⊆ J ×ˢ X`.
  set θ : ℝ := -(φt t₀ x₀ + F x₀ (lscEnv Q u t₀ x₀) (φx t₀ x₀)) / 4
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hgap_v₀ : 0 < v₀ t₀ x₀ - φ' t₀ x₀ := by linarith
  set μ : ℝ := (v₀ t₀ x₀ - φ' t₀ x₀) / 2
  have hμ : 0 < μ := by dsimp [μ]; linarith
  obtain ⟨δF, hδF, hFball⟩ := Metric.continuousAt_iff.mp
    (hF x₀ hx₀ (φ' t₀ x₀) (φx t₀ x₀)) θ hθ
  have hball_mem : ∀ᶠ q in 𝓝 (t₀, x₀),
      q ∈ J ×ˢ X ∧
      φt q.1 q.2 + θ < φt t₀ x₀ + 2 * θ ∧
      dist (q.2, φ' q.1 q.2, φx q.1 q.2) (x₀, φ' t₀ x₀, φx t₀ x₀) < δF / 2 ∧
      φ' q.1 q.2 + μ < v₀ q.1 q.2 := by
    have h1 : J ×ˢ X ∈ 𝓝 (t₀, x₀) := hopen.mem_nhds ⟨ht₀, hx₀⟩
    have h2 : ∀ᶠ q in 𝓝 (t₀, x₀), φt q.1 q.2 < φt t₀ x₀ + θ :=
      hφtc.continuousAt.eventually
        (Iio_mem_nhds (by change φt t₀ x₀ < φt t₀ x₀ + θ; linarith))
    have h3 : ∀ᶠ q in 𝓝 (t₀, x₀),
        dist (q.2, φ' q.1 q.2, φx q.1 q.2) (x₀, φ' t₀ x₀, φx t₀ x₀) < δF / 2 :=
      (continuous_snd.prodMk (hφ'_cont.prodMk hφxc)).continuousAt.eventually
        (Metric.ball_mem_nhds _ (by linarith))
    have h4_lsc : LowerSemicontinuousOn (fun q : ℝ × H ↦ v₀ q.1 q.2 - φ' q.1 q.2) Q := by
      have h := hv₀_lsc.add hφ'_cont.neg.continuousOn.lowerSemicontinuousOn
      intro q hq y hy
      filter_upwards [h q hq y (by dsimp [Function.uncurry] at hy ⊢; linarith)] with r hr
      dsimp [Function.uncurry] at hr
      linarith
    have h4_within : ∀ᶠ q in 𝓝[Q] (t₀, x₀), μ < v₀ q.1 q.2 - φ' q.1 q.2 :=
      h4_lsc (t₀, x₀) hp₀Q μ (by dsimp [μ]; linarith)
    have h4 : ∀ᶠ q in 𝓝 (t₀, x₀), μ < v₀ q.1 q.2 - φ' q.1 q.2 := by
      rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset h1 htest)] at h4_within
      exact h4_within
    filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
    exact ⟨hq1, by linarith, hq3, by linarith⟩
  obtain ⟨r₀, hr₀, hr₀_spec⟩ := Metric.mem_nhds_iff.mp hball_mem
  set r : ℝ := min 1 (min r₀ (min (θ / 8) (δF / 8)))
  have hr : 0 < r := lt_min one_pos (lt_min hr₀ (lt_min (by linarith) (by linarith)))
  have hr_one : r ≤ 1 := min_le_left _ _
  have hr_r₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_θ : r ≤ θ / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_δ : r ≤ δF / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (μ / 2) (min (δF / 4) (r ^ 2 / 4))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  let wB : ℝ → H → ℝ := fun t x ↦ φ' t x + η - ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  let wBt : ℝ → H → ℝ := fun t x ↦ φt t x - 2 * (t - t₀)
  let wBx : ℝ → H → H := fun t x ↦ φx t x - (2 : ℝ) • (x - x₀)
  have hwBt : ∀ s y, HasDerivAt (fun σ ↦ wB σ y) (wBt s y) s := fun s y ↦
    ((hφ't s y).add_const η).sub ((hasDerivAt_sq_sub' t₀ s).add_const (‖y - x₀‖ ^ 2))
  have hwBx : ∀ s y, HasFDerivAt (fun z ↦ wB s z) (innerSL ℝ (wBx s y)) y := by
    intro s y
    have h := ((hφ'x s y).add_const η).sub
      ((hasFDerivAt_norm_sq_sub' x₀ y).const_add ((s - t₀) ^ 2))
    refine h.congr_fderiv ?_
    ext v
    simp [wBx, innerSL_apply_apply]
  have hwBtc : Continuous (Function.uncurry wBt) := hφtc.sub (by fun_prop)
  have hwBxc : Continuous (Function.uncurry wBx) := hφxc.sub (by fun_prop)
  have hwB_cont : Continuous (Function.uncurry wB) := testFun_continuous hwBt hwBx hwBtc hwBxc
  have hwB_le_v₀ : ∀ q ∈ Metric.ball (t₀, x₀) r, wB q.1 q.2 ≤ v₀ q.1 q.2 := by
    intro q hq
    have hspec := hr₀_spec (Metric.ball_subset_ball hr_r₀ hq)
    have hsq : 0 ≤ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by positivity
    dsimp [wB]
    linarith [min_le_left (μ / 2) (min (δF / 4) (r ^ 2 / 4)), hspec.2.2.2]
  have hwB_pde : ∀ q ∈ Metric.ball (t₀, x₀) r,
      wBt q.1 q.2 + F q.2 (wB q.1 q.2) (wBx q.1 q.2) ≤ 0 := by
    intro q hq
    have hspec := hr₀_spec (Metric.ball_subset_ball hr_r₀ hq)
    have hd : dist q (t₀, x₀) < r := Metric.mem_ball.mp hq
    have hdt : |q.1 - t₀| < r := by
      rw [Prod.dist_eq, Real.dist_eq] at hd
      exact lt_of_le_of_lt (le_max_left _ _) hd
    have hdx : ‖q.2 - x₀‖ < r := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
      exact lt_of_le_of_lt (le_max_right _ _) hd
    have hη_δ : η ≤ δF / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_r : η ≤ r ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hdist_F : dist (q.2, wB q.1 q.2, wBx q.1 q.2) (x₀, φ' t₀ x₀, φx t₀ x₀) < δF := by
      have htri := dist_triangle (q.2, wB q.1 q.2, wBx q.1 q.2)
        (q.2, φ' q.1 q.2, φx q.1 q.2) (x₀, φ' t₀ x₀, φx t₀ x₀)
      have hstep : dist (q.2, wB q.1 q.2, wBx q.1 q.2) (q.2, φ' q.1 q.2, φx q.1 q.2) < δF / 2 := by
        rw [Prod.dist_eq, Prod.dist_eq]
        refine max_lt (by simpa using by linarith) (max_lt ?_ ?_)
        · rw [Real.dist_eq]
          dsimp [wB]
          have hsub : φ' q.1 q.2 + η - ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) - φ' q.1 q.2 =
              η - ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) := by ring
          rw [hsub, abs_lt]
          have hsq1 : (q.1 - t₀) ^ 2 < r ^ 2 := by nlinarith [abs_lt.mp hdt]
          have hsq2 : ‖q.2 - x₀‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (q.2 - x₀)]
          have hr_lt : r ^ 2 ≤ r := by nlinarith
          have hsum_nn : 0 ≤ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by positivity
          have hsum_lt : (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 < 2 * r ^ 2 := by linarith
          constructor <;> linarith
        · rw [dist_eq_norm]
          have hsub : wBx q.1 q.2 - φx q.1 q.2 = -((2 : ℝ) • (q.2 - x₀)) := by dsimp [wBx]; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          linarith
      linarith [hspec.2.2.1]
    have hF_close : |F q.2 (wB q.1 q.2) (wBx q.1 q.2) - F x₀ (φ' t₀ x₀) (φx t₀ x₀)| < θ := by
      simpa [Real.dist_eq] using hFball hdist_F
    have hdt_abs : -2 * (q.1 - t₀) ≤ θ / 4 := by
      linarith [(abs_lt.mp hdt).1]
    dsimp [wBt]
    rw [hφ'_eq] at hF_close
    dsimp [θ] at hF_close hspec hdt_abs
    linarith [(abs_lt.mp hF_close).2, hspec.2.1]
  have hwB_lt_u : ∀ q ∈ Q, q ∉ Metric.ball (t₀, x₀) r → wB q.1 q.2 < u q.1 q.2 := by
    intro q hqQ hnot
    have hd : r ≤ dist q (t₀, x₀) := not_lt.mp (by simpa [Metric.mem_ball] using hnot)
    have hsq : r ^ 2 ≤ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hd
      rcases le_max_iff.mp hd with h1 | h2
      · nlinarith [sq_abs (q.1 - t₀), sq_nonneg ‖q.2 - x₀‖]
      · nlinarith [sq_nonneg (q.1 - t₀), norm_nonneg (q.2 - x₀)]
    have hη_r : η ≤ r ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hle1 := hφ'_le q hqQ
    have hle2 := (isLscEnvelope_lscEnv hu_lb).2.1 q hqQ
    dsimp [wB]
    have : 0 < r ^ 2 := sq_pos_of_pos hr
    linarith
  let w : ℝ → H → ℝ := fun t x ↦ max (u t x) (wB t x)
  have hw_bounds : ∀ q ∈ Q, u₀ q.1 q.2 ≤ w q.1 q.2 ∧ w q.1 q.2 ≤ v₀ q.1 q.2 := by
    intro q hq
    refine ⟨(hu_bdd q hq).1.trans (le_max_left _ _), max_le (hu_bdd q hq).2 ?_⟩
    by_cases hmem : q ∈ Metric.ball (t₀, x₀) r
    · exact hwB_le_v₀ q hmem
    · exact (hwB_lt_u q hq hmem).le.trans (hu_bdd q hq).2
  have hw_sub : IsSubsolutionOn F Q J X (uscEnv Q w) := by
    intro χ χt χx t x ht hx hχt hχx hχtc hχxc hmax
    have hqQ : (t, x) ∈ Q := htest ⟨ht, hx⟩
    have hwB_le_B : ∀ q ∈ Q, wB q.1 q.2 ≤ B := fun q hq ↦
      (le_max_right (u q.1 q.2) (wB q.1 q.2)).trans ((hw_bounds q hq).2.trans (hv₀_ub q hq))
    have heq_w : ∀ q ∈ Q, uscEnv Q w q.1 q.2 = max (uscEnv Q u q.1 q.2) (wB q.1 q.2) :=
      fun q hq ↦ uscEnv_max_continuous hu_ub hwB_le_B hwB_cont hq
    rw [heq_w (t, x) hqQ]
    rcases max_cases (uscEnv Q u t x) (wB t x) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
      refine hsub χ χt χx t x ht hx hχt hχx hχtc hχxc fun q hq ↦ ?_
      have hm := hmax hq
      change uscEnv Q w q.1 q.2 - χ q.1 q.2 ≤ uscEnv Q w t x - χ t x at hm
      rw [heq_w q hq, heq_w (t, x) hqQ, heq] at hm
      exact le_trans (sub_le_sub_right (le_max_left _ _) _) hm
    · have hmem_ball : (t, x) ∈ Metric.ball (t₀, x₀) r := by
        by_contra hnot
        have h1 := hwB_lt_u (t, x) hqQ hnot
        have h2 := (isUscEnvelope_uscEnv hu_ub).2.1 (t, x) hqQ
        linarith
      have hχ_fd := (testFun_hasStrictFDerivAt hχt hχx hχtc hχxc (t, x)).hasFDerivAt
      have hwB_fd := (testFun_hasStrictFDerivAt hwBt hwBx hwBtc hwBxc (t, x)).hasFDerivAt
      have hloc_max : IsMaxOn (fun q : ℝ × H ↦ wB q.1 q.2 - χ q.1 q.2)
          (Q ∩ Metric.ball (t, x) 1) (t, x) := by
        intro q hq
        have hm := hmax hq.1
        change uscEnv Q w q.1 q.2 - χ q.1 q.2 ≤ uscEnv Q w t x - χ t x at hm
        rw [heq_w q hq.1, heq_w (t, x) hqQ, heq] at hm
        exact le_trans (sub_le_sub_right (le_max_right _ _) _) hm
      obtain ⟨h1, h2⟩ := partial_eq_of_isLocalMaxOn' one_pos
        (Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hx⟩) htest) hwB_fd hχ_fd hloc_max
      rw [heq, h1, h2]
      exact hwB_pde (t, x) hmem_ball
  have hw_mem : w ∈ 𝒲 := ⟨hw_bounds, hw_sub⟩
  have hw_le_u : ∀ q ∈ Q, wB q.1 q.2 ≤ u q.1 q.2 := by
    intro q hq
    have hbd : BddAbove ((fun z : ℝ → H → ℝ ↦ z q.1 q.2) '' 𝒲) :=
      ⟨v₀ q.1 q.2, by rintro _ ⟨z, hz, rfl⟩; exact (hz.1 q hq).2⟩
    exact (le_max_right (u q.1 q.2) (wB q.1 q.2)).trans (le_csSup hbd ⟨w, hw_mem, rfl⟩)
  have hε_bump : 0 < η / 4 := by linarith
  have hcont_w := (hwB_cont.sub hφ'_cont).continuousAt (x := (t₀, x₀))
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.mem_nhds_iff.mp
    (hcont_w.eventually (Ioi_mem_nhds (show η / 2 < wB t₀ x₀ - φ' t₀ x₀ by
      dsimp [wB]; simp; linarith)))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp
    (hφ'_cont.continuousAt (x := (t₀, x₀))) (η / 4) hε_bump
  set δ' : ℝ := min (η / 4) (min δ₁ δ₂)
  obtain ⟨q', hq'Q, hdist', hlt'⟩ :=
    (isLscEnvelope_lscEnv hu_lb).2.2 (t₀, x₀) hp₀Q δ' (lt_min hε_bump (lt_min hδ₁ hδ₂))
  have hbump_gt : η / 2 < wB q'.1 q'.2 - φ' q'.1 q'.2 :=
    hδ₁_spec (Metric.mem_ball.mpr (lt_of_lt_of_le hdist'
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hφ'_close : |φ' q'.1 q'.2 - φ' t₀ x₀| < η / 4 := by
    simpa [Real.dist_eq, Function.uncurry] using hδ₂_spec (lt_of_lt_of_le hdist'
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hle_u := hw_le_u q' hq'Q
  have hδ'_e : δ' ≤ η / 4 := min_le_left _ _
  linarith [(abs_lt.mp hφ'_close).1]

end RecoveryAndPerron

end OptimizationDynamics.PDE.Viscosity.Multidim
