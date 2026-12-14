/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MinimizingMovement.Basic
public import OptimizationDynamics.Dynamics.MinimizingMovement.EVI
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.TimeMesh
import OptimizationDynamics.Sequences.ImplicitEuler

/-!
# Convergence of convex minimizing movements on fine meshes

At zero curvature the discrete EVI compares two time meshes directly and
propagates a bound on the descending slope. This gives a continuum limit in
the metric, without a compactness assumption on energy sublevels.
-/

public section

open Set Filter Function Topology MeasureTheory

namespace OptimizationDynamics

variable {Z : Type*} [MetricSpace Z] {S : Set Z} {G : AnchoredGeodesicSpace Z}
  {φ : Z → ℝ} {τ k M : ℝ} {x y : Z}

private theorem IsMinimizingMovementStep.sub_energy_le_slope
    (h : IsMinimizingMovementStep φ S τ x y)
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hτ : 0 < τ) {z : Z} (hz : z ∈ S) :
    φ y - φ z ≤ dist y x / τ * dist y z := by
  have hE := h.discrete_evi hd hS hφ hτ hz
  simp only [zero_div, zero_mul, add_zero] at hE
  have htri := (sq_le_sq₀ dist_nonneg (by positivity)).mpr (dist_triangle x y z)
  rw [dist_comm x y] at htri
  apply (le_of_mul_le_mul_right _ (show 0 < 2 * τ by positivity))
  have hI : (dist y z ^ 2 - dist x z ^ 2) + (2 * τ) * φ y ≤
      (2 * τ) * φ z - dist y x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * τ by positivity)
    rw [mul_add, mul_sub, mul_comm (2 * τ) (_ / (2 * τ)), div_mul_cancel₀ _ (by positivity),
      mul_comm (2 * τ) (_ / (2 * τ)), div_mul_cancel₀ _ (by positivity)] at hh
    exact hh
  rw [show (dist y x / τ * dist y z) * (2 * τ) = 2 * dist y x * dist y z by
    field_simp [hτ.ne']]
  nlinarith only [hI, htri]

private theorem IsMinimizingMovementStep.dist_le_of_slope
    (h : IsMinimizingMovementStep φ S τ x y)
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hτ : 0 < τ)
    (hM : 0 ≤ M) (hx : x ∈ S) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) :
    dist y x ≤ τ * M := by
  have hh := h.discrete_evi hd hS hφ hτ hx
  simp only [dist_self, zero_pow two_ne_zero, sub_zero, zero_div, zero_mul, add_zero] at hh
  have hE := hs y h.1
  rw [dist_comm x y] at hE
  have heq : dist y x / τ * dist y x = 2 * (dist y x ^ 2 / (2 * τ)) := by
    field_simp [hτ.ne']
  have hR : dist y x / τ * dist y x ≤ M * dist y x := by
    rw [heq]
    linarith only [hh, hE]
  rcases dist_nonneg (x := y) (y := x) |>.eq_or_lt with hz | hz
  · rw [← hz]; positivity
  · exact (div_le_iff₀ hτ).mp (le_of_mul_le_mul_right hR hz) |>.trans_eq (mul_comm M τ)

variable {J K : Z → Z}

private theorem minimizingMovement_iterate_mem
    (hJ : ∀ z, IsMinimizingMovementStep φ S τ z (J z)) (hx : x ∈ S) (i : ℕ) :
    J^[i] x ∈ S := by
  cases i with
  | zero => exact hx
  | succ i =>
    rw [iterate_succ_apply']
    exact (hJ _).1

private theorem minimizingMovement_iterate_energy_sub_le
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hτ : 0 < τ)
    (hJ : ∀ z, IsMinimizingMovementStep φ S τ z (J z)) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) (i : ℕ) :
    ∀ z ∈ S, φ (J^[i] x) - φ z ≤ M * dist (J^[i] x) z := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    intro z hz
    rw [iterate_succ_apply']
    apply ((hJ _).sub_energy_le_slope hd hS hφ hτ hz).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    exact (div_le_iff₀ hτ).mpr (((hJ _).dist_le_of_slope hd hS hφ hτ hM
      (minimizingMovement_iterate_mem hJ hx i) ih).trans_eq (mul_comm τ M))

private theorem dist_iterate_minimizingMovement_le
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hτ : 0 < τ)
    (hJ : ∀ z, IsMinimizingMovementStep φ S τ z (J z)) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) (n : ℕ) :
    dist (J^[n] x) x ≤ (n : ℝ) * τ * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    have hstep := (hJ _).dist_le_of_slope hd hS hφ hτ hM (minimizingMovement_iterate_mem hJ hx n)
      (minimizingMovement_iterate_energy_sub_le hd hS hφ hτ hJ hx hM hs n)
    linarith only [dist_triangle (J (J^[n] x)) (J^[n] x) x, hstep, ih]

/-- Metric comparison of two exact minimizing-movement meshes for a convex
energy with a finite descending slope at the common start. The discrete EVI
of [ambrosio2008] makes the energy terms cancel across the two meshes. -/
@[main_result, cite ambrosio2008 "Convergence of the time-discrete variational scheme"
  (relation := specializes)]
theorem minimizingMovement_meshComparison
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hτ : 0 < τ) (hk : 0 < k)
    (hJ : ∀ z, IsMinimizingMovementStep φ S τ z (J z))
    (hK : ∀ z, IsMinimizingMovementStep φ S k z (K z)) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) (i j : ℕ) :
    dist (J^[i] x) (K^[j] x) ^ 2 ≤ M ^ 2 *
      (((i : ℝ) * τ - (j : ℝ) * k) ^ 2 + (i : ℝ) * τ ^ 2 + (j : ℝ) * k ^ 2) := by
  have hb {s : ℝ} {P : Z → Z} (ht : 0 < s) (hP : ∀ z, IsMinimizingMovementStep φ S s z (P z))
      (n : ℕ) : dist (P^[n] x) x ^ 2 ≤ M ^ 2 * ((n : ℝ) * s) ^ 2 := by
    have h := (sq_le_sq₀ dist_nonneg (by positivity)).mpr
      (dist_iterate_minimizingMovement_le hd hS hφ ht hP hx hM hs n)
    convert h using 1
    ring
  refine le_sq_elapsedTime_add_meshError (sq_nonneg M) hτ hk
    (D := fun i j ↦ dist (J^[i] x) (K^[j] x) ^ 2)
    (fun i ↦ hb hτ hJ i) (fun j ↦ by simpa only [iterate_zero_apply, dist_comm x] using hb hk hK j)
    (fun i j ↦ ?_) i j
  simp only [iterate_succ_apply']
  let a := J^[i] x
  let b := K^[j] x
  have h₁ := (hJ a).discrete_evi hd hS hφ hτ (hK b).1
  have h₂ := (hK b).discrete_evi hd hS hφ hk (hJ a).1
  have hd₁ : dist (J a) (K b) ^ 2 - dist a (K b) ^ 2 ≤ 2 * τ * (φ (K b) - φ (J a)) := by
    simp only [zero_div, zero_mul, add_zero] at h₁
    have hh : (dist (J a) (K b) ^ 2 - dist a (K b) ^ 2) / (2 * τ) ≤ φ (K b) - φ (J a) := by
      linarith only [h₁, div_nonneg (sq_nonneg (dist (J a) a)) (show 0 ≤ 2 * τ by positivity)]
    exact ((div_le_iff₀ (by positivity)).mp hh).trans_eq (mul_comm _ _)
  have hd₂ : dist (K b) (J a) ^ 2 - dist b (J a) ^ 2 ≤ 2 * k * (φ (J a) - φ (K b)) := by
    simp only [zero_div, zero_mul, add_zero] at h₂
    have hh : (dist (K b) (J a) ^ 2 - dist b (J a) ^ 2) / (2 * k) ≤ φ (J a) - φ (K b) := by
      linarith only [h₂, div_nonneg (sq_nonneg (dist (K b) b)) (show 0 ≤ 2 * k by positivity)]
    exact ((div_le_iff₀ (by positivity)).mp hh).trans_eq (mul_comm _ _)
  rw [dist_comm (K b), dist_comm b] at hd₂
  change (τ + k) * dist (J a) (K b) ^ 2 ≤ k * dist a (K b) ^ 2 + τ * dist (J a) b ^ 2
  nlinarith only [mul_le_mul_of_nonneg_left hd₁ hk.le, mul_le_mul_of_nonneg_left hd₂ hτ.le]

/-- Constant-step minimizing movements converge in the metric at a fixed
physical time as the mesh tends to zero. This convex case of the
time-discrete construction in [ambrosio2008] assumes a finite descending slope
at the feasible initial point. -/
@[main_result, cite ambrosio2008 "Continuum limit of the time-discrete variational scheme"
  (relation := specializes)]
theorem minimizingMovement_convergence [CompleteSpace Z]
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) {t : ℝ} (ht : 0 < t)
    {step : ℕ → Z → Z}
    (hstep : ∀ (n : ℕ) z, IsMinimizingMovementStep φ S (t / ((n : ℝ) + 1)) z (step n z)) :
    ∃ p ∈ S, Tendsto (fun n ↦ (step n)^[n + 1] x) atTop (𝓝 p) := by
  let d (n : ℕ) := t / ((n : ℝ) + 1)
  have hdpos (n : ℕ) : 0 < d n := div_pos ht (by positivity)
  have hdtime (n : ℕ) : ((n : ℝ) + 1) * d n = t := by
    dsimp [d]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
  have hdsq (n : ℕ) : ((n : ℝ) + 1) * d n ^ 2 = t * d n := by
    rw [pow_two, ← mul_assoc, hdtime]
  have hsmall : Tendsto (fun n ↦ M ^ 2 * t * d n) atTop (𝓝 0) := by
    have he (n : ℕ) : d n = t * (1 / ((n : ℝ) + 1)) := by simp [d, div_eq_mul_inv]
    simp only [he]
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t).const_mul (M ^ 2 * t)
  have hC : CauchySeq (fun n ↦ (step n)^[n + 1] x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have he : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds he))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [← sq_lt_sq₀ dist_nonneg hε.le]
    have hh := minimizingMovement_meshComparison hd hS hφ (hdpos i) (hdpos j)
      (hstep i) (hstep j) hx hM hs (i + 1) (j + 1)
    simp only [Nat.cast_add, Nat.cast_one, hdtime, hdsq, sub_self, zero_pow two_ne_zero,
      zero_add] at hh
    exact hh.trans_lt (by linarith only [hN i hi, hN j hj])
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨p, hclosed.mem_of_tendsto hp (Eventually.of_forall fun n ↦ ?_), hp⟩
  rw [iterate_succ_apply']
  exact (hstep n _).1

/-- The limit curve of exact minimizing movements with a supplied step map.
Its convergence and EVI properties are asserted at feasible initial states
with finite descending slope. -/
noncomputable def minimizingMovementLimit (step : ℝ → Z → Z) (x : Z) (t : ℝ) : Z :=
  letI : Nonempty Z := ⟨x⟩
  if 0 < t then limUnder atTop (fun n : ℕ ↦ (step (uniformTimeStep t n))^[n + 1] x) else x

@[simp]
theorem minimizingMovementLimit_zero (step : ℝ → Z → Z) (x : Z) :
    minimizingMovementLimit step x 0 = x := by simp [minimizingMovementLimit]

variable [CompleteSpace Z] {step : ℝ → Z → Z}

private theorem tendsto_minimizingMovementLimit
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S) (hM : 0 ≤ M)
    (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (step (uniformTimeStep t n))^[n + 1] x)
      atTop (𝓝 (minimizingMovementLimit step x t)) := by
  rw [minimizingMovementLimit, ite_eq_left ht]
  apply tendsto_nhds_limUnder
  obtain ⟨p, _, hp⟩ := minimizingMovement_convergence hd hS hclosed hφ hx hM hs ht
    (step := fun n ↦ step (uniformTimeStep t n))
    (fun n z ↦ by
      simpa only [uniformTimeStep] using hstep (uniformTimeStep t n) (uniformTimeStep_pos ht n) z)
  exact ⟨p, hp⟩

private theorem dist_iterate_minimizingMovementLimit_sq_le
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S) (hM : 0 ≤ M)
    (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z))
    (hτ : 0 < τ) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dist ((step τ)^[i] x) (minimizingMovementLimit step x t) ^ 2 ≤
      M ^ 2 * ((((i : ℝ) * τ - t) ^ 2) + (i : ℝ) * τ ^ 2) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [minimizingMovementLimit_zero, sub_zero]
    have hb := dist_iterate_minimizingMovement_le hd hS hφ hτ (hstep τ hτ) hx hM hs i
    have hc := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hb
    have hn : 0 ≤ M ^ 2 * ((i : ℝ) * τ ^ 2) := by positivity
    nlinarith only [hc, hn]
  · have hc := tendsto_minimizingMovementLimit hd hS hclosed hφ hx hM hs hstep ht
    have hlim := ((tendsto_const_nhds (x := (step τ)^[i] x)).dist hc).pow 2
    let C := ((i : ℝ) * τ - t) ^ 2 + (i : ℝ) * τ ^ 2
    have hR : Tendsto (fun n ↦ M ^ 2 * (C + t * uniformTimeStep t n)) atTop
        (𝓝 (M ^ 2 * C)) := by
      simpa only [mul_zero, add_zero] using ((tendsto_uniformTimeStep t).const_mul t
        |>.const_add C |>.const_mul (M ^ 2))
    apply le_of_tendsto_of_tendsto' hlim hR
    intro n
    have hb := minimizingMovement_meshComparison hd hS hφ hτ (uniformTimeStep_pos ht n)
      (hstep τ hτ) (hstep _ (uniformTimeStep_pos ht n)) hx hM hs i (n + 1)
    have h := mul_uniformTimeStep t n
    have he : ((n : ℝ) + 1) * uniformTimeStep t n ^ 2 = t * uniformTimeStep t n := by
      rw [pow_two, ← mul_assoc, h]
    simpa only [C, Nat.cast_add, Nat.cast_one, h, he] using hb

private theorem lipschitzOnWith_minimizingMovementLimit
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hφ : G.StrongGeodesicConvexOn S 0 φ) (hx : x ∈ S) (hM : 0 ≤ M)
    (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z)) :
    LipschitzOnWith ⟨M, hM⟩ (minimizingMovementLimit step x) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht r hr
  change dist (minimizingMovementLimit step x t) (minimizingMovementLimit step x r) ≤ M * dist t r
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.dist_eq, sq_abs]
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
  · have h := dist_iterate_minimizingMovementLimit_sq_le hd hS hclosed hφ hx hM hs hstep
      one_pos 0 hr
    simpa only [minimizingMovementLimit_zero, iterate_zero_apply, Nat.cast_zero, zero_mul,
      zero_sub, add_zero] using h
  · have hlim := ((tendsto_minimizingMovementLimit hd hS hclosed hφ hx hM hs hstep ht').dist
      (tendsto_const_nhds (x := minimizingMovementLimit step x r))).pow 2
    have hR : Tendsto (fun n ↦ M ^ 2 * ((t - r) ^ 2 + t * uniformTimeStep t n)) atTop
        (𝓝 (M ^ 2 * (t - r) ^ 2)) := by
      simpa only [mul_zero, add_zero] using ((tendsto_uniformTimeStep t).const_mul t
        |>.const_add ((t - r) ^ 2) |>.const_mul (M ^ 2))
    apply le_of_tendsto_of_tendsto' hlim hR
    intro n
    have hh := dist_iterate_minimizingMovementLimit_sq_le hd hS hclosed hφ hx hM hs hstep
      (uniformTimeStep_pos ht' n) (n + 1) hr
    have he : ((n : ℝ) + 1) * uniformTimeStep t n ^ 2 = t * uniformTimeStep t n := by
      rw [pow_two, ← mul_assoc, mul_uniformTimeStep]
    simpa only [Nat.cast_add, Nat.cast_one, mul_uniformTimeStep, he] using hh

/-- Exact minimizing movements produce the integrated metric EVI of
[ambrosio2008] for a nonnegatively curved energy and an initial state of
finite descending slope. Closed epigraph suffices for energy convergence:
the descending-slope bound is propagated at every mesh point. -/
@[main_result, cite ambrosio2008 "Convergence of the minimizing-movement scheme to an EVI flow"
  (relation := specializes)]
theorem minimizingMovement_limit_isEVI
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hepi : IsClosed {p : Z × ℝ | p.1 ∈ S ∧ φ p.1 ≤ p.2}) {κ : ℝ} (hκ : 0 ≤ κ)
    (hφ : G.StrongGeodesicConvexOn S κ φ) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z)
    (hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ S τ z (step τ z)) :
    IsMetricEVI φ S κ (minimizingMovementLimit step x) := by
  let U := minimizingMovementLimit step x
  have hφ₀ : G.StrongGeodesicConvexOn S 0 φ := by
    intro b y hy z hz r hr hr'
    have hnon : 0 ≤ κ / 2 * r * (1 - r) * G.dsq y z := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) (sub_nonneg.mpr hr'))
        (G.dsq_nonneg y z)
    simpa only [zero_div, zero_mul, sub_zero] using
      (hφ b hy hz r hr hr').trans (sub_le_self _ hnon)
  have hu0 : U 0 = x := minimizingMovementLimit_zero _ _
  have hlu := lipschitzOnWith_minimizingMovementLimit hd hS hclosed hφ₀ hx hM hs hstep
  have hdist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : dist (U a) (U b) ≤ M * dist a b :=
    hlu.dist_le_mul a ha b hb
  have hcont : ContinuousOn U (Ici 0) := hlu.continuousOn
  have hlim {t : ℝ} (ht : 0 < t) :
      Tendsto (fun n : ℕ ↦ (step (uniformTimeStep t n))^[n + 1] x) atTop (𝓝 (U t)) :=
    tendsto_minimizingMovementLimit hd hS hclosed hφ₀ hx hM hs hstep ht
  have hmem {t : ℝ} (ht : 0 ≤ t) : U t ∈ S := by
    rcases ht.eq_or_lt with rfl | ht
    · rwa [hu0]
    · exact hclosed.mem_of_tendsto (hlim ht) (Eventually.of_forall fun n ↦
        minimizingMovement_iterate_mem (hstep _ (uniformTimeStep_pos ht n)) hx _)
  have hsl {t : ℝ} (ht : 0 ≤ t) {z : Z} (hz : z ∈ S) :
      φ (U t) - φ z ≤ M * dist (U t) z := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hu0]
      exact hs z hz
    · let q (n : ℕ) := (step (uniformTimeStep t n))^[n + 1] x
      have hq (n : ℕ) (u : Z) (hu : u ∈ S) : φ (q n) - φ u ≤ M * dist (q n) u :=
        minimizingMovement_iterate_energy_sub_le hd hS hφ₀ (uniformTimeStep_pos ht n)
          (hstep _ (uniformTimeStep_pos ht n)) hx hM hs _ u hu
      have hlim' : Tendsto q atTop (𝓝 (U t)) := hlim ht
      have hqS (n : ℕ) : q n ∈ S :=
        minimizingMovement_iterate_mem (hstep _ (uniformTimeStep_pos ht n)) hx _
      have hLS := (lowerSemicontinuousOn_iff_isClosed_epigraph hclosed).mpr hepi
      have hφlim : Tendsto (fun n ↦ φ (q n)) atTop (𝓝 (φ (U t))) := by
        apply tendsto_order.mpr
        constructor
        · intro a ha
          have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hlim' (Eventually.of_forall hqS)
          exact hwithin.eventually ((hLS _ (hmem ht.le)) a ha)
        · intro a ha
          have hh := ((hlim'.dist (tendsto_const_nhds (x := U t))).const_mul M).const_add (φ (U t))
          simp only [dist_self, mul_zero, add_zero] at hh
          filter_upwards [hh.eventually (gt_mem_nhds ha)] with n hn
          linarith only [hn, hq n (U t) (hmem ht.le)]
      exact le_of_tendsto_of_tendsto' (hφlim.sub_const (φ z))
        ((hlim'.dist (tendsto_const_nhds (x := z))).const_mul M) (fun n ↦ hq n z hz)
  have hφlip : LipschitzOnWith ⟨M ^ 2, sq_nonneg M⟩ (fun t ↦ φ (U t)) (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    change dist (φ (U a)) (φ (U b)) ≤ M ^ 2 * dist a b
    rw [Real.dist_eq, abs_le]
    have h := mul_le_mul_of_nonneg_left (hdist ha hb) hM
    have h₁ := hsl ha (hmem hb)
    have h₂ := hsl hb (hmem ha)
    rw [dist_comm (U b) (U a)] at h₂
    exact ⟨by nlinarith only [h, h₂], by nlinarith only [h, h₁]⟩
  refine ⟨hcont, hφlip.continuousOn, fun _ ht ↦ hmem ht, ?_⟩
  intro a b ha hab z hz
  rcases (ha.trans hab).eq_or_lt with rfl | hb
  · have ea : a = 0 := le_antisymm hab ha
    subst a
    simp
  let h := uniformTimeStep b
  let t (n j : ℕ) := (j : ℝ) * h n
  let q (n j : ℕ) := (step (h n))^[j] x
  let V (n j : ℕ) := dist (q n j) z ^ 2 / 2
  let g (s : ℝ) := φ z - φ (U s) - κ / 2 * dist (U s) z ^ 2
  let R := M * b + dist x z
  let D (n : ℕ) := M * (Real.sqrt (b * h n) + h n)
  have hpos (n : ℕ) : 0 < h n := uniformTimeStep_pos hb n
  have htend (n : ℕ) : t n (n + 1) = b := by
    simp only [t, h, Nat.cast_add, Nat.cast_one, mul_uniformTimeStep]
  have htime (n j : ℕ) (hj : j ≤ n + 1) : t n j ∈ Icc 0 b :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (hpos _).le, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) (hpos n).le).trans_eq (htend n)⟩
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have ht := tendsto_uniformTimeStep b
    simpa only [D, h, mul_zero, Real.sqrt_zero, zero_add] using
      (((ht.const_mul b).sqrt).add ht).const_mul M
  have hq (n j : ℕ) : q n j ∈ S := minimizingMovement_iterate_mem (hstep _ (hpos n)) hx _
  have hdistq (n j : ℕ) (hj : j ≤ n + 1) :
      dist (q n j) (U (t n j)) ≤ M * Real.sqrt (b * h n) := by
    have hh := dist_iterate_minimizingMovementLimit_sq_le hd hS hclosed hφ₀ hx hM hs hstep
      (hpos n) j (htime n j hj).1
    change dist (q n j) (U (t n j)) ^ 2 ≤
      M ^ 2 * ((t n j - t n j) ^ 2 + (j : ℝ) * h n ^ 2) at hh
    simp only [sub_self, zero_pow two_ne_zero, zero_add] at hh
    rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (mul_nonneg hb.le (hpos n).le)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (htime n j hj).2 (hpos n).le)
      (sq_nonneg _))
  have hg : ContinuousOn g (Ici 0) := by
    have hc : ContinuousOn (fun s ↦ dist (U s) z) (Ici 0) :=
      fun s hs ↦ Filter.Tendsto.dist (hcont s hs) continuousWithinAt_const
    exact (continuousOn_const.sub hφlip.continuousOn).sub (continuousOn_const.mul (hc.pow 2))
  have hA : Tendsto (fun n ↦ q n ⌊a / h n⌋₊) atTop (𝓝 (U a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hDlim
    let j := ⌊a / h n⌋₊
    have hj := floor_div_uniformTimeStep_le hb hab n
    have htj : t n j ≤ a := cast_floor_div_mul_le (hpos n) ha
    have hlag : dist (t n j) a ≤ h n := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htj), neg_sub]
      exact (sub_cast_floor_div_mul_lt (t := a) (hpos n)).le
    exact (dist_triangle _ (U (t n j)) _).trans
      (by dsimp only [D]; linarith only [hdistq n j hj, hdist (htime n j hj).1 ha,
        mul_le_mul_of_nonneg_left hlag hM])
  have hB : Tendsto (fun n ↦ q n (n + 1)) atTop (𝓝 (U b)) := hlim hb
  have hRdis (s : ℝ) (hs : s ∈ Icc 0 b) : dist (U s) z ≤ R := by
    have hh := hdist hs.1 le_rfl
    rw [hu0, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hh
    exact (dist_triangle _ x _).trans
      (by dsimp only [R]; linarith only [hh, mul_le_mul_of_nonneg_left hs.2 hM])
  have hRq (n j : ℕ) (hj : j ≤ n + 1) : dist (q n j) z ≤ R := by
    have hh := dist_iterate_minimizingMovement_le hd hS hφ₀ (hpos n) (hstep _ (hpos n))
      hx hM hs j
    exact (dist_triangle _ x _).trans
      (by dsimp only [R]; linarith only [hh, mul_le_mul_of_nonneg_right (htime n j hj).2 hM])
  let err (n : ℕ) := (M + κ * R) * D n
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero] using hDlim.const_mul (M + κ * R)
  have hcell (n j : ℕ) (hj : j < n + 1) :
      V n (j + 1) - V n j ≤ (∫ s in t n j..t n (j + 1), g s) + h n * err n := by
    have hj' : j + 1 ≤ n + 1 := Nat.succ_le_of_lt hj
    have ht : t n (j + 1) = t n j + h n := by
      dsimp only [t]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hle : t n j ≤ t n (j + 1) := by rw [ht]; exact le_add_of_nonneg_right (hpos n).le
    have hupdate : IsMinimizingMovementStep φ S (h n) (q n j) (q n (j + 1)) := by
      simp only [q, iterate_succ_apply']
      exact hstep _ (hpos n) _
    have hd' := hupdate.discrete_evi hd hS hφ (hpos n) hz
    have hden : 0 < 2 * h n := mul_pos (by norm_num) (hpos n)
    have hcost : 0 ≤ dist (q n (j + 1)) (q n j) ^ 2 / (2 * h n) :=
      div_nonneg (sq_nonneg _) hden.le
    let c := φ z - φ (q n (j + 1)) - κ / 2 * dist (q n (j + 1)) z ^ 2
    have hgap : (dist (q n (j + 1)) z ^ 2 - dist (q n j) z ^ 2) / (2 * h n) ≤ c := by
      dsimp only [c]
      linarith only [hd', hcost]
    have hV : V n (j + 1) - V n j ≤ h n * c := by
      have hh := (div_le_iff₀ hden).mp hgap
      dsimp only [V]
      linarith only [hh]
    have hcompar (s : ℝ) (hsc : s ∈ Icc (t n j) (t n (j + 1))) : c ≤ g s + err n := by
      have hs' : s ∈ Icc 0 b := ⟨(htime n j hj.le).1.trans hsc.1, hsc.2.trans (htime n _ hj').2⟩
      have hlag : dist s (t n (j + 1)) ≤ h n := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsc.2), neg_sub, ht]
        linarith only [hsc.1]
      have hnear : dist (U s) (q n (j + 1)) ≤ D n := by
        have hh := hdistq n (j + 1) hj'
        rw [dist_comm] at hh
        exact (dist_triangle _ (U (t n (j + 1))) _).trans (by
          dsimp only [D]
          linarith only [hh, hdist hs'.1 (htime n _ hj').1, mul_le_mul_of_nonneg_left hlag hM])
      have hφ' := (hsl hs'.1 (hq n (j + 1))).trans (mul_le_mul_of_nonneg_left hnear hM)
      have hdif : dist (U s) z - dist (q n (j + 1)) z ≤ D n :=
        (sub_le_iff_le_add.mpr (by
          simpa only [add_comm] using dist_triangle (U s) (q n (j + 1)) z)).trans hnear
      have hDpos : 0 ≤ D n := dist_nonneg.trans hnear
      have hdif' :
          dist (U s) z ^ 2 - dist (q n (j + 1)) z ^ 2 ≤ D n * (2 * R) := by
        have hmul := mul_le_mul_of_nonneg_right hdif
          (add_nonneg (dist_nonneg (x := U s) (y := z)) (dist_nonneg (x := q n (j + 1)) (y := z)))
        have hsum : dist (U s) z + dist (q n (j + 1)) z ≤ 2 * R := by
          linarith only [hRdis s hs', hRq n (j + 1) hj']
        nlinarith only [hmul, mul_le_mul_of_nonneg_left hsum hDpos]
      dsimp only [c, g, err]
      nlinarith only [hφ', mul_le_mul_of_nonneg_left hdif' (show 0 ≤ κ / 2 by positivity)]
    have hint : IntervalIntegrable g volume (t n j) (t n (j + 1)) :=
      (hg.mono (fun _ hs ↦ (htime n j hj.le).1.trans hs.1)).intervalIntegrable_of_Icc hle
    have hc := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hint.add (intervalIntegrable_const (c := err n))) hcompar
    rw [intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, ht, add_sub_cancel_left,
      smul_eq_mul, smul_eq_mul] at hc
    exact hV.trans (by rwa [ht])
  have hvA := ((hA.dist (tendsto_const_nhds (x := z))).pow 2).div_const 2
  have hvB := ((hB.dist (tendsto_const_nhds (x := z))).pow 2).div_const 2
  have hh := sub_le_intervalIntegral_of_mesh ha hab hb
    (hg.mono (fun _ hs ↦ hs.1)) (V := V) (e := err) hvA hvB hErr
    (fun n j hj ↦ by simpa only [t, h, Nat.cast_add, Nat.cast_one] using hcell n j hj)
  simpa only [g, ← sub_div, zero_div, zero_mul, sub_zero] using hh

/-- A convex energy with nonnegative geodesic curvature has a minimizing
movement satisfying the integrated EVI from each feasible initial state of
finite descending slope. The compatible anchored geometry and closed
epigraph supply the proximal minimizers in [ambrosio2008]. -/
@[main_result, cite ambrosio2008 "Existence by minimizing movements"
  (relation := specializes)]
theorem exists_isMetricEVI_of_minimizingMovement
    (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S) (hclosed : IsClosed S)
    (hepi : IsClosed {p : Z × ℝ | p.1 ∈ S ∧ φ p.1 ≤ p.2})
    (hlower : BddBelow (φ '' S)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hφ : G.StrongGeodesicConvexOn S κ φ) (hx : x ∈ S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, φ x - φ z ≤ M * dist x z) :
    ∃ U : ℝ → Z, U 0 = x ∧ IsMetricEVI φ S κ U := by
  classical
  have hJ (τ : ℝ) (hτ : 0 < τ) (z : Z) :
      ∃ y, IsMinimizingMovementStep φ S τ z y :=
    (existsUnique_minimizingMovementStep hd hS ⟨x, hx⟩ hclosed hepi hlower hφ hτ
      (by positivity) z).exists
  let step (τ : ℝ) (z : Z) := if hτ : 0 < τ then Classical.choose (hJ τ hτ z) else z
  have hstep (τ : ℝ) (hτ : 0 < τ) (z : Z) : IsMinimizingMovementStep φ S τ z (step τ z) := by
    simpa only [step, dite_eq_left hτ] using Classical.choose_spec (hJ τ hτ z)
  exact ⟨minimizingMovementLimit step x, minimizingMovementLimit_zero _ _,
    minimizingMovement_limit_isEVI hd hS hclosed hepi hκ hφ hx hM hs hstep⟩

@[deprecated (since := "2026-12-13")]
alias exists_tendsto_iterate_minimizingMovement :=
  minimizingMovement_convergence

@[deprecated (since := "2026-12-13")]
alias isMetricEVI_minimizingMovementLimit := minimizingMovement_limit_isEVI

@[deprecated (since := "2026-12-13")]
alias dist_iterate_minimizingMovement_sq_le :=
  OptimizationDynamics.minimizingMovement_meshComparison

end OptimizationDynamics
