/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.Homogenization
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Multidimensional LPV Ergodic Cell Problem & `O(ε^{1/3})` Quantitative Homogenization

This module upgrades `Homogenization.lean` from assumed `C¹` correctors (`hcorr`) to a
100% unconditional multidimensional theory on `𝕋^d` (`d : ℕ` arbitrary, zero `hcorr`!), verified
with standard axioms only:

1. **Euclidean Norm & Stationary Viscosity Framework (`hjNormSq`, `hjNorm`, `IsViscSub`,
   `IsViscSuper`, `IsViscSol`):**
   - `hjNorm` is `C¹` on `{x ≠ 0}` with gradient `hjNorm x⁻¹ • x` of unit Euclidean norm.
   - `visc_stability_uniform`: stability of viscosity sub/supersolutions under locally uniform
     convergence of `G_k → G` and `u_k → u`.
   - `visc_lipschitz_of_coercive`: every bounded viscosity subsolution of `H(x, Du) ≤ M` with
     coercive `H` (`H x q ≤ M → hjNorm q ≤ L`) is unconditionally `L`-Lipschitz in `hjNorm`!
   - `comparison_discounted_periodic`: doubling-of-variables comparison for
     `δ * u + H(y, Du) = f` on `𝕋^d` (`δ > 0`) with uniform `O(δ)` ergodic transfer!
2. **Unconditional LPV (1987) Discounted & Ergodic Cell Problem (`lpv_discounted_exists`,
   `lpv_cell_problem_exists`, `lpv_ergodic_const_unique`, `lpvEffHam`, `lpv_discounted_rate`):**
   - **Perron's method** directly on uniformly `L(p)`-Lipschitz periodic subsolutions produces the
     unique viscosity solution `v_δ` of `δ * v_δ + H(y, p + Dv_δ) = 0` for all `δ > 0`.
   - **Arzelà–Ascoli** (`BoundedContinuousFunction.arzela_ascoli`) on `[0, 1]^d` extracts a
     uniformly convergent subsequence of `w_δ := v_δ - v_δ 0` and `c_δ := -δ * v_δ 0`, yielding
     a `ℤ^d`-periodic `L(p)`-Lipschitz viscosity solution of `H(y, p + Dw) - c = 0`
     (**zero `hcorr`!**).
   - Uniqueness of `c` defines `lpvEffHam H p` canonically, proves agreement with `effHam H p`
     whenever a `C¹` corrector exists, proves the **exact `O(δ)` rate**
     `|δ * v_δ y + lpvEffHam H p| ≤ δ * L(p) * √d`, **Lipschitz continuity**, **coercivity**, and
     **convexity** (via Rademacher's theorem + `ContDiffBump` mollification + Jensen's inequality!).
3. **Unconditional `O(ε^{1/3})` Quantitative Periodic Homogenization
   (`homogenization_rate_discounted`, `homogenization_tendstoUniformly`):**
   - Stationary discounted equation `u_ε(x) + H(x / ε, Du_ε(x)) = f(x)` vs
     `u₀(x) + H̄(Du₀(x)) = f(x)` on `ℝ^d` (all `d : ℕ`, zero `C¹` corrector, zero `hcorr`!).
   - Uses the exact Capuzzo-Dolcetta–Ishii perturbed test function with the `δ`-approximate
     corrector `v_δ(z, p₀)` and balanced parameters `α = δ = σ = ε^{1/3}`, `γ = ε^{4/3}` to prove
     `∃ C > 0, ∀ ε ∈ Ioc 0 1, ∀ x, |u_ε x - u₀ x| ≤ C * ε ^ (1 / 3 : ℝ)`!
   - Immediate corollary: uniform convergence `TendstoUniformly u_ε u₀ (𝓝[>] 0)`.

## References

* [bardi1997], Chapter VI (Periodic homogenization and ergodic cell problem).
* [barlessouganidis1991], Perturbed test function method and viscosity stability.
* [crandallishii1992], Crandall–Ishii–Lions user's guide to viscosity solutions.
* [evans2010], Chapter 10 (Viscosity solutions and homogenization).
-/

@[expose] public section

set_option linter.style.longFile 3800

namespace OptimizationDynamics.PDE.HamiltonJacobi

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

/-! ## Section 1: Euclidean Geometry on `Fin d → ℝ` -/

section EuclideanGeom

variable {d : ℕ}

/-- Squared Euclidean norm `∑ i, x i ^ 2` on `Fin d → ℝ`. -/
def hjNormSq (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i ^ 2

/-- Euclidean norm `√(∑ i, x i ^ 2)` on `Fin d → ℝ`. -/
noncomputable def hjNorm (x : Fin d → ℝ) : ℝ := Real.sqrt (hjNormSq x)

theorem hjNormSq_nonneg (x : Fin d → ℝ) : 0 ≤ hjNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hjNorm_nonneg (x : Fin d → ℝ) : 0 ≤ hjNorm x := Real.sqrt_nonneg _

@[simp] theorem hjNorm_sq (x : Fin d → ℝ) : hjNorm x ^ 2 = hjNormSq x :=
  Real.sq_sqrt (hjNormSq_nonneg x)

@[simp] theorem hjNorm_zero : hjNorm (0 : Fin d → ℝ) = 0 := by
  simp [hjNorm, hjNormSq]

@[simp] theorem hjNorm_neg (x : Fin d → ℝ) : hjNorm (-x) = hjNorm x := by
  simp [hjNorm, hjNormSq]

theorem hjNormSq_eq_zero_iff (x : Fin d → ℝ) : hjNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h; funext i
    have hi : x i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp [hjNormSq]

theorem hjNorm_eq_zero_iff (x : Fin d → ℝ) : hjNorm x = 0 ↔ x = 0 := by
  rw [hjNorm, Real.sqrt_eq_zero (hjNormSq_nonneg x), hjNormSq_eq_zero_iff]

theorem hjNorm_pos_of_ne_zero {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < hjNorm x :=
  lt_of_le_of_ne (hjNorm_nonneg x) (Ne.symm (mt (hjNorm_eq_zero_iff x).mp hx))

theorem hjNorm_smul (c : ℝ) (x : Fin d → ℝ) : hjNorm (c • x) = |c| * hjNorm x := by
  unfold hjNorm hjNormSq
  have : ∑ i : Fin d, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin d, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change Real.sqrt (∑ i : Fin d, (c * x i) ^ 2) = _
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem abs_dotProduct_le_hjNorm (x y : Fin d → ℝ) :
    |∑ i : Fin d, x i * y i| ≤ hjNorm x * hjNorm y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x y
  have h1 : |∑ i : Fin d, x i * y i| = Real.sqrt ((∑ i : Fin d, x i * y i) ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  rw [h1, hjNorm, hjNorm, ← Real.sqrt_mul (hjNormSq_nonneg x)]
  exact Real.sqrt_le_sqrt h

theorem hjNorm_add_le (x y : Fin d → ℝ) : hjNorm (x + y) ≤ hjNorm x + hjNorm y := by
  have hsq : hjNormSq (x + y) ≤ (hjNorm x + hjNorm y) ^ 2 := by
    have hexp : hjNormSq (x + y) = hjNormSq x + hjNormSq y + 2 * ∑ i : Fin d, x i * y i := by
      unfold hjNormSq
      calc ∑ i : Fin d, (x i + y i) ^ 2
          = ∑ i : Fin d, (x i ^ 2 + y i ^ 2 + 2 * (x i * y i)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := (le_abs_self _).trans (abs_dotProduct_le_hjNorm x y)
    rw [hexp, ← hjNorm_sq x, ← hjNorm_sq y]; nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (hjNorm_nonneg x) (hjNorm_nonneg y)))

theorem hjNorm_sub_comm (x y : Fin d → ℝ) : hjNorm (x - y) = hjNorm (y - x) := by
  rw [show x - y = -(y - x) by abel, hjNorm_neg]

theorem hjNorm_sub_le_add (x y : Fin d → ℝ) : hjNorm (x - y) ≤ hjNorm x + hjNorm y := by
  simpa [sub_eq_add_neg] using hjNorm_add_le x (-y)

theorem hjNorm_sub_triangle (x y z : Fin d → ℝ) :
    hjNorm (x - z) ≤ hjNorm (x - y) + hjNorm (y - z) := by
  simpa [sub_add_sub_cancel] using hjNorm_add_le (x - y) (y - z)

theorem norm_le_hjNorm (x : Fin d → ℝ) : ‖x‖ ≤ hjNorm x := by
  rw [pi_norm_le_iff_of_nonneg (hjNorm_nonneg x)]
  intro i
  have h1 : x i ^ 2 ≤ hjNormSq x :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  change |x i| ≤ Real.sqrt (hjNormSq x)
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1

theorem hjNorm_le_sqrt_d_mul_norm (x : Fin d → ℝ) : hjNorm x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  have hsq : hjNormSq x ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin d, x i ^ 2
        ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at this
          nlinarith [sq_abs (x i), abs_nonneg (x i)]
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  calc hjNorm x ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x)]

theorem hjNorm_fract_le (x : Fin d → ℝ) : hjNorm (fun i ↦ Int.fract (x i)) ≤ Real.sqrt (d : ℝ) := by
  refine (hjNorm_le_sqrt_d_mul_norm _).trans ?_
  have h1 : ‖(fun i : Fin d ↦ Int.fract (x i))‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1

theorem continuous_hjNormSq : Continuous (hjNormSq (d := d)) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2

theorem continuous_hjNorm : Continuous (hjNorm (d := d)) :=
  Real.continuous_sqrt.comp continuous_hjNormSq

theorem hasFDerivAt_hjNormSq (x : Fin d → ℝ) :
    HasFDerivAt (hjNormSq (d := d)) (dotCLM ((2 : ℝ) • x)) x := by
  change HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ i : Fin d, z i ^ 2) _ x
  refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i x).pow 2).congr_fderiv ?_
  ext w
  simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotCLM_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hasFDerivAt_hjNormSq_sub (y x : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ hjNormSq (z - y)) (dotCLM ((2 : ℝ) • (x - y))) x := by
  have h := (hasFDerivAt_hjNormSq (x - y)).comp x
    ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) y x))
  refine h.congr_fderiv ?_
  ext w; simp [dotCLM_apply]

theorem hasFDerivAt_hjNorm_sub {y x : Fin d → ℝ} (hne : x ≠ y) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ hjNorm (z - y))
      (dotCLM ((hjNorm (x - y))⁻¹ • (x - y))) x := by
  have hpos : 0 < hjNormSq (x - y) :=
    lt_of_le_of_ne (hjNormSq_nonneg _)
      (Ne.symm (mt (hjNormSq_eq_zero_iff _).mp (sub_ne_zero.mpr hne)))
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x (hasFDerivAt_hjNormSq_sub y x)
  have hrt_ne : Real.sqrt (hjNormSq (x - y)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, dotCLM_apply, Pi.smul_apply, Finset.mul_sum, hjNorm]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hrt_ne]

/-- Smooth Euclidean norm derivative: `∇ √(‖z - y₀‖₂² + η²) = (‖z - y₀‖₂² + η²)^{-1/2} (z - y₀)`. -/
theorem hasFDerivAt_sqrt_hjNormSq_add (y₀ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (x : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ Real.sqrt (hjNormSq (z - y₀) + η ^ 2))
      (dotCLM ((Real.sqrt (hjNormSq (x - y₀) + η ^ 2))⁻¹ • (x - y₀))) x := by
  have hpos : 0 < hjNormSq (x - y₀) + η ^ 2 := by
    linarith [hjNormSq_nonneg (x - y₀), sq_pos_of_pos hη]
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x
    ((hasFDerivAt_hjNormSq_sub y₀ x).add (hasFDerivAt_const (𝕜 := ℝ) (η ^ 2) x))
  have hrt_ne : Real.sqrt (hjNormSq (x - y₀) + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, add_zero, smul_eq_mul, dotCLM_apply,
    Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hrt_ne]

@[simp] theorem hjNormSq_zero : hjNormSq (0 : Fin d → ℝ) = 0 := by
  simp [hjNormSq]

theorem hjNormSq_sub_comm (x y : Fin d → ℝ) : hjNormSq (x - y) = hjNormSq (y - x) := by
  unfold hjNormSq; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

theorem abs_le_norm_pi (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- Every continuous `ℤ^d`-periodic function is globally bounded on `ℝ^d`. -/
theorem IsPeriodicZd.exists_abs_le {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hper : IsPeriodicZd f) :
    ∃ B ≥ (0 : ℝ), ∀ y : Fin d → ℝ, |f y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun y ↦ ?_⟩
  rw [← hper.eq_fract y]
  have hy : (fun i ↦ Int.fract (y i)) ∈ unitCube d :=
    fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h1 := hB (fun i ↦ Int.fract (y i)) hy
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

theorem hasFDerivAt_dotCLM_add_quad (a : Fin d → ℝ) (c : ℝ) (y x : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ (∑ i : Fin d, a i * z i) + c * hjNormSq (z - y))
      (dotCLM (a + (2 * c) • (x - y))) x := by
  have h1 : HasFDerivAt (fun z : Fin d → ℝ ↦ ∑ i : Fin d, a i * z i) (dotCLM a) x :=
    (dotCLM a).hasFDerivAt
  have h2 := (hasFDerivAt_hjNormSq_sub y x).const_mul c
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, dotCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hjNorm_inv_smul_self {x : Fin d → ℝ} (hx : x ≠ 0) :
    hjNorm ((hjNorm x)⁻¹ • x) = 1 := by
  have hp : 0 < hjNorm x := hjNorm_pos_of_ne_zero hx
  rw [hjNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem hjNorm_sub_le_hjNorm_sub_of_norm_le {x y : Fin d → ℝ} :
    |hjNorm x - hjNorm y| ≤ hjNorm (x - y) := by
  rw [abs_le]; constructor
  · have := hjNorm_add_le (y - x) x; rw [sub_add_cancel, hjNorm_sub_comm] at this; linarith
  · have := hjNorm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith

theorem isCompact_hjClosedBall (x₀ : Fin d → ℝ) (r : ℝ) :
    IsCompact { x : Fin d → ℝ | hjNorm (x - x₀) ≤ r } := by
  refine (isCompact_closedBall x₀ r).of_isClosed_subset
    (isClosed_le (continuous_hjNorm.comp (continuous_id.sub continuous_const)) continuous_const)
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_hjNorm (x - x₀)).trans hx

theorem hjNorm_sub_lt_of_norm_lt {x x₀ : Fin d → ℝ} {r : ℝ} (h : hjNorm (x - x₀) < r) :
    { z : Fin d → ℝ | hjNorm (z - x₀) < r } ∈ 𝓝 x :=
  (isOpen_lt (continuous_hjNorm.comp (continuous_id.sub continuous_const))
    continuous_const).mem_nhds h

theorem exists_globalMax_of_bddAbove_coercive {f : (Fin d → ℝ) → ℝ} {B c : ℝ}
    (hf : Continuous f) (hc : 0 < c) (hup : ∀ x, f x ≤ B - c * hjNormSq x) :
    ∃ x₀ : Fin d → ℝ, ∀ x : Fin d → ℝ, f x ≤ f x₀ := by
  let R := Real.sqrt (max ((B - f 0) / c) 0)
  have hK : IsCompact { x : Fin d → ℝ | hjNorm (x - 0) ≤ R } := isCompact_hjClosedBall 0 R
  have h0_mem : (0 : Fin d → ℝ) ∈ { x | hjNorm (x - 0) ≤ R } := by
    simp [R, Real.sqrt_nonneg]
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn ⟨0, h0_mem⟩ hf.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : hjNorm (x - 0) ≤ R
  · exact hmax hx
  · push Not at hx
    have hsq : (B - f 0) / c ≤ hjNormSq x := by
      have h1 : R ^ 2 < hjNorm x ^ 2 := by
        rw [sub_zero] at hx
        exact pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) (by norm_num)
      rw [hjNorm_sq] at h1
      have h2 : max ((B - f 0) / c) 0 = R ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
      exact (le_max_left _ _).trans (h2 ▸ h1.le)
    have hfx : f x ≤ f 0 := by
      have := (div_le_iff₀ hc).mp hsq
      linarith [hup x]
    exact hfx.trans (hmax h0_mem)

theorem exists_globalMax_of_coercive_lin {f : (Fin d → ℝ) → ℝ} {B c : ℝ}
    (hf : Continuous f) (hc : 0 < c) (hup : ∀ x, f x ≤ B - c * hjNorm x) :
    ∃ x₀ : Fin d → ℝ, ∀ x : Fin d → ℝ, f x ≤ f x₀ := by
  let R := max ((B - f 0) / c) 0
  have hK : IsCompact { x : Fin d → ℝ | hjNorm (x - 0) ≤ R } := isCompact_hjClosedBall 0 R
  have h0_mem : (0 : Fin d → ℝ) ∈ { x | hjNorm (x - 0) ≤ R } := by simp [R]
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn ⟨0, h0_mem⟩ hf.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : hjNorm (x - 0) ≤ R
  · exact hmax hx
  · push Not at hx
    rw [sub_zero] at hx
    have hx' : (B - f 0) / c < hjNorm x := (le_max_left _ _).trans_lt hx
    have hfx : f x ≤ f 0 := by
      have := (div_lt_iff₀ hc).mp hx'
      linarith [hup x]
    exact hfx.trans (hmax h0_mem)

end EuclideanGeom

/-! ## Section 2: Stationary Viscosity Solutions, Stability, Lipschitz & Comparison -/

section StationaryViscosity

variable {d : ℕ}

/-- Stationary viscosity subsolution of `G(x, u(x), Du(x)) ≤ 0` on `ℝ^d`
(using `C¹`/Fréchet-differentiable test functions `φ` with gradient `q`). -/
def IsViscSub (G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x₀ : Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ),
    HasFDerivAt φ (dotCLM q) x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ → G x₀ (u x₀) q ≤ 0

/-- Stationary viscosity supersolution of `G(x, u(x), Du(x)) ≥ 0` on `ℝ^d`. -/
def IsViscSuper (G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x₀ : Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ),
    HasFDerivAt φ (dotCLM q) x₀ → IsLocalMin (fun x ↦ u x - φ x) x₀ → 0 ≤ G x₀ (u x₀) q

/-- Continuous stationary viscosity solution of `G(x, u(x), Du(x)) = 0` on `ℝ^d`. -/
def IsViscSol (G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  Continuous u ∧ IsViscSub G u ∧ IsViscSuper G u

/-- Every classical `C¹` subsolution is a viscosity subsolution. -/
theorem isViscSub_of_hasFDerivAt {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : ∀ x, HasFDerivAt u (dotCLM (g x)) x)
    (hsub : ∀ x, G x (u x) (g x) ≤ 0) : IsViscSub G u := by
  intro x₀ φ q hφ hmax
  have hzero : dotCLM (g x₀) - dotCLM q = 0 :=
    IsLocalMax.hasFDerivAt_eq_zero hmax ((hu x₀).sub hφ)
  have hgq : g x₀ = q := by
    funext i
    have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
    change dotProduct (g x₀) (Pi.single i 1) - dotProduct q (Pi.single i 1) = 0 at h
    simp only [dotProduct_single, mul_one] at h; linarith
  rw [← hgq]; exact hsub x₀

/-- Every classical `C¹` supersolution is a viscosity supersolution. -/
theorem isViscSuper_of_hasFDerivAt {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : ∀ x, HasFDerivAt u (dotCLM (g x)) x)
    (hsup : ∀ x, 0 ≤ G x (u x) (g x)) : IsViscSuper G u := by
  intro x₀ φ q hφ hmin
  have hzero : dotCLM (g x₀) - dotCLM q = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero hmin ((hu x₀).sub hφ)
  have hgq : g x₀ = q := by
    funext i
    have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
    change dotProduct (g x₀) (Pi.single i 1) - dotProduct q (Pi.single i 1) = 0 at h
    simp only [dotProduct_single, mul_one] at h; linarith
  rw [← hgq]; exact hsup x₀

/-- Translation invariance of `IsViscSub` for `ℤ^d`-periodic Hamiltonians. -/
theorem IsViscSub.comp_add {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hu : IsViscSub G u) (hper : ∀ x r q, G (x + a) r q = G x r q) :
    IsViscSub G (fun x ↦ u (x + a)) := by
  intro x₀ φ q hφ hmax
  have hφ' : HasFDerivAt (fun x ↦ φ (x - a)) (dotCLM q) (x₀ + a) := by
    have h := (show HasFDerivAt φ (dotCLM q) ((x₀ + a) - a) by simpa using hφ).comp (x₀ + a)
      ((hasFDerivAt_id (x₀ + a)).sub (hasFDerivAt_const (𝕜 := ℝ) a _))
    refine h.congr_fderiv ?_
    ext w; simp [dotCLM_apply]
  have hmax' : IsLocalMax (fun x ↦ u x - φ (x - a)) (x₀ + a) := by
    obtain ⟨s, hs, hle⟩ := Filter.eventually_iff_exists_mem.mp hmax
    have hshift : (fun x : Fin d → ℝ ↦ x - a) ⁻¹' s ∈ 𝓝 (x₀ + a) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hs)
    exact Filter.eventually_of_mem hshift fun x hx ↦ by
      have := hle (x - a) hx; simpa using this
  have hG := hu (x₀ + a) (fun x ↦ φ (x - a)) q hφ' hmax'
  rwa [hper x₀] at hG

/-- **Viscosity Stability under Uniform Convergence** (subsolution half, Crandall–Ishii–Lions):
if `u_k → u` uniformly on compacts, `G_k → G` uniformly on compacts, and `IsViscSub (G_k) (u_k)`,
then `IsViscSub G u`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Section 6, Stability of viscosity subsolutions"
  (relation := adapted)]
theorem viscSub_stability_uniform {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hG_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2))
    (hu_cont : Continuous u) (huk_cont : ∀ k, Continuous (uk k))
    (hsub : ∀ k, IsViscSub (Gk k) (uk k))
    (hu_unif : ∀ (K : Set (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hG_unif : ∀ (K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ))), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Gk k p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2| < ε) :
    IsViscSub G u := by
  intro x₀ φ q hφ hmax
  obtain ⟨s, hs, hle⟩ := Filter.eventually_iff_exists_mem.mp hmax
  by_contra hpos; push Not at hpos
  let ε := G x₀ (u x₀) q / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hG_nbhd : { p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) | ε < G p.1 p.2.1 p.2.2 } ∈
      𝓝 (x₀, u x₀, q) :=
    (isOpen_lt continuous_const hG_cont).mem_nhds (by dsimp [ε]; linarith)
  obtain ⟨δ_G, hδG, hG_ball⟩ := Metric.mem_nhds_iff.mp hG_nbhd
  obtain ⟨r_u, hr_u, hu_close⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt (continuous_abs.comp (hu_cont.sub continuous_const)) continuous_const).mem_nhds
      (show |u x₀ - u x₀| < δ_G / 4 by
        simp only [sub_self, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]
        exact hδG))
  set s_lin := min (δ_G / 2) 1
  have hs_pos : 0 < s_lin := by positivity
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hs (hφ.isLittleO.bound (by positivity : 0 < s_lin / 2)))
  let r₀ := min (min (r₁ / 2) (r_u / 2)) (min (δ_G / 2) 1)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt_r₁ : r₀ < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr₀_lt_ru : r₀ < r_u := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hr₀_le_δG : r₀ ≤ δ_G / 2 := (min_le_right _ _).trans (min_le_left _ _)
  let η := r₀ / 8
  have hη : 0 < η := by positivity
  let ψ : (Fin d → ℝ) → ℝ := fun x ↦
    φ x₀ + dotCLM q (x - x₀) + s_lin * Real.sqrt (hjNormSq (x - x₀) + η ^ 2)
  have hψ_cont : Continuous ψ :=
    (continuous_const.add ((dotCLM q).continuous.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_hjNormSq.comp (continuous_id.sub continuous_const)).add continuous_const)))
  have hψ_fd : ∀ x : Fin d → ℝ, HasFDerivAt ψ
      (dotCLM (q + (s_lin / Real.sqrt (hjNormSq (x - x₀) + η ^ 2)) • (x - x₀))) x := fun x ↦ by
    have h1 : HasFDerivAt (fun z : Fin d → ℝ ↦ φ x₀ + dotCLM q (z - x₀)) (dotCLM q) x :=
      ((hasFDerivAt_const (𝕜 := ℝ) (φ x₀) x).add
        ((dotCLM q).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) x₀ x))))
        |>.congr_fderiv (by ext w; simp [dotCLM_apply])
    have h2 := (hasFDerivAt_sqrt_hjNormSq_add x₀ hη x).const_mul s_lin
    refine (h1.add h2).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, Pi.add_apply, Pi.smul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let K₀ : Set (Fin d → ℝ) := { z | hjNorm (z - x₀) ≤ r₀ }
  have hK₀ : IsCompact K₀ := isCompact_hjClosedBall x₀ r₀
  have hx₀K₀ : x₀ ∈ K₀ := by simp [K₀, hr₀.le]
  have hbdy : ∀ z : Fin d → ℝ, hjNorm (z - x₀) = r₀ →
      u z - ψ z ≤ u x₀ - ψ x₀ - s_lin * r₀ / 4 := fun z hz ↦ by
    have hz_ball : z ∈ Metric.ball x₀ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((norm_le_hjNorm (z - x₀)).trans_eq hz).trans_lt hr₀_lt_r₁
    have ⟨hzs, hzo⟩ := hball₁ hz_ball
    have h1 := hle z hzs
    have h2 : φ z - φ x₀ - dotCLM q (z - x₀) ≤ (s_lin / 2) * hjNorm (z - x₀) :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hzo)).trans
        (mul_le_mul_of_nonneg_left (norm_le_hjNorm (z - x₀)) (by positivity))
    have h3 : hjNorm (z - x₀) ≤ Real.sqrt (hjNormSq (z - x₀) + η ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have h4 : Real.sqrt (hjNormSq (x₀ - x₀) + η ^ 2) = η := by
      simp [Real.sqrt_sq hη.le]
    dsimp [ψ]; rw [h4]; simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hz] at h2 h3
    have h2' : φ z - φ x₀ - ∑ i, q i * (z i - x₀ i) ≤ s_lin / 2 * r₀ := by
      simpa [dotCLM_apply] using h2
    have h3' := mul_le_mul_of_nonneg_left h3 hs_pos.le
    have hη_eq : s_lin * η = s_lin * r₀ / 8 := by dsimp [η]; ring
    linarith only [h1, h2', h3', hη_eq, mul_pos hs_pos hr₀]
  let ε_u := min (s_lin * r₀ / 16) (δ_G / 2)
  have hεu : 0 < ε_u := by positivity
  let K_G : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ)) := Metric.closedBall (x₀, u x₀, q) δ_G
  have hKG : IsCompact K_G := isCompact_closedBall _ _
  obtain ⟨k, hku, hkG⟩ := ((hu_unif K₀ hK₀ ε_u hεu).and (hG_unif K_G hKG ε hε)).exists
  obtain ⟨xk, hxkK₀, hxk_max⟩ :=
    hK₀.exists_isMaxOn ⟨x₀, hx₀K₀⟩ ((huk_cont k).sub hψ_cont).continuousOn
  have hxk_int : hjNorm (xk - x₀) < r₀ := by
    refine lt_of_le_of_ne hxkK₀ fun heq ↦ ?_
    have h1 := (abs_lt.mp (hku xk hxkK₀)).2
    have h2 := (abs_lt.mp (hku x₀ hx₀K₀)).1
    have h3 : uk k x₀ - ψ x₀ ≤ uk k xk - ψ xk := hxk_max hx₀K₀
    have h4 := hbdy xk heq
    have hεu_le : ε_u ≤ s_lin * r₀ / 16 := min_le_left _ _
    linarith [h1, h2, h3, h4, hεu_le]
  have hloc : IsLocalMax (fun z ↦ uk k z - ψ z) xk :=
    Filter.eventually_of_mem (hjNorm_sub_lt_of_norm_lt hxk_int) fun z hz ↦
      hxk_max (show hjNorm (z - x₀) ≤ r₀ from le_of_lt (show hjNorm (z - x₀) < r₀ from hz))
  set qk := q + (s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀)
  have hGk_le := hsub k xk ψ qk (hψ_fd xk) hloc
  have hqk_dist : ‖qk - q‖ ≤ s_lin := by
    have h1 := norm_le_hjNorm (qk - q)
    have h2 : qk - q = (s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀) := by
      dsimp [qk]; abel
    have hdenom : 0 < Real.sqrt (hjNormSq (xk - x₀) + η ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [hjNormSq_nonneg (xk - x₀), sq_pos_of_pos hη])
    rw [h2, hjNorm_smul, abs_of_pos (div_pos hs_pos hdenom)] at h1
    rw [h2]
    have h3 : hjNorm (xk - x₀) ≤ Real.sqrt (hjNormSq (xk - x₀) + η ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    exact calc ‖(s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) • (xk - x₀)‖
        ≤ s_lin / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2) * hjNorm (xk - x₀) := h1
      _ = s_lin * (hjNorm (xk - x₀) / Real.sqrt (hjNormSq (xk - x₀) + η ^ 2)) := by ring
      _ ≤ s_lin * 1 := mul_le_mul_of_nonneg_left ((div_le_one hdenom).mpr h3) hs_pos.le
      _ = s_lin := mul_one _
  have hmem_KG : (xk, uk k xk, qk) ∈ Metric.ball (x₀, u x₀, q) δ_G := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [dist_eq_norm]
      have hxk_le : hjNorm (xk - x₀) ≤ r₀ := hxkK₀
      exact ((norm_le_hjNorm (xk - x₀)).trans hxk_le).trans_lt (by linarith)
    · rw [Real.dist_eq]
      have h1 : |uk k xk - u xk| < δ_G / 2 := (hku xk hxkK₀).trans_le (min_le_right _ _)
      have h2 : |u xk - u x₀| < δ_G / 4 := hu_close (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_hjNorm (xk - x₀)).trans hxkK₀).trans_lt hr₀_lt_ru)
      linarith [abs_sub_le (uk k xk) (u xk) (u x₀)]
    · rw [dist_eq_norm]; exact hqk_dist.trans_lt (by linarith [min_le_left (δ_G / 2) 1])
  have hG_gt : ε < G xk (uk k xk) qk := hG_ball hmem_KG
  have hGk_diff := hkG (xk, uk k xk, qk) (Metric.ball_subset_closedBall hmem_KG)
  linarith [(abs_lt.mp hGk_diff).1]

/-- **Viscosity Stability under Uniform Convergence** (supersolution half):
proved by duality (`v ↦ -v`, `G x r q ↦ -G x (-r) (-q)`).
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Section 6, Stability of viscosity supersolutions"
  (relation := adapted)]
theorem viscSuper_stability_uniform {G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {uk : ℕ → (Fin d → ℝ) → ℝ}
    (hG_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p.1 p.2.1 p.2.2))
    (hu_cont : Continuous u) (huk_cont : ∀ k, Continuous (uk k))
    (hsup : ∀ k, IsViscSuper (Gk k) (uk k))
    (hu_unif : ∀ (K : Set (Fin d → ℝ)), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uk k x - u x| < ε)
    (hG_unif : ∀ (K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ))), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p ∈ K, |Gk k p.1 p.2.1 p.2.2 - G p.1 p.2.1 p.2.2| < ε) :
    IsViscSuper G u := by
  let G' : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ := fun x r q ↦ -G x (-r) (-q)
  let Gk' : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ := fun k x r q ↦ -Gk k x (-r) (-q)
  have hsub : IsViscSub G' (fun x ↦ -u x) := by
    refine viscSub_stability_uniform (G := G') (Gk := Gk')
      (hG_cont.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).neg.prodMk
          (continuous_snd.comp continuous_snd).neg))).neg
      hu_cont.neg (fun k ↦ (huk_cont k).neg)
      (fun k x₀ φ q hφ hmax ↦ by
        have hmin : IsLocalMin (fun x ↦ uk k x - (-φ x)) x₀ := by
          filter_upwards [hmax] with x hx
          change -uk k x - φ x ≤ -uk k x₀ - φ x₀ at hx
          change uk k x₀ - -φ x₀ ≤ uk k x - -φ x; linarith
        have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
          hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
        have h0 : 0 ≤ Gk k x₀ (uk k x₀) (-q) := hsup k x₀ (fun x ↦ -φ x) (-q) hφ' hmin
        dsimp only [Gk']; simp only [Pi.neg_apply, neg_neg]; linarith)
      (fun K hK ε hε ↦ (hu_unif K hK ε hε).mono fun k hk x hx ↦ by
        have heq : |-uk k x - -u x| = |uk k x - u x| := by
          rw [show -uk k x - -u x = -(uk k x - u x) by ring, abs_neg]
        change |-uk k x - -u x| < ε; rw [heq]; exact hk x hx)
      (fun K hK ε hε ↦ by
        let K' := (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ (p.1, -p.2.1, -p.2.2)) '' K
        have hK' : IsCompact K' := hK.image (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).neg.prodMk
            (continuous_snd.comp continuous_snd).neg))
        exact (hG_unif K' hK' ε hε).mono fun k hk p hp ↦ by
          have h := hk (p.1, -p.2.1, -p.2.2) ⟨p, hp, rfl⟩
          have hneg : |Gk' k p.1 p.2.1 p.2.2 - G' p.1 p.2.1 p.2.2| =
              |Gk k p.1 (-p.2.1) (-p.2.2) - G p.1 (-p.2.1) (-p.2.2)| := by
            dsimp [Gk', G']
            rw [show -Gk k p.1 (-p.2.1) (-p.2.2) - -G p.1 (-p.2.1) (-p.2.2) =
              -(Gk k p.1 (-p.2.1) (-p.2.2) - G p.1 (-p.2.1) (-p.2.2)) by ring, abs_neg]
          exact hneg.trans_lt h)
  intro x₀ φ q hφ hmin
  have hmax : IsLocalMax (fun x ↦ -u x - (-φ x)) x₀ := by
    filter_upwards [hmin] with x hx
    change u x₀ - φ x₀ ≤ u x - φ x at hx
    change -u x - -φ x ≤ -u x₀ - -φ x₀; linarith
  have hφ' : HasFDerivAt (fun x ↦ -φ x) (dotCLM (-q)) x₀ :=
    hφ.neg.congr_fderiv (by ext w; simp [dotCLM_apply])
  have h0 : -G x₀ (-(-u x₀)) (-(-q)) ≤ 0 := hsub x₀ (fun x ↦ -φ x) (-q) hφ' hmax
  simp only [neg_neg] at h0; linarith

/-- **Lipschitz Regularity from Coercivity (Crandall–Lions):**
if `u` is bounded, continuous, and satisfies `IsViscSub (fun x _ q ↦ H x q - M) u`, where
`∀ x q, H x q ≤ M → hjNorm q ≤ L` (`L ≥ 0`), then `u` is unconditionally `L`-Lipschitz in
`hjNorm`: `∀ x y, |u x - u y| ≤ L * hjNorm (x - y)`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Lipschitz regularity of coercive HJ subsolutions"
  (relation := adapted)]
theorem visc_lipschitz_of_coercive {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ℝ} {B M L : ℝ}
    (hu_cont : Continuous u) (hu_bdd : ∀ x, |u x| ≤ B) (hL : 0 ≤ L)
    (hsub : IsViscSub (fun x _ q ↦ H x q - M) u)
    (hcoerc : ∀ x q, H x q ≤ M → hjNorm q ≤ L) :
    ∀ x y : Fin d → ℝ, |u x - u y| ≤ L * hjNorm (x - y) := by
  have hle_one : ∀ (x y : Fin d → ℝ) (K : ℝ), L < K → u x - u y ≤ K * hjNorm (x - y) := by
    intro x y K hK
    have hK_pos : 0 < K := lt_of_le_of_lt hL hK
    by_contra hgt; push Not at hgt
    let f : (Fin d → ℝ) → ℝ := fun z ↦ u z - K * hjNorm (z - y)
    have hf_cont : Continuous f :=
      hu_cont.sub (continuous_const.mul
        (continuous_hjNorm.comp (continuous_id.sub continuous_const)))
    have hf_up : ∀ z, f z ≤ B - K * hjNorm z + K * hjNorm y := fun z ↦ by
      have htri : hjNorm z - hjNorm y ≤ hjNorm (z - y) := by
        have := hjNorm_add_le (z - y) y; rw [sub_add_cancel] at this; linarith
      dsimp [f]; linarith [(abs_le.mp (hu_bdd z)).2, mul_le_mul_of_nonneg_left htri hK_pos.le]
    obtain ⟨zstar, hzstar⟩ := exists_globalMax_of_coercive_lin hf_cont hK_pos
      (B := B + K * hjNorm y) (fun z ↦ by linarith [hf_up z])
    have hne : zstar ≠ y := by
      intro heq
      have h1 := hzstar x
      rw [heq] at h1; simp [f] at h1; linarith
    have hφ_fd : HasFDerivAt (fun z ↦ K * hjNorm (z - y))
        (dotCLM ((K / hjNorm (zstar - y)) • (zstar - y))) zstar := by
      refine ((hasFDerivAt_hjNorm_sub hne).const_mul K).congr_fderiv ?_
      ext w
      simp only [smul_apply, dotCLM_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hloc : IsLocalMax (fun z ↦ u z - K * hjNorm (z - y)) zstar :=
      Filter.Eventually.of_forall hzstar
    have hH := hsub zstar _ _ hφ_fd hloc
    have hnorm_q : hjNorm ((K / hjNorm (zstar - y)) • (zstar - y)) = K := by
      have hpos : 0 < hjNorm (zstar - y) := hjNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
      rw [hjNorm_smul, abs_of_pos (div_pos hK_pos hpos), div_mul_cancel₀ _ hpos.ne']
    have hle_L := hcoerc zstar _ (sub_nonpos.mp hH)
    rw [hnorm_q] at hle_L; linarith
  have hhalf : ∀ x y : Fin d → ℝ, u x - u y ≤ L * hjNorm (x - y) := fun x y ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [hε.le]
      · have hpos : 0 < hjNorm (x - y) := hjNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)
        have h := hle_one x y (L + ε / hjNorm (x - y)) (by linarith [div_pos hε hpos])
        rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h; exact h
  intro x y; rw [abs_le]; constructor
  · have := hhalf y x; rw [hjNorm_sub_comm] at this; linarith
  · exact hhalf x y

/-- **Comparison Principle for Discounted Periodic HJ Equations (`δ > 0`):**
for `δ > 0`, `ℤ^d`-periodic continuous `H`, and continuous `ℤ^d`-periodic `u, v`
satisfying `δ u + H(y, Du) ≤ f₁(y)` and `δ v + H(y, Dv) ≥ f₂(y)` (with `u` or `v` `L`-Lipschitz
in `hjNorm`): `∀ y, u y - v y ≤ M_f / δ` whenever `∀ x y, f₁ x - f₂ y ≤ M_f`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Comparison for discounted periodic HJ equations"
  (relation := adapted)]
theorem comparison_discounted_periodic {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {u v f₁ f₂ : (Fin d → ℝ) → ℝ} {δ L M_f : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hH_cont : Continuous (Function.uncurry H))
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_per : IsPeriodicZd u) (hv_per : IsPeriodicZd v)
    (hlip : (∀ x y, |u x - u y| ≤ L * hjNorm (x - y)) ∨
      (∀ x y, |v x - v y| ≤ L * hjNorm (x - y)))
    (hsub : IsViscSub (fun y r q ↦ δ * r + H y q - f₁ y) u)
    (hsup : IsViscSuper (fun y r q ↦ δ * r + H y q - f₂ y) v)
    (hf : ∀ x y, f₁ x - f₂ y ≤ M_f) :
    ∀ y : Fin d → ℝ, u y - v y ≤ M_f / δ := by
  let K_big : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-1 : ℝ) 2
  let K_p : Set (Fin d → ℝ) := { q | hjNorm (q - 0) ≤ 2 * L + 1 }
  have hK_prod : IsCompact (K_big ×ˢ K_p) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_hjClosedBall 0 (2 * L + 1))
  have huc := hK_prod.uniformContinuousOn_of_continuous hH_cont.continuousOn
  have hstep : ∀ ε > 0, ∀ y₀ : Fin d → ℝ, u y₀ - v y₀ ≤ (M_f + ε) / δ := fun ε hε y₀ ↦ by
    obtain ⟨η₁, hη₁, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    let η₀ := min η₁ 1
    have hη₀ : 0 < η₀ := by positivity
    let α := max (2 * L / (η₀ / 2) + 1) 1
    have hα : 0 < α := by positivity
    obtain ⟨B_v, hBv_nn, hv_bdd⟩ := hv_per.exists_abs_le hv_cont
    obtain ⟨B_u, hBu_nn, hu_bdd⟩ := hu_per.exists_abs_le hu_cont
    let R_y := Real.sqrt (max (2 * (B_u + B_v) / (α / 2)) 0) + Real.sqrt (d : ℝ) + 1
    let K_xy : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      unitCube d ×ˢ { y : Fin d → ℝ | hjNorm (y - 0) ≤ R_y }
    have hK_xy : IsCompact K_xy := (isCompact_unitCube d).prod (isCompact_hjClosedBall 0 R_y)
    let Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
      fun p ↦ u p.1 - v p.2 - (α / 2) * hjNormSq (p.1 - p.2)
    have hΦ_cont : Continuous Φ :=
      ((hu_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd)).sub
        (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_snd)))
    obtain ⟨⟨xstar, ystar⟩, ⟨hxK, _⟩, hmax_K⟩ :=
      hK_xy.exists_isMaxOn ⟨(0, 0), ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩,
        by change hjNorm (0 - 0) ≤ R_y; rw [sub_self, hjNorm_zero]; dsimp [R_y];
           exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
             zero_le_one⟩⟩
        hΦ_cont.continuousOn
    have hmax_all : ∀ x y : Fin d → ℝ, Φ (x, y) ≤ Φ (xstar, ystar) := fun x y ↦ by
      let x' : Fin d → ℝ := fun i ↦ Int.fract (x i)
      let y' : Fin d → ℝ := y - fun i ↦ ((⌊x i⌋ : ℤ) : ℝ)
      have hΦ_eq : Φ (x', y') = Φ (x, y) := by
        dsimp [Φ]
        have hx1 : u x' = u x := hu_per.eq_fract x
        have hy1 : v y' = v y := by
          have h := hv_per y (fun i ↦ -⌊x i⌋)
          have heq : y + (fun i ↦ ((-⌊x i⌋ : ℤ) : ℝ)) = y' := by
            funext i; dsimp [y']; push_cast; ring
          rwa [heq] at h
        have hdiff : x' - y' = x - y := by
          funext i; dsimp [x', y']; linarith [Int.fract_add_floor (x i)]
        rw [hx1, hy1, hdiff]
      rw [← hΦ_eq]
      have hx'K : x' ∈ unitCube d := fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      by_cases hy' : hjNorm (y' - 0) ≤ R_y
      · exact hmax_K ⟨hx'K, hy'⟩
      · push Not at hy'
        have hx'_norm : hjNorm x' ≤ Real.sqrt (d : ℝ) := hjNorm_fract_le x
        have hdy : Real.sqrt (max (2 * (B_u + B_v) / (α / 2)) 0) < hjNorm (x' - y') := by
          have htri : hjNorm y' ≤ hjNorm (x' - y') + hjNorm x' := by
            have h := hjNorm_add_le (y' - x') x'
            rwa [sub_add_cancel, hjNorm_sub_comm y' x'] at h
          rw [sub_zero] at hy'
          have hRy : R_y = Real.sqrt (max (2 * (B_u + B_v) / (α / 2)) 0) +
              Real.sqrt (d : ℝ) + 1 := rfl
          calc Real.sqrt (max (2 * (B_u + B_v) / (α / 2)) 0)
              = R_y - Real.sqrt (d : ℝ) - 1 := by linarith [hRy]
            _ < hjNorm y' - Real.sqrt (d : ℝ) := by linarith [hy']
            _ ≤ hjNorm y' - hjNorm x' := by linarith [hx'_norm]
            _ ≤ hjNorm (x' - y') := by rw [sub_le_iff_le_add]; exact htri
        have hsq : 2 * (B_u + B_v) / (α / 2) < hjNormSq (x' - y') := by
          have h1 := pow_lt_pow_left₀ hdy (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (le_max_right _ _)] at h1
          exact (le_max_left _ _).trans_lt h1
        have hΦ_neg : Φ (x', y') ≤ -(B_u + B_v) := by
          have hmul : 2 * (B_u + B_v) < (α / 2) * hjNormSq (x' - y') := by
            linarith [(div_lt_iff₀ (by positivity : 0 < α / 2)).mp hsq]
          dsimp [Φ]; linarith [(abs_le.mp (hu_bdd x')).2, (abs_le.mp (hv_bdd y')).1]
        have hΦ_0 : -(B_u + B_v) ≤ Φ (0, 0) := by
          dsimp [Φ]; rw [sub_self, hjNormSq_zero, mul_zero, sub_zero]
          linarith [(abs_le.mp (hu_bdd 0)).1, (abs_le.mp (hv_bdd 0)).2]
        exact (hΦ_neg.trans hΦ_0).trans
          (hmax_K ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩,
            by change hjNorm (0 - 0) ≤ R_y; rw [sub_self, hjNorm_zero]; dsimp [R_y];
               exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                 zero_le_one⟩)
    set qstar := α • (xstar - ystar)
    have hq_le : hjNorm qstar ≤ 2 * L := by
      have hmul : (α / 2) * hjNormSq (xstar - ystar) ≤ L * hjNorm (xstar - ystar) := by
        rcases hlip with hlu | hlv
        · have h1 := hmax_all ystar ystar; dsimp [Φ] at h1
          rw [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
          have h2 := (le_abs_self _).trans (hlu xstar ystar); linarith [h1, h2]
        · have h1 := hmax_all xstar xstar; dsimp [Φ] at h1
          rw [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
          have h2 := (le_abs_self _).trans (hlv xstar ystar); linarith [h1, h2]
      rw [← hjNorm_sq] at hmul
      rw [hjNorm_smul, abs_of_pos hα]
      by_cases hz : hjNorm (xstar - ystar) = 0
      · rw [hz, mul_zero]; positivity
      · have hp : 0 < hjNorm (xstar - ystar) := lt_of_le_of_ne (hjNorm_nonneg _) (Ne.symm hz)
        nlinarith
    have hxy_lt : hjNorm (xstar - ystar) < η₀ := by
      have h1 : α * hjNorm (xstar - ystar) ≤ 2 * L := by
        rwa [hjNorm_smul, abs_of_pos hα] at hq_le
      have h2 : 2 * L / (η₀ / 2) < α := by
        dsimp [α]; linarith [le_max_left (2 * L / (η₀ / 2) + 1) 1]
      have h3 : 2 * L < α * (η₀ / 2) := (div_lt_iff₀ (by positivity)).mp h2
      nlinarith
    have hφ1 : HasFDerivAt (fun x ↦ v ystar + (α / 2) * hjNormSq (x - ystar))
        (dotCLM qstar) xstar := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) (v ystar) xstar).add
        ((hasFDerivAt_hjNormSq_sub ystar xstar).const_mul (α / 2))
      refine h.congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply,
        qstar, Pi.smul_apply, Finset.mul_sum]
      rw [zero_apply, zero_add]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring
    have hφ2 : HasFDerivAt (fun y ↦ u xstar - (α / 2) * hjNormSq (xstar - y))
        (dotCLM qstar) ystar := by
      simp_rw [hjNormSq_sub_comm xstar]
      have h := (hasFDerivAt_const (𝕜 := ℝ) (u xstar) ystar).sub
        ((hasFDerivAt_hjNormSq_sub xstar ystar).const_mul (α / 2))
      refine h.congr_fderiv ?_
      ext w
      simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, qstar, Pi.smul_apply]
      rw [zero_apply, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring
    have hsub_at := hsub xstar _ qstar hφ1 (Filter.Eventually.of_forall fun x ↦ by
      have := hmax_all x ystar; dsimp [Φ] at this; linarith)
    have hsup_at := hsup ystar _ qstar hφ2 (Filter.Eventually.of_forall fun y ↦ by
      have := hmax_all xstar y; dsimp [Φ] at this; linarith)
    have hx_big : xstar ∈ K_big := fun i _ ↦ ⟨by linarith [(hxK i).1], by linarith [(hxK i).2]⟩
    have hy_big : ystar ∈ K_big := fun i _ ↦ by
      have hi : |xstar i - ystar i| < 1 :=
        (abs_le_norm_pi (xstar - ystar) i).trans_lt
          ((norm_le_hjNorm (xstar - ystar)).trans_lt (hxy_lt.trans_le (min_le_right _ _)))
      exact ⟨by linarith [(abs_lt.mp hi).2, (hxK i).1],
        by linarith [(abs_lt.mp hi).1, (hxK i).2]⟩
    have hq_mem : qstar ∈ K_p := by simp [K_p]; linarith
    have hdist_lt : dist (ystar, qstar) (xstar, qstar) < η₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev]
      exact (norm_le_hjNorm (xstar - ystar)).trans_lt (hxy_lt.trans_le (min_le_left _ _))
    have hH_diff : H ystar qstar - H xstar qstar < ε := by
      have := hmod (ystar, qstar) ⟨hy_big, hq_mem⟩ (xstar, qstar) ⟨hx_big, hq_mem⟩ hdist_lt
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using this)
    have hfin := hmax_all y₀ y₀; dsimp [Φ] at hfin
    rw [sub_self, hjNormSq_zero, mul_zero, sub_zero] at hfin
    have hmain : δ * (u xstar - v ystar) ≤ M_f + ε := by
      linarith [hf xstar ystar, hsub_at, hsup_at, hH_diff]
    have hpen_nn : 0 ≤ (α / 2) * hjNormSq (xstar - ystar) :=
      mul_nonneg (by positivity) (hjNormSq_nonneg _)
    rw [le_div_iff₀ hδ]; nlinarith [hfin, hmain, hpen_nn, hδ]
  intro y₀
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have := hstep (ε * δ) (mul_pos hε hδ) y₀
    have heq : (M_f + ε * δ) / δ = M_f / δ + ε := by field_simp [hδ.ne']
    rwa [heq] at this

end StationaryViscosity

/-! ## Section 3: Unconditional Perron Existence for the Discounted Periodic Cell Problem -/

section LPVDiscountedPerron

variable {d : ℕ}

/-- **Unconditional Perron Existence for `δ v_δ + H(y, p + Dv_δ) = 0` on `𝕋^d` (`δ > 0`):**
zero `hcorr`, all `d : ℕ`! Produces a `ℤ^d`-periodic continuous viscosity solution `v_δ` satisfying:
- uniform `C⁰` bound `∀ y, |δ * v_δ y| ≤ M₀`, and
- uniform `δ`-independent Lipschitz bound `∀ x y, |v_δ x - v_δ y| ≤ L * hjNorm (x - y)`!
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987 "Chapter VI, Perron existence for discounted periodic cell problem"
  (relation := adapted)]
theorem lpv_discounted_exists {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {δ M₀ L : ℝ}
    (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_bdd : ∀ y, |H y p| ≤ M₀)
    (hcoerc : ∀ y q, H y (p + q) ≤ M₀ → hjNorm q ≤ L) :
    ∃ v : (Fin d → ℝ) → ℝ,
      Continuous v ∧ IsPeriodicZd v ∧
      (∀ y, |δ * v y| ≤ M₀) ∧
      (∀ x y, |v x - v y| ≤ L * hjNorm (x - y)) ∧
      IsViscSol (fun y r q ↦ δ * r + H y (p + q)) v := by
  let admiss : Set ((Fin d → ℝ) → ℝ) :=
    { w | Continuous w ∧ IsPeriodicZd w ∧
      (∀ y, -M₀ / δ ≤ w y) ∧ (∀ y, w y ≤ M₀ / δ) ∧
      IsViscSub (fun y r q ↦ δ * r + H y (p + q)) w }
  have hconst_mem : (fun _ : Fin d → ℝ ↦ -M₀ / δ) ∈ admiss :=
    ⟨continuous_const, fun _ _ ↦ rfl, fun _ ↦ le_rfl,
      fun _ ↦ by rw [div_le_div_iff₀ hδ hδ]; nlinarith,
      fun y₀ φ q hφ hmax ↦ by
        have h1 : δ * (-M₀ / δ) = -M₀ := by field_simp [hδ.ne']
        have hq0 : q = 0 := by
          have hz : (0 : (Fin d → ℝ) →L[ℝ] ℝ) - dotCLM q = 0 :=
            IsLocalMax.hasFDerivAt_eq_zero hmax
              ((hasFDerivAt_const (𝕜 := ℝ) (-M₀ / δ) y₀).sub hφ)
          funext i
          have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hz
          rw [sub_apply, zero_apply, dotCLM_apply] at h
          simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, zero_sub, neg_eq_zero] at h
          exact h
        dsimp only; rw [hq0, add_zero, h1]; linarith [(abs_le.mp (hH_bdd y₀)).2]⟩
  have hne : admiss.Nonempty := ⟨_, hconst_mem⟩
  have hlip_admiss : ∀ w ∈ admiss, ∀ x y, |w x - w y| ≤ L * hjNorm (x - y) := fun w hw ↦
    visc_lipschitz_of_coercive (H := fun y q ↦ H y (p + q)) (B := M₀ / δ) (M := M₀) (L := L)
      hw.1 (fun y ↦ abs_le.mpr ⟨by
        have := hw.2.2.1 y; rw [neg_div] at this; exact this, hw.2.2.2.1 y⟩) hL
      (fun y₀ φ q hφ hmax ↦ by
        have h0 := hw.2.2.2.2 y₀ φ q hφ hmax
        have h1 : -M₀ ≤ δ * w y₀ := by
          have := mul_le_mul_of_nonneg_left (hw.2.2.1 y₀) hδ.le
          rwa [show δ * (-M₀ / δ) = -M₀ by field_simp [hδ.ne']] at this
        linarith)
      hcoerc
  let v : (Fin d → ℝ) → ℝ := fun y ↦ sSup ((fun w : (Fin d → ℝ) → ℝ ↦ w y) '' admiss)
  have hbdd_at : ∀ y, BddAbove ((fun w : (Fin d → ℝ) → ℝ ↦ w y) '' admiss) := fun y ↦
    ⟨M₀ / δ, by rintro _ ⟨w, hw, rfl⟩; exact hw.2.2.2.1 y⟩
  have hle_v : ∀ w ∈ admiss, ∀ y, w y ≤ v y := fun w hw y ↦ le_csSup (hbdd_at y) ⟨w, hw, rfl⟩
  have hv_lo : ∀ y, -M₀ / δ ≤ v y := fun y ↦ hle_v _ hconst_mem y
  have hv_hi : ∀ y, v y ≤ M₀ / δ := fun y ↦
    csSup_le (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hw.2.2.2.1 y)
  have hv_bdd : ∀ y, |δ * v y| ≤ M₀ := fun y ↦ by
    rw [abs_le]; constructor
    · have := mul_le_mul_of_nonneg_left (hv_lo y) hδ.le
      rwa [show δ * (-M₀ / δ) = -M₀ by field_simp [hδ.ne']] at this
    · have := mul_le_mul_of_nonneg_left (hv_hi y) hδ.le
      rwa [show δ * (M₀ / δ) = M₀ by field_simp [hδ.ne']] at this
  have hv_lip : ∀ x y, |v x - v y| ≤ L * hjNorm (x - y) := fun x y ↦ by
    have hhalf : ∀ a b, v a - v b ≤ L * hjNorm (a - b) := fun a b ↦ by
      have : v a ≤ v b + L * hjNorm (a - b) :=
        csSup_le (hne.image _) (by
          rintro _ ⟨w, hw, rfl⟩
          have h1 := (le_abs_self _).trans (hlip_admiss w hw a b)
          linarith [hle_v w hw b])
      linarith
    rw [abs_le]; constructor
    · have := hhalf y x; rw [hjNorm_sub_comm] at this; linarith
    · exact hhalf x y
  have hv_cont : Continuous v := by
    refine Metric.continuous_iff.mpr fun y ε hε ↦
      ⟨ε / (L * Real.sqrt (d : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    have h1 := (hv_lip x y).trans (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL)
    have hpos : 0 < L * Real.sqrt (d : ℝ) + 1 := by positivity
    nlinarith [(lt_div_iff₀ hpos).mp hx, norm_nonneg (x - y)]
  have hv_per : IsPeriodicZd v := fun y k ↦ by
    have hle_shift : ∀ (z : Fin d → ℝ) (m : Fin d → ℤ), v (z + fun i ↦ (m i : ℝ)) ≤ v z :=
      fun z m ↦ csSup_le (hne.image _) (by
        rintro _ ⟨w, hw, rfl⟩; exact (hw.2.1 z m).le.trans (hle_v w hw z))
    refine le_antisymm (hle_shift y k) ?_
    have h1 := hle_shift (y + fun i ↦ (k i : ℝ)) (-k)
    have heq : y + (fun i ↦ (k i : ℝ)) + (fun i ↦ ((-k) i : ℝ)) = y := by funext i; simp
    change v (y + (fun i ↦ (k i : ℝ)) + (fun i ↦ ((-k) i : ℝ))) ≤ v (y + fun i ↦ (k i : ℝ)) at h1
    rwa [heq] at h1
  have hG_cont : Continuous (fun p' : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦
      δ * p'.2.1 + H p'.1 (p + p'.2.2)) :=
    (continuous_const.mul (continuous_fst.comp continuous_snd)).add
      (hH_cont.comp (continuous_fst.prodMk
        (continuous_const.add (continuous_snd.comp continuous_snd))))
  -- Subsolution: `v` is the pointwise supremum of uniformly `L`-Lipschitz subsolutions.
  have hv_sub : IsViscSub (fun y r q ↦ δ * r + H y (p + q)) v := by
    intro y₀ φ q hφ hmax
    by_contra hpos; push Not at hpos
    let ε := (δ * v y₀ + H y₀ (p + q)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hG_open : IsOpen {b : (Fin d → ℝ) × ℝ × (Fin d → ℝ) |
        ε < δ * b.2.1 + H b.1 (p + b.2.2)} := isOpen_lt continuous_const hG_cont
    obtain ⟨δ_G, hδG, hG_ball⟩ := (Metric.mem_nhds_iff (x := (y₀, v y₀, q))).mp
      (hG_open.mem_nhds (by change ε < δ * v y₀ + H y₀ (p + q); dsimp [ε]; linarith))
    obtain ⟨s, hs, hle⟩ := Filter.eventually_iff_exists_mem.mp hmax
    set s_lin := min (δ_G / 2) 1
    have hs_pos : 0 < s_lin := by positivity
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hs (hφ.isLittleO.bound (by positivity : 0 < s_lin / 2)))
    let r₀ := min (min (r₁ / 2) (δ_G / 2)) (min 1 (δ_G / (4 * (L + 1))))
    have hr₀ : 0 < r₀ := by positivity
    let η := r₀ / 8
    have hη : 0 < η := by positivity
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦
      φ y₀ + dotCLM q (x - y₀) + s_lin * Real.sqrt (hjNormSq (x - y₀) + η ^ 2)
    have hψ_cont : Continuous ψ :=
      (continuous_const.add ((dotCLM q).continuous.comp (continuous_id.sub continuous_const))).add
        (continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_hjNormSq.comp (continuous_id.sub continuous_const)).add continuous_const)))
    have hψ_fd : ∀ x, HasFDerivAt ψ
        (dotCLM (q + (s_lin / Real.sqrt (hjNormSq (x - y₀) + η ^ 2)) • (x - y₀))) x := fun x ↦ by
      have h1 : HasFDerivAt (fun z ↦ φ y₀ + dotCLM q (z - y₀)) (dotCLM q) x :=
        ((hasFDerivAt_const (𝕜 := ℝ) (φ y₀) x).add
          ((dotCLM q).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) y₀ x))))
          |>.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h2 := (hasFDerivAt_sqrt_hjNormSq_add y₀ hη x).const_mul s_lin
      refine (h1.add h2).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, Pi.add_apply, Pi.smul_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let K₀ := { z : Fin d → ℝ | hjNorm (z - y₀) ≤ r₀ }
    have hK₀ : IsCompact K₀ := isCompact_hjClosedBall y₀ r₀
    have hy₀K₀ : y₀ ∈ K₀ := by simp [K₀, hr₀.le]
    have hbdy : ∀ z, hjNorm (z - y₀) = r₀ →
        v z - ψ z ≤ v y₀ - ψ y₀ - s_lin * r₀ / 4 := fun z hz ↦ by
      have hzb : z ∈ Metric.ball y₀ r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_hjNorm (z - y₀)).trans_eq hz).trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
      have ⟨hzs, hzo⟩ := hball₁ hzb
      have h1 := hle z hzs
      have h2 : φ z - φ y₀ - dotCLM q (z - y₀) ≤ (s_lin / 2) * hjNorm (z - y₀) :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hzo)).trans
          (mul_le_mul_of_nonneg_left (norm_le_hjNorm (z - y₀)) (by positivity))
      have h3 : hjNorm (z - y₀) ≤ Real.sqrt (hjNormSq (z - y₀) + η ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have h4 : Real.sqrt (hjNormSq (y₀ - y₀) + η ^ 2) = η := by
        simp [Real.sqrt_sq hη.le]
      dsimp [ψ]; rw [h4]; simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hz] at h2 h3
      have h2' : φ z - φ y₀ - ∑ i, q i * (z i - y₀ i) ≤ s_lin / 2 * r₀ := by
        simpa [dotCLM_apply] using h2
      have h3' := mul_le_mul_of_nonneg_left h3 hs_pos.le
      have hη_eq : s_lin * η = s_lin * r₀ / 8 := by dsimp [η]; ring
      linarith only [h1, h2', h3', hη_eq, mul_pos hs_pos hr₀]
    let gap := min (s_lin * r₀ / 8) (δ_G / 4)
    have hgap : 0 < gap := by positivity
    obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ :=
      exists_lt_of_lt_csSup (hne.image _) (show v y₀ - gap < v y₀ by linarith)
    obtain ⟨zstar, hzstarK₀, hzstar_max⟩ :=
      hK₀.exists_isMaxOn ⟨y₀, hy₀K₀⟩ (hw.1.sub hψ_cont).continuousOn
    have hz_int : hjNorm (zstar - y₀) < r₀ := by
      refine lt_of_le_of_ne hzstarK₀ fun heq ↦ ?_
      have h1 : w zstar ≤ v zstar := hle_v w hw zstar
      have h2 : w y₀ - ψ y₀ ≤ w zstar - ψ zstar := hzstar_max hy₀K₀
      have h3 := hbdy zstar heq
      have hgap_le : gap ≤ s_lin * r₀ / 8 := min_le_left _ _
      linarith [h1, h2, h3, hgap_le, hw_gt]
    have hloc : IsLocalMax (fun z ↦ w z - ψ z) zstar :=
      Filter.eventually_of_mem (hjNorm_sub_lt_of_norm_lt hz_int) fun z hz ↦
        hzstar_max (show hjNorm (z - y₀) ≤ r₀ from le_of_lt (show hjNorm (z - y₀) < r₀ from hz))
    set qstar := q + (s_lin / Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2)) • (zstar - y₀)
    have hG_le := hw.2.2.2.2 zstar ψ qstar (hψ_fd zstar) hloc
    have hq_dist : ‖qstar - q‖ ≤ s_lin := by
      have h1 := norm_le_hjNorm (qstar - q)
      have h2 : qstar - q = (s_lin / Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2)) • (zstar - y₀) := by
        dsimp [qstar]; abel
      have hd : 0 < Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2) :=
        Real.sqrt_pos.mpr (by linarith [hjNormSq_nonneg (zstar - y₀), sq_pos_of_pos hη])
      rw [h2, hjNorm_smul, abs_of_pos (div_pos hs_pos hd)] at h1
      rw [h2]
      have h3 : hjNorm (zstar - y₀) ≤ Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      exact calc ‖(s_lin / Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2)) • (zstar - y₀)‖
          ≤ s_lin / Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2) * hjNorm (zstar - y₀) := h1
        _ = s_lin * (hjNorm (zstar - y₀) / Real.sqrt (hjNormSq (zstar - y₀) + η ^ 2)) := by
            ring
        _ ≤ s_lin * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd).mpr h3) hs_pos.le
        _ = s_lin := mul_one _
    have hmem : (zstar, w zstar, qstar) ∈ Metric.ball (y₀, v y₀, q) δ_G := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [dist_eq_norm]
        have hz_le : hjNorm (zstar - y₀) ≤ r₀ := hzstarK₀
        have hr₀_lt : r₀ < δ_G := lt_of_le_of_lt
          ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [hδG])
        exact ((norm_le_hjNorm (zstar - y₀)).trans hz_le).trans_lt hr₀_lt
      · rw [Real.dist_eq]
        have hz_le : hjNorm (zstar - y₀) ≤ r₀ := hzstarK₀
        have hw1 : |w zstar - w y₀| ≤ L * hjNorm (zstar - y₀) := hlip_admiss w hw zstar y₀
        have hw2 : |w y₀ - v y₀| < δ_G / 4 := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hle_v w hw y₀))]
          linarith [min_le_right (s_lin * r₀ / 8) (δ_G / 4), hw_gt]
        have hrL : r₀ ≤ δ_G / (4 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have hstep : L * r₀ < δ_G / 2 := by
          have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (L + 1))).mp hrL
          nlinarith [hmul, hL, hδG, hr₀]
        have htri := abs_sub_le (w zstar) (w y₀) (v y₀)
        have hmul_L := mul_le_mul_of_nonneg_left hz_le hL
        linarith [htri, hw1, hw2, hmul_L, hstep]
      · rw [dist_eq_norm]; exact hq_dist.trans_lt (by linarith [min_le_left (δ_G / 2) 1])
    have hG_gt : ε < δ * w zstar + H zstar (p + qstar) := hG_ball hmem
    linarith [hG_le, hG_gt, hε]
  -- Supersolution: classic periodized Perron downward bump!
  have hv_sup : IsViscSuper (fun y r q ↦ δ * r + H y (p + q)) v := by
    intro y₀ φ q hφ hmin
    by_contra hneg; push Not at hneg
    let ε := -(δ * v y₀ + H y₀ (p + q)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hG_open : IsOpen {b : (Fin d → ℝ) × ℝ × (Fin d → ℝ) |
        δ * b.2.1 + H b.1 (p + b.2.2) < -ε} := isOpen_lt hG_cont continuous_const
    obtain ⟨δ_G, hδG, hG_ball⟩ := (Metric.mem_nhds_iff (x := (y₀, v y₀, q))).mp
      (hG_open.mem_nhds (by change δ * v y₀ + H y₀ (p + q) < -ε; dsimp [ε]; linarith))
    obtain ⟨s, hs, hge⟩ := Filter.eventually_iff_exists_mem.mp hmin
    set s_lin := min (δ_G / 2) 1
    have hs_pos : 0 < s_lin := by positivity
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hs (hφ.isLittleO.bound (by positivity : 0 < s_lin / 2)))
    by_cases hv_top : v y₀ = M₀ / δ
    · have hq0 : q = 0 := by
        have h1 : IsLocalMin (fun z ↦ v y₀ - φ z) y₀ := by
          filter_upwards [hmin] with z hz
          have hle_z : v z ≤ v y₀ := by rw [hv_top]; exact hv_hi z
          change v y₀ - φ y₀ ≤ v z - φ z at hz; linarith
        have hz : (0 : (Fin d → ℝ) →L[ℝ] ℝ) - dotCLM q = 0 :=
          IsLocalMin.hasFDerivAt_eq_zero h1
            ((hasFDerivAt_const (𝕜 := ℝ) (v y₀) y₀).sub hφ)
        funext i
        have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hz
        rw [sub_apply, zero_apply, dotCLM_apply] at h
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, zero_sub, neg_eq_zero] at h
        exact h
      rw [hq0, add_zero, hv_top, show δ * (M₀ / δ) = M₀ by field_simp [hδ.ne']] at hneg
      linarith [(abs_le.mp (hH_bdd y₀)).1]
    have hgap_top : 0 < M₀ / δ - v y₀ := sub_pos.mpr (lt_of_le_of_ne (hv_hi y₀) hv_top)
    let r₀ := min (min (r₁ / 2) (δ_G / 4))
      (min (1 / 4 : ℝ) (min ((M₀ / δ - v y₀) / (4 * (hjNorm q + 2)))
        (δ_G / (4 * (hjNorm q + 2)))))
    have hr₀ : 0 < r₀ := by have := hjNorm_nonneg q; positivity
    let m' := min (s_lin * r₀ / 4) ((M₀ / δ - v y₀) / 4)
    have hm' : 0 < m' := by positivity
    let η' := m' / (2 * s_lin)
    have hη' : 0 < η' := by positivity
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦
      v y₀ + dotCLM q (x - y₀) - s_lin * Real.sqrt (hjNormSq (x - y₀) + η' ^ 2) + m'
    have hψ_cont : Continuous ψ :=
      ((continuous_const.add ((dotCLM q).continuous.comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_hjNormSq.comp (continuous_id.sub continuous_const)).add
            continuous_const)))).add continuous_const
    have hψ_fd : ∀ x, HasFDerivAt ψ
        (dotCLM (q - (s_lin / Real.sqrt (hjNormSq (x - y₀) + η' ^ 2)) • (x - y₀))) x := fun x ↦ by
      have h1 : HasFDerivAt (fun z ↦ v y₀ + dotCLM q (z - y₀)) (dotCLM q) x :=
        ((hasFDerivAt_const (𝕜 := ℝ) (v y₀) x).add
          ((dotCLM q).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) y₀ x))))
          |>.congr_fderiv (by ext w; simp [dotCLM_apply])
      have h2 := (hasFDerivAt_sqrt_hjNormSq_add y₀ hη' x).const_mul s_lin
      refine ((h1.sub h2).add (hasFDerivAt_const (𝕜 := ℝ) m' x)).congr_fderiv ?_
      ext w
      simp only [sub_apply, smul_apply, add_zero, smul_eq_mul,
        dotCLM_apply, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hψ_y₀ : v y₀ < ψ y₀ := by
      have h4 : Real.sqrt (hjNormSq (y₀ - y₀) + η' ^ 2) = η' := by
        simp [Real.sqrt_sq hη'.le]
      dsimp [ψ]; rw [h4]; simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      have hprod : s_lin * η' = m' / 2 := by dsimp [η']; field_simp [hs_pos.ne']
      linarith [hprod, hm']
    have hψ_lt_bdy : ∀ z, hjNorm (z - y₀) = r₀ → ψ z < v z := fun z hz ↦ by
      have hzb : z ∈ Metric.ball y₀ r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((norm_le_hjNorm (z - y₀)).trans_eq hz).trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
      have ⟨hzs, hzo⟩ := hball₁ hzb
      have h1 : v y₀ - φ y₀ ≤ v z - φ z := hge z hzs
      have h2 : -(s_lin / 2) * hjNorm (z - y₀) ≤ φ z - φ y₀ - dotCLM q (z - y₀) := by
        have habs : -(s_lin / 2 * ‖z - y₀‖) ≤ φ z - φ y₀ - dotCLM q (z - y₀) := by
          have hzo' : |φ z - φ y₀ - dotCLM q (z - y₀)| ≤ s_lin / 2 * ‖z - y₀‖ := by
            simpa [Real.norm_eq_abs] using hzo
          linarith [(abs_le.mp hzo').1]
        have h3 := mul_le_mul_of_nonneg_left (norm_le_hjNorm (z - y₀))
          (by positivity : 0 ≤ s_lin / 2)
        linarith [habs, h3]
      have h3 : hjNorm (z - y₀) ≤ Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg η'])
      have hm'_le : m' ≤ s_lin * r₀ / 4 := min_le_left _ _
      rw [hz] at h2 h3
      have hψ_def : ψ z = v y₀ + dotCLM q (z - y₀) -
          s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) + m' := rfl
      have h3' := mul_le_mul_of_nonneg_left h3 hs_pos.le
      rw [hψ_def]; linarith [h1, h2, h3', hm'_le, mul_pos hs_pos hr₀]
    have hψ_sub_ball : ∀ z, hjNorm (z - y₀) < r₀ →
        δ * ψ z + H z (p + (q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀))) ≤ 0 ∧
        ψ z ≤ M₀ / δ := fun z hz ↦ by
      have hdot : |dotCLM q (z - y₀)| ≤ hjNorm q * r₀ := by
        have := (abs_dotProduct_le_hjNorm q (z - y₀)).trans
          (mul_le_mul_of_nonneg_left hz.le (hjNorm_nonneg q))
        simpa [dotCLM_apply] using this
      have hq_dist : ‖(q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀)) - q‖ ≤
          s_lin := by
        have h1 := norm_le_hjNorm
          ((q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀)) - q)
        have h2 : (q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀)) - q =
            -((s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀)) := by abel
        have hd : 0 < Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) :=
          Real.sqrt_pos.mpr (by linarith [hjNormSq_nonneg (z - y₀), sq_pos_of_pos hη'])
        rw [h2, hjNorm_neg, hjNorm_smul, abs_of_pos (div_pos hs_pos hd)] at h1
        rw [h2]
        have h3 : hjNorm (z - y₀) ≤ Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg η'])
        exact calc ‖-((s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀))‖
            ≤ s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) * hjNorm (z - y₀) := h1
          _ = s_lin * (hjNorm (z - y₀) / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) := by ring
          _ ≤ s_lin * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd).mpr h3) hs_pos.le
          _ = s_lin := mul_one _
      have hψ_diff : |ψ z - v y₀| < δ_G := by
        have hsq_le : Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) ≤ hjNorm (z - y₀) + η' := by
          refine (Real.sqrt_le_sqrt ?_).trans_eq
            (Real.sqrt_sq (add_nonneg (hjNorm_nonneg _) hη'.le))
          rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg (z - y₀), hη']
        have hη'_le : s_lin * η' ≤ r₀ / 8 := by
          have hp1 : s_lin * η' = m' / 2 := by dsimp [η']; field_simp [hs_pos.ne']
          have hm'_le : m' ≤ s_lin * r₀ / 4 := min_le_left _ _
          have hs1 : s_lin ≤ 1 := min_le_right _ _
          nlinarith [hp1, hm'_le, hs1, hr₀]
        have hqr₀ : hjNorm q * r₀ < δ_G / 4 := by
          have hrq : r₀ ≤ δ_G / (4 * (hjNorm q + 2)) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have hmul := (le_div_iff₀
            (by have := hjNorm_nonneg q; positivity : 0 < 4 * (hjNorm q + 2))).mp hrq
          nlinarith [hmul, hjNorm_nonneg q, hr₀, hδG]
        have hm'_le : m' ≤ r₀ / 4 :=
          (min_le_left _ _).trans (by nlinarith [min_le_right (δ_G / 2) 1, hr₀])
        have hrδ : r₀ ≤ δ_G / 4 := (min_le_left _ _).trans (min_le_right _ _)
        have hs1 : s_lin ≤ 1 := min_le_right _ _
        have hdot_lo : -(hjNorm q * r₀) ≤ dotCLM q (z - y₀) := (abs_le.mp hdot).1
        have hdot_hi : dotCLM q (z - y₀) ≤ hjNorm q * r₀ := (abs_le.mp hdot).2
        have hsq_nn : 0 ≤ s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) := by positivity
        have hsq_hi : s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) ≤ r₀ + r₀ / 8 := by
          nlinarith [hsq_le, hz, hη'_le, hs1, hs_pos, hjNorm_nonneg (z - y₀)]
        have hψ_def : ψ z = v y₀ + dotCLM q (z - y₀) -
            s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) + m' := rfl
        rw [hψ_def, abs_lt]; constructor <;>
          linarith [hdot_lo, hdot_hi, hsq_nn, hsq_hi, hm'_le, hm', hrδ, hqr₀, hδG]
      have hmem : (z, ψ z, q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀)) ∈
          Metric.ball (y₀, v y₀, q) δ_G := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        refine max_lt ?_ (max_lt ?_ ?_)
        · rw [dist_eq_norm]
          have hr₀_lt : r₀ < δ_G := lt_of_le_of_lt
            ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [hδG])
          exact ((norm_le_hjNorm (z - y₀)).trans hz.le).trans_lt hr₀_lt
        · rwa [Real.dist_eq]
        · rw [dist_eq_norm]; exact hq_dist.trans_lt (by linarith [min_le_left (δ_G / 2) 1])
      have hG_lt : δ * ψ z + H z
          (p + (q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀))) < -ε :=
        hG_ball hmem
      refine ⟨by linarith only [hG_lt, hε], ?_⟩
      have hrM : r₀ ≤ (M₀ / δ - v y₀) / (4 * (hjNorm q + 2)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hdot_hi : hjNorm q * r₀ < (M₀ / δ - v y₀) / 4 := by
        have hmul := (le_div_iff₀
          (by have := hjNorm_nonneg q; positivity : 0 < 4 * (hjNorm q + 2))).mp hrM
        nlinarith [hmul, hjNorm_nonneg q, hr₀, hgap_top]
      have hm'_hi : m' ≤ (M₀ / δ - v y₀) / 4 := min_le_right _ _
      have hsq_nn : 0 ≤ s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) := by positivity
      have hψ_def : ψ z = v y₀ + dotCLM q (z - y₀) -
          s_lin * Real.sqrt (hjNormSq (z - y₀) + η' ^ 2) + m' := rfl
      rw [hψ_def]; linarith [(abs_le.mp hdot).2, hdot_hi, hm'_hi, hsq_nn, hgap_top]
    -- Disjointness of `ℤ^d` translates of `{z | hjNorm (z - y₀) ≤ r₀}` since `r₀ ≤ 1 / 4`.
    have hdisj : ∀ (x : Fin d → ℝ) (k₁ k₂ : Fin d → ℤ),
        hjNorm (x - (y₀ + fun i ↦ (k₁ i : ℝ))) ≤ r₀ →
        hjNorm (x - (y₀ + fun i ↦ (k₂ i : ℝ))) ≤ r₀ → k₁ = k₂ := fun x k₁ k₂ h1 h2 ↦ by
      funext i
      have hdiff : hjNorm ((fun j : Fin d ↦ (k₁ j : ℝ)) - (fun j ↦ (k₂ j : ℝ))) ≤ 2 * r₀ := by
        have heq : (fun j : Fin d ↦ (k₁ j : ℝ)) - (fun j ↦ (k₂ j : ℝ)) =
            (x - (y₀ + fun j ↦ (k₂ j : ℝ))) - (x - (y₀ + fun j ↦ (k₁ j : ℝ))) := by
          funext j; simp
        rw [heq]; exact (hjNorm_sub_le_add _ _).trans (by linarith)
      have hi : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := by
        have hcomp := (abs_le_norm_pi ((fun j : Fin d ↦ (k₁ j : ℝ)) -
            (fun j ↦ (k₂ j : ℝ))) i).trans ((norm_le_hjNorm _).trans hdiff)
        have hr₀_14 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [Pi.sub_apply] at hcomp; linarith
      have hlt : |k₁ i - k₂ i| < (1 : ℤ) := by
        exact_mod_cast (by simpa [Int.cast_abs, Int.cast_sub] using hi :
          |((k₁ i - k₂ i : ℤ) : ℝ)| < 1)
      rw [abs_lt] at hlt; omega
    classical
    let w_new : (Fin d → ℝ) → ℝ := fun x ↦
      if h : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      then max (v x) (ψ (x - fun i ↦ ((Classical.choose h) i : ℝ)))
      else v x
    have hw_eq_on_ball : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ),
        hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀ →
        w_new x = max (v x) (ψ (x - fun i ↦ (k i : ℝ))) := fun k x hx ↦ by
      have hex : ∃ k' : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k' i : ℝ))) < r₀ := ⟨k, hx⟩
      dsimp [w_new]; rw [dite_eq_left hex]
      have hk := hdisj x (Classical.choose hex) k (Classical.choose_spec hex).le hx.le
      rw [hk]
    have hw_eq_outside : ∀ x : Fin d → ℝ,
        (∀ k : Fin d → ℤ, r₀ ≤ hjNorm (x - (y₀ + fun i ↦ (k i : ℝ)))) →
        w_new x = v x := fun x hx ↦ by
      dsimp [w_new]; rw [dite_eq_right (by rintro ⟨k, hk⟩; linarith [hx k])]
    have hw_eq_near_bdy : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ),
        hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) = r₀ →
        ∀ᶠ z in 𝓝 x, w_new z = v z := fun k x hx ↦ by
      let z₀ := x - fun i ↦ (k i : ℝ)
      have hz₀ : hjNorm (z₀ - y₀) = r₀ := by
        have : z₀ - y₀ = x - (y₀ + fun i ↦ (k i : ℝ)) := by funext i; simp [z₀]; ring
        rwa [this]
      have hlt : ψ z₀ < v z₀ := hψ_lt_bdy z₀ hz₀
      have hopen1 : { z : Fin d → ℝ | ψ (z - fun i ↦ (k i : ℝ)) < v z } ∈ 𝓝 x := by
        refine (isOpen_lt (hψ_cont.comp (continuous_id.sub continuous_const)) hv_cont).mem_nhds ?_
        have hveq : v x = v z₀ := by
          have := hv_per z₀ k; dsimp only [z₀] at this; simpa [sub_add_cancel] using this
        change ψ z₀ < v x; rwa [hveq]
      have hopen2 : { z : Fin d → ℝ | hjNorm (z - (y₀ + fun i ↦ (k i : ℝ))) < 2 * r₀ } ∈ 𝓝 x :=
        hjNorm_sub_lt_of_norm_lt (by linarith)
      filter_upwards [hopen1, hopen2] with z hz1 hz2
      by_cases hkz : ∃ k' : Fin d → ℤ, hjNorm (z - (y₀ + fun i ↦ (k' i : ℝ))) < r₀
      · obtain ⟨k', hk'⟩ := hkz
        have heq_k : k' = k := by
          funext i
          have hdiff : hjNorm ((fun j : Fin d ↦ (k' j : ℝ)) - (fun j ↦ (k j : ℝ))) ≤ 3 * r₀ := by
            have heq : (fun j : Fin d ↦ (k' j : ℝ)) - (fun j ↦ (k j : ℝ)) =
                (z - (y₀ + fun j ↦ (k j : ℝ))) - (z - (y₀ + fun j ↦ (k' j : ℝ))) := by
              funext j; simp
            rw [heq]; exact (hjNorm_sub_le_add _ _).trans (by linarith only [hk', hz2])
          have hi : |(k' i : ℝ) - (k i : ℝ)| < 1 := by
            have hcomp := (abs_le_norm_pi ((fun j : Fin d ↦ (k' j : ℝ)) -
                (fun j ↦ (k j : ℝ))) i).trans ((norm_le_hjNorm _).trans hdiff)
            have hr₀_14 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
            dsimp only [Pi.sub_apply] at hcomp; linarith
          have hlt_i : |k' i - k i| < (1 : ℤ) := by
            exact_mod_cast (by simpa [Int.cast_abs, Int.cast_sub] using hi :
              |((k' i - k i : ℤ) : ℝ)| < 1)
          rw [abs_lt] at hlt_i; omega
        subst k'; rw [hw_eq_on_ball k z hk', max_eq_left hz1.le]
      · exact hw_eq_outside z (fun k' ↦ le_of_not_gt fun hlt' ↦ hkz ⟨k', hlt'⟩)
    have hw_cont : Continuous w_new := continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases h1 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      · obtain ⟨k, hk⟩ := h1
        exact (hv_cont.max (hψ_cont.comp (continuous_id.sub continuous_const))).continuousAt.congr
          (Filter.eventually_of_mem (hjNorm_sub_lt_of_norm_lt hk) fun z hz ↦
            (hw_eq_on_ball k z hz).symm)
      · by_cases h2 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) = r₀
        · obtain ⟨k, hk⟩ := h2
          exact hv_cont.continuousAt.congr ((hw_eq_near_bdy k x hk).mono fun _ h ↦ h.symm)
        · -- Strictly outside every closed ball of radius `r₀`: find a neighborhood avoiding all!
          have hgt_all : ∀ k : Fin d → ℤ, r₀ < hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) := fun k ↦
            lt_of_le_of_ne (le_of_not_gt fun h ↦ h1 ⟨k, h⟩) (fun heq ↦ h2 ⟨k, heq.symm⟩)
          let k₀ : Fin d → ℤ := fun i ↦ ⌊x i - y₀ i⌋
          -- Finite set of nearby integer shifts `{k | ∀ i, |k i - k₀ i| ≤ 2}`!
          let F : Finset (Fin d → ℤ) :=
            Fintype.piFinset fun i : Fin d ↦ Finset.Icc (k₀ i - 2) (k₀ i + 2)
          let ρ := min (1 / 4 : ℝ) (if hF : F.Nonempty then
            (F.inf' hF fun k ↦ hjNorm (x - (y₀ + fun i ↦ (k i : ℝ)))) - r₀ else 1 / 4)
          have hρ : 0 < ρ := by
            refine lt_min (by norm_num) ?_
            split_ifs with hF
            · rw [sub_pos]; exact (Finset.lt_inf'_iff hF).mpr fun k _ ↦ hgt_all k
            · norm_num
          have hnhd : { z : Fin d → ℝ | hjNorm (z - x) < ρ } ∈ 𝓝 x :=
            hjNorm_sub_lt_of_norm_lt (by simpa [hjNorm_zero] using hρ)
          exact hv_cont.continuousAt.congr (Filter.eventually_of_mem hnhd fun z hz ↦ by
            refine (hw_eq_outside z fun k ↦ ?_).symm
            by_cases hkF : k ∈ F
            · have hFne : F.Nonempty := ⟨k, hkF⟩
              have hinf := Finset.inf'_le (fun k' ↦ hjNorm (x - (y₀ + fun i ↦ (k' i : ℝ)))) hkF
              have hρ_le : ρ ≤ hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) - r₀ := by
                have h1' : ρ ≤ (if hF : F.Nonempty then
                    (F.inf' hF fun k' ↦ hjNorm (x - (y₀ + fun i ↦ (k' i : ℝ)))) - r₀
                    else 1 / 4) := min_le_right _ _
                rw [dite_eq_left hFne] at h1'
                linarith only [h1', hinf]
              have htri := hjNorm_sub_triangle x z (y₀ + fun i ↦ (k i : ℝ))
              rw [hjNorm_sub_comm x z] at htri
              have hz' : hjNorm (z - x) < ρ := hz
              linarith only [hρ_le, htri, hz']
            · have : ∃ i : Fin d, k i < k₀ i - 2 ∨ k₀ i + 2 < k i := by
                by_contra hall; push Not at hall
                exact hkF (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
              obtain ⟨i, hi⟩ := this
              have hf1 := Int.floor_le (x i - y₀ i)
              have hf2 := Int.lt_floor_add_one (x i - y₀ i)
              have hzx : |z i - x i| < 1 / 4 :=
                (abs_le_norm_pi (z - x) i).trans_lt
                  ((norm_le_hjNorm (z - x)).trans_lt (hz.trans_le (min_le_left _ _)))
              have hcomp : r₀ ≤ |z i - (y₀ i + (k i : ℝ))| := by
                have hr₀_14 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
                rcases hi with hlt | hgt
                · have : (k i : ℝ) ≤ (k₀ i : ℝ) - 3 := by
                    exact_mod_cast (show k i ≤ k₀ i - 3 by omega)
                  rw [abs_of_nonneg (by linarith [(abs_lt.mp hzx).1])]; linarith [(abs_lt.mp hzx).1]
                · have : (k₀ i : ℝ) + 3 ≤ (k i : ℝ) := by
                    exact_mod_cast (show k₀ i + 3 ≤ k i by omega)
                  rw [abs_of_nonpos (by linarith [(abs_lt.mp hzx).2])]; linarith [(abs_lt.mp hzx).2]
              exact hcomp.trans ((abs_le_norm_pi
                (z - (y₀ + fun j : Fin d ↦ (k j : ℝ))) i).trans (norm_le_hjNorm _)))
    have hw_per : IsPeriodicZd w_new := fun x m ↦ by
      by_cases h1 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      · obtain ⟨k, hk⟩ := h1
        have hkm : hjNorm ((x + fun i ↦ (m i : ℝ)) - (y₀ + fun i ↦ ((k + m) i : ℝ))) < r₀ := by
          have : (x + fun i ↦ (m i : ℝ)) - (y₀ + fun i ↦ ((k + m) i : ℝ)) =
              x - (y₀ + fun i ↦ (k i : ℝ)) := by
            funext i; dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
          rwa [this]
        rw [hw_eq_on_ball (k + m) _ hkm, hw_eq_on_ball k x hk, hv_per x m]
        congr 1; congr 1; funext i; dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
      · rw [hw_eq_outside _ fun k ↦ by
          have heq : (x + fun i ↦ (m i : ℝ)) - (y₀ + fun i ↦ (k i : ℝ)) =
              x - (y₀ + fun i ↦ ((k - m) i : ℝ)) := by
            funext i; dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
          rw [heq]; exact le_of_not_gt fun h ↦ h1 ⟨k - m, h⟩]
        rw [hw_eq_outside x fun k ↦ le_of_not_gt fun h ↦ h1 ⟨k, h⟩, hv_per x m]
    have hw_lo : ∀ x, -M₀ / δ ≤ w_new x := fun x ↦ by
      by_cases h1 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      · obtain ⟨k, hk⟩ := h1; rw [hw_eq_on_ball k x hk]
        exact (hv_lo x).trans (le_max_left _ _)
      · rw [hw_eq_outside x fun k ↦ le_of_not_gt fun h ↦ h1 ⟨k, h⟩]; exact hv_lo x
    have hw_hi : ∀ x, w_new x ≤ M₀ / δ := fun x ↦ by
      by_cases h1 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      · obtain ⟨k, hk⟩ := h1; rw [hw_eq_on_ball k x hk]
        refine max_le (hv_hi x) (hψ_sub_ball (x - fun i ↦ (k i : ℝ)) ?_).2
        have : x - (fun i ↦ (k i : ℝ)) - y₀ = x - (y₀ + fun i ↦ (k i : ℝ)) := by
          funext i; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
        rwa [this]
      · rw [hw_eq_outside x fun k ↦ le_of_not_gt fun h ↦ h1 ⟨k, h⟩]; exact hv_hi x
    have hw_sub : IsViscSub (fun y r q ↦ δ * r + H y (p + q)) w_new := by
      intro x φ' q' hφ' hmax'
      by_cases h1 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) < r₀
      · obtain ⟨k, hk⟩ := h1
        have hloc_max : IsLocalMax (fun z ↦ max (v z) (ψ (z - fun i ↦ (k i : ℝ))) - φ' z) x := by
          filter_upwards [hmax', hjNorm_sub_lt_of_norm_lt hk] with z hz1 hz2
          rwa [← hw_eq_on_ball k z hz2, ← hw_eq_on_ball k x hk]
        rw [hw_eq_on_ball k x hk]
        by_cases hle : ψ (x - fun i ↦ (k i : ℝ)) ≤ v x
        · rw [max_eq_left hle]
          refine hv_sub x φ' q' hφ' ?_
          filter_upwards [hloc_max] with z hz
          rw [max_eq_left hle] at hz; linarith [le_max_left (v z) (ψ (z - fun i ↦ (k i : ℝ)))]
        · push Not at hle
          rw [max_eq_right hle.le]
          have hmax_ψ : IsLocalMax (fun z ↦ ψ (z - fun i ↦ (k i : ℝ)) - φ' z) x := by
            filter_upwards [hloc_max] with z hz
            rw [max_eq_right hle.le] at hz
            linarith [le_max_right (v z) (ψ (z - fun i ↦ (k i : ℝ)))]
          let z := x - fun i ↦ (k i : ℝ)
          have hψ_shift := (hψ_fd z).comp x
            ((hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) (fun i ↦ (k i : ℝ)) x))
          have hq'_eq : q' =
              q - (s_lin / Real.sqrt (hjNormSq (z - y₀) + η' ^ 2)) • (z - y₀) := by
            have hzero := IsLocalMax.hasFDerivAt_eq_zero hmax_ψ (hψ_shift.sub hφ')
            funext i
            have h := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
            rw [sub_apply, ContinuousLinearMap.comp_apply, sub_apply,
              ContinuousLinearMap.id_apply, zero_apply, sub_zero,
              dotCLM_apply, dotCLM_apply] at h
            simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
            rw [zero_apply] at h
            dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
            linarith
          have hz_lt : hjNorm (z - y₀) < r₀ := by
            have : z - y₀ = x - (y₀ + fun i ↦ (k i : ℝ)) := by
              funext i; dsimp only [z, Pi.add_apply, Pi.sub_apply]; ring
            rwa [this]
          have hper_eq : H x (p + q') = H z (p + q') := by
            have h0 := hH_per (p + q') z k
            have hx_eq : z + (fun i ↦ (k i : ℝ)) = x := by
              funext i; dsimp only [z, Pi.add_apply, Pi.sub_apply]; ring
            rwa [hx_eq] at h0
          dsimp only; rw [hper_eq, hq'_eq]; exact (hψ_sub_ball z hz_lt).1
      · by_cases h2 : ∃ k : Fin d → ℤ, hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) = r₀
        · obtain ⟨k, hk⟩ := h2
          have hev := hw_eq_near_bdy k x hk
          rw [hev.self_of_nhds]
          refine hv_sub x φ' q' hφ' ?_
          filter_upwards [hmax', hev] with z hz1 hz2
          rwa [hz2, hev.self_of_nhds] at hz1
        · -- Strictly outside every ball: `w_new = v` on a neighborhood of `x`.
          let k₀ : Fin d → ℤ := fun i ↦ ⌊x i - y₀ i⌋
          let F : Finset (Fin d → ℤ) :=
            Fintype.piFinset fun i : Fin d ↦ Finset.Icc (k₀ i - 2) (k₀ i + 2)
          let ρ := min (1 / 4 : ℝ) (if hF : F.Nonempty then
            (F.inf' hF fun k ↦ hjNorm (x - (y₀ + fun i ↦ (k i : ℝ)))) - r₀ else 1 / 4)
          have hρ : 0 < ρ := by
            refine lt_min (by norm_num) ?_
            split_ifs with hF
            · rw [sub_pos]; exact (Finset.lt_inf'_iff hF).mpr fun k _ ↦
                lt_of_le_of_ne (le_of_not_gt fun h ↦ h1 ⟨k, h⟩) (fun heq ↦ h2 ⟨k, heq.symm⟩)
            · norm_num
          have hev : ∀ᶠ z in 𝓝 x, w_new z = v z :=
            Filter.eventually_of_mem
              (hjNorm_sub_lt_of_norm_lt (x := x) (x₀ := x) (r := ρ)
                (by simpa [hjNorm_zero] using hρ))
              fun z hz ↦ hw_eq_outside z fun k ↦ by
                by_cases hkF : k ∈ F
                · have hFne : F.Nonempty := ⟨k, hkF⟩
                  have hinf := Finset.inf'_le (fun k' ↦ hjNorm (x - (y₀ + fun i ↦ (k' i : ℝ)))) hkF
                  have hρ_le : ρ ≤ hjNorm (x - (y₀ + fun i ↦ (k i : ℝ))) - r₀ := by
                    have h1' : ρ ≤ (if hF : F.Nonempty then
                        (F.inf' hF fun k' ↦ hjNorm (x - (y₀ + fun i ↦ (k' i : ℝ)))) - r₀
                        else 1 / 4) := min_le_right _ _
                    rw [dite_eq_left hFne] at h1'
                    linarith only [h1', hinf]
                  have htri := hjNorm_sub_triangle x z (y₀ + fun i ↦ (k i : ℝ))
                  rw [hjNorm_sub_comm x z] at htri
                  have hz' : hjNorm (z - x) < ρ := hz
                  linarith only [hρ_le, htri, hz']
                · have : ∃ i : Fin d, k i < k₀ i - 2 ∨ k₀ i + 2 < k i := by
                    by_contra hall; push Not at hall
                    exact hkF (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
                  obtain ⟨i, hi⟩ := this
                  have hf1 := Int.floor_le (x i - y₀ i)
                  have hf2 := Int.lt_floor_add_one (x i - y₀ i)
                  have hzx : |z i - x i| < 1 / 4 :=
                    (abs_le_norm_pi (z - x) i).trans_lt
                      ((norm_le_hjNorm (z - x)).trans_lt (hz.trans_le (min_le_left _ _)))
                  have hcomp : r₀ ≤ |z i - (y₀ i + (k i : ℝ))| := by
                    have hr₀_14 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
                    rcases hi with hlt | hgt
                    · have : (k i : ℝ) ≤ (k₀ i : ℝ) - 3 := by
                        exact_mod_cast (show k i ≤ k₀ i - 3 by omega)
                      rw [abs_of_nonneg (by linarith [(abs_lt.mp hzx).1])]
                      linarith [(abs_lt.mp hzx).1]
                    · have : (k₀ i : ℝ) + 3 ≤ (k i : ℝ) := by
                        exact_mod_cast (show k₀ i + 3 ≤ k i by omega)
                      rw [abs_of_nonpos (by linarith [(abs_lt.mp hzx).2])]
                      linarith [(abs_lt.mp hzx).2]
                  exact hcomp.trans ((abs_le_norm_pi
                    (z - (y₀ + fun j : Fin d ↦ (k j : ℝ))) i).trans (norm_le_hjNorm _))
          rw [hev.self_of_nhds]
          refine hv_sub x φ' q' hφ' ?_
          filter_upwards [hmax', hev] with z hz1 hz2
          rwa [hz2, hev.self_of_nhds] at hz1
    have hw_mem : w_new ∈ admiss := ⟨hw_cont, hw_per, hw_lo, hw_hi, hw_sub⟩
    have hcontra : w_new y₀ ≤ v y₀ := hle_v w_new hw_mem y₀
    have hgt : v y₀ < w_new y₀ := by
      have h0 : hjNorm (y₀ - (y₀ + fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ))) < r₀ := by
        have heq0 : y₀ - (y₀ + fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
          funext i; dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; push_cast; ring
        rw [heq0, hjNorm_zero]; exact hr₀
      rw [hw_eq_on_ball 0 y₀ h0]
      have hψ0 : ψ (y₀ - fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = ψ y₀ := by
        congr 1; funext i; dsimp only [Pi.sub_apply, Pi.zero_apply]; push_cast; ring
      rw [hψ0]; exact hψ_y₀.trans_le (le_max_right _ _)
    linarith only [hcontra, hgt]
  exact ⟨v, hv_cont, hv_per, hv_bdd, hv_lip, hv_cont, hv_sub, hv_sup⟩

end LPVDiscountedPerron

/-! ## Section 4: LPV (1987) Ergodic Cell Problem via Arzelà–Ascoli & Properties of `lpvEffHam` -/

section LPVErgodicCell

variable {d : ℕ}

/-- **Uniqueness of the Ergodic Constant (LPV 1987):**
if `(c₁, w₁)` and `(c₂, w₂)` are ANY two `ℤ^d`-periodic continuous viscosity solutions of
`H(y, p + Dw) - c = 0` (with at least one Lipschitz in `hjNorm`), then **`c₁ = c₂`**.
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987 "Chapter VI, Uniqueness of the ergodic constant"
  (relation := adapted)]
theorem lpv_ergodic_const_unique {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {c₁ c₂ L : ℝ} {w₁ w₂ : (Fin d → ℝ) → ℝ}
    (hL : 0 ≤ L) (hH_cont : Continuous (Function.uncurry H))
    (hw₁_cont : Continuous w₁) (hw₂_cont : Continuous w₂)
    (hw₁_per : IsPeriodicZd w₁) (hw₂_per : IsPeriodicZd w₂)
    (hlip : (∀ x y, |w₁ x - w₁ y| ≤ L * hjNorm (x - y)) ∨
      (∀ x y, |w₂ x - w₂ y| ≤ L * hjNorm (x - y)))
    (hsub₁ : IsViscSub (fun y _ q ↦ H y (p + q) - c₁) w₁)
    (hsup₂ : IsViscSuper (fun y _ q ↦ H y (p + q) - c₂) w₂)
    (hsup₁ : IsViscSuper (fun y _ q ↦ H y (p + q) - c₁) w₁)
    (hsub₂ : IsViscSub (fun y _ q ↦ H y (p + q) - c₂) w₂) :
    c₁ = c₂ := by
  have hle : ∀ {ca cb : ℝ} {wa wb : (Fin d → ℝ) → ℝ},
      Continuous wa → Continuous wb → IsPeriodicZd wa → IsPeriodicZd wb →
      ((∀ x y, |wa x - wa y| ≤ L * hjNorm (x - y)) ∨
        (∀ x y, |wb x - wb y| ≤ L * hjNorm (x - y))) →
      IsViscSub (fun y _ q ↦ H y (p + q) - ca) wa →
      IsViscSuper (fun y _ q ↦ H y (p + q) - cb) wb → cb ≤ ca := by
    intro ca cb wa wb hca hcb hpa hpb hlp hsa hsb
    obtain ⟨Ba, hBa_nn, ha_bdd⟩ := hpa.exists_abs_le hca
    obtain ⟨Bb, hBb_nn, hb_bdd⟩ := hpb.exists_abs_le hcb
    set M := Ba + Bb
    have hstep : ∀ δ > 0, cb - ca ≤ 2 * δ * M := fun δ hδ ↦ by
      have hcmp := comparison_discounted_periodic
        (H := fun y q ↦ H y (p + q)) (u := wa) (v := wb)
        (f₁ := fun _ ↦ ca + δ * Ba) (f₂ := fun _ ↦ cb - δ * Bb)
        (δ := δ) (L := L) (M_f := ca - cb + δ * M) hδ hL
        (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
        hca hcb hpa hpb hlp
        (fun y φ q hφ hmax ↦ by
          have h0 := hsa y φ q hφ hmax
          have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (ha_bdd y)).2 hδ.le
          linarith)
        (fun y φ q hφ hmin ↦ by
          have h0 := hsb y φ q hφ hmin
          have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hb_bdd y)).1 hδ.le
          linarith)
        (fun _ _ ↦ by dsimp [M]; ring_nf; exact le_rfl) 0
      have h1 : -M ≤ wa 0 - wb 0 := by linarith [(abs_le.mp (ha_bdd 0)).1, (abs_le.mp (hb_bdd 0)).2]
      have h2 := (le_div_iff₀ hδ).mp (h1.trans hcmp)
      linarith
    by_contra hlt; push Not at hlt
    have hM_nn : 0 ≤ M := by positivity
    have h := hstep ((cb - ca) / (4 * (M + 1))) (by positivity)
    have : 2 * ((cb - ca) / (4 * (M + 1))) * M < cb - ca := by
      have hpos : 0 < 4 * (M + 1) := by positivity
      have := (div_mul_eq_mul_div (cb - ca) (4 * (M + 1)) M)
      nlinarith [div_mul_cancel₀ (cb - ca) hpos.ne']
    linarith
  exact le_antisymm
    (hle hw₂_cont hw₁_cont hw₂_per hw₁_per hlip.symm hsub₂ hsup₁)
    (hle hw₁_cont hw₂_cont hw₁_per hw₂_per hlip hsub₁ hsup₂)

/-- **Unconditional LPV (1987) Ergodic Cell Problem via Arzelà–Ascoli:**
ZERO `hcorr`, ALL `d : ℕ`! Extracts a uniformly convergent subsequence of `w_δ := v_δ - v_δ 0`
and `c_δ := -δ * v_δ 0` as `δ → 0⁺` to produce a `ℤ^d`-periodic `L`-Lipschitz viscosity solution
`(c, w)` of `H(y, p + Dw) - c = 0` with `|c| ≤ M₀` and `∀ y, |w y| ≤ L * √d`.
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987 "Chapter VI, Lions-Papanicolaou-Varadhan ergodic cell problem"
  (relation := adapted)]
theorem lpv_cell_problem_exists {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {M₀ L : ℝ}
    (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_bdd : ∀ y, |H y p| ≤ M₀)
    (hcoerc : ∀ y q, H y (p + q) ≤ M₀ → hjNorm q ≤ L) :
    ∃ (c : ℝ) (w : (Fin d → ℝ) → ℝ),
      |c| ≤ M₀ ∧ Continuous w ∧ IsPeriodicZd w ∧
      (∀ y, |w y| ≤ L * Real.sqrt (d : ℝ)) ∧
      (∀ x y, |w x - w y| ≤ L * hjNorm (x - y)) ∧
      IsViscSol (fun y _ q ↦ H y (p + q) - c) w := by
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hex : ∀ k : ℕ, ∃ v : (Fin d → ℝ) → ℝ,
      Continuous v ∧ IsPeriodicZd v ∧ (∀ y, |δseq k * v y| ≤ M₀) ∧
      (∀ x y, |v x - v y| ≤ L * hjNorm (x - y)) ∧
      IsViscSol (fun y r q ↦ δseq k * r + H y (p + q)) v := fun k ↦
    lpv_discounted_exists (hδ_pos k) hM₀ hL hH_cont hH_per hH_bdd hcoerc
  choose vk hvk_cont hvk_per hvk_bdd hvk_lip hvk_sol using hex
  let wk : ℕ → (Fin d → ℝ) → ℝ := fun k y ↦ vk k y - vk k 0
  let ck : ℕ → ℝ := fun k ↦ -(δseq k * vk k 0)
  have hck_mem : ∀ k, ck k ∈ Icc (-M₀) M₀ := fun k ↦
    ⟨by linarith [(abs_le.mp (hvk_bdd k 0)).2], by linarith [(abs_le.mp (hvk_bdd k 0)).1]⟩
  have hwk_per : ∀ k, IsPeriodicZd (wk k) := fun k y m ↦ by dsimp [wk]; rw [hvk_per k y m]
  have hwk_lip : ∀ k x y, |wk k x - wk k y| ≤ L * hjNorm (x - y) := fun k x y ↦ by
    dsimp [wk]; rw [show vk k x - vk k 0 - (vk k y - vk k 0) = vk k x - vk k y by ring]
    exact hvk_lip k x y
  have hwk_bdd : ∀ k y, |wk k y| ≤ L * Real.sqrt (d : ℝ) := fun k y ↦ by
    rw [← (hwk_per k).eq_fract y]
    have h1 := hwk_lip k (fun i ↦ Int.fract (y i)) 0
    have h0 : wk k 0 = 0 := by simp [wk]
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hjNorm_fract_le y) hL)
  let : CompactSpace ↥(unitCube d) := isCompact_iff_compactSpace.mp (isCompact_unitCube d)
  let bcf : ℕ → (↥(unitCube d) →ᵇ ℝ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y ↦ wk k y.1, (hvk_cont k |>.sub continuous_const).comp continuous_subtype_val⟩
  let A : Set (↥(unitCube d) →ᵇ ℝ) := range bcf
  have hA_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli
      (Icc (-(L * Real.sqrt (d : ℝ))) (L * Real.sqrt (d : ℝ))) isCompact_Icc A
      (by rintro _ y ⟨k, rfl⟩; exact abs_le.mp (hwk_bdd k y.1))
      (fun y ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ by
        refine ⟨ε / (L * Real.sqrt (d : ℝ) + 1), by positivity, fun z hz ⟨f, hf⟩ ↦ ?_⟩
        obtain ⟨k, rfl⟩ := hf
        rw [Real.dist_eq]
        simp only [bcf, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk]
        have h1 := (hwk_lip k z.1 y.1).trans
          (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL)
        have hd : ‖z.1 - y.1‖ < ε / (L * Real.sqrt (d : ℝ) + 1) := by
          simpa [Subtype.dist_eq, dist_eq_norm] using hz
        have hpos : 0 < L * Real.sqrt (d : ℝ) + 1 := by positivity
        have h1' : |wk k z.1 - wk k y.1| ≤ L * Real.sqrt (d : ℝ) * ‖z.1 - y.1‖ :=
          h1.trans_eq (by ring)
        have h2 := (lt_div_iff₀ hpos).mp hd
        rw [abs_sub_comm]
        calc |wk k z.1 - wk k y.1|
            ≤ L * Real.sqrt (d : ℝ) * ‖z.1 - y.1‖ := h1'
          _ ≤ (L * Real.sqrt (d : ℝ) + 1) * ‖z.1 - y.1‖ := by
              nlinarith [norm_nonneg (z.1 - y.1)]
          _ < ε := by linarith [h2])
  obtain ⟨c, hc_mem, φ₁, hφ₁_mono, hc_tend⟩ := isCompact_Icc.tendsto_subseq hck_mem
  obtain ⟨w_bcf, _, φ₂, hφ₂_mono, hw_tend⟩ :=
    hA_compact.tendsto_subseq (fun k ↦ subset_closure ⟨φ₁ k, rfl⟩)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hc_lim : Tendsto (fun k ↦ ck (ψ k)) atTop (𝓝 c) := hc_tend.comp hφ₂_mono.tendsto_atTop
  have hδ_ψ : Tendsto (fun k ↦ δseq (ψ k)) atTop (𝓝 0) := hδ_lim.comp hψ_mono.tendsto_atTop
  let w : (Fin d → ℝ) → ℝ := fun y ↦ w_bcf ⟨fun i ↦ Int.fract (y i),
    fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have hw_unif_all : ∀ ε > 0, ∀ᶠ k in atTop, ∀ y : Fin d → ℝ, |wk (ψ k) y - w y| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_tend ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk y ↦ ?_⟩
    rw [← (hwk_per (ψ k)).eq_fract y]
    let y_sub : ↥(unitCube d) := ⟨fun i ↦ Int.fract (y i),
      fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    have hpt : dist (bcf (ψ k) y_sub) (w_bcf y_sub) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist y_sub).trans_lt (hN k hk)
    simpa [Real.dist_eq, bcf, w, y_sub] using hpt
  have hw_per : IsPeriodicZd w := fun y m ↦ by
    dsimp [w]; congr 2; funext i; exact Int.fract_add_intCast (y i) (m i)
  have hw_lip : ∀ x y, |w x - w y| ≤ L * hjNorm (x - y) := fun x y ↦ by
    have hlim : Tendsto (fun k ↦ |wk (ψ k) x - wk (ψ k) y|) atTop (𝓝 |w x - w y|) :=
      ((Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw_unif_all ε hε)
        exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk x⟩).sub
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw_unif_all ε hε)
        exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk y⟩)).abs
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hwk_lip (ψ k) x y)
  have hw_cont : Continuous w := by
    refine Metric.continuous_iff.mpr fun y ε hε ↦
      ⟨ε / (L * Real.sqrt (d : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    have h1 := (hw_lip x y).trans (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL)
    nlinarith [(lt_div_iff₀ (by positivity : 0 < L * Real.sqrt (d : ℝ) + 1)).mp hx,
      norm_nonneg (x - y)]
  have hw_bdd : ∀ y, |w y| ≤ L * Real.sqrt (d : ℝ) := fun y ↦ by
    have hlim : Tendsto (fun k ↦ |wk (ψ k) y|) atTop (𝓝 |w y|) :=
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw_unif_all ε hε)
        exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk y⟩).abs
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hwk_bdd (ψ k) y)
  let G : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ := fun y _ q ↦ H y (p + q) - c
  let Gk : ℕ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ :=
    fun k y r q ↦ δseq (ψ k) * r + H y (p + q) - ck (ψ k)
  have hG_cont : Continuous (fun p' : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ G p'.1 p'.2.1 p'.2.2) :=
    (hH_cont.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.comp continuous_snd)))).sub continuous_const
  have hG_unif : ∀ (K : Set ((Fin d → ℝ) × ℝ × (Fin d → ℝ))), IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ p' ∈ K, |Gk k p'.1 p'.2.1 p'.2.2 - G p'.1 p'.2.1 p'.2.2| < ε := by
    intro K hK ε hε
    obtain ⟨B_K, hBK⟩ := hK.exists_bound_of_continuousOn
      (continuous_fst.comp continuous_snd).continuousOn
    have hB_nn : 0 ≤ max B_K 0 := le_max_right _ _
    have hε1 : 0 < ε / (2 * (max B_K 0 + 1)) := by positivity
    filter_upwards [hδ_ψ.eventually (Metric.ball_mem_nhds (0 : ℝ) hε1),
      hc_lim.eventually (Metric.ball_mem_nhds c (by positivity : 0 < ε / 2))] with k hδk hck p' hp'
    have hr : |p'.2.1| ≤ max B_K 0 := by
      have h1 := hBK p' hp'; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
    have hδ_lt : δseq (ψ k) < ε / (2 * (max B_K 0 + 1)) := by
      have h1 : dist (δseq (ψ k)) 0 < ε / (2 * (max B_K 0 + 1)) := hδk
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (ψ k))] at h1
    have hc_lt : |ck (ψ k) - c| < ε / 2 := by
      have h1 : dist (ck (ψ k)) c < ε / 2 := hck
      rwa [Real.dist_eq] at h1
    have hprod : |δseq (ψ k) * p'.2.1| < ε / 2 := by
      rw [abs_mul, abs_of_pos (hδ_pos (ψ k))]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (max B_K 0 + 1))).mp hδ_lt
      nlinarith [hδ_pos (ψ k)]
    dsimp [Gk, G]
    have heq : δseq (ψ k) * p'.2.1 + H p'.1 (p + p'.2.2) - ck (ψ k) -
        (H p'.1 (p + p'.2.2) - c) = δseq (ψ k) * p'.2.1 - (ck (ψ k) - c) := by ring
    rw [heq]; linarith [abs_sub (δseq (ψ k) * p'.2.1) (ck (ψ k) - c)]
  have hwk_sub : ∀ k, IsViscSub (Gk k) (wk (ψ k)) := fun k y₀ φ q hφ hmax ↦ by
    have hφ' : HasFDerivAt (fun y ↦ φ y + vk (ψ k) 0) (dotCLM q) y₀ :=
      (hφ.add (hasFDerivAt_const (𝕜 := ℝ) (vk (ψ k) 0) y₀)).congr_fderiv (by ext w; simp)
    have h0 := (hvk_sol (ψ k)).2.1 y₀ (fun y ↦ φ y + vk (ψ k) 0) q hφ'
      (by filter_upwards [hmax] with y hy; dsimp [wk] at hy; linarith)
    dsimp [Gk, wk, ck]; linarith
  have hwk_sup : ∀ k, IsViscSuper (Gk k) (wk (ψ k)) := fun k y₀ φ q hφ hmin ↦ by
    have hφ' : HasFDerivAt (fun y ↦ φ y + vk (ψ k) 0) (dotCLM q) y₀ :=
      (hφ.add (hasFDerivAt_const (𝕜 := ℝ) (vk (ψ k) 0) y₀)).congr_fderiv (by ext w; simp)
    have h0 := (hvk_sol (ψ k)).2.2 y₀ (fun y ↦ φ y + vk (ψ k) 0) q hφ'
      (by filter_upwards [hmin] with y hy; dsimp [wk] at hy; linarith)
    dsimp [Gk, wk, ck]; linarith
  have hw_sub := viscSub_stability_uniform hG_cont hw_cont
    (fun k ↦ (hvk_cont (ψ k)).sub continuous_const) hwk_sub
    (fun K _ ε hε ↦ (hw_unif_all ε hε).mono fun k hk x _ ↦ hk x) hG_unif
  have hw_sup := viscSuper_stability_uniform hG_cont hw_cont
    (fun k ↦ (hvk_cont (ψ k)).sub continuous_const) hwk_sup
    (fun K _ ε hε ↦ (hw_unif_all ε hε).mono fun k hk x _ ↦ hk x) hG_unif
  exact ⟨c, w, abs_le.mpr hc_mem, hw_cont, hw_per, hw_bdd, hw_lip, hw_cont, hw_sub, hw_sup⟩

/-- Canonical LPV effective Hamiltonian `H̄(p)` defined unconditionally for every continuous
`ℤ^d`-periodic coercive Hamiltonian (zero `hcorr`, uniquely determined by
`lpv_ergodic_const_unique`). -/
noncomputable def lpvEffHam (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (p : Fin d → ℝ) : ℝ :=
  letI := Classical.propDecidable
  if h : ∃ c : ℝ, ∃ w : (Fin d → ℝ) → ℝ, ∃ L ≥ (0 : ℝ),
      Continuous w ∧ IsPeriodicZd w ∧ (∀ x y, |w x - w y| ≤ L * hjNorm (x - y)) ∧
      IsViscSol (fun y _ q ↦ H y (p + q) - c) w
  then Classical.choose h
  else 0

/-- Characterization theorem: ANY `ℤ^d`-periodic Lipschitz viscosity corrector `(c, w)` for
`H(y, p + Dw) - c = 0` satisfies **`lpvEffHam H p = c`**! -/
theorem lpvEffHam_eq_of_corrector {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {c L : ℝ} {w : (Fin d → ℝ) → ℝ}
    (hL : 0 ≤ L) (hH_cont : Continuous (Function.uncurry H))
    (hw_cont : Continuous w) (hw_per : IsPeriodicZd w)
    (hw_lip : ∀ x y, |w x - w y| ≤ L * hjNorm (x - y))
    (hsol : IsViscSol (fun y _ q ↦ H y (p + q) - c) w) :
    lpvEffHam H p = c := by
  have hex : ∃ c' : ℝ, ∃ w' : (Fin d → ℝ) → ℝ, ∃ L' ≥ (0 : ℝ),
      Continuous w' ∧ IsPeriodicZd w' ∧ (∀ x y, |w' x - w' y| ≤ L' * hjNorm (x - y)) ∧
      IsViscSol (fun y _ q ↦ H y (p + q) - c') w' :=
    ⟨c, w, L, hL, hw_cont, hw_per, hw_lip, hsol⟩
  dsimp [lpvEffHam]; rw [dite_eq_left hex]
  obtain ⟨w', L', hL', hw'_cont, hw'_per, hw'_lip, hsol'⟩ := Classical.choose_spec hex
  exact lpv_ergodic_const_unique (hL'.trans (le_max_left L' L)) hH_cont hw'_cont hw_cont
    hw'_per hw_per
    (Or.inl fun x y ↦ (hw'_lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hjNorm_nonneg _)))
    hsol'.2.1 hsol.2.2 hsol'.2.2 hsol.2.1

/-- **Compatibility with `Homogenization.lean`:** whenever a `C¹` `ℤ^d`-periodic corrector `v`
solves `H(y, p + Dv) = c`, **`lpvEffHam H p = effHam H p`**! -/
theorem lpvEffHam_eq_effHam_of_c1 {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    {p : Fin d → ℝ} {c : ℝ} {v : C1Per d}
    (hcell : ∀ y : Fin d → ℝ, H y (p + v.grad y) = c) :
    lpvEffHam H p = effHam H p := by
  have hc : effHam H p = c := cell_problem_eq_effHam hH_cont hH_per hcell
  obtain ⟨L_g, hLg⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn
    (continuous_hjNorm.comp v.cont_grad).continuousOn
  have hL : 0 ≤ max L_g 0 := le_max_right _ _
  have hv_lip : ∀ x y, |v.fn x - v.fn y| ≤ max L_g 0 * hjNorm (x - y) := fun x y ↦ by
    let γ : ℝ → ℝ := fun t ↦ v.fn (y + t • (x - y))
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ (dotCLM (v.grad (y + t • (x - y))) (x - y)) t := fun t _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
      exact (v.hasFDeriv _).comp_hasDerivAt t hp
    obtain ⟨ξ, _, hmvt'⟩ := exists_hasDerivAt_eq_slope γ
      (fun t ↦ dotCLM (v.grad (y + t • (x - y))) (x - y)) zero_lt_one
      (fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hγ t (Ioo_subset_Icc_self ht))
    have hval : v.fn x - v.fn y = dotCLM (v.grad (y + ξ • (x - y))) (x - y) := by
      have : γ 1 - γ 0 = v.fn x - v.fn y := by simp [γ]
      rw [← this]; linarith [hmvt']
    rw [hval]
    refine (abs_dotProduct_le_hjNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (hjNorm_nonneg _))
    let z := y + ξ • (x - y)
    have hg_per : v.grad z = v.grad (fun i ↦ Int.fract (z i)) := by
      have hshift : HasFDerivAt v.fn (dotCLM (v.grad z)) z := v.hasFDeriv z
      have hfz : z - (fun i ↦ ((⌊z i⌋ : ℤ) : ℝ)) = fun i ↦ Int.fract (z i) := by
        funext i; dsimp only [Pi.sub_apply]; linarith [Int.fract_add_floor (z i)]
      have hshift' : HasFDerivAt v.fn (dotCLM (v.grad (fun i ↦ Int.fract (z i)))) z := by
        have hsub_fd : HasFDerivAt (fun u : Fin d → ℝ ↦ u - fun i ↦ ((⌊z i⌋ : ℤ) : ℝ))
            (ContinuousLinearMap.id ℝ (Fin d → ℝ)) z := by
          simpa using (hasFDerivAt_id z).sub
            (hasFDerivAt_const (𝕜 := ℝ) (fun i ↦ ((⌊z i⌋ : ℤ) : ℝ)) z)
        have houter : HasFDerivAt v.fn (dotCLM (v.grad (fun i ↦ Int.fract (z i))))
            (z - fun i ↦ ((⌊z i⌋ : ℤ) : ℝ)) := by
          rw [hfz]; exact v.hasFDeriv _
        have hcomp := houter.comp z hsub_fd
        exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          have := v.per (u - fun i ↦ ((⌊z i⌋ : ℤ) : ℝ)) (fun i ↦ ⌊z i⌋)
          simpa [sub_add_cancel] using this)).congr_fderiv (by ext u; simp [dotCLM_apply])
      have hz0 := hshift.unique hshift'
      funext i
      have := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hz0
      rw [dotCLM_apply, dotCLM_apply] at this
      simpa [Pi.single_apply] using this
    change hjNorm (v.grad z) ≤ max L_g 0
    rw [hg_per]
    have hz_mem : (fun i ↦ Int.fract (z i)) ∈ unitCube d :=
      fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h1 := hLg (fun i ↦ Int.fract (z i)) hz_mem
    dsimp only [Function.comp_apply] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (hjNorm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  rw [hc]
  exact lpvEffHam_eq_of_corrector hL hH_cont v.cont v.per hv_lip
    ⟨v.cont, isViscSub_of_hasFDerivAt v.hasFDeriv fun y ↦ by rw [hcell y, sub_self],
      isViscSuper_of_hasFDerivAt v.hasFDeriv fun y ↦ by rw [hcell y, sub_self]⟩

/-- **Exact `O(δ)` Discounted Ergodic Approximation Rate:**
for ANY `δ > 0` and ANY solution `v_δ` of `δ v_δ + H(y, p + Dv_δ) = 0` on `𝕋^d`:
**`∀ y, |δ * v_δ y + lpvEffHam H p| ≤ δ * L * √d`!!**
Adapted from [capuzzodolcettaishii2001]; differs from the cited statement in formalization scope.
-/
@[main_result, cite capuzzodolcettaishii2001 "Chapter VI, O(delta) ergodic approximation rate"
  (relation := adapted)]
theorem lpv_discounted_rate {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {δ M₀ L : ℝ} {v : (Fin d → ℝ) → ℝ}
    (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_bdd : ∀ y, |H y p| ≤ M₀)
    (hcoerc : ∀ y q, H y (p + q) ≤ M₀ → hjNorm q ≤ L)
    (hv_cont : Continuous v) (hv_per : IsPeriodicZd v)
    (hv_sol : IsViscSol (fun y r q ↦ δ * r + H y (p + q)) v) :
    ∀ y : Fin d → ℝ, |δ * v y + lpvEffHam H p| ≤ δ * L * Real.sqrt (d : ℝ) := by
  obtain ⟨c, w, _, hw_cont, hw_per, hw_bdd, hw_lip, hw_sol⟩ :=
    lpv_cell_problem_exists hM₀ hL hH_cont hH_per hH_bdd hcoerc
  rw [lpvEffHam_eq_of_corrector hL hH_cont hw_cont hw_per hw_lip hw_sol]
  set B := L * Real.sqrt (d : ℝ)
  obtain ⟨ymin, _, hmin⟩ := hw_per.exists_isMin hw_cont
  obtain ⟨ymax, _, hmax⟩ := hw_per.exists_isMax hw_cont
  let mid := (w ymin + w ymax) / 2
  let w' : (Fin d → ℝ) → ℝ := fun z ↦ w z - mid
  have hosc : w ymax - w ymin ≤ B := by
    have h1 := (le_abs_self _).trans (hw_lip (fun i ↦ Int.fract (ymax i))
      (fun i ↦ Int.fract (ymin i)))
    rw [hw_per.eq_fract ymax, hw_per.eq_fract ymin] at h1
    have hnorm : hjNorm ((fun i ↦ Int.fract (ymax i)) - (fun i ↦ Int.fract (ymin i))) ≤
        Real.sqrt (d : ℝ) := by
      refine (hjNorm_le_sqrt_d_mul_norm _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [Int.fract_nonneg (ymax i), Int.fract_lt_one (ymax i),
          Int.fract_nonneg (ymin i), Int.fract_lt_one (ymin i)]
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm hL)
  have hw'_bdd : ∀ z, |w' z| ≤ B / 2 := fun z ↦ by
    dsimp [w', mid]; rw [abs_le]; constructor <;> linarith [hmin z, hmax z, hosc]
  have h1' : ∀ z, v z - (w' z - c / δ) ≤ B / 2 := fun z ↦ by
    have hcmp := comparison_discounted_periodic
      (H := fun y q ↦ H y (p + q)) (u := v) (v := fun x ↦ w' x - c / δ)
      (f₁ := fun _ ↦ 0) (f₂ := fun _ ↦ -(δ * (B / 2))) (δ := δ) (L := L) (M_f := δ * (B / 2))
      hδ hL (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
      hv_cont ((hw_cont.sub continuous_const).sub continuous_const) hv_per
      (fun x m ↦ by dsimp [w']; rw [hw_per x m])
      (Or.inr fun a b ↦ by
        rw [show w' a - c / δ - (w' b - c / δ) = w a - w b by dsimp [w']; ring]; exact hw_lip a b)
      (fun y₀ φ q hφ hmax' ↦ by simpa using hv_sol.2.1 y₀ φ q hφ hmax')
      (fun y₀ φ q hφ hmin' ↦ by
        have hmin'' : IsLocalMin (fun x ↦ w x - (φ x + mid + c / δ)) y₀ := by
          filter_upwards [hmin'] with x hx; dsimp [w'] at hx; linarith
        have hφ'' : HasFDerivAt (fun x ↦ φ x + mid + c / δ) (dotCLM q) y₀ :=
          ((hφ.add (hasFDerivAt_const (𝕜 := ℝ) mid y₀)).add
            (hasFDerivAt_const (𝕜 := ℝ) (c / δ) y₀)).congr_fderiv (by ext u; simp)
        have h0 := hw_sol.2.2 y₀ (fun x ↦ φ x + mid + c / δ) q hφ'' hmin''
        have hd : δ * (w' y₀ - c / δ) = δ * w' y₀ - c := by field_simp [hδ.ne']
        dsimp only; rw [hd]
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hw'_bdd y₀)).1 hδ.le
        linarith)
      (fun _ _ ↦ by linarith) z
    rwa [mul_div_cancel_left₀ _ hδ.ne'] at hcmp
  have h2' : ∀ z, (w' z - c / δ) - v z ≤ B / 2 := fun z ↦ by
    have hcmp := comparison_discounted_periodic
      (H := fun y q ↦ H y (p + q)) (u := fun x ↦ w' x - c / δ) (v := v)
      (f₁ := fun _ ↦ δ * (B / 2)) (f₂ := fun _ ↦ 0) (δ := δ) (L := L) (M_f := δ * (B / 2))
      hδ hL (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
      ((hw_cont.sub continuous_const).sub continuous_const) hv_cont
      (fun x m ↦ by dsimp [w']; rw [hw_per x m]) hv_per
      (Or.inl fun a b ↦ by
        rw [show w' a - c / δ - (w' b - c / δ) = w a - w b by dsimp [w']; ring]; exact hw_lip a b)
      (fun y₀ φ q hφ hmax' ↦ by
        have hmax'' : IsLocalMax (fun x ↦ w x - (φ x + mid + c / δ)) y₀ := by
          filter_upwards [hmax'] with x hx; dsimp [w'] at hx; linarith
        have hφ'' : HasFDerivAt (fun x ↦ φ x + mid + c / δ) (dotCLM q) y₀ :=
          ((hφ.add (hasFDerivAt_const (𝕜 := ℝ) mid y₀)).add
            (hasFDerivAt_const (𝕜 := ℝ) (c / δ) y₀)).congr_fderiv (by ext u; simp)
        have h0 := hw_sol.2.1 y₀ (fun x ↦ φ x + mid + c / δ) q hφ'' hmax''
        have hd : δ * (w' y₀ - c / δ) = δ * w' y₀ - c := by field_simp [hδ.ne']
        dsimp only; rw [hd]
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hw'_bdd y₀)).2 hδ.le
        linarith)
      (fun y₀ φ q hφ hmin' ↦ by simpa using hv_sol.2.2 y₀ φ q hφ hmin')
      (fun _ _ ↦ by linarith) z
    rwa [mul_div_cancel_left₀ _ hδ.ne'] at hcmp
  intro y
  have hhi' : δ * v y + c ≤ δ * w' y + δ * (B / 2) := by
    have hmul := mul_le_mul_of_nonneg_left (h1' y) hδ.le
    have hd : δ * (v y - (w' y - c / δ)) = δ * v y - δ * w' y + c := by
      field_simp [hδ.ne']; ring
    rw [hd] at hmul; linarith
  have hlo' : δ * w' y - δ * (B / 2) ≤ δ * v y + c := by
    have hmul := mul_le_mul_of_nonneg_left (h2' y) hδ.le
    have hd : δ * (w' y - c / δ - v y) = δ * w' y - c - δ * v y := by
      field_simp [hδ.ne']
    rw [hd] at hmul; linarith
  rw [abs_le]; constructor <;>
    nlinarith [(abs_le.mp (hw'_bdd y)).1, (abs_le.mp (hw'_bdd y)).2, hδ]

/-- **Coercivity of `lpvEffHam`:** if `∀ y q, a * hjNorm q - b ≤ H y q`, then
`∀ p, a * hjNorm p - b ≤ lpvEffHam H p` (tested at the global max of `w` with `q = 0`!). -/
theorem lpvEffHam_ge_of_lower {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {c L lb : ℝ} {w : (Fin d → ℝ) → ℝ}
    (hL : 0 ≤ L) (hH_cont : Continuous (Function.uncurry H))
    (hw_cont : Continuous w) (hw_per : IsPeriodicZd w)
    (hw_lip : ∀ x y, |w x - w y| ≤ L * hjNorm (x - y))
    (hsol : IsViscSol (fun y _ q ↦ H y (p + q) - c) w)
    (hlb : ∀ y, lb ≤ H y p) :
    lb ≤ lpvEffHam H p := by
  rw [lpvEffHam_eq_of_corrector hL hH_cont hw_cont hw_per hw_lip hsol]
  obtain ⟨y₀, _, hmax⟩ := hw_per.exists_isMax hw_cont
  have h0 := hsol.2.1 y₀ (fun _ ↦ 0) 0
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₀).congr_fderiv (by ext u; simp [dotCLM_apply]))
    (Filter.Eventually.of_forall fun y ↦ by linarith [hmax y])
  simp only [add_zero] at h0
  linarith [hlb y₀]

/-- **Upper bound on `lpvEffHam`:** if `∀ y, H y p ≤ ub`, then `lpvEffHam H p ≤ ub`
(tested at the global min of `w` with `q = 0`!). -/
theorem lpvEffHam_le_of_upper {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {c L ub : ℝ} {w : (Fin d → ℝ) → ℝ}
    (hL : 0 ≤ L) (hH_cont : Continuous (Function.uncurry H))
    (hw_cont : Continuous w) (hw_per : IsPeriodicZd w)
    (hw_lip : ∀ x y, |w x - w y| ≤ L * hjNorm (x - y))
    (hsol : IsViscSol (fun y _ q ↦ H y (p + q) - c) w)
    (hub : ∀ y, H y p ≤ ub) :
    lpvEffHam H p ≤ ub := by
  rw [lpvEffHam_eq_of_corrector hL hH_cont hw_cont hw_per hw_lip hsol]
  obtain ⟨y₀, _, hmin⟩ := hw_per.exists_isMin hw_cont
  have h0 := hsol.2.2 y₀ (fun _ ↦ 0) 0
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₀).congr_fderiv (by ext u; simp [dotCLM_apply]))
    (Filter.Eventually.of_forall fun y ↦ by linarith [hmin y])
  simp only [add_zero] at h0
  linarith [hub y₀]

/-- **Lipschitz dependence of `v_δ(·, p)` on `p`:**
if `|H y q₁ - H y q₂| ≤ L_q * hjNorm (q₁ - q₂)`, then
`|v_δ(y, p₁) - v_δ(y, p₂)| ≤ (L_q / δ) * hjNorm (p₁ - p₂)`! -/
theorem lpv_discounted_lip_p {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p₁ p₂ : Fin d → ℝ} {v₁ v₂ : (Fin d → ℝ) → ℝ} {δ L L_q : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (_hLq : 0 ≤ L_q)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_lip_p : ∀ y q₁ q₂, |H y q₁ - H y q₂| ≤ L_q * hjNorm (q₁ - q₂))
    (hv₁_cont : Continuous v₁) (hv₂_cont : Continuous v₂)
    (hv₁_per : IsPeriodicZd v₁) (hv₂_per : IsPeriodicZd v₂)
    (hv₁_lip : ∀ x y, |v₁ x - v₁ y| ≤ L * hjNorm (x - y))
    (hv₁_sol : IsViscSol (fun y r q ↦ δ * r + H y (p₁ + q)) v₁)
    (hv₂_sol : IsViscSol (fun y r q ↦ δ * r + H y (p₂ + q)) v₂) :
    ∀ y, |v₁ y - v₂ y| ≤ (L_q / δ) * hjNorm (p₁ - p₂) := by
  have hside : ∀ {pa pb : Fin d → ℝ} {va vb : (Fin d → ℝ) → ℝ},
      Continuous va → Continuous vb → IsPeriodicZd va → IsPeriodicZd vb →
      ((∀ x y, |va x - va y| ≤ L * hjNorm (x - y)) ∨
        (∀ x y, |vb x - vb y| ≤ L * hjNorm (x - y))) →
      IsViscSub (fun y r q ↦ δ * r + H y (pa + q)) va →
      IsViscSuper (fun y r q ↦ δ * r + H y (pb + q)) vb →
      ∀ y, va y - vb y ≤ (L_q / δ) * hjNorm (pa - pb) := by
    intro pa pb va vb hca hcb hpa hpb hlp hsa hsb y
    have hcmp := comparison_discounted_periodic
      (H := fun z q ↦ H z (pb + q)) (u := va) (v := vb)
      (f₁ := fun _ ↦ L_q * hjNorm (pa - pb)) (f₂ := fun _ ↦ 0)
      (δ := δ) (L := L) (M_f := L_q * hjNorm (pa - pb))
      hδ hL (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
      hca hcb hpa hpb hlp
      (fun z φ q hφ hmax ↦ by
        have h0 := hsa z φ q hφ hmax
        have hd := hH_lip_p z (pb + q) (pa + q)
        rw [show pb + q - (pa + q) = -(pa - pb) by abel, hjNorm_neg] at hd
        linarith [(le_abs_self _).trans hd])
      (by simpa using hsb)
      (fun _ _ ↦ by linarith) y
    simpa [div_mul_eq_mul_div] using hcmp
  intro y; rw [abs_le]; constructor
  · have := hside hv₂_cont hv₁_cont hv₂_per hv₁_per (Or.inr hv₁_lip) hv₂_sol.2.1 hv₁_sol.2.2 y
    rw [hjNorm_sub_comm] at this; linarith
  · exact hside hv₁_cont hv₂_cont hv₁_per hv₂_per (Or.inl hv₁_lip) hv₁_sol.2.1 hv₂_sol.2.2 y

/-- Derive per-momentum cell bounds `(M₀, L)` automatically from continuity, `ℤ^d`-periodicity,
and global coercivity of `H`. -/
private theorem exists_cell_params_of_coercive {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hcoerc : ∀ R : ℝ, ∃ L : ℝ, ∀ y q, H y q ≤ R → hjNorm q ≤ L)
    (p : Fin d → ℝ) :
    ∃ (M₀ L : ℝ), 0 ≤ M₀ ∧ 0 ≤ L ∧
      (∀ y, |H y p| ≤ M₀) ∧
      (∀ y q, H y (p + q) ≤ M₀ → hjNorm q ≤ L) := by
  have hp_cont : Continuous (fun y ↦ H y p) :=
    hH_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨M₀, hM₀_nn, hM₀_bdd⟩ := (hH_per p).exists_abs_le hp_cont
  obtain ⟨L₀, hL₀⟩ := hcoerc M₀
  refine ⟨M₀, max L₀ 0 + hjNorm p, hM₀_nn, add_nonneg (le_max_right _ _) (hjNorm_nonneg p),
    hM₀_bdd, fun y q hq ↦ ?_⟩
  have h1 : hjNorm (p + q) ≤ L₀ := hL₀ y (p + q) hq
  have htri : hjNorm q ≤ hjNorm (p + q) + hjNorm p := by
    have h := hjNorm_add_le (p + q) (-p)
    rwa [show p + q + -p = q by abel, hjNorm_neg] at h
  linarith [le_max_left L₀ 0]

/-- **Lipschitz Continuity of `lpvEffHam` from given Lipschitz correctors:**
helper used by the corrector-free theorem `lpvEffHam_lipschitz` and by
`homogenization_rate_discounted` (under local coercivity). -/
theorem lpvEffHam_lipschitz_of_corrector {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p₁ p₂ : Fin d → ℝ} {c₁ c₂ L L_q : ℝ} {w₁ w₂ : (Fin d → ℝ) → ℝ}
    (hL : 0 ≤ L) (hH_cont : Continuous (Function.uncurry H))
    (hH_lip_p : ∀ y q₁ q₂, |H y q₁ - H y q₂| ≤ L_q * hjNorm (q₁ - q₂))
    (hw₁_cont : Continuous w₁) (hw₂_cont : Continuous w₂)
    (hw₁_per : IsPeriodicZd w₁) (hw₂_per : IsPeriodicZd w₂)
    (hw₁_lip : ∀ x y, |w₁ x - w₁ y| ≤ L * hjNorm (x - y))
    (hw₂_lip : ∀ x y, |w₂ x - w₂ y| ≤ L * hjNorm (x - y))
    (hsol₁ : IsViscSol (fun y _ q ↦ H y (p₁ + q) - c₁) w₁)
    (hsol₂ : IsViscSol (fun y _ q ↦ H y (p₂ + q) - c₂) w₂) :
    |lpvEffHam H p₁ - lpvEffHam H p₂| ≤ L_q * hjNorm (p₁ - p₂) := by
  rw [lpvEffHam_eq_of_corrector hL hH_cont hw₁_cont hw₁_per hw₁_lip hsol₁,
    lpvEffHam_eq_of_corrector hL hH_cont hw₂_cont hw₂_per hw₂_lip hsol₂]
  have hle : ∀ {qa qb : Fin d → ℝ} {ca cb : ℝ} {va vb : (Fin d → ℝ) → ℝ},
      Continuous va → Continuous vb → IsPeriodicZd va → IsPeriodicZd vb →
      (∀ x y, |va x - va y| ≤ L * hjNorm (x - y)) →
      IsViscSub (fun y _ q ↦ H y (qa + q) - ca) va →
      IsViscSuper (fun y _ q ↦ H y (qb + q) - cb) vb →
      cb - ca ≤ L_q * hjNorm (qa - qb) := by
    intro qa qb ca cb va vb hca hcb hpa hpb hlp hsa hsb
    obtain ⟨Ba, hBa_nn, ha_bdd⟩ := hpa.exists_abs_le hca
    obtain ⟨Bb, hBb_nn, hb_bdd⟩ := hpb.exists_abs_le hcb
    set M := Ba + Bb
    have hstep : ∀ δ > 0, cb - ca - L_q * hjNorm (qa - qb) ≤ 2 * δ * M := fun δ hδ ↦ by
      have hcmp := comparison_discounted_periodic
        (H := fun y q ↦ H y (qb + q)) (u := va) (v := vb)
        (f₁ := fun _ ↦ ca + L_q * hjNorm (qa - qb) + δ * Ba)
        (f₂ := fun _ ↦ cb - δ * Bb)
        (δ := δ) (L := L) (M_f := ca - cb + L_q * hjNorm (qa - qb) + δ * M) hδ hL
        (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
        hca hcb hpa hpb (Or.inl hlp)
        (fun y φ q hφ hmax ↦ by
          have h0 := hsa y φ q hφ hmax
          have hd := hH_lip_p y (qb + q) (qa + q)
          rw [show qb + q - (qa + q) = -(qa - qb) by abel, hjNorm_neg] at hd
          have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (ha_bdd y)).2 hδ.le
          linarith [(le_abs_self _).trans hd, h1])
        (fun y φ q hφ hmin ↦ by
          have h0 := hsb y φ q hφ hmin
          have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hb_bdd y)).1 hδ.le
          linarith)
        (fun _ _ ↦ by dsimp [M]; ring_nf; exact le_rfl) 0
      have h1 : -M ≤ va 0 - vb 0 := by
        linarith [(abs_le.mp (ha_bdd 0)).1, (abs_le.mp (hb_bdd 0)).2]
      have := (le_div_iff₀ hδ).mp (h1.trans hcmp)
      linarith
    by_contra hlt; push Not at hlt
    have hM_nn : 0 ≤ M := by positivity
    set gap := cb - ca - L_q * hjNorm (qa - qb)
    have h := hstep (gap / (4 * (M + 1))) (by positivity)
    have : 2 * (gap / (4 * (M + 1))) * M < gap := by
      have hpos : 0 < 4 * (M + 1) := by positivity
      nlinarith [div_mul_cancel₀ gap hpos.ne']
    linarith
  rw [abs_le]; constructor
  · have := hle hw₁_cont hw₂_cont hw₁_per hw₂_per hw₁_lip hsol₁.2.1 hsol₂.2.2; linarith
  · have := hle hw₂_cont hw₁_cont hw₂_per hw₁_per hw₂_lip hsol₂.2.1 hsol₁.2.2
    rw [hjNorm_sub_comm] at this; linarith

/-- **Lipschitz Continuity of `lpvEffHam` (corrector-free, LPV 1987):**
if `H` is continuous, `ℤ^d`-periodic, coercive, and `L_q`-Lipschitz in `q`, then
`|lpvEffHam H p₁ - lpvEffHam H p₂| ≤ L_q * hjNorm (p₁ - p₂)` — with correctors constructed
unconditionally by `lpv_cell_problem_exists` (zero `w₁, w₂` hypotheses!).
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987 "Chapter VI, Lipschitz continuity of LPV effective Hamiltonian"
  (relation := adapted)]
theorem lpvEffHam_lipschitz {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p₁ p₂ : Fin d → ℝ} {L_q : ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_lip_p : ∀ y q₁ q₂, |H y q₁ - H y q₂| ≤ L_q * hjNorm (q₁ - q₂))
    (hcoerc : ∀ R : ℝ, ∃ L : ℝ, ∀ y q, H y q ≤ R → hjNorm q ≤ L) :
    |lpvEffHam H p₁ - lpvEffHam H p₂| ≤ L_q * hjNorm (p₁ - p₂) := by
  obtain ⟨M₁, L₁, hM₁, hL₁, hbdd₁, hcoerc₁⟩ :=
    exists_cell_params_of_coercive hH_cont hH_per hcoerc p₁
  obtain ⟨M₂, L₂, hM₂, hL₂, hbdd₂, hcoerc₂⟩ :=
    exists_cell_params_of_coercive hH_cont hH_per hcoerc p₂
  obtain ⟨c₁, w₁, _, hw₁c, hw₁p, _, hw₁l, hs₁⟩ :=
    lpv_cell_problem_exists hM₁ hL₁ hH_cont hH_per hbdd₁ hcoerc₁
  obtain ⟨c₂, w₂, _, hw₂c, hw₂p, _, hw₂l, hs₂⟩ :=
    lpv_cell_problem_exists hM₂ hL₂ hH_cont hH_per hbdd₂ hcoerc₂
  exact lpvEffHam_lipschitz_of_corrector (le_trans hL₁ (le_max_left L₁ L₂)) hH_cont hH_lip_p
    hw₁c hw₂c hw₁p hw₂p
    (fun x y ↦ (hw₁l x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hjNorm_nonneg _)))
    (fun x y ↦ (hw₂l x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hjNorm_nonneg _)))
    hs₁ hs₂

/-- **Convexity of `lpvEffHam` from given Lipschitz correctors** (Rademacher + `ContDiffBump`
mollification + Jensen): helper used by the corrector-free theorem `lpvEffHam_convex`. -/
theorem lpvEffHam_convex_of_corrector {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p₁ p₂ : Fin d → ℝ} {t c₁ c₂ c_p L₁ L₂ L_p : ℝ} {w₁ w₂ w_p : (Fin d → ℝ) → ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLp : 0 ≤ L_p)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_conv : ∀ y, ConvexOn ℝ univ (H y))
    (hw₁_cont : Continuous w₁) (hw₂_cont : Continuous w₂) (hwp_cont : Continuous w_p)
    (hw₁_per : IsPeriodicZd w₁) (hw₂_per : IsPeriodicZd w₂) (hwp_per : IsPeriodicZd w_p)
    (hw₁_lip : ∀ x y, |w₁ x - w₁ y| ≤ L₁ * hjNorm (x - y))
    (hw₂_lip : ∀ x y, |w₂ x - w₂ y| ≤ L₂ * hjNorm (x - y))
    (hwp_lip : ∀ x y, |w_p x - w_p y| ≤ L_p * hjNorm (x - y))
    (hsol₁ : IsViscSol (fun y _ q ↦ H y (p₁ + q) - c₁) w₁)
    (hsol₂ : IsViscSol (fun y _ q ↦ H y (p₂ + q) - c₂) w₂)
    (hsolp : IsViscSol (fun y _ q ↦ H y ((t • p₁ + (1 - t) • p₂) + q) - c_p) w_p) :
    lpvEffHam H (t • p₁ + (1 - t) • p₂) ≤ t * lpvEffHam H p₁ + (1 - t) * lpvEffHam H p₂ := by
  set p := t • p₁ + (1 - t) • p₂
  set c := t * c₁ + (1 - t) * c₂
  rw [lpvEffHam_eq_of_corrector hLp hH_cont hwp_cont hwp_per hwp_lip hsolp,
    lpvEffHam_eq_of_corrector hL₁ hH_cont hw₁_cont hw₁_per hw₁_lip hsol₁,
    lpvEffHam_eq_of_corrector hL₂ hH_cont hw₂_cont hw₂_per hw₂_lip hsol₂]
  set L := max L₁ L₂
  have hL : 0 ≤ L := hL₁.trans (le_max_left _ _)
  have hw₁_Lip : LipschitzWith ⟨L₁ * Real.sqrt (d : ℝ), by positivity⟩ w₁ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact ((hw₁_lip x y).trans
        (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL₁)).trans_eq
        (by change L₁ * (Real.sqrt (d : ℝ) * ‖x - y‖) = (L₁ * Real.sqrt (d : ℝ)) * ‖x - y‖;
            ring)
  have hw₂_Lip : LipschitzWith ⟨L₂ * Real.sqrt (d : ℝ), by positivity⟩ w₂ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact ((hw₂_lip x y).trans
        (mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL₂)).trans_eq
        (by change L₂ * (Real.sqrt (d : ℝ) * ‖x - y‖) = (L₂ * Real.sqrt (d : ℝ)) * ‖x - y‖;
            ring)
  let g₁ : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ fderiv ℝ w₁ y (Pi.single i 1)
  let g₂ : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ fderiv ℝ w₂ y (Pi.single i 1)
  have hae_diff : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)),
      DifferentiableAt ℝ w₁ y ∧ DifferentiableAt ℝ w₂ y :=
    hw₁_Lip.ae_differentiableAt.and hw₂_Lip.ae_differentiableAt
  have hfd_eq : ∀ {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}, DifferentiableAt ℝ f y →
      fderiv ℝ f y = dotCLM (fun i ↦ fderiv ℝ f y (Pi.single i 1)) := fun {f y} _ ↦ by
    ext v
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, dotCLM_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let w : (Fin d → ℝ) → ℝ := fun y ↦ t * w₁ y + (1 - t) * w₂ y
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ t • g₁ y + (1 - t) • g₂ y
  have hw_cont : Continuous w := (continuous_const.mul hw₁_cont).add (continuous_const.mul hw₂_cont)
  have hw_per : IsPeriodicZd w := fun y m ↦ by
    dsimp only [w]; rw [hw₁_per y m, hw₂_per y m]
  have hw_lip : ∀ x y, |w x - w y| ≤ L * hjNorm (x - y) := fun x y ↦ by
    dsimp [w]
    rw [show t * w₁ x + (1 - t) * w₂ x - (t * w₁ y + (1 - t) * w₂ y) =
      t * (w₁ x - w₁ y) + (1 - t) * (w₂ x - w₂ y) by ring]
    have h1 := (hw₁_lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (hjNorm_nonneg _))
    have h2 := (hw₂_lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (hjNorm_nonneg _))
    calc |t * (w₁ x - w₁ y) + (1 - t) * (w₂ x - w₂ y)|
        ≤ |t * (w₁ x - w₁ y)| + |(1 - t) * (w₂ x - w₂ y)| := abs_add_le _ _
      _ = t * |w₁ x - w₁ y| + (1 - t) * |w₂ x - w₂ y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
      _ ≤ t * (L * hjNorm (x - y)) + (1 - t) * (L * hjNorm (x - y)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1))
      _ = L * hjNorm (x - y) := by ring
  have hae_sub : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)),
      H y (p + g y) ≤ c ∧ hjNorm (g y) ≤ L := by
    filter_upwards [hae_diff] with y ⟨hd₁, hd₂⟩
    have hfd₁ : HasFDerivAt w₁ (dotCLM (g₁ y)) y := by
      have := hd₁.hasFDerivAt; rwa [hfd_eq hd₁] at this
    have hfd₂ : HasFDerivAt w₂ (dotCLM (g₂ y)) y := by
      have := hd₂.hasFDerivAt; rwa [hfd_eq hd₂] at this
    have h1 : H y (p₁ + g₁ y) ≤ c₁ := by
      have := hsol₁.2.1 y w₁ (g₁ y) hfd₁ (Filter.Eventually.of_forall fun _ ↦ by simp)
      linarith
    have h2 : H y (p₂ + g₂ y) ≤ c₂ := by
      have := hsol₂.2.1 y w₂ (g₂ y) hfd₂ (Filter.Eventually.of_forall fun _ ↦ by simp)
      linarith
    have hconv_y : H y (p + g y) ≤ c := by
      have harg : p + g y = t • (p₁ + g₁ y) + (1 - t) • (p₂ + g₂ y) := by
        dsimp [p, g]; funext i; simp; ring
      rw [harg]
      have := (hH_conv y).2 (mem_univ (p₁ + g₁ y)) (mem_univ (p₂ + g₂ y))
        ht0 (sub_nonneg.mpr ht1) (by ring)
      simp only [smul_eq_mul] at this
      exact this.trans (by dsimp [c]; linarith [mul_le_mul_of_nonneg_left h1 ht0,
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)])
    have hgn : ∀ {f : (Fin d → ℝ) → ℝ} {K : ℝ} {gv : Fin d → ℝ},
        0 ≤ K → (∀ x z, |f x - f z| ≤ K * hjNorm (x - z)) →
        HasFDerivAt f (dotCLM gv) y → hjNorm gv ≤ K := fun {f K gv} hK hfl hfd ↦ by
      by_cases hg0 : gv = 0
      · rw [hg0, hjNorm_zero]; exact hK
      have hgpos : 0 < hjNorm gv := hjNorm_pos_of_ne_zero hg0
      have hd : HasDerivAt (fun s : ℝ ↦ f (y + s • gv)) (hjNormSq gv) 0 := by
        have hp : HasDerivAt (fun s : ℝ ↦ y + s • gv) gv 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const gv).const_add y
        have hcomp := (show HasFDerivAt f (dotCLM gv) (y + (0 : ℝ) • gv) by
          simpa using hfd).comp_hasDerivAt (0 : ℝ) hp
        refine hcomp.congr_deriv ?_
        simp [dotCLM_apply, hjNormSq, sq]
      have hbound : ∀ s > 0, (f (y + s • gv) - f y) / s ≤ K * hjNorm gv := fun s hs ↦ by
        have h1 := (le_abs_self _).trans (hfl (y + s • gv) y)
        rw [show y + s • gv - y = s • gv by abel, hjNorm_smul, abs_of_pos hs] at h1
        exact (div_le_iff₀ hs).mpr (by linarith)
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono _ (s := Ioi 0) fun _ hs ↦ ne_of_gt hs)
      have hle' : hjNormSq gv ≤ K * hjNorm gv := le_of_tendsto hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
          simpa [slope_def_field] using hbound s hs)
      rw [← hjNorm_sq] at hle'; nlinarith
    have hgn₁ : hjNorm (g₁ y) ≤ L₁ := hgn hL₁ hw₁_lip hfd₁
    have hgn₂ : hjNorm (g₂ y) ≤ L₂ := hgn hL₂ hw₂_lip hfd₂
    have hgn_g : hjNorm (g y) ≤ L := by
      dsimp [g]
      calc hjNorm (t • g₁ y + (1 - t) • g₂ y)
          ≤ hjNorm (t • g₁ y) + hjNorm ((1 - t) • g₂ y) := hjNorm_add_le _ _
        _ = t * hjNorm (g₁ y) + (1 - t) * hjNorm (g₂ y) := by
            rw [hjNorm_smul, hjNorm_smul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
        _ ≤ t * L + (1 - t) * L := add_le_add
            (mul_le_mul_of_nonneg_left (hgn₁.trans (le_max_left _ _)) ht0)
            (mul_le_mul_of_nonneg_left (hgn₂.trans (le_max_right _ _)) (sub_nonneg.mpr ht1))
        _ = L := by ring
    exact ⟨hconv_y, hgn_g⟩
  suffices hstep : ∀ ε > 0, c_p ≤ c + ε from
    le_of_forall_pos_le_add fun ε hε ↦ hstep ε hε
  intro ε hε
  let K_big : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-1 : ℝ) 2
  let K_q : Set (Fin d → ℝ) := { q | hjNorm (q - 0) ≤ hjNorm p + L + 1 }
  have huc := ((isCompact_univ_pi fun _ : Fin d ↦
      isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod
    (isCompact_hjClosedBall 0 (hjNorm p + L + 1))).uniformContinuousOn_of_continuous
      hH_cont.continuousOn
  obtain ⟨η₁, hη₁, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let η := min (η₁ / 2) (1 / 2)
  have hη : 0 < η := by positivity
  let ρ : ContDiffBump (0 : Fin d → ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  let φ : (Fin d → ℝ) → ℝ := ρ.normed volume
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ ρ.nonneg_normed z
  have hφ_int : ∫ z, φ z ∂volume = 1 := ρ.integral_normed
  have hφ_supp : ∀ z, η ≤ ‖z‖ → φ z = 0 := fun z hz ↦ by
    change ρ z / _ = 0
    rw [ρ.zero_of_le_dist (by simpa [dist_zero_right] using hz), zero_div]
  have hφ_cont : Continuous φ := ρ.continuous_normed
  have hφ_intble : Integrable φ volume := ρ.integrable_normed
  let w_η : (Fin d → ℝ) → ℝ := fun y ↦ ∫ z, φ z * w (y - z) ∂volume
  have hg_meas : AEStronglyMeasurable g volume := by
    have hg_eq : g = fun y ↦ ∑ i : Fin d, g y i • Pi.single i (1 : ℝ) := by
      funext y j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hg_eq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
    have h2 : AEStronglyMeasurable (fun y ↦ fderiv ℝ w₁ y (Pi.single i 1)) volume :=
      (measurable_fderiv_apply_const ℝ w₁ (Pi.single i 1)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun y ↦ fderiv ℝ w₂ y (Pi.single i 1)) volume :=
      (measurable_fderiv_apply_const ℝ w₂ (Pi.single i 1)).aestronglyMeasurable
    exact ((h2.const_mul t).add (h3.const_mul (1 - t))).smul_const (Pi.single i (1 : ℝ))
  obtain ⟨B_w, hBw_nn, hBw⟩ := hw_per.exists_abs_le hw_cont
  have hφw_int : ∀ u, Integrable (fun z ↦ φ z * w (u - z)) volume := fun u ↦
    (hφ_intble.mul_const B_w).mono
      (hφ_cont.mul (hw_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn z),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nn z) hBw_nn)]
        exact mul_le_mul_of_nonneg_left (hBw _) (hφ_nn z))
  have hφg_int : ∀ u i, Integrable (fun z ↦ φ z * g (u - z) i) volume := fun u i ↦ by
    have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) u
    have hae_g := hmp.quasiMeasurePreserving.ae hae_sub
    refine (hφ_intble.mul_const L).mono
      (hφ_cont.aestronglyMeasurable.mul
        ((continuous_apply i).comp_aestronglyMeasurable
          (hg_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)))
      (hae_g.mono fun z ⟨_, hgn⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn z),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nn z) hL)]
        refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
        exact (abs_le_norm_pi (g (u - z)) i).trans ((norm_le_hjNorm _).trans hgn))
  have hw_η_per : IsPeriodicZd w_η := fun y m ↦ by
    dsimp [w_η]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have : y + (fun i ↦ (m i : ℝ)) - z = (y - z) + fun i ↦ (m i : ℝ) := by
      funext i; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
    dsimp only; rw [this, hw_per (y - z) m]
  have hw_η_cont : Continuous w_η := by
    refine Metric.continuous_iff.mpr fun y δ hδ ↦
      ⟨δ / (L * Real.sqrt (d : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    have hsub : w_η x - w_η y = ∫ z, φ z * (w (x - z) - w (y - z)) ∂volume := by
      dsimp [w_η]; rw [← integral_sub (hφw_int x) (hφw_int y)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    rw [hsub]
    calc |∫ z, φ z * (w (x - z) - w (y - z)) ∂volume|
        ≤ ∫ z, |φ z * (w (x - z) - w (y - z))| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ z, φ z * (L * hjNorm (x - y)) ∂volume :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hφ_intble.mul_const _) (Filter.Eventually.of_forall fun z ↦ by
              change |φ z * (w (x - z) - w (y - z))| ≤ φ z * (L * hjNorm (x - y))
              rw [abs_mul, abs_of_nonneg (hφ_nn z)]
              refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
              have := hw_lip (x - z) (y - z)
              rwa [show x - z - (y - z) = x - y by abel] at this)
      _ = L * hjNorm (x - y) := by rw [integral_mul_const, hφ_int, one_mul]
      _ ≤ L * (Real.sqrt (d : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hjNorm_le_sqrt_d_mul_norm _) hL
      _ < δ := by
          nlinarith [(lt_div_iff₀ (by positivity : 0 < L * Real.sqrt (d : ℝ) + 1)).mp hx,
            norm_nonneg (x - y)]
  -- Partial derivatives of `w_η` via DCT on difference quotients + Rademacher!
  let g_ηi : (Fin d → ℝ) → Fin d → ℝ := fun y i ↦ ∫ z, φ z * g (y - z) i ∂volume
  have hpart : ∀ (y : Fin d → ℝ) (i : Fin d),
      HasDerivAt (fun s : ℝ ↦ w_η (Function.update y i s)) (g_ηi y i) (y i) := fun y i ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ s ≠ y i,
        slope (fun r : ℝ ↦ w_η (Function.update y i r)) (y i) s =
          ∫ z, φ z * slope (fun r : ℝ ↦ w (Function.update y i r - z)) (y i) s ∂volume :=
      fun s _ ↦ by
        simp only [slope_def_field]
        have heq_y : Function.update y i (y i) = y := Function.update_eq_self i y
        dsimp [w_η]
        rw [← integral_sub (hφw_int (Function.update y i s)) (hφw_int _), ← integral_div]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hae_lim : ∀ᵐ z ∂(volume : Measure (Fin d → ℝ)),
        Tendsto (fun s : ℝ ↦ φ z * slope (fun r : ℝ ↦ w (Function.update y i r - z)) (y i) s)
          (𝓝[≠] (y i)) (𝓝 (φ z * g (y - z) i)) := by
      have hae_d := (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) y)
        |>.quasiMeasurePreserving.ae hae_diff
      filter_upwards [hae_d] with z ⟨hd₁, hd₂⟩
      have hfd₁ : HasFDerivAt w₁ (dotCLM (g₁ (y - z))) (y - z) := by
        have := hd₁.hasFDerivAt; rwa [hfd_eq hd₁] at this
      have hfd₂ : HasFDerivAt w₂ (dotCLM (g₂ (y - z))) (y - z) := by
        have := hd₂.hasFDerivAt; rwa [hfd_eq hd₂] at this
      have hfdw : HasFDerivAt w (dotCLM (g (y - z))) (y - z) :=
        ((hfd₁.const_mul t).add (hfd₂.const_mul (1 - t))).congr_fderiv (by
          ext u; simp only [add_apply, smul_apply, dotCLM_apply, g, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hline : HasDerivAt (fun r : ℝ ↦ Function.update y i r - z)
          (Pi.single i 1) (y i) := by
        have hf : HasFDerivAt (fun r : ℝ ↦ Function.update y i r - z)
            (ContinuousLinearMap.pi fun j : Fin d ↦
              if j = i then (1 : ℝ →L[ℝ] ℝ) else 0) (y i) :=
          (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun j ↦ by
            by_cases hj : j = i
            · subst hj
              have := (hasFDerivAt_id (𝕜 := ℝ) (y j)).sub_const (z j)
              refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
                simp only [Pi.sub_apply, Function.update_self]; rfl)).congr_fderiv ?_
              ext; simp
            · have := hasFDerivAt_const (𝕜 := ℝ) (y j - z j) (y i)
              refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
                simp only [Pi.sub_apply, Function.update_of_ne hj])).congr_fderiv ?_
              ext; simp [hj]
        refine hf.hasDerivAt.congr_deriv ?_
        funext j; by_cases hji : j = i <;> simp [hji]
      have h1d : HasDerivAt (fun r : ℝ ↦ w (Function.update y i r - z))
          (g (y - z) i) (y i) := by
        have hcomp := (show HasFDerivAt w (dotCLM (g (y - z)))
          (Function.update y i (y i) - z) by simpa using hfdw).comp_hasDerivAt (y i) hline
        refine hcomp.congr_deriv ?_
        simp [dotCLM_apply, Pi.single_apply]
      exact (hasDerivAt_iff_tendsto_slope.mp h1d).const_mul (φ z)
    have hdom : Tendsto (fun s : ℝ ↦ ∫ z,
        φ z * slope (fun r : ℝ ↦ w (Function.update y i r - z)) (y i) s ∂volume)
        (𝓝[≠] (y i)) (𝓝 (∫ z, φ z * g (y - z) i ∂volume)) :=
      tendsto_integral_filter_of_dominated_convergence (fun z ↦ φ z * L)
        (Filter.Eventually.of_forall fun s ↦ by
          have hc : Continuous (fun z : Fin d → ℝ ↦
              slope (fun r : ℝ ↦ w (Function.update y i r - z)) (y i) s) := by
            simp only [slope_def_field]
            exact ((hw_cont.comp (continuous_const.sub continuous_id)).sub
              (hw_cont.comp (continuous_const.sub continuous_id))).div_const (s - y i)
          exact hφ_cont.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn z)]
          refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
          simp only [slope_def_field, abs_div]
          by_cases hsy : s = y i
          · subst hsy; simp [hL]
          · rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsy))]
            have h1 := hw_lip (Function.update y i s - z) (Function.update y i (y i) - z)
            have hd_eq : hjNorm (Function.update y i s - z - (Function.update y i (y i) - z)) =
                |s - y i| := by
              unfold hjNorm hjNormSq
              have : ∑ j : Fin d, (Function.update y i s j - z j -
                  (Function.update y i (y i) j - z j)) ^ 2 = (s - y i) ^ 2 := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hj; simp [Function.update_of_ne hj]
                · intro h; exact absurd (Finset.mem_univ i) h
              exact congrArg Real.sqrt this |>.trans (Real.sqrt_sq_eq_abs _)
            rwa [hd_eq] at h1)
        (hφ_intble.mul_const L) hae_lim
    refine hdom.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hslope s hs).symm
  -- Continuity of `g_ηi`: rewrite `g_ηi y i = ∫ z, φ (y - z) * g z i dz` and apply DCT!
  have hg_ηi_cont : Continuous g_ηi := continuous_pi fun i ↦ by
    have heq_conv : ∀ y, g_ηi y i = ∫ z, φ (y - z) * g z i ∂volume := fun y ↦ by
      dsimp [g_ηi]
      have := MeasureTheory.integral_sub_left_eq_self
        (fun z ↦ φ (y - z) * g z i) (volume : Measure (Fin d → ℝ)) y
      simpa [sub_sub_cancel] using this
    have hcont_at : ∀ y₀ : Fin d → ℝ, ContinuousAt (fun y ↦ g_ηi y i) y₀ := fun y₀ ↦ by
      have hsub_eq : ∀ y, g_ηi y i = ∫ z, φ (y - z) * g z i ∂volume := heq_conv
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      have htend : Tendsto (fun y ↦ ∫ z, φ (y - z) * g z i ∂volume)
          (𝓝 y₀) (𝓝 (∫ z, φ (y₀ - z) * g z i ∂volume)) := by
        obtain ⟨M_φ, hMφ⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (η + 1))
          |>.exists_bound_of_continuousOn hφ_cont.continuousOn
        let B_φ := max M_φ 0 * L
        let ind_B : (Fin d → ℝ) → ℝ :=
          (Metric.closedBall y₀ (η + 1)).indicator fun _ ↦ B_φ
        refine tendsto_integral_filter_of_dominated_convergence ind_B
          (Filter.Eventually.of_forall fun y ↦
            (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              ((continuous_apply i).comp_aestronglyMeasurable hg_meas))
          (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy ↦
            hae_sub.mono fun z ⟨_, hgn⟩ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn _)]
              by_cases hz : z ∈ Metric.closedBall y₀ (η + 1)
              · rw [show ind_B z = B_φ from Set.indicator_of_mem hz _]
                have hφ_le : φ (y - z) ≤ max M_φ 0 := by
                  by_cases hdist : ‖y - z‖ ≤ η + 1
                  · have h1 := hMφ (y - z)
                      (by simpa [Metric.mem_closedBall, dist_zero_right] using hdist)
                    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)] at h1
                    exact h1.trans (le_max_left _ _)
                  · rw [hφ_supp _ (by linarith)]; exact le_max_right _ _
                have hgi_le : |g z i| ≤ L :=
                  (abs_le_norm_pi (g z) i).trans ((norm_le_hjNorm _).trans hgn)
                exact mul_le_mul hφ_le hgi_le (abs_nonneg _) (le_max_right _ _)
              · have hdist : η ≤ ‖y - z‖ := by
                  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
                  rw [Metric.mem_ball, dist_eq_norm] at hy
                  have htri := norm_sub_le (y - z) (y - y₀)
                  have heq : y - z - (y - y₀) = y₀ - z := by abel
                  rw [heq, norm_sub_rev y₀ z] at htri
                  linarith only [htri, hy, hz]
                rw [hφ_supp _ hdist, zero_mul,
                  show ind_B z = 0 from Set.indicator_of_notMem hz _])
          (by
            have hK_fin : volume (Metric.closedBall y₀ (η + 1)) < ⊤ :=
              (isCompact_closedBall y₀ (η + 1)).measure_lt_top (μ := volume)
            exact (integrable_indicator_iff measurableSet_closedBall).mpr
              (integrableOn_const (by exact hK_fin.ne)))
          (Filter.Eventually.of_forall fun z ↦
            ((hφ_cont.comp (continuous_id.sub continuous_const)).mul continuous_const)
              |>.continuousAt.tendsto)
      have := (Metric.tendsto_nhds.mp htend δ hδ)
      exact this.mono fun y hy ↦ by rwa [← hsub_eq y, ← hsub_eq y₀] at hy
    exact continuous_iff_continuousAt.mpr hcont_at
  -- Coordinate-wise MVT ⇒ `HasFDerivAt w_η (dotCLM (g_ηi y)) y`!
  have hw_η_fd : ∀ y : Fin d → ℝ, HasFDerivAt w_η (dotCLM (g_ηi y)) y := fun y ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun α hα ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hg_ηi_cont.continuousAt (x := y))
      (α / ((d : ℝ) + 1)) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hδ] with h hh
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    let path : ℕ → (Fin d → ℝ) := fun k j ↦ if (j : ℕ) < k then y j + h j else y j
    have hp0 : path 0 = y := by funext j; simp [path]
    have hpd : path d = y + h := by funext j; simp [path, j.isLt]
    have hstep_b : ∀ k : ℕ, (hk : k < d) →
        |w_η (path (k + 1)) - w_η (path k) - g_ηi y ⟨k, hk⟩ * h ⟨k, hk⟩| ≤
          (α / ((d : ℝ) + 1)) * ‖h‖ := fun k hk ↦ by
      let i : Fin d := ⟨k, hk⟩
      have hupd : path (k + 1) = Function.update (path k) i (y i + h i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [path, i]
        · rw [Function.update_of_ne hj]; dsimp [path]
          have hne : (j : ℕ) ≠ k := fun heq ↦ hj (Fin.ext heq)
          split_ifs with h1 h2 <;> try rfl
          · omega
          · omega
      have hpi : path k i = y i := by simp [path, i]
      by_cases hhi : h i = 0
      · have heq : path (k + 1) = path k := by
          rw [hupd, hhi, add_zero, ← hpi, Function.update_eq_self]
        rw [heq, hhi, mul_zero, sub_self, sub_zero, abs_zero]; positivity
      · have hdiff_s : ∀ s ∈ uIcc (y i) (y i + h i),
            HasDerivAt (fun r ↦ w_η (Function.update (path k) i r))
              (g_ηi (Function.update (path k) i s) i) s := fun s _ ↦ by
          have := hpart (Function.update (path k) i s) i
          simpa [Function.update_idem] using this
        have hmvt : ∃ ξ ∈ uIoo (y i) (y i + h i),
            w_η (Function.update (path k) i (y i + h i)) -
              w_η (Function.update (path k) i (y i)) =
            g_ηi (Function.update (path k) i ξ) i * h i := by
          rcases lt_or_gt_of_ne hhi with hneg | hpos
          · have hlt : y i + h i < y i := by linarith only [hneg]
            have hsub_cc : Icc (y i + h i) (y i) = Set.uIcc (y i) (y i + h i) :=
              (Set.uIcc_of_ge hlt.le).symm
            obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
              (fun r ↦ w_η (Function.update (path k) i r))
              (fun s ↦ g_ηi (Function.update (path k) i s) i) hlt
              (fun s hs' ↦ (hdiff_s s (hsub_cc ▸ hs')).continuousAt.continuousWithinAt)
              (fun s hs' ↦ hdiff_s s (hsub_cc ▸ Ioo_subset_Icc_self hs'))
            refine ⟨ξ, (Set.uIoo_of_ge hlt.le).symm ▸ hξ, ?_⟩
            have hne : y i - (y i + h i) ≠ 0 := sub_ne_zero.mpr hlt.ne'
            have hm := (eq_div_iff hne).mp hs
            linarith only [hm]
          · have hlt : y i < y i + h i := by linarith only [hpos]
            have hsub_cc : Icc (y i) (y i + h i) = Set.uIcc (y i) (y i + h i) :=
              (Set.uIcc_of_le hlt.le).symm
            obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope
              (fun r ↦ w_η (Function.update (path k) i r))
              (fun s ↦ g_ηi (Function.update (path k) i s) i) hlt
              (fun s hs' ↦ (hdiff_s s (hsub_cc ▸ hs')).continuousAt.continuousWithinAt)
              (fun s hs' ↦ hdiff_s s (hsub_cc ▸ Ioo_subset_Icc_self hs'))
            refine ⟨ξ, (Set.uIoo_of_le hlt.le).symm ▸ hξ, ?_⟩
            have hne : y i + h i - y i ≠ 0 := sub_ne_zero.mpr hlt.ne'
            have hm := (eq_div_iff hne).mp hs
            linarith only [hm]
        obtain ⟨ξ, hξ, heq_s⟩ := hmvt
        have hpk_upd : Function.update (path k) i (y i) = path k := by
          rw [← hpi, Function.update_eq_self]
        rw [hpk_upd] at heq_s
        rw [hupd, heq_s,
          show g_ηi (Function.update (path k) i ξ) i * h i - g_ηi y i * h i =
            (g_ηi (Function.update (path k) i ξ) i - g_ηi y i) * h i by ring, abs_mul]
        have hdist_ξ : dist (Function.update (path k) i ξ) y < δ := by
          rw [dist_eq_norm, pi_norm_lt_iff hδ]; intro j
          rw [Real.norm_eq_abs]
          by_cases hj : j = i
          · subst hj; dsimp only [Pi.sub_apply]; rw [Function.update_self]
            have h1 : |ξ - y i| ≤ |h i| := by
              rcases lt_or_gt_of_ne hhi with hneg | hpos
              · rw [Set.uIoo_of_ge (by linarith only [hneg])] at hξ
                rw [abs_of_neg (by linarith only [hξ.2]), abs_of_neg hneg]
                linarith only [hξ.1, hξ.2]
              · rw [Set.uIoo_of_le (by linarith only [hpos])] at hξ
                rw [abs_of_pos (by linarith only [hξ.1]), abs_of_pos hpos]
                linarith only [hξ.1, hξ.2]
            exact h1.trans_lt ((abs_le_norm_pi h i).trans_lt hh_lt)
          · dsimp only [Pi.sub_apply]; rw [Function.update_of_ne hj]
            dsimp only [path]; split_ifs
            · rw [add_sub_cancel_left]; exact (abs_le_norm_pi h j).trans_lt hh_lt
            · rw [sub_self, abs_zero]; exact hδ
        have hdg : |g_ηi (Function.update (path k) i ξ) i - g_ηi y i| < α / ((d : ℝ) + 1) :=
          (abs_le_norm_pi (g_ηi (Function.update (path k) i ξ) - g_ηi y) i).trans_lt
            (by simpa [dist_eq_norm] using hclose hdist_ξ)
        exact mul_le_mul hdg.le (abs_le_norm_pi h i)
          (abs_nonneg _) (by positivity)
    have htel : w_η (y + h) - w_η y - dotCLM (g_ηi y) h =
        ∑ k ∈ Finset.range d,
          (if hk : k < d then w_η (path (k + 1)) - w_η (path k) -
            g_ηi y ⟨k, hk⟩ * h ⟨k, hk⟩ else 0) := by
      have h1 : ∑ k ∈ Finset.range d, (w_η (path (k + 1)) - w_η (path k)) =
          w_η (y + h) - w_η y := by
        rw [Finset.sum_range_sub (fun k ↦ w_η (path k)), hp0, hpd]
      have h2 : ∑ k ∈ Finset.range d,
          (if hk : k < d then g_ηi y ⟨k, hk⟩ * h ⟨k, hk⟩ else 0) = dotCLM (g_ηi y) h := by
        rw [dotCLM_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦
          if hk : k < d then g_ηi y ⟨k, hk⟩ * h ⟨k, hk⟩ else 0)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      rw [← h1, ← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [Real.norm_eq_abs, htel]
    calc |∑ k ∈ Finset.range d, _|
        ≤ ∑ k ∈ Finset.range d,
            |if hk : k < d then w_η (path (k + 1)) - w_η (path k) -
              g_ηi y ⟨k, hk⟩ * h ⟨k, hk⟩ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range d, (α / ((d : ℝ) + 1)) * ‖h‖ :=
          Finset.sum_le_sum fun k hk ↦ by
            simp only [Finset.mem_range.mp hk, ↓reduceDIte]
            exact hstep_b k (Finset.mem_range.mp hk)
      _ = (d : ℝ) * (α / ((d : ℝ) + 1)) * ‖h‖ := by simp; ring
      _ ≤ α * ‖h‖ := by
          have hle : (d : ℝ) * (α / ((d : ℝ) + 1)) ≤ α := calc
            (d : ℝ) * (α / ((d : ℝ) + 1)) = α * ((d : ℝ) / ((d : ℝ) + 1)) := by ring
            _ ≤ α * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr (by linarith)) hα.le
            _ = α := mul_one _
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)
  -- Jensen's inequality + uniform continuity of `H` ⇒ `∀ y, H y (p + g_ηi y) ≤ c + ε`!
  have hH_sub : ∀ y : Fin d → ℝ, H y (p + g_ηi y) ≤ c + ε := fun y ↦ by
    let μ_φ : Measure (Fin d → ℝ) := volume.withDensity fun z ↦ ENNReal.ofReal (φ z)
    have hμ_prob : IsProbabilityMeasure μ_φ := ⟨by
      simp only [μ_φ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ_intble
        (Filter.Eventually.of_forall hφ_nn), hφ_int, ENNReal.ofReal_one]⟩
    have hge_int : Integrable (fun z ↦ g (y - z)) μ_φ := by
      refine integrable_pi_iff.mpr fun i ↦ ?_
      have hμ_eq : μ_φ = volume.withDensity fun z ↦ (Real.toNNReal (φ z) : ℝ≥0∞) := rfl
      rw [hμ_eq, integrable_withDensity_iff_integrable_smul
        (f := fun z ↦ Real.toNNReal (φ z)) (continuous_real_toNNReal.comp hφ_cont).measurable]
      have heq : (fun z ↦ Real.toNNReal (φ z) • g (y - z) i) =
          fun z ↦ φ z * g (y - z) i := funext fun z ↦ by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hφ_nn z)]
      exact heq ▸ hφg_int y i
    have hint_g : ∫ z, g (y - z) ∂μ_φ = g_ηi y := by
      funext i
      rw [eval_integral (fun j ↦ (integrable_pi_iff.mp hge_int) j) i]
      dsimp only [μ_φ]
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun z ↦ ENNReal.ofReal (φ z))
        (ENNReal.continuous_ofReal.comp hφ_cont).measurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp [ENNReal.toReal_ofReal (hφ_nn z)])
    have hHj_int : Integrable (fun z ↦ H y (p + g (y - z))) μ_φ := by
      let K_q0 : Set (Fin d → ℝ) := { q | hjNorm (q - 0) ≤ hjNorm p + L + 1 }
      obtain ⟨BH, hBH⟩ := (isCompact_hjClosedBall 0 (hjNorm p + L + 1)).exists_bound_of_continuousOn
        (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      refine (integrable_const (max BH 0)).mono'
        ((hH_cont.comp (continuous_const.prodMk
          (continuous_const.add continuous_id))).comp_aestronglyMeasurable
          (by
            have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) y
            exact (hg_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mono_ac
              (withDensity_absolutelyContinuous _ _)))
        ?_
      have hae_g := (withDensity_absolutelyContinuous (volume : Measure (Fin d → ℝ))
        (fun z ↦ ENNReal.ofReal (φ z))).ae_le
        ((Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_sub)
      exact Filter.Eventually.mono hae_g fun z ⟨_, hgn⟩ ↦ by
        have hmem : p + g (y - z) ∈ K_q0 := by
          simp only [K_q0, Set.mem_ofPred_eq, sub_zero]
          linarith [hjNorm_add_le p (g (y - z))]
        exact (hBH _ hmem).trans (le_max_left _ _)
    have hjensen : H y (p + g_ηi y) ≤ ∫ z, H y (p + g (y - z)) ∂μ_φ := by
      rw [← hint_g]
      have harg_int : Integrable (fun z ↦ p + g (y - z)) μ_φ := (integrable_const p).add hge_int
      have harg_eq : p + ∫ z, g (y - z) ∂μ_φ = ∫ z, (p + g (y - z)) ∂μ_φ := by
        rw [integral_add (integrable_const p) hge_int, integral_const, probReal_univ, one_smul]
      rw [harg_eq]
      exact (hH_conv y).map_integral_le
        (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ mem_univ _) harg_int hHj_int
    have hae_pt : ∀ᵐ z ∂μ_φ, H y (p + g (y - z)) ≤ c + ε := by
      have hae_g := (withDensity_absolutelyContinuous (volume : Measure (Fin d → ℝ))
        (fun z ↦ ENNReal.ofReal (φ z))).ae_le
        ((Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_sub)
      have hae_supp : ∀ᵐ z ∂μ_φ, ‖z‖ ≤ η := by
        rw [ae_iff]; dsimp only [μ_φ]; simp only [not_le]
        rw [withDensity_apply _ (isOpen_lt continuous_const continuous_norm).measurableSet]
        refine (setLIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet
          fun z hz ↦ ?_).trans lintegral_zero
        rw [hφ_supp z (le_of_lt hz), ENNReal.ofReal_zero]
      filter_upwards [hae_g, hae_supp] with z ⟨hcz, hgn⟩ hzn
      let y' : Fin d → ℝ := fun i ↦ Int.fract (y i)
      have hpy1 : H y (p + g (y - z)) = H y' (p + g (y - z)) := by
        have := (hH_per (p + g (y - z))).eq_fract y; exact this.symm
      have hpy2 : H (y - z) (p + g (y - z)) = H (y' - z) (p + g (y - z)) := by
        have heq : y - z = (y' - z) + fun i ↦ ((⌊y i⌋ : ℤ) : ℝ) := by
          funext i; dsimp [y']; linarith [Int.fract_add_floor (y i)]
        have h0 := hH_per (p + g (y - z)) (y' - z) (fun i ↦ ⌊y i⌋)
        rwa [← heq] at h0
      have hy'_big : y' ∈ K_big := fun i _ ↦
        ⟨by linarith [Int.fract_nonneg (y i)], by linarith [Int.fract_lt_one (y i)]⟩
      have hy'z_big : y' - z ∈ K_big := fun i _ ↦ by
        have hzi : |z i| ≤ η := (abs_le_norm_pi z i).trans hzn
        have hη_le : η ≤ 1 / 2 := min_le_right _ _
        dsimp only [Pi.sub_apply, y']
        exact ⟨by linarith [Int.fract_nonneg (y i), (abs_le.mp hzi).2],
          by linarith [Int.fract_lt_one (y i), (abs_le.mp hzi).1]⟩
      have hq_mem : p + g (y - z) ∈ K_q := by
        simp only [K_q, Set.mem_ofPred_eq, sub_zero]; linarith [hjNorm_add_le p (g (y - z))]
      have hdist : dist (y', p + g (y - z)) (y' - z, p + g (y - z)) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        rw [show y' - (y' - z) = z by abel]
        exact hzn.trans_lt ((min_le_left _ _).trans_lt (by linarith))
      have hmod' := hmod (y', p + g (y - z)) ⟨hy'_big, hq_mem⟩
        (y' - z, p + g (y - z)) ⟨hy'z_big, hq_mem⟩ hdist
      have hdiff : H y (p + g (y - z)) - H (y - z) (p + g (y - z)) < ε := by
        rw [hpy1, hpy2]; exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hmod')
      linarith
    exact hjensen.trans ((integral_mono_ae hHj_int (integrable_const _) hae_pt).trans_eq (by
      rw [integral_const, probReal_univ, one_smul]))
  -- Compare `C¹` subsolution `w_η` against `w_p` via `comparison_discounted_periodic` as `δ → 0⁺`!
  obtain ⟨Bη, hBη_nn, hη_bdd⟩ := hw_η_per.exists_abs_le hw_η_cont
  obtain ⟨Bp, hBp_nn, hp_bdd⟩ := hwp_per.exists_abs_le hwp_cont
  set M := Bη + Bp
  have hstep_δ : ∀ δ > 0, c_p - (c + ε) ≤ 2 * δ * M := fun δ hδ ↦ by
    have hcmp := comparison_discounted_periodic
      (H := fun y q ↦ H y (p + q)) (u := w_η) (v := w_p)
      (f₁ := fun _ ↦ c + ε + δ * Bη) (f₂ := fun _ ↦ c_p - δ * Bp)
      (δ := δ) (L := L_p) (M_f := c + ε - c_p + δ * M) hδ hLp
      (hH_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
      hw_η_cont hwp_cont hw_η_per hwp_per (Or.inr hwp_lip)
      (isViscSub_of_hasFDerivAt hw_η_fd fun y ↦ by
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hη_bdd y)).2 hδ.le
        linarith [hH_sub y, h1])
      (fun y φ₀ q₀ hφ₀ hmin₀ ↦ by
        have h0 := hsolp.2.2 y φ₀ q₀ hφ₀ hmin₀
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hp_bdd y)).1 hδ.le
        dsimp only at h0 ⊢; linarith)
      (fun _ _ ↦ by dsimp [M]; ring_nf; exact le_rfl) 0
    have h1 : -M ≤ w_η 0 - w_p 0 := by
      linarith [(abs_le.mp (hη_bdd 0)).1, (abs_le.mp (hp_bdd 0)).2]
    have := (le_div_iff₀ hδ).mp (h1.trans hcmp)
    linarith
  by_contra hlt; push Not at hlt
  have hM_nn : 0 ≤ M := by positivity
  set gap := c_p - (c + ε)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have h := hstep_δ (gap / (4 * (M + 1))) (by positivity)
  have : 2 * (gap / (4 * (M + 1))) * M < gap := by
    have hpos : 0 < 4 * (M + 1) := by positivity
    rw [show 2 * (gap / (4 * (M + 1))) * M = gap * (2 * M / (4 * (M + 1))) by ring]
    exact mul_lt_of_lt_one_right hgap ((div_lt_one hpos).mpr (by linarith))
  linarith

/-- **Convexity of `lpvEffHam` (corrector-free, LPV 1987):**
for any continuous, `ℤ^d`-periodic, coercive Hamiltonian `H` that is convex in `q` for every `y`,
`lpvEffHam H` is convex on all of `ℝ^d` (`ConvexOn ℝ univ (lpvEffHam H)`), with correctors
constructed unconditionally by `lpv_cell_problem_exists` (zero `w₁, w₂, w_p` hypotheses!).
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987 "Chapter VI, Convexity of the LPV effective Hamiltonian"
  (relation := adapted)]
theorem lpvEffHam_convex {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hcoerc : ∀ R : ℝ, ∃ L : ℝ, ∀ y q, H y q ≤ R → hjNorm q ≤ L)
    (hH_conv : ∀ y, ConvexOn ℝ univ (H y)) :
    ConvexOn ℝ univ (lpvEffHam H) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have hbt : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  subst hbt
  obtain ⟨M₁, L₁, hM₁, hL₁, hbdd₁, hcoerc₁⟩ :=
    exists_cell_params_of_coercive hH_cont hH_per hcoerc p₁
  obtain ⟨M₂, L₂, hM₂, hL₂, hbdd₂, hcoerc₂⟩ :=
    exists_cell_params_of_coercive hH_cont hH_per hcoerc p₂
  obtain ⟨Mp, Lp, hMp, hLp, hbddp, hcoercp⟩ :=
    exists_cell_params_of_coercive hH_cont hH_per hcoerc (a • p₁ + (1 - a) • p₂)
  obtain ⟨c₁, w₁, _, hw₁c, hw₁p, _, hw₁l, hs₁⟩ :=
    lpv_cell_problem_exists hM₁ hL₁ hH_cont hH_per hbdd₁ hcoerc₁
  obtain ⟨c₂, w₂, _, hw₂c, hw₂p, _, hw₂l, hs₂⟩ :=
    lpv_cell_problem_exists hM₂ hL₂ hH_cont hH_per hbdd₂ hcoerc₂
  obtain ⟨cp, wp, _, hwpc, hwpp, _, hwpl, hsp⟩ :=
    lpv_cell_problem_exists hMp hLp hH_cont hH_per hbddp hcoercp
  simpa only [smul_eq_mul] using
    lpvEffHam_convex_of_corrector ha ha1 hL₁ hL₂ hLp hH_cont hH_per hH_conv
      hw₁c hw₂c hwpc hw₁p hw₂p hwpp hw₁l hw₂l hwpl hs₁ hs₂ hsp

end LPVErgodicCell

/-! ## Section 5: Unconditional `d`-D Quantitative Periodic Homogenization (`O(ε^{1/3})` Rate) -/

section QuantitativeHomogenization

variable {d : ℕ}

private theorem hasFDerivAt_neg_hjNormSq_sub_smul {ε γ : ℝ} (hε : ε ≠ 0) (hγ : γ ≠ 0)
    (xstar zstar : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ -(1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z))
      (dotCLM (γ⁻¹ • (xstar - ε • zstar))) zstar := by
  have heq : (fun z : Fin d → ℝ ↦ -(1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z)) =
      fun z ↦ -(1 / (2 * ε * γ)) * (ε ^ 2 * hjNormSq (z - ε⁻¹ • xstar)) :=
    funext fun z ↦ by
      congr 1; unfold hjNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlin : xstar i - ε * z i = -ε * (z i - ε⁻¹ * xstar i) := by
        field_simp [hε]; ring
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]; ring
  rw [heq]
  have h_in : HasFDerivAt (fun z ↦ ε ^ 2 * hjNormSq (z - ε⁻¹ • xstar))
      (ε ^ 2 • dotCLM ((2 : ℝ) • (zstar - ε⁻¹ • xstar))) zstar :=
    (hasFDerivAt_hjNormSq_sub (ε⁻¹ • xstar) zstar).const_mul (ε ^ 2)
  refine (h_in.const_mul (-(1 / (2 * ε * γ)))).congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, dotCLM_apply, Pi.smul_apply, Pi.sub_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hε, hγ]; ring

set_option maxHeartbeats 800000 in
-- Long two-sided Evans perturbed test-function proof (upper and lower halves in one theorem).
/-- **Quantitative Periodic Homogenization Rate (`O(ε^{1/3})`, Capuzzo-Dolcetta–Ishii 2001):**
for arbitrary `d : ℕ`, `ℤ^d`-periodic coercive globally-Lipschitz `H`, bounded `L_f`-Lipschitz `f`,
and any families of bounded viscosity solutions `u_ε` of `u_ε(x) + H(x / ε, Du_ε(x)) = f(x)`
(`ε ∈ Ioc 0 1`) and `u₀` of `u₀(x) + lpvEffHam H (Du₀(x)) = f(x)` on `ℝ^d` (**zero `hcorr`,
zero `C¹` corrector, zero `u_ε` Lipschitz hypothesis!**):
**`∃ C > 0, ∀ ε ∈ Ioc 0 1, ∀ x : Fin d → ℝ, |u_ε x - u₀ x| ≤ C * ε ^ (1 / 3 : ℝ)`!**
Adapted from [capuzzodolcettaishii2001]; differs from the cited statement in formalization scope.
-/
@[main_result, cite capuzzodolcettaishii2001
  "Chapter VI, O(eps^(1/3)) quantitative periodic homogenization rate"
  (relation := adapted)]
theorem homogenization_rate_discounted
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    {uε : ℝ → (Fin d → ℝ) → ℝ} {u₀ : (Fin d → ℝ) → ℝ}
    {L_H L_f M_u L_0 L_c M_H0 : ℝ}
    (hLH : 0 ≤ L_H) (hLf : 0 ≤ L_f) (hMu : 0 ≤ M_u) (hL0 : 0 ≤ L_0)
    (hLc : 0 ≤ L_c) (hMH0 : 0 ≤ M_H0)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_lip : ∀ y₁ y₂ q₁ q₂,
      |H y₁ q₁ - H y₂ q₂| ≤ L_H * (hjNorm (y₁ - y₂) + hjNorm (q₁ - q₂)))
    (hH_bdd0 : ∀ y, |H y 0| ≤ M_H0)
    (hcoerc_cell : ∀ p : Fin d → ℝ, hjNorm p ≤ 2 * L_0 + 2 →
      ∀ y q, H y (p + q) ≤ M_H0 + L_H * (2 * L_0 + 2) → hjNorm q ≤ L_c)
    (hu₀_cont : Continuous u₀) (hu₀_bdd : ∀ x, |u₀ x| ≤ M_u)
    (hu₀_lip : ∀ x y, |u₀ x - u₀ y| ≤ L_0 * hjNorm (x - y))
    (huε_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, Continuous (uε ε))
    (huε_bdd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, |uε ε x| ≤ M_u)
    (hf_lip : ∀ x y, |f x - f y| ≤ L_f * hjNorm (x - y))
    (hu₀_sol : IsViscSol (fun x r p ↦ r + lpvEffHam H p - f x) u₀)
    (huε_sol : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsViscSol (fun x r p ↦ r + H ((ε⁻¹) • x) p - f x) (uε ε)) :
    ∃ C > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : Fin d → ℝ,
      |uε ε x - u₀ x| ≤ C * ε ^ (1 / 3 : ℝ) := by
  set M_cell := M_H0 + L_H * (2 * L_0 + 2)
  have hMcell_nn : 0 ≤ M_cell := by positivity
  have hH_bdd_p : ∀ p : Fin d → ℝ, hjNorm p ≤ 2 * L_0 + 2 → ∀ y, |H y p| ≤ M_cell :=
    fun p hp y ↦ by
      have hd := hH_lip y y p 0
      simp only [sub_self, hjNorm_zero, zero_add, sub_zero] at hd
      have h1 := (abs_sub_abs_le_abs_sub (H y p) (H y 0)).trans hd
      linarith [hH_bdd0 y, mul_le_mul_of_nonneg_left hp hLH]
  have hH_lip_p : ∀ y q₁ q₂, |H y q₁ - H y q₂| ≤ L_H * hjNorm (q₁ - q₂) := fun y q₁ q₂ ↦ by
    simpa [sub_self, hjNorm_zero] using hH_lip y y q₁ q₂
  have hH_bar_lip : ∀ p₁ p₂ : Fin d → ℝ,
      hjNorm p₁ ≤ 2 * L_0 + 2 → hjNorm p₂ ≤ 2 * L_0 + 2 →
      |lpvEffHam H p₁ - lpvEffHam H p₂| ≤ L_H * hjNorm (p₁ - p₂) := fun p₁ p₂ hp₁ hp₂ ↦ by
    obtain ⟨c₁, w₁, _, hw₁c, hw₁p, _, hw₁l, hs₁⟩ :=
      lpv_cell_problem_exists hMcell_nn hLc hH_cont hH_per (hH_bdd_p p₁ hp₁) (hcoerc_cell p₁ hp₁)
    obtain ⟨c₂, w₂, _, hw₂c, hw₂p, _, hw₂l, hs₂⟩ :=
      lpv_cell_problem_exists hMcell_nn hLc hH_cont hH_per (hH_bdd_p p₂ hp₂) (hcoerc_cell p₂ hp₂)
    exact lpvEffHam_lipschitz_of_corrector hLc hH_cont hH_lip_p
      hw₁c hw₂c hw₁p hw₂p hw₁l hw₂l hs₁ hs₂
  set B_v := L_c * Real.sqrt (d : ℝ)
  have hBv_nn : 0 ≤ B_v := by positivity
  set C₁ := Real.sqrt (4 * B_v)
  set C := max (L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁) + 1) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun ε hε x_eval ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  set α := ε ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hε_pos _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one hε_pos.le hε_le1 (by norm_num)
  have hα_cube : α ^ 3 = ε := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]; norm_num
  have hε_le_α : ε ≤ α := by rw [← hα_cube]; nlinarith [sq_nonneg α, hα_pos, hα_le1]
  have hα2_le_α : α ^ 2 ≤ α := by nlinarith [hα_pos, hα_le1]
  set γ := ε * α
  have hγ_pos : 0 < γ := mul_pos hε_pos hα_pos
  have hβ_pick : ∀ τ > (0 : ℝ), ∃ β > (0 : ℝ),
      β ≤ 1 / (32 * (M_u + 1)) ∧
      β * hjNormSq x_eval ≤ τ / 2 ∧
      (L_H + 1) * (8 * Real.sqrt (β * (M_u + 1))) ≤ τ / 2 := fun τ hτ ↦ by
    let β := min (min (1 / (32 * (M_u + 1))) (τ / (2 * (hjNormSq x_eval + 1))))
      ((τ / (2 * (L_H + 1) * 8 + 1)) ^ 2 / (M_u + 1))
    have hβ_pos : 0 < β := lt_min
      (lt_min (by positivity) (by have := hjNormSq_nonneg x_eval; positivity))
      (by have := hτ.le; positivity)
    refine ⟨β, hβ_pos, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · have hb : β ≤ τ / (2 * (hjNormSq x_eval + 1)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have := (le_div_iff₀
        (by have := hjNormSq_nonneg x_eval; positivity : 0 < 2 * (hjNormSq x_eval + 1))).mp hb
      nlinarith [hjNormSq_nonneg x_eval]
    · have hb : β ≤ (τ / (2 * (L_H + 1) * 8 + 1)) ^ 2 / (M_u + 1) := min_le_right _ _
      have hsq : β * (M_u + 1) ≤ (τ / (2 * (L_H + 1) * 8 + 1)) ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < M_u + 1)).mp hb
      have hrt : Real.sqrt (β * (M_u + 1)) ≤ τ / (2 * (L_H + 1) * 8 + 1) :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by have := hτ.le; positivity))
      have h1 := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ (L_H + 1) * 8)
      have h2 : (L_H + 1) * 8 * (τ / (2 * (L_H + 1) * 8 + 1)) ≤ τ / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hτ, hLH]
      linarith
  have hrt_le_all : ∀ β > (0 : ℝ), Real.sqrt (2 * β * M_u) ≤ 2 * Real.sqrt (β * (M_u + 1)) :=
    fun β hβ_pos ↦ by
      have h1 : Real.sqrt (2 * β * M_u) ≤ Real.sqrt (4 * (β * (M_u + 1))) :=
        Real.sqrt_le_sqrt (by nlinarith [hβ_pos, hMu])
      have h2 : Real.sqrt (4 * (β * (M_u + 1))) = 2 * Real.sqrt (β * (M_u + 1)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact h1.trans_eq h2
  have hsmall_rt : ∀ β > (0 : ℝ), β ≤ 1 / (32 * (M_u + 1)) →
      Real.sqrt (2 * β * M_u) ≤ 1 / 4 := fun β hβ_pos hβ_small ↦ by
    have h8 : 2 * β * M_u ≤ 1 / 16 := by
      have := (le_div_iff₀ (by positivity : 0 < 32 * (M_u + 1))).mp hβ_small; nlinarith
    exact (Real.sqrt_le_sqrt h8).trans_eq (by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  -- Helper: global maximizer of `g₁(x) - g₂(y) - (1/(2α))‖x-y‖² - (β/2)(‖x‖²+‖y‖²)`.
  have hex_max_G : ∀ {g₁ g₂ : (Fin d → ℝ) → ℝ} {β : ℝ},
      0 < β → Continuous g₁ → Continuous g₂ →
      (∀ x, |g₁ x| ≤ M_u) → (∀ y, |g₂ y| ≤ M_u) →
      ∃ (x₀ y₀ : Fin d → ℝ),
        ∀ x y, g₁ x - g₂ y - (1 / (2 * α)) * hjNormSq (x - y) -
            (β / 2) * (hjNormSq x + hjNormSq y) ≤
          g₁ x₀ - g₂ y₀ - (1 / (2 * α)) * hjNormSq (x₀ - y₀) -
            (β / 2) * (hjNormSq x₀ + hjNormSq y₀) := by
    intro g₁ g₂ β hβ_pos hg₁ hg₂ hb₁ hb₂
    let G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
      g₁ p.1 - g₂ p.2 - (1 / (2 * α)) * hjNormSq (p.1 - p.2) -
        (β / 2) * (hjNormSq p.1 + hjNormSq p.2)
    have hG_cont : Continuous G :=
      ((hg₁.comp continuous_fst).sub (hg₂.comp continuous_snd)).sub
        (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_snd)))
        |>.sub (continuous_const.mul ((continuous_hjNormSq.comp continuous_fst).add
          (continuous_hjNormSq.comp continuous_snd)))
    let R_G := Real.sqrt (max (8 * M_u / β) 0) + 1
    obtain ⟨⟨x₀, y₀⟩, _, hmax_K⟩ := ((isCompact_hjClosedBall 0 R_G).prod
      (isCompact_hjClosedBall 0 R_G)).exists_isMaxOn
      ⟨(0, 0), ⟨by
        change hjNorm (0 - 0) ≤ R_G; rw [sub_self, hjNorm_zero]; dsimp [R_G]; positivity,
       by
        change hjNorm (0 - 0) ≤ R_G; rw [sub_self, hjNorm_zero]; dsimp [R_G]; positivity⟩⟩
      hG_cont.continuousOn
    refine ⟨x₀, y₀, fun x y ↦ ?_⟩
    by_cases hm : hjNorm (x - 0) ≤ R_G ∧ hjNorm (y - 0) ≤ R_G
    · exact hmax_K (show (x, y) ∈
        { x | hjNorm (x - 0) ≤ R_G } ×ˢ { x | hjNorm (x - 0) ≤ R_G } from hm)
    · have hbig : 8 * M_u / β < hjNormSq x + hjNormSq y := by
        have hor : R_G < hjNorm x ∨ R_G < hjNorm y := by
          simp only [not_and_or, not_le, sub_zero] at hm; exact hm
        rcases hor with h | h
        · have hs : Real.sqrt (max (8 * M_u / β) 0) < hjNorm x := by dsimp [R_G] at h; linarith
          have := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (le_max_right _ _)] at this
          linarith [(le_max_left (8 * M_u / β) 0).trans_lt this, hjNormSq_nonneg y]
        · have hs : Real.sqrt (max (8 * M_u / β) 0) < hjNorm y := by dsimp [R_G] at h; linarith
          have := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (le_max_right _ _)] at this
          linarith [(le_max_left (8 * M_u / β) 0).trans_lt this, hjNormSq_nonneg x]
      have hlt : G (x, y) ≤ G (0, 0) := by
        have hmul : 8 * M_u < β * (hjNormSq x + hjNormSq y) :=
          by linarith [(div_lt_iff₀ hβ_pos).mp hbig]
        dsimp [G]; simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero, add_zero]
        change g₁ x - g₂ y - (1 / (2 * α)) * hjNormSq (x - y) -
            (β / 2) * (hjNormSq x + hjNormSq y) ≤ g₁ 0 - g₂ 0
        linarith [(abs_le.mp (hb₁ x)).2, (abs_le.mp (hb₂ y)).1,
          (abs_le.mp (hb₁ 0)).1, (abs_le.mp (hb₂ 0)).2,
          mul_nonneg (by positivity : 0 ≤ 1 / (2 * α)) (hjNormSq_nonneg (x - y))]
      exact hlt.trans (hmax_K ⟨by
        change hjNorm (0 - 0) ≤ R_G; rw [sub_self, hjNorm_zero]; dsimp [R_G]; positivity,
       by
        change hjNorm (0 - 0) ≤ R_G; rw [sub_self, hjNorm_zero]; dsimp [R_G]; positivity⟩)
  -- Helper: global maximizer of `g₁ x - (1/(2α))‖x-y₀‖² - (β/2)‖x‖² - (1/(2α))‖x-x₀‖²
  --   - ε * v z - (1/(2γ))‖x - ε•z‖²`.
  have hex_max_Ψ : ∀ {g₁ v : (Fin d → ℝ) → ℝ} {x₀ y₀ : Fin d → ℝ} {β : ℝ},
      0 ≤ β → Continuous g₁ → Continuous v → IsPeriodicZd v →
      (∀ x, |g₁ x| ≤ M_u) →
      ∃ (xstar zstar : Fin d → ℝ),
        ∀ x z, g₁ x - (1 / (2 * α)) * hjNormSq (x - y₀) - (β / 2) * hjNormSq x -
            (1 / (2 * α)) * hjNormSq (x - x₀) - ε * v z -
            (1 / (2 * γ)) * hjNormSq (x - ε • z) ≤
          g₁ xstar - (1 / (2 * α)) * hjNormSq (xstar - y₀) - (β / 2) * hjNormSq xstar -
            (1 / (2 * α)) * hjNormSq (xstar - x₀) - ε * v zstar -
            (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) := by
    intro g₁ v x₀ y₀ β hβ_nn hg₁ hv hvp hgb
    obtain ⟨B_v0, _, hvb⟩ := hvp.exists_abs_le hv
    let Ψ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
      g₁ p.1 - (1 / (2 * α)) * hjNormSq (p.1 - y₀) - (β / 2) * hjNormSq p.1 -
        (1 / (2 * α)) * hjNormSq (p.1 - x₀) - ε * v p.2 -
        (1 / (2 * γ)) * hjNormSq (p.1 - ε • p.2)
    have hΨ_cont : Continuous Ψ :=
      (((((hg₁.comp continuous_fst).sub
        (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_const)))).sub
        (continuous_const.mul (continuous_hjNormSq.comp continuous_fst))).sub
        (continuous_const.mul (continuous_hjNormSq.comp (continuous_fst.sub continuous_const)))).sub
        (continuous_const.mul (hv.comp continuous_snd))).sub
        (continuous_const.mul (continuous_hjNormSq.comp
          (continuous_fst.sub (continuous_snd.const_smul ε))))
    let C_Ψ := 2 * M_u + 2 * ε * B_v0 + (1 / (2 * α)) * hjNormSq (x₀ - y₀) +
      (β / 2) * hjNormSq x₀
    let R_x := Real.sqrt (max (2 * α * C_Ψ) 0) + hjNorm x₀ + 1
    let R_z := (R_x + Real.sqrt (max (2 * γ * C_Ψ) 0)) / ε + 1
    have hmem0 : (x₀, ε⁻¹ • x₀) ∈
        { x | hjNorm (x - 0) ≤ R_x } ×ˢ { z | hjNorm (z - 0) ≤ R_z } :=
      ⟨by change hjNorm (x₀ - 0) ≤ R_x; rw [sub_zero]; dsimp [R_x];
            linarith [Real.sqrt_nonneg (max (2 * α * C_Ψ) 0)], by
        change hjNorm (ε⁻¹ • x₀ - 0) ≤ R_z
        rw [sub_zero, hjNorm_smul, abs_of_pos (inv_pos.mpr hε_pos), inv_mul_eq_div]
        dsimp [R_z, R_x]
        have := div_le_div_of_nonneg_right
          (show hjNorm x₀ ≤ Real.sqrt (max (2 * α * C_Ψ) 0) + hjNorm x₀ + 1 +
            Real.sqrt (max (2 * γ * C_Ψ) 0) by
              linarith [Real.sqrt_nonneg (max (2 * α * C_Ψ) 0),
                Real.sqrt_nonneg (max (2 * γ * C_Ψ) 0)]) hε_pos.le
        linarith⟩
    obtain ⟨⟨xstar, zstar⟩, _, hmax_K⟩ :=
      ((isCompact_hjClosedBall 0 R_x).prod (isCompact_hjClosedBall 0 R_z)).exists_isMaxOn
        ⟨(x₀, ε⁻¹ • x₀), hmem0⟩ hΨ_cont.continuousOn
    refine ⟨xstar, zstar, fun x z ↦ ?_⟩
    by_cases hm : hjNorm (x - 0) ≤ R_x ∧ hjNorm (z - 0) ≤ R_z
    · exact hmax_K (show (x, z) ∈
        { x | hjNorm (x - 0) ≤ R_x } ×ˢ { z | hjNorm (z - 0) ≤ R_z } from hm)
    · have hΨ_0 : -M_u - (1 / (2 * α)) * hjNormSq (x₀ - y₀) - (β / 2) * hjNormSq x₀ -
          ε * B_v0 ≤ Ψ (x₀, ε⁻¹ • x₀) := by
        dsimp [Ψ]; simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
          smul_inv_smul₀ hε_pos.ne']
        have hv1 := mul_le_mul_of_nonneg_left (abs_le.mp (hvb (ε⁻¹ • x₀))).2 hε_pos.le
        linarith [(abs_le.mp (hgb x₀)).1, hv1]
      have hΨ_big : Ψ (x, z) ≤ M_u + ε * B_v0 -
          (1 / (2 * α)) * hjNormSq (x - x₀) - (1 / (2 * γ)) * hjNormSq (x - ε • z) := by
        dsimp [Ψ]
        have hv1 := mul_le_mul_of_nonneg_left (abs_le.mp (hvb z)).1 hε_pos.le
        linarith [(abs_le.mp (hgb x)).2, hv1,
          mul_nonneg (by positivity : 0 ≤ 1 / (2 * α)) (hjNormSq_nonneg (x - y₀)),
          mul_nonneg (by positivity : 0 ≤ β / 2) (hjNormSq_nonneg x)]
      have hpen : C_Ψ < (1 / (2 * α)) * hjNormSq (x - x₀) +
          (1 / (2 * γ)) * hjNormSq (x - ε • z) := by
        simp only [not_and_or, not_le, sub_zero] at hm
        have hx_case : R_x < hjNorm x → C_Ψ < (1 / (2 * α)) * hjNormSq (x - x₀) +
            (1 / (2 * γ)) * hjNormSq (x - ε • z) := fun hx_big ↦ by
          have h1 : Real.sqrt (max (2 * α * C_Ψ) 0) < hjNorm (x - x₀) := by
            have htri := hjNorm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri
            dsimp [R_x] at hx_big; linarith
          have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [hjNorm_sq, Real.sq_sqrt (le_max_right _ _)] at hsq
          have h2 := (le_max_left (2 * α * C_Ψ) 0).trans_lt hsq
          have h3 : C_Ψ < (1 / (2 * α)) * hjNormSq (x - x₀) := by
            rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
          linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * γ)) (hjNormSq_nonneg (x - ε • z))]
        rcases hm with hx_big | hz_big
        · exact hx_case hx_big
        · by_cases hx_big : R_x < hjNorm x
          · exact hx_case hx_big
          · push Not at hx_big
            have h1 : Real.sqrt (max (2 * γ * C_Ψ) 0) < hjNorm (x - ε • z) := by
              have hεz : R_x + Real.sqrt (max (2 * γ * C_Ψ) 0) < ε * hjNorm z := by
                dsimp [R_z] at hz_big
                have := (div_lt_iff₀ hε_pos).mp (by linarith : _ < hjNorm z); linarith
              have htri := hjNorm_add_le (ε • z - x) x
              rw [sub_add_cancel, hjNorm_sub_comm, hjNorm_smul, abs_of_pos hε_pos] at htri
              linarith
            have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rw [hjNorm_sq, Real.sq_sqrt (le_max_right _ _)] at hsq
            have h2 := (le_max_left (2 * γ * C_Ψ) 0).trans_lt hsq
            have h3 : C_Ψ < (1 / (2 * γ)) * hjNormSq (x - ε • z) := by
              rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
            linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * α)) (hjNormSq_nonneg (x - x₀))]
      exact (by dsimp [C_Ψ] at hpen; linarith : Ψ (x, z) ≤ Ψ (x₀, ε⁻¹ • x₀)).trans (hmax_K hmem0)
  -- Upper bound: `uε ε x_eval - u₀ x_eval ≤ C * α`!
  have hupper : uε ε x_eval - u₀ x_eval ≤ C * α := by
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨β, hβ_pos, hβ_small, hβ_x, hβ_rt⟩ := hβ_pick τ hτ
    obtain ⟨x₀, y₀, hmax_G⟩ := hex_max_G hβ_pos (huε_cont ε hε) hu₀_cont (huε_bdd ε hε) hu₀_bdd
    have hβ_xy : β * (hjNormSq x₀ + hjNormSq y₀) ≤ 8 * M_u := by
      have h1 := hmax_G 0 0
      rw [sub_self, hjNormSq_zero, mul_zero, sub_zero, add_zero] at h1
      have hpen : 0 ≤ (1 / (2 * α)) * hjNormSq (x₀ - y₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      linarith [h1, hpen, (abs_le.mp (huε_bdd ε hε x₀)).2, (abs_le.mp (hu₀_bdd y₀)).1,
        (abs_le.mp (huε_bdd ε hε 0)).1, (abs_le.mp (hu₀_bdd 0)).2]
    have hβx₀ : β * hjNorm x₀ ≤ 2 * Real.sqrt (2 * β * M_u) := by
      have hsq : (β * hjNorm x₀) ^ 2 ≤ 8 * β * M_u := by
        rw [mul_pow, hjNorm_sq]; nlinarith [hβ_xy, hjNormSq_nonneg y₀, hβ_pos]
      have hrt : Real.sqrt ((β * hjNorm x₀) ^ 2) ≤ 2 * Real.sqrt (2 * β * M_u) :=
        (Real.sqrt_le_sqrt hsq).trans_eq (by
          rw [show 8 * β * M_u = 4 * (2 * β * M_u) by ring, Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
      rwa [Real.sqrt_sq (mul_nonneg hβ_pos.le (hjNorm_nonneg x₀))] at hrt
    have hβy₀ : β * hjNorm y₀ ≤ 2 * Real.sqrt (2 * β * M_u) := by
      have hsq : (β * hjNorm y₀) ^ 2 ≤ 8 * β * M_u := by
        rw [mul_pow, hjNorm_sq]; nlinarith [hβ_xy, hjNormSq_nonneg x₀, hβ_pos]
      have hrt : Real.sqrt ((β * hjNorm y₀) ^ 2) ≤ 2 * Real.sqrt (2 * β * M_u) :=
        (Real.sqrt_le_sqrt hsq).trans_eq (by
          rw [show 8 * β * M_u = 4 * (2 * β * M_u) by ring, Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
      rwa [Real.sqrt_sq (mul_nonneg hβ_pos.le (hjNorm_nonneg y₀))] at hrt
    set p₀ := α⁻¹ • (x₀ - y₀)
    have hrt_half := hsmall_rt β hβ_pos hβ_small
    have hp₀_le : hjNorm p₀ ≤ 2 * L_0 + 1 := by
      have h1 := hmax_G x₀ x₀
      rw [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
      have hsq_diff : hjNormSq x₀ - hjNormSq y₀ ≤ (hjNorm x₀ + hjNorm y₀) * hjNorm (x₀ - y₀) := by
        have h : hjNormSq x₀ - hjNormSq y₀ = ∑ i : Fin d, (x₀ i + y₀ i) * (x₀ i - y₀ i) := by
          unfold hjNormSq; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h]
        exact ((le_abs_self _).trans (abs_dotProduct_le_hjNorm (x₀ + y₀) (x₀ - y₀))).trans
          (mul_le_mul_of_nonneg_right (hjNorm_add_le x₀ y₀) (hjNorm_nonneg _))
      have hlip_u := (le_abs_self _).trans (hu₀_lip x₀ y₀)
      have hmul_b := mul_le_mul_of_nonneg_left hsq_diff (by positivity : 0 ≤ β / 2)
      have hmul : (1 / (2 * α)) * hjNorm (x₀ - y₀) ^ 2 ≤
          (L_0 + (β * hjNorm x₀ + β * hjNorm y₀) / 2) * hjNorm (x₀ - y₀) := by
        rw [hjNorm_sq]
        linarith [h1, hlip_u, hmul_b]
      rw [hjNorm_smul, abs_of_pos (inv_pos.mpr hα_pos)]
      by_cases hz : hjNorm (x₀ - y₀) = 0
      · rw [hz, mul_zero]; positivity
      · have hp : 0 < hjNorm (x₀ - y₀) := lt_of_le_of_ne (hjNorm_nonneg _) (Ne.symm hz)
        have hdiv : (1 / (2 * α)) * hjNorm (x₀ - y₀) ≤
            L_0 + (β * hjNorm x₀ + β * hjNorm y₀) / 2 := by
          have := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr hp).le
          have hL' : (1 / (2 * α)) * hjNorm (x₀ - y₀) ^ 2 * (hjNorm (x₀ - y₀))⁻¹ =
              (1 / (2 * α)) * hjNorm (x₀ - y₀) := by field_simp [hp.ne']
          have hR' : (L_0 + (β * hjNorm x₀ + β * hjNorm y₀) / 2) * hjNorm (x₀ - y₀) *
              (hjNorm (x₀ - y₀))⁻¹ = L_0 + (β * hjNorm x₀ + β * hjNorm y₀) / 2 := by
            field_simp [hp.ne']
          linarith
        have h2 : α⁻¹ * hjNorm (x₀ - y₀) = 2 * ((1 / (2 * α)) * hjNorm (x₀ - y₀)) := by
          have hα_ne : α ≠ 0 := hα_pos.ne'
          calc α⁻¹ * hjNorm (x₀ - y₀)
              = (2 * (1 / (2 * α))) * hjNorm (x₀ - y₀) := by
                  congr 1; field_simp [hα_ne]
            _ = 2 * ((1 / (2 * α)) * hjNorm (x₀ - y₀)) := by ring
        have hdiv2 : 2 * ((1 / (2 * α)) * hjNorm (x₀ - y₀)) ≤
            2 * (L_0 + (β * hjNorm x₀ + β * hjNorm y₀) / 2) := by linarith [hdiv]
        rw [h2]; linarith [hdiv2, hβx₀, hβy₀, hrt_half]
    have hp₀_le2 : hjNorm p₀ ≤ 2 * L_0 + 2 := by linarith
    have hp₀_shift : hjNorm (p₀ - β • y₀) ≤ 2 * L_0 + 2 := by
      have htri := hjNorm_sub_le_add p₀ (β • y₀)
      have hβs : hjNorm (β • y₀) = β * hjNorm y₀ := by
        rw [hjNorm_smul, abs_of_pos hβ_pos]
      linarith [htri, hβs, hβy₀, hrt_half]
    have hφ_y₀ : HasFDerivAt
        (fun y ↦ uε ε x₀ - (1 / (2 * α)) * hjNormSq (x₀ - y) - (β / 2) * hjNormSq x₀ -
          (β / 2) * hjNormSq y) (dotCLM (p₀ - β • y₀)) y₀ := by
      simp_rw [hjNormSq_sub_comm x₀]
      refine ((((hasFDerivAt_const (𝕜 := ℝ) (uε ε x₀) y₀).sub
        ((hasFDerivAt_hjNormSq_sub x₀ y₀).const_mul (1 / (2 * α)))).sub
        (hasFDerivAt_const (𝕜 := ℝ) ((β / 2) * hjNormSq x₀) y₀)).sub
        ((hasFDerivAt_hjNormSq y₀).const_mul (β / 2))).congr_fderiv ?_
      ext w
      simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, dotCLM_apply, p₀,
        Pi.sub_apply, Pi.smul_apply, zero_sub, sub_zero, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hα_pos.ne']; ring
    have hu₀_sup := hu₀_sol.2.2 y₀ _ (p₀ - β • y₀) hφ_y₀
      (Filter.Eventually.of_forall fun y ↦ by have := hmax_G x₀ y; linarith)
    obtain ⟨vδ, hvδ_cont, hvδ_per, _, hvδ_lip, hvδ_sol⟩ :=
      lpv_discounted_exists hα_pos hMcell_nn hLc hH_cont hH_per
        (hH_bdd_p p₀ hp₀_le2) (hcoerc_cell p₀ hp₀_le2)
    have hvδ_rate := lpv_discounted_rate hα_pos hMcell_nn hLc hH_cont hH_per
      (hH_bdd_p p₀ hp₀_le2) (hcoerc_cell p₀ hp₀_le2) hvδ_cont hvδ_per hvδ_sol
    have hvδ_osc : ∀ z₁ z₂, |vδ z₁ - vδ z₂| ≤ B_v := fun z₁ z₂ ↦ by
      rw [← hvδ_per.eq_fract z₁, ← hvδ_per.eq_fract z₂]
      refine (hvδ_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hLc)
      refine (hjNorm_le_sqrt_d_mul_norm _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [Int.fract_nonneg (z₁ i), Int.fract_lt_one (z₁ i),
          Int.fract_nonneg (z₂ i), Int.fract_lt_one (z₂ i)]
    obtain ⟨xstar, zstar, hmax_Ψ⟩ :=
      hex_max_Ψ (x₀ := x₀) (y₀ := y₀) hβ_pos.le (huε_cont ε hε)
        hvδ_cont hvδ_per (huε_bdd ε hε)
    have hΨ_comp := hmax_Ψ x₀ (ε⁻¹ • x₀)
    have hG_xstar : uε ε xstar - (1 / (2 * α)) * hjNormSq (xstar - y₀) - (β / 2) * hjNormSq xstar ≤
        uε ε x₀ - (1 / (2 * α)) * hjNormSq (x₀ - y₀) - (β / 2) * hjNormSq x₀ := by
      linarith [hmax_G xstar y₀]
    have hx_diff_sq : (1 / (2 * α)) * hjNormSq (xstar - x₀) ≤ ε * B_v := by
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at hΨ_comp
      have hpen_nn : 0 ≤ (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have hv_bd : ε * (vδ (ε⁻¹ • x₀) - vδ zstar) ≤ ε * B_v :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvδ_osc _ _)) hε_pos.le
      linarith only [hΨ_comp, hG_xstar, hpen_nn, hv_bd]
    have hx_diff : hjNorm (xstar - x₀) ≤ C₁ * α ^ 2 := by
      have hsq : hjNorm (xstar - x₀) ^ 2 ≤ (C₁ * α ^ 2) ^ 2 := by
        rw [hjNorm_sq, mul_pow, show C₁ ^ 2 = 4 * B_v from Real.sq_sqrt (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hx_diff_sq (by positivity : 0 ≤ 2 * α)
        rw [show 2 * α * ((1 / (2 * α)) * hjNormSq (xstar - x₀)) = hjNormSq (xstar - x₀) by
          field_simp [hα_pos.ne']] at h1
        have hR' : 2 * α * (ε * B_v) = 2 * B_v * (α ^ 2) ^ 2 := by rw [← hα_cube]; ring
        have hnn : 0 ≤ 2 * B_v * (α ^ 2) ^ 2 := by positivity
        linarith only [h1, hR', hnn]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (hjNorm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    have hxz_diff : hjNorm (ε⁻¹ • xstar - zstar) ≤ 2 * L_c * α := by
      have h1 := hmax_Ψ xstar (ε⁻¹ • xstar)
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at h1
      have hscale : ε * hjNorm (ε⁻¹ • xstar - zstar) = hjNorm (xstar - ε • zstar) := by
        rw [← show ε • (ε⁻¹ • xstar - zstar) = xstar - ε • zstar by
          rw [smul_sub, smul_inv_smul₀ hε_pos.ne'], hjNorm_smul, abs_of_pos hε_pos]
      have hsq : (1 / (2 * γ)) * hjNorm (xstar - ε • zstar) ^ 2 ≤
          L_c * hjNorm (xstar - ε • zstar) := by
        rw [hjNorm_sq]
        have := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hvδ_lip (ε⁻¹ • xstar) zstar)) hε_pos.le
        rw [show ε * (L_c * hjNorm (ε⁻¹ • xstar - zstar)) =
          L_c * (ε * hjNorm (ε⁻¹ • xstar - zstar)) by ring, hscale] at this
        linarith
      have hlin : hjNorm (xstar - ε • zstar) ≤ 2 * L_c * γ := by
        by_cases hz : hjNorm (xstar - ε • zstar) = 0
        · rw [hz]; positivity
        · have hp : 0 < hjNorm (xstar - ε • zstar) := lt_of_le_of_ne (hjNorm_nonneg _) (Ne.symm hz)
          have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * γ)
          have heq : 2 * γ * (1 / (2 * γ)) = 1 := by field_simp [hγ_pos.ne']
          have h2 : hjNorm (xstar - ε • zstar) ^ 2 ≤
              2 * L_c * γ * hjNorm (xstar - ε • zstar) := calc
            hjNorm (xstar - ε • zstar) ^ 2
                = 2 * γ * ((1 / (2 * γ)) * hjNorm (xstar - ε • zstar) ^ 2) := by
                    rw [← mul_assoc, heq, one_mul]
              _ ≤ 2 * γ * (L_c * hjNorm (xstar - ε • zstar)) := h1
              _ = 2 * L_c * γ * hjNorm (xstar - ε • zstar) := by ring
          exact le_of_mul_le_mul_right (by simpa [sq] using h2) hp
      rw [← mul_le_mul_iff_right₀ hε_pos, hscale]; exact hlin.trans_eq (by dsimp [γ]; ring)
    have hβxstar : β * hjNorm xstar ≤ 2 * Real.sqrt (2 * β * M_u) + C₁ * α ^ 2 := by
      have htri := hjNorm_add_le (xstar - x₀) x₀; rw [sub_add_cancel] at htri
      have hβ_le1 : β ≤ 1 := hβ_small.trans (by rw [div_le_one (by positivity)]; linarith)
      calc β * hjNorm xstar
          ≤ β * (hjNorm (xstar - x₀) + hjNorm x₀) :=
              mul_le_mul_of_nonneg_left htri hβ_pos.le
        _ = β * hjNorm x₀ + β * hjNorm (xstar - x₀) := by ring
        _ ≤ 2 * Real.sqrt (2 * β * M_u) + 1 * (C₁ * α ^ 2) :=
            add_le_add hβx₀ (mul_le_mul hβ_le1 hx_diff (hjNorm_nonneg _) zero_le_one)
        _ = 2 * Real.sqrt (2 * β * M_u) + C₁ * α ^ 2 := by ring
    set rstar := γ⁻¹ • (xstar - ε • zstar)
    set qx := α⁻¹ • (xstar - y₀) + β • xstar + α⁻¹ • (xstar - x₀) + rstar
    have hφ_x : HasFDerivAt
        (fun x ↦ (1 / (2 * α)) * hjNormSq (x - y₀) + (β / 2) * hjNormSq x +
          (1 / (2 * α)) * hjNormSq (x - x₀) + ε * vδ zstar +
          (1 / (2 * γ)) * hjNormSq (x - ε • zstar)) (dotCLM qx) xstar := by
      refine (((((hasFDerivAt_hjNormSq_sub y₀ xstar).const_mul (1 / (2 * α))).add
        ((hasFDerivAt_hjNormSq xstar).const_mul (β / 2))).add
        ((hasFDerivAt_hjNormSq_sub x₀ xstar).const_mul (1 / (2 * α)))).add
        (hasFDerivAt_const (𝕜 := ℝ) (ε * vδ zstar) xstar) |>.add
        ((hasFDerivAt_hjNormSq_sub (ε • zstar) xstar).const_mul (1 / (2 * γ)))).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, qx, rstar,
        Pi.add_apply, Pi.smul_apply, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hα_pos.ne', hγ_pos.ne']
    have hφ_z : HasFDerivAt
        (fun z ↦ -(1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z)) (dotCLM rstar) zstar :=
      hasFDerivAt_neg_hjNormSq_sub_smul hε_pos.ne' hγ_pos.ne' xstar zstar
    have huε_sub := (huε_sol ε hε).2.1 xstar _ qx hφ_x
      (Filter.Eventually.of_forall fun x ↦ by
        have hx := hmax_Ψ x zstar
        change uε ε x - ((1 / (2 * α)) * hjNormSq (x - y₀) + (β / 2) * hjNormSq x +
          (1 / (2 * α)) * hjNormSq (x - x₀) + ε * vδ zstar +
          (1 / (2 * γ)) * hjNormSq (x - ε • zstar)) ≤
          uε ε xstar - ((1 / (2 * α)) * hjNormSq (xstar - y₀) +
          (β / 2) * hjNormSq xstar + (1 / (2 * α)) * hjNormSq (xstar - x₀) +
          ε * vδ zstar + (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar))
        simp only [sub_add_eq_sub_sub]; exact hx)
    have hvδ_sup := hvδ_sol.2.2 zstar _ rstar hφ_z (Filter.Eventually.of_forall fun z ↦ by
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hle0 : ε * vδ zstar + (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) ≤
          ε * vδ z + (1 / (2 * γ)) * hjNormSq (xstar - ε • z) :=
        by linarith only [hmax_Ψ xstar z]
      have hmul := mul_le_mul_of_nonneg_left hle0 (inv_pos.mpr hε_pos).le
      have hL1 : ε⁻¹ * (ε * vδ zstar + (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar)) =
          vδ zstar - (-(1 / (2 * ε * γ)) * hjNormSq (xstar - ε • zstar)) := by
        field_simp [hε_ne, hγ_pos.ne']; ring
      have hR1 : ε⁻¹ * (ε * vδ z + (1 / (2 * γ)) * hjNormSq (xstar - ε • z)) =
          vδ z - (-(1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z)) := by
        field_simp [hε_ne, hγ_pos.ne']; ring
      rwa [hL1, hR1] at hmul)
    have hH_bar_diff : lpvEffHam H (p₀ - β • y₀) - lpvEffHam H p₀ ≤ L_H * (β * hjNorm y₀) := by
      have h := (le_abs_self _).trans (hH_bar_lip (p₀ - β • y₀) p₀ hp₀_shift hp₀_le2)
      rwa [show p₀ - β • y₀ - p₀ = -(β • y₀) by abel, hjNorm_neg, hjNorm_smul,
        abs_of_pos hβ_pos] at h
    have hH_err : H zstar (p₀ + rstar) - H (ε⁻¹ • xstar) qx ≤
        L_H * (2 * L_c * α + 2 * C₁ * α + β * hjNorm xstar) := by
      refine ((le_abs_self _).trans (hH_lip zstar (ε⁻¹ • xstar) (p₀ + rstar) qx)).trans
        (mul_le_mul_of_nonneg_left ?_ hLH)
      have h1 : hjNorm (zstar - ε⁻¹ • xstar) ≤ 2 * L_c * α := by
        rw [hjNorm_sub_comm]; exact hxz_diff
      have h2 : hjNorm (p₀ + rstar - qx) ≤ 2 * C₁ * α + β * hjNorm xstar := by
        rw [show p₀ + rstar - qx = -((2 * α⁻¹) • (xstar - x₀) + β • xstar) by
          dsimp [qx, p₀]; funext i; simp; ring, hjNorm_neg]
        refine (hjNorm_add_le _ _).trans ?_
        rw [hjNorm_smul, hjNorm_smul, abs_of_pos (by positivity : 0 < 2 * α⁻¹), abs_of_pos hβ_pos]
        have := mul_le_mul_of_nonneg_left hx_diff (by positivity : 0 ≤ 2 * α⁻¹)
        rw [show 2 * α⁻¹ * (C₁ * α ^ 2) = 2 * C₁ * α by field_simp [hα_pos.ne']] at this
        linarith
      linarith
    have hf_err : f xstar - f y₀ ≤ L_f * (C₁ * α ^ 2 + (2 * L_0 + 1) * α) := by
      refine ((le_abs_self _).trans (hf_lip xstar y₀)).trans (mul_le_mul_of_nonneg_left ?_ hLf)
      have htri := hjNorm_sub_triangle xstar x₀ y₀
      have hxy : hjNorm (x₀ - y₀) ≤ (2 * L_0 + 1) * α := by
        have := mul_le_mul_of_nonneg_left hp₀_le hα_pos.le
        rw [hjNorm_smul, abs_of_pos (inv_pos.mpr hα_pos)] at this
        rw [show α * (α⁻¹ * hjNorm (x₀ - y₀)) = hjNorm (x₀ - y₀) by field_simp [hα_pos.ne']] at this
        linarith
      linarith
    have hvd_err : α * vδ zstar + lpvEffHam H p₀ ≤ B_v * α := by
      linarith [(le_abs_self _).trans (hvδ_rate zstar)]
    have hLHS : uε ε x_eval - u₀ x_eval - β * hjNormSq x_eval ≤ uε ε xstar - u₀ y₀ + B_v * ε := by
      have h1 := hmax_G x_eval x_eval
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at hΨ_comp
      have ha1 : 0 ≤ (1 / (2 * α)) * hjNormSq (xstar - y₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha2 : 0 ≤ (β / 2) * hjNormSq xstar :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha3 : 0 ≤ (β / 2) * hjNormSq y₀ :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha4 : 0 ≤ (1 / (2 * α)) * hjNormSq (xstar - x₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha5 : 0 ≤ (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha6 : ε * (vδ (ε⁻¹ • x₀) - vδ zstar) ≤ ε * B_v :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvδ_osc _ _)) hε_pos.le
      linarith only [hΨ_comp, h1, ha1, ha2, ha3, ha4, ha5, ha6]
    have hβ_sum : L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar) ≤
        L_H * (8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2) := by
      have hsum : β * hjNorm y₀ + β * hjNorm xstar ≤
          8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2 := by
        linarith only [hβy₀, hβxstar, hrt_le_all β hβ_pos]
      calc L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar)
          = L_H * (β * hjNorm y₀ + β * hjNorm xstar) := by ring
        _ ≤ L_H * (8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2) :=
            mul_le_mul_of_nonneg_left hsum hLH
    have hC_ge : L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁) + 1 ≤ C :=
      le_max_left _ _
    dsimp only at huε_sub hvδ_sup hu₀_sup
    have hcomb1 : uε ε xstar - u₀ y₀ ≤ f xstar - f y₀ + (lpvEffHam H (p₀ - β • y₀) -
        H (ε⁻¹ • xstar) qx) := by linarith only [huε_sub, hu₀_sup]
    have hcomb2 : lpvEffHam H p₀ - H zstar (p₀ + rstar) ≤ α * vδ zstar + lpvEffHam H p₀ :=
      by linarith only [hvδ_sup]
    have hε_Bv : ε * B_v ≤ B_v * α := by nlinarith only [hε_le_α, hBv_nn]
    have hα2_C1 : L_H * (C₁ * α ^ 2) ≤ L_H * C₁ * α := by
      have : C₁ * α ^ 2 ≤ C₁ * α := mul_le_mul_of_nonneg_left hα2_le_α (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left this hLH; linarith only [this]
    have hrt_bd : L_H * (8 * Real.sqrt (β * (M_u + 1))) ≤ τ / 2 := by
      have : 0 ≤ 8 * Real.sqrt (β * (M_u + 1)) := by positivity
      linarith only [hβ_rt, mul_le_mul_of_nonneg_right (by linarith : L_H ≤ L_H + 1) this]
    have hCα : (L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁)) * α ≤
        C * α := mul_le_mul_of_nonneg_right (by linarith only [hC_ge]) hα_pos.le
    have hRHS_eq : L_f * (C₁ + 2 * L_0 + 1) * α + B_v * α + B_v * α +
        L_H * (2 * L_c * α + 2 * C₁ * α) + L_H * C₁ * α =
        (L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁)) * α := by ring
    have hH_err' : H zstar (p₀ + rstar) - H (ε⁻¹ • xstar) qx ≤
        L_H * (2 * L_c * α + 2 * C₁ * α) + L_H * (β * hjNorm xstar) :=
      hH_err.trans_eq (by ring)
    have hβ_sum' : L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar) ≤
        L_H * (8 * Real.sqrt (β * (M_u + 1))) + L_H * (C₁ * α ^ 2) :=
      hβ_sum.trans_eq (by ring)
    have hf_err' : f xstar - f y₀ ≤ L_f * (C₁ + 2 * L_0 + 1) * α := by
      have h1' : C₁ * α ^ 2 ≤ C₁ * α :=
        mul_le_mul_of_nonneg_left hα2_le_α (Real.sqrt_nonneg _)
      have h2' : C₁ * α ^ 2 + (2 * L_0 + 1) * α ≤ (C₁ + 2 * L_0 + 1) * α := by
        linarith only [h1']
      have h3' := mul_le_mul_of_nonneg_left h2' hLf
      linarith only [hf_err, h3']
    linarith only [hLHS, hcomb1, hcomb2, hf_err', hvd_err, hH_bar_diff, hH_err', hβ_sum',
      hε_Bv, hα2_C1, hrt_bd, hβ_x, hRHS_eq, hCα]
  -- Lower bound: `u₀ x_eval - uε ε x_eval ≤ C * α` (exact symmetric dual)!
  have hlower : u₀ x_eval - uε ε x_eval ≤ C * α := by
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨β, hβ_pos, hβ_small, hβ_x, hβ_rt⟩ := hβ_pick τ hτ
    obtain ⟨y₀, x₀, hmax_G⟩ := hex_max_G hβ_pos hu₀_cont (huε_cont ε hε) hu₀_bdd (huε_bdd ε hε)
    have hβ_xy : β * (hjNormSq y₀ + hjNormSq x₀) ≤ 8 * M_u := by
      have h1 := hmax_G 0 0
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero, add_zero] at h1
      have hpen_nn : 0 ≤ (1 / (2 * α)) * hjNormSq (y₀ - x₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left
        (show hjNormSq y₀ + hjNormSq x₀ ≤ 8 * M_u / β by
          rw [le_div_iff₀ hβ_pos]
          linarith [(abs_le.mp (hu₀_bdd y₀)).2, (abs_le.mp (huε_bdd ε hε x₀)).1,
            (abs_le.mp (hu₀_bdd 0)).1, (abs_le.mp (huε_bdd ε hε 0)).2, hpen_nn])
        hβ_pos.le
      linarith only [hmul, mul_div_cancel₀ (8 * M_u) hβ_pos.ne']
    have hβy₀ : β * hjNorm y₀ ≤ 2 * Real.sqrt (2 * β * M_u) := by
      have hsq : (β * hjNorm y₀) ^ 2 ≤ 8 * β * M_u := by
        rw [mul_pow, hjNorm_sq]; nlinarith [hβ_xy, hjNormSq_nonneg x₀, hβ_pos]
      have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [show 8 * β * M_u = (2 * Real.sqrt (2 * β * M_u)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)])
      rwa [Real.sqrt_sq (mul_nonneg hβ_pos.le (hjNorm_nonneg _))] at hrt
    have hβx₀ : β * hjNorm x₀ ≤ 2 * Real.sqrt (2 * β * M_u) := by
      have hsq : (β * hjNorm x₀) ^ 2 ≤ 8 * β * M_u := by
        rw [mul_pow, hjNorm_sq]; nlinarith [hβ_xy, hjNormSq_nonneg y₀, hβ_pos]
      have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [show 8 * β * M_u = (2 * Real.sqrt (2 * β * M_u)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)])
      rwa [Real.sqrt_sq (mul_nonneg hβ_pos.le (hjNorm_nonneg _))] at hrt
    set p₀ := α⁻¹ • (y₀ - x₀)
    have hrt_half := hsmall_rt β hβ_pos hβ_small
    have hp₀_le : hjNorm p₀ ≤ 2 * L_0 + 1 := by
      have h1 := hmax_G y₀ y₀
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
      have hsq_diff : hjNormSq x₀ - hjNormSq y₀ ≤ (hjNorm y₀ + hjNorm x₀) * hjNorm (y₀ - x₀) := by
        have h : hjNormSq x₀ - hjNormSq y₀ = ∑ i : Fin d, (x₀ i + y₀ i) * (x₀ i - y₀ i) := by
          unfold hjNormSq; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h]
        refine ((le_abs_self _).trans (abs_dotProduct_le_hjNorm (x₀ + y₀) (x₀ - y₀))).trans ?_
        rw [hjNorm_sub_comm x₀ y₀, add_comm (hjNorm y₀) (hjNorm x₀)]
        exact mul_le_mul_of_nonneg_right (hjNorm_add_le x₀ y₀) (hjNorm_nonneg _)
      have h1' := hmax_G x₀ x₀
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1'
      have hlip_u := (le_abs_self _).trans (hu₀_lip y₀ x₀)
      have hmul_b := mul_le_mul_of_nonneg_left hsq_diff (by positivity : 0 ≤ β / 2)
      have hmul : (1 / (2 * α)) * hjNorm (y₀ - x₀) ^ 2 ≤
          (L_0 + (β * hjNorm y₀ + β * hjNorm x₀) / 2) * hjNorm (y₀ - x₀) := by
        rw [hjNorm_sq]
        have hdist_β : (β / 2) * (hjNormSq y₀ + hjNormSq x₀) =
            (β / 2) * hjNormSq y₀ + (β / 2) * hjNormSq x₀ := by ring
        have hdist_β0 : (β / 2) * (hjNormSq x₀ + hjNormSq x₀) =
            (β / 2) * hjNormSq x₀ + (β / 2) * hjNormSq x₀ := by ring
        linarith only [h1', hlip_u, hmul_b, hdist_β, hdist_β0]
      rw [hjNorm_smul, abs_of_pos (inv_pos.mpr hα_pos)]
      by_cases hz : hjNorm (y₀ - x₀) = 0
      · rw [hz, mul_zero]; positivity
      · have hp : 0 < hjNorm (y₀ - x₀) := lt_of_le_of_ne (hjNorm_nonneg _) (Ne.symm hz)
        have hdiv : (1 / (2 * α)) * hjNorm (y₀ - x₀) ≤
            L_0 + (β * hjNorm y₀ + β * hjNorm x₀) / 2 :=
          le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmul) hp
        have h2 : α⁻¹ * hjNorm (y₀ - x₀) = 2 * ((1 / (2 * α)) * hjNorm (y₀ - x₀)) := by
          have hα_ne : α ≠ 0 := hα_pos.ne'
          calc α⁻¹ * hjNorm (y₀ - x₀)
              = (2 * (1 / (2 * α))) * hjNorm (y₀ - x₀) := by congr 1; field_simp [hα_ne]
            _ = 2 * ((1 / (2 * α)) * hjNorm (y₀ - x₀)) := by ring
        have hdiv2 : 2 * ((1 / (2 * α)) * hjNorm (y₀ - x₀)) ≤
            2 * (L_0 + (β * hjNorm y₀ + β * hjNorm x₀) / 2) := by linarith only [hdiv]
        rw [h2]; linarith only [hdiv2, hβx₀, hβy₀, hrt_half]
    have hp₀_le2 : hjNorm p₀ ≤ 2 * L_0 + 2 := by linarith
    have hp₀_shift : hjNorm (p₀ + β • y₀) ≤ 2 * L_0 + 2 := by
      have htri := hjNorm_add_le p₀ (β • y₀)
      have hβs : hjNorm (β • y₀) = β * hjNorm y₀ := by
        rw [hjNorm_smul, abs_of_pos hβ_pos]
      linarith [htri, hβs, hβy₀, hrt_half]
    have hφ_y₀ : HasFDerivAt
        (fun y ↦ uε ε x₀ + (1 / (2 * α)) * hjNormSq (y - x₀) + (β / 2) * hjNormSq x₀ +
          (β / 2) * hjNormSq y) (dotCLM (p₀ + β • y₀)) y₀ := by
      refine ((((hasFDerivAt_const (𝕜 := ℝ) (uε ε x₀) y₀).add
        ((hasFDerivAt_hjNormSq_sub x₀ y₀).const_mul (1 / (2 * α)))).add
        (hasFDerivAt_const (𝕜 := ℝ) ((β / 2) * hjNormSq x₀) y₀)).add
        ((hasFDerivAt_hjNormSq y₀).const_mul (β / 2))).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, p₀, Pi.add_apply,
        Pi.smul_apply, zero_add, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hα_pos.ne']
    have hu₀_sub := hu₀_sol.2.1 y₀ _ (p₀ + β • y₀) hφ_y₀
      (Filter.Eventually.of_forall fun y ↦ by have := hmax_G y x₀; linarith)
    obtain ⟨vδ, hvδ_cont, hvδ_per, _, hvδ_lip, hvδ_sol⟩ :=
      lpv_discounted_exists hα_pos hMcell_nn hLc hH_cont hH_per
        (hH_bdd_p p₀ hp₀_le2) (hcoerc_cell p₀ hp₀_le2)
    have hvδ_rate := lpv_discounted_rate hα_pos hMcell_nn hLc hH_cont hH_per
      (hH_bdd_p p₀ hp₀_le2) (hcoerc_cell p₀ hp₀_le2) hvδ_cont hvδ_per hvδ_sol
    have hvδ_osc : ∀ z₁ z₂, |vδ z₁ - vδ z₂| ≤ B_v := fun z₁ z₂ ↦ by
      rw [← hvδ_per.eq_fract z₁, ← hvδ_per.eq_fract z₂]
      refine (hvδ_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hLc)
      refine (hjNorm_le_sqrt_d_mul_norm _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [Int.fract_nonneg (z₁ i), Int.fract_lt_one (z₁ i),
          Int.fract_nonneg (z₂ i), Int.fract_lt_one (z₂ i)]
    -- Apply `hex_max_Ψ` to `g₁ := -uε ε`, `v := -vδ`!
    obtain ⟨xstar, zstar, hmax_Ψ⟩ :=
      hex_max_Ψ (x₀ := x₀) (y₀ := y₀) hβ_pos.le (huε_cont ε hε).neg hvδ_cont.neg
        (fun z m ↦ by dsimp; rw [hvδ_per z m]) (fun x ↦ by simpa using huε_bdd ε hε x)
    have hΨ_comp := hmax_Ψ x₀ (ε⁻¹ • x₀)
    have hG_xstar : -uε ε xstar - (1 / (2 * α)) * hjNormSq (xstar - y₀) -
          (β / 2) * hjNormSq xstar ≤
        -uε ε x₀ - (1 / (2 * α)) * hjNormSq (x₀ - y₀) - (β / 2) * hjNormSq x₀ := by
      have h0 := hmax_G y₀ xstar
      rw [hjNormSq_sub_comm y₀ xstar, hjNormSq_sub_comm y₀ x₀] at h0
      linarith only [h0]
    have hx_diff_sq : (1 / (2 * α)) * hjNormSq (xstar - x₀) ≤ ε * B_v := by
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at hΨ_comp
      have hpen_nn : 0 ≤ (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have hv_bd : ε * (vδ zstar - vδ (ε⁻¹ • x₀)) ≤ ε * B_v :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvδ_osc _ _)) hε_pos.le
      dsimp only [Pi.neg_apply] at hΨ_comp
      linarith only [hΨ_comp, hG_xstar, hpen_nn, hv_bd]
    have hx_diff : hjNorm (xstar - x₀) ≤ C₁ * α ^ 2 := by
      have hsq : hjNorm (xstar - x₀) ^ 2 ≤ (C₁ * α ^ 2) ^ 2 := by
        rw [hjNorm_sq, mul_pow, show C₁ ^ 2 = 4 * B_v from Real.sq_sqrt (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hx_diff_sq (by positivity : 0 ≤ 2 * α)
        rw [show 2 * α * ((1 / (2 * α)) * hjNormSq (xstar - x₀)) = hjNormSq (xstar - x₀) by
          field_simp [hα_pos.ne']] at h1
        have hR' : 2 * α * (ε * B_v) = 2 * B_v * (α ^ 2) ^ 2 := by rw [← hα_cube]; ring
        have hnn : 0 ≤ 2 * B_v * (α ^ 2) ^ 2 := by positivity
        linarith only [h1, hR', hnn]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (hjNorm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    have hxz_diff : hjNorm (ε⁻¹ • xstar - zstar) ≤ 2 * L_c * α := by
      have h1 := hmax_Ψ xstar (ε⁻¹ • xstar)
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at h1
      have hscale : ε * hjNorm (ε⁻¹ • xstar - zstar) = hjNorm (xstar - ε • zstar) := by
        rw [← show ε • (ε⁻¹ • xstar - zstar) = xstar - ε • zstar by
          rw [smul_sub, smul_inv_smul₀ hε_pos.ne'], hjNorm_smul, abs_of_pos hε_pos]
      have hsq : (1 / (2 * γ)) * hjNorm (xstar - ε • zstar) ^ 2 ≤
          L_c * hjNorm (xstar - ε • zstar) := by
        rw [hjNorm_sq]
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvδ_lip zstar (ε⁻¹ • xstar)))
          hε_pos.le
        rw [hjNorm_sub_comm zstar (ε⁻¹ • xstar),
          show ε * (L_c * hjNorm (ε⁻¹ • xstar - zstar)) =
          L_c * (ε * hjNorm (ε⁻¹ • xstar - zstar)) by ring, hscale] at this
        dsimp only [Pi.neg_apply] at h1
        linarith only [h1, this]
      have hlin : hjNorm (xstar - ε • zstar) ≤ 2 * L_c * γ := by
        by_cases hz : hjNorm (xstar - ε • zstar) = 0
        · rw [hz]; positivity
        · have hp : 0 < hjNorm (xstar - ε • zstar) := lt_of_le_of_ne (hjNorm_nonneg _) (Ne.symm hz)
          have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * γ)
          have heq : 2 * γ * (1 / (2 * γ)) = 1 := by field_simp [hγ_pos.ne']
          have h2 : hjNorm (xstar - ε • zstar) ^ 2 ≤
              2 * L_c * γ * hjNorm (xstar - ε • zstar) := calc
            hjNorm (xstar - ε • zstar) ^ 2
                = 2 * γ * ((1 / (2 * γ)) * hjNorm (xstar - ε • zstar) ^ 2) := by
                    rw [← mul_assoc, heq, one_mul]
              _ ≤ 2 * γ * (L_c * hjNorm (xstar - ε • zstar)) := h1
              _ = 2 * L_c * γ * hjNorm (xstar - ε • zstar) := by ring
          exact le_of_mul_le_mul_right (by simpa [sq] using h2) hp
      rw [← mul_le_mul_iff_right₀ hε_pos, hscale]; exact hlin.trans_eq (by dsimp [γ]; ring)
    have hβxstar : β * hjNorm xstar ≤ 2 * Real.sqrt (2 * β * M_u) + C₁ * α ^ 2 := by
      have htri := hjNorm_add_le (xstar - x₀) x₀; rw [sub_add_cancel] at htri
      have hβ_le1 : β ≤ 1 := hβ_small.trans (by rw [div_le_one (by positivity)]; linarith)
      calc β * hjNorm xstar
          ≤ β * (hjNorm (xstar - x₀) + hjNorm x₀) :=
              mul_le_mul_of_nonneg_left htri hβ_pos.le
        _ = β * hjNorm x₀ + β * hjNorm (xstar - x₀) := by ring
        _ ≤ 2 * Real.sqrt (2 * β * M_u) + 1 * (C₁ * α ^ 2) :=
            add_le_add hβx₀ (mul_le_mul hβ_le1 hx_diff (hjNorm_nonneg _) zero_le_one)
        _ = 2 * Real.sqrt (2 * β * M_u) + C₁ * α ^ 2 := by ring
    set rstar := γ⁻¹ • (xstar - ε • zstar)
    set qx := α⁻¹ • (y₀ - xstar) - β • xstar - α⁻¹ • (xstar - x₀) - rstar
    have hφ_x : HasFDerivAt
        (fun x ↦ -(1 / (2 * α)) * hjNormSq (x - y₀) - (β / 2) * hjNormSq x -
          (1 / (2 * α)) * hjNormSq (x - x₀) + ε * vδ zstar -
          (1 / (2 * γ)) * hjNormSq (x - ε • zstar)) (dotCLM qx) xstar := by
      refine (((((hasFDerivAt_hjNormSq_sub y₀ xstar).const_mul (-(1 / (2 * α)))).sub
        ((hasFDerivAt_hjNormSq xstar).const_mul (β / 2))).sub
        ((hasFDerivAt_hjNormSq_sub x₀ xstar).const_mul (1 / (2 * α)))).add
        (hasFDerivAt_const (𝕜 := ℝ) (ε * vδ zstar) xstar) |>.sub
        ((hasFDerivAt_hjNormSq_sub (ε • zstar) xstar).const_mul (1 / (2 * γ)))).congr_fderiv ?_
      ext w
      simp only [sub_apply, smul_apply, smul_eq_mul, dotCLM_apply, qx, rstar,
        Pi.sub_apply, Pi.smul_apply, add_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        field_simp [hα_pos.ne', hγ_pos.ne']; ring
    have hφ_z : HasFDerivAt
        (fun z ↦ (1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z)) (dotCLM (-rstar)) zstar :=
      ((hasFDerivAt_neg_hjNormSq_sub_smul hε_pos.ne' hγ_pos.ne' xstar zstar).neg
        |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.neg_apply]; ring)).congr_fderiv
        (by ext w; simp only [neg_apply, dotCLM_apply, Pi.neg_apply, neg_mul,
              Finset.sum_neg_distrib]; rfl)
    have huε_sup := (huε_sol ε hε).2.2 xstar _ qx hφ_x
      (Filter.Eventually.of_forall fun x ↦ by
        have hx := hmax_Ψ x zstar
        dsimp only [Pi.neg_apply] at hx
        linarith only [hx])
    have hvδ_sub := hvδ_sol.2.1 zstar _ (-rstar) hφ_z (Filter.Eventually.of_forall fun z ↦ by
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hle0 : -ε * vδ zstar + (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) ≤
          -ε * vδ z + (1 / (2 * γ)) * hjNormSq (xstar - ε • z) := by
        have hz := hmax_Ψ xstar z
        dsimp only [Pi.neg_apply] at hz
        linarith only [hz]
      have hmul := mul_le_mul_of_nonneg_left hle0 (inv_pos.mpr hε_pos).le
      have hL1 : ε⁻¹ * (-ε * vδ zstar + (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar)) =
          -(vδ zstar - (1 / (2 * ε * γ)) * hjNormSq (xstar - ε • zstar)) := by
        field_simp [hε_ne, hγ_pos.ne']; ring
      have hR1 : ε⁻¹ * (-ε * vδ z + (1 / (2 * γ)) * hjNormSq (xstar - ε • z)) =
          -(vδ z - (1 / (2 * ε * γ)) * hjNormSq (xstar - ε • z)) := by
        field_simp [hε_ne, hγ_pos.ne']; ring
      rw [hL1, hR1] at hmul; linarith only [hmul])
    have hH_bar_diff : lpvEffHam H p₀ - lpvEffHam H (p₀ + β • y₀) ≤ L_H * (β * hjNorm y₀) := by
      have h := (le_abs_self _).trans (hH_bar_lip p₀ (p₀ + β • y₀) hp₀_le2 hp₀_shift)
      rwa [show p₀ - (p₀ + β • y₀) = -(β • y₀) by abel, hjNorm_neg, hjNorm_smul,
        abs_of_pos hβ_pos] at h
    have hH_err : H (ε⁻¹ • xstar) qx - H zstar (p₀ + (-rstar)) ≤
        L_H * (2 * L_c * α + 2 * C₁ * α + β * hjNorm xstar) := by
      refine ((le_abs_self _).trans (hH_lip (ε⁻¹ • xstar) zstar qx (p₀ + (-rstar)))).trans
        (mul_le_mul_of_nonneg_left ?_ hLH)
      have h2 : hjNorm (qx - (p₀ + (-rstar))) ≤ 2 * C₁ * α + β * hjNorm xstar := by
        rw [show qx - (p₀ + (-rstar)) = -((2 * α⁻¹) • (xstar - x₀) + β • xstar) by
          dsimp [qx, p₀]; funext i; simp; ring, hjNorm_neg]
        refine (hjNorm_add_le _ _).trans ?_
        rw [hjNorm_smul, hjNorm_smul, abs_of_pos (by positivity : 0 < 2 * α⁻¹), abs_of_pos hβ_pos]
        have := mul_le_mul_of_nonneg_left hx_diff (by positivity : 0 ≤ 2 * α⁻¹)
        rw [show 2 * α⁻¹ * (C₁ * α ^ 2) = 2 * C₁ * α by field_simp [hα_pos.ne']] at this
        linarith
      linarith
    have hf_err : f y₀ - f xstar ≤ L_f * (C₁ * α ^ 2 + (2 * L_0 + 1) * α) := by
      refine ((le_abs_self _).trans (hf_lip y₀ xstar)).trans (mul_le_mul_of_nonneg_left ?_ hLf)
      have htri := hjNorm_sub_triangle y₀ x₀ xstar
      have hxy : hjNorm (y₀ - x₀) ≤ (2 * L_0 + 1) * α := by
        have := mul_le_mul_of_nonneg_left hp₀_le hα_pos.le
        rw [hjNorm_smul, abs_of_pos (inv_pos.mpr hα_pos)] at this
        rw [show α * (α⁻¹ * hjNorm (y₀ - x₀)) = hjNorm (y₀ - x₀) by field_simp [hα_pos.ne']] at this
        linarith
      rw [hjNorm_sub_comm x₀ xstar] at htri; linarith
    have hvd_err : -(α * vδ zstar + lpvEffHam H p₀) ≤ B_v * α := by
      linarith [(neg_le_abs _).trans (hvδ_rate zstar)]
    have hLHS : u₀ x_eval - uε ε x_eval - β * hjNormSq x_eval ≤ u₀ y₀ - uε ε xstar + B_v * ε := by
      have h1 := hmax_G x_eval x_eval
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero] at h1
      simp only [sub_self, hjNormSq_zero, mul_zero, sub_zero,
        smul_inv_smul₀ hε_pos.ne'] at hΨ_comp
      have hsym0 : hjNormSq (y₀ - x₀) = hjNormSq (x₀ - y₀) := hjNormSq_sub_comm y₀ x₀
      have ha1 : 0 ≤ (1 / (2 * α)) * hjNormSq (xstar - y₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha2 : 0 ≤ (β / 2) * hjNormSq xstar :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha3 : 0 ≤ (β / 2) * hjNormSq y₀ :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha4 : 0 ≤ (1 / (2 * α)) * hjNormSq (xstar - x₀) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha5 : 0 ≤ (1 / (2 * γ)) * hjNormSq (xstar - ε • zstar) :=
        mul_nonneg (by positivity) (hjNormSq_nonneg _)
      have ha6 : ε * (vδ zstar - vδ (ε⁻¹ • x₀)) ≤ ε * B_v :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvδ_osc _ _)) hε_pos.le
      have hsym_mul : (1 / (2 * α)) * hjNormSq (y₀ - x₀) = (1 / (2 * α)) * hjNormSq (x₀ - y₀) :=
        congrArg ((1 / (2 * α)) * ·) hsym0
      have hdist_β : (β / 2) * (hjNormSq y₀ + hjNormSq x₀) =
          (β / 2) * hjNormSq y₀ + (β / 2) * hjNormSq x₀ := by ring
      have hdist_βe : (β / 2) * (hjNormSq x_eval + hjNormSq x_eval) =
          β * hjNormSq x_eval := by ring
      dsimp only [Pi.neg_apply] at hΨ_comp
      linarith only [hΨ_comp, h1, hsym_mul, hdist_β, hdist_βe, ha1, ha2, ha3, ha4, ha5, ha6]
    have hβ_sum : L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar) ≤
        L_H * (8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2) := by
      have hsum : β * hjNorm y₀ + β * hjNorm xstar ≤
          8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2 := by
        linarith only [hβy₀, hβxstar, hrt_le_all β hβ_pos]
      calc L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar)
          = L_H * (β * hjNorm y₀ + β * hjNorm xstar) := by ring
        _ ≤ L_H * (8 * Real.sqrt (β * (M_u + 1)) + C₁ * α ^ 2) :=
            mul_le_mul_of_nonneg_left hsum hLH
    have hC_ge : L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁) + 1 ≤ C :=
      le_max_left _ _
    dsimp only at hu₀_sub hvδ_sub huε_sup
    have hcomb1 : u₀ y₀ - uε ε xstar ≤ f y₀ - f xstar + (H (ε⁻¹ • xstar) qx -
        lpvEffHam H (p₀ + β • y₀)) := by linarith only [hu₀_sub, huε_sup]
    have hcomb2 : H zstar (p₀ + (-rstar)) - lpvEffHam H p₀ ≤
        -(α * vδ zstar + lpvEffHam H p₀) := by linarith only [hvδ_sub]
    have hε_Bv : ε * B_v ≤ B_v * α := by nlinarith only [hε_le_α, hBv_nn]
    have hα2_C1 : L_H * (C₁ * α ^ 2) ≤ L_H * C₁ * α := by
      have : C₁ * α ^ 2 ≤ C₁ * α := mul_le_mul_of_nonneg_left hα2_le_α (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left this hLH; linarith only [this]
    have hrt_bd : L_H * (8 * Real.sqrt (β * (M_u + 1))) ≤ τ / 2 := by
      have : 0 ≤ 8 * Real.sqrt (β * (M_u + 1)) := by positivity
      linarith only [hβ_rt, mul_le_mul_of_nonneg_right (by linarith : L_H ≤ L_H + 1) this]
    have hCα : (L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁)) * α ≤
        C * α := mul_le_mul_of_nonneg_right (by linarith only [hC_ge]) hα_pos.le
    have hRHS_eq : L_f * (C₁ + 2 * L_0 + 1) * α + B_v * α + B_v * α +
        L_H * (2 * L_c * α + 2 * C₁ * α) + L_H * C₁ * α =
        (L_f * (C₁ + 2 * L_0 + 1) + 2 * B_v + L_H * (2 * L_c + 3 * C₁)) * α := by ring
    have hH_err' : H (ε⁻¹ • xstar) qx - H zstar (p₀ + (-rstar)) ≤
        L_H * (2 * L_c * α + 2 * C₁ * α) + L_H * (β * hjNorm xstar) :=
      hH_err.trans_eq (by ring)
    have hβ_sum' : L_H * (β * hjNorm y₀) + L_H * (β * hjNorm xstar) ≤
        L_H * (8 * Real.sqrt (β * (M_u + 1))) + L_H * (C₁ * α ^ 2) :=
      hβ_sum.trans_eq (by ring)
    have hf_err' : f y₀ - f xstar ≤ L_f * (C₁ + 2 * L_0 + 1) * α := by
      have h1' : C₁ * α ^ 2 ≤ C₁ * α :=
        mul_le_mul_of_nonneg_left hα2_le_α (Real.sqrt_nonneg _)
      have h2' : C₁ * α ^ 2 + (2 * L_0 + 1) * α ≤ (C₁ + 2 * L_0 + 1) * α := by
        linarith only [h1']
      have h3' := mul_le_mul_of_nonneg_left h2' hLf
      linarith only [hf_err, h3']
    linarith only [hLHS, hcomb1, hcomb2, hf_err', hvd_err, hH_bar_diff, hH_err', hβ_sum',
      hε_Bv, hα2_C1, hrt_bd, hβ_x, hRHS_eq, hCα]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **Qualitative Uniform Convergence Corollary:** `u_ε → u₀` uniformly on all of `ℝ^d` as
`ε → 0⁺`, deduced directly from `homogenization_rate_discounted` under the PDE hypotheses
(zero `hrate`, zero `hcorr`).
Adapted from [lpv1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite lpv1987
  "Chapter VI, Uniform convergence for periodic homogenization"
  (relation := adapted)]
theorem homogenization_tendstoUniformly
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    {uε : ℝ → (Fin d → ℝ) → ℝ} {u₀ : (Fin d → ℝ) → ℝ}
    {L_H L_f M_u L_0 L_c M_H0 : ℝ}
    (hLH : 0 ≤ L_H) (hLf : 0 ≤ L_f) (hMu : 0 ≤ M_u) (hL0 : 0 ≤ L_0)
    (hLc : 0 ≤ L_c) (hMH0 : 0 ≤ M_H0)
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ q, IsPeriodicZd (fun y ↦ H y q))
    (hH_lip : ∀ y₁ y₂ q₁ q₂,
      |H y₁ q₁ - H y₂ q₂| ≤ L_H * (hjNorm (y₁ - y₂) + hjNorm (q₁ - q₂)))
    (hH_bdd0 : ∀ y, |H y 0| ≤ M_H0)
    (hcoerc_cell : ∀ p : Fin d → ℝ, hjNorm p ≤ 2 * L_0 + 2 →
      ∀ y q, H y (p + q) ≤ M_H0 + L_H * (2 * L_0 + 2) → hjNorm q ≤ L_c)
    (hu₀_cont : Continuous u₀) (hu₀_bdd : ∀ x, |u₀ x| ≤ M_u)
    (hu₀_lip : ∀ x y, |u₀ x - u₀ y| ≤ L_0 * hjNorm (x - y))
    (huε_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, Continuous (uε ε))
    (huε_bdd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, |uε ε x| ≤ M_u)
    (hf_lip : ∀ x y, |f x - f y| ≤ L_f * hjNorm (x - y))
    (hu₀_sol : IsViscSol (fun x r p ↦ r + lpvEffHam H p - f x) u₀)
    (huε_sol : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsViscSol (fun x r p ↦ r + H ((ε⁻¹) • x) p - f x) (uε ε)) :
    TendstoUniformly uε u₀ (𝓝[>] 0) := by
  obtain ⟨C, _, hrate⟩ := homogenization_rate_discounted hLH hLf hMu hL0 hLc hMH0
    hH_cont hH_per hH_lip hH_bdd0 hcoerc_cell hu₀_cont hu₀_bdd hu₀_lip huε_cont huε_bdd
    hf_lip hu₀_sol huε_sol
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 (0 ^ (1 / 3 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h0
    simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    hlim.eventually (Iio_mem_nhds hδ)] with ε hε_pos hε_lt1 hlt x
  rw [Real.dist_eq, abs_sub_comm]
  exact (hrate ε ⟨hε_pos, le_of_lt hε_lt1⟩ x).trans_lt hlt

end QuantitativeHomogenization

end OptimizationDynamics.PDE.HamiltonJacobi

