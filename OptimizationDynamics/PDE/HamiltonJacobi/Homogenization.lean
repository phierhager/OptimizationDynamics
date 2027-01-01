/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.WeakKAMExistence
public import OptimizationDynamics.PDE.Viscosity.Multidim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Periodic Homogenization of Hamilton–Jacobi Equations (LPV 1987 & Evans 1989)

This module formalizes the Lions–Papanicolaou–Varadhan (1987) cell problem, qualitative
properties of the effective Hamiltonian `H̄`, the closed-form 1D mechanical homogenization formula
(including the flat plateau near `p = 0` and strict homogenization gap), and Evans's (1989)
perturbed test-function convergence theorem for oscillatory Hamilton–Jacobi equations:

1. **`ℤ^d`-periodic `C¹` test functions & LPV minimax effective Hamiltonian `effHam`:**
   - `IsPeriodicZd`, `C1Per d`, `effHam H p = ⨅ φ : C1Per d, ⨆ y, H y (p + Dφ y)`.
   - **`cell_problem_eq_effHam`**: exact uniqueness of the ergodic constant whenever a `C¹`
     periodic corrector solves `H(y, p + D v(y)) = c` everywhere!
   - **`ergodic_const_le_of_sub_super`**: comparison/uniqueness of the ergodic constant for
     periodic `C¹` sub/supersolutions.
2. **Qualitative properties of `H̄` in arbitrary dimension `d`:**
   - `effHam_mono`, `effHam_add_const`, `effHam_lipschitz`.
   - `effHam_bounds_of_uniform`: `g_lo p ≤ effHam H p ≤ g_hi p` (evaluating at a critical point
     `Dφ(y₀) = 0` of any `C¹` periodic `φ`!).
   - **`effHam_convex`**: convexity of `H̄` whenever `p ↦ H(y, p)` is convex for every `y`.
3. **Exact 1D mechanical Hamiltonian `H(y, p) = ½ p² + V(y)` (reusing `mechHamiltonian`):**
   - `mechEffHam1D_corrector_supercrit`: for every `c > max V`, setting
     `p(c) = ∫₀¹ √(2 (c - V(y))) dy`, there exists an explicit `C¹` `1`-periodic classical corrector
     solving `½ (p(c) + v'(y))² + V(y) = c` for all `y`, so `H̄(p(c)) = c`!
   - `mechEffHam1D_zero_eq_max`: exact equality `H̄(0) = max_y V(y)`!
   - **`homogenization_gap_mech1D`**: for any non-constant continuous `1`-periodic `V`,
     **`∫₀¹ H(y, 0) dy = ∫₀¹ V(y) dy < max_y V(y) = H̄(0)`** (naive weak averaging strictly fails!).
4. **Evans's (1989) Perturbed Test-Function Method (reusing `Multidim.IsLocalSubsolutionOn` /
   `IsLocalSupersolutionOn` / `IsLocalSolutionOn`):**
   - **`evans_perturbed_test_subsolution`**: uniform limit of local viscosity subsolutions of
     `∂ₜ u_n + H(x/ε_n, ∂ₓ u_n) = 0` is a local viscosity subsolution of `∂ₜ u + H̄(∂ₓ u) = 0`!
   - **`evans_perturbed_test_supersolution`**: symmetric supersolution stability.
   - **`evans_homogenization_solution`**.

## References

* [evans2010], Chapter 10 (Hamilton–Jacobi equations and viscosity solutions).
* [crandallishii1992], Sections 2–5 (user's guide to viscosity solutions).
* [bardi1997], Chapter VI (homogenization and perturbed test functions).
* [barlessouganidis1991], Section 2 (stability of viscosity solutions under relaxed limits).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.HamiltonJacobi

open Set Filter Topology MeasureTheory
open OptimizationDynamics.PDE.Viscosity.Multidim

section PeriodicCellProblem

/-- A function `f : (Fin d → ℝ) → ℝ` is `ℤ^d`-periodic. -/
def IsPeriodicZd {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (y : Fin d → ℝ) (k : Fin d → ℤ), f (y + fun i ↦ (k i : ℝ)) = f y

/-- The unit cube `[0, 1]^d ⊆ Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  { y | ∀ i : Fin d, y i ∈ Icc (0 : ℝ) 1 }

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have : unitCube d = Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext y; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
  rw [this]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Every `ℤ^d`-periodic function attains the same values on `[0, 1]^d` as on all of `ℝ^d`. -/
theorem IsPeriodicZd.eq_fract {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodicZd f)
    (y : Fin d → ℝ) : f (fun i ↦ Int.fract (y i)) = f y := by
  have heq : y = (fun i ↦ Int.fract (y i)) + (fun i ↦ ((⌊y i⌋ : ℤ) : ℝ)) := by
    funext i; exact (Int.fract_add_floor (y i)).symm
  conv_rhs => rw [heq]
  exact (hf _ _).symm

/-- Every continuous `ℤ^d`-periodic function attains a global maximum on `[0, 1]^d`. -/
theorem IsPeriodicZd.exists_isMax {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hcont : Continuous f) (hper : IsPeriodicZd f) :
    ∃ y₀ ∈ unitCube d, ∀ y : Fin d → ℝ, f y ≤ f y₀ := by
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_unitCube d).exists_isMaxOn (unitCube_nonempty d)
    hcont.continuousOn
  refine ⟨y₀, hy₀, fun y ↦ ?_⟩
  rw [← hper.eq_fract y]
  exact hmax fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Every continuous `ℤ^d`-periodic function attains a global minimum on `[0, 1]^d`. -/
theorem IsPeriodicZd.exists_isMin {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hcont : Continuous f) (hper : IsPeriodicZd f) :
    ∃ y₀ ∈ unitCube d, ∀ y : Fin d → ℝ, f y₀ ≤ f y := by
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_unitCube d).exists_isMinOn (unitCube_nonempty d)
    hcont.continuousOn
  refine ⟨y₀, hy₀, fun y ↦ ?_⟩
  rw [← hper.eq_fract y]
  exact hmin fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Dot-product continuous linear functional `v ↦ ∑ i, g i * v i` on `Fin d → ℝ`. -/
def dotCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  { toFun := fun v ↦ ∑ i : Fin d, g i * v i
    map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i) }

@[simp]
theorem dotCLM_apply {d : ℕ} (g v : Fin d → ℝ) : dotCLM g v = ∑ i : Fin d, g i * v i := rfl

/-- Bundled `C¹` `ℤ^d`-periodic test function `(φ, Dφ)` on `ℝ^d`. -/
structure C1Per (d : ℕ) where
  /-- Scalar test function `φ : ℝ^d → ℝ`. -/
  fn : (Fin d → ℝ) → ℝ
  /-- Gradient `Dφ : ℝ^d → ℝ^d`. -/
  grad : (Fin d → ℝ) → (Fin d → ℝ)
  /-- `ℤ^d`-periodicity of `φ`. -/
  per : IsPeriodicZd fn
  /-- Continuity of `φ`. -/
  cont : Continuous fn
  /-- Continuity of `Dφ`. -/
  cont_grad : Continuous grad
  /-- Fréchet differentiability with gradient `Dφ` represented by `dotCLM`. -/
  hasFDeriv : ∀ y : Fin d → ℝ, HasFDerivAt fn (dotCLM (grad y)) y

/-- Zero element of `C1Per d`. -/
def C1Per.zero (d : ℕ) : C1Per d where
  fn := 0
  grad := 0
  per := fun _ _ ↦ rfl
  cont := continuous_const
  cont_grad := continuous_const
  hasFDeriv := fun y ↦ by
    have hz : dotCLM (0 : Fin d → ℝ) = 0 := by ext v; simp [dotCLM]
    change HasFDerivAt (fun _ : Fin d → ℝ ↦ (0 : ℝ)) (dotCLM (0 : Fin d → ℝ)) y
    rw [hz]; exact hasFDerivAt_const (0 : ℝ) y

instance instNonemptyC1Per (d : ℕ) : Nonempty (C1Per d) := ⟨C1Per.zero d⟩

/-- Difference of two `C¹` `ℤ^d`-periodic test functions. -/
def C1Per.sub {d : ℕ} (φ₁ φ₂ : C1Per d) : C1Per d where
  fn y := φ₁.fn y - φ₂.fn y
  grad y := φ₁.grad y - φ₂.grad y
  per y k := by simp [φ₁.per y k, φ₂.per y k]
  cont := φ₁.cont.sub φ₂.cont
  cont_grad := φ₁.cont_grad.sub φ₂.cont_grad
  hasFDeriv y := by
    have hd := (φ₁.hasFDeriv y).sub (φ₂.hasFDeriv y)
    have hlin : dotCLM (φ₁.grad y) - dotCLM (φ₂.grad y) = dotCLM (φ₁.grad y - φ₂.grad y) := by
      ext v
      simp only [sub_apply, dotCLM_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact hlin ▸ hd

/-- Convex combination of two `C¹` `ℤ^d`-periodic test functions. -/
def C1Per.convComb {d : ℕ} (lam : ℝ) (φ₁ φ₂ : C1Per d) : C1Per d where
  fn y := lam * φ₁.fn y + (1 - lam) * φ₂.fn y
  grad y i := lam * φ₁.grad y i + (1 - lam) * φ₂.grad y i
  per y k := by simp [φ₁.per y k, φ₂.per y k]
  cont := by have := φ₁.cont; have := φ₂.cont; fun_prop
  cont_grad := continuous_pi fun i ↦ by
    have h1 := (continuous_apply i).comp φ₁.cont_grad
    have h2 := (continuous_apply i).comp φ₂.cont_grad
    fun_prop
  hasFDeriv y := by
    have hd := ((φ₁.hasFDeriv y).const_mul lam).add ((φ₂.hasFDeriv y).const_mul (1 - lam))
    have hlin : lam • dotCLM (φ₁.grad y) + (1 - lam) • dotCLM (φ₂.grad y) =
        dotCLM (fun i ↦ lam * φ₁.grad y i + (1 - lam) * φ₂.grad y i) := by
      ext v
      simp only [add_apply, smul_apply, dotCLM_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hlin ▸ hd

private theorem hasDerivAt_coord_line {d : ℕ} (φ : C1Per d) (y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ φ.fn (y + t • Pi.single i 1)) (φ.grad y i) 0 := by
  let e : Fin d → ℝ := Pi.single i 1
  have hray : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • e) ((1 : ℝ) • e) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e
    rw [one_smul] at hsm
    exact hsm.const_add y
  have hfd : HasFDerivAt φ.fn (dotCLM (φ.grad y)) (y + (0 : ℝ) • e) := by
    simpa using φ.hasFDeriv y
  have hc := hfd.comp_hasDerivAt 0 hray
  have hval : dotCLM (φ.grad y) e = φ.grad y i := by
    rw [dotCLM_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact hval ▸ hc

/-- At a global extremum of `f : ℝ^d → ℝ`, its gradient vanishes. -/
theorem grad_eq_zero_of_isMax {d : ℕ} (φ : C1Per d) {y₀ : Fin d → ℝ}
    (hmax : ∀ y : Fin d → ℝ, φ.fn y ≤ φ.fn y₀) :
    φ.grad y₀ = 0 := by
  funext i
  have hloc : IsLocalMax (fun t : ℝ ↦ φ.fn (y₀ + t • Pi.single i 1)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmax (y₀ + t • Pi.single i 1)
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_coord_line φ y₀ i)

/-- **Lions–Papanicolaou–Varadhan (1987) minimax effective Hamiltonian `H̄(p)`:**
`effHam H p := ⨅ φ : C1Per d, ⨆ y, H y (p + Dφ y)`. -/
noncomputable def effHam {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (p : Fin d → ℝ) : ℝ :=
  ⨅ φ : C1Per d, ⨆ y : Fin d → ℝ, H y (p + φ.grad y)

/-- Helper: uniform boundedness above of `y ↦ H y (p + φ.grad y)` for continuous `ℤ^d`-periodic
`H`. -/
theorem bddAbove_cell_sup {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hcont : Continuous (Function.uncurry H))
    (hper : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (φ : C1Per d) (p : Fin d → ℝ) :
    BddAbove (range fun y : Fin d → ℝ ↦ H y (p + φ.grad y)) := by
  have hgrad_per : ∀ (y : Fin d → ℝ) (k : Fin d → ℤ),
      φ.grad (y + fun i ↦ (k i : ℝ)) = φ.grad y := by
    intro y k; funext i
    have hd1 := hasDerivAt_coord_line φ y i
    have hd2 := hasDerivAt_coord_line φ (y + fun j ↦ (k j : ℝ)) i
    have hfeq : (fun t : ℝ ↦ φ.fn ((y + fun j ↦ (k j : ℝ)) + t • Pi.single i 1)) =
        (fun t : ℝ ↦ φ.fn (y + t • Pi.single i 1)) := by
      funext t
      rw [show (y + fun j ↦ (k j : ℝ)) + t • Pi.single i 1 =
          (y + t • Pi.single i 1) + fun j ↦ (k j : ℝ) by abel]
      exact φ.per _ k
    rw [hfeq] at hd2
    exact hd2.unique hd1
  have hcf : Continuous (fun y : Fin d → ℝ ↦ H y (p + φ.grad y)) :=
    hcont.comp (continuous_id.prodMk (continuous_const.add φ.cont_grad))
  have hpf : IsPeriodicZd (fun y ↦ H y (p + φ.grad y)) := fun y k ↦ by
    change H (y + fun i ↦ (k i : ℝ)) (p + φ.grad (y + fun i ↦ (k i : ℝ))) = H y (p + φ.grad y)
    rw [hgrad_per y k]
    exact hper (p + φ.grad y) y k
  obtain ⟨y₀, _, hmax⟩ := hpf.exists_isMax hcf
  exact ⟨H y₀ (p + φ.grad y₀), by rintro _ ⟨y, rfl⟩; exact hmax y⟩

/-- Helper: lower bound on `⨆ y, H y (p + φ.grad y)` when `H` is bounded below uniformly in
`p` at every `y`. -/
theorem bddBelow_effHam_range {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {M : ℝ}
    (hcont : Continuous (Function.uncurry H))
    (hper : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (hlow : ∀ y p, M ≤ H y p) (p : Fin d → ℝ) :
    BddBelow (range fun φ : C1Per d ↦ ⨆ y : Fin d → ℝ, H y (p + φ.grad y)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (hlow 0 (p + φ.grad 0)).trans (le_ciSup (bddAbove_cell_sup hcont hper φ p) 0)

/-- **Uniqueness of the Ergodic Constant (LPV 1987 Cell Problem):**
if a `C¹` `ℤ^d`-periodic corrector `v` solves `H(y, p + D v(y)) = c` for ALL `y ∈ ℝ^d`, then
`c = effHam H p`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, Periodic cell problem and effective Hamiltonian"
  (relation := adapted)]
theorem cell_problem_eq_effHam {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hcont : Continuous (Function.uncurry H))
    (hper : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    {p : Fin d → ℝ} {c : ℝ} {v : C1Per d}
    (hcell : ∀ y : Fin d → ℝ, H y (p + v.grad y) = c) :
    effHam H p = c := by
  have hlower : ∀ φ : C1Per d, c ≤ ⨆ y : Fin d → ℝ, H y (p + φ.grad y) := fun φ ↦ by
    let diff := φ.sub v
    obtain ⟨y₀, _, hmax⟩ := diff.per.exists_isMax diff.cont
    have hg0 : φ.grad y₀ = v.grad y₀ := sub_eq_zero.mp (grad_eq_zero_of_isMax diff hmax)
    calc c = H y₀ (p + v.grad y₀) := (hcell y₀).symm
      _ = H y₀ (p + φ.grad y₀) := by rw [hg0]
      _ ≤ ⨆ y : Fin d → ℝ, H y (p + φ.grad y) :=
          le_ciSup (bddAbove_cell_sup hcont hper φ p) y₀
  have hbdd : BddBelow (range fun φ : C1Per d ↦ ⨆ y : Fin d → ℝ, H y (p + φ.grad y)) :=
    ⟨c, by rintro _ ⟨φ, rfl⟩; exact hlower φ⟩
  refine le_antisymm ?_ (le_ciInf hlower)
  calc effHam H p ≤ ⨆ y : Fin d → ℝ, H y (p + v.grad y) := ciInf_le hbdd v
    _ = ⨆ _y : Fin d → ℝ, c := by simp_rw [hcell]
    _ = c := ciSup_const

/-- **Comparison / uniqueness of the ergodic constant for periodic `C¹` sub/supersolutions:**
if `H(y, p + D v₁) ≤ c₁` and `c₂ ≤ H(y, p + D v₂)` everywhere, then `c₂ ≤ c₁`. -/
theorem ergodic_const_le_of_sub_super {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {p : Fin d → ℝ} {c₁ c₂ : ℝ} {v₁ v₂ : C1Per d}
    (hsub : ∀ y, H y (p + v₁.grad y) ≤ c₁)
    (hsup : ∀ y, c₂ ≤ H y (p + v₂.grad y)) : c₂ ≤ c₁ := by
  let diff := v₁.sub v₂
  obtain ⟨y₀, _, hmax⟩ := diff.per.exists_isMax diff.cont
  have hg0 : v₁.grad y₀ = v₂.grad y₀ := sub_eq_zero.mp (grad_eq_zero_of_isMax diff hmax)
  calc c₂ ≤ H y₀ (p + v₂.grad y₀) := hsup y₀
    _ = H y₀ (p + v₁.grad y₀) := by rw [hg0]
    _ ≤ c₁ := hsub y₀

end PeriodicCellProblem

section QualitativeProperties

/-- **Monotonicity of `H̄`:** `H₁ ≤ H₂ ⇒ effHam H₁ ≤ effHam H₂`. -/
theorem effHam_mono {d : ℕ} {H₁ H₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (_hc₁ : Continuous (Function.uncurry H₁)) (_hp₁ : ∀ p, IsPeriodicZd (fun y ↦ H₁ y p))
    (hc₂ : Continuous (Function.uncurry H₂)) (hp₂ : ∀ p, IsPeriodicZd (fun y ↦ H₂ y p))
    (hle : ∀ y p, H₁ y p ≤ H₂ y p) {p : Fin d → ℝ}
    (hb₁ : BddBelow (range fun φ : C1Per d ↦ ⨆ y, H₁ y (p + φ.grad y))) :
    effHam H₁ p ≤ effHam H₂ p :=
  le_ciInf fun φ ↦
    (ciInf_le hb₁ φ).trans
      (ciSup_le fun y ↦ (hle y (p + φ.grad y)).trans
        (le_ciSup (bddAbove_cell_sup hc₂ hp₂ φ p) y))

/-- **Constant shift of `H̄`:** `effHam (H + c) p = effHam H p + c`. -/
theorem effHam_add_const {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hc : Continuous (Function.uncurry H)) (hp : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (p : Fin d → ℝ) (c : ℝ)
    (hb : BddBelow (range fun φ : C1Per d ↦ ⨆ y, H y (p + φ.grad y))) :
    effHam (fun y q ↦ H y q + c) p = effHam H p + c := by
  have hsup : ∀ φ : C1Per d,
      (⨆ y : Fin d → ℝ, (H y (p + φ.grad y) + c)) = (⨆ y : Fin d → ℝ, H y (p + φ.grad y)) + c := by
    intro φ
    have hbd := bddAbove_cell_sup hc hp φ p
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun y ↦ by linarith [le_ciSup hbd y]
    · have hbd' : BddAbove (range fun y ↦ H y (p + φ.grad y) + c) := by
        obtain ⟨M, hM⟩ := hbd
        exact ⟨M + c, by rintro _ ⟨y, rfl⟩; linarith [hM ⟨y, rfl⟩]⟩
      have : (⨆ y : Fin d → ℝ, H y (p + φ.grad y)) ≤
          (⨆ y : Fin d → ℝ, H y (p + φ.grad y) + c) - c :=
        ciSup_le fun y ↦ by linarith [le_ciSup hbd' y]
      linarith
  unfold effHam
  simp_rw [hsup]
  refine le_antisymm ?_ ?_
  · have hb' : BddBelow (range fun φ : C1Per d ↦
        (⨆ y : Fin d → ℝ, H y (p + φ.grad y)) + c) := by
      obtain ⟨M, hM⟩ := hb
      exact ⟨M + c, by rintro _ ⟨φ, rfl⟩; linarith [hM ⟨φ, rfl⟩]⟩
    have : (⨅ φ : C1Per d, ⨆ y : Fin d → ℝ, H y (p + φ.grad y)) ≥
        (⨅ φ : C1Per d, (⨆ y : Fin d → ℝ, H y (p + φ.grad y)) + c) - c :=
      le_ciInf fun φ ↦ by linarith [ciInf_le hb' φ]
    linarith
  · exact le_ciInf fun φ ↦ by linarith [ciInf_le hb φ]

/-- **Uniform Lipschitz continuity of `H̄`:** if `H` is uniformly `L`-Lipschitz in `p`, then
`|effHam H p - effHam H q| ≤ L * ‖p - q‖`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, Lipschitz continuity of effective Hamiltonian"
  (relation := adapted)]
theorem effHam_lipschitz {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {L : ℝ}
    (hc : Continuous (Function.uncurry H)) (hp : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (hlip : ∀ y p q, |H y p - H y q| ≤ L * ‖p - q‖)
    {p q : Fin d → ℝ}
    (hbp : BddBelow (range fun φ : C1Per d ↦ ⨆ y, H y (p + φ.grad y)))
    (hbq : BddBelow (range fun φ : C1Per d ↦ ⨆ y, H y (q + φ.grad y))) :
    |effHam H p - effHam H q| ≤ L * ‖p - q‖ := by
  have hle : ∀ a b : Fin d → ℝ,
      BddBelow (range fun φ : C1Per d ↦ ⨆ y, H y (a + φ.grad y)) →
      effHam H a - effHam H b ≤ L * ‖a - b‖ := by
    intro a b hba
    suffices h : effHam H a - L * ‖a - b‖ ≤ effHam H b by linarith
    refine le_ciInf fun φ : C1Per d ↦ ?_
    have hstep : (⨆ y : Fin d → ℝ, H y (a + φ.grad y)) ≤
        (⨆ y : Fin d → ℝ, H y (b + φ.grad y)) + L * ‖a - b‖ := by
      refine ciSup_le fun y ↦ ?_
      have hd := (abs_le.mp (hlip y (a + φ.grad y) (b + φ.grad y))).2
      rw [show (a + φ.grad y) - (b + φ.grad y) = a - b by abel] at hd
      linarith [le_ciSup (bddAbove_cell_sup hc hp φ b) y]
    have hci : effHam H a ≤ ⨆ y : Fin d → ℝ, H y (a + φ.grad y) := ciInf_le hba φ
    linarith
  refine abs_le.mpr ⟨?_, hle p q hbp⟩
  have h := hle q p hbq
  rw [norm_sub_rev] at h
  linarith

/-- **Sharp uniform coercive bounds on `H̄` (via a critical point of `φ`!):**
if `g_lo p ≤ H y p ≤ g_hi p` for all `y, p`, then **`g_lo p ≤ effHam H p ≤ g_hi p`**!
(Lower bound holds with NO convexity assumption on `g_lo`, by evaluating at a global maximum
`y₀` of any `φ ∈ C1Per d` where `Dφ(y₀) = 0`!) -/
theorem effHam_bounds_of_uniform {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {g_lo g_hi : (Fin d → ℝ) → ℝ}
    (hc : Continuous (Function.uncurry H)) (hp : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (hlo : ∀ y p, g_lo p ≤ H y p) (hhi : ∀ y p, H y p ≤ g_hi p)
    (p : Fin d → ℝ) :
    g_lo p ≤ effHam H p ∧ effHam H p ≤ g_hi p := by
  have hlow_mem : ∀ φ : C1Per d, g_lo p ≤ ⨆ y : Fin d → ℝ, H y (p + φ.grad y) := fun φ ↦ by
    obtain ⟨y₀, _, hmax⟩ := φ.per.exists_isMax φ.cont
    have hg0 : φ.grad y₀ = 0 := grad_eq_zero_of_isMax φ hmax
    calc g_lo p ≤ H y₀ p := hlo y₀ p
      _ = H y₀ (p + φ.grad y₀) := by rw [hg0, add_zero]
      _ ≤ ⨆ y : Fin d → ℝ, H y (p + φ.grad y) :=
          le_ciSup (bddAbove_cell_sup hc hp φ p) y₀
  have hbb : BddBelow (range fun φ : C1Per d ↦ ⨆ y : Fin d → ℝ, H y (p + φ.grad y)) :=
    ⟨g_lo p, by rintro _ ⟨φ, rfl⟩; exact hlow_mem φ⟩
  refine ⟨le_ciInf hlow_mem, ?_⟩
  calc effHam H p ≤ ⨆ y : Fin d → ℝ, H y (p + (C1Per.zero d).grad y) := ciInf_le hbb (C1Per.zero d)
    _ ≤ g_hi p := ciSup_le fun y ↦ by simpa [C1Per.zero] using hhi y p

/-- **Convexity of the effective Hamiltonian `H̄` (Lions–Papanicolaou–Varadhan 1987, Thm. 1):**
if `p ↦ H(y, p)` is convex for every `y ∈ ℝ^d`, then **`effHam H` is convex on `ℝ^d`**!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, Convexity of the effective Hamiltonian"
  (relation := adapted)]
theorem effHam_convex {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hc : Continuous (Function.uncurry H)) (hp : ∀ p, IsPeriodicZd (fun y ↦ H y p))
    (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hb : ∀ p, BddBelow (range fun φ : C1Per d ↦ ⨆ y, H y (p + φ.grad y)))
    {p q : Fin d → ℝ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    effHam H (lam • p + (1 - lam) • q) ≤ lam * effHam H p + (1 - lam) * effHam H q := by
  have h1m : 0 ≤ 1 - lam := by linarith
  have hstep : ∀ φ₁ φ₂ : C1Per d,
      effHam H (lam • p + (1 - lam) • q) ≤
        lam * (⨆ y, H y (p + φ₁.grad y)) + (1 - lam) * (⨆ y, H y (q + φ₂.grad y)) := by
    intro φ₁ φ₂
    let φ := C1Per.convComb lam φ₁ φ₂
    have hpt : ∀ y : Fin d → ℝ,
        H y ((lam • p + (1 - lam) • q) + φ.grad y) ≤
          lam * (⨆ z, H z (p + φ₁.grad z)) + (1 - lam) * (⨆ z, H z (q + φ₂.grad z)) := by
      intro y
      have harg : (lam • p + (1 - lam) • q) + φ.grad y =
          lam • (p + φ₁.grad y) + (1 - lam) • (q + φ₂.grad y) := by
        funext i; simp [φ, C1Per.convComb]; ring
      rw [harg]
      have hcv := (hconv y).2 (Set.mem_univ (p + φ₁.grad y)) (Set.mem_univ (q + φ₂.grad y))
        hlam0 h1m (by ring)
      have h1 := le_ciSup (bddAbove_cell_sup hc hp φ₁ p) y
      have h2 := le_ciSup (bddAbove_cell_sup hc hp φ₂ q) y
      exact hcv.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hlam0)
        (mul_le_mul_of_nonneg_left h2 h1m))
    exact (ciInf_le (hb _) φ).trans (ciSup_le hpt)
  have h1 : ∀ φ₂ : C1Per d,
      effHam H (lam • p + (1 - lam) • q) - (1 - lam) * (⨆ y, H y (q + φ₂.grad y)) ≤
        lam * effHam H p := by
    intro φ₂
    by_cases h0 : lam = 0
    · subst h0
      have := hstep (C1Per.zero d) φ₂
      linarith
    · rw [show lam * effHam H p = ⨅ φ₁ : C1Per d, lam * (⨆ y, H y (p + φ₁.grad y)) from
        Real.mul_iInf_of_nonneg hlam0 _]
      refine le_ciInf fun φ₁ ↦ ?_
      linarith [hstep φ₁ φ₂]
  by_cases h1eq : lam = 1
  · subst h1eq; simp
  · have hfin : effHam H (lam • p + (1 - lam) • q) - lam * effHam H p ≤
        (1 - lam) * effHam H q := by
      rw [show (1 - lam) * effHam H q =
          ⨅ φ₂ : C1Per d, (1 - lam) * (⨆ y, H y (q + φ₂.grad y)) from
        Real.mul_iInf_of_nonneg h1m _]
      refine le_ciInf fun φ₂ ↦ ?_
      linarith [h1 φ₂]
    linarith

end QualitativeProperties

section Mechanical1D

/-- 1D-to-`Fin 1 → ℝ` periodic mechanical Hamiltonian `H(y, p) = ½ p² + V(y)`. -/
noncomputable def mechHam1D (V : ℝ → ℝ) (y p : Fin 1 → ℝ) : ℝ :=
  mechHamiltonian V (y 0) (p 0)

theorem isPeriodicZd_of_isPeriodic1 {V : ℝ → ℝ} (hper : IsPeriodic1 V) :
    IsPeriodicZd (fun y : Fin 1 → ℝ ↦ V (y 0)) := by
  intro y k
  exact hper.add_int (y 0) (k 0)

theorem mechHam1D_continuous {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (Function.uncurry (mechHam1D V)) := by
  unfold Function.uncurry mechHam1D mechHamiltonian
  fun_prop

theorem mechHam1D_periodic {V : ℝ → ℝ} (hper : IsPeriodic1 V) (p : Fin 1 → ℝ) :
    IsPeriodicZd (fun y : Fin 1 → ℝ ↦ mechHam1D V y p) := fun y k ↦ by
  unfold mechHam1D mechHamiltonian
  change (p 0) ^ 2 / 2 + V (y 0 + (k 0 : ℝ)) = (p 0) ^ 2 / 2 + V (y 0)
  rw [hper.add_int]

/-- **Exact supercritical 1D mechanical cell-problem solution (LPV 1987):**
for any continuous `1`-periodic potential `V` and any energy `c > max_y V(y)`, defining the
effective momentum `p(c) := ∫₀¹ √(2 (c - V(s))) ds`, the explicit function
`v(y) := ∫₀ʸ (√(2 (c - V(s))) - p(c)) ds` is a **`C¹` `1`-periodic classical corrector** solving
`½ (p(c) + v'(y))² + V(y) = c` for ALL `y ∈ ℝ`, hence **`effHam (mechHam1D V) p(c) = c`**!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, 1D mechanical effective Hamiltonian"
  (relation := adapted)]
theorem mechEffHam1D_corrector_supercrit {V : ℝ → ℝ} (hV : Continuous V) (hper : IsPeriodic1 V)
    {c : ℝ} (hc : ∀ y : ℝ, V y < c) :
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (2 * (c - V s))
    let pc : ℝ := ∫ s in (0 : ℝ)..1, g s
    ∃ v : C1Per 1,
      (∀ y : Fin 1 → ℝ, mechHam1D V y ((fun _ ↦ pc) + v.grad y) = c) ∧
      effHam (mechHam1D V) (fun _ ↦ pc) = c := by
  intro g pc
  have hg_cont : Continuous g := by fun_prop
  have hg_per : IsPeriodic1 g := fun s ↦ by dsimp [g]; rw [hper s]
  have hdef : ∀ s : ℝ, g s ^ 2 / 2 + V s = c := fun s ↦ by
    have hnn : 0 ≤ 2 * (c - V s) := by linarith [hc s]
    dsimp [g]; rw [Real.sq_sqrt hnn]; ring
  let vfn : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, (g s - pc)
  have hsub_cont : Continuous (fun s ↦ g s - pc) := hg_cont.sub continuous_const
  have hsub_per : IsPeriodic1 (fun s ↦ g s - pc) := fun s ↦ by dsimp; rw [hg_per s]
  have hv_deriv : ∀ y : ℝ, HasDerivAt vfn (g y - pc) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hsub_cont.intervalIntegrable 0 y)
      (hsub_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hsub_cont.continuousAt
  have hv_per : IsPeriodic1 vfn := fun y ↦ by
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      (hsub_cont.intervalIntegrable (μ := volume) 0 1)
      (hsub_cont.intervalIntegrable (μ := volume) 1 (y + 1))).symm
    have hshift : (∫ s in (1 : ℝ)..(y + 1), (g s - pc)) = ∫ s in (0 : ℝ)..y, (g s - pc) := by
      have := intervalIntegral.integral_comp_add_right (fun s ↦ g s - pc) (1 : ℝ) (a := 0) (b := y)
      simp only [zero_add] at this
      have hcongr : (fun x ↦ g (x + 1) - pc) = (fun x ↦ g x - pc) := funext hsub_per
      rw [hcongr] at this
      exact this.symm
    have hzero : ∫ s in (0 : ℝ)..1, (g s - pc) = 0 := by
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)]
      simp [pc]
    dsimp [vfn]; rw [hadd, hzero, zero_add, hshift]
  let v : C1Per 1 :=
    { fn := fun y ↦ vfn (y 0)
      grad := fun y _ ↦ g (y 0) - pc
      per := fun y k ↦ hv_per.add_int (y 0) (k 0)
      cont := (continuous_iff_continuousAt.mpr fun y ↦ (hv_deriv y).continuousAt).comp
        (continuous_apply 0)
      cont_grad := continuous_pi fun _ ↦ hsub_cont.comp (continuous_apply 0)
      hasFDeriv := fun y ↦ by
        have hp : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
        have hc' := (hv_deriv (y 0)).comp_hasFDerivAt y hp
        have hlin : (g (y 0) - pc) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) =
            dotCLM (fun _ : Fin 1 ↦ g (y 0) - pc) := by
          ext w; simp [dotCLM_apply]
        exact hlin ▸ hc' }
  have hcell : ∀ y : Fin 1 → ℝ, mechHam1D V y ((fun _ ↦ pc) + v.grad y) = c := fun y ↦ by
    unfold mechHam1D mechHamiltonian
    simp only [Pi.add_apply, v, add_sub_cancel]
    exact hdef (y 0)
  exact ⟨v, hcell, cell_problem_eq_effHam (mechHam1D_continuous hV) (mechHam1D_periodic hper) hcell⟩

/-- **Exact value at `p = 0` for any 1D mechanical Hamiltonian:**
`effHam (mechHam1D V) 0 = max_y V(y)`! -/
theorem mechEffHam1D_zero_eq_max {V : ℝ → ℝ} (hV : Continuous V) (hper : IsPeriodic1 V) :
    ∃ y₀ : ℝ, (∀ y, V y ≤ V y₀) ∧ effHam (mechHam1D V) 0 = V y₀ := by
  have hper1 : IsPeriodicZd (fun y : Fin 1 → ℝ ↦ V (y 0)) := isPeriodicZd_of_isPeriodic1 hper
  obtain ⟨y₀, _, hmax⟩ := hper1.exists_isMax (hV.comp (continuous_apply 0))
  have hlow_mem : ∀ φ : C1Per 1,
      V (y₀ 0) ≤ ⨆ y : Fin 1 → ℝ, mechHam1D V y (0 + φ.grad y) := fun φ ↦ by
    have h1 : V (y₀ 0) ≤ mechHam1D V y₀ (0 + φ.grad y₀) := by
      unfold mechHam1D mechHamiltonian; simp only [Pi.add_apply, Pi.zero_apply, zero_add]
      nlinarith [sq_nonneg (φ.grad y₀ 0)]
    exact h1.trans (le_ciSup (bddAbove_cell_sup (mechHam1D_continuous hV)
      (mechHam1D_periodic hper) φ 0) y₀)
  have hbb : BddBelow (range fun φ : C1Per 1 ↦ ⨆ y : Fin 1 → ℝ, mechHam1D V y (0 + φ.grad y)) :=
    ⟨V (y₀ 0), by rintro _ ⟨φ, rfl⟩; exact hlow_mem φ⟩
  refine ⟨y₀ 0, fun y ↦ hmax (fun _ ↦ y), le_antisymm ?_ (le_ciInf hlow_mem)⟩
  calc effHam (mechHam1D V) 0
      ≤ ⨆ y : Fin 1 → ℝ, mechHam1D V y (0 + (C1Per.zero 1).grad y) :=
        ciInf_le hbb (C1Per.zero 1)
    _ ≤ V (y₀ 0) := ciSup_le fun y ↦ by
        change (0 + (0 : ℝ)) ^ 2 / 2 + V (y 0) ≤ V (y₀ 0)
        simpa using hmax y

/-- **Strict Homogenization Gap / Failure of Naive Weak Averaging:**
for ANY non-constant continuous `1`-periodic potential `V`,
**`∫₀¹ mechHam1D V y 0 dy = ∫₀¹ V(y) dy < max_y V(y) = effHam (mechHam1D V) 0`!**
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, Strict homogenization gap for mechanical Hamiltonians"
  (relation := adapted)]
theorem homogenization_gap_mech1D {V : ℝ → ℝ} (hV : Continuous V) (hper : IsPeriodic1 V)
    (hnonconst : ∃ y₁ y₂ : ℝ, V y₁ < V y₂) :
    (∫ y in (0 : ℝ)..1, mechHam1D V (fun _ ↦ y) 0) < effHam (mechHam1D V) 0 := by
  obtain ⟨y₀, hVmax, heff⟩ := mechEffHam1D_zero_eq_max hV hper
  have hint_lt : (∫ y in (0 : ℝ)..1, V y) < V y₀ := by
    obtain ⟨y₁, y₂, h12⟩ := hnonconst
    have hlt : V y₁ < V y₀ := lt_of_lt_of_le h12 (hVmax y₂)
    set z₁ := Int.fract y₁
    have hz₁_mem : z₁ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hVz₁ : V z₁ < V y₀ := by
      have heq : V y₁ = V z₁ := hper.eq_fract y₁
      rwa [heq] at hlt
    have hcont_sub : Continuous (fun y ↦ V y₀ - V y) := continuous_const.sub hV
    have hnn : ∀ y, 0 ≤ V y₀ - V y := fun y ↦ sub_nonneg.mpr (hVmax y)
    have hpos_int : 0 < ∫ y in (0 : ℝ)..1, (V y₀ - V y) := by
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_sub.continuousAt (x := z₁))
        ((V y₀ - V z₁) / 2) (by linarith)
      let a := max (0 : ℝ) (z₁ - δ / 2)
      let b := min (1 : ℝ) (z₁ + δ / 2)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith [hz₁_mem.2]⟩,
               ⟨by linarith [hz₁_mem.1], by linarith⟩⟩
      have hge : ∀ y ∈ Icc a b, (V y₀ - V z₁) / 2 ≤ V y₀ - V y := fun y hy ↦ by
        have hd : dist y z₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have ha : z₁ - δ / 2 ≤ y := (le_max_right _ _).trans hy.1
          have hb : y ≤ z₁ + δ / 2 := hy.2.trans (min_le_right _ _)
          constructor <;> linarith
        have := hball hd
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb1 : b ≤ 1 := min_le_left _ _
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub.intervalIntegrable (μ := volume) 0 a)
        (hcont_sub.intervalIntegrable (μ := volume) a b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_sub.intervalIntegrable (μ := volume) 0 b)
        (hcont_sub.intervalIntegrable (μ := volume) b 1)
      have hp1 : 0 ≤ ∫ y in (0 : ℝ)..a, (V y₀ - V y) :=
        intervalIntegral.integral_nonneg ha0 fun y _ ↦ hnn y
      have hp3 : 0 ≤ ∫ y in b..1, (V y₀ - V y) :=
        intervalIntegral.integral_nonneg hb1 fun y _ ↦ hnn y
      have hp2 : 0 < ∫ y in a..b, (V y₀ - V y) := by
        calc 0 < ((V y₀ - V z₁) / 2) * (b - a) := mul_pos (by linarith) (sub_pos.mpr hab)
          _ = ∫ _y in a..b, ((V y₀ - V z₁) / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in a..b, (V y₀ - V y) :=
              intervalIntegral.integral_mono_on hab.le
                (continuous_const.intervalIntegrable a b)
                (hcont_sub.intervalIntegrable a b) hge
      linarith
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (hV.intervalIntegrable 0 1), intervalIntegral.integral_const, smul_eq_mul] at hpos_int
    linarith
  have heq : (∫ y in (0 : ℝ)..1, mechHam1D V (fun _ ↦ y) 0) = ∫ y in (0 : ℝ)..1, V y := by
    simp [mechHam1D, mechHamiltonian]
  rw [heq, heff]
  exact hint_lt

end Mechanical1D

section EvansPerturbedTestFunction

/-- Boundedness of any continuous `1`-periodic function on `ℝ`. -/
private theorem isPeriodic1_exists_bound {f : ℝ → ℝ} (hf : Continuous f) (hper : IsPeriodic1 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |f y| ≤ M := by
  have hp : IsPeriodicZd (fun y : Fin 1 → ℝ ↦ |f (y 0)|) :=
    fun y k ↦ by dsimp; rw [hper.add_int]
  obtain ⟨y₀, _, hmax⟩ := hp.exists_isMax (hf.abs.comp (continuous_apply 0))
  exact ⟨|f (y₀ 0)|, abs_nonneg _, fun y ↦ hmax (fun _ ↦ y)⟩

/-- Uniform continuity of `H(y, p)` in `p` uniformly over ALL `y ∈ ℝ`, whenever `H` is
continuous and `1`-periodic in `y`. -/
private theorem periodic_ham_unif_cont_in_p {H : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ p, IsPeriodic1 (fun y ↦ H y p))
    (p₀ R η : ℝ) (_hR : 0 ≤ R) (hη : 0 < η) :
    ∃ δ > 0, ∀ (y p₁ p₂ : ℝ),
      p₁ ∈ Icc (p₀ - R) (p₀ + R) → p₂ ∈ Icc (p₀ - R) (p₀ + R) →
      |p₁ - p₂| < δ → |H y p₁ - H y p₂| < η := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (p₀ - R) (p₀ + R)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have huc := hS_comp.uniformContinuousOn_of_continuous hH_cont.continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ, fun y p₁ p₂ hp₁ hp₂ hdist ↦ ?_⟩
  set z := Int.fract y
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h1 : H y p₁ = H z p₁ := (hH_per p₁).eq_fract y
  have h2 : H y p₂ = H z p₂ := (hH_per p₂).eq_fract y
  rw [h1, h2]
  have hd : dist (z, p₁) (z, p₂) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    exact hdist
  simpa [Real.dist_eq, Function.uncurry] using hball (z, p₁) ⟨hz, hp₁⟩ (z, p₂) ⟨hz, hp₂⟩ hd

/-- **Evans (1989) Perturbed Test-Function Method — Subsolution Stability:**
let `u_n` be a sequence of continuous local viscosity subsolutions of the oscillatory
Hamilton–Jacobi equation `∂ₜ u_n + H(x / ε_n, ∂ₓ u_n) = 0` on `Q` (with `ε_n > 0`, `ε_n → 0`),
converging uniformly on compact subsets of `Q` to `u`.
Suppose for every momentum `p` and tolerance `η > 0`, there exists a `C¹` `1`-periodic
approximate corrector `v` with `|H(y, p + v'(y)) - Hbar(p)| ≤ η` for all `y ∈ ℝ`.
Then `u` is a local viscosity subsolution of `∂ₜ u + Hbar(∂ₓ u) = 0`.
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991
  "Section 2, Evans perturbed test-function convergence (subsolution)" (relation := adapted)]
theorem evans_perturbed_test_subsolution
    {H : ℝ → ℝ → ℝ} {Hbar : ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ p, IsPeriodic1 (fun y ↦ H y p))
    (hcorr : ∀ (p η : ℝ), 0 < η →
      ∃ (v v' : ℝ → ℝ), IsPeriodic1 v ∧ Continuous v' ∧
        (∀ y, HasDerivAt v (v' y) y) ∧
        (∀ y, |H y (p + v' y) - Hbar p| ≤ η))
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    (hQ_int : ∀ t ∈ J, ∀ x ∈ X, ∃ r > 0,
      Metric.closedBall (t, x) r ⊆ Q ∧ Metric.ball (t, x) r ⊆ J ×ˢ X)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u_n : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsub : ∀ n, IsLocalSubsolutionOn (fun x _ p ↦ H (x / ε n) p) Q J X (u_n n))
    (hcont_n : ∀ n, ContinuousOn (Function.uncurry (u_n n)) Q)
    (hunif : ∀ K ⊆ Q, IsCompact K → ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ q ∈ K, |u_n n q.1 q.2 - u q.1 q.2| < δ) :
    IsLocalSubsolutionOn (fun _ _ p ↦ Hbar p) Q J X u := by
  intro φ φt φx t₀ x₀ ht₀ hx₀ hdt hdx hct hcx hlocmax
  by_contra hneg
  push Not at hneg
  set p₀ := φx t₀ x₀
  set gap := φt t₀ x₀ + Hbar p₀
  have hgap : 0 < gap := hneg
  set η := gap / 4
  have hη : 0 < η := by positivity
  obtain ⟨v, v', hv_per, hv'_cont, hv_d, hv_eq⟩ := hcorr p₀ η hη
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y ↦ (hv_d y).continuousAt
  obtain ⟨Mv, hMv_nn, hMv⟩ := isPeriodic1_exists_bound hv_cont hv_per
  have hv'_per : IsPeriodic1 v' := fun y ↦ by
    have hd1 := hv_d y
    have hd2 : HasDerivAt (fun s : ℝ ↦ v (s + 1)) (v' (y + 1)) y := by
      have hsh : HasDerivAt (fun s : ℝ ↦ s + 1) 1 y := (hasDerivAt_id y).add_const 1
      have hc := (hv_d (y + 1)).comp y hsh
      exact (mul_one (v' (y + 1))) ▸ hc
    have hfeq : (fun s : ℝ ↦ v (s + 1)) = v := funext hv_per
    rw [hfeq] at hd2
    exact hd2.unique hd1
  obtain ⟨Mv', hMv'_nn, hMv'⟩ := isPeriodic1_exists_bound hv'_cont hv'_per
  obtain ⟨δH, hδH, hH_uc⟩ := periodic_ham_unif_cont_in_p hH_cont hH_per p₀ (Mv' + 1) (gap / 4)
    (by linarith) (by positivity)
  have hφt_contAt : ContinuousAt (Function.uncurry φt) (t₀, x₀) := hct.continuousAt
  have hφx_contAt : ContinuousAt (Function.uncurry φx) (t₀, x₀) := hcx.continuousAt
  obtain ⟨r₀, hr₀, hballQ, hballJX⟩ := hQ_int t₀ ht₀ x₀ hx₀
  obtain ⟨r₁, hr₁, hmax_ball⟩ := hlocmax
  obtain ⟨r₂, hr₂, ht_ball⟩ := Metric.continuousAt_iff.mp hφt_contAt (gap / 8) (by positivity)
  obtain ⟨r₃, hr₃, hx_ball⟩ := Metric.continuousAt_iff.mp hφx_contAt
    (min (δH / 2) (1 / 2)) (by positivity)
  set r := min (min r₀ r₁) (min r₂ r₃) / 2
  have hr : 0 < r := by positivity
  have hr_lt₀ : r < r₀ := by
    have h1 : min (min r₀ r₁) (min r₂ r₃) ≤ r₀ :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hr_lt₁ : r < r₁ := by
    have h1 : min (min r₀ r₁) (min r₂ r₃) ≤ r₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp [r]; linarith
  have hr_lt₂ : r < r₂ := by
    have h1 : min (min r₀ r₁) (min r₂ r₃) ≤ r₂ :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hr_lt₃ : r < r₃ := by
    have h1 : min (min r₀ r₁) (min r₂ r₃) ≤ r₃ :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [r]; linarith
  set K := Metric.closedBall (t₀, x₀) r
  have hK_comp : IsCompact K := isCompact_closedBall (t₀, x₀) r
  have hK_subQ : K ⊆ Q := (Metric.closedBall_subset_closedBall hr_lt₀.le).trans hballQ
  have hK_subJX : Metric.ball (t₀, x₀) r ⊆ J ×ˢ X :=
    (Metric.ball_subset_ball hr_lt₀.le).trans hballJX
  have hK_max : ∀ q ∈ K, u q.1 q.2 - φ q.1 q.2 ≤ u t₀ x₀ - φ t₀ x₀ := fun q hq ↦ by
    have hd : q ∈ Metric.ball (t₀, x₀) r₁ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hq) hr_lt₁
    exact hmax_ball ⟨hK_subQ hq, hd⟩
  set α := min (gap / 8) (min (δH / 2) (1 / 2)) / (2 * r + 1)
  have hα : 0 < α := by positivity
  have h2αr_gap : 2 * α * r ≤ gap / 8 := by
    have h1 : α * (2 * r + 1) ≤ gap / 8 := by
      dsimp [α]; rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_left _ _
    linarith [hα]
  have h2αr_δH : 2 * α * r ≤ δH / 2 := by
    have h1 : α * (2 * r + 1) ≤ δH / 2 := by
      dsimp [α]; rw [div_mul_cancel₀ _ (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    linarith [hα]
  have h2αr_half : 2 * α * r ≤ 1 / 2 := by
    have h1 : α * (2 * r + 1) ≤ 1 / 2 := by
      dsimp [α]; rw [div_mul_cancel₀ _ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    linarith [hα]
  set ρ := α * r ^ 2 / 8
  have hρ : 0 < ρ := by positivity
  have hev_u := hunif K hK_subQ hK_comp ρ hρ
  have hev_ε : ∀ᶠ n in atTop, ε n * (Mv + 1) < ρ := by
    have hlim : Tendsto (fun n ↦ ε n * (Mv + 1)) atTop (𝓝 0) := by
      simpa using hε_lim.mul_const (Mv + 1)
    exact hlim.eventually (gt_mem_nhds hρ)
  obtain ⟨n, hn_u, hn_ε⟩ := (hev_u.and hev_ε).exists
  let ψ : ℝ → ℝ → ℝ := fun t x ↦
    φ t x + α * ((t - t₀) ^ 2 + (x - x₀) ^ 2) + ε n * v (x / ε n)
  let ψt : ℝ → ℝ → ℝ := fun t x ↦ φt t x + 2 * α * (t - t₀)
  let ψx : ℝ → ℝ → ℝ := fun t x ↦ φx t x + 2 * α * (x - x₀) + v' (x / ε n)
  have hψ_dt : ∀ s y, HasDerivAt (fun σ ↦ ψ σ y) (ψt s y) s := fun s y ↦ by
    have hq : HasDerivAt (fun σ ↦ (σ - t₀) ^ 2) (2 * (s - t₀)) s := by
      have hs1 : HasDerivAt (fun σ ↦ σ - t₀) 1 s := by simpa using (hasDerivAt_id s).sub_const t₀
      have hm := hs1.mul hs1
      rw [show (fun σ ↦ (σ - t₀) ^ 2) = fun σ ↦ (σ - t₀) * (σ - t₀) from funext fun _ ↦ sq _]
      exact (by ring : 1 * (s - t₀) + (s - t₀) * 1 = 2 * (s - t₀)) ▸ hm
    have h1 := ((hdt s y).add ((hq.add_const ((y - x₀) ^ 2)).const_mul α)).add_const
      (ε n * v (y / ε n))
    exact (by ring : φt s y + α * (2 * (s - t₀)) = ψt s y) ▸ h1
  have hψ_dx : ∀ s y, HasFDerivAt (fun z ↦ ψ s z) (innerSL ℝ (ψx s y)) y := fun s y ↦ by
    have hq : HasDerivAt (fun z ↦ (z - x₀) ^ 2) (2 * (y - x₀)) y := by
      have hs1 : HasDerivAt (fun z ↦ z - x₀) 1 y := by simpa using (hasDerivAt_id y).sub_const x₀
      have hm := hs1.mul hs1
      rw [show (fun z ↦ (z - x₀) ^ 2) = fun z ↦ (z - x₀) * (z - x₀) from funext fun _ ↦ sq _]
      exact (by ring : 1 * (y - x₀) + (y - x₀) * 1 = 2 * (y - x₀)) ▸ hm
    have hvd : HasDerivAt (fun z ↦ ε n * v (z / ε n)) (v' (y / ε n)) y := by
      have hdiv : HasDerivAt (fun z ↦ z / ε n) (1 / ε n) y := by
        simpa using (hasDerivAt_id y).div_const (ε n)
      have hc := ((hv_d (y / ε n)).comp y hdiv).const_mul (ε n)
      have hval : ε n * (v' (y / ε n) * (1 / ε n)) = v' (y / ε n) := by
        have hne : ε n ≠ 0 := (hε_pos n).ne'; field_simp [hne]
      exact hval ▸ hc
    have hφ_d : HasDerivAt (fun z ↦ φ s z) (φx s y) y := by
      have := (hdx s y).hasDerivAt
      simpa [innerSL_apply_apply] using this
    have htot := ((hφ_d.add ((hq.const_add ((s - t₀) ^ 2)).const_mul α)).add hvd)
    have hval : φx s y + α * (2 * (y - x₀)) + v' (y / ε n) = ψx s y := by dsimp [ψx]; ring
    have hd_tot : HasDerivAt (fun z ↦ ψ s z) (ψx s y) y := hval ▸ htot
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (ψx s y) = innerSL ℝ (ψx s y) := by
      ext; simp [innerSL_apply_apply]
    exact hlin ▸ hd_tot.hasFDerivAt
  have hψt_cont : Continuous (Function.uncurry ψt) :=
    hct.add (continuous_const.mul (continuous_fst.sub continuous_const))
  have hψx_cont : Continuous (Function.uncurry ψx) :=
    (hcx.add (continuous_const.mul (continuous_snd.sub continuous_const))).add
      (hv'_cont.comp (continuous_snd.div_const (ε n)))
  have hφ_cont : Continuous (Function.uncurry φ) := testFun_continuous hdt hdx hct hcx
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    (hφ_cont.add (continuous_const.mul
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)))).add
      (continuous_const.mul (hv_cont.comp (continuous_snd.div_const (ε n))))
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u_n n q.1 q.2 - ψ q.1 q.2) K :=
    ((hcont_n n).mono hK_subQ).sub hψ_cont.continuousOn
  obtain ⟨q_n, hq_n_mem, hq_n_max⟩ := hK_comp.exists_isMaxOn
    ⟨(t₀, x₀), Metric.mem_closedBall_self hr.le⟩ hdiff_cont
  have hq0_mem : (t₀, x₀) ∈ K := Metric.mem_closedBall_self hr.le
  have hineq0 : u_n n t₀ x₀ - ψ t₀ x₀ ≤ u_n n q_n.1 q_n.2 - ψ q_n.1 q_n.2 := hq_n_max hq0_mem
  have hpen_bd : α * ((q_n.1 - t₀) ^ 2 + (q_n.2 - x₀) ^ 2) < 4 * ρ := by
    have h1 := (abs_le.mp (hn_u q_n hq_n_mem).le).2
    have h2 := (abs_le.mp (hn_u (t₀, x₀) hq0_mem).le).1
    have h3 := hK_max q_n hq_n_mem
    have hv1 : |ε n * v (q_n.2 / ε n)| ≤ ε n * Mv := by
      rw [abs_mul, abs_of_pos (hε_pos n)]; exact mul_le_mul_of_nonneg_left (hMv _) (hε_pos n).le
    have hv2 : |ε n * v (x₀ / ε n)| ≤ ε n * Mv := by
      rw [abs_mul, abs_of_pos (hε_pos n)]; exact mul_le_mul_of_nonneg_left (hMv _) (hε_pos n).le
    have hεM : ε n * Mv < ρ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : Mv ≤ Mv + 1) (hε_pos n).le) hn_ε
    have hv1' := (abs_le.mp hv1).1
    have hv2' := (abs_le.mp hv2).2
    have hψ0 : ψ t₀ x₀ = φ t₀ x₀ + ε n * v (x₀ / ε n) := by simp [ψ]
    have hψq : ψ q_n.1 q_n.2 =
        φ q_n.1 q_n.2 + α * ((q_n.1 - t₀) ^ 2 + (q_n.2 - x₀) ^ 2) + ε n * v (q_n.2 / ε n) := rfl
    rw [hψ0, hψq] at hineq0
    linarith
  have hq_n_int : q_n ∈ Metric.ball (t₀, x₀) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hsq : (q_n.1 - t₀) ^ 2 + (q_n.2 - x₀) ^ 2 < r ^ 2 / 2 := by
      have h' : α * ((q_n.1 - t₀) ^ 2 + (q_n.2 - x₀) ^ 2) < α * (r ^ 2 / 2) := by
        linarith [show 4 * ρ = α * (r ^ 2 / 2) by dsimp [ρ]; ring]
      exact lt_of_mul_lt_mul_left h' hα.le
    have h1 : |q_n.1 - t₀| < r := by
      have hs : (q_n.1 - t₀) ^ 2 < r ^ 2 := by linarith [sq_nonneg (q_n.2 - x₀), sq_pos_of_pos hr]
      have := sq_lt_sq.mp hs; rwa [abs_of_pos hr] at this
    have h2 : |q_n.2 - x₀| < r := by
      have hs : (q_n.2 - x₀) ^ 2 < r ^ 2 := by linarith [sq_nonneg (q_n.1 - t₀), sq_pos_of_pos hr]
      have := sq_lt_sq.mp hs; rwa [abs_of_pos hr] at this
    exact max_lt h1 h2
  have hloc_on : ∃ ρ' > 0,
      IsMaxOn (fun q : ℝ × ℝ ↦ u_n n q.1 q.2 - ψ q.1 q.2)
        (Q ∩ Metric.ball q_n ρ') q_n := by
    refine ⟨r - dist q_n (t₀, x₀), sub_pos.mpr (Metric.mem_ball.mp hq_n_int), fun q hq ↦ ?_⟩
    have hqK : q ∈ K := Metric.mem_closedBall.mpr <| by
      have h1 := dist_triangle q q_n (t₀, x₀)
      have h2 := Metric.mem_ball.mp hq.2
      linarith
    exact hq_n_max hqK
  have hsub_ineq : ψt q_n.1 q_n.2 + H (q_n.2 / ε n) (ψx q_n.1 q_n.2) ≤ 0 :=
    hsub n ψ ψt ψx q_n.1 q_n.2 (hK_subJX hq_n_int).1 (hK_subJX hq_n_int).2
      hψ_dt hψ_dx hψt_cont hψx_cont hloc_on
  have hdt_dist : dist q_n (t₀, x₀) < r₂ := lt_trans (Metric.mem_ball.mp hq_n_int) hr_lt₂
  have hdx_dist : dist q_n (t₀, x₀) < r₃ := lt_trans (Metric.mem_ball.mp hq_n_int) hr_lt₃
  have ht_close : |φt q_n.1 q_n.2 - φt t₀ x₀| < gap / 8 := by
    simpa [Real.dist_eq, Function.uncurry] using ht_ball hdt_dist
  have hx_close : |φx q_n.1 q_n.2 - p₀| < min (δH / 2) (1 / 2) := by
    simpa [Real.dist_eq, Function.uncurry, p₀] using hx_ball hdx_dist
  have hq1_r : |q_n.1 - t₀| < r := by
    have := Metric.mem_ball.mp hq_n_int; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
    exact (le_max_left _ _).trans_lt this
  have hq2_r : |q_n.2 - x₀| < r := by
    have := Metric.mem_ball.mp hq_n_int; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
    exact (le_max_right _ _).trans_lt this
  have hp_diff : |(φx q_n.1 q_n.2 + 2 * α * (q_n.2 - x₀)) - p₀| < min δH 1 := by
    have htri : |(φx q_n.1 q_n.2 + 2 * α * (q_n.2 - x₀)) - p₀| ≤
        |φx q_n.1 q_n.2 - p₀| + 2 * α * |q_n.2 - x₀| := by
      have := abs_add_le (φx q_n.1 q_n.2 - p₀) (2 * α * (q_n.2 - x₀))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α)] at this
      have heq : (φx q_n.1 q_n.2 - p₀) + 2 * α * (q_n.2 - x₀) =
          (φx q_n.1 q_n.2 + 2 * α * (q_n.2 - x₀)) - p₀ := by ring
      rwa [heq] at this
    have h1 : |φx q_n.1 q_n.2 - p₀| < δH / 2 := lt_of_lt_of_le hx_close (min_le_left _ _)
    have h2 : |φx q_n.1 q_n.2 - p₀| < 1 / 2 := lt_of_lt_of_le hx_close (min_le_right _ _)
    have h3 : 2 * α * |q_n.2 - x₀| < δH / 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hq2_r (by positivity)) h2αr_δH
    have h4 : 2 * α * |q_n.2 - x₀| < 1 / 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hq2_r (by positivity)) h2αr_half
    exact lt_min (by linarith) (by linarith)
  have hmem1 : ψx q_n.1 q_n.2 ∈ Icc (p₀ - (Mv' + 1)) (p₀ + (Mv' + 1)) := by
    have hv'b := abs_le.mp (hMv' (q_n.2 / ε n))
    have hpb := abs_le.mp ((lt_of_lt_of_le hp_diff (min_le_right _ _)).le)
    dsimp [ψx]; constructor <;> linarith
  have hmem2 : p₀ + v' (q_n.2 / ε n) ∈ Icc (p₀ - (Mv' + 1)) (p₀ + (Mv' + 1)) := by
    have hv'b := abs_le.mp (hMv' (q_n.2 / ε n))
    constructor <;> linarith
  have hH_close : |H (q_n.2 / ε n) (ψx q_n.1 q_n.2) - H (q_n.2 / ε n) (p₀ + v' (q_n.2 / ε n))| <
      gap / 4 := by
    refine hH_uc (q_n.2 / ε n) _ _ hmem1 hmem2 ?_
    have heq : ψx q_n.1 q_n.2 - (p₀ + v' (q_n.2 / ε n)) =
        (φx q_n.1 q_n.2 + 2 * α * (q_n.2 - x₀)) - p₀ := by dsimp [ψx]; ring
    rw [heq]
    exact lt_of_lt_of_le hp_diff (min_le_left _ _)
  have hψt_low : φt t₀ x₀ - gap / 4 ≤ ψt q_n.1 q_n.2 := by
    have h1 := (abs_lt.mp ht_close).1
    have h2 : |2 * α * (q_n.1 - t₀)| ≤ gap / 8 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α)]
      exact (mul_le_mul_of_nonneg_left hq1_r.le (by positivity)).trans h2αr_gap
    dsimp [ψt]; linarith [(abs_le.mp h2).1]
  have hH_low : Hbar p₀ - gap / 2 ≤ H (q_n.2 / ε n) (ψx q_n.1 q_n.2) := by
    have h1 := (abs_le.mp (hv_eq (q_n.2 / ε n))).1
    have h2 := (abs_lt.mp hH_close).1
    linarith [show η = gap / 4 from rfl]
  linarith

/-- **Evans (1989) Perturbed Test-Function Method — Supersolution Stability:**
symmetric proof via negation (`w_n = -u_n`, `H̃(y, p) = -H(y, -p)`), yielding
`IsLocalSupersolutionOn (fun _ _ p ↦ Hbar p) Q J X u`!
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991
  "Section 2, Evans perturbed test-function convergence (supersolution)" (relation := adapted)]
theorem evans_perturbed_test_supersolution
    {H : ℝ → ℝ → ℝ} {Hbar : ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ p, IsPeriodic1 (fun y ↦ H y p))
    (hcorr : ∀ (p η : ℝ), 0 < η →
      ∃ (v v' : ℝ → ℝ), IsPeriodic1 v ∧ Continuous v' ∧
        (∀ y, HasDerivAt v (v' y) y) ∧
        (∀ y, |H y (p + v' y) - Hbar p| ≤ η))
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    (hQ_int : ∀ t ∈ J, ∀ x ∈ X, ∃ r > 0,
      Metric.closedBall (t, x) r ⊆ Q ∧ Metric.ball (t, x) r ⊆ J ×ˢ X)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u_n : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsup : ∀ n, IsLocalSupersolutionOn (fun x _ p ↦ H (x / ε n) p) Q J X (u_n n))
    (hcont_n : ∀ n, ContinuousOn (Function.uncurry (u_n n)) Q)
    (hunif : ∀ K ⊆ Q, IsCompact K → ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ q ∈ K, |u_n n q.1 q.2 - u q.1 q.2| < δ) :
    IsLocalSupersolutionOn (fun _ _ p ↦ Hbar p) Q J X u := by
  let H' : ℝ → ℝ → ℝ := fun y p ↦ -H y (-p)
  let Hbar' : ℝ → ℝ := fun p ↦ -Hbar (-p)
  have hH'_cont : Continuous (Function.uncurry H') := by
    change Continuous (fun q : ℝ × ℝ ↦ -H q.1 (-q.2))
    exact (hH_cont.comp (continuous_fst.prodMk continuous_snd.neg)).neg
  have hH'_per : ∀ p, IsPeriodic1 (fun y ↦ H' y p) := fun p y ↦ by
    change -H (y + 1) (-p) = -H y (-p)
    exact congrArg Neg.neg (hH_per (-p) y)
  have hcorr' : ∀ (p η : ℝ), 0 < η →
      ∃ (v v' : ℝ → ℝ), IsPeriodic1 v ∧ Continuous v' ∧
        (∀ y, HasDerivAt v (v' y) y) ∧
        (∀ y, |H' y (p + v' y) - Hbar' p| ≤ η) := fun p η hη ↦ by
    obtain ⟨v, v', hv_per, hv'_cont, hv_d, hv_eq⟩ := hcorr (-p) η hη
    refine ⟨fun y ↦ -v y, fun y ↦ -v' y, fun y ↦ by dsimp; rw [hv_per y], hv'_cont.neg,
      fun y ↦ (hv_d y).neg, fun y ↦ ?_⟩
    dsimp [H', Hbar']
    have harg : -(p + -v' y) = -p + v' y := by ring
    have heq : -H y (-(p + -v' y)) - -Hbar (-p) = -(H y (-p + v' y) - Hbar (-p)) := by
      rw [harg]; ring
    rw [heq, abs_neg]
    exact hv_eq y
  have hsub' : ∀ n, IsLocalSubsolutionOn (fun x _ p ↦ H' (x / ε n) p) Q J X
      (fun t x ↦ -u_n n t x) := fun n φ φt φx t x ht hx hdt hdx hct hcx hlocmax ↦ by
    obtain ⟨r, hr, hrmax⟩ := hlocmax
    have hmin : ∃ r' > 0, IsMinOn (fun q : ℝ × ℝ ↦ u_n n q.1 q.2 - (-φ q.1 q.2))
        (Q ∩ Metric.ball (t, x) r') (t, x) :=
      ⟨r, hr, fun q hq ↦ by have h := hrmax hq; dsimp at h ⊢; linarith⟩
    have hineq := hsup n (fun s y ↦ -φ s y) (fun s y ↦ -φt s y) (fun s y ↦ -φx s y) t x ht hx
      (fun s y ↦ (hdt s y).neg)
      (fun s y ↦ by
        have hd := (hdx s y).neg
        have hlin : -(innerSL ℝ (φx s y)) = innerSL ℝ (-φx s y) := by
          ext; simp [innerSL_apply_apply]
        exact hlin ▸ hd)
      hct.neg hcx.neg hmin
    dsimp [H'] at hineq ⊢
    linarith
  have hres := evans_perturbed_test_subsolution (u := fun t x ↦ -u t x)
    hH'_cont hH'_per hcorr' hQ_int hε_pos hε_lim hsub' (fun n ↦ (hcont_n n).neg)
    (fun K hKQ hKc δ hδ ↦ by
      filter_upwards [hunif K hKQ hKc δ hδ] with n hn q hq
      have heq : -u_n n q.1 q.2 - -u q.1 q.2 = -(u_n n q.1 q.2 - u q.1 q.2) := by ring
      rw [heq, abs_neg]; exact hn q hq)
  intro φ φt φx t x ht hx hdt hdx hct hcx hlocmin
  obtain ⟨r, hr, hrmin⟩ := hlocmin
  have hmax : ∃ r' > 0, IsMaxOn (fun q : ℝ × ℝ ↦ -u q.1 q.2 - (-φ q.1 q.2))
      (Q ∩ Metric.ball (t, x) r') (t, x) :=
    ⟨r, hr, fun q hq ↦ by have h := hrmin hq; dsimp at h ⊢; linarith⟩
  have hineq := hres (fun s y ↦ -φ s y) (fun s y ↦ -φt s y) (fun s y ↦ -φx s y) t x ht hx
    (fun s y ↦ (hdt s y).neg)
    (fun s y ↦ by
      have hd := (hdx s y).neg
      have hlin : -(innerSL ℝ (φx s y)) = innerSL ℝ (-φx s y) := by
        ext; simp [innerSL_apply_apply]
      exact hlin ▸ hd)
    hct.neg hcx.neg hmax
  dsimp [Hbar'] at hineq
  rw [neg_neg] at hineq
  linarith

/-- **Evans (1989) Full Viscosity Homogenization Theorem:**
the uniform limit `u` of continuous local viscosity solutions of `∂ₜ u_n + H(x/ε_n, ∂ₓ u_n) = 0`
is a local viscosity solution of `∂ₜ u + Hbar(∂ₓ u) = 0`!
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991
  "Section 2, Evans perturbed test-function convergence (full solution)" (relation := adapted)]
theorem evans_homogenization_solution
    {H : ℝ → ℝ → ℝ} {Hbar : ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ p, IsPeriodic1 (fun y ↦ H y p))
    (hcorr : ∀ (p η : ℝ), 0 < η →
      ∃ (v v' : ℝ → ℝ), IsPeriodic1 v ∧ Continuous v' ∧
        (∀ y, HasDerivAt v (v' y) y) ∧
        (∀ y, |H y (p + v' y) - Hbar p| ≤ η))
    {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    (hQ_int : ∀ t ∈ J, ∀ x ∈ X, ∃ r > 0,
      Metric.closedBall (t, x) r ⊆ Q ∧ Metric.ball (t, x) r ⊆ J ×ˢ X)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u_n : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsLocalSolutionOn (fun x _ p ↦ H (x / ε n) p) Q J X (u_n n))
    (hcont_n : ∀ n, ContinuousOn (Function.uncurry (u_n n)) Q)
    (hunif : ∀ K ⊆ Q, IsCompact K → ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ q ∈ K, |u_n n q.1 q.2 - u q.1 q.2| < δ) :
    IsLocalSolutionOn (fun _ _ p ↦ Hbar p) Q J X u :=
  ⟨evans_perturbed_test_subsolution hH_cont hH_per hcorr hQ_int hε_pos hε_lim
      (fun n ↦ (hsol n).1) hcont_n hunif,
   evans_perturbed_test_supersolution hH_cont hH_per hcorr hQ_int hε_pos hε_lim
      (fun n ↦ (hsol n).2) hcont_n hunif⟩

end EvansPerturbedTestFunction

end OptimizationDynamics.PDE.HamiltonJacobi

