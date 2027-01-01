/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.PDE.Viscosity.GeneralParabolicCrandallIshii
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-! # Path-Dependent Calculus and Viscosity HJB Equations (Dupire 2009 / EKTZ 2014)

Formalizes Dupire's (2009) functional Itô calculus and Ekren–Keller–Touzi–Zhang (2014)
path-dependent Hamilton–Jacobi–Bellman (HJB) theory on the canonical path space
`Λ_T = [0, T] × (ℝ → ℝ)` equipped with Dupire's stopped-path parabolic pseudometric:

`pathDist t ω s ω' = √|t - s| + ⨆ r : Icc 0 (max t s), |ω (min r t) - ω' (min r s)|`.

## Main Results

1. **Canonical path geometry & non-anticipativity**:
   `stopPath`, `bumpPath`, `pathNorm`, `pathDist` (reflexivity, symmetry, nonnegativity,
   triangle inequality, `pathDist_stopPath_eq_zero`, `pathDist_bumpPath_eq`), and
   `IsNonAnticipative` (closed under addition, subtraction, multiplication, composition).
2. **Dupire horizontal & vertical derivatives** (`HasDupireTimeDeriv`, `HasDupireSpaceDeriv`,
   `HasDupireSpaceDeriv2`, `dupireDt`, `dupireDx`, `dupireDxx`):
   - uniqueness, linearity, product rule, chain rule (first and second order);
   - Markovian specialization `u(t, ω) = g(t, ω(t))`;
   - running-integral specialization `u(t, ω) = ∫₀ᵗ ω(s) ds` (`∂_t u = ω(t)`, `∂_ω u = 0`,
     `∂_{ωω} u = 0`);
   - cylindrical smooth functionals `cylFun g ts t ω = g(t, (ω (ts i))_i, ω t)` (with exact
     Dupire derivatives and exact functional FTC / change-of-variables formula
     `functional_ftc_cylindrical`);
   - mixed running-integral functionals `runIntFun g t ω = g(t, ∫₀ᵗ ω(s) ds, ω t)` (with exact
     Dupire derivatives `∂_t = g_t + ω(t) g_y`, `∂_ω = g_x`, `∂_{ωω} = g_{xx}` and exact
     functional FTC `functional_ftc_runInt`).
3. **Path-dependent HJB, Dynamic Programming Principle, Verification & Comparison**:
   - `pdHam` (degenerate ellipticity, convexity in `(p, q)`, non-anticipativity);
   - `pdValue` and exact **path-dependent DPP** (`pd_dpp`);
   - smooth Dupire test-functional viscosity solutions (`IsPDViscSub`, `IsPDViscSuper`,
     `IsPDViscSol`);
   - **path-dependent verification theorem** (`pd_verification`);
   - **unconditional `bumpPath` optimality comparison & uniqueness**
     (`pd_comparison_of_exists_max`, `pd_unique_of_exists_max`): derives
     `∂_ω u = ∂_ω v`, `∂_{ωω} u ≤ ∂_{ωω} v`, and `∂_t u - ∂_t v + ε ≤ 0` directly from
     `IsMaxOn`, `hu`, and `hv` (zero assumed derivative optimality conditions!), plus
     **unconditional compact-box parabolic comparison** (`parabolic_comparison_compact`)
     proving maximizer existence via `IsCompact.exists_isMaxOn`;
   - **viscosity HJB lemma** (`pd_value_isViscSol_of_generator` from DPP + generator limits).
   - Note: `functional_ftc_cylindrical` and `functional_ftc_runInt` are deterministic
     change-of-variables (FTC) formulas along `C¹` paths (not stochastic functional Itô
     with `½ σ² ∂_{ωω} F` on Wiener space).
4. **Zero-`hmax` path-dependent & viscosity comparison (Borwein–Preiss + Crandall–Ishii)**:
   - `borwein_preiss_quadratic`: explicit quadratic-sum Borwein–Preiss variational principle
     on arbitrary complete real inner product spaces;
   - `quadPen` / `isDupireC12_quadPen`: causal `L²` quadratic penalty functional in
     `IsDupireC12 T` with exact closed-form horizontal and vertical derivatives;
   - `pd_visc_vs_classical_comparison_no_hmax` and `pd_classical_vs_visc_comparison_no_hmax`:
     second-order path-dependent comparison with zero `hmax` on `StatePathL2 T`;
   - `pd_comparison_no_hmax`: second-order classical comparison with zero `hmax` and zero
     assumed optimality conditions;
   - `pd_visc_comparison_first_order_no_hmax`: first-order path-dependent viscosity-vs-viscosity
     comparison with zero `hmax` and zero `C^{1,2}` via Borwein–Preiss + doubling of variables;
   - `pd_visc_comparison_markovian_compact` and `pd_visc_comparison_runInt_compact`:
     unconditional second-order viscosity-vs-viscosity comparison for Markovian and non-Markovian
     running-integral functionals via `parabolic_comparison_no_hCI_usc`.

## References

* [borwein1987]
* [crandallishii1992]
* [dupire2009]
* [ektz2014]
* [bardi1997]
* [flemingrishel1975]
-/

@[expose] public section

set_option linter.style.longFile 5300

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Viscosity.PathDependentHJB

section PathGeometry

/-- Stopped path `ω_{· ∧ t}(s) = ω (min s t)`. -/
def stopPath (t : ℝ) (ω : ℝ → ℝ) (s : ℝ) : ℝ := ω (min s t)

/-- Dupire vertical jump perturbation `ω^{t, h}(s) = ω s + h 𝟙_{[t, ∞)}(s)`. -/
def bumpPath (t h : ℝ) (ω : ℝ → ℝ) (s : ℝ) : ℝ := ω s + if t ≤ s then h else 0

@[simp] lemma stopPath_of_le {t s : ℝ} (ω : ℝ → ℝ) (hs : s ≤ t) : stopPath t ω s = ω s := by
  simp [stopPath, min_eq_left hs]

@[simp] lemma stopPath_of_ge {t s : ℝ} (ω : ℝ → ℝ) (hs : t ≤ s) : stopPath t ω s = ω t := by
  simp [stopPath, min_eq_right hs]

lemma stopPath_idemp (t : ℝ) (ω : ℝ → ℝ) : stopPath t (stopPath t ω) = stopPath t ω := by
  ext s; simp [stopPath]

lemma stopPath_comp_of_le {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (ω : ℝ → ℝ) :
    stopPath t₁ (stopPath t₂ ω) = stopPath t₁ ω := by
  ext s; simp only [stopPath]
  rw [min_eq_left ((min_le_right s t₁).trans h)]

lemma stopPath_continuous {t : ℝ} {ω : ℝ → ℝ} (hω : Continuous ω) :
    Continuous (stopPath t ω) :=
  hω.comp (continuous_id.min continuous_const)

@[simp] lemma bumpPath_zero (t : ℝ) (ω : ℝ → ℝ) : bumpPath t 0 ω = ω := by
  ext s; simp [bumpPath]

lemma bumpPath_add (t h₁ h₂ : ℝ) (ω : ℝ → ℝ) :
    bumpPath t h₂ (bumpPath t h₁ ω) = bumpPath t (h₁ + h₂) ω := by
  ext s; simp only [bumpPath]; split_ifs <;> ring

@[simp] lemma bumpPath_of_lt {t s : ℝ} (h : ℝ) (ω : ℝ → ℝ) (hs : s < t) :
    bumpPath t h ω s = ω s := by
  simp [bumpPath, not_le_of_gt hs]

@[simp] lemma bumpPath_of_ge {t s : ℝ} (h : ℝ) (ω : ℝ → ℝ) (hs : t ≤ s) :
    bumpPath t h ω s = ω s + h := by
  simp [bumpPath, hs]

lemma bumpPath_stopPath (t h : ℝ) (ω : ℝ → ℝ) :
    bumpPath t h (stopPath t ω) = stopPath t (bumpPath t h ω) := by
  ext s; simp only [bumpPath, stopPath]
  by_cases hs : t ≤ s
  · simp [hs]
  · simp [hs, min_eq_left (le_of_not_ge hs)]

/-- Supremum norm of a path on `[0, T]`: `‖ω‖_{[0,T]} = ⨆_{s ∈ [0,T]} |ω s|`. -/
def pathNorm (T : ℝ) (ω : ℝ → ℝ) : ℝ := ⨆ s : Icc 0 T, |ω s.1|

lemma pathNorm_nonneg (T : ℝ) (ω : ℝ → ℝ) : 0 ≤ pathNorm T ω :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma abs_le_pathNorm {T s : ℝ} {ω : ℝ → ℝ} (_hT : 0 ≤ T)
    (hb : BddAbove (range fun r : Icc 0 T ↦ |ω r.1|)) (hs : s ∈ Icc 0 T) :
    |ω s| ≤ pathNorm T ω :=
  le_ciSup hb ⟨s, hs⟩

lemma pathNorm_le_of_forall {T M : ℝ} {ω : ℝ → ℝ} (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 T, |ω s| ≤ M) : pathNorm T ω ≤ M := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact ciSup_le fun s ↦ h s.1 s.2

lemma pathNorm_eq_zero_of_eq_zero {T : ℝ} {ω : ℝ → ℝ} (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 T, ω s = 0) : pathNorm T ω = 0 :=
  le_antisymm (pathNorm_le_of_forall hT fun s hs ↦ by simp [h s hs])
    (pathNorm_nonneg T ω)

lemma pathNorm_bddAbove_of_continuousOn {T : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc 0 T)) :
    BddAbove (range fun r : Icc 0 T ↦ |ω r.1|) :=
  (isCompact_range (continuous_abs.comp hω.domRestrict)).bddAbove

lemma pathNorm_triangle {T : ℝ} {ω₁ ω₂ : ℝ → ℝ} (hT : 0 ≤ T)
    (hb₁ : BddAbove (range fun r : Icc 0 T ↦ |ω₁ r.1|))
    (hb₂ : BddAbove (range fun r : Icc 0 T ↦ |ω₂ r.1|)) :
    pathNorm T (fun s ↦ ω₁ s + ω₂ s) ≤ pathNorm T ω₁ + pathNorm T ω₂ :=
  pathNorm_le_of_forall hT
    fun _ hs ↦ (abs_add_le _ _).trans
      (add_le_add (abs_le_pathNorm hT hb₁ hs) (abs_le_pathNorm hT hb₂ hs))

lemma pathNorm_stopPath_le {T t : ℝ} {ω : ℝ → ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hb : BddAbove (range fun r : Icc 0 T ↦ |ω r.1|)) :
    pathNorm T (stopPath t ω) ≤ pathNorm T ω :=
  pathNorm_le_of_forall hT fun s hs ↦ by
    unfold stopPath
    exact abs_le_pathNorm hT hb ⟨le_min hs.1 ht.1, (min_le_left s t).trans hs.2⟩

/-- Dupire's parabolic stopped-path pseudometric on `[0, ∞) × (ℝ → ℝ)`:
`pathDist t ω s ω' = √|t - s| + ‖ω_{·∧t} - ω'_{·∧s}‖_{[0, max t s]}`. -/
def pathDist (t : ℝ) (ω : ℝ → ℝ) (s : ℝ) (ω' : ℝ → ℝ) : ℝ :=
  Real.sqrt |t - s| + pathNorm (max t s) (fun r ↦ stopPath t ω r - stopPath s ω' r)

lemma pathDist_nonneg (t : ℝ) (ω : ℝ → ℝ) (s : ℝ) (ω' : ℝ → ℝ) :
    0 ≤ pathDist t ω s ω' :=
  add_nonneg (Real.sqrt_nonneg _) (pathNorm_nonneg _ _)

lemma pathDist_self {t : ℝ} (ht : 0 ≤ t) (ω : ℝ → ℝ) : pathDist t ω t ω = 0 := by
  unfold pathDist
  rw [sub_self, abs_zero, Real.sqrt_zero, zero_add, max_self]
  exact pathNorm_eq_zero_of_eq_zero ht fun r _ ↦ sub_self _

lemma pathDist_symm (t : ℝ) (ω : ℝ → ℝ) (s : ℝ) (ω' : ℝ → ℝ) :
    pathDist t ω s ω' = pathDist s ω' t ω := by
  unfold pathDist
  rw [abs_sub_comm t s, max_comm t s]
  congr 1; unfold pathNorm
  congr 1; ext r; rw [abs_sub_comm]

lemma pathDist_stopPath_left (t : ℝ) (ω : ℝ → ℝ) (s : ℝ) (ω' : ℝ → ℝ) :
    pathDist t (stopPath t ω) s ω' = pathDist t ω s ω' := by
  simp only [pathDist, stopPath_idemp]

lemma pathDist_stopPath_self {t : ℝ} (ht : 0 ≤ t) (ω : ℝ → ℝ) :
    pathDist t ω t (stopPath t ω) = 0 := by
  rw [pathDist_symm, pathDist_stopPath_left, pathDist_self ht]

/-- Vertical perturbation moves a path by exact Dupire distance `|h|`. -/
theorem pathDist_bumpPath_eq {t : ℝ} (ht : 0 ≤ t) (h : ℝ) (ω : ℝ → ℝ) :
    pathDist t ω t (bumpPath t h ω) = |h| := by
  unfold pathDist
  rw [sub_self, abs_zero, Real.sqrt_zero, zero_add, max_self]
  have heq : ∀ r ∈ Icc 0 t, |stopPath t ω r - stopPath t (bumpPath t h ω) r| =
      if r = t then |h| else 0 := fun r hr ↦ by
    by_cases hrt : r = t
    · subst hrt; simp [stopPath, bumpPath]
    · have hlt : r < t := lt_of_le_of_ne hr.2 hrt
      simp [stopPath, bumpPath, min_eq_left hr.2, not_le_of_gt hlt, hrt]
  have hle : pathNorm t (fun r ↦ stopPath t ω r - stopPath t (bumpPath t h ω) r) ≤ |h| :=
    pathNorm_le_of_forall ht fun r hr ↦ by
      rw [heq r hr]; split_ifs <;> simp
  have hge : |h| ≤ pathNorm t (fun r ↦ stopPath t ω r - stopPath t (bumpPath t h ω) r) := by
    have hbd : BddAbove (range fun r : Icc 0 t ↦
        |stopPath t ω r.1 - stopPath t (bumpPath t h ω) r.1|) :=
      ⟨|h|, by rintro _ ⟨r, rfl⟩; dsimp only; rw [heq r.1 r.2]; split_ifs <;> simp⟩
    have hmem := abs_le_pathNorm
      (ω := fun r ↦ stopPath t ω r - stopPath t (bumpPath t h ω) r) ht hbd ⟨ht, le_rfl⟩
    simpa [heq t ⟨ht, le_rfl⟩] using hmem
  exact le_antisymm hle hge

/-- Triangle inequality for Dupire's parabolic stopped-path pseudometric on continuous paths. -/
theorem pathDist_triangle {t₁ t₂ t₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    {ω₁ ω₂ ω₃ : ℝ → ℝ}
    (hω₁ : Continuous ω₁) (hω₂ : Continuous ω₂) (hω₃ : Continuous ω₃) :
    pathDist t₁ ω₁ t₃ ω₃ ≤ pathDist t₁ ω₁ t₂ ω₂ + pathDist t₂ ω₂ t₃ ω₃ := by
  unfold pathDist
  have hsqrt : Real.sqrt |t₁ - t₃| ≤ Real.sqrt |t₁ - t₂| + Real.sqrt |t₂ - t₃| := by
    have h1 : |t₁ - t₃| ≤ |t₁ - t₂| + |t₂ - t₃| := abs_sub_le t₁ t₂ t₃
    have h2 : |t₁ - t₂| + |t₂ - t₃| ≤ (Real.sqrt |t₁ - t₂| + Real.sqrt |t₂ - t₃|) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg |t₁ - t₂|) (Real.sqrt_nonneg |t₂ - t₃|)]
    exact (Real.sqrt_le_iff).mpr
      ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h1.trans h2⟩
  let M : ℝ := max (max t₁ t₂) t₃
  have hM_nn : 0 ≤ M := le_trans ht₃ (le_max_right _ _)
  have h12_M : max t₁ t₂ ≤ M := le_max_left _ _
  have h23_M : max t₂ t₃ ≤ M := max_le ((le_max_right t₁ t₂).trans h12_M) (le_max_right _ _)
  have h13_M : max t₁ t₃ ≤ M := max_le ((le_max_left t₁ t₂).trans h12_M) (le_max_right _ _)
  have hbd12 : BddAbove (range fun r : Icc 0 M ↦ |stopPath t₁ ω₁ r.1 - stopPath t₂ ω₂ r.1|) :=
    pathNorm_bddAbove_of_continuousOn
      ((stopPath_continuous hω₁).sub (stopPath_continuous hω₂)).continuousOn
  have hbd23 : BddAbove (range fun r : Icc 0 M ↦ |stopPath t₂ ω₂ r.1 - stopPath t₃ ω₃ r.1|) :=
    pathNorm_bddAbove_of_continuousOn
      ((stopPath_continuous hω₂).sub (stopPath_continuous hω₃)).continuousOn
  have hnorm_13 : pathNorm (max t₁ t₃) (fun r ↦ stopPath t₁ ω₁ r - stopPath t₃ ω₃ r) ≤
      pathNorm (max t₁ t₂) (fun r ↦ stopPath t₁ ω₁ r - stopPath t₂ ω₂ r) +
      pathNorm (max t₂ t₃) (fun r ↦ stopPath t₂ ω₂ r - stopPath t₃ ω₃ r) := by
    have hstep1 : pathNorm (max t₁ t₃) (fun r ↦ stopPath t₁ ω₁ r - stopPath t₃ ω₃ r) ≤
        pathNorm M (fun r ↦ stopPath t₁ ω₁ r - stopPath t₃ ω₃ r) :=
      pathNorm_le_of_forall (le_trans ht₁ (le_max_left _ _)) fun r hr ↦ by
        have hbd13 : BddAbove (range fun r : Icc 0 M ↦
            |stopPath t₁ ω₁ r.1 - stopPath t₃ ω₃ r.1|) :=
          pathNorm_bddAbove_of_continuousOn
            ((stopPath_continuous hω₁).sub (stopPath_continuous hω₃)).continuousOn
        exact abs_le_pathNorm (ω := fun r ↦ stopPath t₁ ω₁ r - stopPath t₃ ω₃ r)
          hM_nn hbd13 ⟨hr.1, hr.2.trans h13_M⟩
    have hsplit : (fun r ↦ stopPath t₁ ω₁ r - stopPath t₃ ω₃ r) =
        fun r ↦ (stopPath t₁ ω₁ r - stopPath t₂ ω₂ r) + (stopPath t₂ ω₂ r - stopPath t₃ ω₃ r) := by
      ext r; ring
    have hstep2 := hsplit ▸ pathNorm_triangle
      (ω₁ := fun r ↦ stopPath t₁ ω₁ r - stopPath t₂ ω₂ r)
      (ω₂ := fun r ↦ stopPath t₂ ω₂ r - stopPath t₃ ω₃ r) hM_nn hbd12 hbd23
    have h12' : pathNorm M (fun r ↦ stopPath t₁ ω₁ r - stopPath t₂ ω₂ r) ≤
        pathNorm (max t₁ t₂) (fun r ↦ stopPath t₁ ω₁ r - stopPath t₂ ω₂ r) :=
      pathNorm_le_of_forall hM_nn fun r hr ↦ by
        have heq : stopPath t₁ ω₁ r - stopPath t₂ ω₂ r =
            stopPath t₁ ω₁ (min r (max t₁ t₂)) - stopPath t₂ ω₂ (min r (max t₁ t₂)) := by
          simp only [stopPath, min_assoc, min_eq_right (le_max_left t₁ t₂),
            min_eq_right (le_max_right t₁ t₂)]
        rw [heq]
        have hbd : BddAbove (range fun r : Icc 0 (max t₁ t₂) ↦
            |stopPath t₁ ω₁ r.1 - stopPath t₂ ω₂ r.1|) :=
          pathNorm_bddAbove_of_continuousOn
            ((stopPath_continuous hω₁).sub (stopPath_continuous hω₂)).continuousOn
        exact abs_le_pathNorm (ω := fun r ↦ stopPath t₁ ω₁ r - stopPath t₂ ω₂ r)
          (le_trans ht₁ (le_max_left _ _)) hbd
          ⟨le_min hr.1 (le_trans ht₁ (le_max_left _ _)), min_le_right _ _⟩
    have h23' : pathNorm M (fun r ↦ stopPath t₂ ω₂ r - stopPath t₃ ω₃ r) ≤
        pathNorm (max t₂ t₃) (fun r ↦ stopPath t₂ ω₂ r - stopPath t₃ ω₃ r) :=
      pathNorm_le_of_forall hM_nn fun r hr ↦ by
        have heq : stopPath t₂ ω₂ r - stopPath t₃ ω₃ r =
            stopPath t₂ ω₂ (min r (max t₂ t₃)) - stopPath t₃ ω₃ (min r (max t₂ t₃)) := by
          simp only [stopPath, min_assoc, min_eq_right (le_max_left t₂ t₃),
            min_eq_right (le_max_right t₂ t₃)]
        rw [heq]
        have hbd : BddAbove (range fun r : Icc 0 (max t₂ t₃) ↦
            |stopPath t₂ ω₂ r.1 - stopPath t₃ ω₃ r.1|) :=
          pathNorm_bddAbove_of_continuousOn
            ((stopPath_continuous hω₂).sub (stopPath_continuous hω₃)).continuousOn
        exact abs_le_pathNorm (ω := fun r ↦ stopPath t₂ ω₂ r - stopPath t₃ ω₃ r)
          (le_trans ht₂ (le_max_left _ _)) hbd
          ⟨le_min hr.1 (le_trans ht₂ (le_max_left _ _)), min_le_right _ _⟩
    linarith
  linarith

/-- Non-anticipative (causal / adapted) functional on `[0, T]`: `u(t, ω)` depends only on
the history `ω|_{[0, t]}`. -/
def IsNonAnticipative (T : ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ ω ω' : ℝ → ℝ, (∀ s ∈ Icc 0 t, ω s = ω' s) → u t ω = u t ω'

lemma IsNonAnticipative.eq_stopPath {T : ℝ} {u : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : ℝ → ℝ) :
    u t (stopPath t ω) = u t ω :=
  hu t ht (stopPath t ω) ω fun _ hs ↦ stopPath_of_le ω hs.2

lemma IsNonAnticipative.const (T c : ℝ) : IsNonAnticipative T (fun _ _ ↦ c) :=
  fun _ _ _ _ _ ↦ rfl

lemma IsNonAnticipative.add {T : ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) (hv : IsNonAnticipative T v) :
    IsNonAnticipative T (fun t ω ↦ u t ω + v t ω) :=
  fun t ht ω ω' h ↦ congrArg₂ (· + ·) (hu t ht ω ω' h) (hv t ht ω ω' h)

lemma IsNonAnticipative.sub {T : ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) (hv : IsNonAnticipative T v) :
    IsNonAnticipative T (fun t ω ↦ u t ω - v t ω) :=
  fun t ht ω ω' h ↦ congrArg₂ (· - ·) (hu t ht ω ω' h) (hv t ht ω ω' h)

lemma IsNonAnticipative.mul {T : ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) (hv : IsNonAnticipative T v) :
    IsNonAnticipative T (fun t ω ↦ u t ω * v t ω) :=
  fun t ht ω ω' h ↦ congrArg₂ (· * ·) (hu t ht ω ω' h) (hv t ht ω ω' h)

lemma IsNonAnticipative.const_mul {T : ℝ} (c : ℝ) {u : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) : IsNonAnticipative T (fun t ω ↦ c * u t ω) :=
  fun t ht ω ω' h ↦ congrArg (c * ·) (hu t ht ω ω' h)

lemma IsNonAnticipative.comp {T : ℝ} (g : ℝ → ℝ) {u : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsNonAnticipative T u) : IsNonAnticipative T (fun t ω ↦ g (u t ω)) :=
  fun t ht ω ω' h ↦ congrArg g (hu t ht ω ω' h)

lemma isNonAnticipative_eval (T : ℝ) : IsNonAnticipative T (fun t ω ↦ ω t) :=
  fun t ht _ _ h ↦ h t ⟨ht.1, le_rfl⟩

lemma isNonAnticipative_runningIntegral (T : ℝ) :
    IsNonAnticipative T (fun t ω ↦ ∫ s in (0 : ℝ)..t, ω s) :=
  fun t ht ω ω' h ↦ intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; exact h s hs

end PathGeometry

section DupireCalculus

/-- **Dupire horizontal derivative** (Dupire 2009, eq. (1); Cont–Fournié 2010):
`∂_t u(t, ω) = lim_{h→0⁺} (u(t+h, ω_{·∧t}) - u(t, ω_{·∧t})) / h`. -/
def HasDupireTimeDeriv (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) (d : ℝ) : Prop :=
  HasDerivWithinAt (fun h ↦ u (t + h) (stopPath t ω)) d (Ici 0) 0

/-- **Dupire vertical derivative** `∂_ω u(t, ω) = lim_{h→0} (u(t, ω + h 𝟙_{[t,∞)}) - u(t, ω))/h`. -/
def HasDupireSpaceDeriv (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) (d : ℝ) : Prop :=
  HasDerivAt (fun h ↦ u t (bumpPath t h ω)) d 0

/-- Value of Dupire's right-hand horizontal derivative `∂_t u(t, ω)`. -/
def dupireDt (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  derivWithin (fun h ↦ u (t + h) (stopPath t ω)) (Ici 0) 0

/-- Value of Dupire's vertical derivative `∂_ω u(t, ω)`. -/
def dupireDx (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  deriv (fun h ↦ u t (bumpPath t h ω)) 0

/-- **Dupire second vertical derivative** `∂_{ωω} u(t, ω)`. -/
def HasDupireSpaceDeriv2 (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) (d : ℝ) : Prop :=
  HasDerivAt (fun h ↦ dupireDx u t (bumpPath t h ω)) d 0

/-- Value of Dupire's second vertical derivative `∂_{ωω} u(t, ω)`. -/
def dupireDxx (u : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  deriv (fun h ↦ dupireDx u t (bumpPath t h ω)) 0

lemma HasDupireTimeDeriv.eq_dupireDt {u : ℝ → (ℝ → ℝ) → ℝ} {t d : ℝ} {ω : ℝ → ℝ}
    (h : HasDupireTimeDeriv u t ω d) : dupireDt u t ω = d :=
  h.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma HasDupireSpaceDeriv.eq_dupireDx {u : ℝ → (ℝ → ℝ) → ℝ} {t d : ℝ} {ω : ℝ → ℝ}
    (h : HasDupireSpaceDeriv u t ω d) : dupireDx u t ω = d := h.deriv

lemma HasDupireSpaceDeriv2.eq_dupireDxx {u : ℝ → (ℝ → ℝ) → ℝ} {t d : ℝ} {ω : ℝ → ℝ}
    (h : HasDupireSpaceDeriv2 u t ω d) : dupireDxx u t ω = d := h.deriv

lemma HasDupireTimeDeriv.unique {u : ℝ → (ℝ → ℝ) → ℝ} {t d₁ d₂ : ℝ} {ω : ℝ → ℝ}
    (h₁ : HasDupireTimeDeriv u t ω d₁) (h₂ : HasDupireTimeDeriv u t ω d₂) : d₁ = d₂ :=
  (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h₂.derivWithin (uniqueDiffWithinAt_Ici 0))

lemma HasDupireSpaceDeriv.unique {u : ℝ → (ℝ → ℝ) → ℝ} {t d₁ d₂ : ℝ} {ω : ℝ → ℝ}
    (h₁ : HasDupireSpaceDeriv u t ω d₁) (h₂ : HasDupireSpaceDeriv u t ω d₂) : d₁ = d₂ :=
  HasDerivAt.unique h₁ h₂

lemma HasDupireSpaceDeriv2.unique {u : ℝ → (ℝ → ℝ) → ℝ} {t d₁ d₂ : ℝ} {ω : ℝ → ℝ}
    (h₁ : HasDupireSpaceDeriv2 u t ω d₁) (h₂ : HasDupireSpaceDeriv2 u t ω d₂) : d₁ = d₂ :=
  HasDerivAt.unique h₁ h₂

-- Algebraic calculus rules (time derivative)
lemma hasDupireTimeDeriv_const (c t : ℝ) (ω : ℝ → ℝ) :
    HasDupireTimeDeriv (fun _ _ ↦ c) t ω 0 := hasDerivWithinAt_const 0 (Ici 0) c

lemma HasDupireTimeDeriv.add {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireTimeDeriv u t ω du) (hv : HasDupireTimeDeriv v t ω dv) :
    HasDupireTimeDeriv (fun r ζ ↦ u r ζ + v r ζ) t ω (du + dv) := HasDerivWithinAt.add hu hv

lemma HasDupireTimeDeriv.sub {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireTimeDeriv u t ω du) (hv : HasDupireTimeDeriv v t ω dv) :
    HasDupireTimeDeriv (fun r ζ ↦ u r ζ - v r ζ) t ω (du - dv) := HasDerivWithinAt.sub hu hv

lemma HasDupireTimeDeriv.const_mul (c : ℝ) {u : ℝ → (ℝ → ℝ) → ℝ} {t du : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireTimeDeriv u t ω du) :
    HasDupireTimeDeriv (fun r ζ ↦ c * u r ζ) t ω (c * du) := HasDerivWithinAt.const_mul c hu

lemma HasDupireTimeDeriv.mul {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireTimeDeriv u t ω du) (hv : HasDupireTimeDeriv v t ω dv) :
    HasDupireTimeDeriv (fun r ζ ↦ u r ζ * v r ζ) t ω
      (du * v t (stopPath t ω) + u t (stopPath t ω) * dv) := by
  exact (HasDerivWithinAt.mul hu hv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) (by simp) |>.congr_deriv (by simp)

lemma HasDupireTimeDeriv.comp {g : ℝ → ℝ} {u : ℝ → (ℝ → ℝ) → ℝ} {t du dg : ℝ} {ω : ℝ → ℝ}
    (hg : HasDerivAt g dg (u t (stopPath t ω))) (hu : HasDupireTimeDeriv u t ω du) :
    HasDupireTimeDeriv (fun r ζ ↦ g (u r ζ)) t ω (dg * du) :=
  HasDerivAt.comp_hasDerivWithinAt 0 (by simpa using hg) hu

-- Algebraic calculus rules (space derivative)
lemma hasDupireSpaceDeriv_const (c t : ℝ) (ω : ℝ → ℝ) :
    HasDupireSpaceDeriv (fun _ _ ↦ c) t ω 0 := hasDerivAt_const 0 c

lemma HasDupireSpaceDeriv.add {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireSpaceDeriv u t ω du) (hv : HasDupireSpaceDeriv v t ω dv) :
    HasDupireSpaceDeriv (fun r ζ ↦ u r ζ + v r ζ) t ω (du + dv) := HasDerivAt.add hu hv

lemma HasDupireSpaceDeriv.sub {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireSpaceDeriv u t ω du) (hv : HasDupireSpaceDeriv v t ω dv) :
    HasDupireSpaceDeriv (fun r ζ ↦ u r ζ - v r ζ) t ω (du - dv) := HasDerivAt.sub hu hv

lemma HasDupireSpaceDeriv.const_mul (c : ℝ) {u : ℝ → (ℝ → ℝ) → ℝ} {t du : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireSpaceDeriv u t ω du) :
    HasDupireSpaceDeriv (fun r ζ ↦ c * u r ζ) t ω (c * du) := HasDerivAt.const_mul c hu

lemma HasDupireSpaceDeriv.mul {u v : ℝ → (ℝ → ℝ) → ℝ} {t du dv : ℝ} {ω : ℝ → ℝ}
    (hu : HasDupireSpaceDeriv u t ω du) (hv : HasDupireSpaceDeriv v t ω dv) :
    HasDupireSpaceDeriv (fun r ζ ↦ u r ζ * v r ζ) t ω (du * v t ω + u t ω * dv) := by
  exact (HasDerivAt.mul hu hv).congr_deriv (by simp [bumpPath_zero])

lemma HasDupireSpaceDeriv.comp {g : ℝ → ℝ} {u : ℝ → (ℝ → ℝ) → ℝ} {t du dg : ℝ} {ω : ℝ → ℝ}
    (hg : HasDerivAt g dg (u t ω)) (hu : HasDupireSpaceDeriv u t ω du) :
    HasDupireSpaceDeriv (fun r ζ ↦ g (u r ζ)) t ω (dg * du) :=
  HasDerivAt.comp 0 (by simpa [bumpPath_zero] using hg) hu

/-- **Markovian specialization**: for `u(t, ω) = g(t, ω t)`, Dupire's horizontal, vertical, and
second vertical derivatives coincide identically with `∂_t g`, `∂_x g`, and `∂_{xx} g`. -/
theorem dupire_markovian {g g_t g_x g_xx : ℝ → ℝ → ℝ} (t : ℝ) (ω : ℝ → ℝ)
    (ht : HasDerivAt (fun r ↦ g r (ω t)) (g_t t (ω t)) t)
    (hx : ∀ x, HasDerivAt (fun y ↦ g t y) (g_x t x) x)
    (hxx : HasDerivAt (fun y ↦ g_x t y) (g_xx t (ω t)) (ω t)) :
    HasDupireTimeDeriv (fun r ζ ↦ g r (ζ r)) t ω (g_t t (ω t)) ∧
      HasDupireSpaceDeriv (fun r ζ ↦ g r (ζ r)) t ω (g_x t (ω t)) ∧
      HasDupireSpaceDeriv2 (fun r ζ ↦ g r (ζ r)) t ω (g_xx t (ω t)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold HasDupireTimeDeriv
    have ht0 : HasDerivAt (fun r ↦ g r (ω t)) (g_t t (ω t)) (t + 0) := by simpa using ht
    have hderiv : HasDerivAt (fun h ↦ g (t + h) (ω t)) (g_t t (ω t)) 0 := by
      have h := ht0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
      exact h.congr_deriv (mul_one _)
    exact hderiv.hasDerivWithinAt.congr
      (fun h hh ↦ by
        dsimp only; rw [stopPath_of_ge ω (by linarith [show 0 ≤ h from hh])])
      (by dsimp only; rw [add_zero, stopPath_of_ge ω le_rfl])
  · unfold HasDupireSpaceDeriv
    have hx0 : HasDerivAt (fun y ↦ g t y) (g_x t (ω t)) (ω t + 0) := by simpa using hx (ω t)
    have h := (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def]; rw [bumpPath_of_ge _ ω le_rfl])
  · unfold HasDupireSpaceDeriv2
    have hdx_eq (h : ℝ) : dupireDx (fun r ζ ↦ g r (ζ r)) t (bumpPath t h ω) =
        g_x t (ω t + h) := by
      have hd : HasDupireSpaceDeriv (fun r ζ ↦ g r (ζ r)) t (bumpPath t h ω)
          (g_x t (ω t + h)) := by
        unfold HasDupireSpaceDeriv
        have hx0 : HasDerivAt (fun y ↦ g t y) (g_x t (ω t + h)) (ω t + h + 0) := by
          simpa using hx (ω t + h)
        have h1 := (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t + h))).congr_deriv
          (mul_one _)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_def]; rw [bumpPath_add, bumpPath_of_ge _ ω le_rfl,
            add_assoc])
      exact hd.eq_dupireDx
    simp_rw [hdx_eq]
    have hxx0 : HasDerivAt (fun y ↦ g_x t y) (g_xx t (ω t)) (ω t + 0) := by simpa using hxx
    exact (hxx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)

/-- **Running-integral Dupire derivatives** (genuine non-Markovian functional!):
for `I(t, ω) = ∫₀ᵗ ω(s) ds` and continuous `ω`,
- `∂_t I(t, ω) = ω(t)` (horizontal derivative captures the integrand at the current time!),
- `∂_ω I(t, ω) = 0` (vertical jump at `t` modifies `ω` only on a null set!),
- `∂_{ωω} I(t, ω) = 0`. -/
theorem dupire_runningIntegral {t : ℝ} (ht0 : 0 ≤ t) {ω : ℝ → ℝ} (hω : Continuous ω) :
    HasDupireTimeDeriv (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω (ω t) ∧
      HasDupireSpaceDeriv (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω 0 ∧
      HasDupireSpaceDeriv2 (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω 0 := by
  have hsc : Continuous (stopPath t ω) := stopPath_continuous hω
  have hint_inv (ζ : ℝ → ℝ) (h : ℝ) :
      (∫ s in (0 : ℝ)..t, bumpPath t h ζ s) = ∫ s in (0 : ℝ)..t, ζ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t))] with s hs hmem
    rw [uIoc_of_le ht0] at hmem
    exact bumpPath_of_lt h ζ (lt_of_le_of_ne hmem.2 hs)
  refine ⟨?_, ?_, ?_⟩
  · unfold HasDupireTimeDeriv
    have hftc : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, stopPath t ω s) (ω t) (t + 0) := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hsc.intervalIntegrable (μ := volume) 0 t)
        (hsc.stronglyMeasurableAtFilter volume (𝓝 t)) hsc.continuousAt
      simpa [stopPath] using h
    have hcomp := hftc.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
    exact (hcomp.congr_deriv (mul_one _)).hasDerivWithinAt
  · unfold HasDupireSpaceDeriv
    have heq : (fun h : ℝ ↦ ∫ s in (0 : ℝ)..t, bumpPath t h ω s) =
        fun _ ↦ ∫ s in (0 : ℝ)..t, ω s := by
      ext h; exact hint_inv ω h
    rw [heq]; exact hasDerivAt_const 0 _
  · unfold HasDupireSpaceDeriv2
    have hzero : ∀ ζ : ℝ → ℝ,
        dupireDx (fun r ξ ↦ ∫ s in (0 : ℝ)..r, ξ s) t ζ = 0 := fun ζ ↦ by
      unfold dupireDx; simp_rw [hint_inv ζ]; simp
    simp_rw [hzero]; exact hasDerivAt_const 0 0

/-- **Cylindrical smooth path-dependent functional**:
`cylFun g ts t ω = g(t, (ω (ts i))_i, ω t)` depending on finitely many past times `ts : Fin k → ℝ`
as well as the current time `t` and current state `ω t`. -/
def cylFun {k : ℕ} (g : ℝ → (Fin k → ℝ) → ℝ → ℝ) (ts : Fin k → ℝ) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  g t (fun i ↦ ω (ts i)) (ω t)

lemma isNonAnticipative_cylFun {k : ℕ} {T : ℝ} (g : ℝ → (Fin k → ℝ) → ℝ → ℝ)
    (ts : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ts i) (ht_le : ∀ t ∈ Icc 0 T, ∀ i, ts i ≤ t) :
    IsNonAnticipative T (cylFun g ts) :=
  fun t ht ω ω' h ↦ by
    unfold cylFun
    congr 1
    · ext i; exact h (ts i) ⟨h0 i, ht_le t ht i⟩
    · exact h t ⟨ht.1, le_rfl⟩

/-- **Dupire derivatives of a cylindrical smooth functional** `F(t, ω) = g(t, (ω (ts i))_i, ω t)`
whenever all past sample times satisfy `ts i < t` (so vertical jumps at `t` leave `ω (ts i)`
unchanged!):
- `∂_ω F(t, ω) = ∂_x g(t, (ω (ts i))_i, ω t)`,
- `∂_{ωω} F(t, ω) = ∂_{xx} g(t, (ω (ts i))_i, ω t)`. -/
theorem dupire_cylFun_vertical {k : ℕ} {g g_x g_xx : ℝ → (Fin k → ℝ) → ℝ → ℝ}
    {ts : Fin k → ℝ} {t : ℝ} (ω : ℝ → ℝ) (hts : ∀ i, ts i < t)
    (hx : ∀ x, HasDerivAt (fun y ↦ g t (fun i ↦ ω (ts i)) y)
      (g_x t (fun i ↦ ω (ts i)) x) x)
    (hxx : HasDerivAt (fun y ↦ g_x t (fun i ↦ ω (ts i)) y)
      (g_xx t (fun i ↦ ω (ts i)) (ω t)) (ω t)) :
    HasDupireSpaceDeriv (cylFun g ts) t ω (g_x t (fun i ↦ ω (ts i)) (ω t)) ∧
      HasDupireSpaceDeriv2 (cylFun g ts) t ω (g_xx t (fun i ↦ ω (ts i)) (ω t)) := by
  have hpast (h : ℝ) : (fun i ↦ bumpPath t h ω (ts i)) = fun i ↦ ω (ts i) := by
    ext i; exact bumpPath_of_lt h ω (hts i)
  refine ⟨?_, ?_⟩
  · unfold HasDupireSpaceDeriv cylFun
    simp_rw [hpast, bumpPath_of_ge _ ω le_rfl]
    have hx0 : HasDerivAt (fun y ↦ g t (fun i ↦ ω (ts i)) y)
        (g_x t (fun i ↦ ω (ts i)) (ω t)) (ω t + 0) := by simpa using hx (ω t)
    exact (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)
  · unfold HasDupireSpaceDeriv2
    have hdx_eq (h : ℝ) : dupireDx (cylFun g ts) t (bumpPath t h ω) =
        g_x t (fun i ↦ ω (ts i)) (ω t + h) := by
      have hd : HasDupireSpaceDeriv (cylFun g ts) t (bumpPath t h ω)
          (g_x t (fun i ↦ ω (ts i)) (ω t + h)) := by
        unfold HasDupireSpaceDeriv cylFun
        simp_rw [bumpPath_add, hpast, bumpPath_of_ge _ ω le_rfl]
        have hx0 : HasDerivAt (fun y ↦ g t (fun i ↦ ω (ts i)) y)
            (g_x t (fun i ↦ ω (ts i)) (ω t + h)) (ω t + h + 0) := by simpa using hx (ω t + h)
        have h1 := (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t + h))).congr_deriv
          (mul_one _)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_def]; rw [add_assoc])
      exact hd.eq_dupireDx
    simp_rw [hdx_eq]
    have hxx0 : HasDerivAt (fun y ↦ g_x t (fun i ↦ ω (ts i)) y)
        (g_xx t (fun i ↦ ω (ts i)) (ω t)) (ω t + 0) := by simpa using hxx
    exact (hxx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)

/-- **Exact Functional FTC / Dupire Change-of-Variables for Cylindrical Functionals**
along any `C¹` path `ω` on `[a, b]` with all past sample times `ts i < a`:
`F(b, ω) - F(a, ω) = ∫_a^b (∂_t g(s, (ω(ts i))_i, ω s) + ∂_ω F(s, ω) * ω' s) ds`! -/
theorem functional_ftc_cylindrical {k : ℕ}
    {g g_t g_x : ℝ → (Fin k → ℝ) → ℝ → ℝ} {ts : Fin k → ℝ}
    {a b : ℝ} (hab : a ≤ b) {ω ω' : ℝ → ℝ}
    (hts : ∀ i, ts i < a)
    (hω : ∀ s ∈ Icc a b, HasDerivAt ω (ω' s) s)
    (hgt : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ g r (fun i ↦ ω (ts i)) (ω s))
      (g_t s (fun i ↦ ω (ts i)) (ω s)) s)
    (hgx : ∀ s ∈ Icc a b, ∀ x, HasDerivAt (fun y ↦ g s (fun i ↦ ω (ts i)) y)
      (g_x s (fun i ↦ ω (ts i)) x) x)
    (hd_joint : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ g r (fun i ↦ ω (ts i)) (ω r))
      (g_t s (fun i ↦ ω (ts i)) (ω s) + g_x s (fun i ↦ ω (ts i)) (ω s) * ω' s) s)
    (hcont : ContinuousOn (fun s ↦ g_t s (fun i ↦ ω (ts i)) (ω s) +
      dupireDx (cylFun g ts) s ω * ω' s) (Icc a b)) :
    cylFun g ts b ω - cylFun g ts a ω =
      ∫ s in a..b, (g_t s (fun i ↦ ω (ts i)) (ω s) + dupireDx (cylFun g ts) s ω * ω' s) := by
  have _ := hω; have _ := hgt
  have hdx_eq : ∀ s ∈ Icc a b, dupireDx (cylFun g ts) s ω = g_x s (fun i ↦ ω (ts i)) (ω s) :=
    fun s hs ↦ by
      have hts_s : ∀ i, ts i < s := fun i ↦ lt_of_lt_of_le (hts i) hs.1
      have hpast (h : ℝ) : (fun i ↦ bumpPath s h ω (ts i)) = fun i ↦ ω (ts i) := by
        ext i; exact bumpPath_of_lt h ω (hts_s i)
      have hd : HasDupireSpaceDeriv (cylFun g ts) s ω (g_x s (fun i ↦ ω (ts i)) (ω s)) := by
        unfold HasDupireSpaceDeriv cylFun
        simp_rw [hpast, bumpPath_of_ge _ ω le_rfl]
        have hx0 : HasDerivAt (fun y ↦ g s (fun i ↦ ω (ts i)) y)
            (g_x s (fun i ↦ ω (ts i)) (ω s)) (ω s + 0) := by simpa using hgx s hs (ω s)
        exact (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω s))).congr_deriv (mul_one _)
      exact hd.eq_dupireDx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ cylFun g ts s ω)
    (f' := fun s ↦ g_t s (fun i ↦ ω (ts i)) (ω s) + dupireDx (cylFun g ts) s ω * ω' s)
    (fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      have h := hd_joint s hs
      rw [← hdx_eq s hs] at h
      exact h)
    (hcont.intervalIntegrable_of_Icc (μ := volume) hab)
  exact hftc.symm

/-- **Mixed running-integral path-dependent functional**:
`runIntFun g t ω = g(t, ∫₀ᵗ ω(s) ds, ω t)`. -/
def runIntFun (g : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  g t (∫ s in (0 : ℝ)..t, ω s) (ω t)

lemma isNonAnticipative_runIntFun {T : ℝ} (g : ℝ → ℝ → ℝ → ℝ) :
    IsNonAnticipative T (runIntFun g) :=
  fun t ht ω ω' h ↦ by
    unfold runIntFun
    have hI := isNonAnticipative_runningIntegral T t ht ω ω' h
    dsimp only at hI; rw [hI, h t ⟨ht.1, le_rfl⟩]

/-- **Exact Dupire horizontal and vertical derivatives of `runIntFun g`**
`F(t, ω) = g(t, ∫₀ᵗ ω(s) ds, ω t)` (genuine non-Markovian functional!):
- `∂_ω F(t, ω) = g_x(t, ∫₀ᵗ ω, ω t)` (vertical jump doesn't change the integral!),
- `∂_{ωω} F(t, ω) = g_{xx}(t, ∫₀ᵗ ω, ω t)`. -/
theorem dupire_runIntFun_vertical {g g_x g_xx : ℝ → ℝ → ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ω : ℝ → ℝ)
    (hx : ∀ x, HasDerivAt (fun z ↦ g t (∫ s in (0 : ℝ)..t, ω s) z)
      (g_x t (∫ s in (0 : ℝ)..t, ω s) x) x)
    (hxx : HasDerivAt (fun z ↦ g_x t (∫ s in (0 : ℝ)..t, ω s) z)
      (g_xx t (∫ s in (0 : ℝ)..t, ω s) (ω t)) (ω t)) :
    HasDupireSpaceDeriv (runIntFun g) t ω (g_x t (∫ s in (0 : ℝ)..t, ω s) (ω t)) ∧
      HasDupireSpaceDeriv2 (runIntFun g) t ω (g_xx t (∫ s in (0 : ℝ)..t, ω s) (ω t)) := by
  have hint_inv (ζ : ℝ → ℝ) (h : ℝ) :
      (∫ s in (0 : ℝ)..t, bumpPath t h ζ s) = ∫ s in (0 : ℝ)..t, ζ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t))] with s hs hmem
    rw [uIoc_of_le ht0] at hmem
    exact bumpPath_of_lt h ζ (lt_of_le_of_ne hmem.2 hs)
  refine ⟨?_, ?_⟩
  · unfold HasDupireSpaceDeriv runIntFun
    simp_rw [hint_inv, bumpPath_of_ge _ ω le_rfl]
    have hx0 : HasDerivAt (fun z ↦ g t (∫ s in (0 : ℝ)..t, ω s) z)
        (g_x t (∫ s in (0 : ℝ)..t, ω s) (ω t)) (ω t + 0) := by simpa using hx (ω t)
    exact (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)
  · unfold HasDupireSpaceDeriv2
    have hdx_eq (h : ℝ) : dupireDx (runIntFun g) t (bumpPath t h ω) =
        g_x t (∫ s in (0 : ℝ)..t, ω s) (ω t + h) := by
      have hd : HasDupireSpaceDeriv (runIntFun g) t (bumpPath t h ω)
          (g_x t (∫ s in (0 : ℝ)..t, ω s) (ω t + h)) := by
        unfold HasDupireSpaceDeriv runIntFun
        simp_rw [bumpPath_add, hint_inv, bumpPath_of_ge _ ω le_rfl]
        have hx0 : HasDerivAt (fun z ↦ g t (∫ s in (0 : ℝ)..t, ω s) z)
            (g_x t (∫ s in (0 : ℝ)..t, ω s) (ω t + h)) (ω t + h + 0) := by
          simpa using hx (ω t + h)
        have h1 := (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t + h))).congr_deriv
          (mul_one _)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_def]; rw [add_assoc])
      exact hd.eq_dupireDx
    simp_rw [hdx_eq]
    have hxx0 : HasDerivAt (fun z ↦ g_x t (∫ s in (0 : ℝ)..t, ω s) z)
        (g_xx t (∫ s in (0 : ℝ)..t, ω s) (ω t)) (ω t + 0) := by simpa using hxx
    exact (hxx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω t))).congr_deriv (mul_one _)

/-- **Exact Functional FTC for Mixed Running-Integral Functionals**
`F(t, ω) = g(t, ∫₀ᵗ ω(s) ds, ω t)`:
`F(b, ω) - F(a, ω) = ∫_a^b (g_t + ω(s) g_y + ∂_ω F(s, ω) * ω' s) ds`. -/
theorem functional_ftc_runInt {g g_t g_y g_x : ℝ → ℝ → ℝ → ℝ}
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) {ω ω' : ℝ → ℝ}
    (hgx : ∀ s ∈ Icc a b, ∀ x, HasDerivAt (fun z ↦ g s (∫ r in (0 : ℝ)..s, ω r) z)
      (g_x s (∫ r in (0 : ℝ)..s, ω r) x) x)
    (hd_joint : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ runIntFun g r ω)
      (g_t s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        ω s * g_y s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        g_x s (∫ r in (0 : ℝ)..s, ω r) (ω s) * ω' s) s)
    (hcont : ContinuousOn (fun s ↦
      g_t s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        ω s * g_y s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        dupireDx (runIntFun g) s ω * ω' s) (Icc a b)) :
    runIntFun g b ω - runIntFun g a ω =
      ∫ s in a..b, (g_t s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        ω s * g_y s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
        dupireDx (runIntFun g) s ω * ω' s) := by
  have hdx_eq : ∀ s ∈ Icc a b,
      dupireDx (runIntFun g) s ω = g_x s (∫ r in (0 : ℝ)..s, ω r) (ω s) := fun s hs ↦ by
    have hint_inv (h : ℝ) : (∫ r in (0 : ℝ)..s, bumpPath s h ω r) = ∫ r in (0 : ℝ)..s, ω r := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := s))] with r hr hmem
      rw [uIoc_of_le (ha0.trans hs.1)] at hmem
      exact bumpPath_of_lt h ω (lt_of_le_of_ne hmem.2 hr)
    have hd : HasDupireSpaceDeriv (runIntFun g) s ω (g_x s (∫ r in (0 : ℝ)..s, ω r) (ω s)) := by
      unfold HasDupireSpaceDeriv runIntFun
      simp_rw [hint_inv, bumpPath_of_ge _ ω le_rfl]
      have hx0 : HasDerivAt (fun z ↦ g s (∫ r in (0 : ℝ)..s, ω r) z)
          (g_x s (∫ r in (0 : ℝ)..s, ω r) (ω s)) (ω s + 0) := by simpa using hgx s hs (ω s)
      exact (hx0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (ω s))).congr_deriv (mul_one _)
    exact hd.eq_dupireDx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ runIntFun g s ω)
    (f' := fun s ↦ g_t s (∫ r in (0 : ℝ)..s, ω r) (ω s) +
      ω s * g_y s (∫ r in (0 : ℝ)..s, ω r) (ω s) + dupireDx (runIntFun g) s ω * ω' s)
    (fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      have h := hd_joint s hs
      rw [← hdx_eq s hs] at h
      exact h)
    (hcont.intervalIntegrable_of_Icc (μ := volume) hab)
  exact hftc.symm

end DupireCalculus

section PathDependentHJB

/-- Path-dependent Hamiltonian for a controlled process with drift `b`, volatility `σ`, and
running payoff `f`:
`H(t, ω, p, q) = sup_{u ∈ U} (b(t, ω, u) * p + (1/2) * σ(t, ω, u)² * q + f(t, ω, u))`
(supremization convention: HJB is `-∂_t V - H(t, ω, ∂_ω V, ∂_{ωω} V) = 0`). -/
def pdHam {U : Type*} (b σ f : ℝ → (ℝ → ℝ) → U → ℝ)
    (t : ℝ) (ω : ℝ → ℝ) (p q : ℝ) : ℝ :=
  ⨆ u : U, (b t ω u * p + (1 / 2 : ℝ) * σ t ω u ^ 2 * q + f t ω u)

/-- **Degenerate ellipticity** of `pdHam`: monotone nondecreasing in `q` (so `-H` is
monotone nonincreasing in `q`, matching Crandall–Ishii–Lions!). -/
theorem pdHam_mono_q {U : Type*} [Nonempty U] (b σ f : ℝ → (ℝ → ℝ) → U → ℝ)
    (t : ℝ) (ω : ℝ → ℝ) (p : ℝ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    (hb₂ : BddAbove (range fun u : U ↦
      b t ω u * p + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₂ + f t ω u)) :
    pdHam b σ f t ω p q₁ ≤ pdHam b σ f t ω p q₂ :=
  ciSup_le fun u ↦ (by
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1 / 2 : ℝ) * σ t ω u ^ 2)
    linarith : b t ω u * p + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₁ + f t ω u ≤
      b t ω u * p + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₂ + f t ω u).trans (le_ciSup hb₂ u)

/-- **Non-anticipativity** of `pdHam` whenever `b, σ, f` are non-anticipative for each control. -/
theorem isNonAnticipative_pdHam {U : Type*} {T : ℝ}
    {b σ f : ℝ → (ℝ → ℝ) → U → ℝ} (p q : ℝ)
    (hb : ∀ u, IsNonAnticipative T (fun t ω ↦ b t ω u))
    (hσ : ∀ u, IsNonAnticipative T (fun t ω ↦ σ t ω u))
    (hf : ∀ u, IsNonAnticipative T (fun t ω ↦ f t ω u)) :
    IsNonAnticipative T (fun t ω ↦ pdHam b σ f t ω p q) :=
  fun t ht ω ω' h ↦ by
    unfold pdHam
    refine congrArg iSup (funext fun u : U ↦ ?_)
    have h1 := hb u t ht ω ω' h
    have h2 := hσ u t ht ω ω' h
    have h3 := hf u t ht ω ω' h
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]

/-- **Convexity** of `pdHam` in `(p, q)` (supremum of affine functions!). -/
theorem pdHam_convex {U : Type*} [Nonempty U] (b σ f : ℝ → (ℝ → ℝ) → U → ℝ)
    (t : ℝ) (ω : ℝ → ℝ) (p₁ q₁ p₂ q₂ θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb₁ : BddAbove (range fun u : U ↦
      b t ω u * p₁ + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₁ + f t ω u))
    (hb₂ : BddAbove (range fun u : U ↦
      b t ω u * p₂ + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₂ + f t ω u)) :
    pdHam b σ f t ω (θ * p₁ + (1 - θ) * p₂) (θ * q₁ + (1 - θ) * q₂) ≤
      θ * pdHam b σ f t ω p₁ q₁ + (1 - θ) * pdHam b σ f t ω p₂ q₂ :=
  ciSup_le fun (u : U) ↦ by
    have haff : b t ω u * (θ * p₁ + (1 - θ) * p₂) +
          (1 / 2 : ℝ) * σ t ω u ^ 2 * (θ * q₁ + (1 - θ) * q₂) + f t ω u =
        θ * (b t ω u * p₁ + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₁ + f t ω u) +
        (1 - θ) * (b t ω u * p₂ + (1 / 2 : ℝ) * σ t ω u ^ 2 * q₂ + f t ω u) := by ring
    rw [haff]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_ciSup hb₁ u) hθ0)
      (mul_le_mul_of_nonneg_left (le_ciSup hb₂ u) (sub_nonneg.mpr hθ1))

/-- Abstract deterministic/path-dependent control system satisfying the flow/cocycle property. -/
structure PathControlSystem (T : ℝ) (U : Type*) where
  /-- Controlled state trajectory starting from `(t, ω)` under control path `u : ℝ → U`. -/
  flow : ℝ → (ℝ → ℝ) → (ℝ → U) → (ℝ → ℝ)
  /-- Running payoff `f(s, ω, u)`. -/
  runPayoff : ℝ → (ℝ → ℝ) → U → ℝ
  /-- Terminal payoff `g(ω)`. -/
  termPayoff : (ℝ → ℝ) → ℝ
  /-- Preserves history up to `t`: `flow t ω u s = ω s` for `s ≤ t`. -/
  flow_past : ∀ t ω u s, s ≤ t → flow t ω u s = ω s
  /-- Semigroup / cocycle property for `t ≤ τ ≤ T`. -/
  flow_cocycle : ∀ t τ ω u₁ u₂, 0 ≤ t → t ≤ τ → τ ≤ T →
    ∃ u : ℝ → U,
      (∀ s ∈ Icc t τ, u s = u₁ s) ∧
      (∀ s ∈ Ioc τ T, u s = u₂ s) ∧
      flow t ω u = flow τ (flow t ω u₁) u₂
  /-- Splitting: restricting a control `u` to `[t, τ]` and `[τ, T]` recovers `flow t ω u`. -/
  flow_split : ∀ t τ ω u, 0 ≤ t → t ≤ τ → τ ≤ T →
    flow τ (flow t ω u) u = flow t ω u
  /-- Uniform boundedness of running payoff and terminal payoff. -/
  payoff_bdd : ∃ Mf Mg : ℝ, 0 ≤ Mf ∧ 0 ≤ Mg ∧
    (∀ s ∈ Icc 0 T, ∀ ζ u, |runPayoff s ζ u| ≤ Mf) ∧
    (∀ ζ, |termPayoff ζ| ≤ Mg)
  /-- Running payoff integrability on `[t, T]` for every admissible control. -/
  runPayoff_int : ∀ t ∈ Icc 0 T, ∀ ω u,
    IntervalIntegrable (fun s ↦ runPayoff s (flow t ω u) (u s)) volume t T
  /-- Non-anticipativity of running payoff. -/
  runPayoff_na : ∀ u, IsNonAnticipative T (fun s ω ↦ runPayoff s ω u)

/-- Objective functional `J(t, ω, u) = ∫_t^T f(s, X^{t,ω,u}, u_s) ds + g(X^{t,ω,u})`. -/
def pdObjective {T : ℝ} {U : Type*} (S : PathControlSystem T U)
    (t : ℝ) (ω : ℝ → ℝ) (u : ℝ → U) : ℝ :=
  (∫ s in t..T, S.runPayoff s (S.flow t ω u) (u s)) + S.termPayoff (S.flow t ω u)

/-- Path-dependent value function `V(t, ω) = sup_u J(t, ω, u)`. -/
def pdValue {T : ℝ} {U : Type*} (S : PathControlSystem T U) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  ⨆ u : ℝ → U, pdObjective S t ω u

lemma pdObjective_bdd {T : ℝ} {U : Type*} (S : PathControlSystem T U)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : ℝ → ℝ) :
    BddAbove (range fun u : ℝ → U ↦ pdObjective S t ω u) := by
  obtain ⟨Mf, Mg, hMf, hMg, hf, hg⟩ := S.payoff_bdd
  refine ⟨(T - t) * Mf + Mg, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T) (C := Mf)
    (f := fun s ↦ S.runPayoff s (S.flow t ω u) (u s)) fun s hs ↦ by
      rw [uIoc_of_le ht.2] at hs
      rw [Real.norm_eq_abs]; exact hf s ⟨ht.1.trans hs.1.le, hs.2⟩ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
  have h2 := hg (S.flow t ω u)
  unfold pdObjective
  linarith [le_abs_self (∫ s in t..T, S.runPayoff s (S.flow t ω u) (u s)),
    le_abs_self (S.termPayoff (S.flow t ω u))]

lemma pdValue_le_bound {T : ℝ} {U : Type*} [Nonempty U] (S : PathControlSystem T U)
    {Mf Mg : ℝ} (hf : ∀ s ∈ Icc 0 T, ∀ ζ u, |S.runPayoff s ζ u| ≤ Mf)
    (hg : ∀ ζ, |S.termPayoff ζ| ≤ Mg) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : ℝ → ℝ) :
    pdValue S t ω ≤ (T - t) * Mf + Mg :=
  ciSup_le fun (u : ℝ → U) ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T) (C := Mf)
      (f := fun s ↦ S.runPayoff s (S.flow t ω u) (u s)) fun s hs ↦ by
        rw [uIoc_of_le ht.2] at hs
        rw [Real.norm_eq_abs]; exact hf s ⟨ht.1.trans hs.1.le, hs.2⟩ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
    have h2 := hg (S.flow t ω u)
    unfold pdObjective
    linarith [le_abs_self (∫ s in t..T, S.runPayoff s (S.flow t ω u) (u s)),
      le_abs_self (S.termPayoff (S.flow t ω u))]

/-- **Terminal condition**: `V(T, ω) = g(ω)` (when `g` depends only on `ω|_{[0,T]}`). -/
theorem pdValue_terminal {T : ℝ} {U : Type*} [Nonempty U] (S : PathControlSystem T U)
    (hg : ∀ ω ω', (∀ s ∈ Icc 0 T, ω s = ω' s) → S.termPayoff ω = S.termPayoff ω')
    (ω : ℝ → ℝ) (hω : ∀ u : ℝ → U, ∀ s ∈ Icc 0 T, S.flow T ω u s = ω s) :
    pdValue S T ω = S.termPayoff ω := by
  have heq (u : ℝ → U) : pdObjective S T ω u = S.termPayoff ω := by
    unfold pdObjective
    rw [intervalIntegral.integral_same, zero_add, hg _ _ (hω u)]
  unfold pdValue; simp_rw [heq, ciSup_const]

/-- **Path-Dependent Dynamic Programming Principle (DPP)**:
for every `0 ≤ t ≤ τ ≤ T` and every path `ω`,
`V(t, ω) = sup_u (∫_t^τ f(s, X^{t,ω,u}, u_s) ds + V(τ, X^{t,ω,u}))`!
Adapted from [dupire2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite dupire2009 "Functional Itô calculus, dynamic programming" (relation := adapted)]
theorem pd_dpp {T : ℝ} {U : Type*} [Nonempty U] (S : PathControlSystem T U)
    {t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ T) (ω : ℝ → ℝ) :
    pdValue S t ω =
      ⨆ u : ℝ → U,
        ((∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) + pdValue S τ (S.flow t ω u)) := by
  have htT : t ∈ Icc 0 T := ⟨ht0, htτ.trans hτT⟩
  have hτ_mem : τ ∈ Icc 0 T := ⟨ht0.trans htτ, hτT⟩
  have hsplit (u : ℝ → U) :
      ∫ s in t..T, S.runPayoff s (S.flow t ω u) (u s) =
        (∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) +
        ∫ s in τ..T, S.runPayoff s (S.flow t ω u) (u s) := by
    have hi := S.runPayoff_int t htT ω u
    have h1 := hi.mono_set (by rw [uIcc_of_le htτ, uIcc_of_le (htτ.trans hτT)]
                               exact Icc_subset_Icc_right hτT)
    have h2 := hi.mono_set (by rw [uIcc_of_le hτT, uIcc_of_le (htτ.trans hτT)]
                               exact Icc_subset_Icc_left htτ)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have h_le : pdValue S t ω ≤
      ⨆ u : ℝ → U,
        ((∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) + pdValue S τ (S.flow t ω u)) := by
    obtain ⟨Mf, Mg, hMf, hMg, hf, hg⟩ := S.payoff_bdd
    have hbdd_R : BddAbove (range fun u : ℝ → U ↦
        (∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) + pdValue S τ (S.flow t ω u)) := by
      refine ⟨(T - t) * Mf + Mg, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := τ) (C := Mf)
        (f := fun s ↦ S.runPayoff s (S.flow t ω u) (u s)) fun s hs ↦ by
          rw [uIoc_of_le htτ] at hs
          rw [Real.norm_eq_abs]; exact hf s ⟨ht0.trans hs.1.le, hs.2.trans hτT⟩ _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htτ)] at h1
      have h2 := pdValue_le_bound S hf hg hτ_mem (S.flow t ω u)
      linarith [le_abs_self (∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s))]
    refine ciSup_le fun u ↦ ?_
    have hflow := S.flow_split t τ ω u ht0 htτ hτT
    have hobj : pdObjective S t ω u =
        (∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) +
        pdObjective S τ (S.flow t ω u) u := by
      unfold pdObjective; rw [hsplit u, hflow]; ring
    rw [hobj]
    exact (add_le_add le_rfl (le_ciSup (pdObjective_bdd S hτ_mem (S.flow t ω u)) u)).trans
      (le_ciSup hbdd_R u)
  have h_ge : (⨆ u : ℝ → U,
        ((∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s)) + pdValue S τ (S.flow t ω u))) ≤
      pdValue S t ω := by
    refine ciSup_le fun u₁ ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_sup : pdValue S τ (S.flow t ω u₁) - ε <
        ⨆ u₂ : ℝ → U, pdObjective S τ (S.flow t ω u₁) u₂ := by
      unfold pdValue; linarith
    obtain ⟨u₂, hu₂⟩ := exists_lt_of_lt_ciSup hlt_sup
    obtain ⟨u, hu1, hu2, hflow⟩ := S.flow_cocycle t τ ω u₁ u₂ ht0 htτ hτT
    have hi1 : ∫ s in t..τ, S.runPayoff s (S.flow t ω u) (u s) =
        ∫ s in t..τ, S.runPayoff s (S.flow t ω u₁) (u₁ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htτ] at hs
        rw [hu1 s hs]
        exact S.runPayoff_na (u₁ s) s ⟨ht0.trans hs.1, hs.2.trans hτT⟩
          (S.flow t ω u) (S.flow t ω u₁) fun r hr ↦ by
            rw [hflow, S.flow_past τ (S.flow t ω u₁) u₂ r (hr.2.trans hs.2)]
    have hi2 : ∫ s in τ..T, S.runPayoff s (S.flow t ω u) (u s) =
        ∫ s in τ..T, S.runPayoff s (S.flow τ (S.flow t ω u₁) u₂) (u₂ s) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := τ))] with s hs hmem
        rw [uIoc_of_le hτT] at hmem
        rw [hu2 s hmem, hflow])
    have hobj : pdObjective S t ω u =
        (∫ s in t..τ, S.runPayoff s (S.flow t ω u₁) (u₁ s)) +
        pdObjective S τ (S.flow t ω u₁) u₂ := by
      unfold pdObjective; rw [hsplit u, hi1, hi2, hflow]; ring
    have hle := le_ciSup (pdObjective_bdd S htT ω) u
    change pdObjective S t ω u ≤ pdValue S t ω at hle
    linarith [hu₂, hle, hobj]
  exact le_antisymm h_le h_ge

/-- **Path-dependent `L^∞` stability** under bounded running/terminal payoff perturbations. -/
theorem pd_value_abs_sub_le {T : ℝ} {U : Type*} [Nonempty U]
    (S₁ S₂ : PathControlSystem T U) (hflow : S₁.flow = S₂.flow)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : ℝ → ℝ) {Δf Δg : ℝ}
    (hf : ∀ s ∈ Icc t T, ∀ ζ u, |S₁.runPayoff s ζ u - S₂.runPayoff s ζ u| ≤ Δf)
    (hg : ∀ ζ, |S₁.termPayoff ζ - S₂.termPayoff ζ| ≤ Δg) :
    |pdValue S₁ t ω - pdValue S₂ t ω| ≤ (T - t) * Δf + Δg := by
  have hobj_diff (u : ℝ → U) :
      |pdObjective S₁ t ω u - pdObjective S₂ t ω u| ≤ (T - t) * Δf + Δg := by
    unfold pdObjective; rw [hflow]
    have h1 : |(∫ s in t..T, S₁.runPayoff s (S₂.flow t ω u) (u s)) -
        ∫ s in t..T, S₂.runPayoff s (S₂.flow t ω u) (u s)| ≤ (T - t) * Δf := by
      rw [← intervalIntegral.integral_sub (hflow ▸ S₁.runPayoff_int t ht ω u)
        (S₂.runPayoff_int t ht ω u)]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T) (C := Δf)
        (f := fun s ↦ S₁.runPayoff s (S₂.flow t ω u) (u s) -
          S₂.runPayoff s (S₂.flow t ω u) (u s))
        fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs
          rw [Real.norm_eq_abs]; exact hf s ⟨hs.1.le, hs.2⟩ _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), mul_comm] at h
      linarith
    have h2 := hg (S₂.flow t ω u)
    have htri := abs_add_le
      ((∫ s in t..T, S₁.runPayoff s (S₂.flow t ω u) (u s)) -
        ∫ s in t..T, S₂.runPayoff s (S₂.flow t ω u) (u s))
      (S₁.termPayoff (S₂.flow t ω u) - S₂.termPayoff (S₂.flow t ω u))
    have heq : ((∫ s in t..T, S₁.runPayoff s (S₂.flow t ω u) (u s)) +
          S₁.termPayoff (S₂.flow t ω u)) -
        ((∫ s in t..T, S₂.runPayoff s (S₂.flow t ω u) (u s)) +
          S₂.termPayoff (S₂.flow t ω u)) =
      ((∫ s in t..T, S₁.runPayoff s (S₂.flow t ω u) (u s)) -
        ∫ s in t..T, S₂.runPayoff s (S₂.flow t ω u) (u s)) +
      (S₁.termPayoff (S₂.flow t ω u) - S₂.termPayoff (S₂.flow t ω u)) := by ring
    rw [heq]; linarith [h1, h2, htri]
  have h12 : pdValue S₁ t ω - pdValue S₂ t ω ≤ (T - t) * Δf + Δg := by
    have h : pdValue S₁ t ω ≤ pdValue S₂ t ω + ((T - t) * Δf + Δg) :=
      ciSup_le fun u : ℝ → U ↦ by
        have hd := (abs_le.mp (hobj_diff u)).2
        have hl : pdObjective S₂ t ω u ≤ pdValue S₂ t ω :=
          le_ciSup (pdObjective_bdd S₂ ht ω) u
        linarith
    linarith
  have h21 : pdValue S₂ t ω - pdValue S₁ t ω ≤ (T - t) * Δf + Δg := by
    have h : pdValue S₂ t ω ≤ pdValue S₁ t ω + ((T - t) * Δf + Δg) :=
      ciSup_le fun u : ℝ → U ↦ by
        have hd := (abs_le.mp (hobj_diff u)).1
        have hl : pdObjective S₁ t ω u ≤ pdValue S₁ t ω :=
          le_ciSup (pdObjective_bdd S₁ ht ω) u
        linarith
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

/-- **Smooth Dupire `C^{1,2}` test functional** on `[0, T] × (ℝ → ℝ)`. -/
structure IsDupireC12 (T : ℝ) (φ : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  /-- Causal / non-anticipative. -/
  nonAntic : IsNonAnticipative T φ
  /-- Horizontal derivative exists everywhere on `[0, T)`. -/
  hasDt : ∀ t ∈ Ico 0 T, ∀ ω, HasDupireTimeDeriv φ t ω (dupireDt φ t ω)
  /-- Vertical derivative exists everywhere on `[0, T)`. -/
  hasDx : ∀ t ∈ Ico 0 T, ∀ ω, HasDupireSpaceDeriv φ t ω (dupireDx φ t ω)
  /-- Second vertical derivative exists everywhere on `[0, T)`. -/
  hasDxx : ∀ t ∈ Ico 0 T, ∀ ω, HasDupireSpaceDeriv2 φ t ω (dupireDxx φ t ω)

/-- **Path-dependent viscosity subsolution** (Dupire / EKTZ 2014) of
`-∂_t u(t, ω) - H(t, ω, ∂_ω u(t, ω), ∂_{ωω} u(t, ω)) = 0` on `[0, T) × Λ_T`:
whenever a smooth Dupire `C^{1,2}` test functional `φ` touches `u` from above at `(t, ω)` in a
stopped-path neighborhood `pathDist t ω s ω' < δ` (`s ∈ [t, T)`), we have
`-∂_t φ(t, ω) - H(t, ω, ∂_ω φ(t, ω), ∂_{ωω} φ(t, ω)) ≤ 0`. -/
def IsPDViscSub (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Ico 0 T, ∀ ω φ, IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω', pathDist t ω s ω' < δ → u s ω' ≤ φ s ω') →
    -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤ 0

/-- **Path-dependent viscosity supersolution** of `-∂_t u - H(t, ω, ∂_ω u, ∂_{ωω} u) = 0`. -/
def IsPDViscSuper (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Ico 0 T, ∀ ω φ, IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω', pathDist t ω s ω' < δ → φ s ω' ≤ u s ω') →
    0 ≤ -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω)

/-- **Path-dependent viscosity solution** = both viscosity subsolution and supersolution. -/
def IsPDViscSol (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsPDViscSub T H u ∧ IsPDViscSuper T H u

/-- **Path-Dependent Classical Verification Theorem**:
if `φ` satisfies the functional Dynkin/FTC identity along every admissible control flow `u`
with super-solution HJB inequality `-∂_t φ - H(t, ω, ∂_ω φ, ∂_{ωω} φ) ≥ 0` and terminal bound
`φ(T, ω) ≥ g(ω)`, then **`pdValue S t ω ≤ φ t ω`** everywhere on `[0, T] × Λ_T`!
Adapted from [dupire2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite dupire2009 "Functional Itô formula & verification" (relation := adapted)]
theorem pd_verification {T : ℝ} {U : Type*} [Nonempty U]
    (S : PathControlSystem T U) (b σ : ℝ → (ℝ → ℝ) → U → ℝ)
    (φ : ℝ → (ℝ → ℝ) → ℝ)
    (h_term : ∀ ω, S.termPayoff ω ≤ φ T ω)
    (h_dynkin : ∀ t ∈ Icc 0 T, ∀ ω (u : ℝ → U),
      φ T (S.flow t ω u) - φ t ω =
        ∫ s in t..T, (dupireDt φ s (S.flow t ω u) +
          b s (S.flow t ω u) (u s) * dupireDx φ s (S.flow t ω u) +
          (1 / 2 : ℝ) * σ s (S.flow t ω u) (u s) ^ 2 * dupireDxx φ s (S.flow t ω u)))
    (h_int : ∀ t ∈ Icc 0 T, ∀ ω (u : ℝ → U),
      IntervalIntegrable (fun s ↦ dupireDt φ s (S.flow t ω u) +
        b s (S.flow t ω u) (u s) * dupireDx φ s (S.flow t ω u) +
        (1 / 2 : ℝ) * σ s (S.flow t ω u) (u s) ^ 2 * dupireDxx φ s (S.flow t ω u)) volume t T)
    (h_bdd : ∀ s ∈ Icc 0 T, ∀ ζ, BddAbove (range fun u : U ↦
      b s ζ u * dupireDx φ s ζ + (1 / 2 : ℝ) * σ s ζ u ^ 2 * dupireDxx φ s ζ +
        S.runPayoff s ζ u))
    (h_hjb : ∀ s ∈ Icc 0 T, ∀ ζ,
      0 ≤ -dupireDt φ s ζ - pdHam b σ S.runPayoff s ζ (dupireDx φ s ζ) (dupireDxx φ s ζ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : ℝ → ℝ) :
    pdValue S t ω ≤ φ t ω := by
  refine ciSup_le fun u ↦ ?_
  have hpoint : ∀ s ∈ Icc t T,
      dupireDt φ s (S.flow t ω u) +
        b s (S.flow t ω u) (u s) * dupireDx φ s (S.flow t ω u) +
        (1 / 2 : ℝ) * σ s (S.flow t ω u) (u s) ^ 2 * dupireDxx φ s (S.flow t ω u) +
        S.runPayoff s (S.flow t ω u) (u s) ≤ 0 := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    have hsup := le_ciSup (h_bdd s hsT (S.flow t ω u)) (u s)
    have hhj := h_hjb s hsT (S.flow t ω u)
    unfold pdHam at hhj; linarith
  have hle0 : ∫ s in t..T, (dupireDt φ s (S.flow t ω u) +
      b s (S.flow t ω u) (u s) * dupireDx φ s (S.flow t ω u) +
      (1 / 2 : ℝ) * σ s (S.flow t ω u) (u s) ^ 2 * dupireDxx φ s (S.flow t ω u) +
      S.runPayoff s (S.flow t ω u) (u s)) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.2
      ((h_int t ht ω u).add (S.runPayoff_int t ht ω u))
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) hpoint
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] using h
  rw [intervalIntegral.integral_add (h_int t ht ω u) (S.runPayoff_int t ht ω u)] at hle0
  have hd := h_dynkin t ht ω u
  have hT := h_term (S.flow t ω u)
  unfold pdObjective; linarith

/-- **Abstract Viscosity HJB Lemma** (from DPP + assumed generator limit `h_dynkin_right` and
uniform upper bound `h_super_unif`; see `parabolic_comparison_compact` and
`pd_comparison_of_exists_max` for unconditional optimality derivations).
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Section 3, viscosity solution definition" (relation := adapted)]
theorem pd_value_isViscSol_of_generator {T : ℝ} {U : Type*} [Nonempty U]
    (S : PathControlSystem T U) (b σ : ℝ → (ℝ → ℝ) → U → ℝ)
    (hV_na : IsNonAnticipative T (pdValue S))
    (h_stay_unif : ∀ t ∈ Ico 0 T, ∀ ω δ, 0 < δ →
      ∃ η > 0, t + η ≤ T ∧ ∀ h ∈ Ioo 0 η, ∀ (u : ℝ → U),
        pathDist t ω (t + h) (S.flow t ω u) < δ)
    (h_dynkin_right : ∀ t ∈ Ico 0 T, ∀ ω (u : ℝ → U) φ, IsDupireC12 T φ →
      Tendsto (fun h ↦ ((∫ s in t..(t + h), S.runPayoff s (S.flow t ω u) (u s)) +
          (φ (t + h) (S.flow t ω u) - φ t ω)) / h) (𝓝[>] 0)
        (𝓝 (dupireDt φ t ω + b t ω (u t) * dupireDx φ t ω +
          (1 / 2 : ℝ) * σ t ω (u t) ^ 2 * dupireDxx φ t ω + S.runPayoff t ω (u t))))
    (h_super_unif : ∀ t ∈ Ico 0 T, ∀ ω φ, IsDupireC12 T φ →
      ∀ ε > 0, ∃ η > 0, t + η ≤ T ∧ ∀ h ∈ Ioo 0 η, ∀ (u : ℝ → U),
        ((∫ s in t..(t + h), S.runPayoff s (S.flow t ω u) (u s)) +
          (φ (t + h) (S.flow t ω u) - φ t ω)) / h ≤
        dupireDt φ t ω + pdHam b σ S.runPayoff t ω (dupireDx φ t ω) (dupireDxx φ t ω) + ε) :
    IsPDViscSol T (pdHam b σ S.runPayoff) (pdValue S) := by
  refine ⟨⟨hV_na, ?_⟩, ⟨hV_na, ?_⟩⟩
  · -- Viscosity subsolution (`V ≤ φ`, `V(t, ω) = φ(t, ω)`):
    -- From DPP: `0 ≤ sup_u (∫ f + φ(t+h) - φ(t)) / h ≤ ∂_t φ + H(∂_ω φ, ∂_{ωω} φ) + ε`.
    intro t ht ω φ hφ htouch ⟨δ, hδ, hge⟩
    have h_pos_eps : ∀ ε > 0,
        -dupireDt φ t ω - pdHam b σ S.runPayoff t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤ ε := by
      intro ε hε
      obtain ⟨η₁, hη₁, hη₁T, hdist⟩ := h_stay_unif t ht ω δ hδ
      obtain ⟨η₂, hη₂, _, hunif⟩ := h_super_unif t ht ω φ hφ ε hε
      let h : ℝ := min η₁ η₂ / 2
      have hh_pos : 0 < h := by dsimp only [h]; have := lt_min hη₁ hη₂; linarith
      have hh1 : h ∈ Ioo 0 η₁ :=
        ⟨hh_pos, by dsimp only [h]; linarith [min_le_left η₁ η₂]⟩
      have hh2 : h ∈ Ioo 0 η₂ :=
        ⟨hh_pos, by dsimp only [h]; linarith [min_le_right η₁ η₂]⟩
      have hτ : t ≤ t + h := by linarith
      have hτT : t + h ≤ T := by linarith [hh1.2]
      have hdpp := pd_dpp S ht.1 hτ hτT ω
      have hbound : pdValue S t ω ≤
          φ t ω + h * (dupireDt φ t ω +
            pdHam b σ S.runPayoff t ω (dupireDx φ t ω) (dupireDxx φ t ω) + ε) := by
        rw [hdpp]
        refine ciSup_le fun u ↦ ?_
        have hV_le : pdValue S (t + h) (S.flow t ω u) ≤ φ (t + h) (S.flow t ω u) :=
          hge (t + h) ⟨hτ, by linarith [hh1.2]⟩ _ (hdist h hh1 u)
        have hq := (div_le_iff₀ hh_pos).mp (hunif h hh2 u)
        linarith
      rw [htouch] at hbound
      have : 0 ≤ dupireDt φ t ω +
          pdHam b σ S.runPayoff t ω (dupireDx φ t ω) (dupireDxx φ t ω) + ε := by
        nlinarith [hh_pos]
      linarith
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [h_pos_eps ε hε]
  · -- Viscosity supersolution (`φ ≤ V`, `V(t, ω) = φ(t, ω)`):
    -- Fix any constant control `u₀`; from DPP: `(∫ f + φ(t+h) - φ(t)) / h ≤ 0`.
    intro t ht ω φ hφ htouch ⟨δ, hδ, hle⟩
    have hgen (u₀ : U) :
        b t ω u₀ * dupireDx φ t ω + (1 / 2 : ℝ) * σ t ω u₀ ^ 2 * dupireDxx φ t ω +
          S.runPayoff t ω u₀ ≤ -dupireDt φ t ω := by
      let u : ℝ → U := fun _ ↦ u₀
      obtain ⟨η, hη, hηT, hdist⟩ := h_stay_unif t ht ω δ hδ
      have hlim := h_dynkin_right t ht ω u φ hφ
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ((∫ s in t..(t + h), S.runPayoff s (S.flow t ω u) (u s)) +
            (φ (t + h) (S.flow t ω u) - φ t ω)) / h ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hη] with h hh
        have hτ : t ≤ t + h := by linarith [hh.1]
        have hτT : t + h ≤ T := by linarith [hh.2]
        have hdpp := pd_dpp S ht.1 hτ hτT ω
        have hφ_le_V : φ (t + h) (S.flow t ω u) ≤ pdValue S (t + h) (S.flow t ω u) :=
          hle (t + h) ⟨hτ, by linarith [hh.2]⟩ _ (hdist h hh u)
        have hbd_dpp : BddAbove (range fun v : ℝ → U ↦
            (∫ s in t..(t + h), S.runPayoff s (S.flow t ω v) (v s)) +
              pdValue S (t + h) (S.flow t ω v)) := by
          obtain ⟨Mf, Mg, _, _, hf, hg⟩ := S.payoff_bdd
          refine ⟨(T - t) * Mf + Mg, ?_⟩
          rintro _ ⟨v, rfl⟩
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := t) (b := t + h) (C := Mf)
            (f := fun s ↦ S.runPayoff s (S.flow t ω v) (v s)) fun s hs ↦ by
              rw [uIoc_of_le hτ] at hs
              rw [Real.norm_eq_abs]; exact hf s ⟨ht.1.trans hs.1.le, hs.2.trans hτT⟩ _ _
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ)] at h1
          have h2 := pdValue_le_bound S hf hg ⟨ht.1.trans hτ, hτT⟩ (S.flow t ω v)
          linarith [le_abs_self (∫ s in t..(t + h), S.runPayoff s (S.flow t ω v) (v s))]
        have hstep : (∫ s in t..(t + h), S.runPayoff s (S.flow t ω u) (u s)) +
            pdValue S (t + h) (S.flow t ω u) ≤ pdValue S t ω :=
          (le_ciSup hbd_dpp u).trans_eq hdpp.symm
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [htouch, hφ_le_V, hstep]) hh.1.le
      have hlim_le : dupireDt φ t ω + b t ω u₀ * dupireDx φ t ω +
          (1 / 2 : ℝ) * σ t ω u₀ ^ 2 * dupireDxx φ t ω + S.runPayoff t ω u₀ ≤ 0 :=
        le_of_tendsto hlim hev
      linarith
    have hsup : pdHam b σ S.runPayoff t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤
        -dupireDt φ t ω := ciSup_le hgen
    linarith

/-- **Second-derivative test for a global maximum at `0`**:
if `g` attains a global maximum at `0`, `g'(0) = 0`, and `g'` has derivative `d` at `0`
(with `g` differentiable everywhere), then `d ≤ 0`. -/
private lemma second_deriv_nonpos_of_isMax {g g' : ℝ → ℝ} {d : ℝ}
    (hg : ∀ h, HasDerivAt g (g' h) h)
    (hg' : HasDerivAt g' d 0)
    (hmax : ∀ h, g h ≤ g 0) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hg'0 : g' 0 = 0 := (show IsLocalMax g 0 from Eventually.of_forall hmax).hasDerivAt_eq_zero
    (hg 0)
  have hlim : Tendsto (fun h : ℝ ↦ (g' h - g' 0) / h) (𝓝[>] 0) (𝓝 d) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg').mono_left
      (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
    exact h.congr fun x ↦ by simp [slope_def_field]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g' h := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with h hslope h0
    have h1 := (div_pos_iff_of_pos_right h0).mp hslope
    linarith [hg'0]
  obtain ⟨δ, hδ, hpos_g'⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hhalf_pos : 0 < δ / 2 := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hhalf_pos
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt)
  rw [(hg c).deriv] at hslope
  have hc_pos : 0 < g' c := hpos_g' ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2], hc.1⟩
  have hgt : 0 < g (δ / 2) - g 0 := by
    have := (div_pos_iff_of_pos_right (by linarith : 0 < δ / 2 - 0)).mp (hslope ▸ hc_pos)
    linarith
  linarith [hmax (δ / 2)]

/-- **Unconditional Path-Dependent Classical Comparison Principle** (deriving ALL three
optimality conditions `∂_ω u = ∂_ω v`, `∂_{ωω} u ≤ ∂_{ωω} v`, and `∂_t u - ∂_t v + ε ≤ 0`
directly from `IsMaxOn`, `hu`, and `hv` via `bumpPath` and `stopPath` — ZERO assumed
derivative optimality conditions!):
requires only that `u, v ∈ IsDupireC12 T` have `∂_ω (u - v)` differentiable along the vertical
fiber `bumpPath t₀ · ω₀`, satisfy the PDE inequalities and `u(T, ·) ≤ v(T, ·)`, and that the
parabolically shifted difference `u - v - ε (T - t)` attains a global maximum on `[0, T] × Λ_T`.
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Sections 4 & 6, comparison principle" (relation := adapted)]
theorem pd_comparison_of_exists_max {T : ℝ}
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsDupireC12 T u) (hv : IsDupireC12 T v)
    (hu_dx_all : ∀ t ∈ Ico 0 T, ∀ ω h,
      HasDupireSpaceDeriv u t (bumpPath t h ω) (dupireDx u t (bumpPath t h ω)))
    (hv_dx_all : ∀ t ∈ Ico 0 T, ∀ ω h,
      HasDupireSpaceDeriv v t (bumpPath t h ω) (dupireDx v t (bumpPath t h ω)))
    (hH_ell : ∀ t ∈ Ico 0 T, ∀ ω p q₁ q₂, q₁ ≤ q₂ → H t ω p q₁ ≤ H t ω p q₂)
    (hsub : ∀ t ∈ Ico 0 T, ∀ ω, -dupireDt u t ω - H t ω (dupireDx u t ω) (dupireDxx u t ω) ≤ 0)
    (hsup : ∀ t ∈ Ico 0 T, ∀ ω, 0 ≤ -dupireDt v t ω - H t ω (dupireDx v t ω) (dupireDxx v t ω))
    (hterm : ∀ ω, u T ω ≤ v T ω)
    (hmax : ∀ ε > 0, ∃ t₀ ∈ Icc 0 T, ∃ ω₀,
      ∀ t ∈ Icc 0 T, ∀ ω, u t ω - v t ω - ε * (T - t) ≤ u t₀ ω₀ - v t₀ ω₀ - ε * (T - t₀)) :
    ∀ t ∈ Icc 0 T, ∀ ω, u t ω ≤ v t ω := by
  intro t ht ω
  by_contra hlt
  push Not at hlt
  let gap := u t ω - v t ω
  have hgap : 0 < gap := sub_pos.mpr hlt
  let ε := gap / (2 * (T + 1))
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hε_pos : 0 < ε := div_pos hgap (by linarith)
  obtain ⟨t₀, ht₀, ω₀, hle_max⟩ := hmax ε hε_pos
  have hpos_val : 0 < u t₀ ω₀ - v t₀ ω₀ - ε * (T - t₀) := by
    have h1 : ε * (T - t) ≤ gap / 2 := by
      have : T - t ≤ T + 1 := by linarith [ht.1]
      dsimp only [ε]
      calc gap / (2 * (T + 1)) * (T - t)
          ≤ gap / (2 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = gap / 2 := by field_simp [show (T + 1) ≠ 0 by linarith]
    linarith [hle_max t ht ω]
  by_cases ht_eq : t₀ = T
  · subst ht_eq; simp only [sub_self, mul_zero, sub_zero] at hpos_val
    linarith [hterm ω₀]
  · have ht_lt : t₀ < T := lt_of_le_of_ne ht₀.2 ht_eq
    have ht_ico : t₀ ∈ Ico 0 T := ⟨ht₀.1, ht_lt⟩
    -- (1) Derive vertical first- and second-order optimality conditions via `bumpPath`!
    let g : ℝ → ℝ := fun h ↦ u t₀ (bumpPath t₀ h ω₀) - v t₀ (bumpPath t₀ h ω₀)
    let g' : ℝ → ℝ := fun h ↦ dupireDx u t₀ (bumpPath t₀ h ω₀) - dupireDx v t₀ (bumpPath t₀ h ω₀)
    have hg_max : ∀ h, g h ≤ g 0 := fun h ↦ by
      have hm := hle_max t₀ ht₀ (bumpPath t₀ h ω₀)
      dsimp only [g]; rw [bumpPath_zero]; linarith
    have hg_hd : ∀ h, HasDerivAt g (g' h) h := fun h ↦ by
      have h1 : HasDerivAt (fun s ↦ u t₀ (bumpPath t₀ (h + s) ω₀))
          (dupireDx u t₀ (bumpPath t₀ h ω₀)) 0 := by
        have := hu_dx_all t₀ ht_ico ω₀ h
        unfold HasDupireSpaceDeriv at this
        simpa only [bumpPath_add] using this
      have h2 : HasDerivAt (fun s ↦ v t₀ (bumpPath t₀ (h + s) ω₀))
          (dupireDx v t₀ (bumpPath t₀ h ω₀)) 0 := by
        have := hv_dx_all t₀ ht_ico ω₀ h
        unfold HasDupireSpaceDeriv at this
        simpa only [bumpPath_add] using this
      have hsh : HasDerivAt (fun s ↦ g (h + s)) (g' h) 0 := h1.sub h2
      have hid_sub : HasDerivAt (fun y : ℝ ↦ y - h) 1 h := (hasDerivAt_id h).sub_const h
      have hsub := HasDerivAt.comp_of_eq h hsh hid_sub (sub_self h).symm
      exact (hsub.congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only [Function.comp_def]; congr 1; ring)
    have hdx_eq0 : g' 0 = 0 :=
      (show IsLocalMax g 0 from Eventually.of_forall hg_max).hasDerivAt_eq_zero (hg_hd 0)
    have hdx : dupireDx u t₀ ω₀ = dupireDx v t₀ ω₀ := by
      dsimp only [g'] at hdx_eq0; rw [bumpPath_zero] at hdx_eq0; linarith
    have hg'_hd : HasDerivAt g' (dupireDxx u t₀ ω₀ - dupireDxx v t₀ ω₀) 0 :=
      (hu.hasDxx t₀ ht_ico ω₀).sub (hv.hasDxx t₀ ht_ico ω₀)
    have hdxx : dupireDxx u t₀ ω₀ ≤ dupireDxx v t₀ ω₀ := by
      linarith [second_deriv_nonpos_of_isMax hg_hd hg'_hd hg_max]
    -- (2) Derive horizontal right-derivative optimality condition via `stopPath`!
    let k : ℝ → ℝ := fun h ↦ u (t₀ + h) (stopPath t₀ ω₀) - v (t₀ + h) (stopPath t₀ ω₀) -
      ε * (T - (t₀ + h))
    have hk_hd : HasDerivWithinAt k (dupireDt u t₀ ω₀ - dupireDt v t₀ ω₀ + ε) (Ici 0) 0 := by
      have hlin0 : HasDerivAt (fun h : ℝ ↦ ε * (T - (t₀ + h))) (-ε) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ t₀ + h) 1 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add t₀).congr_deriv (by ring)
        have h2 : HasDerivAt (fun h : ℝ ↦ T - (t₀ + h)) (-1) 0 :=
          (h1.const_sub T).congr_deriv (by ring)
        exact (h2.const_mul ε).congr_deriv (by ring)
      have hlin : HasDerivWithinAt (fun h : ℝ ↦ ε * (T - (t₀ + h))) (-ε) (Ici 0) 0 :=
        hlin0.hasDerivWithinAt
      have hdt_sub : HasDerivWithinAt
          (fun h ↦ u (t₀ + h) (stopPath t₀ ω₀) - v (t₀ + h) (stopPath t₀ ω₀))
          (dupireDt u t₀ ω₀ - dupireDt v t₀ ω₀) (Ici 0) 0 :=
        (hu.hasDt t₀ ht_ico ω₀).sub (hv.hasDt t₀ ht_ico ω₀)
      exact (hdt_sub.sub hlin).congr_deriv (by ring)
    have hk_le : ∀ h ∈ Icc (0 : ℝ) (T - t₀), k h ≤ k 0 := fun h hh ↦ by
      have hm := hle_max (t₀ + h) ⟨by linarith [ht₀.1, hh.1], by linarith [hh.2]⟩ (stopPath t₀ ω₀)
      dsimp only [k]
      rw [add_zero, hu.nonAntic.eq_stopPath ht₀ ω₀, hv.nonAntic.eq_stopPath ht₀ ω₀]
      linarith
    have hdt : dupireDt u t₀ ω₀ - dupireDt v t₀ ω₀ + ε ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hlim : Tendsto (fun h : ℝ ↦ (k h - k 0) / h) (𝓝[>] 0)
          (𝓝 (dupireDt u t₀ ω₀ - dupireDt v t₀ ω₀ + ε)) := by
        have h := (hasDerivWithinAt_iff_tendsto_slope.mp hk_hd).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)
        exact h.congr fun x ↦ by simp [slope_def_field]
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < (k h - k 0) / h :=
        hlim.eventually (Ioi_mem_nhds hpos)
      have hev_in : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioc (0 : ℝ) (T - t₀) :=
        Ioc_mem_nhdsGT (sub_pos.mpr ht_lt)
      obtain ⟨h, hh_pos, hh_mem⟩ := (hev.and hev_in).exists
      have : 0 < k h - k 0 := (div_pos_iff_of_pos_right hh_mem.1).mp hh_pos
      linarith [hk_le h ⟨hh_mem.1.le, hh_mem.2⟩]
    -- (3) Combine PDE inequalities + degenerate ellipticity → contradiction `ε ≤ 0`!
    have h1 := hsub t₀ ht_ico ω₀
    have h2 := hsup t₀ ht_ico ω₀
    have h3 := hH_ell t₀ ht_ico ω₀ (dupireDx u t₀ ω₀) (dupireDxx u t₀ ω₀) (dupireDxx v t₀ ω₀) hdxx
    have h1' : -dupireDt u t₀ ω₀ ≤ H t₀ ω₀ (dupireDx v t₀ ω₀) (dupireDxx u t₀ ω₀) := by
      rw [← hdx]; linarith [h1]
    have h2' : H t₀ ω₀ (dupireDx v t₀ ω₀) (dupireDxx v t₀ ω₀) ≤ -dupireDt v t₀ ω₀ := by
      linarith [h2]
    rw [hdx] at h3
    linarith [h1', h2', h3, hdt, hε_pos]

/-- **Uniqueness corollary** from `pd_comparison_of_exists_max` (zero assumed `hdx/hdxx/hdt`). -/
theorem pd_unique_of_exists_max {T : ℝ}
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsDupireC12 T u) (hv : IsDupireC12 T v)
    (hu_dx_all : ∀ t ∈ Ico 0 T, ∀ ω h,
      HasDupireSpaceDeriv u t (bumpPath t h ω) (dupireDx u t (bumpPath t h ω)))
    (hv_dx_all : ∀ t ∈ Ico 0 T, ∀ ω h,
      HasDupireSpaceDeriv v t (bumpPath t h ω) (dupireDx v t (bumpPath t h ω)))
    (hH_ell : ∀ t ∈ Ico 0 T, ∀ ω p q₁ q₂, q₁ ≤ q₂ → H t ω p q₁ ≤ H t ω p q₂)
    (hsub_u : ∀ t ∈ Ico 0 T, ∀ ω, -dupireDt u t ω - H t ω (dupireDx u t ω) (dupireDxx u t ω) ≤ 0)
    (hsup_u : ∀ t ∈ Ico 0 T, ∀ ω, 0 ≤ -dupireDt u t ω - H t ω (dupireDx u t ω) (dupireDxx u t ω))
    (hsub_v : ∀ t ∈ Ico 0 T, ∀ ω, -dupireDt v t ω - H t ω (dupireDx v t ω) (dupireDxx v t ω) ≤ 0)
    (hsup_v : ∀ t ∈ Ico 0 T, ∀ ω, 0 ≤ -dupireDt v t ω - H t ω (dupireDx v t ω) (dupireDxx v t ω))
    (hterm : ∀ ω, u T ω = v T ω)
    (hmax_uv : ∀ ε > 0, ∃ t₀ ∈ Icc 0 T, ∃ ω₀,
      ∀ t ∈ Icc 0 T, ∀ ω, u t ω - v t ω - ε * (T - t) ≤ u t₀ ω₀ - v t₀ ω₀ - ε * (T - t₀))
    (hmax_vu : ∀ ε > 0, ∃ t₀ ∈ Icc 0 T, ∃ ω₀,
      ∀ t ∈ Icc 0 T, ∀ ω, v t ω - u t ω - ε * (T - t) ≤ v t₀ ω₀ - u t₀ ω₀ - ε * (T - t₀)) :
    ∀ t ∈ Icc 0 T, ∀ ω, u t ω = v t ω := fun t ht ω ↦
  le_antisymm
    (pd_comparison_of_exists_max hu hv hu_dx_all hv_dx_all hH_ell hsub_u hsup_v
      (fun ζ ↦ (hterm ζ).le) hmax_uv t ht ω)
    (pd_comparison_of_exists_max hv hu hv_dx_all hu_dx_all hH_ell hsub_v hsup_u
      (fun ζ ↦ (hterm ζ).ge) hmax_vu t ht ω)

/-- **Fully unconditional 1D parabolic comparison on a compact box `[0, T] × [a, b]`**
(proves maximizer existence via `IsCompact.exists_isMaxOn` AND derives all three optimality
conditions — ZERO `hmax`, ZERO `hdx`/`hdxx`/`hdt`!):
for Markovian functionals `u(t, ω) = U(t, ω t)`, `v(t, ω) = V(t, ω t)` with `U ≤ V` on the
parabolic boundary `({T} × [a, b]) ∪ ([0, T] × {a, b})`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Section 8, Theorem 8.2" (relation := adapted)]
theorem parabolic_comparison_compact {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ}
    {U Ut Ux Uxx V Vt Vx Vxx : ℝ → ℝ → ℝ}
    (hUc : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ Icc a b))
    (hVc : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ Icc a b))
    (hUt : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, HasDerivAt (fun r ↦ U r x) (Ut t x) t)
    (hVt : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, HasDerivAt (fun r ↦ V r x) (Vt t x) t)
    (hUx : ∀ t ∈ Ico 0 T, ∀ x, HasDerivAt (fun y ↦ U t y) (Ux t x) x)
    (hVx : ∀ t ∈ Ico 0 T, ∀ x, HasDerivAt (fun y ↦ V t y) (Vx t x) x)
    (hUxx : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ Ux t y) (Uxx t x) x)
    (hVxx : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ Vx t y) (Vxx t x) x)
    (hH_ell : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, ∀ p q₁ q₂, q₁ ≤ q₂ → H t x p q₁ ≤ H t x p q₂)
    (hsub : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, -Ut t x - H t x (Ux t x) (Uxx t x) ≤ 0)
    (hsup : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo a b, 0 ≤ -Vt t x - H t x (Vx t x) (Vxx t x))
    (h_term : ∀ x ∈ Icc a b, U T x ≤ V T x)
    (h_lat_a : ∀ t ∈ Icc 0 T, U t a ≤ V t a)
    (h_lat_b : ∀ t ∈ Icc 0 T, U t b ≤ V t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, U t x ≤ V t x := by
  intro t ht x hx
  by_contra hlt
  push Not at hlt
  let gap := U t x - V t x
  have hgap : 0 < gap := sub_pos.mpr hlt
  let ε := gap / (2 * (T + 1))
  have hε_pos : 0 < ε := div_pos hgap (by linarith)
  let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := (Set.nonempty_Icc.mpr hT).prod (Set.nonempty_Icc.mpr hab)
  let W : ℝ × ℝ → ℝ := fun p ↦ U p.1 p.2 - V p.1 p.2 - ε * (T - p.1)
  have hWc : ContinuousOn W K :=
    (hUc.sub hVc).sub (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmax⟩ := hKc.exists_isMaxOn hKne hWc
  have hpos_val : 0 < W (t₀, x₀) := by
    have h1 : ε * (T - t) ≤ gap / 2 := by
      have : T - t ≤ T + 1 := by linarith [ht.1]
      dsimp only [ε]
      calc gap / (2 * (T + 1)) * (T - t)
          ≤ gap / (2 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = gap / 2 := by field_simp [show (T + 1) ≠ 0 by linarith]
    have hm : W (t, x) ≤ W (t₀, x₀) := hmax ⟨ht, hx⟩
    dsimp only [W] at hm ⊢
    linarith [h1, hgap]
  by_cases ht_eq : t₀ = T
  · subst ht_eq; simp only [W, sub_self, mul_zero, sub_zero] at hpos_val
    linarith [h_term x₀ hx₀]
  by_cases ha_eq : x₀ = a
  · subst ha_eq; dsimp only [W] at hpos_val
    have : 0 ≤ ε * (T - t₀) := mul_nonneg hε_pos.le (sub_nonneg.mpr ht₀.2)
    linarith [h_lat_a t₀ ht₀]
  by_cases hb_eq : x₀ = b
  · subst hb_eq; dsimp only [W] at hpos_val
    have : 0 ≤ ε * (T - t₀) := mul_nonneg hε_pos.le (sub_nonneg.mpr ht₀.2)
    linarith [h_lat_b t₀ ht₀]
  have ht_lt : t₀ < T := lt_of_le_of_ne ht₀.2 ht_eq
  have ht_ico : t₀ ∈ Ico 0 T := ⟨ht₀.1, ht_lt⟩
  have hx_ioo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀.1 (Ne.symm ha_eq), lt_of_le_of_ne hx₀.2 hb_eq⟩
  -- Spatial first- and second-order optimality at the interior point `x₀ ∈ (a, b)`.
  let g : ℝ → ℝ := fun y ↦ U t₀ y - V t₀ y
  let g' : ℝ → ℝ := fun y ↦ Ux t₀ y - Vx t₀ y
  have hg_hd : ∀ y, HasDerivAt g (g' y) y := fun y ↦ (hUx t₀ ht_ico y).sub (hVx t₀ ht_ico y)
  have hg_locmax : IsLocalMax g x₀ := by
    filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
    have hm : W (t₀, y) ≤ W (t₀, x₀) := hmax ⟨ht₀, hy.1.le, hy.2.le⟩
    dsimp only [W, g] at hm ⊢; linarith
  have hdx0 : g' x₀ = 0 := hg_locmax.hasDerivAt_eq_zero (hg_hd x₀)
  have hdx : Ux t₀ x₀ = Vx t₀ x₀ := by dsimp only [g'] at hdx0; linarith
  have hdxx : Uxx t₀ x₀ ≤ Vxx t₀ x₀ := by
    by_contra hpos
    push Not at hpos
    have hg'd : HasDerivAt g' (Uxx t₀ x₀ - Vxx t₀ x₀) x₀ :=
      (hUxx t₀ ht_ico x₀ hx_ioo).sub (hVxx t₀ ht_ico x₀ hx_ioo)
    have hlim : Tendsto (fun h : ℝ ↦ (g' (x₀ + h) - g' x₀) / h) (𝓝[>] 0)
        (𝓝 (Uxx t₀ x₀ - Vxx t₀ x₀)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hg'd).mono_left
        (nhdsWithin_mono x₀ fun y (hy : x₀ < y) ↦ hy.ne')
      have hsh : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[>] 0) (𝓝[>] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun h : ℝ ↦ x₀ + h) := continuous_const.add continuous_id
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
            change x₀ < x₀ + h; linarith)
      exact (h.comp hsh).congr fun y ↦ by simp [slope_def_field]
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g' (x₀ + h) := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hpos)), self_mem_nhdsWithin]
        with h hslope h0
      have h1 := (div_pos_iff_of_pos_right h0).mp hslope
      linarith [hdx0]
    obtain ⟨δ, hδ, hpos_g'⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let r := min (δ / 2) ((b - x₀) / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith [hx_ioo.2])
    have hr_lt_b : x₀ + r < b := by linarith [min_le_right (δ / 2) ((b - x₀) / 2), hx_ioo.2]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (by linarith : x₀ < x₀ + r)
      (fun y _ ↦ (hg_hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg_hd y).differentiableAt.differentiableWithinAt)
    rw [(hg_hd c).deriv] at hslope
    have hc_ball : c - x₀ ∈ Metric.ball (0 : ℝ) δ := by
      have hsub_pos : 0 < c - x₀ := sub_pos.mpr hc.1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsub_pos]
      have hml := min_le_left (δ / 2) ((b - x₀) / 2)
      linarith [hc.2, hml, hδ]
    have hc_pos : 0 < g' c := by
      have hp : 0 < g' (x₀ + (c - x₀)) := hpos_g' ⟨hc_ball, sub_pos.mpr hc.1⟩
      rwa [add_sub_cancel] at hp
    have hlt_g : g x₀ < g (x₀ + r) := by
      have h1 := (div_pos_iff_of_pos_right (by linarith : 0 < x₀ + r - x₀)).mp (hslope ▸ hc_pos)
      linarith
    have hm : W (t₀, x₀ + r) ≤ W (t₀, x₀) := hmax ⟨ht₀, by linarith [hx_ioo.1], hr_lt_b.le⟩
    dsimp only [W, g] at hm hlt_g; linarith
  -- Horizontal right-derivative optimality at `t₀ ∈ [0, T)`.
  have hdt : Ut t₀ x₀ - Vt t₀ x₀ + ε ≤ 0 := by
    let k : ℝ → ℝ := fun r ↦ W (r, x₀)
    have hkd : HasDerivAt k (Ut t₀ x₀ - Vt t₀ x₀ + ε) t₀ := by
      have hlin : HasDerivAt (fun r ↦ ε * (T - r)) (-ε) t₀ :=
        (((hasDerivAt_id t₀).const_sub T).const_mul ε).congr_deriv (by ring)
      exact (((hUt t₀ ht_ico x₀ hx_ioo).sub (hVt t₀ ht_ico x₀ hx_ioo)).sub hlin).congr_deriv
        (by ring)
    by_contra hpos
    push Not at hpos
    have hlim : Tendsto (fun r : ℝ ↦ (k r - k t₀) / (r - t₀)) (𝓝[>] t₀)
        (𝓝 (Ut t₀ x₀ - Vt t₀ x₀ + ε)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hkd).mono_left
        (nhdsWithin_mono t₀ fun r (hr : t₀ < r) ↦ hr.ne')).congr
        fun r ↦ by simp [slope_def_field]
    have hev := (hlim.eventually (Ioi_mem_nhds hpos)).and (Ioc_mem_nhdsGT ht_lt)
    obtain ⟨r, hslope, hr_mem⟩ := hev.exists
    have hlt_k : 0 < k r - k t₀ := (div_pos_iff_of_pos_right (sub_pos.mpr hr_mem.1)).mp hslope
    have hm : W (r, x₀) ≤ W (t₀, x₀) := hmax ⟨⟨ht₀.1.trans hr_mem.1.le, hr_mem.2⟩, hx₀⟩
    dsimp only [k] at hlt_k; linarith
  have h1 := hsub t₀ ht_ico x₀ hx_ioo
  have h2 := hsup t₀ ht_ico x₀ hx_ioo
  have h3 := hH_ell t₀ ht_ico x₀ hx_ioo (Ux t₀ x₀) (Uxx t₀ x₀) (Vxx t₀ x₀) hdxx
  have h1' : -Ut t₀ x₀ ≤ H t₀ x₀ (Vx t₀ x₀) (Uxx t₀ x₀) := by rw [← hdx]; linarith [h1]
  have h2' : H t₀ x₀ (Vx t₀ x₀) (Vxx t₀ x₀) ≤ -Vt t₀ x₀ := by linarith [h2]
  rw [hdx] at h3
  linarith [h1', h2', h3, hdt, hε_pos]

end PathDependentHJB

/-! ## Explicit Quadratic Borwein–Preiss Variational Principle -/

section QuadraticBorweinPreiss

private lemma hasSum_half_pow_pd : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h0 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [h1] at h0
  simpa [pow_succ', mul_comm, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h0.mul_left (1 / 2 : ℝ)

private lemma hasSum_eighth_pow_pd : HasSum (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) (8 / 7 : ℝ) := by
  have h0 : HasSum (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) (1 - (1 / 8 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  convert h0 using 1; norm_num

/-- **Explicit Quadratic Borwein–Preiss Variational Principle** (Borwein–Preiss 1987, Thm. 2.6)
on any closed subset `S` of a complete real inner product space `H`, tailored for upper
semicontinuous maximization with explicit centers `z n ∈ S` and geometric weights
`c n = (8 * ε / δ ^ 2) * (1 / 2) ^ (n + 1)`.
Adapted from [borwein1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite borwein1987 "Theorem 2.6, smooth quadratic variational principle"
  (relation := adapted), nolint unusedArguments]
theorem borwein_preiss_quadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : IsClosed S) {f : H → ℝ} {M ε δ : ℝ} {x₀ : H}
    (hx₀ : x₀ ∈ S) (hε : 0 < ε) (hδ : 0 < δ)
    (hM : ∀ y ∈ S, f y ≤ M)
    (hf : UpperSemicontinuousOn f S)
    (happrox : ∀ y ∈ S, f y ≤ f x₀ + ε) :
    let w : ℝ := 8 * ε / δ ^ 2
    let c : ℕ → ℝ := fun n ↦ w * (1 / 2 : ℝ) ^ (n + 1)
    ∃ (v : H) (z : ℕ → H),
      v ∈ S ∧ (∀ n, z n ∈ S) ∧
      ‖v - x₀‖ ≤ δ ∧
      (∀ n, ‖v - z n‖ ≤ δ * (1 / 2 : ℝ) ^ n) ∧
      (∀ n, ‖z n - x₀‖ ≤ δ) ∧
      f x₀ ≤ f v ∧
      Summable c ∧ (∑' n, c n) = w ∧
      (∀ y : H, Summable (fun n ↦ c n * ‖y - z n‖ ^ 2)) ∧
      (∀ y : H, Summable (fun n ↦ c n * ‖y - z n‖)) ∧
      (∑' n, c n * ‖v - z n‖ ^ 2) ≤ 5 * ε ∧
      (∑' n, c n * ‖v - z n‖) ≤ 7 * ε / δ ∧
      (∀ y ∈ S, f y - (∑' n, c n * ‖y - z n‖ ^ 2) ≤ f v - (∑' n, c n * ‖v - z n‖ ^ 2)) := by
  intro w c
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp [c]; positivity
  have hc_sum : HasSum c w := by
    simpa [c, mul_one] using hasSum_half_pow_pd.mul_left w
  have hc_summ : Summable c := hc_sum.summable
  have hc_tsum : (∑' n, c n) = w := hc_sum.tsum_eq
  let del : ℕ → ℝ := fun n ↦ ε * (1 / 8 : ℝ) ^ n
  have hdel_pos : ∀ n, 0 < del n := fun n ↦ by dsimp [del]; positivity
  let Inv (n : ℕ) (p : H × (ℕ → H)) : Prop :=
    p.1 ∈ S ∧
    (∀ k < n, p.2 k ∈ S) ∧
    (f x₀ ≤ f p.1 - ∑ k ∈ Finset.range n, c k * ‖p.1 - p.2 k‖ ^ 2) ∧
    (∀ y ∈ S, f y - ∑ k ∈ Finset.range n, c k * ‖y - p.2 k‖ ^ 2 ≤
      f p.1 - ∑ k ∈ Finset.range n, c k * ‖p.1 - p.2 k‖ ^ 2 + del n)
  have hInv0 : Inv 0 (x₀, fun _ ↦ x₀) := by
    refine ⟨hx₀, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp, fun y hy ↦ ?_⟩
    simpa [del] using happrox y hy
  have hstep : ∀ (n : ℕ) (st : { p : H × (ℕ → H) // Inv n p }),
      { q : H × (ℕ → H) // Inv (n + 1) q ∧
        (∀ k < n, q.2 k = st.1.2 k) ∧
        q.2 n = st.1.1 ∧
        f st.1.1 - (∑ k ∈ Finset.range n, c k * ‖st.1.1 - st.1.2 k‖ ^ 2) ≤
          f q.1 - (∑ k ∈ Finset.range (n + 1), c k * ‖q.1 - q.2 k‖ ^ 2) } := by
    intro n ⟨⟨vn, zn⟩, ⟨hvnS, hznS, hvn_x₀, hvn_gap⟩⟩
    let z' : ℕ → H := fun k ↦ if k = n then vn else zn k
    have hz'_lt : ∀ k < n, z' k = zn k := fun k hk ↦ by simp [z', hk.ne]
    have hz'_n : z' n = vn := by simp [z']
    have hz'_S : ∀ k < n + 1, z' k ∈ S := fun k hk ↦ by
      by_cases hkn : k = n
      · subst hkn; simpa [z'] using hvnS
      · simp only [z', hkn, ↓reduceIte]
        exact hznS k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn)
    let Sn1 : H → ℝ := fun y ↦ ∑ k ∈ Finset.range (n + 1), c k * ‖y - z' k‖ ^ 2
    have hSn1_eq : ∀ y, Sn1 y =
        (∑ k ∈ Finset.range n, c k * ‖y - zn k‖ ^ 2) + c n * ‖y - vn‖ ^ 2 := fun y ↦ by
      dsimp [Sn1]; rw [Finset.sum_range_succ, hz'_n]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hz'_lt k (Finset.mem_range.mp hk)]
    have hSn1_nn : ∀ y, 0 ≤ Sn1 y := fun y ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_pos k).le (sq_nonneg _)
    have hSn1_vn : Sn1 vn = ∑ k ∈ Finset.range n, c k * ‖vn - zn k‖ ^ 2 := by
      rw [hSn1_eq vn]; simp
    have hbdd : BddAbove (range fun y : S ↦ f y.1 - Sn1 y.1) :=
      ⟨M, by rintro _ ⟨y, rfl⟩; linarith [hM y.1 y.2, hSn1_nn y.1]⟩
    haveI : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
    let supVal : ℝ := ⨆ y : S, (f y.1 - Sn1 y.1)
    have hvn_le_sup : f vn - Sn1 vn ≤ supVal := le_ciSup hbdd ⟨vn, hvnS⟩
    have hex : ∃ v' ∈ S,
        f vn - (∑ k ∈ Finset.range n, c k * ‖vn - zn k‖ ^ 2) ≤ f v' - Sn1 v' ∧
        ∀ y ∈ S, f y - Sn1 y ≤ f v' - Sn1 v' + del (n + 1) := by
      by_cases hle : supVal ≤ f vn - Sn1 vn
      · refine ⟨vn, hvnS, by rw [hSn1_vn], fun y hy ↦ ?_⟩
        have hy_le : f y - Sn1 y ≤ supVal := le_ciSup hbdd ⟨y, hy⟩
        linarith [hdel_pos (n + 1)]
      · have hlt : f vn - Sn1 vn < supVal := lt_of_not_ge hle
        let γ := min (del (n + 1)) (supVal - (f vn - Sn1 vn))
        have hγ : 0 < γ := lt_min (hdel_pos (n + 1)) (sub_pos.mpr hlt)
        obtain ⟨⟨v', hv'S⟩, hv'lt⟩ := exists_lt_of_lt_ciSup (show supVal - γ < supVal by linarith)
        have hγ1 : γ ≤ del (n + 1) := min_le_left _ _
        have hγ2 : γ ≤ supVal - (f vn - Sn1 vn) := min_le_right _ _
        refine ⟨v', hv'S, by rw [← hSn1_vn]; linarith, fun y hy ↦ ?_⟩
        have hy_le : f y - Sn1 y ≤ supVal := le_ciSup hbdd ⟨y, hy⟩
        linarith
    classical
    refine ⟨(hex.choose, z'),
      ⟨hex.choose_spec.1, hz'_S, hvn_x₀.trans hex.choose_spec.2.1, hex.choose_spec.2.2⟩,
      hz'_lt, hz'_n, hex.choose_spec.2.1⟩
  let seq : (n : ℕ) → { p : H × (ℕ → H) // Inv n p } :=
    Nat.rec ⟨(x₀, fun _ ↦ x₀), hInv0⟩ (fun n st ↦ ⟨(hstep n st).1, (hstep n st).2.1⟩)
  let vseq : ℕ → H := fun n ↦ (seq n).1.1
  let zseq : ℕ → (ℕ → H) := fun n ↦ (seq n).1.2
  have hz_stab : ∀ n k, k < n → zseq n k = vseq k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      dsimp only [zseq, seq]
      by_cases hkn : k = n
      · subst hkn; exact (hstep k (seq k)).2.2.2.1
      · rw [(hstep n (seq n)).2.2.1 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn)]
        exact ih k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn)
  have hsum_eq_vseq : ∀ n y,
      ∑ k ∈ Finset.range n, c k * ‖y - zseq n k‖ ^ 2 =
        ∑ k ∈ Finset.range n, c k * ‖y - vseq k‖ ^ 2 := fun n y ↦
    Finset.sum_congr rfl fun k hk ↦ by rw [hz_stab n k (Finset.mem_range.mp hk)]
  have hv_mem : ∀ n, vseq n ∈ S := fun n ↦ (seq n).2.1
  have hv_x₀ : ∀ n, f x₀ ≤ f (vseq n) - ∑ k ∈ Finset.range n, c k * ‖vseq n - vseq k‖ ^ 2 :=
    fun n ↦ by
      have h := (seq n).2.2.2.1
      change f x₀ ≤ f (vseq n) - ∑ k ∈ Finset.range n, c k * ‖vseq n - zseq n k‖ ^ 2 at h
      rwa [hsum_eq_vseq] at h
  have hv_gap : ∀ n y, y ∈ S →
      f y - ∑ k ∈ Finset.range n, c k * ‖y - vseq k‖ ^ 2 ≤
        f (vseq n) - ∑ k ∈ Finset.range n, c k * ‖vseq n - vseq k‖ ^ 2 + del n :=
    fun n y hy ↦ by
      have h := (seq n).2.2.2.2 y hy
      change f y - ∑ k ∈ Finset.range n, c k * ‖y - zseq n k‖ ^ 2 ≤
        f (vseq n) - ∑ k ∈ Finset.range n, c k * ‖vseq n - zseq n k‖ ^ 2 + del n at h
      rwa [hsum_eq_vseq, hsum_eq_vseq] at h
  have hstep_le : ∀ n, c n * ‖vseq (n + 1) - vseq n‖ ^ 2 ≤ del n := fun n ↦ by
    have hmon := (hstep n (seq n)).2.2.2.2
    change f (vseq n) - ∑ k ∈ Finset.range n, c k * ‖vseq n - zseq n k‖ ^ 2 ≤
      f (vseq (n + 1)) - ∑ k ∈ Finset.range (n + 1), c k * ‖vseq (n + 1) - zseq (n + 1) k‖ ^ 2
      at hmon
    rw [hsum_eq_vseq n (vseq n), hsum_eq_vseq (n + 1) (vseq (n + 1)), Finset.sum_range_succ] at hmon
    linarith [hv_gap n (vseq (n + 1)) (hv_mem (n + 1))]
  have hv_step : ∀ n, ‖vseq (n + 1) - vseq n‖ ≤ (δ / 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hsq : c n * ‖vseq (n + 1) - vseq n‖ ^ 2 ≤ del n := hstep_le n
    have hcn : c n = 4 * ε / δ ^ 2 * (1 / 2 : ℝ) ^ n := by dsimp [c, w]; rw [pow_succ']; ring
    have hdn : del n = ε * ((1 / 2 : ℝ) ^ n) ^ 3 := by
      dsimp [del]
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]
    rw [hcn, hdn] at hsq
    have hfac_pos : 0 < 4 * ε / δ ^ 2 * (1 / 2 : ℝ) ^ n := by positivity
    have hbound : ‖vseq (n + 1) - vseq n‖ ^ 2 ≤ ((δ / 2) * (1 / 2 : ℝ) ^ n) ^ 2 := by
      have hmul : (4 * ε / δ ^ 2 * (1 / 2 : ℝ) ^ n) * ((δ / 2) * (1 / 2 : ℝ) ^ n) ^ 2 =
          ε * ((1 / 2 : ℝ) ^ n) ^ 3 := by field_simp [hδ.ne']; ring
      nlinarith [hsq, hmul, hfac_pos]
    nlinarith [norm_nonneg (vseq (n + 1) - vseq n),
      show (0 : ℝ) ≤ (δ / 2) * (1 / 2 : ℝ) ^ n by positivity, hbound]
  have hcauchy : CauchySeq vseq :=
    cauchySeq_of_le_geometric (1 / 2) (δ / 2) (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]; exact hv_step n
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hvS : v ∈ S := hS.mem_of_tendsto hv_lim (Eventually.of_forall hv_mem)
  have htail_bound : ∀ n, ‖v - vseq n‖ ≤ δ * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hfin : ∀ k : ℕ, ‖vseq (n + k) - vseq n‖ ≤ δ * (1 / 2 : ℝ) ^ n := fun k ↦ by
      have htri : ∀ j : ℕ, ‖vseq (n + j) - vseq n‖ ≤
          ∑ i ∈ Finset.range j, (δ / 2) * (1 / 2 : ℝ) ^ (n + i) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ]
          have h1 : ‖vseq (n + (j + 1)) - vseq n‖ ≤
              ‖vseq (n + j) - vseq n‖ + ‖vseq (n + (j + 1)) - vseq (n + j)‖ := by
            have heq : vseq (n + (j + 1)) - vseq n =
                (vseq (n + j) - vseq n) + (vseq (n + (j + 1)) - vseq (n + j)) := by abel
            rw [heq]; exact norm_add_le _ _
          have h2 : ‖vseq (n + (j + 1)) - vseq (n + j)‖ ≤ (δ / 2) * (1 / 2 : ℝ) ^ (n + j) := by
            simpa [Nat.add_assoc] using hv_step (n + j)
          linarith
      have hgeo : ∑ i ∈ Finset.range k, (δ / 2) * (1 / 2 : ℝ) ^ (n + i) ≤ δ * (1 / 2 : ℝ) ^ n := by
        have hfact : ∑ i ∈ Finset.range k, (δ / 2) * (1 / 2 : ℝ) ^ (n + i) =
            (δ / 2) * (1 / 2 : ℝ) ^ n * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
        rw [hfact]
        have hs : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ 2 := by
          rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num)]
          have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
          rw [heq]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
        have hnn : 0 ≤ (δ / 2) * (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
      exact (htri k).trans hgeo
    have ht : Tendsto (fun k ↦ ‖vseq (n + k) - vseq n‖) atTop (𝓝 ‖v - vseq n‖) := by
      have h1 : Tendsto (fun k ↦ vseq (n + k)) atTop (𝓝 v) :=
        (hv_lim.comp (tendsto_add_atTop_nat n)).congr fun k ↦ by
          change vseq (k + n) = vseq (n + k); rw [Nat.add_comm]
      exact (h1.sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (Eventually.of_forall hfin)
  have hdist_x₀ : ∀ n, ‖vseq n - x₀‖ ≤ δ := fun n ↦ by
    have h0 : vseq 0 = x₀ := rfl
    have hfin : ∀ j : ℕ, ‖vseq j - vseq 0‖ ≤ δ := fun j ↦ by
      have htri : ∀ m : ℕ, ‖vseq m - vseq 0‖ ≤
          ∑ i ∈ Finset.range m, (δ / 2) * (1 / 2 : ℝ) ^ i := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have heq : vseq (m + 1) - vseq 0 =
              (vseq m - vseq 0) + (vseq (m + 1) - vseq m) := by abel
          linarith [heq ▸ norm_add_le (vseq m - vseq 0) (vseq (m + 1) - vseq m), hv_step m]
      have hgeo : ∑ i ∈ Finset.range j, (δ / 2) * (1 / 2 : ℝ) ^ i ≤ δ := by
        rw [← Finset.mul_sum]
        have hs : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
          rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num)]
          have heq : ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ j := by ring
          rw [heq]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity]
        nlinarith
      exact (htri j).trans hgeo
    rw [← h0]; exact hfin n
  have hsumm_sq : ∀ y : H, Summable (fun n ↦ c n * ‖y - vseq n‖ ^ 2) := fun y ↦
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc_pos n).le (sq_nonneg _))
      (fun n ↦ by
        have hbd : ‖y - vseq n‖ ≤ ‖y - x₀‖ + δ := by
          have heq : y - vseq n = (y - x₀) - (vseq n - x₀) := by abel
          rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hdist_x₀ n])
        have hsq : ‖y - vseq n‖ ^ 2 ≤ (‖y - x₀‖ + δ) ^ 2 := by
          nlinarith [norm_nonneg (y - vseq n), hbd]
        exact mul_le_mul_of_nonneg_left hsq (hc_pos n).le)
      (hc_summ.mul_right _)
  have hsumm_lin : ∀ y : H, Summable (fun n ↦ c n * ‖y - vseq n‖) := fun y ↦
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc_pos n).le (norm_nonneg _))
      (fun n ↦ by
        have hbd : ‖y - vseq n‖ ≤ ‖y - x₀‖ + δ := by
          have heq : y - vseq n = (y - x₀) - (vseq n - x₀) := by abel
          rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hdist_x₀ n])
        exact mul_le_mul_of_nonneg_left hbd (hc_pos n).le)
      (hc_summ.mul_right _)
  have htsum_sq_le : (∑' n, c n * ‖v - vseq n‖ ^ 2) ≤ 5 * ε := by
    have hpt : ∀ n, c n * ‖v - vseq n‖ ^ 2 ≤ (4 * ε) * (1 / 8 : ℝ) ^ n := fun n ↦ by
      have h1 : ‖v - vseq n‖ ^ 2 ≤ (δ * (1 / 2 : ℝ) ^ n) ^ 2 := by
        nlinarith [norm_nonneg (v - vseq n), htail_bound n]
      have h2 := mul_le_mul_of_nonneg_left h1 (hc_pos n).le
      have h3 : c n * (δ * (1 / 2 : ℝ) ^ n) ^ 2 = (4 * ε) * (1 / 8 : ℝ) ^ n := by
        dsimp [c, w]; rw [pow_succ']
        have h8 : ((1 / 2 : ℝ) ^ n) ^ 3 = (1 / 8 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num
        rw [← h8]; field_simp [hδ.ne']; ring
      linarith
    have hsum8 := hasSum_eighth_pow_pd.mul_left (4 * ε)
    have hle := (hsumm_sq v).tsum_le_tsum hpt hsum8.summable
    rw [hsum8.tsum_eq] at hle; linarith
  have htsum_lin_le : (∑' n, c n * ‖v - vseq n‖) ≤ 7 * ε / δ := by
    let r : ℝ := Real.sqrt (5 * ε / w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 5 * ε / w := Real.sq_sqrt (by positivity)
    have hpt : ∀ n, c n * ‖v - vseq n‖ ≤
        (1 / (2 * r)) * (c n * ‖v - vseq n‖ ^ 2 + r ^ 2 * c n) := fun n ↦ by
      have ham : 2 * r * ‖v - vseq n‖ ≤ ‖v - vseq n‖ ^ 2 + r ^ 2 := by
        nlinarith [sq_nonneg (‖v - vseq n‖ - r)]
      have hmul := mul_le_mul_of_nonneg_left ham (hc_pos n).le
      have hd := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (2 * r))
      have hl : 1 / (2 * r) * (c n * (2 * r * ‖v - vseq n‖)) = c n * ‖v - vseq n‖ := by
        field_simp [hr_pos.ne']
      linarith
    have hle := (hsumm_lin v).tsum_le_tsum hpt
      (((hsumm_sq v).add (hc_summ.mul_left (r ^ 2))).mul_left (1 / (2 * r)))
    rw [tsum_mul_left, (hsumm_sq v).tsum_add (hc_summ.mul_left (r ^ 2)),
      tsum_mul_left, hc_tsum, hr_sq] at hle
    have hsimp : 5 * ε / w * w = 5 * ε := by field_simp [hw_pos.ne']
    rw [hsimp] at hle
    have hsq_bd : ((1 / (2 * r)) * (5 * ε + 5 * ε)) ^ 2 ≤ (7 * ε / δ) ^ 2 := by
      have h1 : ((1 / (2 * r)) * (5 * ε + 5 * ε)) ^ 2 = 25 * ε ^ 2 / r ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [h1, hr_sq]
      have h2 : 25 * ε ^ 2 / (5 * ε / w) = 40 * (ε / δ) ^ 2 := by
        dsimp [w]; field_simp [hε.ne', hδ.ne']; ring
      rw [h2]
      have h3 : (7 * ε / δ) ^ 2 = 49 * (ε / δ) ^ 2 := by ring
      rw [h3]; nlinarith [sq_nonneg (ε / δ)]
    have hnn_l : 0 ≤ ∑' n, c n * ‖v - vseq n‖ :=
      tsum_nonneg fun n ↦ mul_nonneg (hc_pos n).le (norm_nonneg _)
    have hnn_mid : 0 ≤ (1 / (2 * r)) * (5 * ε + 5 * ε) := by positivity
    have hmid : (∑' n, c n * ‖v - vseq n‖) ≤ (1 / (2 * r)) * (5 * ε + 5 * ε) := by
      have : (∑' n, c n * ‖v - vseq n‖ ^ 2) + 5 * ε ≤ 5 * ε + 5 * ε := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 * r))
      linarith
    have hmid2 : (1 / (2 * r)) * (5 * ε + 5 * ε) ≤ 7 * ε / δ := by
      nlinarith [hsq_bd, hnn_mid, show 0 ≤ 7 * ε / δ by positivity]
    exact hmid.trans hmid2
  have hf_ge : f x₀ ≤ f v := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hev_f : ∀ᶠ n in atTop, f (vseq n) < f v + η :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vseq hv_lim
        (Eventually.of_forall hv_mem)).eventually (hf v hvS (f v + η) (by linarith))
    obtain ⟨n, hn⟩ := hev_f.exists
    have hSn_nn : 0 ≤ ∑ k ∈ Finset.range n, c k * ‖vseq n - vseq k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_pos k).le (sq_nonneg _)
    linarith [hv_x₀ n, hn, hSn_nn]
  have hmax : ∀ y ∈ S,
      f y - (∑' n, c n * ‖y - vseq n‖ ^ 2) ≤ f v - (∑' n, c n * ‖v - vseq n‖ ^ 2) := by
    intro y hy
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have htend_part : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k * ‖v - vseq k‖ ^ 2)
        atTop (𝓝 (∑' k, c k * ‖v - vseq k‖ ^ 2)) := (hsumm_sq v).hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (htend_part.eventually (Ioi_mem_nhds
      (show (∑' k, c k * ‖v - vseq k‖ ^ 2) - η / 4 < _ by linarith))).exists
    have hSN_cont : Continuous (fun x : H ↦ ∑ k ∈ Finset.range N, c k * ‖x - vseq k‖ ^ 2) :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
    have hev_SN : ∀ᶠ n in atTop,
        (∑ k ∈ Finset.range N, c k * ‖v - vseq k‖ ^ 2) - η / 4 <
          ∑ k ∈ Finset.range N, c k * ‖vseq n - vseq k‖ ^ 2 :=
      (hSN_cont.tendsto v |>.comp hv_lim).eventually (Ioi_mem_nhds (by linarith))
    have hev_f : ∀ᶠ n in atTop, f (vseq n) < f v + η / 4 :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vseq hv_lim
        (Eventually.of_forall hv_mem)).eventually (hf v hvS (f v + η / 4) (by linarith))
    have hdel_lim : Tendsto del atTop (𝓝 0) := by
      simpa [del] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ 1 / 8) (by norm_num)).const_mul ε
    have hev_del : ∀ᶠ n in atTop, del n < η / 4 :=
      hdel_lim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨n, hnN, h1, h2, h3⟩ :=
      ((eventually_ge_atTop N).and (hev_SN.and (hev_f.and hev_del))).exists
    have hSn_le_tsum : ∑ k ∈ Finset.range n, c k * ‖y - vseq k‖ ^ 2 ≤
        ∑' k, c k * ‖y - vseq k‖ ^ 2 :=
      (hsumm_sq y).sum_le_tsum _ fun k _ ↦ mul_nonneg (hc_pos k).le (sq_nonneg _)
    have hSN_le_Sn : ∑ k ∈ Finset.range N, c k * ‖vseq n - vseq k‖ ^ 2 ≤
        ∑ k ∈ Finset.range n, c k * ‖vseq n - vseq k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
        fun k _ _ ↦ mul_nonneg (hc_pos k).le (sq_nonneg _)
    linarith [hv_gap n y hy, hSn_le_tsum, hSN_le_Sn, hN, h1, h2, h3]
  have h0_eq : vseq 0 = x₀ := rfl
  refine ⟨v, vseq, hvS, hv_mem, by simpa [h0_eq] using htail_bound 0, htail_bound, hdist_x₀,
    hf_ge, hc_summ, hc_tsum, hsumm_sq, hsumm_lin, htsum_sq_le, htsum_lin_le, hmax⟩

end QuadraticBorweinPreiss

/-! ## Causal `L²` Path Space, Quadratic Penalty Functional & Viscosity Comparison -/

section L2PathPenalization

/-- Square-integrable path space `L²([0, T], ℝ)` with Lebesgue measure. -/
abbrev PathL2 (T : ℝ) := Lp ℝ 2 (volume.restrict (Set.Icc 0 T))

/-- Augmented causal Hilbert space `ℝ × ℝ × L²([0, T], ℝ)` with the `L²` product norm:
`‖(t, x, η)‖² = t² + x² + ‖η‖²_{L²[0, T]}`. -/
abbrev StatePathL2 (T : ℝ) := WithLp 2 (ℝ × WithLp 2 (ℝ × PathL2 T))

/-- Time component `t` of `z = (t, x, η) ∈ StatePathL2 T`. -/
abbrev spT {T : ℝ} (z : StatePathL2 T) : ℝ := WithLp.fst z

/-- Current state component `x` of `z = (t, x, η) ∈ StatePathL2 T`. -/
abbrev spX {T : ℝ} (z : StatePathL2 T) : ℝ := WithLp.fst (WithLp.snd z)

/-- Stopped path history component `η ∈ L²([0, T])` of `z = (t, x, η) ∈ StatePathL2 T`. -/
abbrev spH {T : ℝ} (z : StatePathL2 T) : PathL2 T := WithLp.snd (WithLp.snd z)

/-- Construct an element of `StatePathL2 T`. -/
def mkStatePathL2 {T : ℝ} (t x : ℝ) (η : PathL2 T) : StatePathL2 T :=
  WithLp.toLp 2 (t, WithLp.toLp 2 (x, η))

lemma statePathL2_norm_sq {T : ℝ} (z : StatePathL2 T) :
    ‖z‖ ^ 2 = (spT z) ^ 2 + (spX z) ^ 2 + ‖spH z‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 z
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.snd z)
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  change ‖z‖ ^ 2 = (spT z) ^ 2 + ‖WithLp.snd z‖ ^ 2 at h1
  change ‖WithLp.snd z‖ ^ 2 = (spX z) ^ 2 + ‖spH z‖ ^ 2 at h2
  linarith

lemma statePathL2_sub_norm_sq {T : ℝ} (z₁ z₂ : StatePathL2 T) :
    ‖z₁ - z₂‖ ^ 2 = (spT z₁ - spT z₂) ^ 2 + (spX z₁ - spX z₂) ^ 2 + ‖spH z₁ - spH z₂‖ ^ 2 := by
  simpa [spT, spX, spH] using statePathL2_norm_sq (z₁ - z₂)

lemma continuous_spT {T : ℝ} : Continuous (spT (T := T)) :=
  WithLp.continuous_fst 2 ℝ (WithLp 2 (ℝ × PathL2 T))
lemma continuous_spX {T : ℝ} : Continuous (spX (T := T)) :=
  (WithLp.continuous_fst 2 ℝ (PathL2 T)).comp (WithLp.continuous_snd 2 ℝ (WithLp 2 (ℝ × PathL2 T)))
lemma continuous_spH {T : ℝ} : Continuous (spH (T := T)) :=
  (WithLp.continuous_snd 2 ℝ (PathL2 T)).comp (WithLp.continuous_snd 2 ℝ (WithLp 2 (ℝ × PathL2 T)))

lemma tailIndL2_memLp (T t : ℝ) :
    MemLp ((Set.Icc t T).indicator fun _ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc 0 T)) :=
  memLp_indicator_const 2 measurableSet_Icc (1 : ℝ)
    (Or.inr (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top)))

/-- Clean indicator function `𝟙_{[t, T]}` in `PathL2 T`. -/
def tailInd (T t : ℝ) : PathL2 T :=
  (tailIndL2_memLp T t).toLp ((Set.Icc t T).indicator fun _ ↦ (1 : ℝ))

lemma norm_sq_tailInd {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖tailInd T t‖ ^ 2 = T - t := by
  have h1 : ‖tailInd T t‖ ^ 2 =
      ∫ s in Set.Icc 0 T, ((Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(tailIndL2_memLp T t).coeFn_toLp] with s hs
    change @inner ℝ _ _ (((tailIndL2_memLp T t).toLp _) s) (((tailIndL2_memLp T t).toLp _) s) = _
    rw [hs]; simp [pow_two]
  rw [h1]
  have hsq : ∀ s : ℝ, ((Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s) ^ 2 =
      (Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s := fun s ↦ by
    by_cases hs : s ∈ Set.Icc t T <;> simp [hs]
  simp_rw [hsq, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_left ht.1)]
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul, mul_one]

lemma norm_sub_tailInd_eq {T t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    ‖tailInd T t - tailInd T s‖ = Real.sqrt |t - s| := by
  have hsq : ‖tailInd T t - tailInd T s‖ ^ 2 = |t - s| := by
    have h1 : ‖tailInd T t - tailInd T s‖ ^ 2 =
        ∫ r in Set.Icc 0 T, ((Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) r -
          (Set.Icc s T).indicator (fun _ ↦ (1 : ℝ)) r) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (tailInd T t) (tailInd T s),
        (tailIndL2_memLp T t).coeFn_toLp,
        (tailIndL2_memLp T s).coeFn_toLp] with r hsub hrt hrs
      rw [hsub, Pi.sub_apply]
      change @inner ℝ _ _ (((tailIndL2_memLp T t).toLp _) r - ((tailIndL2_memLp T s).toLp _) r)
        (((tailIndL2_memLp T t).toLp _) r - ((tailIndL2_memLp T s).toLp _) r) = _
      rw [hrt, hrs]; simp [pow_two]
    rw [h1]
    rcases le_total t s with hts | hst
    · have hpt : ∀ r ∈ Set.Icc 0 T,
          ((Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) r -
            (Set.Icc s T).indicator (fun _ ↦ (1 : ℝ)) r) ^ 2 =
          (Set.Ico t s).indicator (fun _ ↦ (1 : ℝ)) r := fun r hr ↦ by
        by_cases hrt : r < t
        · simp [Set.Icc, Set.Ico, not_le_of_gt hrt, not_le_of_gt (hrt.trans_le hts)]
        · push Not at hrt
          by_cases hrs : r < s
          · simp [Set.Icc, Set.Ico, hrt, hr.2, not_le_of_gt hrs, hrs]
          · push Not at hrs; simp [Set.Icc, Set.Ico, hrt, hrs, hr.2, not_lt_of_ge hrs]
      rw [setIntegral_congr_fun measurableSet_Icc hpt,
        integral_indicator measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ht.1 hs.2))]
      rw [setIntegral_const, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hts), smul_eq_mul, mul_one,
        abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    · have hpt : ∀ r ∈ Set.Icc 0 T,
          ((Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) r -
            (Set.Icc s T).indicator (fun _ ↦ (1 : ℝ)) r) ^ 2 =
          (Set.Ico s t).indicator (fun _ ↦ (1 : ℝ)) r := fun r hr ↦ by
        by_cases hrs : r < s
        · simp [Set.Icc, Set.Ico, not_le_of_gt hrs, not_le_of_gt (hrs.trans_le hst)]
        · push Not at hrs
          by_cases hrt : r < t
          · simp [Set.Icc, Set.Ico, hrs, hr.2, not_le_of_gt hrt, hrt]
          · push Not at hrt; simp [Set.Icc, Set.Ico, hrs, hrt, hr.2, not_lt_of_ge hrt]
      rw [setIntegral_congr_fun measurableSet_Icc hpt,
        integral_indicator measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc hs.1 ht.2))]
      rw [setIntegral_const, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Closed causal cone inside `StatePathL2 T`: triples `(t, x, η)` with `t ∈ [0, T]` and
`η(s) = x` a.e. on `[t, T]`. -/
def causalL2 (T : ℝ) : Set (StatePathL2 T) :=
  { z | spT z ∈ Set.Icc 0 T ∧
    ∀ᵐ s ∂(volume.restrict (Set.Icc (spT z) T)), (spH z : ℝ → ℝ) s = spX z }

/-- `causalL2 T` is closed in the Hilbert space `StatePathL2 T`. -/
theorem isClosed_causalL2 {T : ℝ} (hT : 0 ≤ T) : IsClosed (causalL2 T) := by
  refine isSeqClosed_iff_isClosed.mp fun zs z hzs hlim ↦ ?_
  have ht_lim : Tendsto (fun k ↦ spT (zs k)) atTop (𝓝 (spT z)) :=
    (continuous_spT.tendsto z).comp hlim
  have hx_lim : Tendsto (fun k ↦ spX (zs k)) atTop (𝓝 (spX z)) :=
    (continuous_spX.tendsto z).comp hlim
  have hη_lim : Tendsto (fun k ↦ spH (zs k)) atTop (𝓝 (spH z)) :=
    (continuous_spH.tendsto z).comp hlim
  have ht_mem : spT z ∈ Set.Icc 0 T :=
    isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun k ↦ (hzs k).1)
  refine ⟨ht_mem, ?_⟩
  have hfin_ind : ∀ a : ℝ, volume.restrict (Set.Icc 0 T) (Set.Icc a T) ≠ ⊤ := fun a ↦
    ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top)
  have hioo : ∀ m : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Icc (spT z + 1 / (m + 1 : ℝ)) T)),
      (spH z : ℝ → ℝ) s = spX z := fun m ↦ by
    set a := spT z + 1 / (m + 1 : ℝ)
    by_cases haT : T < a
    · simp [Set.Icc_eq_empty_of_lt haT]
    · push Not at haT
      have ha0 : 0 ≤ a := by
        dsimp [a]
        have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
        linarith [ht_mem.1, hpos]
      let ind_fn : PathL2 T :=
        ((Lp.memLp (spH z)).indicator measurableSet_Icc).toLp
          ((Set.Icc a T).indicator (spH z : ℝ → ℝ))
      let c_z : PathL2 T :=
        (memLp_indicator_const 2 measurableSet_Icc (spX z) (Or.inr (hfin_ind a))).toLp
          ((Set.Icc a T).indicator fun _ ↦ spX z)
      have hzero : ‖c_z - ind_fn‖ = 0 := by
        have hle_eps : ∀ ε > 0, ‖c_z - ind_fn‖ ≤ ε := fun ε hε ↦ by
          have hev_t : ∀ᶠ k in atTop, spT (zs k) ≤ a :=
            ht_lim.eventually (Iic_mem_nhds (by
              dsimp [a]; linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity]))
          have hscale_pos : 0 < Real.sqrt (T + 1) := Real.sqrt_pos.mpr (by linarith)
          have hev_x : ∀ᶠ k in atTop,
              |spX (zs k) - spX z| < ε / (2 * Real.sqrt (T + 1)) := by
            have hr : 0 < ε / (2 * Real.sqrt (T + 1)) := by positivity
            filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds (spX z) hr)] with k hk
            simpa [Metric.mem_ball, Real.dist_eq] using hk
          have hev_η : ∀ᶠ k in atTop, ‖spH (zs k) - spH z‖ < ε / 2 := by
            have hr : 0 < ε / 2 := by linarith
            filter_upwards [hη_lim.eventually (Metric.ball_mem_nhds (spH z) hr)] with k hk
            simpa [Metric.mem_ball, dist_eq_norm] using hk
          obtain ⟨k, hkt, hkx, hkη⟩ := (hev_t.and (hev_x.and hev_η)).exists
          let ind_k : PathL2 T :=
            ((Lp.memLp (spH (zs k))).indicator measurableSet_Icc).toLp
              ((Set.Icc a T).indicator (spH (zs k) : ℝ → ℝ))
          let c_k : PathL2 T :=
            (memLp_indicator_const 2 measurableSet_Icc (spX (zs k)) (Or.inr (hfin_ind a))).toLp
              ((Set.Icc a T).indicator fun _ ↦ spX (zs k))
          have hck_eq : c_k = ind_k := by
            apply Lp.ext
            have hsub_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a T)),
                (spH (zs k) : ℝ → ℝ) s = spX (zs k) :=
              ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left hkt) (hzs k).2
            rw [ae_restrict_iff' measurableSet_Icc] at hsub_ae
            filter_upwards [(memLp_indicator_const 2 measurableSet_Icc (spX (zs k))
                (Or.inr (hfin_ind a))).coeFn_toLp,
              ((Lp.memLp (spH (zs k))).indicator measurableSet_Icc).coeFn_toLp,
              ae_restrict_of_ae hsub_ae] with s h1 h2 h3
            rw [h1, h2]
            by_cases hs : s ∈ Set.Icc a T
            · simp [hs, h3 hs]
            · simp [hs]
          have htri : ‖c_z - ind_fn‖ ≤ ‖c_z - c_k‖ + ‖ind_k - ind_fn‖ := by
            rw [hck_eq]
            have heq : c_z - ind_fn = (c_z - ind_k) + (ind_k - ind_fn) := by abel
            rw [heq]; exact norm_add_le _ _
          have hd1 : ‖c_z - c_k‖ ≤ |spX (zs k) - spX z| * Real.sqrt (T + 1) := by
            have heq_smul : c_z - c_k = (spX z - spX (zs k)) • tailInd T a := by
              apply Lp.ext
              filter_upwards [Lp.coeFn_sub c_z c_k,
                Lp.coeFn_smul (spX z - spX (zs k)) (tailInd T a),
                (memLp_indicator_const 2 measurableSet_Icc (spX z)
                  (Or.inr (hfin_ind a))).coeFn_toLp,
                (memLp_indicator_const 2 measurableSet_Icc (spX (zs k))
                  (Or.inr (hfin_ind a))).coeFn_toLp,
                (tailIndL2_memLp T a).coeFn_toLp] with s hs hsm h1 h2 h3
              rw [hs, hsm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              dsimp only [c_z, c_k, tailInd]
              rw [h1, h2, h3]
              by_cases hmem : s ∈ Set.Icc a T <;> simp [hmem]
            rw [heq_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
            have hnt : ‖tailInd T a‖ ≤ Real.sqrt (T + 1) := by
              have hsq := norm_sq_tailInd (T := T) (t := a) ⟨ha0, haT⟩
              rw [← Real.sqrt_sq (norm_nonneg (tailInd T a))]
              exact Real.sqrt_le_sqrt (by linarith)
            exact mul_le_mul_of_nonneg_left hnt (abs_nonneg _)
          have hd2 : ‖ind_k - ind_fn‖ ≤ ‖spH (zs k) - spH z‖ := by
            have hsq : ‖ind_k - ind_fn‖ ^ 2 ≤ ‖spH (zs k) - spH z‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                L2.inner_def, L2.inner_def]
              have h1 : ∫ s in Set.Icc 0 T,
                  @inner ℝ _ _ ((ind_k - ind_fn : PathL2 T) s) ((ind_k - ind_fn : PathL2 T) s) =
                ∫ s in Set.Icc 0 T, (Set.Icc a T).indicator
                  (fun r ↦ ((spH (zs k) - spH z : PathL2 T) r) ^ 2) s := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub ind_k ind_fn,
                  ((Lp.memLp (spH (zs k))).indicator measurableSet_Icc).coeFn_toLp,
                  ((Lp.memLp (spH z)).indicator measurableSet_Icc).coeFn_toLp,
                  Lp.coeFn_sub (spH (zs k)) (spH z)] with s hs h1 h2 h3
                have hl : (ind_k - ind_fn : PathL2 T) s =
                    (Set.Icc a T).indicator (spH (zs k) : ℝ → ℝ) s -
                    (Set.Icc a T).indicator (spH z : ℝ → ℝ) s := by
                  rw [hs, Pi.sub_apply]; dsimp only [ind_k, ind_fn]; rw [h1, h2]
                rw [hl]
                by_cases hmem : s ∈ Set.Icc a T
                · simp only [Set.indicator_of_mem hmem, real_inner_self_eq_norm_sq,
                    Real.norm_eq_abs, sq_abs]
                  have hr : ((spH (zs k) - spH z : PathL2 T) s) =
                      (spH (zs k) : ℝ → ℝ) s - (spH z : ℝ → ℝ) s := by
                    rw [h3, Pi.sub_apply]
                  rw [hr]
                · simp [hmem]
              have h2 : ∫ s in Set.Icc 0 T,
                  @inner ℝ _ _ ((spH (zs k) - spH z : PathL2 T) s)
                    ((spH (zs k) - spH z : PathL2 T) s) =
                ∫ s in Set.Icc 0 T, ((spH (zs k) - spH z : PathL2 T) s) ^ 2 :=
                integral_congr_ae (Eventually.of_forall fun s ↦ by simp [pow_two])
              rw [h1, h2]
              refine integral_mono_ae
                (((Lp.memLp (spH (zs k) - spH z)).integrable_sq).indicator measurableSet_Icc)
                (Lp.memLp (spH (zs k) - spH z)).integrable_sq ?_
              exact Eventually.of_forall fun s ↦ by
                by_cases hmem : s ∈ Set.Icc a T <;> simp [hmem, sq_nonneg]
            nlinarith [norm_nonneg (ind_k - ind_fn), norm_nonneg (spH (zs k) - spH z), hsq]
          have hd1' : |spX (zs k) - spX z| * Real.sqrt (T + 1) < ε / 2 := by
            have := mul_lt_mul_of_pos_right hkx hscale_pos
            have hsimp : ε / (2 * Real.sqrt (T + 1)) * Real.sqrt (T + 1) = ε / 2 := by
              field_simp [hscale_pos.ne']
            linarith
          linarith [htri, hd1, hd2, hd1', hkη]
        exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε)
          (norm_nonneg _)
      have heq_lp : c_z = ind_fn := sub_eq_zero.mp (norm_eq_zero.mp hzero)
      have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          (Set.Icc a T).indicator (fun _ ↦ spX z) s =
            (Set.Icc a T).indicator (spH z : ℝ → ℝ) s := by
        filter_upwards [(memLp_indicator_const 2 measurableSet_Icc (spX z)
            (Or.inr (hfin_ind a))).coeFn_toLp,
          ((Lp.memLp (spH z)).indicator measurableSet_Icc).coeFn_toLp] with s h1 h2
        rw [← h1, ← h2]
        exact congrFun (congrArg (fun f : PathL2 T ↦ (f : ℝ → ℝ)) heq_lp) s
      have hae' := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ha0) hae
      rw [ae_restrict_iff' measurableSet_Icc] at hae' ⊢
      filter_upwards [hae'] with s hs hmem
      have h := hs hmem
      simp only [Set.indicator_of_mem hmem] at h
      exact h.symm
  have hae_ioo : ∀ᵐ s ∂(volume.restrict (Set.Ioc (spT z) T)), (spH z : ℝ → ℝ) s = spX z := by
    have hsub : Set.Ioc (spT z) T ⊆ ⋃ m : ℕ, Set.Icc (spT z + 1 / (m + 1 : ℝ)) T := fun s hs ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hs.1)
      exact mem_iUnion.mpr ⟨m, by linarith, hs.2⟩
    have hnull : volume (Set.Ioc (spT z) T ∩ { s | (spH z : ℝ → ℝ) s ≠ spX z }) = 0 := by
      let B : ℕ → Set ℝ := fun m ↦
        Set.Icc (spT z + 1 / (m + 1 : ℝ)) T ∩ { s | (spH z : ℝ → ℝ) s ≠ spX z }
      have hB : ∀ m : ℕ, volume (B m) = 0 := fun m ↦ by
        have := hioo m
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at this
        simpa [B, Set.inter_comm] using this
      refine measure_mono_null (t := ⋃ m : ℕ, B m) (fun s ⟨hs1, hs2⟩ ↦ ?_)
        (measure_iUnion_null hB)
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hsub hs1)
      exact mem_iUnion.mpr ⟨m, hm, hs2⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    simpa [Set.inter_comm] using hnull
  have hsing : volume ({spT z} : Set ℝ) = 0 := Real.volume_singleton
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null
    (t := {spT z} ∪ (Set.Ioc (spT z) T ∩ { s | (spH z : ℝ → ℝ) s ≠ spX z }))
    (fun s ⟨hs1, hs2⟩ ↦ ?_) (measure_union_null hsing ?_)
  · by_cases heq : s = spT z
    · exact Or.inl heq
    · exact Or.inr ⟨⟨lt_of_le_of_ne hs2.1 (Ne.symm heq), hs2.2⟩, hs1⟩
  · rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae_ioo
    simpa [Set.inter_comm] using hae_ioo

open scoped Classical in
/-- Squared `L²([0, T])` distance from `stopPath t ω` to `η : PathL2 T`, returning `0` if
`stopPath t ω ∉ L²([0, T])` so that Dupire calculus holds unconditionally for ALL `ω : ℝ → ℝ`. -/
def safeStopL2Sq (T : ℝ) (η : PathL2 T) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  if h : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) then
    ‖h.toLp (stopPath t ω) - η‖ ^ 2
  else 0

lemma safeStopL2Sq_nonneg (T : ℝ) (η : PathL2 T) (t : ℝ) (ω : ℝ → ℝ) :
    0 ≤ safeStopL2Sq T η t ω := by
  classical
  unfold safeStopL2Sq; split_ifs <;> positivity

lemma safeStopL2Sq_of_memLp {T t : ℝ} {η : PathL2 T} {ω : ℝ → ℝ}
    (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    safeStopL2Sq T η t ω = ‖hω.toLp (stopPath t ω) - η‖ ^ 2 := by
  classical
  unfold safeStopL2Sq; simp [hω]

lemma safeStopL2Sq_of_not_memLp {T t : ℝ} {η : PathL2 T} {ω : ℝ → ℝ}
    (hω : ¬MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    safeStopL2Sq T η t ω = 0 := by
  classical
  unfold safeStopL2Sq; simp [hω]

lemma isNonAnticipative_safeStopL2Sq (T : ℝ) (η : PathL2 T) :
    IsNonAnticipative T (safeStopL2Sq T η) :=
  fun t ht ω ω' h ↦ by
    have hsp_ae : stopPath t ω =ᵐ[volume.restrict (Set.Icc 0 T)] stopPath t ω' := by
      change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), stopPath t ω s = stopPath t ω' s
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun s hs ↦ ?_
      exact h (min s t) ⟨le_min hs.1 ht.1, min_le_right _ _⟩
    by_cases hm : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))
    · have hm' : MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) := hm.ae_eq hsp_ae
      rw [safeStopL2Sq_of_memLp hm, safeStopL2Sq_of_memLp hm']
      have hlp : hm.toLp (stopPath t ω) = hm'.toLp (stopPath t ω') := by
        apply Lp.ext
        filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp, hsp_ae] with s h1 h2 h3
        rw [h1, h2, h3]
      rw [hlp]
    · have hm' : ¬MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) :=
        fun h' ↦ hm (h'.ae_eq hsp_ae.symm)
      rw [safeStopL2Sq_of_not_memLp hm, safeStopL2Sq_of_not_memLp hm']

lemma memLp_stopPath_bumpPath_iff (T t h : ℝ) (ω : ℝ → ℝ) :
    MemLp (stopPath t (bumpPath t h ω)) 2 (volume.restrict (Set.Icc 0 T)) ↔
      MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) := by
  have heq_ae : stopPath t (bumpPath t h ω) =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun s ↦ stopPath t ω s + h * (Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s := by
    change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      stopPath t (bumpPath t h ω) s =
        stopPath t ω s + h * (Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs ↦ ?_
    unfold stopPath bumpPath
    by_cases hst : t ≤ s
    · simp [hst, hs.2]
    · simp [hst, min_eq_left (le_of_not_ge hst)]
  have hind : MemLp (fun s ↦ h * (Set.Icc t T).indicator (fun _ ↦ (1 : ℝ)) s) 2
      (volume.restrict (Set.Icc 0 T)) := (tailIndL2_memLp T t).const_mul h
  constructor
  · intro hb
    have hsub := (hb.ae_eq heq_ae).sub hind
    exact hsub.ae_eq (Eventually.of_forall fun s ↦ by dsimp [Pi.sub_apply]; ring)
  · intro hω
    exact (hω.add hind).ae_eq heq_ae.symm

lemma safeStopL2Sq_bumpPath_of_memLp {T t h : ℝ} {η : PathL2 T} {ω : ℝ → ℝ}
    (ht : t ∈ Set.Icc 0 T) (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    safeStopL2Sq T η t (bumpPath t h ω) =
      ‖hω.toLp (stopPath t ω) - η‖ ^ 2 +
        2 * h * @inner ℝ _ _ (hω.toLp (stopPath t ω) - η) (tailInd T t) +
        h ^ 2 * (T - t) := by
  have hbm := (memLp_stopPath_bumpPath_iff T t h ω).mpr hω
  rw [safeStopL2Sq_of_memLp hbm]
  have hlp : hbm.toLp (stopPath t (bumpPath t h ω)) =
      hω.toLp (stopPath t ω) + h • tailInd T t := by
    apply Lp.ext
    filter_upwards [hbm.coeFn_toLp,
      Lp.coeFn_add (hω.toLp (stopPath t ω)) (h • tailInd T t),
      Lp.coeFn_smul h (tailInd T t),
      hω.coeFn_toLp,
      (tailIndL2_memLp T t).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 h5 hs
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
    change _ = _ + h * ((tailIndL2_memLp T t).toLp _) s
    rw [h5]
    unfold stopPath bumpPath
    by_cases hst : t ≤ s
    · simp [hst, hs.2]
    · simp [hst, min_eq_left (le_of_not_ge hst)]
  rw [hlp, show hω.toLp (stopPath t ω) + h • tailInd T t - η =
      (hω.toLp (stopPath t ω) - η) + h • tailInd T t by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_sq_tailInd ht]
  ring

lemma safeStopL2Sq_stopPath_eq {T t h : ℝ} (hh : 0 ≤ h) (η : PathL2 T) (ω : ℝ → ℝ) :
    safeStopL2Sq T η (t + h) (stopPath t ω) = safeStopL2Sq T η t ω := by
  have hsp : stopPath (t + h) (stopPath t ω) = stopPath t ω := by
    ext s; simp only [stopPath, min_assoc, min_eq_right (by linarith : t ≤ t + h)]
  by_cases hm : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))
  · have hm' : MemLp (stopPath (t + h) (stopPath t ω)) 2 (volume.restrict (Set.Icc 0 T)) := by
      rwa [hsp]
    rw [safeStopL2Sq_of_memLp hm', safeStopL2Sq_of_memLp hm]
    have hlp : hm'.toLp (stopPath (t + h) (stopPath t ω)) = hm.toLp (stopPath t ω) := by
      apply Lp.ext
      filter_upwards [hm'.coeFn_toLp, hm.coeFn_toLp] with s h1 h2
      rw [h1, h2, hsp]
    rw [hlp]
  · have hm' : ¬MemLp (stopPath (t + h) (stopPath t ω)) 2 (volume.restrict (Set.Icc 0 T)) := by
      rwa [hsp]
    rw [safeStopL2Sq_of_not_memLp hm', safeStopL2Sq_of_not_memLp hm]

/-- Explicit causal `L²` quadratic penalty functional on `[0, T] × (ℝ → ℝ)`:
`quadPen T c z t ω = ∑' n, c n * ((t - t_n)² + (ω t - x_n)² + safeStopL2Sq T η_n t ω)`. -/
def quadPen (T : ℝ) (c : ℕ → ℝ) (z : ℕ → StatePathL2 T) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  ∑' n, c n * ((t - (z n).fst) ^ 2 + (ω t - (z n).snd.fst) ^ 2 + safeStopL2Sq T ((z n).snd.snd) t ω)

lemma quadPen_nonneg (T : ℝ) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (z : ℕ → StatePathL2 T)
    (t : ℝ) (ω : ℝ → ℝ) : 0 ≤ quadPen T c z t ω :=
  tsum_nonneg fun n ↦ mul_nonneg (hc n)
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (safeStopL2Sq_nonneg _ _ _ _))

lemma quadPen_eq_tsum_norm_sq {T : ℝ} (c : ℕ → ℝ) (z : ℕ → StatePathL2 T)
    {t : ℝ} {ω : ℝ → ℝ} (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    quadPen T c z t ω =
      ∑' n, c n * ‖mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω)) - z n‖ ^ 2 := by
  unfold quadPen
  refine tsum_congr fun n ↦ ?_
  rw [safeStopL2Sq_of_memLp hω, statePathL2_sub_norm_sq]; rfl

lemma isNonAnticipative_quadPen (T : ℝ) (c : ℕ → ℝ) (z : ℕ → StatePathL2 T) :
    IsNonAnticipative T (quadPen T c z) :=
  fun t ht ω ω' h ↦ by
    unfold quadPen
    refine tsum_congr fun n ↦ ?_
    rw [h t ⟨ht.1, le_rfl⟩, isNonAnticipative_safeStopL2Sq T ((z n).snd.snd) t ht ω ω' h]

/-- Exact horizontal and vertical Dupire derivatives of `quadPen T c z`, showing
`quadPen T c z ∈ IsDupireC12 T` unconditionally for every summable nonnegative sequence `c`
and every bounded sequence of centers `z : ℕ → StatePathL2 T`. -/
theorem quadPen_isDupireC12 {T w : ℝ} (_hT : 0 ≤ T) {c : ℕ → ℝ} {z : ℕ → StatePathL2 T}
    (hc_nn : ∀ n, 0 ≤ c n) (hc_sum : HasSum c w)
    (hz_bd : ∃ R : ℝ, ∀ n, ‖z n‖ ≤ R) :
    IsDupireC12 T (quadPen T c z) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ ω,
      HasDupireTimeDeriv (quadPen T c z) t ω (2 * ∑' n, c n * (t - (z n).fst))) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ ω (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))),
      HasDupireSpaceDeriv (quadPen T c z) t ω
        (2 * ∑' n, c n * ((ω t - (z n).snd.fst) +
          @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))) ∧
      HasDupireSpaceDeriv2 (quadPen T c z) t ω (2 * w * (1 + (T - t)))) := by
  obtain ⟨R, hR⟩ := hz_bd
  have hR_nn : 0 ≤ R := (norm_nonneg (z 0)).trans (hR 0)
  have hc_summ : Summable c := hc_sum.summable
  have hsumm_term : ∀ (t : ℝ) (ω : ℝ → ℝ),
      Summable (fun n ↦ c n * ((t - (z n).fst) ^ 2 + (ω t - (z n).snd.fst) ^ 2 +
        safeStopL2Sq T (z n).snd.snd t ω)) := fun t ω ↦ by
    classical
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc_nn n)
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (safeStopL2Sq_nonneg _ _ _ _)))
      (fun n ↦ ?_)
      (hc_summ.mul_right ((|t| + R) ^ 2 + (|ω t| + R) ^ 2 +
        (if h : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) then
          (‖h.toLp (stopPath t ω)‖ + R) ^ 2 else 0)))
    have ht_le : |(z n).fst| ≤ R := by
      have hsq := statePathL2_norm_sq (z n)
      have hbd := hR n
      nlinarith [sq_nonneg (z n).snd.fst, sq_nonneg ‖(z n).snd.snd‖, sq_abs (z n).fst,
        norm_nonneg (z n), hbd]
    have hx_le : |(z n).snd.fst| ≤ R := by
      have hsq := statePathL2_norm_sq (z n)
      have hbd := hR n
      nlinarith [sq_nonneg (z n).fst, sq_nonneg ‖(z n).snd.snd‖, sq_abs (z n).snd.fst,
        norm_nonneg (z n), hbd]
    have hη_le : ‖(z n).snd.snd‖ ≤ R := by
      have hsq := statePathL2_norm_sq (z n)
      have hbd := hR n
      nlinarith [sq_nonneg (z n).fst, sq_nonneg (z n).snd.fst, norm_nonneg (z n).snd.snd,
        norm_nonneg (z n), hbd]
    have h1 : (t - (z n).fst) ^ 2 ≤ (|t| + R) ^ 2 := by
      have hab : |t - (z n).fst| ≤ |t| + R := (abs_sub t (z n).fst).trans (by linarith [ht_le])
      nlinarith [sq_abs (t - (z n).fst), abs_nonneg (t - (z n).fst), hab]
    have h2 : (ω t - (z n).snd.fst) ^ 2 ≤ (|ω t| + R) ^ 2 := by
      have hab : |ω t - (z n).snd.fst| ≤ |ω t| + R :=
        (abs_sub (ω t) (z n).snd.fst).trans (by linarith [hx_le])
      nlinarith [sq_abs (ω t - (z n).snd.fst), abs_nonneg (ω t - (z n).snd.fst), hab]
    have h3 : safeStopL2Sq T (z n).snd.snd t ω ≤
        (if h : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) then
          (‖h.toLp (stopPath t ω)‖ + R) ^ 2 else 0) := by
      unfold safeStopL2Sq
      split_ifs with hω
      · have hnb : ‖hω.toLp (stopPath t ω) - (z n).snd.snd‖ ≤ ‖hω.toLp (stopPath t ω)‖ + R :=
          (norm_sub_le (hω.toLp (stopPath t ω)) (z n).snd.snd).trans (by linarith [hη_le])
        nlinarith [norm_nonneg (hω.toLp (stopPath t ω) - (z n).snd.snd), hnb]
      · exact le_rfl
    exact mul_le_mul_of_nonneg_left (by linarith) (hc_nn n)
  have hsumm_dt : ∀ t : ℝ, Summable (fun n ↦ c n * (t - (z n).fst)) := fun t ↦
    Summable.of_norm_bounded (hc_summ.mul_right (|t| + R)) fun n ↦ by
      have ht_le : |(z n).fst| ≤ R := by
        have hsq := statePathL2_norm_sq (z n); have hbd := hR n
        nlinarith [sq_nonneg (z n).snd.fst, sq_nonneg ‖(z n).snd.snd‖, sq_abs (z n).fst,
          norm_nonneg (z n), hbd]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
      exact mul_le_mul_of_nonneg_left ((abs_sub t (z n).fst).trans (by linarith)) (hc_nn n)
  have hsumm_dx0 : ∀ (t : ℝ) (ω : ℝ → ℝ), Summable (fun n ↦ c n * (ω t - (z n).snd.fst)) :=
    fun t ω ↦ Summable.of_norm_bounded (hc_summ.mul_right (|ω t| + R)) fun n ↦ by
      have hx_le : |(z n).snd.fst| ≤ R := by
        have hsq := statePathL2_norm_sq (z n); have hbd := hR n
        nlinarith [sq_nonneg (z n).fst, sq_nonneg ‖(z n).snd.snd‖, sq_abs (z n).snd.fst,
          norm_nonneg (z n), hbd]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
      exact mul_le_mul_of_nonneg_left ((abs_sub (ω t) (z n).snd.fst).trans (by linarith)) (hc_nn n)
  have hsumm_dx : ∀ (t : ℝ) (ω : ℝ → ℝ)
      (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))),
      Summable (fun n ↦ c n * ((ω t - (z n).snd.fst) +
        @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))) := fun t ω hω ↦ by
    refine Summable.of_norm_bounded
      (hc_summ.mul_right ((|ω t| + R) + (‖hω.toLp (stopPath t ω)‖ + R) * ‖tailInd T t‖))
      fun n ↦ ?_
    have hx_le : |(z n).snd.fst| ≤ R := by
      have hsq := statePathL2_norm_sq (z n); have hbd := hR n
      nlinarith [sq_nonneg (z n).fst, sq_nonneg ‖(z n).snd.snd‖, sq_abs (z n).snd.fst,
        norm_nonneg (z n), hbd]
    have hη_le : ‖(z n).snd.snd‖ ≤ R := by
      have hsq := statePathL2_norm_sq (z n); have hbd := hR n
      nlinarith [sq_nonneg (z n).fst, sq_nonneg (z n).snd.fst, norm_nonneg (z n).snd.snd,
        norm_nonneg (z n), hbd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
    refine mul_le_mul_of_nonneg_left ?_ (hc_nn n)
    have h1 : |ω t - (z n).snd.fst| ≤ |ω t| + R := (abs_sub _ _).trans (by linarith)
    have h2 : |@inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t)| ≤
        (‖hω.toLp (stopPath t ω)‖ + R) * ‖tailInd T t‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hdt : ∀ t ∈ Set.Ico 0 T, ∀ ω,
      HasDupireTimeDeriv (quadPen T c z) t ω (2 * ∑' n, c n * (t - (z n).fst)) := by
    intro t _ ω
    unfold HasDupireTimeDeriv
    let B : ℝ := 2 * ∑' n, c n * (t - (z n).fst)
    have hpoly : HasDerivAt (fun h : ℝ ↦ quadPen T c z t ω + B * h + w * h ^ 2) B 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ B * h) B 0 := by simpa using (hasDerivAt_id 0).const_mul B
      have h2 : HasDerivAt (fun h : ℝ ↦ w * h ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul w)
      simpa using ((hasDerivAt_const 0 (quadPen T c z t ω)).fun_add h1).fun_add h2
    refine hpoly.hasDerivWithinAt.congr (fun h hh ↦ ?_) (by
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      unfold quadPen
      refine tsum_congr fun n ↦ ?_
      rw [stopPath_of_ge ω le_rfl]
      have hsq0 : safeStopL2Sq T (z n).snd.snd t (stopPath t ω) =
          safeStopL2Sq T (z n).snd.snd t ω := by
        simpa only [add_zero] using safeStopL2Sq_stopPath_eq (t := t) (h := 0) le_rfl _ ω
      rw [hsq0])
    have hh0 : 0 ≤ h := hh
    unfold quadPen
    have hpt : ∀ n,
        c n * ((t + h - (z n).fst) ^ 2 + (stopPath t ω (t + h) - (z n).snd.fst) ^ 2 +
          safeStopL2Sq T (z n).snd.snd (t + h) (stopPath t ω)) =
        c n * ((t - (z n).fst) ^ 2 + (ω t - (z n).snd.fst) ^ 2 + safeStopL2Sq T (z n).snd.snd t ω) +
          (2 * h) * (c n * (t - (z n).fst)) + h ^ 2 * c n := fun n ↦ by
      rw [stopPath_of_ge ω (by linarith), safeStopL2Sq_stopPath_eq hh0]
      ring
    simp_rw [hpt]
    rw [Summable.tsum_add ((hsumm_term t ω).add ((hsumm_dt t).mul_left (2 * h)))
          (hc_summ.mul_left (h ^ 2)),
      Summable.tsum_add (hsumm_term t ω) ((hsumm_dt t).mul_left (2 * h)),
      tsum_mul_left, tsum_mul_left, hc_sum.tsum_eq]
    dsimp [B]; ring
  have hdx_memLp : ∀ t ∈ Set.Ico 0 T,
    ∀ ω (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))),
      HasDupireSpaceDeriv (quadPen T c z) t ω
        (2 * ∑' n, c n * ((ω t - (z n).snd.fst) +
          @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))) := by
    intro t ht ω hω
    unfold HasDupireSpaceDeriv
    let B : ℝ := 2 * ∑' n, c n * ((ω t - (z n).snd.fst) +
      @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))
    let A : ℝ := w * (1 + (T - t))
    have hpoly : HasDerivAt (fun h : ℝ ↦ quadPen T c z t ω + B * h + A * h ^ 2) B 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ B * h) B 0 := by simpa using (hasDerivAt_id 0).const_mul B
      have h2 : HasDerivAt (fun h : ℝ ↦ A * h ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul A)
      simpa using ((hasDerivAt_const 0 (quadPen T c z t ω)).fun_add h1).fun_add h2
    refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
    dsimp only
    unfold quadPen
    have hpt : ∀ n,
        c n * ((t - (z n).fst) ^ 2 + (bumpPath t h ω t - (z n).snd.fst) ^ 2 +
          safeStopL2Sq T (z n).snd.snd t (bumpPath t h ω)) =
        c n * ((t - (z n).fst) ^ 2 + (ω t - (z n).snd.fst) ^ 2 + safeStopL2Sq T (z n).snd.snd t ω) +
          (2 * h) * (c n * ((ω t - (z n).snd.fst) +
            @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))) +
          (h ^ 2 * (1 + (T - t))) * c n := fun n ↦ by
      rw [bumpPath_of_ge h ω le_rfl,
        safeStopL2Sq_bumpPath_of_memLp ⟨ht.1, ht.2.le⟩ hω]
      have h0 : safeStopL2Sq T (z n).snd.snd t ω = ‖hω.toLp (stopPath t ω) - (z n).snd.snd‖ ^ 2 :=
        by
        rw [safeStopL2Sq_of_memLp hω]
      rw [h0]; ring
    simp_rw [hpt]
    rw [Summable.tsum_add ((hsumm_term t ω).add ((hsumm_dx t ω hω).mul_left (2 * h)))
          (hc_summ.mul_left (h ^ 2 * (1 + (T - t)))),
      Summable.tsum_add (hsumm_term t ω) ((hsumm_dx t ω hω).mul_left (2 * h)),
      tsum_mul_left, tsum_mul_left, hc_sum.tsum_eq]
    dsimp [B, A]; ring
  have hdx_not_memLp : ∀ t ∈ Set.Ico 0 T, ∀ ω,
      ¬MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      HasDupireSpaceDeriv (quadPen T c z) t ω (2 * ∑' n, c n * (ω t - (z n).snd.fst)) := by
    intro t _ ω hω
    unfold HasDupireSpaceDeriv
    let B : ℝ := 2 * ∑' n, c n * (ω t - (z n).snd.fst)
    have hpoly : HasDerivAt (fun h : ℝ ↦ quadPen T c z t ω + B * h + w * h ^ 2) B 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ B * h) B 0 := by simpa using (hasDerivAt_id 0).const_mul B
      have h2 : HasDerivAt (fun h : ℝ ↦ w * h ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul w)
      simpa using ((hasDerivAt_const 0 (quadPen T c z t ω)).fun_add h1).fun_add h2
    refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
    dsimp only
    unfold quadPen
    have hbm : ¬MemLp (stopPath t (bumpPath t h ω)) 2 (volume.restrict (Set.Icc 0 T)) :=
      fun hb ↦ hω ((memLp_stopPath_bumpPath_iff T t h ω).mp hb)
    have hpt : ∀ n,
        c n * ((t - (z n).fst) ^ 2 + (bumpPath t h ω t - (z n).snd.fst) ^ 2 +
          safeStopL2Sq T (z n).snd.snd t (bumpPath t h ω)) =
        c n * ((t - (z n).fst) ^ 2 + (ω t - (z n).snd.fst) ^ 2 + safeStopL2Sq T (z n).snd.snd t ω) +
          (2 * h) * (c n * (ω t - (z n).snd.fst)) + h ^ 2 * c n := fun n ↦ by
      rw [bumpPath_of_ge h ω le_rfl]
      have h0 : safeStopL2Sq T (z n).snd.snd t ω = 0 := by rw [safeStopL2Sq_of_not_memLp hω]
      have h1 : safeStopL2Sq T (z n).snd.snd t (bumpPath t h ω) = 0 := by
        rw [safeStopL2Sq_of_not_memLp hbm]
      rw [h0, h1]; ring
    simp_rw [hpt]
    rw [Summable.tsum_add ((hsumm_term t ω).add ((hsumm_dx0 t ω).mul_left (2 * h)))
          (hc_summ.mul_left (h ^ 2)),
      Summable.tsum_add (hsumm_term t ω) ((hsumm_dx0 t ω).mul_left (2 * h)),
      tsum_mul_left, tsum_mul_left, hc_sum.tsum_eq]
    dsimp [B]; ring
  have hdxx_memLp : ∀ t ∈ Set.Ico 0 T,
    ∀ ω (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))),
      HasDupireSpaceDeriv2 (quadPen T c z) t ω (2 * w * (1 + (T - t))) := by
    intro t ht ω hω
    unfold HasDupireSpaceDeriv2
    let B : ℝ := 2 * ∑' n, c n * ((ω t - (z n).snd.fst) +
      @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t))
    let A : ℝ := 2 * w * (1 + (T - t))
    have hval : ∀ h : ℝ, dupireDx (quadPen T c z) t (bumpPath t h ω) = B + A * h := fun h ↦ by
      have hbm := (memLp_stopPath_bumpPath_iff T t h ω).mpr hω
      rw [(hdx_memLp t ht (bumpPath t h ω) hbm).eq_dupireDx]
      have hlp : hbm.toLp (stopPath t (bumpPath t h ω)) =
          hω.toLp (stopPath t ω) + h • tailInd T t := by
        apply Lp.ext
        filter_upwards [hbm.coeFn_toLp,
          Lp.coeFn_add (hω.toLp (stopPath t ω)) (h • tailInd T t),
          Lp.coeFn_smul h (tailInd T t),
          hω.coeFn_toLp,
          (tailIndL2_memLp T t).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 h5 hs
        rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
        change _ = _ + h * ((tailIndL2_memLp T t).toLp _) s
        rw [h5]
        unfold stopPath bumpPath
        by_cases hst : t ≤ s
        · simp [hst, hs.2]
        · simp [hst, min_eq_left (le_of_not_ge hst)]
      have hpt : ∀ n,
          c n * ((bumpPath t h ω t - (z n).snd.fst) +
            @inner ℝ _ _ (hbm.toLp (stopPath t (bumpPath t h ω)) - (z n).snd.snd) (tailInd T t)) =
          c n * ((ω t - (z n).snd.fst) +
            @inner ℝ _ _ (hω.toLp (stopPath t ω) - (z n).snd.snd) (tailInd T t)) +
            (h * (1 + (T - t))) * c n := fun n ↦ by
        rw [bumpPath_of_ge h ω le_rfl, hlp,
          show hω.toLp (stopPath t ω) + h • tailInd T t - (z n).snd.snd =
            (hω.toLp (stopPath t ω) - (z n).snd.snd) + h • tailInd T t by abel,
          inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_sq_tailInd ⟨ht.1, ht.2.le⟩]
        ring
      simp_rw [hpt]
      rw [Summable.tsum_add (hsumm_dx t ω hω) (hc_summ.mul_left (h * (1 + (T - t)))),
        tsum_mul_left, hc_sum.tsum_eq]
      dsimp [B, A]; ring
    simp_rw [hval]
    have hlin : HasDerivAt (fun h : ℝ ↦ B + A * h) A 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) B).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul A)
      simpa using h1
    exact hlin
  have hdxx_not_memLp : ∀ t ∈ Set.Ico 0 T, ∀ ω,
      ¬MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      HasDupireSpaceDeriv2 (quadPen T c z) t ω (2 * w) := by
    intro t ht ω hω
    unfold HasDupireSpaceDeriv2
    let B : ℝ := 2 * ∑' n, c n * (ω t - (z n).snd.fst)
    have hval : ∀ h : ℝ, dupireDx (quadPen T c z) t (bumpPath t h ω) = B + (2 * w) * h :=
      fun h ↦ by
        have hbm : ¬MemLp (stopPath t (bumpPath t h ω)) 2 (volume.restrict (Set.Icc 0 T)) :=
          fun hb ↦ hω ((memLp_stopPath_bumpPath_iff T t h ω).mp hb)
        rw [(hdx_not_memLp t ht (bumpPath t h ω) hbm).eq_dupireDx]
        have hpt : ∀ n, c n * (bumpPath t h ω t - (z n).snd.fst) =
            c n * (ω t - (z n).snd.fst) + h * c n := fun n ↦ by
          rw [bumpPath_of_ge h ω le_rfl]; ring
        simp_rw [hpt]
        rw [Summable.tsum_add (hsumm_dx0 t ω) (hc_summ.mul_left h), tsum_mul_left, hc_sum.tsum_eq]
        dsimp [B]; ring
    simp_rw [hval]
    have h1 := (hasDerivAt_const (0 : ℝ) B).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w))
    simpa using h1
  have hna : IsNonAnticipative T (quadPen T c z) :=
    fun t ht ω ω' h ↦ by
      unfold quadPen
      refine tsum_congr fun n ↦ ?_
      have heval : ω t = ω' t := h t ⟨ht.1, le_rfl⟩
      have hsp_ae : stopPath t ω =ᵐ[volume.restrict (Set.Icc 0 T)] stopPath t ω' := by
        change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), stopPath t ω s = stopPath t ω' s
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun s hs ↦ ?_
        unfold stopPath
        exact h (min s t) ⟨le_min hs.1 ht.1, min_le_right _ _⟩
      have hsL2 : safeStopL2Sq T (z n).snd.snd t ω = safeStopL2Sq T (z n).snd.snd t ω' := by
        by_cases hm : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))
        · have hm' : MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) := hm.ae_eq hsp_ae
          rw [safeStopL2Sq_of_memLp hm, safeStopL2Sq_of_memLp hm']
          have hlp : hm.toLp (stopPath t ω) = hm'.toLp (stopPath t ω') := by
            apply Lp.ext
            filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp, hsp_ae] with s h1 h2 h3
            rw [h1, h2, h3]
          rw [hlp]
        · have hm' : ¬MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) :=
            fun h' ↦ hm (h'.ae_eq hsp_ae.symm)
          rw [safeStopL2Sq_of_not_memLp hm, safeStopL2Sq_of_not_memLp hm']
      rw [heval, hsL2]
  have hc12 : IsDupireC12 T (quadPen T c z) :=
    { nonAntic := hna
      hasDt := fun t ht ω ↦ (hdt t ht ω).eq_dupireDt ▸ hdt t ht ω
      hasDx := fun t ht ω ↦ by
        by_cases hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))
        · exact (hdx_memLp t ht ω hω).eq_dupireDx ▸ hdx_memLp t ht ω hω
        · exact (hdx_not_memLp t ht ω hω).eq_dupireDx ▸ hdx_not_memLp t ht ω hω
      hasDxx := fun t ht ω ↦ by
        by_cases hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))
        · exact (hdxx_memLp t ht ω hω).eq_dupireDxx ▸ hdxx_memLp t ht ω hω
        · exact (hdxx_not_memLp t ht ω hω).eq_dupireDxx ▸ hdxx_not_memLp t ht ω hω }
  exact ⟨hc12, hdt, fun t ht ω hω ↦ ⟨hdx_memLp t ht ω hω, hdxx_memLp t ht ω hω⟩⟩

/-- **Path-dependent viscosity subsolution on `L²([0, T])` paths**:
same as `IsPDViscSub` with the touching inequality checked on `MemLp (stopPath s ω') 2` paths
(every continuous or càdlàg path on `[0, T]` belongs to `L²([0, T])`). -/
def IsPDViscSubL2 (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist t ω s ω' < δ → u s ω' ≤ φ s ω') →
    -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤ 0

/-- **Path-dependent viscosity supersolution on `L²([0, T])` paths**. -/
def IsPDViscSuperL2 (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist t ω s ω' < δ → φ s ω' ≤ u s ω') →
    0 ≤ -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω)

/-- **Path-dependent viscosity solution on `L²([0, T])` paths**. -/
def IsPDViscSolL2 (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsPDViscSubL2 T H u ∧ IsPDViscSuperL2 T H u

lemma IsPDViscSubL2.toIsPDViscSub {T : ℝ} {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ}
    {u : ℝ → (ℝ → ℝ) → ℝ} (hu : IsPDViscSubL2 T H u)
    (hω_mem : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    IsPDViscSub T H u :=
  ⟨hu.1, fun t ht ω φ hφ htouch ⟨δ, hδ, hle⟩ ↦
    hu.2 t ht ω φ (hω_mem t ht ω) hφ htouch ⟨δ, hδ, fun s hs ω' _ hd ↦ hle s hs ω' hd⟩⟩

lemma IsPDViscSuperL2.toIsPDViscSuper {T : ℝ} {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ}
    {u : ℝ → (ℝ → ℝ) → ℝ} (hu : IsPDViscSuperL2 T H u)
    (hω_mem : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    IsPDViscSuper T H u :=
  ⟨hu.1, fun t ht ω φ hφ htouch ⟨δ, hδ, hle⟩ ↦
    hu.2 t ht ω φ (hω_mem t ht ω) hφ htouch ⟨δ, hδ, fun s hs ω' _ hd ↦ hle s hs ω' hd⟩⟩

/-- Canonical path representative of `z = (t, x, η) ∈ StatePathL2 T`:
equals `η(s)` for `s < t` and `x` for `s ≥ t`. -/
def repPathL2 {T : ℝ} (z : StatePathL2 T) (s : ℝ) : ℝ :=
  if s < z.fst then (z.snd.snd : ℝ → ℝ) s else z.snd.fst

lemma repPathL2_eval {T : ℝ} (z : StatePathL2 T) : repPathL2 z z.fst = z.snd.fst := by
  simp [repPathL2]

lemma repPathL2_stopPath_memLp {T : ℝ} {z : StatePathL2 T} (hz : z ∈ causalL2 T) :
    MemLp (stopPath z.fst (repPathL2 z)) 2 (volume.restrict (Set.Icc 0 T)) := by
  refine (Lp.memLp z.snd.snd).ae_eq ?_
  have htail := hz.2
  change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
    (z.snd.snd : ℝ → ℝ) s = stopPath z.fst (repPathL2 z) s
  rw [ae_restrict_iff' measurableSet_Icc] at htail ⊢
  filter_upwards [htail] with s hs hmem
  unfold stopPath repPathL2
  by_cases hst : s < z.fst
  · simp [min_eq_left hst.le, hst]
  · push Not at hst
    simp [min_eq_right hst, hs ⟨hst, hmem.2⟩]

lemma repPathL2_toLp_eq {T : ℝ} {z : StatePathL2 T} (hz : z ∈ causalL2 T) :
    (repPathL2_stopPath_memLp hz).toLp (stopPath z.fst (repPathL2 z)) = z.snd.snd := by
  apply Lp.ext
  have htail := hz.2
  rw [ae_restrict_iff' measurableSet_Icc] at htail
  filter_upwards [(repPathL2_stopPath_memLp hz).coeFn_toLp,
    ae_restrict_of_ae htail, ae_restrict_mem measurableSet_Icc] with s h1 h2 hmem
  rw [h1]
  unfold stopPath repPathL2
  by_cases hst : s < z.fst
  · simp [min_eq_left hst.le, hst]
  · push Not at hst
    simp [min_eq_right hst, h2 ⟨hst, hmem.2⟩]

lemma IsDupireC12.add {T : ℝ} {φ ψ : ℝ → (ℝ → ℝ) → ℝ}
    (hφ : IsDupireC12 T φ) (hψ : IsDupireC12 T ψ) :
    IsDupireC12 T (fun t ω ↦ φ t ω + ψ t ω) where
  nonAntic := hφ.nonAntic.add hψ.nonAntic
  hasDt t ht ω := by
    have h := (hφ.hasDt t ht ω).add (hψ.hasDt t ht ω)
    exact h.eq_dupireDt ▸ h
  hasDx t ht ω := by
    have h := (hφ.hasDx t ht ω).add (hψ.hasDx t ht ω)
    exact h.eq_dupireDx ▸ h
  hasDxx t ht ω := by
    have hdx_eq : ∀ ζ, dupireDx (fun r ξ ↦ φ r ξ + ψ r ξ) t ζ =
        dupireDx φ t ζ + dupireDx ψ t ζ := fun ζ ↦
      ((hφ.hasDx t ht ζ).add (hψ.hasDx t ht ζ)).eq_dupireDx
    have h : HasDupireSpaceDeriv2 (fun r ξ ↦ φ r ξ + ψ r ξ) t ω
        (dupireDxx φ t ω + dupireDxx ψ t ω) := by
      unfold HasDupireSpaceDeriv2
      simp_rw [hdx_eq]
      exact (hφ.hasDxx t ht ω).add (hψ.hasDxx t ht ω)
    exact h.eq_dupireDxx ▸ h

lemma IsDupireC12.sub {T : ℝ} {φ ψ : ℝ → (ℝ → ℝ) → ℝ}
    (hφ : IsDupireC12 T φ) (hψ : IsDupireC12 T ψ) :
    IsDupireC12 T (fun t ω ↦ φ t ω - ψ t ω) where
  nonAntic := hφ.nonAntic.sub hψ.nonAntic
  hasDt t ht ω := by
    have h := (hφ.hasDt t ht ω).sub (hψ.hasDt t ht ω)
    exact h.eq_dupireDt ▸ h
  hasDx t ht ω := by
    have h := (hφ.hasDx t ht ω).sub (hψ.hasDx t ht ω)
    exact h.eq_dupireDx ▸ h
  hasDxx t ht ω := by
    have hdx_eq : ∀ ζ, dupireDx (fun r ξ ↦ φ r ξ - ψ r ξ) t ζ =
        dupireDx φ t ζ - dupireDx ψ t ζ := fun ζ ↦
      ((hφ.hasDx t ht ζ).sub (hψ.hasDx t ht ζ)).eq_dupireDx
    have h : HasDupireSpaceDeriv2 (fun r ξ ↦ φ r ξ - ψ r ξ) t ω
        (dupireDxx φ t ω - dupireDxx ψ t ω) := by
      unfold HasDupireSpaceDeriv2
      simp_rw [hdx_eq]
      exact (hφ.hasDxx t ht ω).sub (hψ.hasDxx t ht ω)
    exact h.eq_dupireDxx ▸ h

lemma IsDupireC12.const (T c : ℝ) : IsDupireC12 T (fun _ _ ↦ c) where
  nonAntic := IsNonAnticipative.const T c
  hasDt t _ ω := by
    have h := hasDupireTimeDeriv_const c t ω
    exact h.eq_dupireDt ▸ h
  hasDx t _ ω := by
    have h := hasDupireSpaceDeriv_const c t ω
    exact h.eq_dupireDx ▸ h
  hasDxx t _ ω := by
    have h : HasDupireSpaceDeriv2 (fun _ _ ↦ c) t ω 0 := by
      unfold HasDupireSpaceDeriv2
      have h0 : ∀ ζ, dupireDx (fun _ _ ↦ c) t ζ = 0 := fun ζ ↦
        (hasDupireSpaceDeriv_const c t ζ).eq_dupireDx
      simp_rw [h0]; exact hasDerivAt_const 0 0
    exact h.eq_dupireDxx ▸ h

lemma IsDupireC12.neg {T : ℝ} {φ : ℝ → (ℝ → ℝ) → ℝ} (hφ : IsDupireC12 T φ) :
    IsDupireC12 T (fun t ω ↦ -φ t ω) := by
  simpa using (IsDupireC12.const T 0).sub hφ

lemma IsDupireC12.const_mul (c : ℝ) {T : ℝ} {φ : ℝ → (ℝ → ℝ) → ℝ} (hφ : IsDupireC12 T φ) :
    IsDupireC12 T (fun t ω ↦ c * φ t ω) where
  nonAntic := hφ.nonAntic.const_mul c
  hasDt t ht ω := by
    have h := (hφ.hasDt t ht ω).const_mul c
    exact h.eq_dupireDt ▸ h
  hasDx t ht ω := by
    have h := (hφ.hasDx t ht ω).const_mul c
    exact h.eq_dupireDx ▸ h
  hasDxx t ht ω := by
    have hdx_eq : ∀ ζ, dupireDx (fun r ξ ↦ c * φ r ξ) t ζ = c * dupireDx φ t ζ := fun ζ ↦
      ((hφ.hasDx t ht ζ).const_mul c).eq_dupireDx
    have h : HasDupireSpaceDeriv2 (fun r ξ ↦ c * φ r ξ) t ω (c * dupireDxx φ t ω) := by
      unfold HasDupireSpaceDeriv2
      simp_rw [hdx_eq]
      exact (hφ.hasDxx t ht ω).const_mul c
    exact h.eq_dupireDxx ▸ h

lemma isDupireC12_linearTime (T ε : ℝ) : IsDupireC12 T (fun t _ ↦ ε * (T - t)) where
  nonAntic := fun _ _ _ _ _ ↦ rfl
  hasDt t _ ω := by
    have h1 : HasDupireTimeDeriv (fun r _ ↦ ε * (T - r)) t ω (-ε) := by
      unfold HasDupireTimeDeriv
      have hd : HasDerivAt (fun h : ℝ ↦ ε * (T - (t + h))) (-ε) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add t).const_sub T).const_mul ε).congr_deriv (by ring)
      exact hd.hasDerivWithinAt
    exact h1.eq_dupireDt ▸ h1
  hasDx t _ ω := by
    have h := hasDupireSpaceDeriv_const (ε * (T - t)) t ω
    exact h.eq_dupireDx ▸ h
  hasDxx t _ ω := by
    have h : HasDupireSpaceDeriv2 (fun r _ ↦ ε * (T - r)) t ω 0 := by
      unfold HasDupireSpaceDeriv2
      have h0 : ∀ ζ, dupireDx (fun r _ ↦ ε * (T - r)) t ζ = 0 := fun ζ ↦
        (hasDupireSpaceDeriv_const (ε * (T - t)) t ζ).eq_dupireDx
      simp_rw [h0]; exact hasDerivAt_const 0 0
    exact h.eq_dupireDxx ▸ h

end L2PathPenalization

/-! ## Zero-`hmax` Path-Dependent Comparison (Borwein–Preiss + Doubling of Variables) -/

section UnconditionalPathComparison

/-- Single-center causal `L²` quadratic penalty functional:
`(t - z₀.fst)² + (ω t - z₀.snd.fst)² + safeStopL2Sq T z₀.snd.snd t ω`. -/
def singlePen (T : ℝ) (z₀ : StatePathL2 T) (t : ℝ) (ω : ℝ → ℝ) : ℝ :=
  (t - z₀.fst) ^ 2 + (ω t - z₀.snd.fst) ^ 2 + safeStopL2Sq T z₀.snd.snd t ω

lemma singlePen_eq_quadPen (T : ℝ) (z₀ : StatePathL2 T) :
    singlePen T z₀ = quadPen T (fun n ↦ if n = 0 then 1 else 0) (fun _ ↦ z₀) := by
  ext t ω; unfold singlePen quadPen
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

lemma singlePen_isDupireC12 {T : ℝ} (hT : 0 ≤ T) (z₀ : StatePathL2 T) :
    IsDupireC12 T (singlePen T z₀) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ ω,
      HasDupireTimeDeriv (singlePen T z₀) t ω (2 * (t - z₀.fst))) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ ω (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))),
      HasDupireSpaceDeriv (singlePen T z₀) t ω
        (2 * ((ω t - z₀.snd.fst) +
          @inner ℝ _ _ (hω.toLp (stopPath t ω) - z₀.snd.snd) (tailInd T t))) ∧
      HasDupireSpaceDeriv2 (singlePen T z₀) t ω (2 * (1 + (T - t)))) := by
  have hc_sum : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 := by
    have := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    exact this
  have h := quadPen_isDupireC12 hT (fun n ↦ by split_ifs <;> norm_num) hc_sum
    ⟨‖z₀‖, fun _ ↦ le_rfl⟩
  rw [← singlePen_eq_quadPen T z₀] at h
  refine ⟨h.1, fun t ht ω ↦ ?_, fun t ht ω hω ↦ ?_⟩
  · have hdt := h.2.1 t ht ω
    rwa [tsum_eq_single 0 (fun n hn ↦ by simp [hn]), ite_eq_left rfl, one_mul] at hdt
  · obtain ⟨hdx, hdxx⟩ := h.2.2 t ht ω hω
    refine ⟨?_, by simpa using hdxx⟩
    rwa [tsum_eq_single 0 (fun n hn ↦ by simp [hn]), ite_eq_left rfl, one_mul] at hdx

/-- Derivative magnitude bounds for `quadPen` at a point `z₀ = (t₀, ω₀ t₀, η₀) ∈ causalL2 T`
produced by `borwein_preiss_quadratic`. -/
private lemma quadPen_deriv_bounds {T ε_bp δ_bp : ℝ} (_hT : 0 ≤ T)
    (_hε : 0 < ε_bp) (_hδ : 0 < δ_bp)
    {c : ℕ → ℝ} {z₀ : StatePathL2 T} {z : ℕ → StatePathL2 T}
    (hc_nn : ∀ n, 0 ≤ c n)
    (ht₀ : z₀.fst ∈ Set.Ico 0 T)
    (hω₀_lp : MemLp (stopPath z₀.fst (repPathL2 z₀)) 2 (volume.restrict (Set.Icc 0 T)))
    (hω₀_eq : hω₀_lp.toLp (stopPath z₀.fst (repPathL2 z₀)) = z₀.snd.snd)
    (hlin_summ : Summable (fun n ↦ c n * ‖z₀ - z n‖))
    (hlin_bd : (∑' n, c n * ‖z₀ - z n‖) ≤ 7 * ε_bp / δ_bp) :
    |2 * ∑' n, c n * (z₀.fst - (z n).fst)| ≤ 14 * ε_bp / δ_bp ∧
    |2 * ∑' n, c n * ((repPathL2 z₀ z₀.fst - (z n).snd.fst) +
        @inner ℝ _ _ (hω₀_lp.toLp (stopPath z₀.fst (repPathL2 z₀)) - (z n).snd.snd)
          (tailInd T z₀.fst))| ≤ 14 * (1 + Real.sqrt T) * ε_bp / δ_bp := by
  have hcomp_t : ∀ n, |z₀.fst - (z n).fst| ≤ ‖z₀ - z n‖ := fun n ↦ by
    have hsq := statePathL2_sub_norm_sq z₀ (z n)
    nlinarith [sq_nonneg (z₀.snd.fst - (z n).snd.fst), sq_nonneg ‖z₀.snd.snd - (z n).snd.snd‖,
      sq_abs (z₀.fst - (z n).fst), norm_nonneg (z₀ - z n), abs_nonneg (z₀.fst - (z n).fst)]
  have hcomp_x : ∀ n, |z₀.snd.fst - (z n).snd.fst| ≤ ‖z₀ - z n‖ := fun n ↦ by
    have hsq := statePathL2_sub_norm_sq z₀ (z n)
    nlinarith [sq_nonneg (z₀.fst - (z n).fst), sq_nonneg ‖z₀.snd.snd - (z n).snd.snd‖,
      sq_abs (z₀.snd.fst - (z n).snd.fst), norm_nonneg (z₀ - z n),
        abs_nonneg (z₀.snd.fst - (z n).snd.fst)]
  have hcomp_η : ∀ n, ‖z₀.snd.snd - (z n).snd.snd‖ ≤ ‖z₀ - z n‖ := fun n ↦ by
    have hsq := statePathL2_sub_norm_sq z₀ (z n)
    nlinarith [sq_nonneg (z₀.fst - (z n).fst), sq_nonneg (z₀.snd.fst - (z n).snd.fst),
      norm_nonneg (z₀.snd.snd - (z n).snd.snd), norm_nonneg (z₀ - z n)]
  have htail_bd : ‖tailInd T z₀.fst‖ ≤ Real.sqrt T := by
    have hsq := norm_sq_tailInd (T := T) (t := z₀.fst) ⟨ht₀.1, ht₀.2.le⟩
    rw [← Real.sqrt_sq (norm_nonneg (tailInd T z₀.fst))]
    exact Real.sqrt_le_sqrt (by linarith [ht₀.1])
  refine ⟨?_, ?_⟩
  · have hsumm : Summable (fun n ↦ ‖c n * (z₀.fst - (z n).fst)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
          exact mul_le_mul_of_nonneg_left (hcomp_t n) (hc_nn n))
        hlin_summ
    have habs : |∑' n, c n * (z₀.fst - (z n).fst)| ≤ ∑' n, c n * ‖z₀ - z n‖ := by
      have h1 := norm_tsum_le_tsum_norm hsumm
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hsumm.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
        exact mul_le_mul_of_nonneg_left (hcomp_t n) (hc_nn n)) hlin_summ)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := mul_le_mul_of_nonneg_left (habs.trans hlin_bd) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [h2, show 2 * (7 * ε_bp / δ_bp) = 14 * ε_bp / δ_bp by ring]
  · rw [repPathL2_eval, hω₀_eq]
    have hpt : ∀ n, ‖c n * ((z₀.snd.fst - (z n).snd.fst) +
        @inner ℝ _ _ (z₀.snd.snd - (z n).snd.snd) (tailInd T z₀.fst))‖ ≤
        (1 + Real.sqrt T) * (c n * ‖z₀ - z n‖) := fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn n)]
      have h1 : |@inner ℝ _ _ (z₀.snd.snd - (z n).snd.snd) (tailInd T z₀.fst)| ≤
          Real.sqrt T * ‖z₀ - z n‖ :=
        (abs_real_inner_le_norm _ _).trans
          (by
            have := mul_le_mul (hcomp_η n) htail_bd (norm_nonneg _) (norm_nonneg _)
            linarith)
      have h2 := (abs_add_le (z₀.snd.fst - (z n).snd.fst) _).trans (add_le_add (hcomp_x n) h1)
      have := mul_le_mul_of_nonneg_left h2 (hc_nn n)
      linarith
    have hsumm : Summable (fun n ↦ ‖c n * ((z₀.snd.fst - (z n).snd.fst) +
        @inner ℝ _ _ (z₀.snd.snd - (z n).snd.snd) (tailInd T z₀.fst))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hlin_summ.mul_left _)
    have habs : |∑' n, c n * ((z₀.snd.fst - (z n).snd.fst) +
        @inner ℝ _ _ (z₀.snd.snd - (z n).snd.snd) (tailInd T z₀.fst))| ≤
        (1 + Real.sqrt T) * ∑' n, c n * ‖z₀ - z n‖ := by
      have h1 := norm_tsum_le_tsum_norm hsumm
      rw [Real.norm_eq_abs] at h1
      have h2 := hsumm.tsum_le_tsum hpt (hlin_summ.mul_left _)
      rw [tsum_mul_left] at h2
      exact h1.trans h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : (1 + Real.sqrt T) * (∑' n, c n * ‖z₀ - z n‖) ≤
        (1 + Real.sqrt T) * (7 * ε_bp / δ_bp) :=
      mul_le_mul_of_nonneg_left hlin_bd (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (habs.trans hmul) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [h2, show 2 * ((1 + Real.sqrt T) * (7 * ε_bp / δ_bp)) =
      14 * (1 + Real.sqrt T) * ε_bp / δ_bp by ring]

/-- **`L²`-invariance** helper: `u(t, ω)` depends only on `(t, ω t, stopPath t ω|_{L²[0,T]})`. -/
def IsL2Invariant (T : ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ ω ω', ω t = ω' t →
    stopPath t ω =ᵐ[volume.restrict (Set.Icc 0 T)] stopPath t ω' → u t ω = u t ω'

lemma IsL2Invariant.eq_repPathL2 {T : ℝ} {u : ℝ → (ℝ → ℝ) → ℝ} (hu : IsL2Invariant T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ω : ℝ → ℝ}
    (hω : MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T))) :
    u t ω = u t (repPathL2 (mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω)))) := by
  refine hu t ht ω _ (by simp [mkStatePathL2, repPathL2]) ?_
  filter_upwards [hω.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with s hs _hmem
  by_cases hst : s < t
  · have h1 : stopPath t ω s = ω s := stopPath_of_le ω hst.le
    have h2 : stopPath t (repPathL2 (mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω)))) s =
        (hω.toLp (stopPath t ω) : ℝ → ℝ) s := by
      rw [stopPath_of_le _ hst.le]
      simp [repPathL2, mkStatePathL2, hst]
    rw [h1, h2]
    exact (hs.trans h1).symm
  · push Not at hst
    have h1 : stopPath t ω s = ω t := stopPath_of_ge ω hst
    have h2 : stopPath t (repPathL2 (mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω)))) s =
        ω t := by
      rw [stopPath_of_ge _ hst]
      simp [repPathL2, mkStatePathL2]
    rw [h1, h2]

/-- **Second-Order Path-Dependent Comparison (viscosity subsolution vs classical supersolution),
ZERO `hmax`!** Uses `borwein_preiss_quadratic` on the closed causal cone `causalL2 T` inside the
infinite-dimensional Hilbert space `ℝ × ℝ × L²([0, T], ℝ)` to produce a smooth Dupire `C^{1,2}`
quadratic perturbation `quadPen` whose derivatives `∂_t, ∂_ω, ∂_{ωω}` all vanish as `ρ → 0⁺`.
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Sections 4 & 5, partial comparison principle" (relation := adapted)]
theorem pd_visc_vs_classical_comparison_no_hmax {T M L_p L_q : ℝ} (hT : 0 ≤ T)
    (hLp : 0 ≤ L_p) (hLq : 0 ≤ L_q)
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsPDViscSubL2 T H u) (hv : IsDupireC12 T v)
    (hu_inv : IsL2Invariant T u) (hv_inv : IsL2Invariant T v)
    (hu_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |u t ω| ≤ M)
    (hv_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |v t ω| ≤ M)
    (huv_usc : UpperSemicontinuousOn
      (fun z : StatePathL2 T ↦ u z.fst (repPathL2 z) - v z.fst (repPathL2 z)) (causalL2 T))
    (hH_lip : ∀ t ∈ Set.Ico 0 T, ∀ ω p q dp dq,
      H t ω (p + dp) (q + dq) ≤ H t ω p q + L_p * |dp| + L_q * |dq|)
    (hsup : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      0 ≤ -dupireDt v t ω - H t ω (dupireDx v t ω) (dupireDxx v t ω))
    (hterm : ∀ ω, MemLp (stopPath T ω) 2 (volume.restrict (Set.Icc 0 T)) → u T ω ≤ v T ω) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) → u t ω ≤
      v t ω := by
  intro t ht ω hω
  by_contra hlt
  push Not at hlt
  let gap := u t ω - v t ω
  have hgap : 0 < gap := sub_pos.mpr hlt
  let ε := gap / (2 * (T + 1))
  have hε_pos : 0 < ε := div_pos hgap (by linarith)
  let x₀ : StatePathL2 T := mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω))
  have hx₀ : x₀ ∈ causalL2 T := by
    refine ⟨ht, ?_⟩
    have h1 := hω.coeFn_toLp
    change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      (hω.toLp (stopPath t ω) : ℝ → ℝ) s = stopPath t ω s at h1
    rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
    filter_upwards [h1] with s hs hmem
    change s ∈ Set.Icc t T at hmem
    exact (hs ⟨ht.1.trans hmem.1, hmem.2⟩).trans (stopPath_of_ge ω hmem.1)
  let f : StatePathL2 T → ℝ :=
    fun z ↦ u z.fst (repPathL2 z) - v z.fst (repPathL2 z) - ε * (T - z.fst)
  have hf_x₀ : f x₀ = gap - ε * (T - t) := by
    dsimp [f, gap]
    have heu := (hu_inv.eq_repPathL2 ht hω).symm
    have hev := (hv_inv.eq_repPathL2 ht hω).symm
    dsimp [x₀, mkStatePathL2] at heu hev ⊢
    linarith
  have hf_x₀_ge : gap / 2 ≤ f x₀ := by
    have h1 : ε * (T - t) ≤ gap / 2 := by
      have : T - t ≤ T + 1 := by linarith [ht.1]
      dsimp [ε]
      calc gap / (2 * (T + 1)) * (T - t)
          ≤ gap / (2 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = gap / 2 := by field_simp [show (T + 1) ≠ 0 by linarith]
    linarith [hf_x₀]
  have hf_bd : ∀ z ∈ causalL2 T, f z ≤ 2 * M := fun z hz ↦ by
    have hlp := repPathL2_stopPath_memLp hz
    have h1 := (abs_le.mp (hu_bd z.fst hz.1 (repPathL2 z) hlp)).2
    have h2 := (abs_le.mp (hv_bd z.fst hz.1 (repPathL2 z) hlp)).1
    have h3 : 0 ≤ ε * (T - z.fst) := mul_nonneg hε_pos.le (sub_nonneg.mpr hz.1.2)
    dsimp [f]; linarith
  have hf_usc : UpperSemicontinuousOn f (causalL2 T) := by
    have hcont : Continuous (fun z : StatePathL2 T ↦ ε * (T - z.fst)) :=
      continuous_const.mul (continuous_const.sub continuous_spT)
    intro z hz y hy
    have hsub_usc := huv_usc z hz
    let δ' := (y - f z) / 2
    have hδ' : 0 < δ' := by dsimp [δ']; linarith
    have h1 := hsub_usc (u z.fst (repPathL2 z) - v z.fst (repPathL2 z) + δ') (by linarith)
    have h2 : ∀ᶠ z' in 𝓝[causalL2 T] z, ε * (T - z.fst) - δ' < ε * (T - z'.fst) :=
      ((hcont.tendsto z).mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (show ε * (T - z.fst) - δ' < ε * (T - z.fst) by linarith))
    filter_upwards [h1, h2] with z' hz1 hz2
    dsimp [f, δ'] at hz1 hz2 ⊢; linarith
  -- Choose Borwein–Preiss scale `ρ > 0` so `w = 8 ρ²` and `ε_bp / δ_bp = ρ³` beat `ε`!
  let K : ℝ := 14 + 14 * (1 + Real.sqrt T) * L_p + 16 * (1 + T) * L_q + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let ρ : ℝ := min 1 (min (ε / (2 * K)) (gap / 4))
  have hρ_pos : 0 < ρ := lt_min one_pos (lt_min (div_pos hε_pos (by positivity)) (by linarith))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_K : ρ ≤ ε / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_gap : ρ ≤ gap / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let ε_bp : ℝ := ρ ^ 4
  have hε_bp_pos : 0 < ε_bp := by dsimp [ε_bp]; positivity
  -- Use `M' := 2 * M + 1` and apply `borwein_preiss_quadratic` to the maximizer gap:
  let supVal : ℝ := ⨆ z : causalL2 T, f z.val
  have : Nonempty (causalL2 T) := ⟨⟨x₀, hx₀⟩⟩
  have hbdd_f : BddAbove (range fun z : causalL2 T ↦ f z.val) :=
    ⟨2 * M, by rintro _ ⟨z, rfl⟩; exact hf_bd z.val z.property⟩
  obtain ⟨⟨x₁, hx₁⟩, hx₁_lt⟩ := exists_lt_of_lt_ciSup (show supVal - ε_bp < supVal by linarith)
  have hx₁_approx : ∀ y ∈ causalL2 T, f y ≤ f x₁ + ε_bp := fun y hy ↦ by
    linarith [le_ciSup hbdd_f ⟨y, hy⟩, hx₁_lt]
  -- Ensure `f x₁` is close to `supVal ≥ f x₀ ≥ gap / 2`!
  have hf_x₁_ge : gap / 2 - ε_bp ≤ f x₁ := by
    linarith [le_ciSup hbdd_f ⟨x₀, hx₀⟩, hf_x₀_ge, hx₁_lt]
  obtain ⟨z₀, z, hz₀, hz, _, _, hdist_x₁, hf_z₀_ge, hc_summ, hc_tsum,
    _, hlin_summ, _, hlin_bd, hmax⟩ :=
    borwein_preiss_quadratic (isClosed_causalL2 hT) hx₁ hε_bp_pos hρ_pos hf_bd hf_usc hx₁_approx
  let w : ℝ := 8 * ε_bp / ρ ^ 2
  let c : ℕ → ℝ := fun n ↦ w * (1 / 2 : ℝ) ^ (n + 1)
  have hw_eq : w = 8 * ρ ^ 2 := by dsimp [w, ε_bp]; field_simp [hρ_pos.ne']
  have hε_bp_lt : ε_bp < gap / 2 := by
    have h1 : ρ ^ 4 ≤ ρ := by
      simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 4)
    have : ε_bp ≤ ρ := h1
    linarith [hρ_gap, hgap]
  have hf_z₀_pos : 0 < f z₀ := by linarith [hf_z₀_ge, hf_x₁_ge, hε_bp_lt]
  by_cases ht_eq : z₀.fst = T
  · have hlp := repPathL2_stopPath_memLp hz₀
    have hterm_z₀ : u z₀.fst (repPathL2 z₀) ≤ v z₀.fst (repPathL2 z₀) := by
      rw [ht_eq] at hlp ⊢; exact hterm (repPathL2 z₀) hlp
    dsimp [f] at hf_z₀_pos
    rw [ht_eq] at hf_z₀_pos hterm_z₀
    simp only [sub_self, mul_zero, sub_zero] at hf_z₀_pos
    linarith
  have ht₀_ico : z₀.fst ∈ Set.Ico 0 T := ⟨hz₀.1.1, lt_of_le_of_ne hz₀.1.2 ht_eq⟩
  have hω₀_lp := repPathL2_stopPath_memLp hz₀
  have hω₀_eq := repPathL2_toLp_eq hz₀
  have hc_sum : HasSum c w := by
    have h := hc_summ.hasSum
    change HasSum c _ at h
    have heq : (∑' n, c n) = w := hc_tsum
    rwa [heq] at h
  have hz_bd : ∃ R : ℝ, ∀ n, ‖z n‖ ≤ R := ⟨‖x₁‖ + ρ, fun n ↦ by
    have heq : z n = x₁ + (z n - x₁) := by abel
    rw [heq]; exact (norm_add_le _ _).trans (by linarith [hdist_x₁ n])⟩
  obtain ⟨hqp_c12, hqp_dt, hqp_dx⟩ := quadPen_isDupireC12 hT
    (fun n ↦ by dsimp [c, w]; positivity) hc_sum hz_bd
  obtain ⟨hqp_dx0, hqp_dxx0⟩ := hqp_dx z₀.fst ht₀_ico (repPathL2 z₀) hω₀_lp
  let C : ℝ := u z₀.fst (repPathL2 z₀) -
    (v z₀.fst (repPathL2 z₀) + ε * (T - z₀.fst) + quadPen T c z z₀.fst (repPathL2 z₀))
  let φ : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦
    v r ζ + ε * (T - r) + quadPen T c z r ζ + C
  have hφ_c12 : IsDupireC12 T φ :=
    ((hv.add (isDupireC12_linearTime T ε)).add hqp_c12).add (IsDupireC12.const T C)
  have hφ_touch : u z₀.fst (repPathL2 z₀) = φ z₀.fst (repPathL2 z₀) := by dsimp [φ, C]; ring
  have hφ_ge : ∀ s ∈ Ico z₀.fst T, ∀ ω',
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist z₀.fst (repPathL2 z₀) s ω' < 1 → u s ω' ≤ φ s ω' := fun s hs ω' hω' _ ↦ by
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hz₀.1.1.trans hs.1, hs.2.le⟩
    let zs : StatePathL2 T := mkStatePathL2 s (ω' s) (hω'.toLp (stopPath s ω'))
    have hzs : zs ∈ causalL2 T := by
      refine ⟨hs_icc, ?_⟩
      have h1 := hω'.coeFn_toLp
      change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 T)),
        (hω'.toLp (stopPath s ω') : ℝ → ℝ) r = stopPath s ω' r at h1
      rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
      filter_upwards [h1] with r hr hmem
      change r ∈ Set.Icc s T at hmem
      exact (hr ⟨hs_icc.1.trans hmem.1, hmem.2⟩).trans (stopPath_of_ge ω' hmem.1)
    have hm := hmax zs hzs
    have hq_s : (∑' n, c n * ‖zs - z n‖ ^ 2) = quadPen T c z s ω' :=
      (quadPen_eq_tsum_norm_sq c z hω').symm
    have hq_0 : (∑' n, c n * ‖z₀ - z n‖ ^ 2) = quadPen T c z z₀.fst (repPathL2 z₀) := by
      have := (quadPen_eq_tsum_norm_sq c z hω₀_lp).symm
      rw [repPathL2_eval, hω₀_eq] at this
      exact this
    have heu_s := hu_inv.eq_repPathL2 hs_icc hω'
    have hev_s := hv_inv.eq_repPathL2 hs_icc hω'
    dsimp [f, φ, C] at hm ⊢
    rw [hq_s, hq_0] at hm
    dsimp [zs, mkStatePathL2] at hm heu_s hev_s
    linarith
  have hsub_ineq := hu.2 z₀.fst ht₀_ico (repPathL2 z₀) φ hω₀_lp hφ_c12 hφ_touch ⟨1, one_pos, hφ_ge⟩
  have hφ_dt : dupireDt φ z₀.fst (repPathL2 z₀) =
      dupireDt v z₀.fst (repPathL2 z₀) - ε +
        2 * ∑' n, c n * (z₀.fst - (z n).fst) := by
    have h1 : HasDupireTimeDeriv (fun r _ ↦ ε * (T - r)) z₀.fst (repPathL2 z₀) (-ε) := by
      unfold HasDupireTimeDeriv
      exact ((((hasDerivAt_id (0 : ℝ)).const_add z₀.fst).const_sub T).const_mul ε
        |>.congr_deriv (by ring)).hasDerivWithinAt
    exact ((((hv.hasDt z₀.fst ht₀_ico (repPathL2 z₀)).add h1).add
      (hqp_dt z₀.fst ht₀_ico (repPathL2 z₀))).add
      (hasDupireTimeDeriv_const C z₀.fst (repPathL2 z₀))).eq_dupireDt |>.trans (by ring)
  have hφ_dx : dupireDx φ z₀.fst (repPathL2 z₀) =
      dupireDx v z₀.fst (repPathL2 z₀) + dupireDx (quadPen T c z) z₀.fst (repPathL2 z₀) := by
    have h1 : HasDupireSpaceDeriv (fun r _ ↦ ε * (T - r)) z₀.fst (repPathL2 z₀) 0 :=
      hasDupireSpaceDeriv_const (ε * (T - z₀.fst)) z₀.fst (repPathL2 z₀)
    have h2 := hasDupireSpaceDeriv_const C z₀.fst (repPathL2 z₀)
    have hdx_all := ((((hv.hasDx z₀.fst ht₀_ico (repPathL2 z₀)).add h1).add
      (hqp_c12.hasDx z₀.fst ht₀_ico (repPathL2 z₀))).add h2).eq_dupireDx
    simpa [φ] using hdx_all
  have hφ_dxx : dupireDxx φ z₀.fst (repPathL2 z₀) =
      dupireDxx v z₀.fst (repPathL2 z₀) + 2 * w * (1 + (T - z₀.fst)) := by
    have hdx_eq : ∀ ζ, dupireDx φ z₀.fst ζ =
        dupireDx v z₀.fst ζ + dupireDx (quadPen T c z) z₀.fst ζ := fun ζ ↦ by
      have h1 : HasDupireSpaceDeriv (fun r _ ↦ ε * (T - r)) z₀.fst ζ 0 :=
        hasDupireSpaceDeriv_const (ε * (T - z₀.fst)) z₀.fst ζ
      have h2 := hasDupireSpaceDeriv_const C z₀.fst ζ
      have hall := ((((hv.hasDx z₀.fst ht₀_ico ζ).add h1).add
        (hqp_c12.hasDx z₀.fst ht₀_ico ζ)).add h2).eq_dupireDx
      simpa [φ] using hall
    have h : HasDupireSpaceDeriv2 φ z₀.fst (repPathL2 z₀)
        (dupireDxx v z₀.fst (repPathL2 z₀) + 2 * w * (1 + (T - z₀.fst))) := by
      unfold HasDupireSpaceDeriv2
      simp_rw [hdx_eq]
      exact (hv.hasDxx z₀.fst ht₀_ico (repPathL2 z₀)).add hqp_dxx0
    exact h.eq_dupireDxx
  rw [hφ_dt, hφ_dx, hφ_dxx] at hsub_ineq
  have hsup_z₀ := hsup z₀.fst ht₀_ico (repPathL2 z₀) hω₀_lp
  have hlip := hH_lip z₀.fst ht₀_ico (repPathL2 z₀)
    (dupireDx v z₀.fst (repPathL2 z₀)) (dupireDxx v z₀.fst (repPathL2 z₀))
    (dupireDx (quadPen T c z) z₀.fst (repPathL2 z₀)) (2 * w * (1 + (T - z₀.fst)))
  obtain ⟨hdt_bd, hdx_bd⟩ := quadPen_deriv_bounds hT hε_bp_pos hρ_pos
    (fun n ↦ by positivity) ht₀_ico hω₀_lp hω₀_eq (hlin_summ z₀) hlin_bd
  have hqp_dx_bd : |dupireDx (quadPen T c z) z₀.fst (repPathL2 z₀)| ≤
      14 * (1 + Real.sqrt T) * ε_bp / ρ := by
    rw [hqp_dx0.eq_dupireDx]; exact hdx_bd
  have hdt_bd' : |2 * ∑' n, c n * (z₀.fst - (z n).fst)| ≤ 14 * ρ := by
    have hdiv : 14 * ε_bp / ρ = 14 * ρ ^ 3 := by
      change 14 * ρ ^ 4 / ρ = 14 * ρ ^ 3; field_simp [hρ_pos.ne']
    have hρ3 : ρ ^ 3 ≤ ρ := by
      simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 3)
    calc |2 * ∑' n, c n * (z₀.fst - (z n).fst)| ≤ 14 * ε_bp / ρ := hdt_bd
      _ = 14 * ρ ^ 3 := hdiv
      _ ≤ 14 * ρ := by linarith
  have hdx_bd' : |dupireDx (quadPen T c z) z₀.fst (repPathL2 z₀)| ≤ 14 * (1 + Real.sqrt T) * ρ := by
    have : 14 * (1 + Real.sqrt T) * ε_bp / ρ = 14 * (1 + Real.sqrt T) * ρ ^ 3 := by
      change 14 * (1 + Real.sqrt T) * ρ ^ 4 / ρ = 14 * (1 + Real.sqrt T) * ρ ^ 3
      field_simp [hρ_pos.ne']
    rw [this] at hqp_dx_bd
    have hρ3 : ρ ^ 3 ≤ ρ := by
      simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 3)
    have hnn : 0 ≤ 14 * (1 + Real.sqrt T) := by positivity
    calc |dupireDx (quadPen T c z) z₀.fst (repPathL2 z₀)|
        ≤ 14 * (1 + Real.sqrt T) * ρ ^ 3 := hqp_dx_bd
      _ ≤ 14 * (1 + Real.sqrt T) * ρ := mul_le_mul_of_nonneg_left hρ3 hnn
  have hdxx_bd' : |2 * w * (1 + (T - z₀.fst))| ≤ 16 * (1 + T) * ρ := by
    have hnn : 0 ≤ 2 * w * (1 + (T - z₀.fst)) := by
      rw [hw_eq]; have := ht₀_ico.2; positivity
    rw [abs_of_nonneg hnn, hw_eq]
    have hρ2 : ρ ^ 2 ≤ ρ := by
      simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 2)
    have hT1 : 1 + (T - z₀.fst) ≤ 1 + T := by linarith [ht₀_ico.1]
    calc 2 * (8 * ρ ^ 2) * (1 + (T - z₀.fst))
        = 16 * (1 + (T - z₀.fst)) * ρ ^ 2 := by ring
      _ ≤ 16 * (1 + T) * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
      _ ≤ 16 * (1 + T) * ρ := mul_le_mul_of_nonneg_left hρ2 (by linarith)
  have hsum_err : ε ≤ K * ρ := by
    have h1 := le_abs_self (2 * ∑' n, c n * (z₀.fst - (z n).fst))
    have hm1 := mul_le_mul_of_nonneg_left hdx_bd' hLp
    have hm2 := mul_le_mul_of_nonneg_left hdxx_bd' hLq
    dsimp [K]
    linarith [hsub_ineq, hsup_z₀, hlip, h1, hdt_bd', hm1, hm2, hρ_pos]
  have hKρ : K * ρ ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hρ_K hK_pos.le
    have hsimp : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK_pos.ne']
    linarith
  linarith [hε_pos]

/-- **Symmetric Second-Order Path-Dependent Comparison (classical subsolution vs viscosity
supersolution), ZERO `hmax`!**
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Sections 4 & 5, partial comparison principle" (relation := adapted)]
theorem pd_classical_vs_visc_comparison_no_hmax {T M L_p L_q : ℝ} (hT : 0 ≤ T)
    (hLp : 0 ≤ L_p) (hLq : 0 ≤ L_q)
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsDupireC12 T u) (hv : IsPDViscSuperL2 T H v)
    (hu_inv : IsL2Invariant T u) (hv_inv : IsL2Invariant T v)
    (hu_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |u t ω| ≤ M)
    (hv_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |v t ω| ≤ M)
    (huv_usc : UpperSemicontinuousOn
      (fun z : StatePathL2 T ↦ u z.fst (repPathL2 z) - v z.fst (repPathL2 z)) (causalL2 T))
    (hH_lip : ∀ t ∈ Set.Ico 0 T, ∀ ω p q dp dq,
      H t ω p q ≤ H t ω (p - dp) (q - dq) + L_p * |dp| + L_q * |dq|)
    (hsub : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      -dupireDt u t ω - H t ω (dupireDx u t ω) (dupireDxx u t ω) ≤ 0)
    (hterm : ∀ ω, MemLp (stopPath T ω) 2 (volume.restrict (Set.Icc 0 T)) → u T ω ≤ v T ω) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) → u t ω ≤
      v t ω := by
  let Hneg : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ := fun t ω p q ↦ -H t ω (-p) (-q)
  have hv_sub : IsPDViscSubL2 T Hneg (fun t ω ↦ -v t ω) := by
    refine ⟨fun t ht ω ω' h ↦ congrArg Neg.neg (hv.1 t ht ω ω' h), ?_⟩
    intro t ht ω φ hω hφ htouch ⟨δ, hδ, hle⟩
    have hneg_touch : v t ω = -φ t ω := by linarith
    have hneg_le : ∀ s ∈ Ico t T, ∀ ω',
        MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
        pathDist t ω s ω' < δ → (-φ s ω') ≤ v s ω' :=
      fun s hs ω' hω' hd ↦ by linarith [hle s hs ω' hω' hd]
    have hsup := hv.2 t ht ω (fun r ζ ↦ -φ r ζ) hω hφ.neg hneg_touch ⟨δ, hδ, hneg_le⟩
    have hdt : dupireDt (fun r ζ ↦ -φ r ζ) t ω = -dupireDt φ t ω := by
      have := ((hasDupireTimeDeriv_const 0 t ω).sub (hφ.hasDt t ht ω)).eq_dupireDt
      simpa using this
    have hdx : dupireDx (fun r ζ ↦ -φ r ζ) t ω = -dupireDx φ t ω := by
      have := ((hasDupireSpaceDeriv_const 0 t ω).sub (hφ.hasDx t ht ω)).eq_dupireDx
      simpa using this
    have hdxx : dupireDxx (fun r ζ ↦ -φ r ζ) t ω = -dupireDxx φ t ω := by
      have hdx_eq : ∀ ζ, dupireDx (fun r ξ ↦ -φ r ξ) t ζ = -dupireDx φ t ζ := fun ζ ↦ by
        simpa using ((hasDupireSpaceDeriv_const 0 t ζ).sub (hφ.hasDx t ht ζ)).eq_dupireDx
      have h : HasDupireSpaceDeriv2 (fun r ξ ↦ -φ r ξ) t ω (-dupireDxx φ t ω) := by
        unfold HasDupireSpaceDeriv2
        simp_rw [hdx_eq]
        exact (hφ.hasDxx t ht ω).neg
      exact h.eq_dupireDxx
    rw [hdt, hdx, hdxx] at hsup
    dsimp [Hneg]; linarith
  have hu_sup : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      0 ≤ -dupireDt (fun r ζ ↦ -u r ζ) t ω -
        Hneg t ω (dupireDx (fun r ζ ↦ -u r ζ) t ω) (dupireDxx (fun r ζ ↦ -u r ζ) t ω) := by
    intro t ht ω hω
    have hdt : dupireDt (fun r ζ ↦ -u r ζ) t ω = -dupireDt u t ω := by
      simpa using ((hasDupireTimeDeriv_const 0 t ω).sub (hu.hasDt t ht ω)).eq_dupireDt
    have hdx : dupireDx (fun r ζ ↦ -u r ζ) t ω = -dupireDx u t ω := by
      simpa using ((hasDupireSpaceDeriv_const 0 t ω).sub (hu.hasDx t ht ω)).eq_dupireDx
    have hdxx : dupireDxx (fun r ζ ↦ -u r ζ) t ω = -dupireDxx u t ω := by
      have hdx_eq : ∀ ζ, dupireDx (fun r ξ ↦ -u r ξ) t ζ = -dupireDx u t ζ := fun ζ ↦ by
        simpa using ((hasDupireSpaceDeriv_const 0 t ζ).sub (hu.hasDx t ht ζ)).eq_dupireDx
      have h : HasDupireSpaceDeriv2 (fun r ξ ↦ -u r ξ) t ω (-dupireDxx u t ω) := by
        unfold HasDupireSpaceDeriv2
        simp_rw [hdx_eq]
        exact (hu.hasDxx t ht ω).neg
      exact h.eq_dupireDxx
    rw [hdt, hdx, hdxx]; dsimp [Hneg]
    simp only [neg_neg]; linarith [hsub t ht ω hω]
  have hHneg_lip : ∀ t ∈ Set.Ico 0 T, ∀ ω p q dp dq,
      Hneg t ω (p + dp) (q + dq) ≤ Hneg t ω p q + L_p * |dp| + L_q * |dq| := by
    intro t ht ω p q dp dq
    dsimp [Hneg]
    have := hH_lip t ht ω (-p) (-q) dp dq
    have h1 : -p - dp = -(p + dp) := by ring
    have h2 : -q - dq = -(q + dq) := by ring
    rw [h1, h2] at this; linarith
  have hres := pd_visc_vs_classical_comparison_no_hmax (H := Hneg)
    (u := fun t ω ↦ -v t ω) (v := fun t ω ↦ -u t ω) hT hLp hLq hv_sub hu.neg
    (fun t ht ω ω' h1 h2 ↦ congrArg Neg.neg (hv_inv t ht ω ω' h1 h2))
    (fun t ht ω ω' h1 h2 ↦ congrArg Neg.neg (hu_inv t ht ω ω' h1 h2))
    (fun t ht ω hω ↦ by simpa using hv_bd t ht ω hω)
    (fun t ht ω hω ↦ by simpa using hu_bd t ht ω hω)
    (by
      have heq : (fun z : StatePathL2 T ↦ -v z.fst (repPathL2 z) - -u z.fst (repPathL2 z)) =
          fun z ↦ u z.fst (repPathL2 z) - v z.fst (repPathL2 z) := by ext z; ring
      rwa [heq])
    hHneg_lip hu_sup (fun ω hω ↦ by linarith [hterm ω hω])
  intro t ht ω hω; linarith [hres t ht ω hω]

/-- **Second-Order Path-Dependent Classical Comparison with ZERO `hmax` and ZERO assumed
optimality conditions** (corollary of `pd_visc_vs_classical_comparison_no_hmax`).
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Sections 4 & 6, comparison principle" (relation := adapted)]
theorem pd_comparison_no_hmax {T M L_p L_q : ℝ} (hT : 0 ≤ T)
    (hLp : 0 ≤ L_p) (hLq : 0 ≤ L_q)
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsDupireC12 T u) (hv : IsDupireC12 T v)
    (hu_inv : IsL2Invariant T u) (hv_inv : IsL2Invariant T v)
    (hu_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |u t ω| ≤ M)
    (hv_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |v t ω| ≤ M)
    (huv_usc : UpperSemicontinuousOn
      (fun z : StatePathL2 T ↦ u z.fst (repPathL2 z) - v z.fst (repPathL2 z)) (causalL2 T))
    (hH_ell : ∀ t ∈ Set.Ico 0 T, ∀ ω p q₁ q₂, q₁ ≤ q₂ → H t ω p q₁ ≤ H t ω p q₂)
    (hH_lip : ∀ t ∈ Set.Ico 0 T, ∀ ω p q dp dq,
      H t ω (p + dp) (q + dq) ≤ H t ω p q + L_p * |dp| + L_q * |dq|)
    (hsub : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      -dupireDt u t ω - H t ω (dupireDx u t ω) (dupireDxx u t ω) ≤ 0)
    (hsup : ∀ t ∈ Set.Ico 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      0 ≤ -dupireDt v t ω - H t ω (dupireDx v t ω) (dupireDxx v t ω))
    (hterm : ∀ ω, MemLp (stopPath T ω) 2 (volume.restrict (Set.Icc 0 T)) → u T ω ≤ v T ω) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) → u t ω ≤
      v t ω := by
  have hu_visc : IsPDViscSubL2 T H u := by
    refine ⟨hu.nonAntic, fun t ht ω φ hω hφ htouch ⟨δ, hδ, hle⟩ ↦ ?_⟩
    -- Vertical first- and second-order optimality via `bumpPath`, horizontal via `stopPath`.
    let g : ℝ → ℝ := fun h ↦ u t (bumpPath t h ω) - φ t (bumpPath t h ω)
    have hg_loc : IsLocalMax g 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hd : pathDist t ω t (bumpPath t h ω) < δ := by
        rwa [pathDist_bumpPath_eq ht.1 h ω]
      have hbm := (memLp_stopPath_bumpPath_iff T t h ω).mpr hω
      dsimp [g]; rw [bumpPath_zero]; linarith [hle t ⟨le_rfl, ht.2⟩ (bumpPath t h ω) hbm hd]
    have hg_hd : HasDerivAt g (dupireDx u t ω - dupireDx φ t ω) 0 :=
      (hu.hasDx t ht ω).sub (hφ.hasDx t ht ω)
    have hdx : dupireDx u t ω = dupireDx φ t ω := by
      linarith [hg_loc.hasDerivAt_eq_zero hg_hd]
    let g' : ℝ → ℝ := fun h ↦ dupireDx u t (bumpPath t h ω) - dupireDx φ t (bumpPath t h ω)
    have hg_hd_all : ∀ h, HasDerivAt g (g' h) h := fun h ↦ by
      have h1 : HasDerivAt (fun s ↦ u t (bumpPath t (h + s) ω))
          (dupireDx u t (bumpPath t h ω)) 0 :=
        (hu.hasDx t ht (bumpPath t h ω)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only; rw [bumpPath_add])
      have h2 : HasDerivAt (fun s ↦ φ t (bumpPath t (h + s) ω))
          (dupireDx φ t (bumpPath t h ω)) 0 :=
        (hφ.hasDx t ht (bumpPath t h ω)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only; rw [bumpPath_add])
      have hsh := h1.sub h2
      have hc := HasDerivAt.comp_of_eq h hsh ((hasDerivAt_id h).sub_const h) (sub_self h).symm
      exact (hc.congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp [Function.comp_def, g, g']
          rw [add_sub_cancel])
    have hg'_hd : HasDerivAt g' (dupireDxx u t ω - dupireDxx φ t ω) 0 :=
      (hu.hasDxx t ht ω).sub (hφ.hasDxx t ht ω)
    have hdxx : dupireDxx u t ω ≤ dupireDxx φ t ω := by
      by_contra hpos; push Not at hpos
      have hlim : Tendsto (fun h : ℝ ↦ (g' h - g' 0) / h) (𝓝[>] 0)
          (𝓝 (dupireDxx u t ω - dupireDxx φ t ω)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hg'_hd).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')).congr fun x ↦ by
          simp [slope_def_field]
      have hg'0 : g' 0 = 0 := by dsimp [g']; rw [bumpPath_zero]; linarith
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g' h := by
        filter_upwards [hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hpos)), self_mem_nhdsWithin]
          with h hslope h0
        have := (div_pos_iff_of_pos_right h0).mp hslope; linarith
      obtain ⟨η, hη, hpos_g'⟩ := Metric.mem_nhdsWithin_iff.mp hev
      let r := min (η / 2) (δ / 2)
      have hr : 0 < r := lt_min (by linarith) (by linarith)
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hr
        (fun x _ ↦ (hg_hd_all x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_hd_all x).differentiableAt.differentiableWithinAt)
      rw [(hg_hd_all c).deriv] at hslope
      have hc_pos : 0 < g' c := hpos_g' ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
        linarith [hc.2, min_le_left (η / 2) (δ / 2)], hc.1⟩
      have hgt : 0 < g r - g 0 := by
        have := (div_pos_iff_of_pos_right (by linarith : 0 < r - 0)).mp (hslope ▸ hc_pos)
        linarith
      have hbm := (memLp_stopPath_bumpPath_iff T t r ω).mpr hω
      have hd : pathDist t ω t (bumpPath t r ω) < δ := by
        rw [pathDist_bumpPath_eq ht.1 r ω, abs_of_pos hr]
        linarith [min_le_right (η / 2) (δ / 2)]
      have hle_r := hle t ⟨le_rfl, ht.2⟩ (bumpPath t r ω) hbm hd
      dsimp [g] at hgt; rw [bumpPath_zero] at hgt; linarith
    -- Horizontal right derivative via `stopPath`.
    let k : ℝ → ℝ := fun h ↦ u (t + h) (stopPath t ω) - φ (t + h) (stopPath t ω)
    have hk_hd : HasDerivWithinAt k (dupireDt u t ω - dupireDt φ t ω) (Ici 0) 0 :=
      (hu.hasDt t ht ω).sub (hφ.hasDt t ht ω)
    have hdt : dupireDt u t ω ≤ dupireDt φ t ω := by
      by_contra hpos; push Not at hpos
      have hlim : Tendsto (fun h : ℝ ↦ (k h - k 0) / h) (𝓝[>] 0)
          (𝓝 (dupireDt u t ω - dupireDt φ t ω)) :=
        ((hasDerivWithinAt_iff_tendsto_slope.mp hk_hd).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)).congr fun x ↦ by
          simp [slope_def_field]
      have hev_s : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < (k h - k 0) / h :=
        hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hpos))
      have hev_in : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo (0 : ℝ) (min (T - t) (δ ^ 2)) :=
        Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht.2) (by positivity))
      obtain ⟨h, hh_pos, hh_mem⟩ := (hev_s.and hev_in).exists
      have hlt_k : 0 < k h - k 0 := (div_pos_iff_of_pos_right hh_mem.1).mp hh_pos
      have hcomp : stopPath (t + h) (stopPath t ω) = stopPath t ω := by
        ext r; simp only [stopPath, min_assoc, min_eq_right (by linarith [hh_mem.1] : t ≤ t + h)]
      have hsp_lp : MemLp (stopPath (t + h) (stopPath t ω)) 2 (volume.restrict (Set.Icc 0 T)) := by
        rwa [hcomp]
      have hd : pathDist t ω (t + h) (stopPath t ω) < δ := by
        unfold pathDist
        rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh_mem.1, hcomp,
          show (fun r ↦ stopPath t ω r - stopPath t ω r) = fun _ ↦ 0 by ext r; ring,
          pathNorm_eq_zero_of_eq_zero (le_max_of_le_left ht.1) (fun _ _ ↦ rfl), add_zero]
        have hsq : h < δ ^ 2 := hh_mem.2.trans_le (min_le_right _ _)
        exact (Real.sqrt_lt' hδ).mpr hsq
      have hle_h := hle (t + h) ⟨by linarith [hh_mem.1], by
        linarith [hh_mem.2.trans_le (min_le_left _ _)]⟩ (stopPath t ω) hsp_lp hd
      dsimp [k] at hlt_k
      rw [add_zero, hu.nonAntic.eq_stopPath ⟨ht.1, ht.2.le⟩ ω,
        hφ.nonAntic.eq_stopPath ⟨ht.1, ht.2.le⟩ ω] at hlt_k
      linarith
    have h1 := hsub t ht ω hω
    have h3 := hH_ell t ht ω (dupireDx u t ω) (dupireDxx u t ω) (dupireDxx φ t ω) hdxx
    rw [hdx] at h3 h1; linarith
  exact pd_visc_vs_classical_comparison_no_hmax hT hLp hLq hu_visc hv hu_inv hv_inv
    hu_bd hv_bd huv_usc hH_lip hsup hterm

private lemma quadPairPen_isDupireC12 {T α β : ℝ} (hT : 0 ≤ T) (z : StatePathL2 T) :
    IsDupireC12 T (fun r ζ ↦ (α / 2) * ((r - z.fst) ^ 2 + (ζ r - z.snd.fst) ^ 2) +
      (β / 2) * safeStopL2Sq T z.snd.snd r ζ) ∧
    (∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireTimeDeriv
      (fun r' ζ' ↦ (α / 2) * ((r' - z.fst) ^ 2 + (ζ' r' - z.snd.fst) ^ 2) +
        (β / 2) * safeStopL2Sq T z.snd.snd r' ζ') r ζ (α * (r - z.fst))) ∧
    (∀ r ∈ Set.Ico 0 T, ∀ ζ (hζ : MemLp (stopPath r ζ) 2 (volume.restrict (Set.Icc 0 T))),
      HasDupireSpaceDeriv
        (fun r' ζ' ↦ (α / 2) * ((r' - z.fst) ^ 2 + (ζ' r' - z.snd.fst) ^ 2) +
          (β / 2) * safeStopL2Sq T z.snd.snd r' ζ') r ζ
        (α * (ζ r - z.snd.fst) +
          β * @inner ℝ _ _ (hζ.toLp (stopPath r ζ) - z.snd.snd) (tailInd T r))) := by
  let P1 : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ (r - z.fst) ^ 2 + (ζ r - z.snd.fst) ^ 2
  have hP1_dt : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireTimeDeriv P1 r ζ (2 * (r - z.fst)) :=
    fun r _ ζ ↦ by
      unfold HasDupireTimeDeriv P1
      have h1 : HasDerivAt (fun h : ℝ ↦ (r + h - z.fst) ^ 2) (2 * (r - z.fst)) 0 := by
        have hlin := ((hasDerivAt_id (0 : ℝ)).const_add r).sub_const z.fst
        have hsq := ((hasDerivAt_pow 2 (r + 0 - z.fst)).comp (0 : ℝ) hlin)
        exact hsq.congr_deriv (by ring)
      have h2 : HasDerivWithinAt (fun h : ℝ ↦ (stopPath r ζ (r + h) - z.snd.fst) ^ 2)
          0 (Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ici 0) ((ζ r - z.snd.fst) ^ 2)).congr
          (fun h hh ↦ by rw [stopPath_of_ge ζ (by linarith [show (0 : ℝ) ≤ h from hh])])
          (by rw [add_zero, stopPath_of_ge ζ le_rfl])
      simpa using h1.hasDerivWithinAt.fun_add h2
  have hP1_dx : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireSpaceDeriv P1 r ζ (2 * (ζ r - z.snd.fst)) :=
    fun r _ ζ ↦ by
      unfold HasDupireSpaceDeriv P1
      have h1 := hasDerivAt_const (0 : ℝ) ((r - z.fst) ^ 2)
      have h2 : HasDerivAt (fun h : ℝ ↦ (bumpPath r h ζ r - z.snd.fst) ^ 2)
          (2 * (ζ r - z.snd.fst)) 0 := by
        have hlin := ((hasDerivAt_id (0 : ℝ)).const_add (ζ r)).sub_const z.snd.fst
        have hsq := ((hasDerivAt_pow 2 (ζ r + 0 - z.snd.fst)).comp (0 : ℝ) hlin)
        exact (hsq.congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun h ↦ by
            dsimp only [Function.comp_def, id]
            rw [bumpPath_of_ge h ζ le_rfl])
      simpa using h1.fun_add h2
  have hP1_dxx : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireSpaceDeriv2 P1 r ζ 2 :=
    fun r hr ζ ↦ by
      unfold HasDupireSpaceDeriv2
      have hval : ∀ h, dupireDx P1 r (bumpPath r h ζ) = 2 * (ζ r - z.snd.fst) + 2 * h :=
        fun h ↦ by
          rw [(hP1_dx r hr (bumpPath r h ζ)).eq_dupireDx, bumpPath_of_ge h ζ le_rfl]; ring
      simp_rw [hval]
      have hlin := (hasDerivAt_const (0 : ℝ) (2 * (ζ r - z.snd.fst))).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      simpa using hlin
  have hP1_c12 : IsDupireC12 T P1 :=
    { nonAntic := fun r hr ω₁ ω₂ h ↦ by dsimp [P1]; rw [h r ⟨hr.1, le_rfl⟩]
      hasDt := fun r hr ζ ↦ (hP1_dt r hr ζ).eq_dupireDt ▸ hP1_dt r hr ζ
      hasDx := fun r hr ζ ↦ (hP1_dx r hr ζ).eq_dupireDx ▸ hP1_dx r hr ζ
      hasDxx := fun r hr ζ ↦ (hP1_dxx r hr ζ).eq_dupireDxx ▸ hP1_dxx r hr ζ }
  have hs := singlePen_isDupireC12 hT z
  have hP2_eq : safeStopL2Sq T z.snd.snd = fun r ζ ↦ singlePen T z r ζ - P1 r ζ := by
    ext r ζ; unfold singlePen P1; ring
  have hP2_c12 : IsDupireC12 T (safeStopL2Sq T z.snd.snd) := hP2_eq ▸ hs.1.sub hP1_c12
  refine ⟨(hP1_c12.const_mul (α / 2)).add (hP2_c12.const_mul (β / 2)), ?_, ?_⟩
  · intro r hr ζ
    have hP2_dt : HasDupireTimeDeriv (safeStopL2Sq T z.snd.snd) r ζ 0 := by
      unfold HasDupireTimeDeriv
      exact (hasDerivWithinAt_const 0 (Ici 0) (safeStopL2Sq T z.snd.snd r ζ)).congr
        (fun h hh ↦ safeStopL2Sq_stopPath_eq hh z.snd.snd ζ)
        (by
          have h0 := safeStopL2Sq_stopPath_eq (t := r) (h := 0) le_rfl z.snd.snd ζ
          simpa only [add_zero] using h0)
    exact (((hP1_dt r hr ζ).const_mul (α / 2)).add (hP2_dt.const_mul (β / 2))).congr_deriv
      (by ring)
  · intro r hr ζ hζ
    have hP2_dx : HasDupireSpaceDeriv (safeStopL2Sq T z.snd.snd) r ζ
        (2 * @inner ℝ _ _ (hζ.toLp (stopPath r ζ) - z.snd.snd) (tailInd T r)) := by
      have := (hs.2.2 r hr ζ hζ).1.sub (hP1_dx r hr ζ)
      rw [← hP2_eq] at this
      exact this.congr_deriv (by ring)
    exact (((hP1_dx r hr ζ).const_mul (α / 2)).add (hP2_dx.const_mul (β / 2))).congr_deriv
      (by ring)

/-- Auxiliary viscosity-doubling step for `pd_visc_comparison_first_order_no_hmax`, isolated as a
separate lemma so the kernel checks each piece independently with bounded `whnf`. -/
private lemma first_order_doubling_visc_ineq {T M L_p L_H α β ε ε_bp ρ : ℝ}
    (hT : 0 ≤ T) (hLp : 0 ≤ L_p) (hLH : 0 ≤ L_H) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hε_pos : 0 < ε) (hε_bp_pos : 0 < ε_bp) (hρ_pos : 0 < ρ)
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsPDViscSubL2 T (fun t ω p _ ↦ H t ω p) u)
    (hv : IsPDViscSuperL2 T (fun t ω p _ ↦ H t ω p) v)
    (hu_inv : IsL2Invariant T u) (hv_inv : IsL2Invariant T v)
    (hH_lip_p : ∀ t ∈ Set.Ico 0 T, ∀ ω p₁ p₂, |H t ω p₁ - H t ω p₂| ≤ L_p * |p₁ - p₂|)
    (hH_lip_z : ∀ z₁ z₂ : StatePathL2 T, z₁ ∈ causalL2 T → z₂ ∈ causalL2 T →
      z₁.fst < T → z₂.fst < T → ∀ p,
      |H z₁.fst (repPathL2 z₁) p - H z₂.fst (repPathL2 z₂) p| ≤ L_H * ‖z₁ - z₂‖)
    {c : ℕ → ℝ} {w : ℝ} (hc_nn : ∀ n, 0 ≤ c n) (hc_sum : HasSum c w)
    (hc_summ : Summable c)
    {p₁ p₀ : WithLp 2 (StatePathL2 T × StatePathL2 T)}
    {qseq : ℕ → WithLp 2 (StatePathL2 T × StatePathL2 T)}
    (hz1_mem : p₀.fst ∈ causalL2 T) (hz2_mem : p₀.snd ∈ causalL2 T)
    (ht1_ico : p₀.fst.fst ∈ Set.Ico 0 T) (ht2_ico : p₀.snd.fst ∈ Set.Ico 0 T)
    (hdist_p₁ : ∀ n, ‖qseq n - p₁‖ ≤ ρ)
    (hlin_summ : Summable fun n ↦ c n * ‖p₀ - qseq n‖)
    (hlin_bd : (∑' n, c n * ‖p₀ - qseq n‖) ≤ 7 * ε_bp / ρ)
    (hmax : ∀ y ∈ { p : WithLp 2 (StatePathL2 T × StatePathL2 T) |
        p.fst ∈ causalL2 T ∧ p.snd ∈ causalL2 T },
      (u y.fst.fst (repPathL2 y.fst) - v y.snd.fst (repPathL2 y.snd) -
        (α / 2) * ((y.fst.fst - y.snd.fst) ^ 2 + (y.fst.snd.fst - y.snd.snd.fst) ^ 2) -
        (β / 2) * ‖y.fst.snd.snd - y.snd.snd.snd‖ ^ 2 - ε * (T - y.fst.fst)) -
        (∑' n, c n * ‖y - qseq n‖ ^ 2) ≤
      (u p₀.fst.fst (repPathL2 p₀.fst) - v p₀.snd.fst (repPathL2 p₀.snd) -
        (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) -
        (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 - ε * (T - p₀.fst.fst)) -
        (∑' n, c n * ‖p₀ - qseq n‖ ^ 2)) :
    ∃ (dt1 dt2 dx1 dx2 p1 p2 : ℝ),
      |dt1| ≤ 14 * ε_bp / ρ ∧ |dt2| ≤ 14 * ε_bp / ρ ∧
      |dx1| ≤ 14 * (1 + Real.sqrt T) * ε_bp / ρ ∧
      |dx2| ≤ 14 * (1 + Real.sqrt T) * ε_bp / ρ ∧
      |p1 - p2| ≤ β * (‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ * Real.sqrt |p₀.fst.fst - p₀.snd.fst|) +
        |dx1| + |dx2| ∧
      ε ≤ dt1 + dt2 + L_p * |p1 - p2| + L_H * ‖p₀.fst - p₀.snd‖ := by
  let _ := hM; let _ := hα_pos; let _ := hε_pos; let _ := hLp; let _ := hLH
  let D := WithLp 2 (StatePathL2 T × StatePathL2 T)
  let q1 : ℕ → StatePathL2 T := fun n ↦ (qseq n).fst
  let q2 : ℕ → StatePathL2 T := fun n ↦ (qseq n).snd
  have hnorm_split : ∀ p q : D, ‖p - q‖ ^ 2 = ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 :=
    fun p q ↦ WithLp.prod_norm_sq_eq_of_L2 (p - q)
  have hcomp_1 : ∀ n, ‖p₀.fst - q1 n‖ ≤ ‖p₀ - qseq n‖ := fun n ↦ by
    have := hnorm_split p₀ (qseq n)
    nlinarith [sq_nonneg ‖p₀.snd - q2 n‖, norm_nonneg (p₀.fst - q1 n), norm_nonneg (p₀ - qseq n)]
  have hcomp_2 : ∀ n, ‖p₀.snd - q2 n‖ ≤ ‖p₀ - qseq n‖ := fun n ↦ by
    have := hnorm_split p₀ (qseq n)
    nlinarith [sq_nonneg ‖p₀.fst - q1 n‖, norm_nonneg (p₀.snd - q2 n), norm_nonneg (p₀ - qseq n)]
  have hlin1_s : Summable (fun n ↦ c n * ‖p₀.fst - q1 n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc_nn n) (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hcomp_1 n) (hc_nn n)) hlin_summ
  have hlin2_s : Summable (fun n ↦ c n * ‖p₀.snd - q2 n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc_nn n) (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hcomp_2 n) (hc_nn n)) hlin_summ
  have hlin1_bd : (∑' n, c n * ‖p₀.fst - q1 n‖) ≤ 7 * ε_bp / ρ :=
    (hlin1_s.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hcomp_1 n) (hc_nn n))
      hlin_summ).trans hlin_bd
  have hlin2_bd : (∑' n, c n * ‖p₀.snd - q2 n‖) ≤ 7 * ε_bp / ρ :=
    (hlin2_s.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hcomp_2 n) (hc_nn n))
      hlin_summ).trans hlin_bd
  have hq1_bd : ∃ R : ℝ, ∀ n, ‖q1 n‖ ≤ R := ⟨‖p₁.fst‖ + ρ, fun n ↦ by
    have h1 : ‖q1 n - p₁.fst‖ ≤ ‖qseq n - p₁‖ := by
      have := hnorm_split (qseq n) p₁
      nlinarith [sq_nonneg ‖q2 n - p₁.snd‖, norm_nonneg (q1 n - p₁.fst), norm_nonneg (qseq n - p₁)]
    have heq : q1 n = p₁.fst + (q1 n - p₁.fst) := by abel
    rw [heq]; exact (norm_add_le _ _).trans (by linarith [h1, hdist_p₁ n])⟩
  have hq2_bd : ∃ R : ℝ, ∀ n, ‖q2 n‖ ≤ R := ⟨‖p₁.snd‖ + ρ, fun n ↦ by
    have h1 : ‖q2 n - p₁.snd‖ ≤ ‖qseq n - p₁‖ := by
      have := hnorm_split (qseq n) p₁
      nlinarith [sq_nonneg ‖q1 n - p₁.fst‖, norm_nonneg (q2 n - p₁.snd), norm_nonneg (qseq n - p₁)]
    have heq : q2 n = p₁.snd + (q2 n - p₁.snd) := by abel
    rw [heq]; exact (norm_add_le _ _).trans (by linarith [h1, hdist_p₁ n])⟩
  obtain ⟨hqp1_c12, hqp1_dt, hqp1_dx⟩ := quadPen_isDupireC12 hT hc_nn hc_sum hq1_bd
  obtain ⟨hqp2_c12, hqp2_dt, hqp2_dx⟩ := quadPen_isDupireC12 hT hc_nn hc_sum hq2_bd
  obtain ⟨hP1_c12, hP1_dt, hP1_dx⟩ := quadPairPen_isDupireC12 (α := α) (β := β) hT p₀.snd
  obtain ⟨hP2_c12, hP2_dt, hP2_dx⟩ := quadPairPen_isDupireC12 (α := α) (β := β) hT p₀.fst
  have hω1_lp := repPathL2_stopPath_memLp hz1_mem
  have hω2_lp := repPathL2_stopPath_memLp hz2_mem
  have hω1_eq := repPathL2_toLp_eq hz1_mem
  have hω2_eq := repPathL2_toLp_eq hz2_mem
  have hsumm_q1_sq : ∀ z : StatePathL2 T, Summable (fun n ↦ c n * ‖z - q1 n‖ ^ 2) := fun z ↦ by
    obtain ⟨R, hR⟩ := hq1_bd
    exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc_nn n) (sq_nonneg _))
      (fun n ↦ by
        have h1 : ‖z - q1 n‖ ≤ ‖z‖ + R := (norm_sub_le _ _).trans (by linarith [hR n])
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hc_nn n))
      (hc_summ.mul_right ((‖z‖ + R) ^ 2))
  have hsumm_q2_sq : ∀ z : StatePathL2 T, Summable (fun n ↦ c n * ‖z - q2 n‖ ^ 2) := fun z ↦ by
    obtain ⟨R, hR⟩ := hq2_bd
    exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc_nn n) (sq_nonneg _))
      (fun n ↦ by
        have h1 : ‖z - q2 n‖ ≤ ‖z‖ + R := (norm_sub_le _ _).trans (by linarith [hR n])
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hc_nn n))
      (hc_summ.mul_right ((‖z‖ + R) ^ 2))
  have htsum_split : ∀ p : D,
      (∑' n, c n * ‖p - qseq n‖ ^ 2) =
        (∑' n, c n * ‖p.fst - q1 n‖ ^ 2) + (∑' n, c n * ‖p.snd - q2 n‖ ^ 2) := fun p ↦ by
    have hpt : ∀ n, c n * ‖p - qseq n‖ ^ 2 =
        c n * ‖p.fst - q1 n‖ ^ 2 + c n * ‖p.snd - q2 n‖ ^ 2 := fun n ↦ by
      rw [hnorm_split]; ring
    simp_rw [hpt]; exact Summable.tsum_add (hsumm_q1_sq p.fst) (hsumm_q2_sq p.snd)
  let C₁ : ℝ := u p₀.fst.fst (repPathL2 p₀.fst) -
    ((α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) +
      (β / 2) * safeStopL2Sq T p₀.snd.snd.snd p₀.fst.fst (repPathL2 p₀.fst) +
      ε * (T - p₀.fst.fst) + quadPen T c q1 p₀.fst.fst (repPathL2 p₀.fst))
  let φ : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦
    ((α / 2) * ((r - p₀.snd.fst) ^ 2 + (ζ r - p₀.snd.snd.fst) ^ 2) +
      (β / 2) * safeStopL2Sq T p₀.snd.snd.snd r ζ) +
      ε * (T - r) + quadPen T c q1 r ζ + C₁
  have hφ_c12 : IsDupireC12 T φ :=
    ((hP1_c12.add (isDupireC12_linearTime T ε)).add hqp1_c12).add (IsDupireC12.const T C₁)
  have hφ_touch : u p₀.fst.fst (repPathL2 p₀.fst) = φ p₀.fst.fst (repPathL2 p₀.fst) := by
    dsimp [φ, C₁, repPathL2]; simp only [lt_self_iff_false, ↓reduceIte]; ring
  have hφ_ge : ∀ s ∈ Set.Icc 0 T, ∀ ω',
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist p₀.fst.fst (repPathL2 p₀.fst) s ω' < 1 → u s ω' ≤ φ s ω' := by
    intro s hs ω' hω' _
    let zs : StatePathL2 T := mkStatePathL2 s (ω' s) (hω'.toLp (stopPath s ω'))
    have hzs : zs ∈ causalL2 T := by
      refine ⟨hs, ?_⟩
      have h1 := hω'.coeFn_toLp
      change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 T)),
        (hω'.toLp (stopPath s ω') : ℝ → ℝ) r = stopPath s ω' r at h1
      rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
      filter_upwards [h1] with r hr hmem
      change r ∈ Set.Icc s T at hmem
      exact (hr ⟨hs.1.trans hmem.1, hmem.2⟩).trans (stopPath_of_ge ω' hmem.1)
    have hm := hmax (WithLp.toLp 2 (zs, p₀.snd)) ⟨hzs, hz2_mem⟩
    have heu : u s ω' = u s (repPathL2 zs) := hu_inv.eq_repPathL2 hs hω'
    have hq_s : (∑' n, c n * ‖zs - q1 n‖ ^ 2) = quadPen T c q1 s ω' :=
      (quadPen_eq_tsum_norm_sq c q1 hω').symm
    have hq_0 : (∑' n, c n * ‖p₀.fst - q1 n‖ ^ 2) = quadPen T c q1 p₀.fst.fst (repPathL2 p₀.fst) :=
      by
        rw [quadPen_eq_tsum_norm_sq c q1 hω1_lp, hω1_eq]
        have hz_eq : mkStatePathL2 p₀.fst.fst (repPathL2 p₀.fst p₀.fst.fst) p₀.fst.snd.snd =
          p₀.fst :=
          by
            simp only [mkStatePathL2, repPathL2, lt_self_iff_false, ↓reduceIte]
            exact WithLp.ofLp_injective 2 rfl
        rw [hz_eq]
    have hs1 : safeStopL2Sq T p₀.snd.snd.snd s ω' = ‖hω'.toLp (stopPath s ω') - p₀.snd.snd.snd‖ ^ 2
      := safeStopL2Sq_of_memLp hω'
    have hs0 : safeStopL2Sq T p₀.snd.snd.snd p₀.fst.fst (repPathL2 p₀.fst) =
        ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 := by rw [safeStopL2Sq_of_memLp hω1_lp, hω1_eq]
    dsimp [φ, C₁]
    rw [htsum_split, htsum_split] at hm
    have hq_s' : (∑' n, c n * ‖(WithLp.toLp 2 (zs, p₀.snd) : D).fst - q1 n‖ ^ 2) =
        quadPen T c q1 s ω' := hq_s
    rw [hq_s', hq_0] at hm
    rw [hs1, hs0]
    dsimp [zs, mkStatePathL2] at hm heu
    linarith
  have hsub_ineq :=
    hu.2 p₀.fst.fst ht1_ico (repPathL2 p₀.fst) φ hω1_lp hφ_c12 hφ_touch
      ⟨1, one_pos, fun s hs ω' hω' hd ↦ hφ_ge s ⟨ht1_ico.1.trans hs.1, hs.2.le⟩ ω' hω' hd⟩
  let C₂ : ℝ := v p₀.snd.fst (repPathL2 p₀.snd) +
    ((α / 2) * ((p₀.snd.fst - p₀.fst.fst) ^ 2 + (p₀.snd.snd.fst - p₀.fst.snd.fst) ^ 2) +
      (β / 2) * safeStopL2Sq T p₀.fst.snd.snd p₀.snd.fst (repPathL2 p₀.snd) +
      quadPen T c q2 p₀.snd.fst (repPathL2 p₀.snd))
  let ψ : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦
    C₂ - (((α / 2) * ((r - p₀.fst.fst) ^ 2 + (ζ r - p₀.fst.snd.fst) ^ 2) +
      (β / 2) * safeStopL2Sq T p₀.fst.snd.snd r ζ) + quadPen T c q2 r ζ)
  have hψ_c12 : IsDupireC12 T ψ := (IsDupireC12.const T C₂).sub (hP2_c12.add hqp2_c12)
  have hψ_touch : v p₀.snd.fst (repPathL2 p₀.snd) = ψ p₀.snd.fst (repPathL2 p₀.snd) := by
    dsimp [ψ, C₂, repPathL2]; simp only [lt_self_iff_false, ↓reduceIte]; ring
  have hψ_le : ∀ s ∈ Set.Icc 0 T, ∀ ω',
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist p₀.snd.fst (repPathL2 p₀.snd) s ω' < 1 → ψ s ω' ≤ v s ω' := by
    intro s hs ω' hω' _
    let zs : StatePathL2 T := mkStatePathL2 s (ω' s) (hω'.toLp (stopPath s ω'))
    have hzs : zs ∈ causalL2 T := by
      refine ⟨hs, ?_⟩
      have h1 := hω'.coeFn_toLp
      change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 T)),
        (hω'.toLp (stopPath s ω') : ℝ → ℝ) r = stopPath s ω' r at h1
      rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
      filter_upwards [h1] with r hr hmem
      change r ∈ Set.Icc s T at hmem
      exact (hr ⟨hs.1.trans hmem.1, hmem.2⟩).trans (stopPath_of_ge ω' hmem.1)
    have hm := hmax (WithLp.toLp 2 (p₀.fst, zs)) ⟨hz1_mem, hzs⟩
    have hev : v s ω' = v s (repPathL2 zs) := hv_inv.eq_repPathL2 hs hω'
    have hq_s : (∑' n, c n * ‖zs - q2 n‖ ^ 2) = quadPen T c q2 s ω' :=
      (quadPen_eq_tsum_norm_sq c q2 hω').symm
    have hq_0 : (∑' n, c n * ‖p₀.snd - q2 n‖ ^ 2) = quadPen T c q2 p₀.snd.fst (repPathL2 p₀.snd) :=
      by
        rw [quadPen_eq_tsum_norm_sq c q2 hω2_lp, hω2_eq]
        have hz_eq : mkStatePathL2 p₀.snd.fst (repPathL2 p₀.snd p₀.snd.fst) p₀.snd.snd.snd =
          p₀.snd :=
          by
            simp only [mkStatePathL2, repPathL2, lt_self_iff_false, ↓reduceIte]
            exact WithLp.ofLp_injective 2 rfl
        rw [hz_eq]
    have hs1 : safeStopL2Sq T p₀.fst.snd.snd s ω' = ‖hω'.toLp (stopPath s ω') - p₀.fst.snd.snd‖ ^ 2
      := safeStopL2Sq_of_memLp hω'
    have hs0 : safeStopL2Sq T p₀.fst.snd.snd p₀.snd.fst (repPathL2 p₀.snd) =
        ‖p₀.snd.snd.snd - p₀.fst.snd.snd‖ ^ 2 := by rw [safeStopL2Sq_of_memLp hω2_lp, hω2_eq]
    dsimp [ψ, C₂]
    rw [htsum_split, htsum_split] at hm
    have hq_s' : (∑' n, c n * ‖(WithLp.toLp 2 (p₀.fst, zs) : D).snd - q2 n‖ ^ 2) =
        quadPen T c q2 s ω' := hq_s
    rw [hq_s', hq_0] at hm
    rw [hs1, hs0]
    have hsym_sq : (p₀.fst.fst - s) ^ 2 = (s - p₀.fst.fst) ^ 2 := by ring
    have hsym_x : (p₀.fst.snd.fst - ω' s) ^ 2 = (ω' s - p₀.fst.snd.fst) ^ 2 := by ring
    have hsym_0t : (p₀.fst.fst - p₀.snd.fst) ^ 2 = (p₀.snd.fst - p₀.fst.fst) ^ 2 := by ring
    have hsym_0x : (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2 = (p₀.snd.snd.fst - p₀.fst.snd.fst) ^ 2 :=
      by ring
    have hsym_η : ‖p₀.fst.snd.snd - hω'.toLp (stopPath s ω')‖ =
        ‖hω'.toLp (stopPath s ω') - p₀.fst.snd.snd‖ := norm_sub_rev _ _
    have hsym_0η : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ = ‖p₀.snd.snd.snd - p₀.fst.snd.snd‖ :=
      norm_sub_rev _ _
    dsimp [zs, mkStatePathL2] at hm hev ⊢
    rw [hsym_sq, hsym_x, hsym_0t, hsym_0x, hsym_0η] at hm
    rw [hsym_η] at hm
    linarith
  have hsup_ineq :=
    hv.2 p₀.snd.fst ht2_ico (repPathL2 p₀.snd) ψ hω2_lp hψ_c12 hψ_touch
      ⟨1, one_pos, fun s hs ω' hω' hd ↦ hψ_le s ⟨ht2_ico.1.trans hs.1, hs.2.le⟩ ω' hω' hd⟩
  set dt1 := 2 * ∑' n, c n * (p₀.fst.fst - (q1 n).fst)
  set dt2 := 2 * ∑' n, c n * (p₀.snd.fst - (q2 n).fst)
  set dx1 := 2 * ∑' n, c n * ((repPathL2 p₀.fst p₀.fst.fst - (q1 n).snd.fst) +
    @inner ℝ _ _ (hω1_lp.toLp (stopPath p₀.fst.fst (repPathL2 p₀.fst)) - (q1 n).snd.snd)
      (tailInd T p₀.fst.fst))
  set dx2 := 2 * ∑' n, c n * ((repPathL2 p₀.snd p₀.snd.fst - (q2 n).snd.fst) +
    @inner ℝ _ _ (hω2_lp.toLp (stopPath p₀.snd.fst (repPathL2 p₀.snd)) - (q2 n).snd.snd)
      (tailInd T p₀.snd.fst))
  have hlin_dt : HasDupireTimeDeriv (fun r _ ↦ ε * (T - r)) p₀.fst.fst (repPathL2 p₀.fst) (-ε) := by
    unfold HasDupireTimeDeriv
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add p₀.fst.fst).const_sub T |>.const_mul ε
    exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  have hφ_dt : dupireDt φ p₀.fst.fst (repPathL2 p₀.fst) = α * (p₀.fst.fst - p₀.snd.fst) - ε + dt1
    := by
    have hall := (((hP1_dt p₀.fst.fst ht1_ico (repPathL2 p₀.fst)).add hlin_dt).add
      (hqp1_dt p₀.fst.fst ht1_ico (repPathL2 p₀.fst))).add
      (hasDupireTimeDeriv_const C₁ p₀.fst.fst (repPathL2 p₀.fst))
    have heq := hall.eq_dupireDt
    dsimp [dt1]; linarith
  have hφ_dx : dupireDx φ p₀.fst.fst (repPathL2 p₀.fst) =
      α * (p₀.fst.snd.fst - p₀.snd.snd.fst) +
        β * @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.fst.fst) + dx1 := by
    have h1 : HasDupireSpaceDeriv (fun r _ ↦ ε * (T - r)) p₀.fst.fst (repPathL2 p₀.fst) 0 :=
      hasDupireSpaceDeriv_const (ε * (T - p₀.fst.fst)) p₀.fst.fst (repPathL2 p₀.fst)
    have h2 := hasDupireSpaceDeriv_const C₁ p₀.fst.fst (repPathL2 p₀.fst)
    have hall := (((hP1_dx p₀.fst.fst ht1_ico (repPathL2 p₀.fst) hω1_lp).add h1).add
      (hqp1_dx p₀.fst.fst ht1_ico (repPathL2 p₀.fst) hω1_lp).1).add h2
    have heq := hall.eq_dupireDx
    rw [hω1_eq] at heq
    dsimp [repPathL2, dx1] at heq ⊢
    simp only [hω1_eq, lt_self_iff_false, ↓reduceIte] at heq ⊢
    linarith
  have hψ_dt : dupireDt ψ p₀.snd.fst (repPathL2 p₀.snd) =
      -(α * (p₀.snd.fst - p₀.fst.fst) + dt2) := by
    have hall := (hasDupireTimeDeriv_const C₂ p₀.snd.fst (repPathL2 p₀.snd)).sub
      ((hP2_dt p₀.snd.fst ht2_ico (repPathL2 p₀.snd)).add
        (hqp2_dt p₀.snd.fst ht2_ico (repPathL2 p₀.snd)))
    have heq := hall.eq_dupireDt
    dsimp [dt2]; linarith
  have hψ_dx : dupireDx ψ p₀.snd.fst (repPathL2 p₀.snd) =
      α * (p₀.fst.snd.fst - p₀.snd.snd.fst) +
        β * @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.snd.fst) - dx2 := by
    have h2 := hasDupireSpaceDeriv_const C₂ p₀.snd.fst (repPathL2 p₀.snd)
    have hall := h2.sub ((hP2_dx p₀.snd.fst ht2_ico (repPathL2 p₀.snd) hω2_lp).add
      (hqp2_dx p₀.snd.fst ht2_ico (repPathL2 p₀.snd) hω2_lp).1)
    have heq := hall.eq_dupireDx
    rw [hω2_eq, show p₀.snd.snd.snd - p₀.fst.snd.snd = -(p₀.fst.snd.snd - p₀.snd.snd.snd) by
      abel, inner_neg_left] at heq
    dsimp [repPathL2, dx2] at heq ⊢
    simp only [hω2_eq, lt_self_iff_false, ↓reduceIte] at heq ⊢
    linarith
  rw [hφ_dt, hφ_dx] at hsub_ineq
  rw [hψ_dt, hψ_dx] at hsup_ineq
  set p1 := α * (p₀.fst.snd.fst - p₀.snd.snd.fst) +
    β * @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.fst.fst) + dx1
  set p2 := α * (p₀.fst.snd.fst - p₀.snd.snd.fst) +
    β * @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.snd.fst) - dx2
  have hH_p : H p₀.fst.fst (repPathL2 p₀.fst) p1 - H p₀.fst.fst (repPathL2 p₀.fst) p2 ≤
    L_p * |p1 - p2| :=
    (le_abs_self _).trans (hH_lip_p p₀.fst.fst ht1_ico (repPathL2 p₀.fst) p1 p2)
  have hH_z : H p₀.fst.fst (repPathL2 p₀.fst) p2 - H p₀.snd.fst (repPathL2 p₀.snd) p2 ≤
      L_H * ‖p₀.fst - p₀.snd‖ :=
    (le_abs_self _).trans (hH_lip_z p₀.fst p₀.snd hz1_mem hz2_mem ht1_ico.2 ht2_ico.2 p2)
  have hinner_diff : |@inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.fst.fst) -
      @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.snd.fst)| ≤
      ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ * Real.sqrt |p₀.fst.fst - p₀.snd.fst| := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [norm_sub_tailInd_eq hz1_mem.1 hz2_mem.1])
  have hp_diff : |p1 - p2| ≤
      β * (‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ * Real.sqrt |p₀.fst.fst - p₀.snd.fst|) +
        |dx1| + |dx2| := by
    have heq : p1 - p2 =
        β * (@inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.fst.fst) -
          @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.snd.fst)) + (dx1 + dx2) := by
      dsimp [p1, p2]; ring
    rw [heq]
    have h1 := abs_add_le
      (β * (@inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.fst.fst) -
        @inner ℝ _ _ (p₀.fst.snd.snd - p₀.snd.snd.snd) (tailInd T p₀.snd.fst))) (dx1 + dx2)
    rw [abs_mul, abs_of_pos hβ_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left hinner_diff hβ_pos.le
    have h3 := abs_add_le dx1 dx2
    linarith
  obtain ⟨hdt1_bd, hdx1_bd⟩ := quadPen_deriv_bounds hT hε_bp_pos hρ_pos hc_nn
    ht1_ico hω1_lp hω1_eq hlin1_s hlin1_bd
  obtain ⟨hdt2_bd, hdx2_bd⟩ := quadPen_deriv_bounds hT hε_bp_pos hρ_pos hc_nn
    ht2_ico hω2_lp hω2_eq hlin2_s hlin2_bd
  exact ⟨dt1, dt2, dx1, dx2, p1, p2, hdt1_bd, hdt2_bd, hdx1_bd, hdx2_bd, hp_diff,
    by linarith [hsub_ineq, hsup_ineq, hH_p, hH_z]⟩

set_option maxHeartbeats 400000 in
-- Variable-doubling comparison on `WithLp 2` combines Borwein-Preiss bounds across L² components.
/-- **First-Order Path-Dependent Viscosity Comparison Principle (ZERO `hmax`, ZERO `C^{1,2}`!)**:
for arbitrary bounded `L²`-u.s.c. viscosity subsolutions `u` and bounded `L²`-l.s.c. viscosity
supersolutions `v` of `-∂_t u - H(t, ω, ∂_ω u) = 0` on `[0, T] × Λ_T`, proves `u ≤ v`
everywhere by doubling variables on `WithLp 2 (StatePathL2 T × StatePathL2 T)` and applying
`borwein_preiss_quadratic`.
Adapted from [ektz2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite ektz2014 "Sections 4 & 6, comparison principle" (relation := adapted)]
theorem pd_visc_comparison_first_order_no_hmax {T M L_p L_H : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hLp : 0 ≤ L_p) (hLH : 0 ≤ L_H)
    {H : ℝ → (ℝ → ℝ) → ℝ → ℝ} {u v : ℝ → (ℝ → ℝ) → ℝ}
    (hu : IsPDViscSubL2 T (fun t ω p _ ↦ H t ω p) u)
    (hv : IsPDViscSuperL2 T (fun t ω p _ ↦ H t ω p) v)
    (hu_inv : IsL2Invariant T u) (hv_inv : IsL2Invariant T v)
    (hu_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |u t ω| ≤ M)
    (hv_bd : ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
      |v t ω| ≤ M)
    (hu_usc : UpperSemicontinuousOn (fun z : StatePathL2 T ↦ u z.fst (repPathL2 z)) (causalL2 T))
    (hv_lsc : LowerSemicontinuousOn (fun z : StatePathL2 T ↦ v z.fst (repPathL2 z)) (causalL2 T))
    (hH_lip_p : ∀ t ∈ Set.Ico 0 T, ∀ ω p₁ p₂, |H t ω p₁ - H t ω p₂| ≤ L_p * |p₁ - p₂|)
    (hH_lip_z : ∀ (z₁ z₂ : StatePathL2 T), z₁ ∈ causalL2 T → z₂ ∈ causalL2 T →
      z₁.fst < T → z₂.fst < T → ∀ p,
      |H z₁.fst (repPathL2 z₁) p - H z₂.fst (repPathL2 z₂) p| ≤ L_H * ‖z₁ - z₂‖)
    (hterm_uc : ∀ η > 0, ∃ r > 0, ∀ z₁ ∈ causalL2 T, ∀ z₂ ∈ causalL2 T,
      (z₁.fst = T ∨ z₂.fst = T) → ‖z₁ - z₂‖ < r →
      u z₁.fst (repPathL2 z₁) - v z₂.fst (repPathL2 z₂) ≤ η) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω, MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) → u t ω ≤
      v t ω := by
  intro t ht ω hω
  by_contra hlt; push Not at hlt
  let gap := u t ω - v t ω
  have hgap : 0 < gap := sub_pos.mpr hlt
  let ε := gap / (2 * (T + 1))
  have hε_pos : 0 < ε := div_pos hgap (by linarith)
  obtain ⟨r, hr_pos, hr_term⟩ := hterm_uc (gap / 4) (by linarith)
  -- Steps 1–2: Choose `β > 0`, then `α > 0` (opaque to the kernel to avoid nested-`let` `whnf`).
  obtain ⟨α, β, Pcoef, hα_pos, hβ_pos, _hPcoef_pos, hPcoef_eq,
      hβ_sqrt_le, hα_r_le, hα_LH, hα_pdiff⟩ :
      ∃ α β Pcoef : ℝ, 0 < α ∧ 0 < β ∧ 0 < Pcoef ∧
        Pcoef = (L_p + 1) * 2 * Real.sqrt ((M + 1) * β) ∧
        Real.sqrt ((4 * M + 1) / β) ≤ min (r / 2) (ε / (4 * (L_H + 1))) ∧
        Real.sqrt ((8 * M + 1) / α) ≤ r / 2 ∧
        Real.sqrt ((8 * M + 1) / α) ≤ ε / (8 * (L_H + 1)) ∧
        Pcoef * Real.sqrt (Real.sqrt ((4 * M + 1) / α)) ≤ ε / 4 := by
    let cβ : ℝ := max (2 / r) (4 * (L_H + 1) / ε)
    have hcβ_pos : 0 < cβ :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 2) hr_pos) (le_max_left _ _)
    let β : ℝ := (4 * M + 1) * cβ ^ 2
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hβ_sqrt_le : Real.sqrt ((4 * M + 1) / β) ≤ min (r / 2) (ε / (4 * (L_H + 1))) := by
      have heq : (4 * M + 1) / β = (1 / cβ) ^ 2 := by
        dsimp [β]; field_simp [hcβ_pos.ne', show 4 * M + 1 ≠ 0 by positivity]
      rw [heq, Real.sqrt_sq (by positivity)]
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ hcβ_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : 2 / r ≤ cβ := le_max_left _ _
        have h2 := (div_le_iff₀ hr_pos).mp h1; linarith
      · rw [div_le_div_iff₀ hcβ_pos (by positivity)]
        have h1 : 4 * (L_H + 1) / ε ≤ cβ := le_max_right _ _
        have h2 := (div_le_iff₀ hε_pos).mp h1; linarith
    let Pcoef : ℝ := (L_p + 1) * 2 * Real.sqrt ((M + 1) * β)
    have hPcoef_pos : 0 < Pcoef := by dsimp [Pcoef]; positivity
    let cα : ℝ := max (2 / r) (max (8 * (L_H + 1) / ε) ((4 * Pcoef / ε) ^ 2))
    have hcα_pos : 0 < cα :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 2) hr_pos) (le_max_left _ _)
    let α : ℝ := (8 * M + 1) * cα ^ 2
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_sqrt_eq : Real.sqrt ((8 * M + 1) / α) = 1 / cα := by
      have heq : (8 * M + 1) / α = (1 / cα) ^ 2 := by
        dsimp [α]; field_simp [hcα_pos.ne', show 8 * M + 1 ≠ 0 by positivity]
      rw [heq, Real.sqrt_sq (by positivity)]
    have hα_r_le : Real.sqrt ((8 * M + 1) / α) ≤ r / 2 := by
      rw [hα_sqrt_eq]
      rw [div_le_div_iff₀ hcα_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(div_le_iff₀ hr_pos).mp (le_max_left (2 / r) _ : 2 / r ≤ cα)]
    have hα_LH : Real.sqrt ((8 * M + 1) / α) ≤ ε / (8 * (L_H + 1)) := by
      rw [hα_sqrt_eq]
      rw [div_le_div_iff₀ hcα_pos (by positivity)]
      linarith [(div_le_iff₀ hε_pos).mp
        ((le_max_left _ _).trans (le_max_right _ _) : 8 * (L_H + 1) / ε ≤ cα)]
    have hα_pdiff : Pcoef * Real.sqrt (Real.sqrt ((4 * M + 1) / α)) ≤ ε / 4 := by
      have hle : Real.sqrt ((4 * M + 1) / α) ≤ Real.sqrt ((8 * M + 1) / α) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hα_pos.le)
      have h1 : Real.sqrt (Real.sqrt ((4 * M + 1) / α)) ≤ Real.sqrt (1 / cα) := by
        rw [← hα_sqrt_eq]; exact Real.sqrt_le_sqrt hle
      have h2 : (4 * Pcoef / ε) ^ 2 ≤ cα := (le_max_right _ _).trans (le_max_right _ _)
      have h3 : 1 / cα ≤ (ε / (4 * Pcoef)) ^ 2 := by
        rw [div_le_iff₀ hcα_pos]
        have heq1 : (4 * Pcoef / ε) ^ 2 * (ε / (4 * Pcoef)) ^ 2 = 1 := by
          field_simp [hε_pos.ne', hPcoef_pos.ne']
        have hle' := mul_le_mul_of_nonneg_right h2 (sq_nonneg (ε / (4 * Pcoef)))
        linarith
      have h4 : Real.sqrt (1 / cα) ≤ ε / (4 * Pcoef) := by
        calc Real.sqrt (1 / cα) ≤ Real.sqrt ((ε / (4 * Pcoef)) ^ 2) := Real.sqrt_le_sqrt h3
          _ = ε / (4 * Pcoef) := Real.sqrt_sq (by positivity)
      calc Pcoef * Real.sqrt (Real.sqrt ((4 * M + 1) / α))
          ≤ Pcoef * (ε / (4 * Pcoef)) := mul_le_mul_of_nonneg_left (h1.trans h4) hPcoef_pos.le
        _ = ε / 4 := by field_simp [hPcoef_pos.ne']
    exact ⟨α, β, Pcoef, hα_pos, hβ_pos, hPcoef_pos, rfl, hβ_sqrt_le, hα_r_le, hα_LH, hα_pdiff⟩
  -- Step 3: Set up the doubled Hilbert space `WithLp 2 (StatePathL2 T × StatePathL2 T)`.
  let D := WithLp 2 (StatePathL2 T × StatePathL2 T)
  let S : Set D := { p | p.fst ∈ causalL2 T ∧ p.snd ∈ causalL2 T }
  have hS_closed : IsClosed S :=
    ((isClosed_causalL2 hT).preimage
        (WithLp.continuous_fst 2 (StatePathL2 T) (StatePathL2 T))).inter
      ((isClosed_causalL2 hT).preimage
        (WithLp.continuous_snd 2 (StatePathL2 T) (StatePathL2 T)))
  let xdiag : StatePathL2 T := mkStatePathL2 t (ω t) (hω.toLp (stopPath t ω))
  have hxdiag : xdiag ∈ causalL2 T := by
    refine ⟨ht, ?_⟩
    have h1 := hω.coeFn_toLp
    change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      (hω.toLp (stopPath t ω) : ℝ → ℝ) s = stopPath t ω s at h1
    rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
    filter_upwards [h1] with s hs hmem
    change s ∈ Set.Icc t T at hmem
    exact (hs ⟨ht.1.trans hmem.1, hmem.2⟩).trans (stopPath_of_ge ω hmem.1)
  let pdiag : D := WithLp.toLp 2 (xdiag, xdiag)
  have hpdiag : pdiag ∈ S := ⟨hxdiag, hxdiag⟩
  let Φ : D → ℝ := fun p ↦
    u p.fst.fst (repPathL2 p.fst) - v p.snd.fst (repPathL2 p.snd) -
      (α / 2) * ((p.fst.fst - p.snd.fst) ^ 2 + (p.fst.snd.fst - p.snd.snd.fst) ^ 2) -
      (β / 2) * ‖p.fst.snd.snd - p.snd.snd.snd‖ ^ 2 - ε * (T - p.fst.fst)
  have hΦ_diag : gap / 2 ≤ Φ pdiag := by
    have h1 : ε * (T - t) ≤ gap / 2 := by
      have : T - t ≤ T + 1 := by linarith [ht.1]
      dsimp [ε]
      calc gap / (2 * (T + 1)) * (T - t)
          ≤ gap / (2 * (T + 1)) * (T + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = gap / 2 := by field_simp [show (T + 1) ≠ 0 by linarith]
    have heu := (hu_inv.eq_repPathL2 ht hω).symm
    have hev := (hv_inv.eq_repPathL2 ht hω).symm
    dsimp [Φ, pdiag, gap]; simp only [sub_self, sq, mul_zero, add_zero, norm_zero, sub_zero]
    dsimp [xdiag, mkStatePathL2] at heu hev ⊢
    linarith
  have hΦ_bd : ∀ p ∈ S, Φ p ≤ 2 * M := fun p hp ↦ by
    have h1 := (abs_le.mp (hu_bd p.fst.fst hp.1.1 _ (repPathL2_stopPath_memLp hp.1))).2
    have h2 := (abs_le.mp (hv_bd p.snd.fst hp.2.1 _ (repPathL2_stopPath_memLp hp.2))).1
    have h3 : 0 ≤ (α / 2) * ((p.fst.fst - p.snd.fst) ^ 2 + (p.fst.snd.fst - p.snd.snd.fst) ^ 2) :=
      by positivity
    have h4 : 0 ≤ (β / 2) * ‖p.fst.snd.snd - p.snd.snd.snd‖ ^ 2 := by positivity
    have h5 : 0 ≤ ε * (T - p.fst.fst) := mul_nonneg hε_pos.le (sub_nonneg.mpr hp.1.1.2)
    dsimp [Φ]; linarith
  have hΦ_usc : UpperSemicontinuousOn Φ S := by
    let pen : D → ℝ := fun p ↦
      (α / 2) * ((p.fst.fst - p.snd.fst) ^ 2 + (p.fst.snd.fst - p.snd.snd.fst) ^ 2) +
        (β / 2) * ‖p.fst.snd.snd - p.snd.snd.snd‖ ^ 2 + ε * (T - p.fst.fst)
    have hfst : Continuous (fun p : D ↦ p.fst) :=
      WithLp.continuous_fst 2 (StatePathL2 T) (StatePathL2 T)
    have hsnd : Continuous (fun p : D ↦ p.snd) :=
      WithLp.continuous_snd 2 (StatePathL2 T) (StatePathL2 T)
    have ht1 : Continuous (fun p : D ↦ p.fst.fst) :=
      continuous_spT.comp hfst
    have ht2 : Continuous (fun p : D ↦ p.snd.fst) :=
      continuous_spT.comp hsnd
    have hx1 : Continuous (fun p : D ↦ p.fst.snd.fst) :=
      continuous_spX.comp hfst
    have hx2 : Continuous (fun p : D ↦ p.snd.snd.fst) :=
      continuous_spX.comp hsnd
    have hη1 : Continuous (fun p : D ↦ p.fst.snd.snd) :=
      continuous_spH.comp hfst
    have hη2 : Continuous (fun p : D ↦ p.snd.snd.snd) :=
      continuous_spH.comp hsnd
    have hpen_c : Continuous pen :=
      ((continuous_const.mul (((ht1.sub ht2).pow 2).add ((hx1.sub hx2).pow 2))).add
        (continuous_const.mul ((hη1.sub hη2).norm.pow 2))).add
        (continuous_const.mul (continuous_const.sub ht1))
    intro p hp y hy
    let δ' := (y - Φ p) / 3
    have hδ' : 0 < δ' := by dsimp [δ']; linarith
    have hu_ev : ∀ᶠ p' in 𝓝[S] p, u p'.fst.fst (repPathL2 p'.fst) <
      u p.fst.fst (repPathL2 p.fst) + δ' :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hfst.tendsto p).mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun p' hp' ↦ hp'.1)).eventually
        (hu_usc p.fst hp.1 _ (by linarith))
    have hv_ev : ∀ᶠ p' in 𝓝[S] p, v p.snd.fst (repPathL2 p.snd) - δ' <
      v p'.snd.fst (repPathL2 p'.snd) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hsnd.tendsto p).mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun p' hp' ↦ hp'.2)).eventually
        (hv_lsc p.snd hp.2 _ (by linarith))
    have hpen_ev : ∀ᶠ p' in 𝓝[S] p, pen p - δ' < pen p' :=
      ((hpen_c.tendsto p).mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hu_ev, hv_ev, hpen_ev] with p' h1 h2 h3
    dsimp [Φ, pen, δ'] at h1 h2 h3 ⊢; linarith
  -- Step 4: Choose tiny Borwein–Preiss scale `ρ > 0` (opaque to avoid nested-`let` `whnf`).
  obtain ⟨Kρ, ρ, ε_bp, hKρ_pos, hKρ_eq, hρ_pos, _hρ_le1, hρ_K, hε_bp_pos, hε_bp_le, hρ3_le⟩ :
      ∃ Kρ ρ ε_bp : ℝ, 0 < Kρ ∧ Kρ = 28 + 28 * (1 + Real.sqrt T) * L_p + 1 ∧
        0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ε / (4 * Kρ) ∧ 0 < ε_bp ∧ ε_bp ≤ gap / 8 ∧ ε_bp / ρ ≤ ρ := by
    let Kρ : ℝ := 28 + 28 * (1 + Real.sqrt T) * L_p + 1
    have hKρ_pos : 0 < Kρ := by dsimp [Kρ]; positivity
    let ρ : ℝ := min 1 (min (ε / (4 * Kρ)) (gap / 8))
    have hρ_pos : 0 < ρ := lt_min one_pos (lt_min (div_pos hε_pos (by positivity)) (by linarith))
    have hρ_le1 : ρ ≤ 1 := min_le_left _ _
    have hρ_K : ρ ≤ ε / (4 * Kρ) := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_gap : ρ ≤ gap / 8 := (min_le_right _ _).trans (min_le_right _ _)
    let ε_bp : ℝ := ρ ^ 4
    have hε_bp_pos : 0 < ε_bp := by dsimp [ε_bp]; positivity
    have hε_bp_le : ε_bp ≤ gap / 8 := by
      have : ρ ^ 4 ≤ ρ := by simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 4)
      dsimp [ε_bp]; linarith
    have hρ3_le : ε_bp / ρ ≤ ρ := by
      have heq : ε_bp / ρ = ρ ^ 3 := by dsimp [ε_bp]; field_simp [hρ_pos.ne']
      rw [heq]; simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by norm_num : 1 ≤ 3)
    exact ⟨Kρ, ρ, ε_bp, hKρ_pos, rfl, hρ_pos, hρ_le1, hρ_K, hε_bp_pos, hε_bp_le, hρ3_le⟩
  have : Nonempty S := ⟨⟨pdiag, hpdiag⟩⟩
  have hbdd_Φ : BddAbove (range fun p : S ↦ Φ p.val) :=
    ⟨2 * M, by rintro _ ⟨p, rfl⟩; exact hΦ_bd p.val p.property⟩
  let supVal : ℝ := ⨆ p : S, Φ p.val
  obtain ⟨⟨p₁, hp₁⟩, hp₁_lt⟩ := exists_lt_of_lt_ciSup (show supVal - ε_bp < supVal by linarith)
  have hp₁_approx : ∀ y ∈ S, Φ y ≤ Φ p₁ + ε_bp := fun y hy ↦ by
    linarith [le_ciSup hbdd_Φ ⟨y, hy⟩, hp₁_lt]
  have hΦ_p₁_ge : gap / 2 - ε_bp ≤ Φ p₁ := by linarith [le_ciSup hbdd_Φ ⟨pdiag, hpdiag⟩, hΦ_diag]
  obtain ⟨p₀, qseq, hp₀, hqseq, _, _, hdist_p₁, hΦ_p₀_ge, hc_summ, hc_tsum,
    _, hlin_summ, _, hlin_bd, hmax⟩ :=
    borwein_preiss_quadratic hS_closed hp₁ hε_bp_pos hρ_pos hΦ_bd hΦ_usc hp₁_approx
  let w : ℝ := 8 * ε_bp / ρ ^ 2
  let c : ℕ → ℝ := fun n ↦ w * (1 / 2 : ℝ) ^ (n + 1)
  have hc_sum : HasSum c w := by
    have h := hc_summ.hasSum
    change HasSum c _ at h
    have heq : (∑' n, c n) = w := hc_tsum
    rwa [heq] at h
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ by dsimp [c, w]; positivity
  have hz1_mem : p₀.fst ∈ causalL2 T := hp₀.1
  have hz2_mem : p₀.snd ∈ causalL2 T := hp₀.2
  have hΦ_p₀_gt : gap / 4 < Φ p₀ := by linarith [hΦ_p₀_ge, hΦ_p₁_ge, hε_bp_le, hgap]
  have hpen_bd : (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) +
      (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ 2 * M := by
    have h1 := (abs_le.mp (hu_bd p₀.fst.fst hz1_mem.1 _ (repPathL2_stopPath_memLp hz1_mem))).2
    have h2 := (abs_le.mp (hv_bd p₀.snd.fst hz2_mem.1 _ (repPathL2_stopPath_memLp hz2_mem))).1
    have h3 : 0 ≤ ε * (T - p₀.fst.fst) := mul_nonneg hε_pos.le (sub_nonneg.mpr hz1_mem.1.2)
    dsimp [Φ] at hΦ_p₀_gt; linarith [hgap]
  have ht_diff : |p₀.fst.fst - p₀.snd.fst| ≤ Real.sqrt ((4 * M + 1) / α) := by
    have hsq : (p₀.fst.fst - p₀.snd.fst) ^ 2 ≤ (4 * M + 1) / α := by
      have h1 : (α / 2) * (p₀.fst.fst - p₀.snd.fst) ^ 2 ≤ 2 * M := by
        have ha : 0 ≤ (α / 2) * (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2 := by positivity
        have hb : 0 ≤ (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 := by positivity
        linarith [hpen_bd, ha, hb]
      rw [le_div_iff₀ hα_pos]; linarith
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hη_diff : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ≤ Real.sqrt ((4 * M + 1) / β) := by
    have hsq : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ (4 * M + 1) / β := by
      have h1 : (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ 2 * M := by
        have ha : 0 ≤ (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 +
            (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) := by positivity
        linarith [hpen_bd, ha]
      rw [le_div_iff₀ hβ_pos]; linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  have htx_diff : Real.sqrt ((p₀.fst.fst - p₀.snd.fst) ^ 2 +
      (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) ≤
      Real.sqrt ((8 * M + 1) / α) := by
    have hsq : (p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2 ≤
      (4 * M + 1) / α := by
      have h1 : (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 +
          (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) ≤ 2 * M := by
        have hb : 0 ≤ (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 := by positivity
        linarith [hpen_bd, hb]
      rw [le_div_iff₀ hα_pos]; linarith
    exact Real.sqrt_le_sqrt (hsq.trans (div_le_div_of_nonneg_right (by linarith) hα_pos.le))
  have hdist_12 : ‖p₀.fst - p₀.snd‖ ≤
      Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β) := by
    have hsq := statePathL2_sub_norm_sq p₀.fst p₀.snd
    have ha : (p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2 ≤
        (Real.sqrt ((8 * M + 1) / α)) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤
        (p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htx_diff 2
    have hb : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ (Real.sqrt ((4 * M + 1) / β)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hη_diff 2
    have hsum_sq : ‖p₀.fst - p₀.snd‖ ^ 2 ≤
        (Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β)) ^ 2 := by
      have hm : 0 ≤ 2 * Real.sqrt ((8 * M + 1) / α) * Real.sqrt ((4 * M + 1) / β) := by positivity
      rw [add_sq]; linarith [hsq, ha, hb, hm]
    have hnn_rhs : 0 ≤ Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β) := by positivity
    exact le_of_sq_le_sq hsum_sq hnn_rhs
  -- Rule out terminal boundary `p₀.fst.fst = T ∨ p₀.snd.fst = T`.
  have hlt_r : ‖p₀.fst - p₀.snd‖ < r := by
    have hstrict : (p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2 <
        (Real.sqrt ((8 * M + 1) / α)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 +
          (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) ≤ 2 * M := by
        have hb : 0 ≤ (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 := by positivity
        linarith [hpen_bd, hb]
      rw [lt_div_iff₀ hα_pos]; linarith
    have htx_lt : Real.sqrt ((p₀.fst.fst - p₀.snd.fst) ^ 2 +
        (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) <
        Real.sqrt ((8 * M + 1) / α) :=
      (Real.sqrt_lt' (Real.sqrt_pos.mpr (by positivity))).mpr hstrict
    have hdist_lt : ‖p₀.fst - p₀.snd‖ <
        Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β) := by
      have hsq := statePathL2_sub_norm_sq p₀.fst p₀.snd
      have h1 : ‖p₀.fst - p₀.snd‖ ^ 2 <
          (Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β)) ^ 2 := by
        rw [add_sq]
        have hb : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ (Real.sqrt ((4 * M + 1) / β)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hη_diff 2
        have hm : 0 ≤ 2 * Real.sqrt ((8 * M + 1) / α) * Real.sqrt ((4 * M + 1) / β) := by
          positivity
        linarith [hsq, hstrict, hb, hm]
      have hnn_rhs : 0 ≤ Real.sqrt ((8 * M + 1) / α) + Real.sqrt ((4 * M + 1) / β) := by
        positivity
      exact lt_of_pow_lt_pow_left₀ 2 hnn_rhs h1
    have hβ_r : Real.sqrt ((4 * M + 1) / β) ≤ r / 2 := hβ_sqrt_le.trans (min_le_left _ _)
    linarith [hdist_lt, hα_r_le, hβ_r]
  have ht1_ico : p₀.fst.fst ∈ Set.Ico 0 T := by
    refine ⟨hz1_mem.1.1, lt_of_le_of_ne hz1_mem.1.2 fun heq ↦ ?_⟩
    have htu := hr_term p₀.fst hz1_mem p₀.snd hz2_mem (Or.inl heq) hlt_r
    have hnn1 : 0 ≤
      (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) := by
      positivity
    have hnn2 : 0 ≤ (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 := by positivity
    have hnn3 : 0 ≤ ε * (T - p₀.fst.fst) := mul_nonneg hε_pos.le (sub_nonneg.mpr hz1_mem.1.2)
    dsimp [Φ] at hΦ_p₀_gt; linarith
  have ht2_ico : p₀.snd.fst ∈ Set.Ico 0 T := by
    refine ⟨hz2_mem.1.1, lt_of_le_of_ne hz2_mem.1.2 fun heq ↦ ?_⟩
    have htu := hr_term p₀.fst hz1_mem p₀.snd hz2_mem (Or.inr heq) hlt_r
    have hnn1 : 0 ≤
      (α / 2) * ((p₀.fst.fst - p₀.snd.fst) ^ 2 + (p₀.fst.snd.fst - p₀.snd.snd.fst) ^ 2) :=
      mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hnn2 : 0 ≤ (β / 2) * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hnn3 : 0 ≤ ε * (T - p₀.fst.fst) := mul_nonneg hε_pos.le (sub_nonneg.mpr hz1_mem.1.2)
    dsimp [Φ] at hΦ_p₀_gt; linarith
  -- Split `quadPen` and apply the isolated viscosity-doubling helper lemma.
  obtain ⟨dt1, dt2, dx1, dx2, p1, p2, hdt1_bd, hdt2_bd, hdx1_bd, hdx2_bd, hp_diff, hmain⟩ :=
    first_order_doubling_visc_ineq hT hLp hLH hM hα_pos hβ_pos hε_pos hε_bp_pos hρ_pos
      hu hv hu_inv hv_inv hH_lip_p hH_lip_z hc_nn hc_sum hc_summ
      hz1_mem hz2_mem ht1_ico ht2_ico hdist_p₁ (hlin_summ p₀) hlin_bd hmax
  have hβ_term : L_p * (β * (‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ *
      Real.sqrt |p₀.fst.fst - p₀.snd.fst|)) ≤ ε / 4 := by
    have h1 : β * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ≤ 2 * Real.sqrt ((M + 1) * β) := by
      have hsq : (β * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖) ^ 2 ≤
        (2 * Real.sqrt ((M + 1) * β)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hβ_pos.le)]
        have hnb : ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ ^ 2 ≤ (4 * M + 1) / β := by
          have := pow_le_pow_left₀ (norm_nonneg (p₀.fst.snd.snd - p₀.snd.snd.snd)) hη_diff 2
          rwa [Real.sq_sqrt (div_nonneg (by linarith) hβ_pos.le)] at this
        have := mul_le_mul_of_nonneg_left hnb (sq_nonneg β)
        have hsimp : β ^ 2 * ((4 * M + 1) / β) = (4 * M + 1) * β := by field_simp [hβ_pos.ne']
        linarith
      have hnn_l : 0 ≤ β * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ :=
        mul_nonneg hβ_pos.le (norm_nonneg _)
      have hnn_r : 0 ≤ 2 * Real.sqrt ((M + 1) * β) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
      exact Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt |p₀.fst.fst - p₀.snd.fst| ≤ Real.sqrt (Real.sqrt ((4 * M + 1) / α)) :=
      Real.sqrt_le_sqrt ht_diff
    calc L_p * (β * (‖p₀.fst.snd.snd - p₀.snd.snd.snd‖ * Real.sqrt |p₀.fst.fst - p₀.snd.fst|))
        ≤ (L_p + 1) * ((β * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖) *
            Real.sqrt |p₀.fst.fst - p₀.snd.fst|) := by
          have h0 : 0 ≤ (β * ‖p₀.fst.snd.snd - p₀.snd.snd.snd‖) *
              Real.sqrt |p₀.fst.fst - p₀.snd.fst| :=
            mul_nonneg (mul_nonneg hβ_pos.le (norm_nonneg _)) (Real.sqrt_nonneg _)
          have h1 := mul_le_mul_of_nonneg_right (by linarith : L_p ≤ L_p + 1) h0
          linarith
      _ ≤ (L_p + 1) * ((2 * Real.sqrt ((M + 1) * β)) *
            Real.sqrt (Real.sqrt ((4 * M + 1) / α))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
            (by linarith)
      _ = Pcoef * Real.sqrt (Real.sqrt ((4 * M + 1) / α)) := by rw [hPcoef_eq]; ring
      _ ≤ ε / 4 := hα_pdiff
  have hLH_term : L_H * ‖p₀.fst - p₀.snd‖ ≤ 3 * ε / 8 := by
    have h1 := hα_LH
    have h2 := hβ_sqrt_le.trans (min_le_right _ _)
    have h3 : (L_H + 1) * Real.sqrt ((8 * M + 1) / α) ≤ ε / 8 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L_H + 1)
      have hs : (L_H + 1) * (ε / (8 * (L_H + 1))) = ε / 8 := by
        field_simp [show L_H + 1 ≠ 0 by linarith]
      linarith
    have h4 : (L_H + 1) * Real.sqrt ((4 * M + 1) / β) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L_H + 1)
      have hs : (L_H + 1) * (ε / (4 * (L_H + 1))) = ε / 4 := by
        field_simp [show L_H + 1 ≠ 0 by linarith]
      linarith
    have hmul_dist := mul_le_mul_of_nonneg_left hdist_12 hLH
    have hmul_a := mul_le_mul_of_nonneg_right (by linarith : L_H ≤ L_H + 1)
      (Real.sqrt_nonneg ((8 * M + 1) / α))
    have hmul_b := mul_le_mul_of_nonneg_right (by linarith : L_H ≤ L_H + 1)
      (Real.sqrt_nonneg ((4 * M + 1) / β))
    linarith [hmul_dist, hmul_a, hmul_b, h3, h4]
  have hbp_err : |dt1| + |dt2| + L_p * (|dx1| + |dx2|) ≤ ε / 4 := by
    have h1 : |dt1| ≤ 14 * ρ := by
      have h1' : 14 * ε_bp / ρ = 14 * (ε_bp / ρ) := mul_div_assoc 14 ε_bp ρ
      rw [h1'] at hdt1_bd; linarith [hdt1_bd, hρ3_le]
    have h2 : |dt2| ≤ 14 * ρ := by
      have h2' : 14 * ε_bp / ρ = 14 * (ε_bp / ρ) := mul_div_assoc 14 ε_bp ρ
      rw [h2'] at hdt2_bd; linarith [hdt2_bd, hρ3_le]
    have hc_nn14 : 0 ≤ 14 * (1 + Real.sqrt T) := by positivity
    have h3 : |dx1| ≤ 14 * (1 + Real.sqrt T) * ρ := by
      have : 14 * (1 + Real.sqrt T) * ε_bp / ρ = 14 * (1 + Real.sqrt T) * (ε_bp / ρ) := by ring
      rw [this] at hdx1_bd
      exact hdx1_bd.trans (mul_le_mul_of_nonneg_left hρ3_le hc_nn14)
    have h4 : |dx2| ≤ 14 * (1 + Real.sqrt T) * ρ := by
      have : 14 * (1 + Real.sqrt T) * ε_bp / ρ = 14 * (1 + Real.sqrt T) * (ε_bp / ρ) := by ring
      rw [this] at hdx2_bd
      exact hdx2_bd.trans (mul_le_mul_of_nonneg_left hρ3_le hc_nn14)
    have hKρ_le : Kρ * ρ ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left hρ_K hKρ_pos.le
      have hs : Kρ * (ε / (4 * Kρ)) = ε / 4 := by field_simp [hKρ_pos.ne']
      linarith
    rw [hKρ_eq] at hKρ_le
    have hmul_dx := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hLp
    linarith [h1, h2, hmul_dx, hρ_pos, hKρ_le]
  have hmul_p := mul_le_mul_of_nonneg_left hp_diff hLp
  linarith [hmain, hmul_p, hβ_term, hLH_term, hbp_err,
    le_abs_self dt1, le_abs_self dt2, hε_pos]

end UnconditionalPathComparison

/-! ## Unconditional Second-Order Viscosity Comparison (Markovian & Running-Integral) -/

section ViscosityMarkovianAndRunInt

open Classical in
/-- General Dupire horizontal derivative of the running integral `I(t, ω) = ∫₀ᵗ ω(s) ds`
for ANY path `ω : ℝ → ℝ` (returns `ω t` when `IntervalIntegrable ω volume 0 t`, else `0`). -/
theorem dupire_runningIntegral_time_any {t : ℝ} (ht0 : 0 ≤ t) (ω : ℝ → ℝ) :
    HasDupireTimeDeriv (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω
      (if IntervalIntegrable ω volume 0 t then ω t else 0) := by
  unfold HasDupireTimeDeriv
  have hst_eq : ∀ s ∈ Icc 0 t, stopPath t ω s = ω s := fun _ hs ↦ stopPath_of_le ω hs.2
  have h0_eq : (∫ s in (0 : ℝ)..t, stopPath t ω s) = ∫ s in (0 : ℝ)..t, ω s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [Set.uIcc_of_le ht0] at hs; exact hst_eq s hs
  by_cases hi : IntervalIntegrable ω volume 0 t
  · rw [ite_eq_left hi]
    have hst_int : IntervalIntegrable (stopPath t ω) volume 0 t :=
      hi.congr fun s hs ↦ by rw [uIoc_of_le ht0] at hs; exact (hst_eq s ⟨hs.1.le, hs.2⟩).symm
    have hlin : HasDerivAt (fun h : ℝ ↦ (∫ s in (0 : ℝ)..t, ω s) + h * ω t) (ω t) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (∫ s in (0 : ℝ)..t, ω s)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (ω t))
      simpa using h1
    refine hlin.hasDerivWithinAt.congr (fun h hh ↦ ?_) (by simp [h0_eq])
    have hh0 : 0 ≤ h := hh
    have hc_int : IntervalIntegrable (stopPath t ω) volume t (t + h) :=
      (intervalIntegrable_const (c := ω t)).congr fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        exact (stopPath_of_ge ω hs.1.le).symm
    have htail : ∫ s in t..(t + h), stopPath t ω s = h * ω t := by
      have : ∫ s in t..(t + h), stopPath t ω s = ∫ _ in t..(t + h), ω t :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hs; exact stopPath_of_ge ω hs.1
      rw [this]; simp
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals hst_int hc_int, h0_eq, htail]
  · rw [ite_eq_right hi]
    refine (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr (fun h hh ↦ ?_) ?_
    · have hh0 : 0 ≤ h := hh
      dsimp only
      refine intervalIntegral.integral_undef fun hth ↦ hi ?_
      have hsub := hth.mono_set (by
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_right (by linarith))
      exact hsub.congr fun s hs ↦ by rw [uIoc_of_le ht0] at hs; exact hst_eq s ⟨hs.1.le, hs.2⟩
    · simp only [add_zero, h0_eq]
      exact intervalIntegral.integral_undef hi

/-- Exact vertical Dupire derivatives of `I(t, ω) = ∫₀ᵗ ω(s) ds` for ANY `ω : ℝ → ℝ`. -/
lemma dupire_runningIntegral_space_any {t : ℝ} (ht0 : 0 ≤ t) (ω : ℝ → ℝ) :
    HasDupireSpaceDeriv (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω 0 ∧
    HasDupireSpaceDeriv2 (fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s) t ω 0 := by
  have hint_inv (ζ : ℝ → ℝ) (h : ℝ) :
      (∫ s in (0 : ℝ)..t, bumpPath t h ζ s) = ∫ s in (0 : ℝ)..t, ζ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t))] with s hs hmem
    rw [uIoc_of_le ht0] at hmem
    exact bumpPath_of_lt h ζ (lt_of_le_of_ne hmem.2 hs)
  refine ⟨?_, ?_⟩
  · unfold HasDupireSpaceDeriv
    have heq : (fun h : ℝ ↦ ∫ s in (0 : ℝ)..t, bumpPath t h ω s) =
        fun _ ↦ ∫ s in (0 : ℝ)..t, ω s := funext fun h ↦ hint_inv ω h
    rw [heq]; exact hasDerivAt_const 0 _
  · unfold HasDupireSpaceDeriv2
    have hz : ∀ ζ : ℝ → ℝ, dupireDx (fun r ξ ↦ ∫ s in (0 : ℝ)..r, ξ s) t ζ = 0 := fun ζ ↦ by
      unfold dupireDx; simp_rw [hint_inv ζ]; simp
    simp_rw [hz]; exact hasDerivAt_const 0 0

private lemma fin1_psd_iff (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.PosSemidef ↔ 0 ≤ A 0 0 := by
  constructor
  · intro h
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (fun _ ↦ 1)
    simpa [star_trivial, dotProduct, Matrix.mulVec] using h1
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      nlinarith [sq_nonneg (x 0)]

/-- **Path-dependent viscosity subsolution on bounded paths** (every continuous or càdlàg path on
`[0, T]` is bounded on `[0, s]`, so `pathNorm` equals the true supremum norm without `ciSup`
truncation). -/
def IsPDViscSubBdd (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    BddAbove (range fun r : Icc 0 t ↦ |ω r.1|) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      BddAbove (range fun r : Icc 0 s ↦ |ω' r.1|) →
      pathDist t ω s ω' < δ → u s ω' ≤ φ s ω') →
    -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤ 0

/-- **Path-dependent viscosity supersolution on bounded paths**. -/
def IsPDViscSuperBdd (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    BddAbove (range fun r : Icc 0 t ↦ |ω r.1|) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      BddAbove (range fun r : Icc 0 s ↦ |ω' r.1|) →
      pathDist t ω s ω' < δ → φ s ω' ≤ u s ω') →
    0 ≤ -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω)

private lemma bddAbove_abs_stopPath_diff {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s)
    {ω ω' : ℝ → ℝ}
    (hω : BddAbove (range fun r : Icc 0 t ↦ |ω r.1|))
    (hω' : BddAbove (range fun r : Icc 0 s ↦ |ω' r.1|)) :
    BddAbove (range fun r : Icc 0 (max t s) ↦ |stopPath t ω r.1 - stopPath s ω' r.1|) := by
  obtain ⟨M₁, hM₁⟩ := hω
  obtain ⟨M₂, hM₂⟩ := hω'
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨r, rfl⟩
  dsimp only [stopPath]
  have h1 : |ω (min r.1 t)| ≤ M₁ := hM₁ ⟨⟨min r.1 t, ⟨le_min r.2.1 ht, min_le_right _ _⟩⟩, rfl⟩
  have h2 : |ω' (min r.1 s)| ≤ M₂ :=
    hM₂ ⟨⟨min r.1 s, ⟨le_min r.2.1 (ht.trans hs), min_le_right _ _⟩⟩, rfl⟩
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Unconditional Second-Order Markovian Path-Dependent Viscosity Comparison**
(eliminating `hmax`, `C^{1,2}`, AND `hCI` from `parabolic_comparison_compact`!):
for arbitrary bounded u.s.c. `U` and bounded l.s.c. `V` on `[0, T] × [a, b]` whose lifts
`u(t, ω) = U(t, ω t)` and `v(t, ω) = V(t, ω t)` satisfy `IsPDViscSubBdd` / `IsPDViscSuperBdd`,
proves `U t x ≤ V t x` for all `t ∈ (0, T]`, `x ∈ [a, b]` directly via
`GeneralParabolicCrandallIshii.parabolic_comparison_no_hCI_usc`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Section 8, Theorem 8.2" (relation := adapted)]
theorem pd_visc_comparison_markovian_compact {T a b M : ℝ} (hT : 0 < T) (_hab : a ≤ b)
    (hM : 0 ≤ M)
    {H₀ : ℝ → ℝ → ℝ → ℝ → ℝ} {ω_m : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ}
    (hU_sub : IsPDViscSubBdd T (fun t ω p q ↦ H₀ t (ω t) p q) (fun t ω ↦ U t (ω t)))
    (hV_sup : IsPDViscSuperBdd T (fun t ω p q ↦ H₀ t (ω t) p q) (fun t ω ↦ V t (ω t)))
    (_hH_ell : ∀ t x p q₁ q₂, q₁ ≤ q₂ → H₀ t x p q₁ ≤ H₀ t x p q₂)
    (hH_cont : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ H₀ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hω_cont : ContinuousAt ω_m 0) (hω_zero : ω_m 0 = 0)
    (hStruct : ∀ (α t s x y q₁ q₂ : ℝ), 0 < α →
      (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (-((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (-((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          ((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        Matrix.fromBlocks (fun _ _ ↦ q₁) 0 0 (-(fun _ _ ↦ q₂))).PosSemidef →
      H₀ (T - t) x (α * (x - y)) q₁ - H₀ (T - s) y (α * (x - y)) q₂ ≤
        ω_m (α * ((t - s) ^ 2 + (x - y) ^ 2) + |t - s| + |x - y|))
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Icc a b, |U t x| ≤ M)
    (hV_bd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Icc a b, |V t x| ≤ M)
    (hU_usc : UpperSemicontinuous fun z : ℝ × ℝ ↦ U z.1 z.2)
    (hV_lsc : LowerSemicontinuous fun z : ℝ × ℝ ↦ V z.1 z.2)
    (h_term : ∀ x ∈ Icc a b, U T x ≤ V T x)
    (h_lat_a : ∀ t ∈ Ioc 0 T, U t a ≤ V t a)
    (h_lat_b : ∀ t ∈ Ioc 0 T, U t b ≤ V t b) :
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc a b, U t x ≤ V t x := by
  let F : ℝ → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
    fun s x _ p X ↦ -H₀ (T - s) (x 0) (p 0) (X 0 0)
  let Uf : ℝ → (Fin 1 → ℝ) → ℝ := fun s x ↦ U (T - s) (x 0)
  let Vf : ℝ → (Fin 1 → ℝ) → ℝ := fun s x ↦ V (T - s) (x 0)
  have hmk_c12 : ∀ (c₀ t₀ x₀ c_t c_x c_xx : ℝ),
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦
        c₀ + c_t * (r - t₀) + c_x * (ζ r - x₀) + (1 / 2 : ℝ) * c_xx * (ζ r - x₀) ^ 2
      IsDupireC12 T φ ∧
      (∀ r ∈ Set.Ico 0 T, ∀ ζ, dupireDt φ r ζ = c_t ∧
        dupireDx φ r ζ = c_x + c_xx * (ζ r - x₀) ∧
        dupireDxx φ r ζ = c_xx) := by
    intro c₀ t₀ x₀ c_t c_x c_xx φ
    let g : ℝ → ℝ → ℝ := fun r y ↦ c₀ + c_t * (r - t₀) + c_x * (y - x₀) +
      (1 / 2 : ℝ) * c_xx * (y - x₀) ^ 2
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ c_x + c_xx * (y - x₀)
    have hgt : ∀ (r : ℝ) (ζ : ℝ → ℝ), HasDerivAt (fun s ↦ g s (ζ r)) c_t r := fun r ζ ↦ by
      dsimp [g]
      have h1 := ((hasDerivAt_id r).sub_const t₀).const_mul c_t
      simpa using ((h1.const_add c₀).add_const (c_x * (ζ r - x₀))).add_const
        ((1 / 2 : ℝ) * c_xx * (ζ r - x₀) ^ 2)
    have hgx : ∀ r y, HasDerivAt (fun z ↦ g r z) (gx r y) y := fun r y ↦ by
      dsimp [g, gx]
      have h1 := ((hasDerivAt_id y).sub_const x₀).const_mul c_x
      have h2 := (((hasDerivAt_id y).sub_const x₀).pow 2).const_mul ((1 / 2 : ℝ) * c_xx)
      exact ((h1.const_add (c₀ + c_t * (r - t₀))).add h2).congr_deriv (by dsimp [gx]; ring)
    have hgxx : ∀ r y, HasDerivAt (fun z ↦ gx r z) c_xx y := fun r y ↦ by
      dsimp [gx]
      simpa using (((hasDerivAt_id y).sub_const x₀).const_mul c_xx).const_add c_x
    have hdm : ∀ r ζ, HasDupireTimeDeriv φ r ζ c_t ∧
        HasDupireSpaceDeriv φ r ζ (gx r (ζ r)) ∧
        HasDupireSpaceDeriv2 φ r ζ c_xx := fun r ζ ↦
      dupire_markovian (g := g) (g_t := fun _ _ ↦ c_t) (g_x := gx) (g_xx := fun _ _ ↦ c_xx)
        r ζ (hgt r ζ) (hgx r) (hgxx r (ζ r))
    refine ⟨{
      nonAntic := fun r hr ω₁ ω₂ h ↦ by dsimp [φ]; rw [h r ⟨hr.1, le_rfl⟩]
      hasDt := fun r hr ζ ↦ (hdm r ζ).1.eq_dupireDt ▸ (hdm r ζ).1
      hasDx := fun r hr ζ ↦ (hdm r ζ).2.1.eq_dupireDx ▸ (hdm r ζ).2.1
      hasDxx := fun r hr ζ ↦ (hdm r ζ).2.2.eq_dupireDxx ▸ (hdm r ζ).2.2 },
      fun r _ ζ ↦ ⟨(hdm r ζ).1.eq_dupireDt, (hdm r ζ).2.1.eq_dupireDx,
        (hdm r ζ).2.2.eq_dupireDxx⟩⟩
  have hF_prop : ∀ s, IsProper (F s) := fun _ _ _ _ _ _ _ ↦ le_rfl
  let K : Set (Fin 1 → ℝ) := { x | x 0 ∈ Icc a b }
  let Γ : Set (Fin 1 → ℝ) := { x | x 0 = a ∨ x 0 = b }
  have hK_eq : K = (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm '' Set.Icc a b := by
    ext x; simp only [K, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx; exact ⟨x 0, hx, by funext i; fin_cases i; rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.image (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.continuous
  have hKdiff_eq : K \ Γ = { x : Fin 1 → ℝ | x 0 ∈ Ioo a b } := by
    ext x; simp only [K, Γ, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, ha, hb⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2.le⟩, h1.ne', h2.ne⟩
  have hopen : IsOpen (K \ Γ) := by
    rw [hKdiff_eq]; exact isOpen_Ioo.preimage (continuous_apply 0)
  have hsub_F : IsParaVisc2Subsolution F T (K \ Γ) Uf := by
    intro s hs x _ a₀ p X hjet
    have ht₀ : T - s ∈ Set.Ico 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpos_eps : ∀ ε > 0, a₀ - ε - H₀ (T - s) (x 0) (p 0) (X 0 0 + 2 * ε) ≤ 0 := by
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hjet.2 ε hε)
      let δ := min (Real.sqrt r / 2) (r / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      let ω₀ : ℝ → ℝ := fun _ ↦ x 0
      have hω₀_bdd : BddAbove (range fun u : Icc 0 (T - s) ↦ |ω₀ u.1|) :=
        ⟨|x 0|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      obtain ⟨hφ_c12, hφ_d⟩ :=
        hmk_c12 (U (T - s) (x 0)) (T - s) (x 0) (-a₀ + ε) (p 0) (X 0 0 + 2 * ε)
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦
        U (T - s) (x 0) + (-a₀ + ε) * (t - (T - s)) + p 0 * (ω t - x 0) +
          (1 / 2 : ℝ) * (X 0 0 + 2 * ε) * (ω t - x 0) ^ 2
      have htouch : U (T - s) (ω₀ (T - s)) = φ (T - s) ω₀ := by simp [φ, ω₀]
      have hge : ∀ t ∈ Ico (T - s) T, ∀ ω',
          BddAbove (range fun u : Icc 0 t ↦ |ω' u.1|) →
          pathDist (T - s) ω₀ t ω' < δ → U t (ω' t) ≤ φ t ω' := fun t ht ω' hω'_bdd hd ↦ by
        have ht_diff : 0 ≤ t - (T - s) := sub_nonneg.mpr ht.1
        have hsqrt_lt : Real.sqrt (t - (T - s)) < δ := by
          have : Real.sqrt |T - s - t| ≤ pathDist (T - s) ω₀ t ω' := by
            unfold pathDist; linarith [pathNorm_nonneg (max (T - s) t)
              (fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u)]
          rw [show T - s - t = -(t - (T - s)) by ring, abs_neg, abs_of_nonneg ht_diff] at this
          linarith
        have htd_lt : t - (T - s) < r := by
          have h1 : Real.sqrt (t - (T - s)) < Real.sqrt r / 2 :=
            hsqrt_lt.trans_le (min_le_left _ _)
          have h2 : t - (T - s) < (Real.sqrt r / 2) ^ 2 := by
            nlinarith [Real.sq_sqrt ht_diff, Real.sqrt_nonneg (t - (T - s)), h1]
          rw [div_pow, Real.sq_sqrt hr.le] at h2; linarith
        have hx_lt : |ω' t - x 0| < r := by
          have hbd := bddAbove_abs_stopPath_diff ht₀.1 ht.1 hω₀_bdd hω'_bdd
          have hmem := abs_le_pathNorm (T := max (T - s) t) (s := t)
            (ω := fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u)
            (le_max_of_le_left ht₀.1) hbd
            ⟨by linarith [ht₀.1, ht.1], le_max_right _ _⟩
          have heq : |stopPath (T - s) ω₀ t - stopPath t ω' t| = |ω' t - x 0| := by
            simp [stopPath, ω₀, abs_sub_comm]
          rw [heq] at hmem
          have hpd : pathNorm (max (T - s) t)
              (fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u) < δ := by
            unfold pathDist at hd; linarith [Real.sqrt_nonneg |T - s - t|]
          linarith [min_le_right (Real.sqrt r / 2) (r / 2)]
        have hmem_ball : (T - t, (fun _ : Fin 1 ↦ ω' t)) ∈ Metric.ball (s, x) r := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, show T - t - s = -(t - (T - s)) by ring, abs_neg,
              abs_of_nonneg ht_diff]; exact htd_lt
          · rw [dist_pi_lt_iff hr]; intro i; fin_cases i; simpa [Real.dist_eq] using hx_lt
        have hj := hball hmem_ball
        dsimp [Uf, dotProduct, quadForm, Matrix.mulVec, euclSq] at hj
        simp only [Fin.sum_univ_one, show T - (T - t) = t by ring,
          show T - t - s = -(t - (T - s)) by ring, abs_neg, abs_of_nonneg ht_diff] at hj
        dsimp [φ]; nlinarith [hj]
      have hres := hU_sub.2 (T - s) ht₀ ω₀ φ hω₀_bdd hφ_c12 htouch ⟨δ, hδ, hge⟩
      obtain ⟨hdt, hdx, hdxx⟩ := hφ_d (T - s) ht₀ ω₀
      rw [hdt, hdx, hdxx] at hres
      simp only [ω₀, sub_self, mul_zero, add_zero] at hres
      linarith
    have hcont_q : ContinuousAt (fun ε : ℝ ↦ a₀ - ε - H₀ (T - s) (x 0) (p 0) (X 0 0 + 2 * ε)) 0 :=
      (continuous_const.sub continuous_id |>.sub
        (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk
            (continuous_const.add (continuous_const.mul continuous_id))))))).continuousAt
    have hlim : Tendsto (fun ε : ℝ ↦ a₀ - ε - H₀ (T - s) (x 0) (p 0) (X 0 0 + 2 * ε))
        (𝓝[>] 0) (𝓝 (a₀ - H₀ (T - s) (x 0) (p 0) (X 0 0))) := by
      simpa using hcont_q.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hpos_eps ε hε)
  have hsup_F : IsParaVisc2Supersolution F T (K \ Γ) Vf := by
    intro s hs x _ a₀ p X hjet
    have ht₀ : T - s ∈ Set.Ico 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpos_eps : ∀ ε > 0, 0 ≤ a₀ + ε - H₀ (T - s) (x 0) (p 0) (X 0 0 - 2 * ε) := by
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hjet.2 ε hε)
      let δ := min (Real.sqrt r / 2) (r / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      let ω₀ : ℝ → ℝ := fun _ ↦ x 0
      have hω₀_bdd : BddAbove (range fun u : Icc 0 (T - s) ↦ |ω₀ u.1|) :=
        ⟨|x 0|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      obtain ⟨hφ_c12, hφ_d⟩ :=
        hmk_c12 (V (T - s) (x 0)) (T - s) (x 0) (-a₀ - ε) (p 0) (X 0 0 - 2 * ε)
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦
        V (T - s) (x 0) + (-a₀ - ε) * (t - (T - s)) + p 0 * (ω t - x 0) +
          (1 / 2 : ℝ) * (X 0 0 - 2 * ε) * (ω t - x 0) ^ 2
      have htouch : V (T - s) (ω₀ (T - s)) = φ (T - s) ω₀ := by simp [φ, ω₀]
      have hle : ∀ t ∈ Ico (T - s) T, ∀ ω',
          BddAbove (range fun u : Icc 0 t ↦ |ω' u.1|) →
          pathDist (T - s) ω₀ t ω' < δ → φ t ω' ≤ V t (ω' t) := fun t ht ω' hω'_bdd hd ↦ by
        have ht_diff : 0 ≤ t - (T - s) := sub_nonneg.mpr ht.1
        have hsqrt_lt : Real.sqrt (t - (T - s)) < δ := by
          have : Real.sqrt |T - s - t| ≤ pathDist (T - s) ω₀ t ω' := by
            unfold pathDist; linarith [pathNorm_nonneg (max (T - s) t)
              (fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u)]
          rw [show T - s - t = -(t - (T - s)) by ring, abs_neg, abs_of_nonneg ht_diff] at this
          linarith
        have htd_lt : t - (T - s) < r := by
          have h1 : Real.sqrt (t - (T - s)) < Real.sqrt r / 2 :=
            hsqrt_lt.trans_le (min_le_left _ _)
          have h2 : t - (T - s) < (Real.sqrt r / 2) ^ 2 := by
            nlinarith [Real.sq_sqrt ht_diff, Real.sqrt_nonneg (t - (T - s)), h1]
          rw [div_pow, Real.sq_sqrt hr.le] at h2; linarith
        have hx_lt : |ω' t - x 0| < r := by
          have hbd := bddAbove_abs_stopPath_diff ht₀.1 ht.1 hω₀_bdd hω'_bdd
          have hmem := abs_le_pathNorm (T := max (T - s) t) (s := t)
            (ω := fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u)
            (le_max_of_le_left ht₀.1) hbd
            ⟨by linarith [ht₀.1, ht.1], le_max_right _ _⟩
          have heq : |stopPath (T - s) ω₀ t - stopPath t ω' t| = |ω' t - x 0| := by
            simp [stopPath, ω₀, abs_sub_comm]
          rw [heq] at hmem
          have hpd : pathNorm (max (T - s) t)
              (fun u ↦ stopPath (T - s) ω₀ u - stopPath t ω' u) < δ := by
            unfold pathDist at hd; linarith [Real.sqrt_nonneg |T - s - t|]
          linarith [min_le_right (Real.sqrt r / 2) (r / 2)]
        have hmem_ball : (T - t, (fun _ : Fin 1 ↦ ω' t)) ∈ Metric.ball (s, x) r := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, show T - t - s = -(t - (T - s)) by ring, abs_neg,
              abs_of_nonneg ht_diff]; exact htd_lt
          · rw [dist_pi_lt_iff hr]; intro i; fin_cases i; simpa [Real.dist_eq] using hx_lt
        have hj := hball hmem_ball
        dsimp [Vf, dotProduct, quadForm, Matrix.mulVec, euclSq] at hj
        simp only [Fin.sum_univ_one, show T - (T - t) = t by ring,
          show T - t - s = -(t - (T - s)) by ring, abs_neg, abs_of_nonneg ht_diff] at hj
        dsimp [φ]; nlinarith [hj]
      have hres := hV_sup.2 (T - s) ht₀ ω₀ φ hω₀_bdd hφ_c12 htouch ⟨δ, hδ, hle⟩
      obtain ⟨hdt, hdx, hdxx⟩ := hφ_d (T - s) ht₀ ω₀
      rw [hdt, hdx, hdxx] at hres
      simp only [ω₀, sub_self, mul_zero, add_zero] at hres
      linarith
    have hcont_q : ContinuousAt (fun ε : ℝ ↦ a₀ + ε - H₀ (T - s) (x 0) (p 0) (X 0 0 - 2 * ε)) 0 :=
      (continuous_const.add continuous_id |>.sub
        (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))))).continuousAt
    have hlim : Tendsto (fun ε : ℝ ↦ a₀ + ε - H₀ (T - s) (x 0) (p 0) (X 0 0 - 2 * ε))
        (𝓝[>] 0) (𝓝 (a₀ - H₀ (T - s) (x 0) (p 0) (X 0 0))) := by
      simpa using hcont_q.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hpos_eps ε hε)
  have hcomp := parabolic_comparison_no_hCI_usc (n := 1) (F := F) (M := M) (ω := ω_m)
    hF_prop
    (by dsimp [F]; fun_prop)
    hω_cont hω_zero
    (fun α s₁ s₂ x y _ X Y hα hpsd ↦ by
      dsimp [F]
      have hpsd' :
          (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (-((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
              (-((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
              ((2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
            Matrix.fromBlocks (fun _ _ ↦ X 0 0) 0 0 (-(fun _ _ ↦ Y 0 0))).PosSemidef := by
        have hX : (fun _ _ : Fin 1 ↦ X 0 0) = X := by ext i j; fin_cases i; fin_cases j; rfl
        have hY : (fun _ _ : Fin 1 ↦ Y 0 0) = Y := by ext i j; fin_cases i; fin_cases j; rfl
        rwa [hX, hY]
      have h := hStruct α s₁ s₂ (x 0) (y 0) (X 0 0) (Y 0 0) hα hpsd'
      have heq : euclSq (x - y) = (x 0 - y 0) ^ 2 := by simp [euclSq, dotProduct, pow_two]
      have hn : euclNorm (x - y) = |x 0 - y 0| := by simp [euclNorm, heq, Real.sqrt_sq_eq_abs]
      rw [heq, hn]
      linarith)
    hT hK_comp hopen hM
    (fun s hs x hx ↦ hU_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (x 0) hx)
    (fun s hs x hx ↦ hV_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (x 0) hx)
    (hU_usc.comp (Continuous.prodMk
      (continuous_const.sub (continuous_fst (X := ℝ) (Y := Fin 1 → ℝ)))
      ((continuous_apply 0).comp (continuous_snd (X := ℝ) (Y := Fin 1 → ℝ)))))
    (hV_lsc.comp (Continuous.prodMk
      (continuous_const.sub (continuous_fst (X := ℝ) (Y := Fin 1 → ℝ)))
      ((continuous_apply 0).comp (continuous_snd (X := ℝ) (Y := Fin 1 → ℝ)))))
    (fun x hx ↦ by rw [sub_zero]; exact h_term (x 0) hx)
    (fun s hs x hx ↦ by
      rcases hx with ha | hb
      · rw [ha]; exact h_lat_a (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · rw [hb]; exact h_lat_b (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    hsub_F hsup_F
  intro t ht x hx
  have := hcomp (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (fun _ ↦ x) hx
  simpa [Uf, Vf] using this

/-- **Path-dependent viscosity subsolution on bounded `L²` paths** (satisfied by all continuous
and càdlàg paths on `[0, T]`). -/
def IsPDViscSubBddL2 (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    BddAbove (range fun r : Icc 0 t ↦ |ω r.1|) →
    MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      BddAbove (range fun r : Icc 0 s ↦ |ω' r.1|) →
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist t ω s ω' < δ → u s ω' ≤ φ s ω') →
    -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω) ≤ 0

/-- **Path-dependent viscosity supersolution on bounded `L²` paths**. -/
def IsPDViscSuperBddL2 (T : ℝ) (H : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  IsNonAnticipative T u ∧
  ∀ t ∈ Set.Ico 0 T, ∀ ω φ,
    BddAbove (range fun r : Icc 0 t ↦ |ω r.1|) →
    MemLp (stopPath t ω) 2 (volume.restrict (Set.Icc 0 T)) →
    IsDupireC12 T φ →
    u t ω = φ t ω →
    (∃ δ > 0, ∀ s ∈ Ico t T, ∀ ω',
      BddAbove (range fun r : Icc 0 s ↦ |ω' r.1|) →
      MemLp (stopPath s ω') 2 (volume.restrict (Set.Icc 0 T)) →
      pathDist t ω s ω' < δ → φ s ω' ≤ u s ω') →
    0 ≤ -dupireDt φ t ω - H t ω (dupireDx φ t ω) (dupireDxx φ t ω)

/-- **Unconditional Second-Order Non-Markovian (Running-Integral) Path-Dependent Viscosity
Comparison**: for arbitrary bounded u.s.c. `U(t, y, x)` and bounded l.s.c. `V(t, y, x)` on
`[0, T] × [c, d] × [a, b]` whose genuine non-Markovian lifts `runIntFun U` and `runIntFun V`
satisfy `IsPDViscSubBddL2` / `IsPDViscSuperBddL2` for `-∂_t u - H₀(t, ∫₀ᵗ ω, ω t, ∂_ω u, ∂_{ωω} u)`,
proves `U t y x ≤ V t y x` on `(0, T] × [c, d] × [a, b]` with **ZERO `hmax`, ZERO `C^{1,2}`, and
ZERO `hCI`**, by lifting to `-U_t - x U_y - H₀(t, y, x, U_x, U_{xx})` via
`GeneralParabolicCrandallIshii.parabolic_comparison_no_hCI_usc`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Section 8, Theorem 8.2" (relation := adapted)]
theorem pd_visc_comparison_runInt_compact {T a b c d M : ℝ} (hT : 0 < T)
    (_hab : a ≤ b) (_hcd : c ≤ d) (hM : 0 ≤ M)
    {H₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {ω_m : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ → ℝ}
    (hU_sub : IsPDViscSubBddL2 T
      (fun t ω p q ↦ H₀ t (∫ s in (0 : ℝ)..t, ω s) (ω t) p q) (runIntFun U))
    (hV_sup : IsPDViscSuperBddL2 T
      (fun t ω p q ↦ H₀ t (∫ s in (0 : ℝ)..t, ω s) (ω t) p q) (runIntFun V))
    (_hH_ell : ∀ t y x p q₁ q₂, q₁ ≤ q₂ → H₀ t y x p q₁ ≤ H₀ t y x p q₂)
    (hH_cont : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ H₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hω_cont : ContinuousAt ω_m 0) (hω_zero : ω_m 0 = 0)
    (hStruct : ∀ (α t s : ℝ) (z₁ z₂ : Fin 2 → ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ),
      0 < α →
      (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (-((2 * α) • 1))
        (-((2 * α) • 1)) ((2 * α) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef →
      (-z₂ 0 * (α * (z₁ 1 - z₂ 1)) - H₀ (T - s) (z₂ 1) (z₂ 0) (α * (z₁ 0 - z₂ 0)) (Y 0 0)) -
      (-z₁ 0 * (α * (z₁ 1 - z₂ 1)) - H₀ (T - t) (z₁ 1) (z₁ 0) (α * (z₁ 0 - z₂ 0)) (X 0 0)) ≤
        ω_m (α * ((t - s) ^ 2 + euclSq (z₁ - z₂)) + |t - s| + euclNorm (z₁ - z₂)))
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, |U t y x| ≤ M)
    (hV_bd : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, |V t y x| ≤ M)
    (hU_usc : UpperSemicontinuous fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2)
    (hV_lsc : LowerSemicontinuous fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2)
    (h_term : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, U T y x ≤ V T y x)
    (h_bdy : ∀ t ∈ Ioc 0 T, ∀ y ∈ Icc c d, ∀ x ∈ Icc a b,
      (x = a ∨ x = b ∨ y = c ∨ y = d) → U t y x ≤ V t y x) :
    ∀ t ∈ Ioc 0 T, ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, U t y x ≤ V t y x := by
  let F : ℝ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun s z _ p X ↦ -z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0)
  let Uf : ℝ → (Fin 2 → ℝ) → ℝ := fun s z ↦ U (T - s) (z 1) (z 0)
  let Vf : ℝ → (Fin 2 → ℝ) → ℝ := fun s z ↦ V (T - s) (z 1) (z 0)
  -- Helper: quadratic `runIntFun` test functional is in `IsDupireC12 T`.
  have hri_c12 : ∀ (c₀ t₀ x₀ y₀ c_t c_x c_y c_xx c_xy c_yy : ℝ),
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦
        c₀ + c_t * (r - t₀) + c_x * (ζ r - x₀) + c_y * ((∫ s in (0 : ℝ)..r, ζ s) - y₀) +
          (1 / 2 : ℝ) * c_xx * (ζ r - x₀) ^ 2 +
          c_xy * (ζ r - x₀) * ((∫ s in (0 : ℝ)..r, ζ s) - y₀) +
          (1 / 2 : ℝ) * c_yy * ((∫ s in (0 : ℝ)..r, ζ s) - y₀) ^ 2
      IsDupireC12 T φ ∧
      (∀ r ∈ Set.Ico 0 T, ∀ ζ, Continuous ζ →
        dupireDt φ r ζ = c_t + (c_y + c_xy * (ζ r - x₀) +
          c_yy * ((∫ s in (0 : ℝ)..r, ζ s) - y₀)) * ζ r ∧
        dupireDx φ r ζ = c_x + c_xx * (ζ r - x₀) +
          c_xy * ((∫ s in (0 : ℝ)..r, ζ s) - y₀) ∧
        dupireDxx φ r ζ = c_xx) := by
    intro c₀ t₀ x₀ y₀ c_t c_x c_y c_xx c_xy c_yy φ
    let I : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ ∫ s in (0 : ℝ)..r, ζ s
    classical
    let dI : ℝ → (ℝ → ℝ) → ℝ := fun r ζ ↦ if IntervalIntegrable ζ volume 0 r then ζ r else 0
    have hX_dt : ∀ r ζ, HasDupireTimeDeriv (fun r' ζ' ↦ ζ' r' - x₀) r ζ 0 := fun r ζ ↦ by
      unfold HasDupireTimeDeriv
      exact (hasDerivWithinAt_const 0 (Ici 0) (ζ r - x₀)).congr
        (fun h hh ↦ by
          dsimp only
          rw [stopPath_of_ge ζ (show r ≤ r + h by linarith [show (0 : ℝ) ≤ h from hh])])
        (by dsimp only; rw [add_zero, stopPath_of_ge ζ le_rfl])
    have hX_dx : ∀ r ζ, HasDupireSpaceDeriv (fun r' ζ' ↦ ζ' r' - x₀) r ζ 1 := fun r ζ ↦ by
      unfold HasDupireSpaceDeriv
      exact ((hasDerivAt_id (0 : ℝ)).const_add (ζ r) |>.sub_const x₀ |>.congr_deriv (by ring))
        |>.congr_of_eventuallyEq
          (Eventually.of_forall fun h ↦ by dsimp only [id]; rw [bumpPath_of_ge h ζ le_rfl])
    have hI_dt : ∀ r ∈ Set.Ico 0 T, ∀ ζ,
      HasDupireTimeDeriv (fun r' ζ' ↦ I r' ζ' - y₀) r ζ (dI r ζ) :=
      fun r hr ζ ↦ (dupire_runningIntegral_time_any hr.1 ζ).sub
        (hasDupireTimeDeriv_const y₀ r ζ) |>.congr_deriv (by ring)
    have hI_dx : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireSpaceDeriv (fun r' ζ' ↦ I r' ζ' - y₀) r ζ 0 :=
      fun r hr ζ ↦ (dupire_runningIntegral_space_any hr.1 ζ).1.sub
        (hasDupireSpaceDeriv_const y₀ r ζ) |>.congr_deriv (by ring)
    have hT_dt : ∀ r ζ, HasDupireTimeDeriv (fun r' _ ↦ c_t * (r' - t₀)) r ζ c_t := fun r ζ ↦ by
      unfold HasDupireTimeDeriv
      exact ((((hasDerivAt_id (0 : ℝ)).const_add r).sub_const t₀).const_mul c_t
        |>.congr_deriv (by ring)).hasDerivWithinAt
    have hIst : ∀ r ∈ Set.Ico 0 T, ∀ ζ, I r (stopPath r ζ) = I r ζ := fun r hr ζ ↦
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs; exact stopPath_of_le ζ hs.2
    have hXst : ∀ r ζ, stopPath r ζ r = ζ r := fun r ζ ↦ stopPath_of_ge ζ le_rfl
    have hdt_all : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireTimeDeriv φ r ζ
        (c_t + (c_y + c_xy * (ζ r - x₀) + c_yy * (I r ζ - y₀)) * dI r ζ) := fun r hr ζ ↦ by
      have h1 := hasDupireTimeDeriv_const c₀ r ζ
      have h2 := hT_dt r ζ
      have h3 := (hX_dt r ζ).const_mul c_x
      have h4 := (hI_dt r hr ζ).const_mul c_y
      have h5 := (((hX_dt r ζ).mul (hX_dt r ζ)).const_mul ((1 / 2 : ℝ) * c_xx))
      have h6 := (((hX_dt r ζ).mul (hI_dt r hr ζ)).const_mul c_xy)
      have h7 := (((hI_dt r hr ζ).mul (hI_dt r hr ζ)).const_mul ((1 / 2 : ℝ) * c_yy))
      have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
      have heq_f : (fun r' ζ' ↦ c₀ + c_t * (r' - t₀) + c_x * (ζ' r' - x₀) +
          c_y * (I r' ζ' - y₀) + (1 / 2 : ℝ) * c_xx * ((ζ' r' - x₀) * (ζ' r' - x₀)) +
          c_xy * ((ζ' r' - x₀) * (I r' ζ' - y₀)) +
          (1 / 2 : ℝ) * c_yy * ((I r' ζ' - y₀) * (I r' ζ' - y₀))) = φ := by
        ext r' ζ'; dsimp [φ, I]; ring
      rw [heq_f, hXst r ζ, hIst r hr ζ] at hsum
      exact hsum.congr_deriv (by ring)
    have hdx_all : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireSpaceDeriv φ r ζ
        (c_x + c_xx * (ζ r - x₀) + c_xy * (I r ζ - y₀)) := fun r hr ζ ↦ by
      have h1 := hasDupireSpaceDeriv_const c₀ r ζ
      have h2 : HasDupireSpaceDeriv (fun r' _ ↦ c_t * (r' - t₀)) r ζ 0 :=
        hasDupireSpaceDeriv_const (c_t * (r - t₀)) r ζ
      have h3 := (hX_dx r ζ).const_mul c_x
      have h4 := (hI_dx r hr ζ).const_mul c_y
      have h5 := (((hX_dx r ζ).mul (hX_dx r ζ)).const_mul ((1 / 2 : ℝ) * c_xx))
      have h6 := (((hX_dx r ζ).mul (hI_dx r hr ζ)).const_mul c_xy)
      have h7 := (((hI_dx r hr ζ).mul (hI_dx r hr ζ)).const_mul ((1 / 2 : ℝ) * c_yy))
      have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
      have heq_f : (fun r' ζ' ↦ c₀ + c_t * (r' - t₀) + c_x * (ζ' r' - x₀) +
          c_y * (I r' ζ' - y₀) + (1 / 2 : ℝ) * c_xx * ((ζ' r' - x₀) * (ζ' r' - x₀)) +
          c_xy * ((ζ' r' - x₀) * (I r' ζ' - y₀)) +
          (1 / 2 : ℝ) * c_yy * ((I r' ζ' - y₀) * (I r' ζ' - y₀))) = φ := by
        ext r' ζ'; dsimp [φ, I]; ring
      rw [heq_f] at hsum
      exact hsum.congr_deriv (by ring)
    have hdxx_all : ∀ r ∈ Set.Ico 0 T, ∀ ζ, HasDupireSpaceDeriv2 φ r ζ c_xx := fun r hr ζ ↦ by
      unfold HasDupireSpaceDeriv2
      have hval : ∀ h, dupireDx φ r (bumpPath r h ζ) =
          c_x + c_xx * (ζ r - x₀) + c_xy * (I r ζ - y₀) + c_xx * h := fun h ↦ by
        rw [(hdx_all r hr (bumpPath r h ζ)).eq_dupireDx, bumpPath_of_ge h ζ le_rfl]
        have hi : I r (bumpPath r h ζ) = I r ζ := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := r))] with s hs hm
          rw [uIoc_of_le hr.1] at hm
          exact bumpPath_of_lt h ζ (lt_of_le_of_ne hm.2 hs)
        rw [hi]; ring
      simp_rw [hval]
      have h1 := (hasDerivAt_const (0 : ℝ)
        (c_x + c_xx * (ζ r - x₀) + c_xy * (I r ζ - y₀))).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul c_xx)
      simpa using h1
    refine ⟨{
      nonAntic := fun r hr ω₁ ω₂ h ↦ by
        dsimp [φ]
        have hI := isNonAnticipative_runningIntegral T r ⟨hr.1, hr.2⟩ ω₁ ω₂ h
        dsimp only at hI; rw [h r ⟨hr.1, le_rfl⟩, hI]
      hasDt := fun r hr ζ ↦ (hdt_all r hr ζ).eq_dupireDt ▸ hdt_all r hr ζ
      hasDx := fun r hr ζ ↦ (hdx_all r hr ζ).eq_dupireDx ▸ hdx_all r hr ζ
      hasDxx := fun r hr ζ ↦ (hdxx_all r hr ζ).eq_dupireDxx ▸ hdxx_all r hr ζ },
      fun r hr ζ hζ ↦ ⟨by
        rw [(hdt_all r hr ζ).eq_dupireDt]
        dsimp [dI]; rw [ite_eq_left (hζ.intervalIntegrable (μ := volume) 0 r)],
        (hdx_all r hr ζ).eq_dupireDx, (hdxx_all r hr ζ).eq_dupireDxx⟩⟩
  -- Continuous witness path `ω₀` with `ω₀ t₀ = x₀` and `∫₀^{t₀} ω₀ = y₀` (for `t₀ > 0`).
  have hwitness : ∀ (t₀ x₀ y₀ : ℝ), 0 < t₀ →
      let ω₀ : ℝ → ℝ := fun r ↦
        if r < t₀ then x₀ + 2 * (y₀ / t₀ - x₀) * (1 - r / t₀) else x₀
      Continuous ω₀ ∧ ω₀ t₀ = x₀ ∧ (∫ s in (0 : ℝ)..t₀, ω₀ s) = y₀ := by
    intro t₀ x₀ y₀ ht₀ ω₀
    have hc : Continuous ω₀ := by
      have h1 : Continuous (fun r : ℝ ↦ x₀ + 2 * (y₀ / t₀ - x₀) * (1 - r / t₀)) :=
        continuous_const.add (continuous_const.mul (continuous_const.sub
          (continuous_id.div_const t₀)))
      have heq : ω₀ = fun r ↦ if r ≤ t₀ then x₀ + 2 * (y₀ / t₀ - x₀) * (1 - r / t₀) else x₀ := by
        ext r; dsimp [ω₀]
        by_cases hlt : r < t₀
        · simp [hlt, hlt.le]
        · push Not at hlt
          by_cases hEq : r = t₀
          · subst hEq; simp [div_self ht₀.ne']
          · simp [not_lt_of_ge hlt, not_le_of_gt (lt_of_le_of_ne hlt (Ne.symm hEq))]
      rw [heq]
      exact Continuous.if_le h1 continuous_const continuous_id continuous_const
        fun r hr ↦ by subst hr; simp [div_self ht₀.ne']
    have hev : ω₀ t₀ = x₀ := by simp [ω₀]
    have hint : (∫ s in (0 : ℝ)..t₀, ω₀ s) = y₀ := by
      have heq : ∫ s in (0 : ℝ)..t₀, ω₀ s =
          ∫ s in (0 : ℝ)..t₀, (x₀ + 2 * (y₀ / t₀ - x₀) * (1 - s / t₀)) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t₀))] with s hs hm
          rw [uIoc_of_le ht₀.le] at hm
          simp [ω₀, lt_of_le_of_ne hm.2 hs])
      rw [heq]
      have hanti : ∀ s ∈ uIcc (0 : ℝ) t₀,
          HasDerivAt (fun r : ℝ ↦ x₀ * r + 2 * (y₀ / t₀ - x₀) * (r - r ^ 2 / (2 * t₀)))
            (x₀ + 2 * (y₀ / t₀ - x₀) * (1 - s / t₀)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ x₀ * r) x₀ s := by
          simpa using (hasDerivAt_id s).const_mul x₀
        have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / (2 * t₀)) (s / t₀) s := by
          have := (hasDerivAt_pow 2 s).div_const (2 * t₀)
          exact this.congr_deriv (by field_simp [ht₀.ne']; ring)
        exact (h1.add (((hasDerivAt_id s).sub h2).const_mul (2 * (y₀ / t₀ - x₀))))
          |>.congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
        ((continuous_const.add (continuous_const.mul (continuous_const.sub
          (continuous_id.div_const t₀)))).intervalIntegrable 0 t₀)
      rw [hftc]; field_simp [ht₀.ne']; ring
    exact ⟨hc, hev, hint⟩
  have hF_prop : ∀ s, IsProper (F s) := fun _ _ _ _ _ _ _ ↦ le_rfl
  let K : Set (Fin 2 → ℝ) := { z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d }
  let Γ : Set (Fin 2 → ℝ) := { z | z ∈ K ∧ (z 0 = a ∨ z 0 = b ∨ z 1 = c ∨ z 1 = d) }
  have hK_eq : K = (fun z : ℝ × ℝ ↦ (![z.1, z.2] : Fin 2 → ℝ)) ''
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext z; simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    constructor
    · intro hz; exact ⟨(z 0, z 1), hz, by funext i; fin_cases i <;> rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact hxy
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    have hc : Continuous fun z : ℝ × ℝ ↦ (![z.1, z.2] : Fin 2 → ℝ) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact (isCompact_Icc.prod isCompact_Icc).image hc
  have hKdiff_eq : K \ Γ = { z : Fin 2 → ℝ | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d } := by
    ext z; simp only [K, Γ, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, not_and,
      not_or]
    constructor
    · rintro ⟨hK, hnot⟩
      obtain ⟨ha, hb, hc, hd⟩ := hnot hK
      exact ⟨⟨lt_of_le_of_ne hK.1.1 (Ne.symm ha), lt_of_le_of_ne hK.1.2 hb⟩,
        ⟨lt_of_le_of_ne hK.2.1 (Ne.symm hc), lt_of_le_of_ne hK.2.2 hd⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩, fun _ ↦ ⟨h1.ne', h2.ne, h3.ne', h4.ne⟩⟩
  have hopen : IsOpen (K \ Γ) := by
    rw [hKdiff_eq]
    exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
      (isOpen_Ioo.preimage (continuous_apply 1))
  -- Common distance bound for `runIntFun` viscosity transfer.
  have hdist_ri : ∀ (t₀ : ℝ) (ω₀ : ℝ → ℝ) (r : ℝ), 0 ≤ t₀ → t₀ < T → 0 < r →
      Continuous ω₀ →
      ∃ δ > 0, ∀ t ∈ Ico t₀ T, ∀ ω',
        BddAbove (range fun u : Icc 0 t ↦ |ω' u.1|) →
        MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) →
        pathDist t₀ ω₀ t ω' < δ →
        t - t₀ < r ∧ |ω' t - ω₀ t₀| < r ∧
          |(∫ u in (0 : ℝ)..t, ω' u) - (∫ u in (0 : ℝ)..t₀, ω₀ u)| < r := by
    intro t₀ ω₀ r ht₀ htT hr hω₀c
    have hω₀_bdd : BddAbove (range fun u : Icc 0 t₀ ↦ |ω₀ u.1|) :=
      pathNorm_bddAbove_of_continuousOn hω₀c.continuousOn
    let Cscale : ℝ := t₀ + |ω₀ t₀| + 2
    have hCs : 0 < Cscale := by dsimp [Cscale]; positivity
    let δ := min 1 (min (Real.sqrt r / 2) (min (r / 2) (r / (2 * Cscale))))
    have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity)
      (lt_min (by positivity) (div_pos hr (by positivity))))
    refine ⟨δ, hδ, fun t ht ω' hω'_bdd hω'_lp hd ↦ ?_⟩
    have ht_diff : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    have hbd := bddAbove_abs_stopPath_diff ht₀ ht.1 hω₀_bdd hω'_bdd
    have hsqrt_lt : Real.sqrt (t - t₀) < δ := by
      have : Real.sqrt |t₀ - t| ≤ pathDist t₀ ω₀ t ω' := by
        unfold pathDist; linarith [pathNorm_nonneg (max t₀ t)
          (fun u ↦ stopPath t₀ ω₀ u - stopPath t ω' u)]
      rw [show t₀ - t = -(t - t₀) by ring, abs_neg, abs_of_nonneg ht_diff] at this
      linarith
    have hpn_lt : pathNorm (max t₀ t) (fun u ↦ stopPath t₀ ω₀ u - stopPath t ω' u) < δ := by
      unfold pathDist at hd; linarith [Real.sqrt_nonneg |t₀ - t|]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ_sq : δ ≤ Real.sqrt r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_r : δ ≤ r / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_C : δ ≤ r / (2 * Cscale) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have htd_lt : t - t₀ < r := by
      have h2 : t - t₀ < (Real.sqrt r / 2) ^ 2 := by
        nlinarith [Real.sq_sqrt ht_diff, Real.sqrt_nonneg (t - t₀), hsqrt_lt, hδ_sq]
      rw [div_pow, Real.sq_sqrt hr.le] at h2; linarith
    have hpt_bd : ∀ u ∈ Icc 0 t, |stopPath t₀ ω₀ u - ω' u| ≤ δ := fun u hu ↦ by
      have hmem := abs_le_pathNorm (T := max t₀ t) (s := u)
        (ω := fun r ↦ stopPath t₀ ω₀ r - stopPath t ω' r)
        (le_max_of_le_left ht₀) hbd
        ⟨hu.1, hu.2.trans (le_max_right _ _)⟩
      have heq : stopPath t ω' u = ω' u := stopPath_of_le ω' hu.2
      rw [heq] at hmem; linarith
    have hx_lt : |ω' t - ω₀ t₀| < r := by
      have h1 := hpt_bd t ⟨ht₀.trans ht.1, le_rfl⟩
      rw [stopPath_of_ge ω₀ ht.1, abs_sub_comm] at h1
      linarith
    have hint_lt : |(∫ u in (0 : ℝ)..t, ω' u) - (∫ u in (0 : ℝ)..t₀, ω₀ u)| < r := by
      have hi_ω' : IntervalIntegrable ω' volume 0 t := by
        have h1 : IntegrableOn (stopPath t ω') (Set.Icc 0 T) volume :=
          hω'_lp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
        have h2 : IntegrableOn (stopPath t ω') (uIcc 0 t) volume := by
          rw [uIcc_of_le (ht₀.trans ht.1)]
          exact h1.mono_set (Icc_subset_Icc_right ht.2.le)
        have h3 : IntervalIntegrable (stopPath t ω') volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht₀.trans ht.1)]
          exact h2.mono_set (by rw [uIcc_of_le (ht₀.trans ht.1)]; exact Ioc_subset_Icc_self)
        exact h3.congr fun u hu ↦ by
          rw [uIoc_of_le (ht₀.trans ht.1)] at hu; exact stopPath_of_le ω' hu.2
      have hi_ω'1 := hi_ω'.mono_set (by
        rw [uIcc_of_le ht₀, uIcc_of_le (ht₀.trans ht.1)]; exact Icc_subset_Icc_right ht.1)
      have hi_ω'2 := hi_ω'.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le (ht₀.trans ht.1)]; exact Icc_subset_Icc_left ht₀)
      have hi_ω0 := hω₀c.intervalIntegrable (μ := volume) 0 t₀
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_ω'1 hi_ω'2,
        add_sub_right_comm, ← intervalIntegral.integral_sub hi_ω'1 hi_ω0]
      have htri := abs_add_le (∫ u in (0 : ℝ)..t₀, (ω' u - ω₀ u)) (∫ u in t₀..t, ω' u)
      have hpart1 : |∫ u in (0 : ℝ)..t₀, (ω' u - ω₀ u)| ≤ t₀ * δ := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t₀) (C := δ)
          (f := fun u ↦ ω' u - ω₀ u) fun u hu ↦ by
            rw [uIoc_of_le ht₀] at hu
            rw [Real.norm_eq_abs, abs_sub_comm]
            have := hpt_bd u ⟨hu.1.le, hu.2.trans ht.1⟩
            rwa [stopPath_of_le ω₀ hu.2] at this
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₀] at h; linarith
      have hpart2 : |∫ u in t₀..t, ω' u| ≤ (t - t₀) * (|ω₀ t₀| + δ) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
          (C := |ω₀ t₀| + δ) (f := ω') fun u hu ↦ by
            rw [uIoc_of_le ht.1] at hu
            rw [Real.norm_eq_abs]
            have hp := hpt_bd u ⟨ht₀.trans hu.1.le, hu.2⟩
            rw [stopPath_of_ge ω₀ hu.1.le, abs_sub_comm] at hp
            have htri' := abs_add_le (ω' u - ω₀ t₀) (ω₀ t₀)
            rw [show ω' u - ω₀ t₀ + ω₀ t₀ = ω' u by ring] at htri'
            linarith
        rw [Real.norm_eq_abs, abs_of_nonneg ht_diff] at h; linarith
      have hdt_le : t - t₀ ≤ δ := by
        have h1 : t - t₀ < δ ^ 2 := by
          nlinarith [Real.sq_sqrt ht_diff, Real.sqrt_nonneg (t - t₀), hsqrt_lt]
        have h2 : δ ^ 2 ≤ δ := by
          simpa using pow_le_pow_of_le_one hδ.le hδ1 (by norm_num : 1 ≤ 2)
        linarith
      have hsum_le : t₀ * δ + (t - t₀) * (|ω₀ t₀| + δ) ≤ Cscale * δ := by
        dsimp [Cscale]
        nlinarith [hdt_le, hδ1, hδ, abs_nonneg (ω₀ t₀)]
      have hCδ : Cscale * δ ≤ r / 2 := by
        have := mul_le_mul_of_nonneg_left hδ_C hCs.le
        have hs : Cscale * (r / (2 * Cscale)) = r / 2 := by field_simp [hCs.ne']
        linarith
      linarith
    exact ⟨htd_lt, hx_lt, hint_lt⟩
  -- Transfer `IsPDViscSubBddL2` / `IsPDViscSuperBddL2` to 2D parabolic viscosity sub/supersolution.
  have hsub_F : IsParaVisc2Subsolution F T (K \ Γ) Uf := by
    intro s hs z _ a₀ p X hjet
    have ht₀ : T - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpos_eps : ∀ ε > 0,
        a₀ - ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 + 2 * ε) ≤ 0 := by
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hjet.2 ε hε)
      obtain ⟨hω₀c, hω₀x, hω₀y⟩ := hwitness (T - s) (z 0) (z 1) ht₀.1
      set ω₀ : ℝ → ℝ := fun u ↦
        if u < T - s then z 0 + 2 * (z 1 / (T - s) - z 0) * (1 - u / (T - s)) else z 0
      obtain ⟨δ, hδ, hdist_ok⟩ := hdist_ri (T - s) ω₀ r ht₀.1.le ht₀.2 hr hω₀c
      have hω₀_bdd : BddAbove (range fun u : Icc 0 (T - s) ↦ |ω₀ u.1|) :=
        pathNorm_bddAbove_of_continuousOn hω₀c.continuousOn
      have hω₀_lp : MemLp (stopPath (T - s) ω₀) 2 (volume.restrict (Set.Icc 0 T)) := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (stopPath_continuous (t := T - s) hω₀c).continuousOn
        exact MemLp.of_bound (stopPath_continuous hω₀c).aestronglyMeasurable B
          (ae_restrict_of_forall_mem measurableSet_Icc hB)
      obtain ⟨hφ_c12, hφ_d⟩ := hri_c12 (U (T - s) (z 1) (z 0)) (T - s) (z 0) (z 1)
        (-a₀ + ε) (p 0) (p 1) (X 0 0 + 2 * ε) (X 0 1) (X 1 1 + 2 * ε)
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦
        U (T - s) (z 1) (z 0) + (-a₀ + ε) * (t - (T - s)) +
          p 0 * (ω t - z 0) + p 1 * ((∫ u in (0 : ℝ)..t, ω u) - z 1) +
          (1 / 2 : ℝ) * (X 0 0 + 2 * ε) * (ω t - z 0) ^ 2 +
          X 0 1 * (ω t - z 0) * ((∫ u in (0 : ℝ)..t, ω u) - z 1) +
          (1 / 2 : ℝ) * (X 1 1 + 2 * ε) * ((∫ u in (0 : ℝ)..t, ω u) - z 1) ^ 2
      have htouch : runIntFun U (T - s) ω₀ = φ (T - s) ω₀ := by
        simp [runIntFun, φ, hω₀x, hω₀y]
      have hge : ∀ t ∈ Ico (T - s) T, ∀ ω',
          BddAbove (range fun u : Icc 0 t ↦ |ω' u.1|) →
          MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) →
          pathDist (T - s) ω₀ t ω' < δ → runIntFun U t ω' ≤ φ t ω' :=
        fun t ht ω' hb hlp hd ↦ by
          obtain ⟨htd, hxd, hyd⟩ := hdist_ok t ht ω' hb hlp hd
          rw [hω₀x] at hxd; rw [hω₀y] at hyd
          have hmem : (T - t, (![ω' t, ∫ u in (0 : ℝ)..t, ω' u] : Fin 2 → ℝ)) ∈
              Metric.ball (s, z) r := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            refine ⟨?_, ?_⟩
            · rw [Real.dist_eq, show T - t - s = -(t - (T - s)) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr ht.1)]; exact htd
            · rw [dist_pi_lt_iff hr]; intro i; fin_cases i
              · simpa [Real.dist_eq] using hxd
              · simpa [Real.dist_eq] using hyd
          have hj := hball hmem
          have hsym : X 1 0 = X 0 1 := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hjet.1 0) 1
          dsimp [Uf, dotProduct, quadForm, Matrix.mulVec, euclSq] at hj
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            hsym, show T - (T - t) = t by ring,
            show T - t - s = -(t - (T - s)) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr ht.1)] at hj
          dsimp [runIntFun, φ]; linarith
      have hres := hU_sub.2 (T - s) ⟨ht₀.1.le, ht₀.2⟩ ω₀ φ hω₀_bdd hω₀_lp hφ_c12 htouch
        ⟨δ, hδ, hge⟩
      obtain ⟨hdt, hdx, hdxx⟩ := hφ_d (T - s) ⟨ht₀.1.le, ht₀.2⟩ ω₀ hω₀c
      rw [hdt, hdx, hdxx] at hres
      simp only [hω₀x, hω₀y, sub_self, mul_zero, add_zero] at hres
      linarith
    have hcont_q : ContinuousAt
        (fun ε : ℝ ↦ a₀ - ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 + 2 * ε)) 0 :=
      (((continuous_const.sub continuous_id).sub continuous_const).sub
        (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.add (continuous_const.mul continuous_id)))))))).continuousAt
    have hlim : Tendsto
        (fun ε : ℝ ↦ a₀ - ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 + 2 * ε))
        (𝓝[>] 0) (𝓝 (a₀ - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0))) := by
      simpa using hcont_q.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 := le_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hpos_eps ε hε)
    dsimp [F]; linarith
  have hsup_F : IsParaVisc2Supersolution F T (K \ Γ) Vf := by
    intro s hs z _ a₀ p X hjet
    have ht₀ : T - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpos_eps : ∀ ε > 0,
        0 ≤ a₀ + ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 - 2 * ε) := by
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hjet.2 ε hε)
      obtain ⟨hω₀c, hω₀x, hω₀y⟩ := hwitness (T - s) (z 0) (z 1) ht₀.1
      set ω₀ : ℝ → ℝ := fun u ↦
        if u < T - s then z 0 + 2 * (z 1 / (T - s) - z 0) * (1 - u / (T - s)) else z 0
      obtain ⟨δ, hδ, hdist_ok⟩ := hdist_ri (T - s) ω₀ r ht₀.1.le ht₀.2 hr hω₀c
      have hω₀_bdd : BddAbove (range fun u : Icc 0 (T - s) ↦ |ω₀ u.1|) :=
        pathNorm_bddAbove_of_continuousOn hω₀c.continuousOn
      have hω₀_lp : MemLp (stopPath (T - s) ω₀) 2 (volume.restrict (Set.Icc 0 T)) := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (stopPath_continuous (t := T - s) hω₀c).continuousOn
        exact MemLp.of_bound (stopPath_continuous hω₀c).aestronglyMeasurable B
          (ae_restrict_of_forall_mem measurableSet_Icc hB)
      obtain ⟨hφ_c12, hφ_d⟩ := hri_c12 (V (T - s) (z 1) (z 0)) (T - s) (z 0) (z 1)
        (-a₀ - ε) (p 0) (p 1) (X 0 0 - 2 * ε) (X 0 1) (X 1 1 - 2 * ε)
      let φ : ℝ → (ℝ → ℝ) → ℝ := fun t ω ↦
        V (T - s) (z 1) (z 0) + (-a₀ - ε) * (t - (T - s)) +
          p 0 * (ω t - z 0) + p 1 * ((∫ u in (0 : ℝ)..t, ω u) - z 1) +
          (1 / 2 : ℝ) * (X 0 0 - 2 * ε) * (ω t - z 0) ^ 2 +
          X 0 1 * (ω t - z 0) * ((∫ u in (0 : ℝ)..t, ω u) - z 1) +
          (1 / 2 : ℝ) * (X 1 1 - 2 * ε) * ((∫ u in (0 : ℝ)..t, ω u) - z 1) ^ 2
      have htouch : runIntFun V (T - s) ω₀ = φ (T - s) ω₀ := by
        simp [runIntFun, φ, hω₀x, hω₀y]
      have hle : ∀ t ∈ Ico (T - s) T, ∀ ω',
          BddAbove (range fun u : Icc 0 t ↦ |ω' u.1|) →
          MemLp (stopPath t ω') 2 (volume.restrict (Set.Icc 0 T)) →
          pathDist (T - s) ω₀ t ω' < δ → φ t ω' ≤ runIntFun V t ω' :=
        fun t ht ω' hb hlp hd ↦ by
          obtain ⟨htd, hxd, hyd⟩ := hdist_ok t ht ω' hb hlp hd
          rw [hω₀x] at hxd; rw [hω₀y] at hyd
          have hmem : (T - t, (![ω' t, ∫ u in (0 : ℝ)..t, ω' u] : Fin 2 → ℝ)) ∈
              Metric.ball (s, z) r := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            refine ⟨?_, ?_⟩
            · rw [Real.dist_eq, show T - t - s = -(t - (T - s)) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr ht.1)]; exact htd
            · rw [dist_pi_lt_iff hr]; intro i; fin_cases i
              · simpa [Real.dist_eq] using hxd
              · simpa [Real.dist_eq] using hyd
          have hj := hball hmem
          have hsym : X 1 0 = X 0 1 := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hjet.1 0) 1
          dsimp [Vf, dotProduct, quadForm, Matrix.mulVec, euclSq] at hj
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            hsym, show T - (T - t) = t by ring,
            show T - t - s = -(t - (T - s)) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr ht.1)] at hj
          dsimp [runIntFun, φ]; linarith
      have hres := hV_sup.2 (T - s) ⟨ht₀.1.le, ht₀.2⟩ ω₀ φ hω₀_bdd hω₀_lp hφ_c12 htouch
        ⟨δ, hδ, hle⟩
      obtain ⟨hdt, hdx, hdxx⟩ := hφ_d (T - s) ⟨ht₀.1.le, ht₀.2⟩ ω₀ hω₀c
      rw [hdt, hdx, hdxx] at hres
      simp only [hω₀x, hω₀y, sub_self, mul_zero, add_zero] at hres
      linarith
    have hcont_q : ContinuousAt
        (fun ε : ℝ ↦ a₀ + ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 - 2 * ε)) 0 :=
      (((continuous_const.add continuous_id).sub continuous_const).sub
        (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id)))))))).continuousAt
    have hlim : Tendsto
        (fun ε : ℝ ↦ a₀ + ε - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0 - 2 * ε))
        (𝓝[>] 0) (𝓝 (a₀ - z 0 * p 1 - H₀ (T - s) (z 1) (z 0) (p 0) (X 0 0))) := by
      simpa using hcont_q.tendsto.mono_left nhdsWithin_le_nhds
    have hge0 := ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hpos_eps ε hε)
    dsimp [F]; linarith
  have hcomp := parabolic_comparison_no_hCI_usc (n := 2) (F := F) (M := M) (ω := ω_m)
    hF_prop
    (by dsimp [F]; fun_prop)
    hω_cont hω_zero
    (fun α t s z₁ z₂ _ X Y hα hpsd ↦ hStruct α t s z₁ z₂ X Y hα hpsd)
    hT hK_comp hopen hM
    (fun s hs z hz ↦ hU_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (z 1) hz.2 (z 0) hz.1)
    (fun s hs z hz ↦ hV_bd (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (z 1) hz.2 (z 0) hz.1)
    (hU_usc.comp (Continuous.prodMk
      (continuous_const.sub (continuous_fst (X := ℝ) (Y := Fin 2 → ℝ)))
      (Continuous.prodMk
        ((continuous_apply 1).comp (continuous_snd (X := ℝ) (Y := Fin 2 → ℝ)))
        ((continuous_apply 0).comp (continuous_snd (X := ℝ) (Y := Fin 2 → ℝ))))))
    (hV_lsc.comp (Continuous.prodMk
      (continuous_const.sub (continuous_fst (X := ℝ) (Y := Fin 2 → ℝ)))
      (Continuous.prodMk
        ((continuous_apply 1).comp (continuous_snd (X := ℝ) (Y := Fin 2 → ℝ)))
        ((continuous_apply 0).comp (continuous_snd (X := ℝ) (Y := Fin 2 → ℝ))))))
    (fun z hz ↦ by rw [sub_zero]; exact h_term (z 1) hz.2 (z 0) hz.1)
    (fun s hs z hz ↦ by
      exact h_bdy (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (z 1) hz.1.2
        (z 0) hz.1.1 hz.2)
    hsub_F hsup_F
  intro t ht y hy x hx
  have := hcomp (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (![x, y] : Fin 2 → ℝ) ⟨hx, hy⟩
  simpa [Uf, Vf] using this

end ViscosityMarkovianAndRunInt

end OptimizationDynamics.PDE.Viscosity.PathDependentHJB
