/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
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
   - **path-dependent verification theorem** (`pd_verification_theorem`);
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

## References

* [bardi1997]
* [flemingrishel1975]
-/

@[expose] public section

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
`V(t, ω) = sup_u (∫_t^τ f(s, X^{t,ω,u}, u_s) ds + V(τ, X^{t,ω,u}))`! -/
@[main_result, cite bardi1997 "Chapter III, Proposition 2.5" (relation := adapted)]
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
`φ(T, ω) ≥ g(ω)`, then **`pdValue S t ω ≤ φ t ω`** everywhere on `[0, T] × Λ_T`! -/
@[main_result, cite flemingrishel1975 "Chapter IV, Theorem 4.1" (relation := adapted)]
theorem pd_verification_theorem {T : ℝ} {U : Type*} [Nonempty U]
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
`pd_comparison_of_exists_max` for unconditional optimality derivations). -/
@[main_result, cite bardi1997 "Chapter III, Proposition 2.8" (relation := adapted)]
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
parabolically shifted difference `u - v - ε (T - t)` attains a global maximum on `[0, T] × Λ_T`. -/
@[main_result, cite bardi1997 "Chapter III, Theorem 3.1" (relation := adapted)]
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
parabolic boundary `({T} × [a, b]) ∪ ([0, T] × {a, b})`. -/
@[main_result, cite bardi1997 "Chapter III, Theorem 3.1" (relation := adapted)]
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

end OptimizationDynamics.PDE.Viscosity.PathDependentHJB
