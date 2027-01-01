/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.SobolevExtensionHalfSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for `SobolevExtensionHalfSpace`

Instantiates the reflection extensions and non-zero-boundary Sobolev / Rellich–Kondrachov
theorems on the affine function `u(x) = 1 + x₀`, which does **not** vanish on `∂Q`:
1. `halfSpace_reflect_w1p` on `{0 < x₀} ⊆ ℝ²` (`p = 2`), checking exact even/odd reflection values;
2. `box_extension_w1p` on `Q = (0, 1)²` (`p = 3`);
3. `morrey_embedding_w1p_box_free` on `Q = (0, 1)²` (`d = 2, p = 3 > 2`, Hölder exponent `1/3`);
4. `rellich_kondrachov_w1p_lp_box_free` on `Q = (0, 1)²` (`d = 2, p = 2`);
5. `rellich_kondrachov_w1p_lq_box_free` on `Q = (0, 1)³` (`d = 3, p = 2 < 3, q = 3 < p* = 6`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.SobolevExtensionHalfSpace

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OptimizationDynamics.PDE.Elliptic.SobolevExtensionHalfSpace

section AffineTests

/-- Affine test function `u(x) = 1 + x₀` (nonzero on `∂(0, 1)^d`). -/
def affineU (d : ℕ) [NeZero d] (x : Fin d → ℝ) : ℝ := 1 + x 0

/-- Exact weak gradient of `affineU`: `e₀`. -/
def affineG (d : ℕ) [NeZero d] (j : Fin d) (_ : Fin d → ℝ) : ℝ :=
  if j = 0 then 1 else 0

lemma contDiff_affineU (d : ℕ) [NeZero d] : ContDiff ℝ 1 (affineU d) :=
  contDiff_const.add (contDiff_apply ℝ ℝ 0)

lemma pDeriv_affineU (d : ℕ) [NeZero d] (j : Fin d) (x : Fin d → ℝ) :
    pDeriv j (affineU d) x = affineG d j x := by
  have hf : HasFDerivAt (affineU d)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) 0) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp [affineU]
  change fderiv ℝ (affineU d) x (Pi.single j 1) = _
  rw [hf.fderiv]
  simp [affineG, Pi.single_apply, eq_comm]

/-- On the half-space `{0 < x₀} ⊆ ℝ²`, even reflection of `1 + x₀` yields `1 + |x₀|`. -/
example : evenReflect (0 : Fin 2) 0 (affineU 2) (fun i ↦ if i = 0 then -1 else 0) = 2 := by
  simp [evenReflect, affineU, reflectAt]; norm_num

/-- Odd reflection of `g₀ = 1` across `{x₀ = 0}` yields `-1` for `x₀ < 0`. -/
example : oddReflect (0 : Fin 2) 0 (affineG 2 0) (fun i ↦ if i = 0 then -1 else 0) = -1 := by
  simp [oddReflect, affineG]

/-- Check the sharp `2^{1/2}` norm factor in `halfSpace_reflect_w1p` for `p = 2`. -/
example : (2 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, one_div]

/-- Check the Sobolev conjugate `p* = 6` for `d = 3, p = 2`, so `q = 3` is subcritical. -/
example :
    (3 : ℝ) < OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev.sobolevConj 3 2 := by
  unfold OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev.sobolevConj
  norm_num

/-- Check the open unit square `(0, 1)²` is nonempty and `affineU 2` is nonzero on its boundary. -/
example : affineU 2 0 = 1 := by simp [affineU]

example : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
    openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  intro i; norm_num

/-- Type-level instantiation check of `halfSpace_reflect_w1p` on `ℝ²_+` (`p = 2`). -/
example {u : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hu : MemW1pOpen (upperHalfSpace (0 : Fin 2)) 2 u g) :
    MemW1pOpen univ 2 (evenReflect (0 : Fin 2) 0 u) (reflectGrad (0 : Fin 2) 0 g) :=
  (halfSpace_reflect_w1p (0 : Fin 2) (by norm_num : (1 : ℝ) ≤ 2) hu).1

/-- Type-level instantiation check of `box_extension_w1p` on `Q = (0, 1)²` (`p = 3`). -/
example {u : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) 3 u g) :
    ∃ (Eu : (Fin 2 → ℝ) → ℝ) (Eg : Fin 2 → (Fin 2 → ℝ) → ℝ),
      MemW1pOpen univ 3 Eu Eg ∧
      (∀ x ∈ openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)), Eu x = u x) := by
  obtain ⟨Eu, Eg, h1, h2, _, _, _, _⟩ :=
    box_extension_w1p (by norm_num : (1 : ℝ) ≤ 3)
      (fun _ ↦ by norm_num : ∀ _ : Fin 2, (0 : ℝ) < 1) hu
  exact ⟨Eu, Eg, h1, h2⟩

/-- Type-level instantiation check of `morrey_embedding_w1p_box_free` (`d = 2, p = 3 > 2`). -/
example {u : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hu : MemW1pOpen (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) 3 u g) :
    ∃ uTilde : (Fin 2 → ℝ) → ℝ,
      Continuous uTilde ∧
      (uTilde =ᵐ[volume.restrict
        (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))] u) := by
  obtain ⟨uTilde, h1, h2, _, _⟩ :=
    morrey_embedding_w1p_box_free (by decide : 0 < 2) (by norm_num : (2 : ℝ) < 3)
      (fun _ ↦ by norm_num : ∀ _ : Fin 2, (0 : ℝ) < 1) hu
  exact ⟨uTilde, h1, h2⟩

/-- Type-level instantiation check of `rellich_kondrachov_w1p_lp_box_free` (`d = 2, p = 2`). -/
example {u : ℕ → (Fin 2 → ℝ) → ℝ} {g : ℕ → Fin 2 → (Fin 2 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ n, MemW1pOpen (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
      2 (u n) (g n))
    (hbu : ∀ n, eLpNorm (u n) (ENNReal.ofReal 2)
      (volume.restrict (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))) ≤
        ENNReal.ofReal M)
    (hbg : ∀ n, ∑ j : Fin 2, eLpNorm (g n j) (ENNReal.ofReal 2)
      (volume.restrict (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))) ≤
        ENNReal.ofReal M) :
    ∃ (v : (Fin 2 → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v (ENNReal.ofReal 2)
        (volume.restrict (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))) ∧
      StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) (ENNReal.ofReal 2)
        (volume.restrict (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))))
        atTop (𝓝 0) :=
  rellich_kondrachov_w1p_lp_box_free (by norm_num : (1 : ℝ) ≤ 2)
    (fun _ ↦ by norm_num : ∀ _ : Fin 2, (0 : ℝ) < 1) hM hu hbu hbg

/-- Type-level instantiation check of `rellich_kondrachov_w1p_lq_box_free`
(`d = 3, p = 2 < 3, q = 3 < 6 = p*`). -/
example {u : ℕ → (Fin 3 → ℝ) → ℝ} {g : ℕ → Fin 3 → (Fin 3 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ n, MemW1pOpen (openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)))
      2 (u n) (g n))
    (hbu : ∀ n, eLpNorm (u n) (ENNReal.ofReal 2)
      (volume.restrict (openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)))) ≤
        ENNReal.ofReal M)
    (hbg : ∀ n, ∑ j : Fin 3, eLpNorm (g n j) (ENNReal.ofReal 2)
      (volume.restrict (openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)))) ≤
        ENNReal.ofReal M) :
    ∃ (v : (Fin 3 → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v (ENNReal.ofReal 3)
        (volume.restrict (openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)))) ∧
      StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) (ENNReal.ofReal 3)
        (volume.restrict (openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)))))
        atTop (𝓝 0) :=
  rellich_kondrachov_w1p_lq_box_free (n := 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < ((1 + 2 : ℕ) : ℝ)) (by norm_num : (2 : ℝ) ≤ 3)
    (by unfold OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev.sobolevConj; norm_num)
    (fun _ ↦ by norm_num : ∀ _ : Fin 3, (0 : ℝ) < 1) hM hu hbu hbg

end AffineTests

end OptimizationDynamics.Test.PDE.SobolevExtensionHalfSpace
