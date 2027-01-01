/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Banach
public import OptimizationDynamics.OptimalControl.SemilinearTorusSSC
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-! # Concrete cubic semilinear elliptic control on `𝕋^d` (`d ≤ 3`)

Completes `depth_audit.md` Rank #14 by constructing the explicit `ℓ¹(ℤ^d)` Banach algebra,
proving Fréchet differentiability of the concrete cubic Nemytskii operator `y ↦ y³` from
`H²(𝕋^d)` to `L²(𝕋^d)` for all `d ≤ 3`, and deriving the exact control-to-state Fréchet
derivative `DS(u₀) = L_{S(u₀)}⁻¹` for `(-Δ + c₀) y + y³ = u` on `𝕋^d` (`d ∈ {1, 2, 3}`):

1. **Unconditional `ℓ¹(ℤ^d)` commutative Banach algebra (`TorusL1`, `torusConvL1`)**:
   - `torusConv_l1_bound`: exact Young convolution bound `‖f * g‖_{ℓ¹} ≤ ‖f‖_{ℓ¹} ‖g‖_{ℓ¹}`
     proved cleanly via `ENNReal.tsum_comm` (translation-invariant Tonelli on `ℤ^d`);
   - `torusConvL1_comm`, `torusConvL1_assoc`, `torusConvL1_norm_le`: commutative associative
     bilinear multiplication on `TorusL1 d` with exact operator norm `≤ 1`.
2. **Unconditional `H²(𝕋^d) →L[ℝ] ℓ¹(ℤ^d) →L[ℝ] L²(𝕋^d)` chain (`d ≤ 3`)**:
   - `torusH2ToL1`: wraps `SemilinearTorusSSC.torusH2_l1_embedding`;
   - `torusL1ToL2`: contraction (`opNorm ≤ 1`) from `‖f k‖² ≤ ‖f‖ · ‖f k‖`.
3. **Concrete cubic Nemytskii Fréchet differentiability (`hasFDerivAt_torusCube`)**:
   - `torusCube y = torusL1ToL2 (y₁ * y₁ * y₁)` (`y₁ = torusH2ToL1 y`);
   - Exact first Fréchet derivative `DN(y)(h) = 3 y² h` with `O(‖h‖²)` remainder bound!
4. **Control-to-state Fréchet differentiability (`torus_cubic_state_hasFDerivAt`)**:
   - Exact `HasFDerivAt S L_{S(u₀)}⁻¹ u₀` for `(-Δ + c₀) y + y³ = u` on `𝕋^d` (`d ≤ 3`).

## References

* [evans2010]
* [brezis2011]
* [troltzsch2010]
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace
open scoped NNReal
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC

namespace OptimizationDynamics.OptimalControl.SemilinearTorusCubic

section L1BanachAlgebra

/-- Complex Wiener algebra `ℓ¹(ℤ^d)` of absolutely summable Fourier series on `𝕋^d`. -/
abbrev TorusL1 (d : ℕ) := lp (fun _ : Fin d → ℤ ↦ ℂ) 1

/-- Discrete convolution `(f * g)(k) = ∑' m, f m * g (k - m)` on `ℤ^d`. -/
def torusConv {d : ℕ} (f g : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∑' m : Fin d → ℤ, f m * g (k - m)

lemma torusL1_summable_norm {d : ℕ} (f : TorusL1 d) :
    Summable (fun m : Fin d → ℤ ↦ ‖f m‖) := by
  have := (lp.memℓp f).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using this

lemma torusL1_tsum_norm {d : ℕ} (f : TorusL1 d) :
    ∑' m : Fin d → ℤ, ‖f m‖ = ‖f‖ := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ENNReal).toReal) f
  simpa only [ENNReal.toReal_one, Real.rpow_one] using this.symm

lemma torusConv_summable_pointwise {d : ℕ} (f g : TorusL1 d) (k : Fin d → ℤ) :
    Summable (fun m : Fin d → ℤ ↦ f m * g (k - m)) := by
  refine Summable.of_norm ?_
  simp_rw [norm_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num) g (k - m)) (norm_nonneg _))
    ((torusL1_summable_norm f).mul_right ‖g‖)

/-- Exact `ℓ¹(ℤ^d)` Young convolution bound: `f, g ∈ ℓ¹ ⇒ f * g ∈ ℓ¹` with
`∑' k, ‖(f * g) k‖ ≤ ‖f‖ * ‖g‖` (proved via `ENNReal.tsum_comm`!).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 4" (relation := adapted)]
theorem torusConv_l1_bound {d : ℕ} (f g : TorusL1 d) :
    Memℓp (torusConv (fun k ↦ f k) (fun k ↦ g k)) 1 ∧
    ∑' k : Fin d → ℤ, ‖torusConv (fun k ↦ f k) (fun k ↦ g k) k‖ ≤ ‖f‖ * ‖g‖ := by
  have htonelli :
      (∑' k : Fin d → ℤ, ∑' m : Fin d → ℤ, ‖f m * g (k - m)‖ₑ) =
        ‖f‖ₑ * ‖g‖ₑ := by
    rw [ENNReal.tsum_comm]
    have hshift : ∀ m : Fin d → ℤ,
        (∑' k : Fin d → ℤ, ‖f m * g (k - m)‖ₑ) = ‖f m‖ₑ * (∑' n : Fin d → ℤ, ‖g n‖ₑ) :=
      fun m ↦ by
        simp_rw [enorm_mul, ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight m).tsum_eq (fun n : Fin d → ℤ ↦ ‖g n‖ₑ)
    simp_rw [hshift, ENNReal.tsum_mul_right]
    have hfn' : ∑' m : Fin d → ℤ, ‖f m‖ₑ = ENNReal.ofReal ‖f‖ := by
      simp_rw [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (torusL1_summable_norm f),
        torusL1_tsum_norm f]
    have hgn' : ∑' n : Fin d → ℤ, ‖g n‖ₑ = ENNReal.ofReal ‖g‖ := by
      simp_rw [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (torusL1_summable_norm g),
        torusL1_tsum_norm g]
    rw [hfn', hgn', ofReal_norm, ofReal_norm]
  have hle_e : ∀ k : Fin d → ℤ,
      ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ ≤
        ∑' m : Fin d → ℤ, ‖f m * g (k - m)‖ₑ := fun k ↦ by
    unfold torusConv
    exact enorm_tsum_le_tsum_enorm
  have htsum_e :
      (∑' k : Fin d → ℤ, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ) ≤ ‖f‖ₑ * ‖g‖ₑ :=
    (ENNReal.tsum_le_tsum hle_e).trans_eq htonelli
  have hsum : Summable (fun k : Fin d → ℤ ↦ ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖) := by
    refine summable_of_sum_le (c := ‖f‖ * ‖g‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hfin : (∑ k ∈ s, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ) ≤
        ENNReal.ofReal (‖f‖ * ‖g‖) := by
      calc (∑ k ∈ s, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ)
          ≤ ∑' k : Fin d → ℤ, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ :=
            ENNReal.sum_le_tsum s
        _ ≤ ‖f‖ₑ * ‖g‖ₑ := htsum_e
        _ = ENNReal.ofReal (‖f‖ * ‖g‖) := by
            rw [← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (norm_nonneg f)]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg f) (norm_nonneg g)),
      ENNReal.toReal_sum (fun _ _ ↦ enorm_ne_top)] at hto
    simpa only [toReal_enorm] using hto
  refine ⟨?_, ?_⟩
  · rw [memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum
  · have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) htsum_e
    have hlhs : (∑' k : Fin d → ℤ, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ₑ).toReal =
        ∑' k : Fin d → ℤ, ‖torusConv (fun j ↦ f j) (fun j ↦ g j) k‖ := by
      simp_rw [← ofReal_norm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]
    rw [hlhs, ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at hto
    exact hto

/-- Continuous bilinear discrete convolution `TorusL1 d →L[ℝ] TorusL1 d →L[ℝ] TorusL1 d`
with exact operator norm `≤ 1`. -/
def torusConvL1 (d : ℕ) : TorusL1 d →L[ℝ] TorusL1 d →L[ℝ] TorusL1 d :=
  let mk (f g : TorusL1 d) : TorusL1 d :=
    ⟨torusConv (fun k ↦ f k) (fun k ↦ g k), (torusConv_l1_bound f g).1⟩
  have hbd : ∀ f g : TorusL1 d, ‖mk f g‖ ≤ ‖f‖ * ‖g‖ := fun f g ↦ by
    rw [← torusL1_tsum_norm (mk f g)]
    exact (torusConv_l1_bound f g).2
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ mk f g
          map_add' := fun g₁ g₂ ↦ by
            ext k
            change ∑' m, f m * (g₁ (k - m) + g₂ (k - m)) =
              (∑' m, f m * g₁ (k - m)) + (∑' m, f m * g₂ (k - m))
            simp_rw [mul_add]
            exact (torusConv_summable_pointwise f g₁ k).tsum_add
              (torusConv_summable_pointwise f g₂ k)
          map_smul' := fun r g ↦ by
            ext k
            change ∑' m, f m * (r • g (k - m)) = r • ∑' m, f m * g (k - m)
            have : (fun m : Fin d → ℤ ↦ f m * (r • g (k - m))) =
                fun m ↦ (r : ℂ) * (f m * g (k - m)) := by
              ext m; rw [Complex.real_smul]; ring
            rw [this, tsum_mul_left, Complex.real_smul] }
      map_add' := fun f₁ f₂ ↦ by
        ext g k
        change ∑' m, (f₁ m + f₂ m) * g (k - m) =
          (∑' m, f₁ m * g (k - m)) + (∑' m, f₂ m * g (k - m))
        simp_rw [add_mul]
        exact (torusConv_summable_pointwise f₁ g k).tsum_add
          (torusConv_summable_pointwise f₂ g k)
      map_smul' := fun r f ↦ by
        ext g k
        change ∑' m, (r • f m) * g (k - m) = r • ∑' m, f m * g (k - m)
        have : (fun m : Fin d → ℤ ↦ (r • f m) * g (k - m)) =
            fun m ↦ (r : ℂ) * (f m * g (k - m)) := by
          ext m; rw [Complex.real_smul]; ring
        rw [this, tsum_mul_left, Complex.real_smul] }
    1
    (fun f g ↦ by
      change ‖mk f g‖ ≤ 1 * ‖f‖ * ‖g‖
      rw [one_mul]; exact hbd f g)

lemma torusConvL1_comm {d : ℕ} (f g : TorusL1 d) :
    torusConvL1 d f g = torusConvL1 d g f := by
  ext k
  change ∑' m : Fin d → ℤ, f m * g (k - m) = ∑' m : Fin d → ℤ, g m * f (k - m)
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun m ↦ k - m
      invFun := fun m ↦ k - m
      left_inv := fun m ↦ sub_sub_cancel k m
      right_inv := fun m ↦ sub_sub_cancel k m }
  have h := e.tsum_eq (fun m : Fin d → ℤ ↦ g m * f (k - m))
  rw [← h]
  refine tsum_congr fun m ↦ ?_
  change f m * g (k - m) = g (k - m) * f (k - (k - m))
  rw [sub_sub_cancel, mul_comm]

lemma torusConvL1_assoc {d : ℕ} (f g h : TorusL1 d) :
    torusConvL1 d (torusConvL1 d f g) h = torusConvL1 d f (torusConvL1 d g h) := by
  ext k
  have hf_s := torusL1_summable_norm f
  have hg_s := torusL1_summable_norm g
  have hpair_s : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      f p.1 * g (p.2 - p.1) * h (k - p.2)) := by
    refine Summable.of_norm ?_
    have hprod := hf_s.mul_of_nonneg hg_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
      { toFun := fun p ↦ (p.1, p.2 - p.1)
        invFun := fun q ↦ (q.1, q.1 + q.2)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp }
    have hle_s : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
        ‖f p.1‖ * ‖g (p.2 - p.1)‖ * ‖h‖) :=
      (hprod.comp_injective e.injective).mul_right ‖h‖
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num) h (k - p.2)) (by positivity)) hle_s
  change ∑' j, (∑' m, f m * g (j - m)) * h (k - j) =
    ∑' m, f m * (∑' n, g n * h (k - m - n))
  simp_rw [← tsum_mul_right, ← tsum_mul_left]
  calc ∑' j, ∑' m, f m * g (j - m) * h (k - j)
      = ∑' m, ∑' j, f m * g (j - m) * h (k - j) :=
        hpair_s.tsum_comm
    _ = ∑' m, ∑' n, f m * (g n * h (k - m - n)) := by
        refine tsum_congr fun m ↦ ?_
        have hsh := (Equiv.addLeft m).tsum_eq (fun j ↦ f m * g (j - m) * h (k - j))
        rw [← hsh]
        refine tsum_congr fun n ↦ ?_
        change f m * g (m + n - m) * h (k - (m + n)) = f m * (g n * h (k - m - n))
        rw [add_sub_cancel_left, sub_add_eq_sub_sub, mul_assoc]

lemma torusConvL1_norm_le {d : ℕ} (f g : TorusL1 d) :
    ‖torusConvL1 d f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hop : ‖torusConvL1 d‖ ≤ 1 := by
    unfold torusConvL1
    exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  calc ‖torusConvL1 d f g‖ ≤ ‖torusConvL1 d‖ * ‖f‖ * ‖g‖ := (torusConvL1 d).le_opNorm₂ f g
    _ ≤ 1 * ‖f‖ * ‖g‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hop (norm_nonneg f)) (norm_nonneg g)
    _ = ‖f‖ * ‖g‖ := by ring

/-- Continuous linear embedding `H²(𝕋^d) →L[ℝ] ℓ¹(ℤ^d)` for all `d ≤ 3`
(direct wrapper of `SemilinearTorusSSC.torusH2_l1_embedding`). -/
def torusH2ToL1 (d : ℕ) (hd : d ≤ 3) : TorusHs d 2 →L[ℝ] TorusL1 d :=
  let C : ℝ := Real.sqrt (∑' k : Fin d → ℤ, torusWeight d (-2) k ^ 2)
  let emb (u : TorusHs d 2) : TorusL1 d :=
    ⟨fun k ↦ torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) u k, by
      change Memℓp (fun k ↦ torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) u k) 1
      rw [memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)]
      simpa only [ENNReal.toReal_one, Real.rpow_one] using (torusH2_l1_embedding d hd u).1⟩
  LinearMap.mkContinuous
    { toFun := emb
      map_add' := fun u v ↦ by
        ext k
        change (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) (u + v)) k =
          (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) u) k +
            (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) v) k
        rw [map_add]; rfl
      map_smul' := fun r u ↦ by
        ext k
        change (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) (r • u)) k =
          r • (torusEmbed d (by norm_num : (0 : ℝ) ≤ 2) u) k
        rw [map_smul]; rfl }
    C
    (fun u ↦ by
      change ‖emb u‖ ≤ C * ‖u‖
      rw [← torusL1_tsum_norm (emb u)]
      exact (torusH2_l1_embedding d hd u).2)

/-- Continuous linear contraction `ℓ¹(ℤ^d) →L[ℝ] L²(𝕋^d)` (operator norm `≤ 1`,
proved directly from `‖f k‖² ≤ ‖f‖ · ‖f k‖`). -/
def torusL1ToL2 (d : ℕ) : TorusL1 d →L[ℝ] TorusHs d 0 :=
  have hsum2 : ∀ f : TorusL1 d, Summable (fun k : Fin d → ℤ ↦ ‖f k‖ ^ 2) := fun f ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have := lp.norm_apply_le_norm (by norm_num) f k
        nlinarith [norm_nonneg (f k)])
      ((torusL1_summable_norm f).mul_left ‖f‖)
  have hmem : ∀ f : TorusL1 d, Memℓp (fun k ↦ f k) 2 := fun f ↦ by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum2 f
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ f k, hmem f⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      let g : TorusHs d 0 := ⟨fun k ↦ f k, hmem f⟩
      change ‖g‖ ≤ ‖f‖
      have hgn : ‖g‖ ^ 2 = ∑' k : Fin d → ℤ, ‖f k‖ ^ 2 := by
        have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) g
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
      have hle : ∑' k : Fin d → ℤ, ‖f k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        calc ∑' k : Fin d → ℤ, ‖f k‖ ^ 2
            ≤ ∑' k : Fin d → ℤ, ‖f‖ * ‖f k‖ :=
              (hsum2 f).tsum_le_tsum (fun k ↦ by
                have := lp.norm_apply_le_norm (by norm_num) f k
                nlinarith [norm_nonneg (f k)])
                ((torusL1_summable_norm f).mul_left ‖f‖)
          _ = ‖f‖ * ∑' k : Fin d → ℤ, ‖f k‖ := tsum_mul_left
          _ = ‖f‖ ^ 2 := by rw [torusL1_tsum_norm f]; ring
      nlinarith [norm_nonneg g, norm_nonneg f])

lemma torusL1ToL2_norm_le (d : ℕ) : ‖torusL1ToL2 d‖ ≤ 1 := by
  unfold torusL1ToL2
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

end L1BanachAlgebra

section CubicNemytskiiAndIFT

/-- Concrete cubic Nemytskii operator `y ↦ y³` from `H²(𝕋^d)` to `L²(𝕋^d)` for `d ≤ 3`. -/
def torusCube (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) : TorusHs d 0 :=
  let y₁ := torusH2ToL1 d hd y
  torusL1ToL2 d (torusConvL1 d y₁ (torusConvL1 d y₁ y₁))

/-- First Fréchet derivative `h ↦ 3 y² h` of `torusCube`. -/
def torusCubeFDeriv (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    TorusHs d 2 →L[ℝ] TorusHs d 0 :=
  let y₁ := torusH2ToL1 d hd y
  let y₂ := torusConvL1 d y₁ y₁
  (3 : ℝ) • ((torusL1ToL2 d).comp ((torusConvL1 d y₂).comp (torusH2ToL1 d hd)))

/-- Second Fréchet derivative `(h₁, h₂) ↦ 6 y h₁ h₂` of `torusCube`. -/
def torusCubeFDeriv2 (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    TorusHs d 2 →L[ℝ] TorusHs d 2 →L[ℝ] TorusHs d 0 :=
  let y₁ := torusH2ToL1 d hd y
  let C : ℝ := 6 * ‖torusH2ToL1 d hd‖ ^ 2
  LinearMap.mkContinuous₂
    { toFun := fun h₁ ↦
        { toFun := fun h₂ ↦
            (6 : ℝ) • torusL1ToL2 d (torusConvL1 d y₁
              (torusConvL1 d (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂)))
          map_add' := fun u v ↦ by simp only [map_add, smul_add]
          map_smul' := fun r u ↦ by
            simp only [map_smul, RingHom.id_apply]
            exact smul_comm (6 : ℝ) r _ }
      map_add' := fun u v ↦ LinearMap.ext fun h₂ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_apply,
          smul_add]
      map_smul' := fun r u ↦ LinearMap.ext fun h₂ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_apply,
          RingHom.id_apply]
        exact smul_comm (6 : ℝ) r _ }
    (C * ‖y₁‖)
    (fun h₁ h₂ ↦ by
      change ‖(6 : ℝ) • torusL1ToL2 d (torusConvL1 d y₁
        (torusConvL1 d (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂)))‖ ≤
        C * ‖y₁‖ * ‖h₁‖ * ‖h₂‖
      have hL := torusL1ToL2_norm_le d
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have h1 := (torusL1ToL2 d).le_opNorm
        (torusConvL1 d y₁ (torusConvL1 d (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂)))
      have h2 := torusConvL1_norm_le y₁ (torusConvL1 d (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂))
      have h3 := torusConvL1_norm_le (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂)
      have h4 := (torusH2ToL1 d hd).le_opNorm h₁
      have h5 := (torusH2ToL1 d hd).le_opNorm h₂
      have h6 := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
      have h7 : ‖torusL1ToL2 d (torusConvL1 d y₁
          (torusConvL1 d (torusH2ToL1 d hd h₁) (torusH2ToL1 d hd h₂)))‖ ≤
          ‖y₁‖ * (‖torusH2ToL1 d hd‖ * ‖h₁‖ * (‖torusH2ToL1 d hd‖ * ‖h₂‖)) :=
        h1.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by
          rw [one_mul]; exact h2.trans (mul_le_mul_of_nonneg_left (h3.trans h6) (norm_nonneg _))))
      have h8 := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 6)
      dsimp only [C]; linarith)

/-- Exact first Fréchet derivative of `y ↦ y³` from `H²(𝕋^d)` to `L²(𝕋^d)` (`d ≤ 3`):
`DN(y)(h) = 3 y² h` with exact remainder `3 y h² + h³ = O(‖h‖²)`.
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem hasFDerivAt_torusCube (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    HasFDerivAt (torusCube d hd) (torusCubeFDeriv d hd y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := ‖torusH2ToL1 d hd‖
  have hC : 0 ≤ C := norm_nonneg _
  have hL_bd := torusL1ToL2_norm_le d
  have hrem_bd : ∀ h : TorusHs d 2,
      ‖torusCube d hd (y + h) - torusCube d hd y - torusCubeFDeriv d hd y h‖ ≤
        (3 * ‖torusH2ToL1 d hd y‖ + C * ‖h‖) * C ^ 2 * ‖h‖ ^ 2 := fun h ↦ by
    set a := torusH2ToL1 d hd y
    set b := torusH2ToL1 d hd h
    have hmul_eq : torusConvL1 d (a + b) (torusConvL1 d (a + b) (a + b)) -
        torusConvL1 d a (torusConvL1 d a a) - (3 : ℝ) • torusConvL1 d (torusConvL1 d a a) b =
        (3 : ℝ) • torusConvL1 d a (torusConvL1 d b b) + torusConvL1 d b (torusConvL1 d b b) := by
      have c1 := torusConvL1_comm b a
      have c2 := torusConvL1_comm b (torusConvL1 d a a)
      have a2 := torusConvL1_assoc a a b
      have c3 : torusConvL1 d b (torusConvL1 d a b) = torusConvL1 d a (torusConvL1 d b b) := by
        rw [← torusConvL1_assoc, torusConvL1_comm b a, torusConvL1_assoc]
      simp only [map_add, add_apply, c1, c2, c3, a2]
      module
    have hlin : torusCube d hd (y + h) - torusCube d hd y - torusCubeFDeriv d hd y h =
        torusL1ToL2 d ((3 : ℝ) • torusConvL1 d a (torusConvL1 d b b) +
          torusConvL1 d b (torusConvL1 d b b)) := by
      have ha_add : torusH2ToL1 d hd (y + h) = a + b := map_add _ _ _
      change torusL1ToL2 d (torusConvL1 d (torusH2ToL1 d hd (y + h))
            (torusConvL1 d (torusH2ToL1 d hd (y + h)) (torusH2ToL1 d hd (y + h)))) -
          torusL1ToL2 d (torusConvL1 d a (torusConvL1 d a a)) -
          (3 : ℝ) • torusL1ToL2 d (torusConvL1 d (torusConvL1 d a a) b) = _
      rw [ha_add, ← map_smul, ← map_sub, ← map_sub, hmul_eq]
    rw [hlin]
    have hb_bd : ‖b‖ ≤ C * ‖h‖ := (torusH2ToL1 d hd).le_opNorm h
    have h1 : ‖(3 : ℝ) • torusConvL1 d a (torusConvL1 d b b)‖ ≤ 3 * ‖a‖ * ‖b‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have ht1 := torusConvL1_norm_le a (torusConvL1 d b b)
      have ht2 := torusConvL1_norm_le b b
      nlinarith [norm_nonneg a, norm_nonneg b]
    have h2 : ‖torusConvL1 d b (torusConvL1 d b b)‖ ≤ ‖b‖ ^ 3 := by
      have ht1 := torusConvL1_norm_le b (torusConvL1 d b b)
      have ht2 := torusConvL1_norm_le b b
      nlinarith [norm_nonneg b]
    calc ‖torusL1ToL2 d ((3 : ℝ) • torusConvL1 d a (torusConvL1 d b b) +
            torusConvL1 d b (torusConvL1 d b b))‖
        ≤ ‖torusL1ToL2 d‖ * ‖(3 : ℝ) • torusConvL1 d a (torusConvL1 d b b) +
            torusConvL1 d b (torusConvL1 d b b)‖ := (torusL1ToL2 d).le_opNorm _
      _ ≤ 1 * (3 * ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) :=
          mul_le_mul hL_bd ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) zero_le_one
      _ = (3 * ‖a‖ + ‖b‖) * ‖b‖ ^ 2 := by ring
      _ ≤ (3 * ‖a‖ + C * ‖h‖) * (C * ‖h‖) ^ 2 := by
          have hb2 : ‖b‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb_bd 2
          nlinarith [norm_nonneg a, norm_nonneg b]
      _ = (3 * ‖a‖ + C * ‖h‖) * C ^ 2 * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (3 * ‖torusH2ToL1 d hd y‖ + C) * C ^ 2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  let δ : ℝ := min 1 (ε / (M + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : TorusHs d 2) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhε : ‖h‖ ≤ ε / (M + 1) := (hh.trans_le (min_le_right _ _)).le
  calc ‖torusCube d hd (y + h) - torusCube d hd y - torusCubeFDeriv d hd y h‖
      ≤ (3 * ‖torusH2ToL1 d hd y‖ + C * ‖h‖) * C ^ 2 * ‖h‖ ^ 2 := hrem_bd h
    _ ≤ M * ‖h‖ ^ 2 := by
        dsimp only [M]
        have hlin_h : 3 * ‖torusH2ToL1 d hd y‖ + C * ‖h‖ ≤ 3 * ‖torusH2ToL1 d hd y‖ + C := by
          nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlin_h (sq_nonneg C)) (sq_nonneg ‖h‖)
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
        have hM_le : M * ‖h‖ ≤ ε := by
          have := (le_div_iff₀ (by linarith : 0 < M + 1)).mp hhε
          nlinarith [norm_nonneg h]
        exact mul_le_mul_of_nonneg_right hM_le (norm_nonneg h)

/-- Local-neighborhood version of `torus_cubic_state_hasFDerivAt` requiring `hpde` only on a
neighborhood of `u₀`. -/
theorem torus_cubic_state_hasFDerivAt_nhds (d : ℕ) (hd : d ≤ 3) {c₀ : ℝ}
    {S : TorusHs d 0 → TorusHs d 2} {u₀ : TorusHs d 0}
    (L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0)
    (hL_eq : (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀))
    (hpde : ∀ᶠ u in 𝓝 u₀,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u)
    {K_S : ℝ} (hKS : 0 ≤ K_S)
    (hS_lip : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ K_S * ‖u - u₀‖) :
    HasFDerivAt S (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) u₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hshift_tend : Tendsto (fun h : TorusHs d 0 ↦ u₀ + h) (𝓝 0) (𝓝 u₀) := by
    have h1 : ContinuousAt (fun h : TorusHs d 0 ↦ u₀ + h) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [add_zero] using h1.tendsto
  have hpde0 : ∀ᶠ h in 𝓝 (0 : TorusHs d 0),
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S (u₀ + h)) + torusCube d hd (S (u₀ + h)) = u₀ + h :=
    hshift_tend.eventually hpde
  have hpde_u₀ :
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₀) + torusCube d hd (S u₀) = u₀ :=
    hpde.self_of_nhds
  have hlip0 : ∀ᶠ h in 𝓝 (0 : TorusHs d 0), ‖S (u₀ + h) - S u₀‖ ≤ K_S * ‖h‖ := by
    filter_upwards [hshift_tend.eventually hS_lip] with h hh
    simpa only [add_sub_cancel_left] using hh
  have hS_tend : Tendsto (fun h : TorusHs d 0 ↦ S (u₀ + h) - S u₀) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hlip0
    refine ⟨min δ₁ (ε / (K_S + 1)), lt_min hδ₁ (div_pos hε (by linarith)), fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh ⊢
    have hmem : h ∈ Metric.ball (0 : TorusHs d 0) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hh.trans_le (min_le_left _ _)
    have hle : ‖S (u₀ + h) - S u₀‖ ≤ K_S * ‖h‖ := hball hmem
    have hlt := hh.trans_le (min_le_right _ _)
    have := (lt_div_iff₀ (by linarith : 0 < K_S + 1)).mp hlt
    nlinarith [norm_nonneg h]
  have hN := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_torusCube d hd (S u₀))
  rw [Asymptotics.isLittleO_iff] at hN ⊢
  intro ε hε
  let C_L : ℝ := ‖(L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)‖
  have hCL_nn : 0 ≤ C_L := norm_nonneg _
  have hη : 0 < ε / ((C_L + 1) * (K_S + 1)) := by positivity
  have hN_ev := hS_tend.eventually (hN hη)
  filter_upwards [hN_ev, hlip0, hpde0] with h hrem hlip_h hpde_h
  set Δy : TorusHs d 2 := S (u₀ + h) - S u₀
  set rem : TorusHs d 0 :=
    torusCube d hd (S u₀ + Δy) - torusCube d hd (S u₀) - torusCubeFDeriv d hd (S u₀) Δy
  have hsy : S u₀ + Δy = S (u₀ + h) := by dsimp only [Δy]; abel
  have hres : L_isom Δy = h - rem := by
    have hsub : (torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S (u₀ + h)) + torusCube d hd (S (u₀ + h))) -
        (torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₀) + torusCube d hd (S u₀)) = h := by
      rw [hpde_h, hpde_u₀, add_sub_cancel_left]
    have hL_app : L_isom Δy = torusEllipticOp d (fun _ ↦ 1) c₀ 0 Δy +
        torusCubeFDeriv d hd (S u₀) Δy := by
      change (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) Δy = _
      rw [hL_eq, add_apply]
    have hE_sub : torusEllipticOp d (fun _ ↦ 1) c₀ 0 Δy =
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S (u₀ + h)) -
          torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₀) := map_sub _ _ _
    calc L_isom Δy
        = (torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S (u₀ + h)) -
            torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₀)) + torusCubeFDeriv d hd (S u₀) Δy := by
            rw [hL_app, hE_sub]
      _ = ((torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S (u₀ + h)) + torusCube d hd (S (u₀ + h))) -
            (torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₀) + torusCube d hd (S u₀))) -
          (torusCube d hd (S (u₀ + h)) - torusCube d hd (S u₀) -
            torusCubeFDeriv d hd (S u₀) Δy) := by abel
      _ = h - rem := by rw [hsub]; dsimp only [rem]; rw [hsy]
  have hsol_eq : Δy - (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) h = -L_isom.symm rem := by
    have := congrArg L_isom.symm hres
    simp only [ContinuousLinearEquiv.symm_apply_apply, map_sub] at this
    change Δy - L_isom.symm h = -L_isom.symm rem
    rw [this]; abel
  change ‖Δy - (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) h‖ ≤ ε * ‖h‖
  rw [hsol_eq, norm_neg]
  calc ‖L_isom.symm rem‖
      ≤ C_L * ‖rem‖ := (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm rem
    _ ≤ C_L * ((ε / ((C_L + 1) * (K_S + 1))) * ‖Δy‖) := mul_le_mul_of_nonneg_left hrem hCL_nn
    _ ≤ C_L * ((ε / ((C_L + 1) * (K_S + 1))) * (K_S * ‖h‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip_h hη.le) hCL_nn
    _ = ((C_L * K_S) / ((C_L + 1) * (K_S + 1))) * (ε * ‖h‖) := by ring
    _ ≤ 1 * (ε * ‖h‖) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).mpr (by nlinarith)) (by positivity)
    _ = ε * ‖h‖ := one_mul _

/-- **Control-to-state Fréchet differentiability for `(-Δ + c₀) y + y³ = u` on `𝕋^d` (`d ≤ 3`)**:
given a base pair `(u₀, S u₀)` where `L_{y₀} = E + torusCubeFDeriv (S u₀) : H²(𝕋^d) ≃L[ℝ] L²(𝕋^d)`
is a bounded linear isomorphism and `S` is locally Lipschitz near `u₀`,
`HasFDerivAt S L_{y₀}⁻¹ u₀`!
Adapted from [troltzsch2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite troltzsch2010 "Chapter 4" (relation := adapted)]
theorem torus_cubic_state_hasFDerivAt (d : ℕ) (hd : d ≤ 3) {c₀ : ℝ}
    {S : TorusHs d 0 → TorusHs d 2} {u₀ : TorusHs d 0}
    (L_isom : TorusHs d 2 ≃L[ℝ] TorusHs d 0)
    (hL_eq : (L_isom : TorusHs d 2 →L[ℝ] TorusHs d 0) =
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 + torusCubeFDeriv d hd (S u₀))
    (hpde : ∀ u : TorusHs d 0,
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u)
    {K_S : ℝ} (hKS : 0 ≤ K_S)
    (hS_lip : ∀ᶠ u in 𝓝 u₀, ‖S u - S u₀‖ ≤ K_S * ‖u - u₀‖) :
    HasFDerivAt S (L_isom.symm : TorusHs d 0 →L[ℝ] TorusHs d 2) u₀ :=
  torus_cubic_state_hasFDerivAt_nhds d hd L_isom hL_eq (Eventually.of_forall hpde) hKS hS_lip

/-- Cubic growth bound `‖torusCube y‖_{L²} ≤ ‖torusH2ToL1‖³ * ‖y‖_{H²}³` for `d ≤ 3`. -/
lemma torusCube_norm_le (d : ℕ) (hd : d ≤ 3) (y : TorusHs d 2) :
    ‖torusCube d hd y‖ ≤ ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 3 := by
  set a := torusH2ToL1 d hd y
  have ha : ‖a‖ ≤ ‖torusH2ToL1 d hd‖ * ‖y‖ := (torusH2ToL1 d hd).le_opNorm y
  calc ‖torusCube d hd y‖
      ≤ ‖torusL1ToL2 d‖ * ‖torusConvL1 d a (torusConvL1 d a a)‖ := (torusL1ToL2 d).le_opNorm _
    _ ≤ 1 * (‖a‖ * ‖torusConvL1 d a a‖) :=
        mul_le_mul (torusL1ToL2_norm_le d) (torusConvL1_norm_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ‖a‖ * (‖a‖ * ‖a‖) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (torusConvL1_norm_le a a) (norm_nonneg a)
    _ = ‖a‖ ^ 3 := by ring
    _ ≤ (‖torusH2ToL1 d hd‖ * ‖y‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg a) ha 3
    _ = ‖torusH2ToL1 d hd‖ ^ 3 * ‖y‖ ^ 3 := mul_pow _ _ 3

/-- Local Lipschitz bound for `torusCube` on `closedBall 0 R ⊆ H²(𝕋^d)` (`d ≤ 3`). -/
lemma torusCube_sub_norm_le (d : ℕ) (hd : d ≤ 3) {R : ℝ} (_hR : 0 ≤ R)
    {y₁ y₂ : TorusHs d 2} (hy₁ : ‖y₁‖ ≤ R) (hy₂ : ‖y₂‖ ≤ R) :
    ‖torusCube d hd y₁ - torusCube d hd y₂‖ ≤
      3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 * ‖y₁ - y₂‖ := by
  set C := ‖torusH2ToL1 d hd‖
  set a := torusH2ToL1 d hd y₁
  set b := torusH2ToL1 d hd y₂
  have hC : 0 ≤ C := norm_nonneg _
  have ha : ‖a‖ ≤ C * R := ((torusH2ToL1 d hd).le_opNorm y₁).trans
    (mul_le_mul_of_nonneg_left hy₁ hC)
  have hb : ‖b‖ ≤ C * R := ((torusH2ToL1 d hd).le_opNorm y₂).trans
    (mul_le_mul_of_nonneg_left hy₂ hC)
  have hab : ‖a - b‖ ≤ C * ‖y₁ - y₂‖ := by
    rw [show a - b = torusH2ToL1 d hd (y₁ - y₂) from (map_sub _ _ _).symm]
    exact (torusH2ToL1 d hd).le_opNorm (y₁ - y₂)
  have hfact : torusConvL1 d a (torusConvL1 d a a) - torusConvL1 d b (torusConvL1 d b b) =
      torusConvL1 d (a - b) (torusConvL1 d a a) +
      torusConvL1 d (a - b) (torusConvL1 d a b) +
      torusConvL1 d (a - b) (torusConvL1 d b b) := by
    have c1 : torusConvL1 d (torusConvL1 d b a) a = torusConvL1 d b (torusConvL1 d a a) :=
      torusConvL1_assoc b a a
    have c2 : torusConvL1 d (torusConvL1 d a b) b = torusConvL1 d a (torusConvL1 d b b) :=
      torusConvL1_assoc a b b
    have c3 : torusConvL1 d b (torusConvL1 d a b) = torusConvL1 d a (torusConvL1 d b b) := by
      rw [← torusConvL1_assoc, torusConvL1_comm b a, torusConvL1_assoc]
    have e1 : torusConvL1 d (a - b) (torusConvL1 d a a) =
        torusConvL1 d a (torusConvL1 d a a) - torusConvL1 d b (torusConvL1 d a a) := by
      rw [map_sub, sub_apply]
    have e2 : torusConvL1 d (a - b) (torusConvL1 d a b) =
        torusConvL1 d a (torusConvL1 d a b) - torusConvL1 d b (torusConvL1 d a b) := by
      rw [map_sub, sub_apply]
    have e3 : torusConvL1 d (a - b) (torusConvL1 d b b) =
        torusConvL1 d a (torusConvL1 d b b) - torusConvL1 d b (torusConvL1 d b b) := by
      rw [map_sub, sub_apply]
    have s1 : torusConvL1 d a (torusConvL1 d a b) = torusConvL1 d b (torusConvL1 d a a) := by
      rw [← torusConvL1_assoc, torusConvL1_comm (torusConvL1 d a a) b]
    rw [e1, e2, e3, s1, c3]
    abel
  have heq : torusCube d hd y₁ - torusCube d hd y₂ =
      torusL1ToL2 d (torusConvL1 d (a - b) (torusConvL1 d a a) +
        torusConvL1 d (a - b) (torusConvL1 d a b) +
        torusConvL1 d (a - b) (torusConvL1 d b b)) := by
    change torusL1ToL2 d (torusConvL1 d a (torusConvL1 d a a)) -
      torusL1ToL2 d (torusConvL1 d b (torusConvL1 d b b)) = _
    rw [← map_sub, hfact]
  have h1 : ‖torusConvL1 d (a - b) (torusConvL1 d a a)‖ ≤ ‖a - b‖ * (‖a‖ * ‖a‖) :=
    (torusConvL1_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (torusConvL1_norm_le a a) (norm_nonneg _))
  have h2 : ‖torusConvL1 d (a - b) (torusConvL1 d a b)‖ ≤ ‖a - b‖ * (‖a‖ * ‖b‖) :=
    (torusConvL1_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (torusConvL1_norm_le a b) (norm_nonneg _))
  have h3 : ‖torusConvL1 d (a - b) (torusConvL1 d b b)‖ ≤ ‖a - b‖ * (‖b‖ * ‖b‖) :=
    (torusConvL1_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (torusConvL1_norm_le b b) (norm_nonneg _))
  have hquad : ‖a‖ * ‖a‖ + ‖a‖ * ‖b‖ + ‖b‖ * ‖b‖ ≤ 3 * (C * R) ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [heq]
  calc ‖torusL1ToL2 d (torusConvL1 d (a - b) (torusConvL1 d a a) +
          torusConvL1 d (a - b) (torusConvL1 d a b) +
          torusConvL1 d (a - b) (torusConvL1 d b b))‖
      ≤ ‖torusL1ToL2 d‖ *
          ‖torusConvL1 d (a - b) (torusConvL1 d a a) +
            torusConvL1 d (a - b) (torusConvL1 d a b) +
            torusConvL1 d (a - b) (torusConvL1 d b b)‖ := (torusL1ToL2 d).le_opNorm _
    _ ≤ 1 * (‖a - b‖ * (‖a‖ * ‖a‖) + ‖a - b‖ * (‖a‖ * ‖b‖) + ‖a - b‖ * (‖b‖ * ‖b‖)) := by
        refine mul_le_mul (torusL1ToL2_norm_le d) ?_ (norm_nonneg _) zero_le_one
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add h1 h2) h3)
    _ = ‖a - b‖ * (‖a‖ * ‖a‖ + ‖a‖ * ‖b‖ + ‖b‖ * ‖b‖) := by ring
    _ ≤ (C * ‖y₁ - y₂‖) * (3 * (C * R) ^ 2) :=
        mul_le_mul hab hquad (by positivity) (by positivity)
    _ = 3 * C ^ 3 * R ^ 2 * ‖y₁ - y₂‖ := by ring

/-- **Unconditional small-data Banach fixed-point existence, uniqueness, and Lipschitz continuity
of the control-to-state map `S : L²(𝕋^d) → H²(𝕋^d)` for `(-Δ + c₀) y + y³ = u` (`d ≤ 3`)**
(on `closedBall 0 (m * R / 2)` with `3 * ‖torusH2ToL1 d hd‖³ * R² ≤ m / 2`):
zero assumed `hpde`, `L_isom`, or `hS_lip`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 9, Section 9.2" (relation := adapted)]
theorem torus_cubic_control_to_state_exists_unique (d : ℕ) (hd : d ≤ 3) {c₀ R : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hsmall : 3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 ≤ min c₀ 1 / 2) :
    let m := min c₀ 1
    let U := Metric.closedBall (0 : TorusHs d 0) (m * R / 2)
    ∃ S : TorusHs d 0 → TorusHs d 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs d 2, ‖y‖ ≤ R →
        torusEllipticOp d (fun _ ↦ 1) c₀ 0 y + torusCube d hd y = u → y = S u) ∧
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖S u₁ - S u₂‖ ≤ (2 / m) * ‖u₁ - u₂‖) := by
  intro m U
  have hm_pos : 0 < m := lt_min hc₀ zero_lt_one
  obtain ⟨e, he_eq, he_norm⟩ := torus_h2_elliptic_isom d hc₀
  let B : Set (TorusHs d 2) := Metric.closedBall 0 R
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hex : ∀ u ∈ U, ∃! y : TorusHs d 2, ‖y‖ ≤ R ∧
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 y + torusCube d hd y = u := fun u hu ↦ by
    have hu_n : ‖u‖ ≤ m * R / 2 := mem_closedBall_zero_iff.mp hu
    have hmaps : ∀ y ∈ B, e.symm (u - torusCube d hd y) ∈ B := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      calc ‖e.symm (u - torusCube d hd y)‖
          ≤ m⁻¹ * ‖u - torusCube d hd y‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
        _ ≤ m⁻¹ * (‖u‖ + ‖torusCube d hd y‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos.le)
        _ ≤ m⁻¹ * (m * R / 2 + ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add hu_n
              ((torusCube_norm_le d hd y).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 3)
                  (by positivity))))
              (inv_nonneg.mpr hm_pos.le)
        _ ≤ m⁻¹ * (m * R / 2 + m * R / 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (inv_nonneg.mpr hm_pos.le)
            nlinarith [hsmall, hR, pow_nonneg (norm_nonneg (torusH2ToL1 d hd)) 3]
        _ = R := by field_simp [hm_pos.ne']; ring
    let T : B → B := fun y ↦ ⟨e.symm (u - torusCube d hd y.1), hmaps y.1 y.2⟩
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro y₁ y₂
      have hy₁ : ‖y₁.1‖ ≤ R := mem_closedBall_zero_iff.mp y₁.2
      have hy₂ : ‖y₂.1‖ ≤ R := mem_closedBall_zero_iff.mp y₂.2
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num]
      change ‖e.symm (u - torusCube d hd y₁.1) - e.symm (u - torusCube d hd y₂.1)‖ ≤
        (1 / 2 : ℝ) * ‖y₁.1 - y₂.1‖
      rw [← map_sub,
        show u - torusCube d hd y₁.1 - (u - torusCube d hd y₂.1) =
          -(torusCube d hd y₁.1 - torusCube d hd y₂.1) by abel, map_neg, norm_neg]
      calc ‖e.symm (torusCube d hd y₁.1 - torusCube d hd y₂.1)‖
          ≤ m⁻¹ * ‖torusCube d hd y₁.1 - torusCube d hd y₂.1‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
        _ ≤ m⁻¹ * (3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 * ‖y₁.1 - y₂.1‖) :=
            mul_le_mul_of_nonneg_left (torusCube_sub_norm_le d hd hR.le hy₁ hy₂)
              (inv_nonneg.mpr hm_pos.le)
        _ ≤ m⁻¹ * (m / 2 * ‖y₁.1 - y₂.1‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
              (inv_nonneg.mpr hm_pos.le)
        _ = (1 / 2 : ℝ) * ‖y₁.1 - y₂.1‖ := by field_simp [hm_pos.ne']
    let y0 : B := ⟨0, Metric.mem_closedBall_self hR.le⟩
    have : Nonempty ↑B := ⟨y0⟩
    obtain ⟨y, hy_fp, _, _⟩ := hcontr.exists_fixedPoint y0 (edist_ne_top _ _)
    refine ⟨y.1, ⟨mem_closedBall_zero_iff.mp y.2, ?_⟩, ?_⟩
    · have h1 : e y.1 = u - torusCube d hd y.1 := by
        have hfp : e.symm (u - torusCube d hd y.1) = y.1 := congrArg Subtype.val hy_fp
        have htmp := congrArg e hfp
        simpa only [e.apply_symm_apply] using htmp.symm
      have h2 : torusEllipticOp d (fun _ ↦ 1) c₀ 0 y.1 = e y.1 := by rw [← he_eq]; rfl
      rw [h2, h1]; abel
    · rintro z ⟨hzR, hz_eq⟩
      have hzB : z ∈ B := mem_closedBall_zero_iff.mpr hzR
      have hz_fp : Function.IsFixedPt T ⟨z, hzB⟩ := by
        apply Subtype.ext
        change e.symm (u - torusCube d hd z) = z
        have h2 : torusEllipticOp d (fun _ ↦ 1) c₀ 0 z = e z := by rw [← he_eq]; rfl
        rw [← eq_sub_of_add_eq hz_eq, h2, e.symm_apply_apply]
      exact congrArg Subtype.val
        ((hcontr.fixedPoint_unique hz_fp).trans (hcontr.fixedPoint_unique hy_fp).symm)
  classical
  let S : TorusHs d 0 → TorusHs d 2 := fun u ↦
    if hu : u ∈ U then (hex u hu).choose else 0
  have hS_spec : ∀ u ∈ U, ‖S u‖ ≤ R ∧
      torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u) + torusCube d hd (S u) = u := fun u hu ↦ by
    simp only [S, hu, ↓reduceDIte]
    exact (hex u hu).choose_spec.1
  refine ⟨S, hS_spec, fun u hu y hy hpde ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · simp only [S, hu, ↓reduceDIte]
    exact (hex u hu).choose_spec.2 y ⟨hy, hpde⟩
  · have h1 := (hS_spec u₁ hu₁).2
    have h2 := (hS_spec u₂ hu₂).2
    have hy₁ := (hS_spec u₁ hu₁).1
    have hy₂ := (hS_spec u₂ hu₂).1
    have hdiff : e (S u₁ - S u₂) = (u₁ - u₂) - (torusCube d hd (S u₁) - torusCube d hd (S u₂)) := by
      have he1 : e (S u₁) = torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₁) := by rw [← he_eq]; rfl
      have he2 : e (S u₂) = torusEllipticOp d (fun _ ↦ 1) c₀ 0 (S u₂) := by rw [← he_eq]; rfl
      rw [map_sub, he1, he2, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]; abel
    have hinv_eq : S u₁ - S u₂ =
        e.symm ((u₁ - u₂) - (torusCube d hd (S u₁) - torusCube d hd (S u₂))) := by
      have := congrArg e.symm hdiff
      rwa [e.symm_apply_apply] at this
    have hle : ‖S u₁ - S u₂‖ ≤ m⁻¹ * ‖u₁ - u₂‖ + (1 / 2 : ℝ) * ‖S u₁ - S u₂‖ := by
      calc ‖S u₁ - S u₂‖
          = ‖e.symm ((u₁ - u₂) - (torusCube d hd (S u₁) - torusCube d hd (S u₂)))‖ :=
            congrArg norm hinv_eq
        _ ≤ m⁻¹ * ‖(u₁ - u₂) - (torusCube d hd (S u₁) - torusCube d hd (S u₂))‖ :=
            ((e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _))
        _ ≤ m⁻¹ * (‖u₁ - u₂‖ + ‖torusCube d hd (S u₁) - torusCube d hd (S u₂)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos.le)
        _ ≤ m⁻¹ * (‖u₁ - u₂‖ + 3 * ‖torusH2ToL1 d hd‖ ^ 3 * R ^ 2 * ‖S u₁ - S u₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (torusCube_sub_norm_le d hd hR.le hy₁ hy₂)) (inv_nonneg.mpr hm_pos.le)
        _ ≤ m⁻¹ * (‖u₁ - u₂‖ + m / 2 * ‖S u₁ - S u₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))) (inv_nonneg.mpr hm_pos.le)
        _ = m⁻¹ * ‖u₁ - u₂‖ + (1 / 2 : ℝ) * ‖S u₁ - S u₂‖ := by field_simp [hm_pos.ne']
    have hhalf : (1 / 2 : ℝ) * ‖S u₁ - S u₂‖ ≤ m⁻¹ * ‖u₁ - u₂‖ := by linarith
    calc ‖S u₁ - S u₂‖ = 2 * ((1 / 2 : ℝ) * ‖S u₁ - S u₂‖) := by ring
      _ ≤ 2 * (m⁻¹ * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = (2 / m) * ‖u₁ - u₂‖ := by ring

end CubicNemytskiiAndIFT

end OptimizationDynamics.OptimalControl.SemilinearTorusCubic
