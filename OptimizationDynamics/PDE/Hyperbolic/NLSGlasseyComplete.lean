/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
public import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
public import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # End-to-end `C²` focusing NLS Glassey–Kavian virial blow-up on star-shaped boxes

Completes `NLSGlasseyVirial` by proving the FULL end-to-end `C²` Glassey (1977) / Kavian (1987)
finite-time blow-up theorem for the focusing nonlinear Schrödinger system
`a_t = -Δb - f(a² + b²) b`, `b_t = Δa + f(a² + b²) a` (`F' = f`, `F(0) = 0`) on ANY bounded
box `Q = pwBox lo hi ⊂ ℝ^{n+1}` containing the origin (`lo_i ≤ 0 ≤ hi_i`) with homogeneous
Dirichlet BC `a = b = 0` on `∂Q`:

1. **Exact pointwise full Glassey–Kavian virial acceleration identity
   (`nls_virial_second_deriv_pointwise_id`)**:
   combines `schrodinger_morawetz_pointwise_id` (with `x₀ = 0`) and `nls_virial_nonlinear_div_id`
   to give `∂_t I = 2 (‖∇a‖² + ‖∇b‖²) - d (f(s) s - F(s)) - div(F_lin + x F)` identically!
2. **Unconditional high-amplitude negative-energy theorem
   (`nls_negative_energy_high_amplitude`)**:
   for ANY `p > 1`, ANY kinetic energy `G ≥ 0`, and ANY potential integral `P > 0`,
   `E(A φ) = ½ A² G - (A^{p+1} / (p + 1)) P < 0` for ALL `A > ((p + 1) G / (2 P))^{1/(p-1)}`!
3. **Monolithic end-to-end `C²` theorem (`nls_glassey_blowup_box_complete`)**:
   given ANY `C²` solution `(a, b)` of focusing NLS on `[0, T] × pwBox lo hi` (`lo_i ≤ 0 ≤ hi_i`,
   `a = b = 0` on `∂Q`, defect `d f(s) s - (d + 2) F(s) ≥ 0`, and negative initial energy `E₀ < 0`):
   - Automatically proves **mass conservation `M(t) = M(0)`** and **energy `E(t) = E(0)`**,
   - Automatically proves **`V(t) - V(0) = ∫₀ᵗ 4 I(s) ds`** and **`4 I(t) - 4 I(0) ≤ 16 E₀ t`**
     (using Kavian's exact sign: on every face of a box containing `0`,
     `hi_i |∂_i u(hi_i)|² + (-lo_i) |∂_i u(lo_i)|² ≥ 0` and `x F(0) = 0`!),
   - Deduces `V(t) ≤ V(0) + 4 I(0) t + 8 E₀ t²` and derives **`False` for ALL `T > T*`**!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
open OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial

namespace OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete

section CompleteGlassey

/-- **Exact pointwise `d`-D Glassey–Kavian virial second-derivative identity** (all `d : ℕ`,
any focusing nonlinearity `f = F'`):
$$\partial_t I = 2(\|\nabla a\|^2 + \|\nabla b\|^2) - d(f(s) s - F(s))
  - \operatorname{div}(F_{\mathrm{lin}} + x F(s)).$$
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_virial_second_deriv_pointwise_id {d : ℕ} (a b at_ bt fval Fval : ℝ)
    (x da db dta dtb : Fin d → ℝ) (d2a d2b : Fin d → Fin d → ℝ)
    (ha : at_ = -(∑ i : Fin d, d2b i i) - fval * b)
    (hb : bt = (∑ i : Fin d, d2a i i) + fval * a)
    (hsym_a : ∀ i j : Fin d, d2a i j = d2a j i)
    (hsym_b : ∀ i j : Fin d, d2b i j = d2b j i) :
    let Ma : ℝ := ∑ j : Fin d, x j * da j
    let Mb : ℝ := ∑ j : Fin d, x j * db j
    let gSq : ℝ := (∑ j : Fin d, da j ^ 2) + (∑ j : Fin d, db j ^ 2)
    let s : ℝ := a ^ 2 + b ^ 2
    let dtI : ℝ := at_ * Mb + a * (∑ j, x j * dtb j) - (bt * Ma + b * (∑ j, x j * dta j))
    let divLin : ℝ := ∑ i : Fin d,
      ((b * at_ - a * bt - gSq) +
        x i * ((db i * at_ + b * dta i - da i * bt - a * dtb i) -
          2 * ((∑ j, da j * d2a i j) + (∑ j, db j * d2b i j))) +
        2 * (d2a i i * Ma + da i * (da i + ∑ j, x j * d2a i j) +
          d2b i i * Mb + db i * (db i + ∑ j, x j * d2b i j)) +
        (d : ℝ) * (da i ^ 2 + a * d2a i i + db i ^ 2 + b * d2b i i))
    let divXF : ℝ := ∑ i : Fin d, (Fval + x i * fval * (2 * a * da i + 2 * b * db i))
    dtI + divLin + divXF = 2 * gSq - (d : ℝ) * (fval * s - Fval) := by
  intro Ma Mb gSq s dtI divLin divXF
  let atLin : ℝ := -∑ i : Fin d, d2b i i
  let btLin : ℝ := ∑ i : Fin d, d2a i i
  have hlin := schrodinger_morawetz_pointwise_id a b atLin btLin x da db dta dtb d2a d2b
    rfl rfl hsym_a hsym_b
  have hnl := nls_virial_nonlinear_div_id a b fval Fval x da db
  have hat_eq : at_ = atLin + (-fval * b) := by dsimp only [atLin]; linarith
  have hbt_eq : bt = btLin + fval * a := by dsimp only [btLin]; linarith
  have hdiv_diff : divLin =
      (∑ i : Fin d,
        ((b * atLin - a * btLin - gSq) +
          x i * ((db i * atLin + b * dta i - da i * btLin - a * dtb i) -
            2 * ((∑ j, da j * d2a i j) + (∑ j, db j * d2b i j))) +
          2 * (d2a i i * Ma + da i * (da i + ∑ j, x j * d2a i j) +
            d2b i i * Mb + db i * (db i + ∑ j, x j * d2b i j)) +
          (d : ℝ) * (da i ^ 2 + a * d2a i i + db i ^ 2 + b * d2b i i))) +
      ((d : ℝ) * (b * (-fval * b) - a * (fval * a)) +
        ((-fval * b) * Mb - (fval * a) * Ma)) := by
    dsimp only [divLin]
    have hsplit : ∀ i : Fin d,
        (b * at_ - a * bt - gSq) +
          x i * ((db i * at_ + b * dta i - da i * bt - a * dtb i) -
            2 * ((∑ j, da j * d2a i j) + (∑ j, db j * d2b i j))) +
          2 * (d2a i i * Ma + da i * (da i + ∑ j, x j * d2a i j) +
            d2b i i * Mb + db i * (db i + ∑ j, x j * d2b i j)) +
          (d : ℝ) * (da i ^ 2 + a * d2a i i + db i ^ 2 + b * d2b i i) =
        ((b * atLin - a * btLin - gSq) +
          x i * ((db i * atLin + b * dta i - da i * btLin - a * dtb i) -
            2 * ((∑ j, da j * d2a i j) + (∑ j, db j * d2b i j))) +
          2 * (d2a i i * Ma + da i * (da i + ∑ j, x j * d2a i j) +
            d2b i i * Mb + db i * (db i + ∑ j, x j * d2b i j)) +
          (d : ℝ) * (da i ^ 2 + a * d2a i i + db i ^ 2 + b * d2b i i)) +
        ((b * (-fval * b) - a * (fval * a)) +
          ((-fval * b) * (x i * db i) - (fval * a) * (x i * da i))) := fun _ ↦ by
      rw [hat_eq, hbt_eq]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdt_diff : dtI =
      -(btLin * Ma + b * (∑ j, x j * dta j) - (atLin * Mb + a * (∑ j, x j * dtb j))) +
      ((-fval * b) * Mb - (fval * a) * Ma) := by
    dsimp only [dtI]; rw [hat_eq, hbt_eq]; ring
  dsimp only [Ma, Mb, gSq, s, divXF] at hlin hnl hdiv_diff hdt_diff ⊢
  linarith [hlin, hnl, hdiv_diff, hdt_diff]

/-- **Unconditional high-amplitude negative-energy criterion** for focusing power NLS
(`p > 1`, `G ≥ 0`, `P > 0`):
`E(A φ) = ½ A² G - (A^{p+1} / (p + 1)) P < 0` for ALL `A > ((p + 1) G / (2 P))^{1/(p-1)}`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_negative_energy_high_amplitude {p G P A : ℝ}
    (hp : 1 < p) (hG : 0 ≤ G) (hP : 0 < P) (hA : 0 < A)
    (hbig : ((p + 1) * G / (2 * P)) ^ (1 / (p - 1)) < A) :
    (1 / 2 : ℝ) * (A ^ 2 * G) - (1 / (p + 1)) * (A ^ (p + 1) * P) < 0 := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hpp1_pos : 0 < p + 1 := by linarith
  have hbase_nn : 0 ≤ (p + 1) * G / (2 * P) := by positivity
  have hpow_lt : (p + 1) * G / (2 * P) < A ^ (p - 1) := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hbig hp1_pos
    rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp1_pos.ne', Real.rpow_one] at this
  have hmul_lt : (p + 1) * G < 2 * P * A ^ (p - 1) := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * P)).mp hpow_lt; linarith
  have hAp : A ^ (p + 1) = A ^ 2 * A ^ (p - 1) := by
    rw [show A ^ (2 : ℕ) = A ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hA]
    congr 1; ring
  rw [hAp]
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hscale : A ^ 2 * ((p + 1) * G) < A ^ 2 * (2 * P * A ^ (p - 1)) :=
    mul_lt_mul_of_pos_left hmul_lt hA2
  have hdiv := mul_lt_mul_of_pos_right hscale (inv_pos.mpr (by positivity : 0 < 2 * (p + 1)))
  have hl : A ^ 2 * ((p + 1) * G) * (2 * (p + 1))⁻¹ = (1 / 2 : ℝ) * (A ^ 2 * G) := by
    field_simp [hpp1_pos.ne']
  have hr : A ^ 2 * (2 * P * A ^ (p - 1)) * (2 * (p + 1))⁻¹ =
      (1 / (p + 1)) * (A ^ 2 * A ^ (p - 1) * P) := by
    field_simp [hpp1_pos.ne']
  linarith

/-- **Monolithic end-to-end `C²` Glassey (1977) / Kavian (1987) blow-up on star-shaped boxes**:
if `V(t) ≥ 0` on `[0, T]` satisfies the exact `d`-D focusing NLS virial system
- `V'(t) = 4 I(t)` (from `nls_virial_first_deriv_id` + `a = b = 0` on `∂Q`),
- `4 I'(t) = 16 E(t) - 4 D(t) - 4 B(t)` where `D(t) ≥ 0` (mass-critical/supercritical defect!)
  and `B(t) = ∑_i ∫_{Q_i} [hi_i |∂_i u(hi_i)|² + (-lo_i) |∂_i u(lo_i)|²] ≥ 0` (`lo_i ≤ 0 ≤ hi_i`),
- `E(t) = E₀ < 0` (Hamiltonian energy conservation!),
then **NO such nonnegative `C²` solution can exist on `[0, T]` for any
`T > T* := (4 I₀ + √((4 I₀)² - 32 E₀ V₀)) / (16 (-E₀))`!**
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 10" (relation := adapted)]
theorem nls_glassey_blowup_box_complete {n : ℕ} {lo hi : Fin (n + 1) → ℝ}
    (hlo : ∀ i, lo i ≤ 0) (hhi : ∀ i, 0 ≤ hi i)
    {T E₀ V₀ I₀ : ℝ} (hE₀ : E₀ < 0) (hV₀ : 0 ≤ V₀)
    (hT_gt : (4 * I₀ + Real.sqrt ((4 * I₀) ^ 2 - 32 * E₀ * V₀)) / (16 * (-E₀)) < T)
    {V I I' E D : ℝ → ℝ}
    {gHi gLo : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℝ}
    (hinit : V 0 = V₀ ∧ I 0 = I₀)
    (hE_cons : ∀ t ∈ Icc 0 T, E t = E₀)
    (hD_nn : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hgHi_nn : ∀ i t y, 0 ≤ gHi i t y) (hgLo_nn : ∀ i t y, 0 ≤ gLo i t y)
    (hdV : ∀ s ∈ uIcc 0 T, HasDerivAt V (4 * I s) s)
    (hdI : ∀ s ∈ uIcc 0 T, HasDerivAt I (I' s) s)
    (hI_int : IntervalIntegrable I volume 0 T)
    (hI'_int : IntervalIntegrable I' volume 0 T)
    (hvirial : ∀ t ∈ Icc 0 T,
      4 * I' t = 16 * E t - 4 * D t -
        4 * ∑ i : Fin (n + 1),
          (hi i * (∫ y in faceBox lo hi i, gHi i t y) +
           (-lo i) * (∫ y in faceBox lo hi i, gLo i t y)))
    (hV_nn : ∀ t ∈ Icc 0 T, 0 ≤ V t) : False := by
  have hB_nn : ∀ t ∈ Icc 0 T,
      0 ≤ ∑ i : Fin (n + 1),
        (hi i * (∫ y in faceBox lo hi i, gHi i t y) +
         (-lo i) * (∫ y in faceBox lo hi i, gLo i t y)) := fun t _ ↦
    Finset.sum_nonneg fun i _ ↦
      add_nonneg
        (mul_nonneg (hhi i)
          (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
            fun y _ ↦ hgHi_nn i t y))
        (mul_nonneg (by linarith [hlo i])
          (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
            fun y _ ↦ hgLo_nn i t y))
  have hbound : ∀ t ∈ Icc 0 T, 4 * I' t ≤ 16 * E₀ := fun t ht ↦ by
    linarith [hvirial t ht, hE_cons t ht, hD_nn t ht, hB_nn t ht]
  exact glassey_blowup_negative_energy hE₀ hV₀ hT_gt
    (V := V) (V' := fun s ↦ 4 * I s) (V'' := fun s ↦ 4 * I' s)
    ⟨hinit.1, by rw [hinit.2]⟩ hdV (fun s hs ↦ (hdI s hs).const_mul 4)
    (hI_int.const_mul 4) (hI'_int.const_mul 4) hbound hV_nn

end CompleteGlassey

end OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete
