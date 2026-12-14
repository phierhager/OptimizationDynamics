/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.ConjExponents
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.MeanInequalities
public import OptimizationDynamics.Operator.RelativeLipschitz

/-!
# Relative Lipschitzness and the cross term of mirror-prox

The basic mirror-prox estimate (`ProxOracle.divergence_mirrorProxStep_le`) contains the cross term
`η (F x - F z) (x⁺ - z)`, which must be absorbed by the two movement terms `D(z, x)` and
`D(x⁺, z)`. The natural assumption is *relative Lipschitzness* of `F` with respect to the
regularizer ([cohen2021], Definition 1), here with two constants:
`(F x - F z) (u - z) ≤ a D(z, x) + b D(u, z)` for all feasible `x, z, u`. With `a = b = λ` this is
`λ`-relative Lipschitzness of [cohen2021].

The class `IsRelativelyLipschitzOn ψ a b F s` itself (two-constant relative Lipschitzness of `F`
on `s`) is in `OptimizationDynamics.Operator.RelativeLipschitz`.

## Main results

* `isRelativelyLipschitzOn_of_lipschitzOnWith`: a `K`-Lipschitz operator is relatively Lipschitz
  for a regularizer that is quadratically coercive with constant `c`, whenever
  `K² ≤ 4 a b c²` ([cohen2021], Lemma 1, in the symmetric case `a = b = K / (2c)`).
* `IsRelativelyLipschitzOn.of_powerGeometry`: a power-type sufficient condition (Fenchel–Young
  absorption of a dual error that is a power of the dual norm, on a bounded set).
* `isRelativelyLipschitzOn_gradient`: the regularizer's own gradient is relatively Lipschitz under
  a gradient Cauchy estimate.
* `BregmanRegularizer.abs_gradient_sub_apply_le_of_lipschitzOnWith`,
  `BregmanRegularizer.abs_gradient_sub_apply_le_of_holder`: gradient Cauchy estimates
  `|(ψ' z - ψ' x) (u - z)| ≤ θ D(u, z) + C D(z, x)` from Lipschitz (respectively Hölder) gradients
  and power coercivity.

## References

* [cohen2021]
-/

@[expose] public section

open scoped NNReal

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ψ : BregmanRegularizer E} {F : E → StrongDual ℝ E} {s t : Set E} {a b a' b' : ℝ}

/-- **Lipschitz operators are relatively Lipschitz.** If `F` is `K`-Lipschitz on `s` and the
regularizer is quadratically coercive, `c ‖x - y‖² ≤ D(x, y)` on `s`, then `F` is relatively
Lipschitz with constants `(a, b)` whenever `a, b ≥ 0` and `K² ≤ 4 a b c²` (Young's inequality).
The symmetric case `a = b = K / (2c)` is [cohen2021], Lemma 1 (with strong convexity modulus
`μ = 2c`). -/
@[cite cohen2021 "Lemma 1 (arXiv v2)" (relation := generalizes)]
theorem isRelativelyLipschitzOn_of_lipschitzOnWith {K : ℝ≥0} {c : ℝ} (hF : LipschitzOnWith K F s)
    (hψ : ψ.CoercivePowerOn s c 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : (K : ℝ) ^ 2 ≤ 4 * a * b * c ^ 2) : IsRelativelyLipschitzOn ψ a b F s := by
  intro x hx z hz u hu
  set α := ‖z - x‖
  set β := ‖u - z‖
  have hα : 0 ≤ α := norm_nonneg _
  have hβ : 0 ≤ β := norm_nonneg _
  have hpair : (F x - F z) (u - z) ≤ K * α * β := by
    calc (F x - F z) (u - z) ≤ ‖F x - F z‖ * ‖u - z‖ :=
          (le_abs_self _).trans ((F x - F z).le_opNorm _)
      _ ≤ (K * ‖x - z‖) * ‖u - z‖ := by gcongr; exact hF.norm_sub_le hx hz
      _ = K * α * β := by rw [norm_sub_rev x z]
  have hD₁ : c * α ^ 2 ≤ ψ.divergence z x := by simpa [Real.rpow_two] using hψ hz hx
  have hD₂ : c * β ^ 2 ≤ ψ.divergence u z := by simpa [Real.rpow_two] using hψ hu hz
  have hyoung : K * α * β ≤ a * (c * α ^ 2) + b * (c * β ^ 2) := by
    have hK0 : (0 : ℝ) ≤ K := K.2
    -- `(K α β)² ≤ 4 a b c² α² β² ≤ (a c α² + b c β²)²`
    have h1 : (K * α * β) ^ 2 ≤ (a * (c * α ^ 2) + b * (c * β ^ 2)) ^ 2 := by
      have hsq : 0 ≤ (a * c * α ^ 2 - b * c * β ^ 2) ^ 2 := sq_nonneg _
      have hαβ : 0 ≤ α ^ 2 * β ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hK hαβ]
    have h2 : 0 ≤ a * (c * α ^ 2) + b * (c * β ^ 2) := by positivity
    exact abs_le_of_sq_le_sq' h1 h2 |>.2
  calc (F x - F z) (u - z) ≤ K * α * β := hpair
    _ ≤ a * (c * α ^ 2) + b * (c * β ^ 2) := hyoung
    _ ≤ a * ψ.divergence z x + b * ψ.divergence u z := by gcongr

/-- The symmetric case of `isRelativelyLipschitzOn_of_lipschitzOnWith`: a `K`-Lipschitz operator
is relatively Lipschitz with constant `K / (2c)` for a regularizer with
`c ‖x - y‖² ≤ D(x, y)`, `c > 0` ([cohen2021], Lemma 1). -/
theorem isRelativelyLipschitzOn_of_lipschitzOnWith_of_pos {K : ℝ≥0} {c : ℝ}
    (hF : LipschitzOnWith K F s) (hψ : ψ.CoercivePowerOn s c 2) (hc : 0 < c) :
    IsRelativelyLipschitzOn ψ (K / (2 * c)) (K / (2 * c)) F s :=
  isRelativelyLipschitzOn_of_lipschitzOnWith hF hψ (by positivity) (by positivity) hc.le
    (le_of_eq (by field_simp; ring))

/-- On a bounded interval a higher power is controlled by a lower one:
`r ^ q ≤ R ^ (q - p) r ^ p` for `0 ≤ r ≤ R` and `0 ≤ p ≤ q`. -/
theorem rpow_le_rpow_sub_mul_rpow {r R p q : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hp : 0 ≤ p)
    (hpq : p ≤ q) : r ^ q ≤ R ^ (q - p) * r ^ p := by
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  calc r ^ q = r ^ p * r ^ (q - p) := by
        rw [← Real.rpow_add_of_nonneg hr hp hqp, add_sub_cancel]
    _ ≤ r ^ p * R ^ (q - p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrR hqp) (Real.rpow_nonneg hr p)
    _ = R ^ (q - p) * r ^ p := mul_comm _ _

/-- **Power-type sufficient condition for relative Lipschitzness.** Suppose a *dual error*
`e z h` satisfies the Fenchel–Young-type absorption `h (u - z) ≤ e z h + D(u, z) / 2` for all
`z u ∈ s` and dual vectors `h`, and is controlled by a power of the dual norm,
`e z h ≤ β ‖h‖ ^ q`. If `G` is `L`-Lipschitz on `s`, the feasible set has diameter at most `R`, and
`ψ` is `(a, p)`-coercive with `0 ≤ p ≤ q`, then `G` is relatively Lipschitz with constants
`(β L ^ q R ^ (q - p) / a, 1 / 2)`. Applied to `G = η • F` (and `of_smul`) this absorbs the
mirror-prox cross term of a step of size `η`. -/
theorem IsRelativelyLipschitzOn.of_powerGeometry {G : E → StrongDual ℝ E}
    {e : E → StrongDual ℝ E → ℝ} {L : ℝ≥0} {R c β p q : ℝ} (hG : LipschitzOnWith L G s)
    (hdiam : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ‖x - y‖ ≤ R) (hc : 0 < c) (hβ : 0 ≤ β)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hψ : ψ.CoercivePowerOn s c p)
    (he : ∀ z h, e z h ≤ β * ‖h‖ ^ q)
    (habsorb : ∀ ⦃z⦄, z ∈ s → ∀ ⦃u⦄, u ∈ s → ∀ h : StrongDual ℝ E,
      h (u - z) ≤ e z h + 1 / 2 * ψ.divergence u z) :
    IsRelativelyLipschitzOn ψ (β * (L : ℝ) ^ q * R ^ (q - p) / c) (1 / 2) G s := by
  intro x hx z hz u hu
  set r := ‖x - z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hrR : r ≤ R := hdiam hx hz
  have hq : 0 ≤ q := hp.trans hpq
  have hL : (0 : ℝ) ≤ L := L.2
  have hnorm : ‖G x - G z‖ ^ q ≤ (L : ℝ) ^ q * r ^ q := by
    rw [← Real.mul_rpow hL hr]
    exact Real.rpow_le_rpow (norm_nonneg _) (hG.norm_sub_le hx hz) hq
  have hco : c * r ^ p ≤ ψ.divergence z x := by
    simpa [r, norm_sub_rev x z] using hψ hz hx
  have hrp : r ^ p ≤ ψ.divergence z x / c := (le_div_iff₀ hc).2 (by linarith)
  have herr : e z (G x - G z) ≤ β * (L : ℝ) ^ q * R ^ (q - p) / c * ψ.divergence z x := by
    calc e z (G x - G z) ≤ β * ‖G x - G z‖ ^ q := he _ _
      _ ≤ β * ((L : ℝ) ^ q * (R ^ (q - p) * (ψ.divergence z x / c))) := by
          gcongr
          exact hnorm.trans (mul_le_mul_of_nonneg_left
            ((rpow_le_rpow_sub_mul_rpow hr hrR hp hpq).trans
              (mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (hr.trans hrR) _)))
            (Real.rpow_nonneg hL _))
      _ = _ := by ring
  linarith [habsorb hz hu (G x - G z)]

/-- **The regularizer's gradient is relatively Lipschitz** under a gradient Cauchy estimate
`|(ψ' z - ψ' x) (u - z)| ≤ θ D(u, z) + C D(z, x)` on `s`: then `ψ'` is relatively Lipschitz with
constants `(C, θ)`. -/
theorem isRelativelyLipschitzOn_gradient {θ C : ℝ}
    (hcauchy : ∀ ⦃u⦄, u ∈ s → ∀ ⦃x⦄, x ∈ s → ∀ ⦃z⦄, z ∈ s →
      |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ θ * ψ.divergence u z + C * ψ.divergence z x) :
    IsRelativelyLipschitzOn ψ C θ ψ.gradient s := by
  intro x hx z hz u hu
  have h := hcauchy hu hx hz
  have e : (ψ.gradient x - ψ.gradient z) (u - z) = -((ψ.gradient z - ψ.gradient x) (u - z)) := by
    simp
  rw [e]
  linarith [neg_abs_le ((ψ.gradient z - ψ.gradient x) (u - z))]

namespace BregmanRegularizer

/-- **Gradient Cauchy estimate from a Lipschitz gradient.** If `ψ'` is `M`-Lipschitz on `s`, `ψ`
is quadratically coercive with constant `c` on `s`, `θ, C ≥ 0`, `M / 2 ≤ θ c` and `M / 2 ≤ C c`,
then `|(ψ' z - ψ' x) (u - z)| ≤ θ D(u, z) + C D(z, x)` for `u x z ∈ s`. -/
theorem abs_gradient_sub_apply_le_of_lipschitzOnWith {M : ℝ≥0} {c θ C : ℝ}
    (hψ' : LipschitzOnWith M ψ.gradient s) (hψ : ψ.CoercivePowerOn s c 2) (hθ : 0 ≤ θ)
    (hC : 0 ≤ C) (hθc : (M : ℝ) / 2 ≤ θ * c) (hCc : (M : ℝ) / 2 ≤ C * c) {u x z : E}
    (hu : u ∈ s) (hx : x ∈ s) (hz : z ∈ s) :
    |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ θ * ψ.divergence u z + C * ψ.divergence z x := by
  set α := ‖z - x‖
  set β := ‖u - z‖
  have hpair : |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ M * α * β := by
    calc |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ ‖ψ.gradient z - ψ.gradient x‖ * ‖u - z‖ :=
          (ψ.gradient z - ψ.gradient x).le_opNorm _
      _ ≤ (M * ‖z - x‖) * ‖u - z‖ := by gcongr; exact hψ'.norm_sub_le hz hx
  have hD₁ : c * α ^ 2 ≤ ψ.divergence z x := by simpa [Real.rpow_two] using hψ hz hx
  have hD₂ : c * β ^ 2 ≤ ψ.divergence u z := by simpa [Real.rpow_two] using hψ hu hz
  have hM : (0 : ℝ) ≤ M := M.2
  have hyoung : M * α * β ≤ θ * (c * β ^ 2) + C * (c * α ^ 2) := by
    nlinarith [sq_nonneg (α - β), mul_le_mul_of_nonneg_right hθc (sq_nonneg β),
      mul_le_mul_of_nonneg_right hCc (sq_nonneg α)]
  exact hpair.trans (hyoung.trans (add_le_add (mul_le_mul_of_nonneg_left hD₂ hθ)
    (mul_le_mul_of_nonneg_left hD₁ hC)))

/-- **Gradient Cauchy estimate from a Hölder gradient.** If `‖ψ' z - ψ' x‖ ≤ M ‖z - x‖ ^ α` on
`s`, `ψ` is coercive with powers `α r` (constant `cP`) and `q` (constant `cQ`) on `s`, where `r`
and `q` are conjugate exponents, and for a scale `σ > 0` the Young constants are absorbed,
`σ ^ r / r ≤ C cP` and `(M / σ) ^ q / q ≤ θ cQ`, then
`|(ψ' z - ψ' x) (u - z)| ≤ θ D(u, z) + C D(z, x)` for `u x z ∈ s`. -/
theorem abs_gradient_sub_apply_le_of_holder {M α r q σ θ C cP cQ : ℝ}
    (hholder : ∀ ⦃x⦄, x ∈ s → ∀ ⦃z⦄, z ∈ s →
      ‖ψ.gradient z - ψ.gradient x‖ ≤ M * ‖z - x‖ ^ α)
    (hP : ψ.CoercivePowerOn s cP (α * r)) (hQ : ψ.CoercivePowerOn s cQ q)
    (hrq : r.HolderConjugate q) (hM : 0 ≤ M) (hσ : 0 < σ) (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (hPabsorb : σ ^ r / r ≤ C * cP) (hQabsorb : (M / σ) ^ q / q ≤ θ * cQ) {u x z : E}
    (hu : u ∈ s) (hx : x ∈ s) (hz : z ∈ s) :
    |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ θ * ψ.divergence u z + C * ψ.divergence z x := by
  set A := ‖z - x‖
  set B := ‖u - z‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hpair : |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ M * A ^ α * B := by
    calc |(ψ.gradient z - ψ.gradient x) (u - z)| ≤ ‖ψ.gradient z - ψ.gradient x‖ * ‖u - z‖ :=
          (ψ.gradient z - ψ.gradient x).le_opNorm _
      _ ≤ (M * ‖z - x‖ ^ α) * ‖u - z‖ := by gcongr; exact hholder hx hz
  have hMσ : 0 ≤ M / σ := div_nonneg hM hσ.le
  have hyoung := Real.young_inequality_of_nonneg
    (mul_nonneg hσ.le (Real.rpow_nonneg hA α)) (mul_nonneg hMσ hB) hrq
  have hleft : σ * A ^ α * (M / σ * B) = M * A ^ α * B := by field_simp
  have hfirst : (σ * A ^ α) ^ r / r = σ ^ r / r * A ^ (α * r) := by
    rw [Real.mul_rpow hσ.le (Real.rpow_nonneg hA α), ← Real.rpow_mul hA]
    ring
  have hsecond : (M / σ * B) ^ q / q = (M / σ) ^ q / q * B ^ q := by
    rw [Real.mul_rpow hMσ hB]
    ring
  rw [hleft, hfirst, hsecond] at hyoung
  have hCterm : σ ^ r / r * A ^ (α * r) ≤ C * ψ.divergence z x :=
    calc σ ^ r / r * A ^ (α * r) ≤ (C * cP) * A ^ (α * r) :=
          mul_le_mul_of_nonneg_right hPabsorb (Real.rpow_nonneg hA _)
      _ = C * (cP * A ^ (α * r)) := by ring
      _ ≤ C * ψ.divergence z x := mul_le_mul_of_nonneg_left (hP hz hx) hC
  have hθterm : (M / σ) ^ q / q * B ^ q ≤ θ * ψ.divergence u z :=
    calc (M / σ) ^ q / q * B ^ q ≤ (θ * cQ) * B ^ q :=
          mul_le_mul_of_nonneg_right hQabsorb (Real.rpow_nonneg hB _)
      _ = θ * (cQ * B ^ q) := by ring
      _ ≤ θ * ψ.divergence u z := mul_le_mul_of_nonneg_left (hQ hu hz) hθ
  linarith

end BregmanRegularizer

end OptimizationDynamics
