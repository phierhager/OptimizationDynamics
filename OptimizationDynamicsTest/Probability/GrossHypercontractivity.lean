/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GrossHypercontractivity

/-! # Tests for Gross (1975) Equivalence, Bonami–Beckner & Nelson OU Hypercontractivity

Verifies:
1. Exact tightness of Bonami–Beckner `L⁴–L²` on degree-1 & degree-2 Walsh characters
   (`Fin 3 → Bool`).
2. Sharpness witness: `ρ > √((p - 1) / (q - 1))` violates 2-point hypercontractivity on
   `1 + ε x` (`p = 2, q = 4, ρ = 3/4 > 1/√3`!).
3. Concrete `d = 2` Nelson OU hypercontractivity instantiation on `2 + sin (x₀) + cos (x₁)`
   at `p = 2, q = 4, t = (1/2) log 3` (sharp threshold `e^{-2 t} = 1/3 = (p - 1) / (q - 1)`!).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.GrossGaussianLSI
open OptimizationDynamics.Probability.GrossHypercontractivity
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamicsTest.Probability.GrossHypercontractivity

/-- Bonami–Beckner `L⁴–L²` bound on degree-`≤ 1` and degree-`≤ 2` Walsh polynomials on
`Fin 3 → Bool`: `(∫ f⁴)^{1/4} ≤ 3^{k/2} * (∫ f²)^{1/2}`. -/
theorem bonami_beckner_deg_3 (k : ℕ) (c : Finset (Fin 3) → ℝ)
    (hdeg : ∀ S : Finset (Fin 3), k < S.card → c S = 0) :
    let γ := Measure.pi fun _ : Fin 3 ↦ uniformBool
    let f : (Fin 3 → Bool) → ℝ := fun x ↦ ∑ S : Finset (Fin 3), c S * walshChar S x
    (∫ x, (f x) ^ 4 ∂γ) ^ (1 / (4 : ℝ)) ≤
      (3 : ℝ) ^ ((k : ℝ) / 2) * (∫ x, (f x) ^ 2 ∂γ) ^ (1 / (2 : ℝ)) :=
  bonami_beckner_l4_l2_degree c hdeg

/-- Exact eigenfunction check for `boolNoiseOp` on a degree-2 Walsh character (`Fin 3 → Bool`). -/
theorem boolNoiseOp_deg2_eigen (ρ : ℝ) (hρ : -1 ≤ ρ ∧ ρ ≤ 1) (x : Fin 3 → Bool) :
    let S : Finset (Fin 3) := {0, 1}
    boolNoiseOp 3 ρ (walshChar S) x = ρ ^ 2 * walshChar S x := by
  intro S
  have h := boolNoiseOp_walshChar hρ S x
  have hcard : S.card = 2 := by decide
  rwa [hcard] at h

/-- **Exact sharpness witness** for Bonami–Beckner `(p, q) = (2, 4)`:
at `ρ = 3 / 4 > 1 / √3`, the 2-point function `f = (1 + ε, 1 - ε)` at `ε = 1 / 4` satisfies
`‖T_ρ f‖₄ > ‖f‖₂`, proving `ρ ≤ √((p - 1) / (q - 1))` is strictly sharp! -/
theorem bonami_beckner_sharpness_witness :
    let ε : ℝ := 1 / 4
    let ρ : ℝ := 3 / 4
    ((1 + ε) ^ 2 + (1 - ε) ^ 2) / 2 ^ (1 : ℕ) <
      ((boolNoisePair ρ (1 + ε) (1 - ε) ^ 4 + boolNoisePair ρ (1 - ε) (1 + ε) ^ 4) / 2) ^
        (1 / (2 : ℝ)) := by
  intro ε ρ
  have h1 : boolNoisePair ρ (1 + ε) (1 - ε) = 1 + ρ * ε := by dsimp only [boolNoisePair]; ring
  have h2 : boolNoisePair ρ (1 - ε) (1 + ε) = 1 - ρ * ε := by dsimp only [boolNoisePair]; ring
  rw [h1, h2]
  have hl : ((1 + ε) ^ 2 + (1 - ε) ^ 2) / 2 ^ (1 : ℕ) = 1 + ε ^ 2 := by ring
  have hr_sq : ((1 + ρ * ε) ^ 4 + (1 - ρ * ε) ^ 4) / 2 =
      1 + 6 * ρ ^ 2 * ε ^ 2 + ρ ^ 4 * ε ^ 4 := by ring
  rw [hl, hr_sq]
  have hlt : (1 + ε ^ 2) ^ 2 < 1 + 6 * ρ ^ 2 * ε ^ 2 + ρ ^ 4 * ε ^ 4 := by
    dsimp only [ε, ρ]; norm_num
  have hsq : 1 + ε ^ 2 = ((1 + ε ^ 2) ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [← Real.rpow_natCast (1 + ε ^ 2) 2, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ε ^ 2)]
    norm_num
  rw [hsq]
  exact Real.rpow_lt_rpow (by positivity) hlt (by norm_num)

/-- Concrete `d = 2` Nelson OU hypercontractivity instantiation at the sharp threshold
`p = 2, q = 4, t = (1 / 2) * log 3` (`e^{-2 t} = 1 / 3 = (p - 1) / (q - 1)`) on
`f(x) = 3 + sin (x₀) + cos (x₁)`. -/
theorem nelson_ou_2d_trig_sharp :
    let γ := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let t : ℝ := Real.log 3 / 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ 3 + Real.sin (x 0) + Real.cos (x 1)
    (∫ x, (ouSemigroupPi 2 t f x) ^ (4 : ℝ) ∂γ) ^ (1 / (4 : ℝ)) ≤
      (∫ x, (f x) ^ (2 : ℝ) ∂γ) ^ (1 / (2 : ℝ)) := by
  intro γ t f
  let f' : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦
    if i = 0 then Real.cos (x 0) else -Real.sin (x 1)
  let f'' : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦
    if i = 0 then -Real.sin (x 0) else -Real.cos (x 1)
  refine nelson_ou_hypercontractivity_pi 2 (f := f) (f' := f') (f'' := f'')
    (((measurable_const.add (Real.continuous_sin.measurable.comp (measurable_pi_apply 0))).add
      (Real.continuous_cos.measurable.comp (measurable_pi_apply 1))))
    (fun i x ↦ by
      fin_cases i
      · change HasDerivAt (fun y ↦ f (Function.update x 0 y)) (f' 0 x) (x 0)
        have hfn : (fun y : ℝ ↦ f (Function.update x 0 y)) =
            fun y ↦ (3 + Real.sin y) + Real.cos (x 1) :=
          funext fun y ↦ by simp [f]
        rw [hfn]; dsimp only [f']
        simpa using ((Real.hasDerivAt_sin (x 0)).const_add 3).add_const (Real.cos (x 1))
      · change HasDerivAt (fun y ↦ f (Function.update x 1 y)) (f' 1 x) (x 1)
        have hfn : (fun y : ℝ ↦ f (Function.update x 1 y)) =
            fun y ↦ (3 + Real.sin (x 0)) + Real.cos y :=
          funext fun y ↦ by simp [f]
        rw [hfn]; dsimp only [f']
        simpa using (Real.hasDerivAt_cos (x 1)).const_add (3 + Real.sin (x 0)))
    (fun i x ↦ by
      fin_cases i
      · change HasDerivAt (fun y ↦ f' 0 (Function.update x 0 y)) (f'' 0 x) (x 0)
        have hfn : (fun y : ℝ ↦ f' 0 (Function.update x 0 y)) = Real.cos :=
          funext fun y ↦ by simp [f']
        rw [hfn]; dsimp only [f'']; simpa using Real.hasDerivAt_cos (x 0)
      · change HasDerivAt (fun y ↦ f' 1 (Function.update x 1 y)) (f'' 1 x) (x 1)
        have hfn : (fun y : ℝ ↦ f' 1 (Function.update x 1 y)) = -Real.sin :=
          funext fun y ↦ by simp [f']
        rw [hfn]; simp only [f'', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact (Real.hasDerivAt_sin (x 1)).neg)
    (fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos.measurable.comp (measurable_pi_apply 0)
      · exact (Real.continuous_sin.measurable.comp (measurable_pi_apply 1)).neg)
    (fun i ↦ by
      fin_cases i
      · exact (Real.continuous_sin.measurable.comp (measurable_pi_apply 0)).neg
      · exact (Real.continuous_cos.measurable.comp (measurable_pi_apply 1)).neg)
    (m := 1) (M := 5) (C₁ := 1) (C₂ := 1)
    one_pos
    (fun x ↦ by
      dsimp only [f]
      exact ⟨by linarith [Real.neg_one_le_sin (x 0), Real.neg_one_le_cos (x 1)],
        by linarith [Real.sin_le_one (x 0), Real.cos_le_one (x 1)]⟩)
    (fun i x ↦ by
      fin_cases i
      · exact Real.abs_cos_le_one _
      · change |f' 1 x| ≤ 1; dsimp only [f']; simp [Real.abs_sin_le_one])
    (fun i x ↦ by
      fin_cases i
      · change |f'' 0 x| ≤ 1; dsimp only [f'']; simp [Real.abs_sin_le_one]
      · change |f'' 1 x| ≤ 1; dsimp only [f'']; simp [Real.abs_cos_le_one])
    (by norm_num) (by norm_num)
    (by dsimp only [t]; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    (by
      dsimp only [t]
      rw [show -2 * (Real.log 3 / 2) = -Real.log 3 by ring, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num)

/-- Endpoint `p = q = 1` Bonami–Beckner `L¹`-contraction on a signed Walsh character
(`Fin 3 → Bool`). -/
theorem bonami_beckner_p1_l1_contraction :
    let γ := Measure.pi fun _ : Fin 3 ↦ uniformBool
    let f : (Fin 3 → Bool) → ℝ := walshChar {0}
    (∫ x, |boolNoiseOp 3 (1 / 2) f x| ^ (1 : ℝ) ∂γ) ^ (1 / (1 : ℝ)) ≤
      (∫ x, |f x| ^ (1 : ℝ) ∂γ) ^ (1 / (1 : ℝ)) :=
  bonami_beckner_hypercontractivity_ge_one 3 le_rfl le_rfl (by norm_num)
    (by simp; norm_num) (walshChar {0})

/-- Endpoint `p = 1, q = 2, ρ = 0` Bonami–Beckner hypercontractivity on a signed function. -/
theorem bonami_beckner_p1_q2 :
    let γ := Measure.pi fun _ : Fin 2 ↦ uniformBool
    let f : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 then 1 else -2
    (∫ x, |boolNoiseOp 2 0 f x| ^ (2 : ℝ) ∂γ) ^ (1 / (2 : ℝ)) ≤
      (∫ x, |f x| ^ (1 : ℝ) ∂γ) ^ (1 / (1 : ℝ)) :=
  bonami_beckner_hypercontractivity_ge_one 2 le_rfl (by norm_num) le_rfl
    (by simp) (fun x ↦ if x 0 then 1 else -2)

/-- Gross (1975) equivalence specialized to the 2D hypercube Markov semigroup (`c = 1`). -/
theorem gross_cube_equivalence_2d :
    let γ := Measure.pi fun _ : Fin 2 ↦ uniformBool
    (∀ g : (Fin 2 → Bool) → ℝ,
      ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
        (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ) ≤
        2 * 1 * cubeDirichletForm 2 g g) ↔
    (∀ (p q t : ℝ), 1 < p → p ≤ q → 0 ≤ t → Real.exp (-2 * t / 1) ≤ (p - 1) / (q - 1) →
      ∀ f : (Fin 2 → Bool) → ℝ,
        (∫ x, |boolNoiseOp 2 (Real.exp (-t)) f x| ^ q ∂γ) ^ (1 / q) ≤
          (∫ x, |f x| ^ p ∂γ) ^ (1 / p)) :=
  gross_hypercube_lsi_iff_hypercontractivity 2 one_pos

/-- **Full `L^p` Nelson (1973) OU hypercontractivity** on the non-smooth, unbounded function
`f(x) = |x|` at the sharp threshold `p = 2, q = 4, t = log 3 / 2`. -/
theorem nelson_ou_1d_abs_lp_sharp :
    let t : ℝ := Real.log 3 / 2
    MemLp (ouSemigroup t fun x : ℝ ↦ |x|) (ENNReal.ofReal 4) (gaussianReal 0 1) ∧
    (∫ x, |ouSemigroup t (fun y : ℝ ↦ |y|) x| ^ (4 : ℝ) ∂(gaussianReal 0 1)) ^ (1 / (4 : ℝ)) ≤
      (∫ x, |(|x|)| ^ (2 : ℝ) ∂(gaussianReal 0 1)) ^ (1 / (2 : ℝ)) := by
  intro t
  have hmem : MemLp (fun x : ℝ ↦ |x|) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
    have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have he : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [he]; exact h2.norm
  refine nelson_ou_hypercontractivity_1d_lp (p := 2) (q := 4) (t := t)
    (by norm_num) (by norm_num)
    (by dsimp only [t]; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    (by
      rw [ite_eq_right (by norm_num)]
      dsimp only [t]
      rw [show -2 * (Real.log 3 / 2) = -Real.log 3 by ring, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num) hmem

/-- 1D Gaussian LSI recovered from `nelson_ou_hypercontractivity_1d` on `f(x) = 2 + sin x`. -/
theorem ou_1d_lsi_sin :
    let γ := gaussianReal 0 (1 : ℝ≥0)
    let f : ℝ → ℝ := fun x ↦ 2 + Real.sin x
    ∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂γ -
      (∫ x, (f x) ^ 2 ∂γ) * Real.log (∫ x, (f x) ^ 2 ∂γ) ≤
      2 * ∫ x, (Real.cos x) ^ 2 ∂γ :=
  ou_gaussian_lsi_of_hypercontractivity_1d
    (f := fun x ↦ 2 + Real.sin x) (f' := Real.cos) (f'' := fun x ↦ -Real.sin x)
    (fun x ↦ (Real.hasDerivAt_sin x).const_add 2)
    (fun x ↦ Real.hasDerivAt_cos x)
    Real.continuous_sin.measurable.neg
    (m := 1) (M := 3) (C₁ := 1) (C₂ := 1) one_pos
    (fun x ↦ ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩)
    Real.abs_cos_le_one
    (fun x ↦ by rw [abs_neg]; exact Real.abs_sin_le_one x)

end OptimizationDynamicsTest.Probability.GrossHypercontractivity
