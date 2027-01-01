/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GrossHypercontractivity
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Talagrand (1994), KKL (1988), and Friedgut (1998) Junta Theorems

Unconditional discrete hypercube analysis built directly on `GrossHypercontractivity.lean`
(`bonami_beckner_hypercontractivity`, `boolNoiseOp`, `walshChar`) ([kallenberg2021], Chapter 27):

1. **Walsh–Fourier Analysis, Discrete Derivatives, Influences & Boolean Poincaré:**
   - `uniformBoolPi`, `walshCoeff`, `boolVar`, `discreteDeriv`, `influence`, `totalInfluence`.
   - `walsh_expansion`, `walsh_parseval`, `walsh_plancherel`, `boolVar_eq_sum_nonempty`.
   - `walshCoeff_boolNoiseOp`, `walshCoeff_discreteDeriv`, `influence_eq_sum_mem`,
     `totalInfluence_eq_sum_card`, `boolean_poincare`.
2. **Hypercontractive `(p, 2)` Inequality & Dual Derivative Bound:**
   - `boolNoiseOp_l2_le_lp`: `‖T_ρ f‖₂ ≤ ‖f‖_p` for `1 ≤ p ≤ 2` and `0 ≤ ρ ≤ √(p - 1)`.
   - `dual_hypercontractive_deriv` & `dual_hypercontractive_deriv_bool`:
     `∑_{S ∋ i} (p - 1)^{|S| - 1} f̂(S)² ≤ ‖D_i f‖_p²`.
3. **Talagrand (1994) `L¹–L²` Variance Inequality:**
   - `talagrand_variance_ineq` (constant `4`, arbitrary `f : (Fin n → Bool) → ℝ`).
   - `talagrand_variance_ineq_bool` (constant `8`, `|f| = 1`) and
     `talagrand_variance_ineq_zero_one`.
4. **Kahn–Kalai–Linial (1988) Theorem:**
   - `kkl_total_influence_lower` and `kkl_max_influence` (constant `1 / 16`, all `n ≥ 1`).
5. **Friedgut (1998) Junta Theorem:**
   - `friedgut_junta` (`L²` junta approximation, `|J| ≤ exp(22 * I / ε)`) and
     `friedgut_junta_bool` (Boolean-valued `{-1, 1}` rounding corollary).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.GrossGaussianLSI
open OptimizationDynamics.Probability.GrossHypercontractivity
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamics.Probability.TalagrandKKLFriedgut

/-! ### 1. Walsh–Fourier Analysis, Discrete Derivatives, Influences & Poincaré -/

/-- Uniform probability measure on the discrete hypercube `Fin n → Bool`. -/
def uniformBoolPi (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ uniformBool

instance instIsProbabilityMeasureUniformBoolPi (n : ℕ) :
    IsProbabilityMeasure (uniformBoolPi n) := by
  have : IsProbabilityMeasure uniformBool := ⟨by
    simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  unfold uniformBoolPi; infer_instance

private lemma uniformBool_isProb : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma integral_uniformBool_eq' (h : Bool → ℝ) :
    ∫ b : Bool, h b ∂uniformBool = (h true + h false) / 2 := by
  rw [uniformBool, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma uniformBoolPi_singleton {n : ℕ} (x : Fin n → Bool) :
    uniformBoolPi n {x} = ((1 : ℝ≥0∞) / 2) ^ n := by
  have hs : ({x} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {x i} := by
    ext y; simp [funext_iff]
  rw [uniformBoolPi, hs, Measure.pi_pi]
  have h1 : ∀ b : Bool, uniformBool {b} = (1 : ℝ≥0∞) / 2 := fun b ↦ by
    cases b <;> simp [uniformBool, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  simp [h1]

private lemma integral_uniformBoolPi_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂(uniformBoolPi n) = ((1 : ℝ) / 2) ^ n * ∑ x : Fin n → Bool, g x := by
  rw [integral_fintype]
  · simp only [Measure.real, uniformBoolPi_singleton, ENNReal.toReal_pow, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, ← Finset.mul_sum]
  · exact Integrable.of_finite

/-- Walsh–Fourier coefficient `f̂(S) = 𝔼[f(x) χ_S(x)]`. -/
def walshCoeff (n : ℕ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∫ x, f x * walshChar S x ∂(uniformBoolPi n)

/-- Variance `Var(f) = 𝔼[(f(x) - 𝔼[f])²]` under `uniformBoolPi n`. -/
def boolVar (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂(uniformBoolPi n)) ^ 2 ∂(uniformBoolPi n)

/-- Discrete coordinate derivative `D_i f(x) = (f(x^{i↦false}) - f(x^{i↦true})) / 2`. -/
def discreteDeriv (n : ℕ) (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

/-- Coordinate influence `Inf_i(f) = 𝔼[(D_i f(x))²]`. -/
def influence (n : ℕ) (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∫ x, (discreteDeriv n i f x) ^ 2 ∂(uniformBoolPi n)

/-- Total influence `I(f) = ∑_i Inf_i(f)`. -/
def totalInfluence (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, influence n i f

lemma walshChar_empty {n : ℕ} (x : Fin n → Bool) : walshChar (∅ : Finset (Fin n)) x = 1 := by
  simp [walshChar]

lemma walshChar_abs_eq_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |walshChar S x| = 1 := by
  unfold walshChar
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ by cases x i <;> norm_num

lemma walshChar_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (walshChar S x) ^ 2 = 1 := by
  rw [← sq_abs, walshChar_abs_eq_one]; norm_num

lemma walshCoeff_empty {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    walshCoeff n f ∅ = ∫ x, f x ∂(uniformBoolPi n) := by
  simp [walshCoeff, walshChar_empty]

lemma walshChar_mul_self_eq_symmDiff {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    walshChar S x * walshChar S y = ∏ i ∈ S, if x i = y i then (1 : ℝ) else -1 := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> norm_num

/-- Orthonormality of Walsh–Fourier characters under `uniformBoolPi n`. -/
theorem walshChar_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    ∫ x, walshChar S x * walshChar T x ∂(uniformBoolPi n) = if S = T then 1 else 0 := by
  have := uniformBool_isProb
  let φ : Fin n → Bool → ℝ := fun i b ↦
    (if i ∈ S then (if b then (-1 : ℝ) else 1) else 1) *
    (if i ∈ T then (if b then (-1 : ℝ) else 1) else 1)
  have hsub : ∀ (x : Fin n → Bool) (U : Finset (Fin n)),
      walshChar U x = ∏ i : Fin n, if i ∈ U then (if x i then (-1 : ℝ) else 1) else 1 :=
    fun x U ↦ (Finset.prod_congr rfl fun i hi ↦ (ite_eq_left hi).symm).trans
      (Finset.prod_subset (Finset.subset_univ U) fun i _ hi ↦ ite_eq_right hi)
  have hp : (fun x : Fin n → Bool ↦ walshChar S x * walshChar T x) =
      fun x ↦ ∏ i : Fin n, φ i (x i) := funext fun x ↦ by
    rw [hsub x S, hsub x T, ← Finset.prod_mul_distrib]
  rw [uniformBoolPi, hp, integral_fintype_prod_eq_prod (f := φ)]
  have hfac : ∀ i : Fin n, ∫ b, φ i b ∂uniformBool = if (i ∈ S ↔ i ∈ T) then 1 else 0 := fun i ↦ by
    rw [integral_uniformBool_eq']
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [φ, hS, hT]
  simp_rw [hfac]
  by_cases hST : S = T
  · subst hST; simp
  · rw [ite_eq_right hST]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra h; push Not at h; exact hST (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma sum_walshChar_mul_eq {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S x * walshChar S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have hrew : ∀ S : Finset (Fin n),
      walshChar S x * walshChar S y = ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) :=
    fun S ↦ walshChar_mul_self_eq_symmDiff S x y
  simp_rw [hrew]
  have hsum : (∑ S : Finset (Fin n), ∏ i ∈ S, if x i = y i then (1 : ℝ) else -1) =
      ∏ i : Fin n, (1 + if x i = y i then (1 : ℝ) else -1) := by
    rw [show (∏ i : Fin n, (1 + if x i = y i then (1 : ℝ) else -1)) =
        ∏ i : Fin n, ((if x i = y i then (1 : ℝ) else -1) + 1) from
          Finset.prod_congr rfl fun _ _ ↦ add_comm _ _,
      Fintype.prod_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy; norm_num
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Exact Walsh–Fourier expansion** of every function `f : (Fin n → Bool) → ℝ`. -/
theorem walsh_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), walshCoeff n f S * walshChar S x := by
  simp_rw [walshCoeff, integral_uniformBoolPi_eq_sum]
  calc f x
      = ((1 : ℝ) / 2) ^ n * ∑ y : Fin n → Bool, f y * (if y = x then (2 : ℝ) ^ n else 0) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [show ((1 : ℝ) / 2) ^ n * (f x * (2 : ℝ) ^ n) = (((1 : ℝ) / 2) * 2) ^ n * f x by
          rw [mul_pow]; ring]
        norm_num
    _ = ((1 : ℝ) / 2) ^ n * ∑ y : Fin n → Bool, f y *
          ∑ S : Finset (Fin n), walshChar S y * walshChar S x := by
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [sum_walshChar_mul_eq]
    _ = ∑ S : Finset (Fin n),
          ((1 : ℝ) / 2) ^ n * (∑ y : Fin n → Bool, f y * walshChar S y) * walshChar S x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Plancherel identity** on `Fin n → Bool`. -/
theorem walsh_plancherel {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    ∫ x, f x * g x ∂(uniformBoolPi n) =
      ∑ S : Finset (Fin n), walshCoeff n f S * walshCoeff n g S := by
  have h1 : (fun x ↦ f x * g x) = fun x ↦
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (walshCoeff n f S * walshCoeff n g T) * (walshChar S x * walshChar T x) :=
    funext fun x ↦ by
      conv_lhs => rw [walsh_expansion f x, walsh_expansion g x]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by ring
  rw [h1, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul, walshChar_orthonormal]; simp

/-- **Parseval identity** on `Fin n → Bool`. -/
theorem walsh_parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ x, (f x) ^ 2 ∂(uniformBoolPi n) = ∑ S : Finset (Fin n), (walshCoeff n f S) ^ 2 := by
  simpa only [sq] using walsh_plancherel f f

lemma walshCoeff_of_expansion {n : ℕ} (a : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    walshCoeff n (fun x ↦ ∑ T : Finset (Fin n), a T * walshChar T x) S = a S := by
  unfold walshCoeff
  have hrew : (fun x ↦ (∑ T : Finset (Fin n), a T * walshChar T x) * walshChar S x) =
      fun x ↦ ∑ T : Finset (Fin n), a T * (walshChar T x * walshChar S x) :=
    funext fun x ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul, walshChar_orthonormal]; simp

/-- **Exact variance formula:** `Var(f) = ∑_{S ≠ ∅} f̂(S)²`. -/
theorem boolVar_eq_sum_nonempty {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolVar n f = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), (walshCoeff n f S) ^ 2 := by
  unfold boolVar
  set μ : ℝ := ∫ y, f y ∂(uniformBoolPi n)
  have hsub : ∫ x, (f x - μ) ^ 2 ∂(uniformBoolPi n) =
      ∫ x, (f x) ^ 2 ∂(uniformBoolPi n) - μ ^ 2 := by
    rw [show (fun x ↦ (f x - μ) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * μ * f x) + μ ^ 2 from
          funext fun x ↦ by ring,
      integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite (Integrable.of_finite),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; change ∫ x, (f x) ^ 2 ∂(uniformBoolPi n) - 2 * μ * μ +
      μ ^ 2 = _; ring
  rw [hsub, walsh_parseval, show μ = walshCoeff n f ∅ from (walshCoeff_empty f).symm,
    ← Finset.add_sum_erase Finset.univ (fun S ↦ (walshCoeff n f S) ^ 2) (Finset.mem_univ ∅)]
  ring

/-- **Walsh coefficients under noise:** `T_ρ f` multiplies `f̂(S)` by `ρ^|S|`. -/
theorem walshCoeff_boolNoiseOp {n : ℕ} {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1)
    (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    walshCoeff n (boolNoiseOp n ρ f) S = ρ ^ S.card * walshCoeff n f S := by
  have hT : boolNoiseOp n ρ f =
      fun x ↦ ∑ T : Finset (Fin n), (ρ ^ T.card * walshCoeff n f T) * walshChar T x :=
    funext fun x ↦ by
      conv_lhs => rw [show f = fun y ↦ ∑ T, walshCoeff n f T * walshChar T y from
        funext (walsh_expansion f)]
      unfold boolNoiseOp
      have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) ρ) := fun i ↦ ⟨by
        simp only [berBias, Measure.add_apply, Measure.smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          show (1 + ρ) / 2 + (1 - ρ) / 2 = 1 by ring]; norm_num⟩
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [integral_const_mul]
      have he := boolNoiseOp_walshChar hρ T x
      unfold boolNoiseOp at he; rw [he]; ring
  rw [hT, walshCoeff_of_expansion]

private lemma discreteDeriv_walshChar {n : ℕ} (i : Fin n) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    discreteDeriv n i (walshChar S) x = if i ∈ S then walshChar (S.erase i) x else 0 := by
  unfold discreteDeriv walshChar
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hrest : ∀ b : Bool,
        ∏ j ∈ S.erase i, (if Function.update x i b j then (-1 : ℝ) else 1) =
        ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := fun b ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi,
      hrest false, hrest true, Function.update_self, Function.update_self]
    norm_num
  · rw [ite_eq_right hi]
    have hsame : ∀ b : Bool, ∏ j ∈ S, (if Function.update x i b j then (-1 : ℝ) else 1) =
        ∏ j ∈ S, (if x j then (-1 : ℝ) else 1) := fun b ↦
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj))]
    rw [hsame false, hsame true]; ring

/-- **Walsh coefficients of discrete derivative `D_i f`**. -/
theorem walshCoeff_discreteDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (T : Finset (Fin n)) :
    walshCoeff n (discreteDeriv n i f) T =
      if i ∈ T then 0 else walshCoeff n f (insert i T) := by
  have hexp : discreteDeriv n i f =
      fun x ↦ ∑ U : Finset (Fin n),
        (if i ∈ U then 0 else walshCoeff n f (insert i U)) * walshChar U x := funext fun x ↦ by
    unfold discreteDeriv
    conv_lhs => rw [walsh_expansion f (Function.update x i false),
      walsh_expansion f (Function.update x i true)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    have hterm : ∀ S : Finset (Fin n),
        (walshCoeff n f S * walshChar S (Function.update x i false) -
          walshCoeff n f S * walshChar S (Function.update x i true)) / 2 =
        if i ∈ S then walshCoeff n f S * walshChar (S.erase i) x else 0 := fun S ↦ by
      have hd := discreteDeriv_walshChar i S x; unfold discreteDeriv at hd
      rw [show (walshCoeff n f S * walshChar S (Function.update x i false) -
            walshCoeff n f S * walshChar S (Function.update x i true)) / 2 =
          walshCoeff n f S * ((walshChar S (Function.update x i false) -
            walshChar S (Function.update x i true)) / 2) by ring, hd]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) ↦ i ∈ S)]
    have hrhs : ∑ U : Finset (Fin n),
          (if i ∈ U then 0 else walshCoeff n f (insert i U)) * walshChar U x =
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ i ∉ U),
          walshCoeff n f (insert i U) * walshChar U x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun U _ ↦ by by_cases hU : i ∈ U <;> simp [hU]
    rw [hrhs]; symm
    refine Finset.sum_nbij (fun U ↦ insert i U) ?_ ?_ ?_ ?_
    · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i U⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : i ∉ U₁ := (Finset.mem_filter.mp hU₁).2
      have h2 : i ∉ U₂ := (Finset.mem_filter.mp hU₂).2
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun S ↦ S.erase i) heq
    · intro S hS
      exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
        Finset.insert_erase (Finset.mem_filter.mp hS).2⟩
    · intro U hU; rw [Finset.erase_insert (Finset.mem_filter.mp hU).2]
  rw [hexp, walshCoeff_of_expansion]

/-- **Exact influence formula:** `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem influence_eq_sum_mem {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    influence n i f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), (walshCoeff n f S) ^ 2 := by
  unfold influence; rw [walsh_parseval]
  simp_rw [walshCoeff_discreteDeriv]
  rw [show (∑ T : Finset (Fin n),
        (if i ∈ T then (0 : ℝ) else walshCoeff n f (insert i T)) ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∉ T),
        (walshCoeff n f (insert i T)) ^ 2 by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : i ∈ T <;> simp [h]]
  refine Finset.sum_nbij (fun T ↦ insert i T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (Finset.mem_filter.mp hT₁).2; have h2 := (Finset.mem_filter.mp hT₂).2
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun S ↦ S.erase i) heq
  · intro S hS
    exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase (Finset.mem_filter.mp hS).2⟩
  · intro _ _; rfl

/-- **Exact total-influence formula:** `∑_i Inf_i(f) = ∑_S |S| f̂(S)²`. -/
theorem totalInfluence_eq_sum_card {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInfluence n f = ∑ S : Finset (Fin n), (S.card : ℝ) * (walshCoeff n f S) ^ 2 := by
  unfold totalInfluence
  simp_rw [influence_eq_sum_mem, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Boolean Poincaré / Efron–Stein inequality:** `Var(f) ≤ ∑_i Inf_i(f)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Efron–Stein / Poincaré inequality on the discrete hypercube)" (relation := adapted)]
theorem boolean_poincare {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolVar n f ≤ totalInfluence n f := by
  rw [boolVar_eq_sum_nonempty, totalInfluence_eq_sum_card]
  refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun S ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hc : (1 : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
  nlinarith [sq_nonneg (walshCoeff n f S)]

lemma discreteDeriv_abs_of_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1)
    (i : Fin n) (x : Fin n → Bool) :
    |discreteDeriv n i f x| = (discreteDeriv n i f x) ^ 2 := by
  have hval : ∀ y, f y = 1 ∨ f y = -1 := fun y ↦ abs_eq (by norm_num) |>.mp (hf y)
  unfold discreteDeriv
  rcases hval (Function.update x i false) with h0 | h0 <;>
    rcases hval (Function.update x i true) with h1 | h1 <;> rw [h0, h1] <;> norm_num

lemma boolVar_le_one_of_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1) :
    boolVar n f ≤ 1 := by
  have h := boolVar_eq_sum_nonempty f
  have hpar := walsh_parseval f
  have h1 : ∫ x, (f x) ^ 2 ∂(uniformBoolPi n) = 1 := by
    have : ∀ x, (f x) ^ 2 = 1 := fun x ↦ by rw [← sq_abs, hf x]; norm_num
    simp [this]
  rw [h1] at hpar; rw [h, hpar]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

lemma influence_le_one_of_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1)
    (i : Fin n) : influence n i f ≤ 1 := by
  rw [influence_eq_sum_mem]
  have hpar := walsh_parseval f
  have h1 : ∫ x, (f x) ^ 2 ∂(uniformBoolPi n) = 1 := by
    have : ∀ x, (f x) ^ 2 = 1 := fun x ↦ by rw [← sq_abs, hf x]; norm_num
    simp [this]
  rw [h1] at hpar; rw [hpar]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

lemma influence_eq_prob_ne {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1)
    (i : Fin n) :
    influence n i f =
      (uniformBoolPi n).real {x | f x ≠ f (Function.update x i (!x i))} := by
  unfold influence
  have hval : ∀ y, f y = 1 ∨ f y = -1 := fun y ↦ (abs_eq (by norm_num)).mp (hf y)
  have hind : (fun x ↦ (discreteDeriv n i f x) ^ 2) =
      Set.indicator {x | f x ≠ f (Function.update x i (!x i))} (fun _ ↦ (1 : ℝ)) :=
    funext fun x ↦ by
      have hne : (f x ≠ f (Function.update x i (!x i))) ↔
          f (Function.update x i false) ≠ f (Function.update x i true) := by
        cases hxi : x i
        · rw [show Function.update x i false = x by
            rw [← hxi]; exact Function.update_eq_self i x]; simp
        · rw [show Function.update x i true = x by
            rw [← hxi]; exact Function.update_eq_self i x]; simp [ne_comm]
      by_cases h : f x ≠ f (Function.update x i (!x i))
      · rw [Set.indicator_of_mem h]
        have hfne := hne.mp h
        unfold discreteDeriv
        rcases hval (Function.update x i false) with h0 | h0 <;>
          rcases hval (Function.update x i true) with h1 | h1 <;> rw [h0, h1] at hfne ⊢
        · exact absurd rfl hfne
        · norm_num
        · norm_num
        · exact absurd rfl hfne
      · rw [Set.indicator_of_notMem h]
        have hfeq : f (Function.update x i false) = f (Function.update x i true) :=
          not_ne_iff.mp (mt hne.mpr h)
        unfold discreteDeriv; rw [hfeq]; ring
  rw [hind, integral_indicator (Set.toFinite _).measurableSet,
    setIntegral_const, smul_eq_mul, mul_one]

/-! ### 2. Hypercontractive `(p, 2)` Bound & Dual Derivative Inequality -/

/-- **Hypercontractive `(p, 2)` inequality:** for `1 ≤ p ≤ 2` and `0 ≤ ρ ≤ √(p - 1)`,
`(∫ (T_ρ f)²)^{1/2} ≤ (∫ |f|^p)^{1/p}`. -/
theorem boolNoiseOp_l2_le_lp {n : ℕ} {p ρ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (p - 1)) (f : (Fin n → Bool) → ℝ) :
    (∫ x, (boolNoiseOp n ρ f x) ^ 2 ∂(uniformBoolPi n)) ^ (1 / (2 : ℝ)) ≤
      (∫ x, |f x| ^ p ∂(uniformBoolPi n)) ^ (1 / p) := by
  by_cases hp_eq : p = 1
  · subst hp_eq
    have hρz : ρ = 0 := le_antisymm (by simpa using hρ) hρ0
    subst hρz
    have hT : ∀ x, boolNoiseOp n 0 f x = ∫ y, f y ∂(uniformBoolPi n) := fun x ↦ by
      rw [walsh_expansion (boolNoiseOp n 0 f) x]
      simp_rw [walshCoeff_boolNoiseOp (by norm_num : (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)]
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [walshCoeff_empty, walshChar_empty]
      · intro S _ hS
        simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hT, integral_const, probReal_univ, one_smul, Real.rpow_one, one_div_one]
    have hsq : ((∫ y, f y ∂(uniformBoolPi n)) ^ 2) ^ (1 / (2 : ℝ)) =
        |∫ y, f y ∂(uniformBoolPi n)| := by
      rw [← sq_abs, ← Real.rpow_natCast |∫ y, f y ∂(uniformBoolPi n)| 2,
        ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [hsq, Real.rpow_one]; exact abs_integral_le_integral_abs
  · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
    have hbb := bonami_beckner_hypercontractivity n hp_gt hp2 hρ0
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hρ) f
    refine hbb.trans_eq' (congrArg (· ^ (1 / (2 : ℝ))) (integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs])))

/-- **Dual hypercontractive derivative bound:** for `1 < p ≤ 2`,
`∑_{S ∋ i} (p - 1)^{|S| - 1} f̂(S)² ≤ (∫ |D_i f|^p)^{2 / p}`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dual hypercontractive derivative inequality on the hypercube)" (relation := adapted)]
theorem dual_hypercontractive_deriv {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
        (p - 1) ^ (S.card - 1) * (walshCoeff n f S) ^ 2 ≤
      (∫ x, |discreteDeriv n i f x| ^ p ∂(uniformBoolPi n)) ^ (2 / p) := by
  let ρ : ℝ := Real.sqrt (p - 1)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hρ_bd : -1 ≤ ρ ∧ ρ ≤ 1 := ⟨by linarith, hρ1⟩
  have hhc := boolNoiseOp_l2_le_lp hp1.le hp2 hρ0 le_rfl (discreteDeriv n i f)
  have hsq := pow_le_pow_left₀ (by positivity) hhc 2
  have hl_eq : ((∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n)) ^
      (1 / (2 : ℝ))) ^ 2 =
      ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hr_eq : ((∫ x, |discreteDeriv n i f x| ^ p ∂(uniformBoolPi n)) ^ (1 / p)) ^ 2 =
      (∫ x, |discreteDeriv n i f x| ^ p ∂(uniformBoolPi n)) ^ (2 / p) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    congr 1; push_cast; ring
  rw [hl_eq, hr_eq] at hsq
  refine hsq.trans_eq' ?_
  rw [walsh_parseval]
  simp_rw [walshCoeff_boolNoiseOp hρ_bd, walshCoeff_discreteDeriv]
  rw [show (∑ T : Finset (Fin n),
        (ρ ^ T.card * if i ∈ T then (0 : ℝ) else walshCoeff n f (insert i T)) ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∉ T),
        (p - 1) ^ T.card * (walshCoeff n f (insert i T)) ^ 2 by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : i ∈ T
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h, mul_pow, ← pow_mul, mul_comm T.card 2, pow_mul,
        Real.sq_sqrt (by linarith : 0 ≤ p - 1)]]
  refine Finset.sum_nbij (fun T ↦ insert i T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (Finset.mem_filter.mp hT₁).2; have h2 := (Finset.mem_filter.mp hT₂).2
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun S ↦ S.erase i) heq
  · intro S hS
    exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase (Finset.mem_filter.mp hS).2⟩
  · intro T hT
    rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2, Nat.add_sub_cancel]

/-- Boolean `{-1, 1}` specialization of `dual_hypercontractive_deriv`. -/
theorem dual_hypercontractive_deriv_bool {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (i : Fin n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
        (p - 1) ^ (S.card - 1) * (walshCoeff n f S) ^ 2 ≤
      (influence n i f) ^ (2 / p) := by
  refine (dual_hypercontractive_deriv hp1 hp2 i f).trans_eq ?_
  congr 1; unfold influence
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h := discreteDeriv_abs_of_bool hf i x
  by_cases hz : discreteDeriv n i f x = 0
  · simp [hz, Real.zero_rpow (by linarith : p ≠ 0)]
  · have h1 : |discreteDeriv n i f x| = 1 := by
      have ha : 0 < |discreteDeriv n i f x| := abs_pos.mpr hz
      have hsq : |discreteDeriv n i f x| ^ 2 = |discreteDeriv n i f x| := by
        rw [sq_abs]; exact h.symm
      nlinarith
    rw [h1, Real.one_rpow, ← sq_abs, h1]; norm_num

/-! ### 3. Talagrand (1994) `L¹–L²` Variance Inequality -/

private lemma lp_sq_le_l2_sq_mul_ratio {n : ℕ} (g : (Fin n → Bool) → ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hl1_pos : 0 < ∫ x, |g x| ∂(uniformBoolPi n)) :
    let l1 := ∫ x, |g x| ∂(uniformBoolPi n)
    let l2sq := ∫ x, (g x) ^ 2 ∂(uniformBoolPi n)
    let l2 := Real.sqrt l2sq
    (∫ x, |g x| ^ (1 + ρ ^ 2) ∂(uniformBoolPi n)) ^ (2 / (1 + ρ ^ 2)) ≤
      l2sq * (l1 / l2) ^ (1 - ρ) := by
  intro l1 l2sq l2
  have hcs : l1 ≤ l2 := by
    have hsq : l1 ^ 2 ≤ l2sq := by
      have h := (convexOn_pow 2).map_integral_le
        (continuous_pow 2).continuousOn isClosed_Ici
        (ae_of_all _ fun x ↦ abs_nonneg (g x)) (Integrable.of_finite (μ := uniformBoolPi n))
        (Integrable.of_finite (μ := uniformBoolPi n))
      refine h.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_def]; exact sq_abs (g x)))
    exact (Real.le_sqrt (le_of_lt hl1_pos) (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hsq
  have hl2_pos : 0 < l2 := lt_of_lt_of_le hl1_pos hcs
  have hl2sq_pos : 0 < l2sq := by
    have : 0 ≤ l2sq := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← Real.sq_sqrt this]; exact sq_pos_of_pos hl2_pos
  have hr_pos : 0 < l1 / l2 := div_pos hl1_pos hl2_pos
  have hr_le1 : l1 / l2 ≤ 1 := (div_le_one hl2_pos).mpr hcs
  by_cases hρeq : ρ = 1
  · subst hρeq
    have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
    rw [h2, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]))
  · have hρlt : ρ < 1 := lt_of_le_of_ne hρ1 hρeq
    set p : ℝ := 1 + ρ ^ 2
    have hp1 : 1 < p := by dsimp only [p]; nlinarith
    have hp2 : p < 2 := by dsimp only [p]; nlinarith
    set a : ℝ := 1 / (2 - p)
    set b : ℝ := 1 / (p - 1)
    have hab : a.HolderConjugate b :=
      (Real.holderConjugate_iff).mpr
        ⟨(one_lt_div (by linarith)).mpr (by linarith), by dsimp only [a, b]; field_simp; ring⟩
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := uniformBoolPi n) hab
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg (g x)) (2 - p))
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg (g x)) (2 * (p - 1)))
      MemLp.of_discrete MemLp.of_discrete
    have hprod_eq : ∀ x, |g x| ^ (2 - p) * |g x| ^ (2 * (p - 1)) = |g x| ^ p := fun x ↦ by
      rw [← Real.rpow_add' (abs_nonneg (g x)) (by linarith)]; congr 1; ring
    have ha_eq : ∀ x, (|g x| ^ (2 - p)) ^ a = |g x| := fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg (g x)), show (2 - p) * a = 1 by
        dsimp only [a]; field_simp [(by linarith : 2 - p ≠ 0)], Real.rpow_one]
    have hb_eq : ∀ x, (|g x| ^ (2 * (p - 1))) ^ b = (g x) ^ 2 := fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg (g x)), show 2 * (p - 1) * b = 2 by
        dsimp only [b]; field_simp [(by linarith : p - 1 ≠ 0)],
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp_rw [hprod_eq, ha_eq, hb_eq] at hhold
    simp only [a, b, one_div_one_div] at hhold
    have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hhold
      (by positivity : 0 ≤ 2 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hl1_pos.le _) (Real.rpow_nonneg hl2sq_pos.le _),
      ← Real.rpow_mul hl1_pos.le, ← Real.rpow_mul hl2sq_pos.le] at hpow
    refine hpow.trans ?_
    have hr_rew : l1 ^ ((2 - p) * (2 / p)) * l2sq ^ ((p - 1) * (2 / p)) =
        l2sq * (l1 / l2) ^ (2 * (2 - p) / p) := by
      have hl2_eq : l2sq = l2 ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt hl2sq_pos.le]
      rw [hl2_eq, Real.div_rpow hl1_pos.le hl2_pos.le,
        ← Real.rpow_mul hl2_pos.le,
        div_eq_mul_inv (l1 ^ (2 * (2 - p) / p)) (l2 ^ (2 * (2 - p) / p)),
        ← Real.rpow_neg hl2_pos.le]
      rw [show l2 ^ (2 : ℝ) * (l1 ^ (2 * (2 - p) / p) * l2 ^ (-(2 * (2 - p) / p))) =
          l1 ^ (2 * (2 - p) / p) * (l2 ^ (2 : ℝ) * l2 ^ (-(2 * (2 - p) / p))) by ring,
        ← Real.rpow_add hl2_pos]
      congr 1
      · congr 1; ring
      · congr 1; field_simp [(by linarith : p ≠ 0)]; ring
    rw [hr_rew]
    refine mul_le_mul_of_nonneg_left ?_ hl2sq_pos.le
    refine Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 ?_
    have h1 : 1 - ρ ≤ 2 - p := by dsimp only [p]; nlinarith
    have h2 : 2 - p ≤ 2 * (2 - p) / p := by
      rw [le_div_iff₀ (by linarith : 0 < p)]; nlinarith
    linarith

private lemma talagrand_integral_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ ρ in (0 : ℝ)..1, r ^ (1 - ρ) ≤ 2 / (1 + Real.log (1 / r)) := by
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
  have hc : ∀ ρ : ℝ, r ^ (1 - ρ) = Real.exp (-Real.log (1 / r) * (1 - ρ)) := fun ρ ↦ by
    rw [Real.rpow_def_of_pos hr0, one_div, Real.log_inv]; congr 1; ring
  have hle1 : ∫ ρ in (0 : ℝ)..1, r ^ (1 - ρ) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on (by norm_num)
      ((Real.continuous_const_rpow hr0.ne').comp (continuous_const.sub continuous_id)
        |>.intervalIntegrable _ _)
      intervalIntegrable_const fun ρ hρ ↦ by
        exact Real.rpow_le_one hr0.le hr1 (by change 0 ≤ 1 - ρ; linarith [hρ.2])).trans_eq
      (by simp)
  by_cases hL : Real.log (1 / r) ≤ 1
  · exact hle1.trans (by rw [le_div_iff₀ (by linarith)]; linarith)
  · push Not at hL
    set L : ℝ := Real.log (1 / r)
    have hLp : 0 < L := lt_trans zero_lt_one hL
    have heval : ∫ ρ in (0 : ℝ)..1, r ^ (1 - ρ) = (1 - Real.exp (-L)) / L := by
      simp_rw [hc]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun ρ : ℝ ↦ Real.exp (-L * (1 - ρ)) / L)
        (f' := fun ρ : ℝ ↦ Real.exp (-L * (1 - ρ)))
        (fun ρ _ ↦ (((((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul
          (-L)).exp).div_const L).congr_deriv (by
            change Real.exp (-L * (1 - ρ)) * (-L * (0 - 1)) / L = Real.exp (-L * (1 - ρ))
            field_simp [hLp.ne']; ring))
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      simpa [sub_div] using hftc
    have hleL : ∫ ρ in (0 : ℝ)..1, r ^ (1 - ρ) ≤ 1 / L := by
      rw [heval]; exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-L)]) hLp.le
    exact hleL.trans (by rw [div_le_div_iff₀ hLp (by linarith)]; linarith)

/-- **Talagrand (1994) `L¹–L²` Variance Inequality** (universal constant `C = 4`, arbitrary
`f : (Fin n → Bool) → ℝ`, zero smoothness or `{-1, 1}` assumption; handles `D_i f = 0` cleanly).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Talagrand L¹–L² variance inequality on the discrete hypercube)"
  (relation := adapted)]
theorem talagrand_variance_ineq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolVar n f ≤ 4 * ∑ i : Fin n,
      influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
        ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n))) := by
  have hvar_int : boolVar n f ≤
      2 * ∑ i : Fin n, ∫ ρ in (0 : ℝ)..1,
        ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) := by
    have hcoord : ∀ i : Fin n,
        ∫ ρ in (0 : ℝ)..1,
          ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
          (walshCoeff n f S) ^ 2 / (2 * (S.card : ℝ) - 1) := fun i ↦ by
      have hcongr : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1,
          ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) =
          ∑ T : Finset (Fin n),
            (walshCoeff n (discreteDeriv n i f) T) ^ 2 * ρ ^ (2 * T.card) := fun ρ hρ ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
        rw [walsh_parseval]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [walshCoeff_boolNoiseOp ⟨by linarith [hρ.1], hρ.2⟩, mul_pow, ← pow_mul,
          mul_comm T.card 2]; ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_finsetSum fun _ _ ↦
          ((continuous_pow _).const_mul _).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero, walshCoeff_discreteDeriv]
      rw [show (∑ T : Finset (Fin n),
            (if i ∈ T then (0 : ℝ) else walshCoeff n f (insert i T)) ^ 2 *
              (1 / ((2 * T.card : ℕ) + 1 : ℝ))) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∉ T),
            (walshCoeff n f (insert i T)) ^ 2 / (2 * (T.card : ℝ) + 1) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases h : i ∈ T <;> simp [h, div_eq_mul_inv]]
      refine Finset.sum_nbij (fun T ↦ insert i T) ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (Finset.mem_filter.mp hT₁).2; have h2 := (Finset.mem_filter.mp hT₂).2
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun S ↦ S.erase i) heq
      · intro S hS
        exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
          Finset.insert_erase (Finset.mem_filter.mp hS).2⟩
      · intro T hT
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2]; push_cast; ring
    simp_rw [hcoord, Finset.sum_filter]
    rw [Finset.sum_comm, boolVar_eq_sum_nonempty]
    have hsum : (∑ S : Finset (Fin n), ∑ i : Fin n,
          if i ∈ S then (walshCoeff n f S) ^ 2 / (2 * (S.card : ℝ) - 1) else 0) =
        ∑ S : Finset (Fin n), (S.card : ℝ) * ((walshCoeff n f S) ^ 2 / (2 * (S.card : ℝ) - 1)) :=
      Finset.sum_congr rfl fun S _ ↦ by simp [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, Finset.mul_sum]
    have hterm : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (walshCoeff n f S) ^ 2 ≤
          2 * ((S.card : ℝ) * ((walshCoeff n f S) ^ 2 / (2 * (S.card : ℝ) - 1))) := fun S hS ↦ by
      have hc : (1 : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
      have hd : 0 < 2 * (S.card : ℝ) - 1 := by linarith
      rw [show 2 * ((S.card : ℝ) * ((walshCoeff n f S) ^ 2 / (2 * (S.card : ℝ) - 1))) =
          (2 * (S.card : ℝ) / (2 * (S.card : ℝ) - 1)) * (walshCoeff n f S) ^ 2 by ring]
      nlinarith [(one_le_div hd).mpr (by linarith : 2 * (S.card : ℝ) - 1 ≤ 2 * (S.card : ℝ)),
        sq_nonneg (walshCoeff n f S)]
    refine (Finset.sum_le_sum hterm).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun S ↦ by
      by_cases hS : S = ∅
      · subst hS; simp
      · have hc : (1 : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (sq_nonneg _) (by linarith)))
  have hterm_bd : ∀ i : Fin n,
      ∫ ρ in (0 : ℝ)..1,
        ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) ≤
      2 * (influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
        ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n)))) := fun i ↦ by
    set g := discreteDeriv n i f
    set l1 := ∫ x, |g x| ∂(uniformBoolPi n)
    set l2sq := influence n i f
    set l2 := Real.sqrt l2sq
    by_cases hz : l1 = 0
    · have hg0 : ∀ x, g x = 0 := fun x ↦ by
        have hz' : ∫ y, |g y| ∂(uniformBoolPi n) = 0 := hz
        rw [integral_uniformBoolPi_eq_sum] at hz'
        have hpos : 0 < ((1 : ℝ) / 2) ^ n := by positivity
        have hsum0 : ∑ y : Fin n → Bool, |g y| = 0 := by nlinarith
        exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0
          x (Finset.mem_univ x))
      have hT0 : ∀ ρ x, boolNoiseOp n ρ g x = 0 := fun ρ x ↦ by
        unfold boolNoiseOp; simp [hg0]
      have hl20 : l2sq = 0 := by
        dsimp only [l2sq]; unfold influence
        change ∫ x, (g x) ^ 2 ∂(uniformBoolPi n) = 0; simp [hg0]
      simp [hT0, hl20]
    · have hl1_pos : 0 < l1 := lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm hz)
      have hcs : l1 ≤ l2 := by
        have hsq : l1 ^ 2 ≤ l2sq := by
          have h := (convexOn_pow 2).map_integral_le
            (continuous_pow 2).continuousOn isClosed_Ici
            (ae_of_all _ fun x ↦ abs_nonneg (g x)) (Integrable.of_finite (μ := uniformBoolPi n))
            (Integrable.of_finite (μ := uniformBoolPi n))
          refine h.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [Function.comp_def]; exact sq_abs (g x)))
        exact (Real.le_sqrt hl1_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hsq
      have hl2_pos : 0 < l2 := lt_of_lt_of_le hl1_pos hcs
      have hr0 : 0 < l1 / l2 := div_pos hl1_pos hl2_pos
      have hr1 : l1 / l2 ≤ 1 := (div_le_one hl2_pos).mpr hcs
      have hint_l : IntervalIntegrable
          (fun ρ : ℝ ↦ ∫ x, (boolNoiseOp n ρ g x) ^ 2 ∂(uniformBoolPi n)) volume 0 1 := by
        have heq : Set.EqOn
            (fun ρ : ℝ ↦ ∫ x, (boolNoiseOp n ρ g x) ^ 2 ∂(uniformBoolPi n))
            (fun ρ : ℝ ↦ ∑ T : Finset (Fin n), (walshCoeff n g T) ^ 2 * ρ ^ (2 * T.card))
            (Set.uIcc 0 1) := fun ρ hρ ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
          dsimp only; rw [walsh_parseval]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [walshCoeff_boolNoiseOp ⟨by linarith [hρ.1], hρ.2⟩, mul_pow, ← pow_mul,
            mul_comm T.card 2]; ring
        exact ((continuous_finsetSum Finset.univ fun _ _ ↦
          (continuous_pow _).const_mul _).intervalIntegrable 0 1).congr
          (heq.symm.mono Set.uIoc_subset_uIcc)
      have hint_r : IntervalIntegrable (fun ρ : ℝ ↦ l2sq * (l1 / l2) ^ (1 - ρ)) volume 0 1 :=
        (((Real.continuous_const_rpow hr0.ne').comp (continuous_const.sub continuous_id)).const_mul
          l2sq).intervalIntegrable 0 1
      have hmono : ∫ ρ in (0 : ℝ)..1, ∫ x, (boolNoiseOp n ρ g x) ^ 2 ∂(uniformBoolPi n) ≤
          ∫ ρ in (0 : ℝ)..1, l2sq * (l1 / l2) ^ (1 - ρ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_l hint_r fun ρ hρ ↦ ?_
        by_cases hρz : ρ = 0
        · subst hρz; have h1 := boolNoiseOp_l2_le_lp (p := 1) (ρ := 0) le_rfl (by norm_num)
            le_rfl (by simp) g
          have hs := pow_le_pow_left₀ (by positivity) h1 2
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
            show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, one_div_one,
            Real.rpow_one] at hs
          refine hs.trans ?_
          rw [sub_zero, Real.rpow_one]
          have : l1 ^ 2 = l2sq * (l1 / l2) * (l1 / l2) := by
            rw [show l2sq = l2 ^ 2 from (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm]
            field_simp [hl2_pos.ne']
          have hle_mul : l2sq * (l1 / l2) * (l1 / l2) ≤ l2sq * (l1 / l2) * 1 :=
            mul_le_mul_of_nonneg_left hr1 (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hr0.le)
          simp_rw [Real.rpow_one] at hs ⊢
          linarith
        · have hρp : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρz)
          have hp1 : 1 ≤ 1 + ρ ^ 2 := by nlinarith
          have hp2 : 1 + ρ ^ 2 ≤ 2 := by nlinarith [hρ.2]
          have hhc := boolNoiseOp_l2_le_lp (p := 1 + ρ ^ 2) (ρ := ρ) hp1 hp2 hρp.le
            (by rw [show 1 + ρ ^ 2 - 1 = ρ ^ 2 by ring, Real.sqrt_sq hρp.le]) g
          have hsq := pow_le_pow_left₀ (by positivity) hhc 2
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
            show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
            show (1 / (1 + ρ ^ 2)) * (2 : ℕ) = 2 / (1 + ρ ^ 2) by push_cast; ring] at hsq
          exact hsq.trans (lp_sq_le_l2_sq_mul_ratio g hρp hρ.2 hl1_pos)
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const_mul]
      have hlog_eq : Real.log (1 / (l1 / l2)) = Real.log (l2 / l1) := by
        rw [one_div, inv_div]
      calc l2sq * ∫ ρ in (0 : ℝ)..1, (l1 / l2) ^ (1 - ρ)
          ≤ l2sq * (2 / (1 + Real.log (1 / (l1 / l2)))) :=
            mul_le_mul_of_nonneg_left (talagrand_integral_bound hr0 hr1)
              (integral_nonneg fun _ ↦ sq_nonneg _)
        _ = 2 * (l2sq / (1 + Real.log (l2 / l1))) := by rw [hlog_eq]; ring
  calc boolVar n f
      ≤ 2 * ∑ i : Fin n, ∫ ρ in (0 : ℝ)..1,
          ∫ x, (boolNoiseOp n ρ (discreteDeriv n i f) x) ^ 2 ∂(uniformBoolPi n) := hvar_int
    _ ≤ 2 * ∑ i : Fin n, 2 * (influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
          ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_bd i) (by norm_num)
    _ = 4 * ∑ i : Fin n, influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
          ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n))) := by
        rw [← Finset.mul_sum]; ring

/-- **Talagrand (1994) variance inequality for `{-1, 1}`-valued Boolean functions** (`C = 8`).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Talagrand variance inequality for Boolean functions)" (relation := adapted)]
theorem talagrand_variance_ineq_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1) :
    boolVar n f ≤
      8 * ∑ i : Fin n, influence n i f / (1 + Real.log (1 / influence n i f)) := by
  refine (talagrand_variance_ineq f).trans ?_
  have hle : ∀ i : Fin n,
      influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
        ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n))) ≤
      2 * (influence n i f / (1 + Real.log (1 / influence n i f))) := fun i ↦ by
    by_cases hz : influence n i f = 0
    · simp [hz]
    · have hp : 0 < influence n i f :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hz)
      have hle1 : influence n i f ≤ 1 := influence_le_one_of_bool hf i
      have hl1 : ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n) = influence n i f :=
        integral_congr_ae (ae_of_all _ fun x ↦ discreteDeriv_abs_of_bool hf i x)
      rw [hl1]
      have hlog : Real.log (Real.sqrt (influence n i f) / influence n i f) =
          Real.log (1 / influence n i f) / 2 := by
        have hsq : Real.sqrt (influence n i f) / influence n i f =
            (1 / influence n i f) ^ (1 / (2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow,
            show (influence n i f) ^ (1 / (2 : ℝ)) / influence n i f =
              (influence n i f) ^ (1 / (2 : ℝ) - 1) by
              rw [Real.rpow_sub hp, Real.rpow_one],
            show (1 / (2 : ℝ)) - 1 = -(1 / (2 : ℝ)) by norm_num, Real.rpow_neg hp.le,
            ← Real.inv_rpow hp.le]; simp only [one_div]
        rw [hsq, Real.log_rpow (div_pos one_pos hp)]; ring
      rw [hlog]
      have hL : 0 ≤ Real.log (1 / influence n i f) :=
        Real.log_nonneg ((one_le_div hp).mpr hle1)
      have hden : 1 + Real.log (1 / influence n i f) ≠ 0 := by linarith
      rw [show 2 * (influence n i f / (1 + Real.log (1 / influence n i f))) =
          influence n i f / ((1 + Real.log (1 / influence n i f)) / 2) by
        field_simp [hden]]
      exact div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
  calc 4 * ∑ i : Fin n, influence n i f / (1 + Real.log (Real.sqrt (influence n i f) /
          ∫ x, |discreteDeriv n i f x| ∂(uniformBoolPi n)))
      ≤ 4 * ∑ i : Fin n, 2 * (influence n i f / (1 + Real.log (1 / influence n i f))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by norm_num)
    _ = 8 * ∑ i : Fin n, influence n i f / (1 + Real.log (1 / influence n i f)) := by
        rw [← Finset.mul_sum]; ring

/-- **Talagrand (1994) variance inequality for `{0, 1}`-valued Boolean functions**. -/
theorem talagrand_variance_ineq_zero_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    boolVar n f ≤
      8 * ∑ i : Fin n, influence n i f / (1 + Real.log (1 / (4 * influence n i f))) := by
  let g : (Fin n → Bool) → ℝ := fun x ↦ 2 * f x - 1
  have hg : ∀ x, |g x| = 1 := fun x ↦ by
    rcases hf x with h | h <;> (simp [g, h]; try norm_num)
  have hvar : boolVar n g = 4 * boolVar n f := by
    unfold boolVar
    have hmean : ∫ y, g y ∂(uniformBoolPi n) = 2 * (∫ y, f y ∂(uniformBoolPi n)) - 1 := by
      dsimp only [g]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
        integral_const]; simp
    rw [hmean, show (fun x ↦ (g x - (2 * ∫ y, f y ∂(uniformBoolPi n) - 1)) ^ 2) =
        fun x ↦ 4 * (f x - ∫ y, f y ∂(uniformBoolPi n)) ^ 2 from funext fun x ↦ by
      dsimp only [g]; ring, integral_const_mul]
  have hinf : ∀ i : Fin n, influence n i g = 4 * influence n i f := fun i ↦ by
    unfold influence
    rw [show (fun x ↦ (discreteDeriv n i g x) ^ 2) =
        fun x ↦ 4 * (discreteDeriv n i f x) ^ 2 from funext fun x ↦ by
      unfold discreteDeriv; dsimp only [g]; ring, integral_const_mul]
  have h := talagrand_variance_ineq_bool hg
  rw [hvar] at h; simp_rw [hinf] at h
  have hrhs : 8 * ∑ i : Fin n, (4 * influence n i f) /
        (1 + Real.log (1 / (4 * influence n i f))) =
      4 * (8 * ∑ i : Fin n, influence n i f / (1 + Real.log (1 / (4 * influence n i f)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! ### 4. Kahn–Kalai–Linial (1988) Theorem -/

/-- **KKL total-influence lower bound:** for `n ≥ 1`, `|f| = 1`, `Var(f) > 0`, and
`M = max_i Inf_i(f)`, `(1 / 8) * Var(f) * (1 + log(1 / M)) ≤ totalInfluence n f`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (KKL total-influence lower bound on the discrete hypercube)" (relation := adapted)]
theorem kkl_total_influence_lower {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, |f x| = 1) (hvar : 0 < boolVar n f) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne fun i ↦ influence n i f
    (1 / 8) * boolVar n f * (1 + Real.log (1 / M)) ≤ totalInfluence n f := by
  intro hne M
  have hM_le1 : M ≤ 1 := Finset.sup'_le hne _ fun i _ ↦ influence_le_one_of_bool hf i
  have hM_pos : 0 < M := by
    by_contra h
    push Not at h
    have hsum0 : totalInfluence n f = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm
        ((Finset.le_sup' (fun j ↦ influence n j f) (Finset.mem_univ i)).trans h)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [boolean_poincare f]
  have htal := talagrand_variance_ineq_bool hf
  have hsum_le : ∑ i : Fin n, influence n i f / (1 + Real.log (1 / influence n i f)) ≤
      totalInfluence n f / (1 + Real.log (1 / M)) := by
    unfold totalInfluence; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hz : influence n i f = 0
    · simp [hz]
    · have hp : 0 < influence n i f :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hz)
      have hleM : influence n i f ≤ M :=
        Finset.le_sup' (fun j ↦ influence n j f) (Finset.mem_univ i)
      refine div_le_div_of_nonneg_left hp.le ?_ ?_
      · linarith [Real.log_nonneg ((one_le_div hM_pos).mpr hM_le1)]
      · linarith [Real.log_le_log (div_pos one_pos hM_pos)
          (div_le_div_of_nonneg_left zero_le_one hp hleM)]
  have hden : 0 < 1 + Real.log (1 / M) := by
    linarith [Real.log_nonneg ((one_le_div hM_pos).mpr hM_le1)]
  have h1 : boolVar n f ≤ 8 * (totalInfluence n f / (1 + Real.log (1 / M))) :=
    htal.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
  rw [mul_div_assoc', le_div_iff₀ hden] at h1; linarith

/-- **Kahn–Kalai–Linial (1988) Max-Influence Theorem:** for ALL `n ≥ 1` and ALL `f : (Fin n → Bool)
→ {-1, 1}`, there exists a coordinate `i` with `(1 / 16) * Var(f) * (log n / n) ≤ Inf_i(f)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Kahn–Kalai–Linial max-influence theorem)" (relation := adapted)]
theorem kkl_max_influence {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1) :
    ∃ i : Fin n, (1 / 16) * boolVar n f * (Real.log n / n) ≤ influence n i f := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ influence n i f
  refine ⟨i₀, ?_⟩
  set M : ℝ := Finset.univ.sup' hne fun i ↦ influence n i f
  rw [← hi₀]
  by_cases hvar0 : boolVar n f = 0
  · rw [hvar0]; simp only [mul_zero, zero_mul]
    exact Finset.le_sup' (fun i ↦ influence n i f) (Finset.mem_univ ⟨0, hn⟩)
      |> le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hvar_p : 0 < boolVar n f :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hvar0)
    have hvar1 : boolVar n f ≤ 1 := boolVar_le_one_of_bool hf
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlow := kkl_total_influence_lower hn hf hvar_p
    have htot_le : totalInfluence n f ≤ (n : ℝ) * M := by
      unfold totalInfluence
      calc ∑ i : Fin n, influence n i f
          ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j ↦ influence n j f) (Finset.mem_univ i)
        _ = (n : ℝ) * M := by simp
    have hmain : (1 / 8) * boolVar n f * (1 + Real.log (1 / M)) ≤ (n : ℝ) * M :=
      hlow.trans htot_le
    by_cases hbig : 1 / Real.sqrt (n : ℝ) ≤ M
    · have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
        have : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [Real.log_sqrt hnp.le]; ring
        rw [this]; linarith [Real.log_le_sub_one_of_pos hs]
      calc (1 / 16) * boolVar n f * (Real.log (n : ℝ) / n)
          ≤ (1 / 16) * 1 * (2 * Real.sqrt (n : ℝ) / n) := by
            gcongr
        _ ≤ 1 / Real.sqrt (n : ℝ) := by
            have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
            rw [show (1 / 16 : ℝ) * 1 * (2 * Real.sqrt (n : ℝ) / n) =
                (Real.sqrt (n : ℝ) / 8) / n by ring, div_le_div_iff₀ hnp hs]
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hnp.le
            nlinarith
        _ ≤ M := hbig
    · push Not at hbig
      have hM_pos : 0 < M := by
        by_contra h; push Not at h
        have hsum0 : totalInfluence n f = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm
          ((Finset.le_sup' (fun j ↦ influence n j f) (Finset.mem_univ i)).trans h)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        linarith [boolean_poincare f]
      have hlogM : Real.log (n : ℝ) / 2 ≤ Real.log (1 / M) := by
        have hlt : Real.sqrt (n : ℝ) < 1 / M := by
          rw [lt_div_iff₀ hM_pos]
          have h1 : M * Real.sqrt (n : ℝ) < 1 := (lt_div_iff₀ (Real.sqrt_pos.mpr hnp)).mp hbig
          linarith
        have := Real.log_le_log (Real.sqrt_pos.mpr hnp) hlt.le
        rwa [Real.log_sqrt hnp.le] at this
      have hstep : (1 / 16) * boolVar n f * Real.log (n : ℝ) ≤ (n : ℝ) * M := by
        calc (1 / 16) * boolVar n f * Real.log (n : ℝ)
            = (1 / 8) * boolVar n f * (Real.log (n : ℝ) / 2) := by ring
          _ ≤ (1 / 8) * boolVar n f * (1 + Real.log (1 / M)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (n : ℝ) * M := hmain
      rw [mul_div_assoc', div_le_iff₀ hnp]; linarith

/-! ### 5. Friedgut (1998) Junta Theorem -/

/-- **Friedgut's (1998) Junta Theorem** ([kallenberg2021], `L²` approximation with explicit
constant `C = 22`): for every `f : (Fin n → Bool) → {-1, 1}` and every `ε > 0`, there exist
`J : Finset (Fin n)` with `|J| ≤ exp(22 * I(f) / ε)` and a `J`-junta `g` with `𝔼[(f - g)²] ≤ ε`.
This differs from the general formulation by specializing to Boolean `{-1, 1}` functions with the
explicit constant `22`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Friedgut junta theorem on the discrete hypercube)" (relation := adapted)]
theorem friedgut_junta {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (Fin n)) (g : (Fin n → Bool) → ℝ),
      (∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) ∧
      ∫ x, (f x - g x) ^ 2 ∂(uniformBoolPi n) ≤ ε ∧
      (J.card : ℝ) ≤ Real.exp (22 * totalInfluence n f / ε) := by
  set I : ℝ := totalInfluence n f
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  by_cases htriv : 1 ≤ ε ∨ I ≤ ε / 2
  · refine ⟨∅, fun _ ↦ walshCoeff n f ∅, fun _ _ _ ↦ rfl, ?_, ?_⟩
    · rw [walshCoeff_empty]
      change boolVar n f ≤ ε
      rcases htriv with h1 | h2
      · exact (boolVar_le_one_of_bool hf).trans h1
      · exact (boolean_poincare f).trans (h2.trans (by linarith))
    · simp only [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
  · push Not at htriv
    obtain ⟨hε1, hI_gt⟩ := htriv
    have hI_pos : 0 < I := lt_trans (by positivity) hI_gt
    set x : ℝ := I / ε
    have hx_gt : 1 / 2 < x := by dsimp only [x]; rw [lt_div_iff₀ hε]; linarith
    have hx_pos : 0 < x := by linarith
    set k : ℕ := Nat.ceil (2 * x)
    have hk_ge : 2 * x ≤ k := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ 4 * x := by
      have : (k : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hk_pos : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) < k by linarith).le
    set δ : ℝ := (ε / (2 * I)) ^ 3 * ((1 : ℝ) / 8) ^ k
    have hδ_pos : 0 < δ := by positivity
    let J : Finset (Fin n) := Finset.univ.filter fun i ↦ δ ≤ influence n i f
    let g : (Fin n → Bool) → ℝ := fun y ↦
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S ⊆ J),
        walshCoeff n f S * walshChar S y
    refine ⟨J, g, ?_, ?_, ?_⟩
    · intro y₁ y₂ hagree
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSJ : S ⊆ J := (Finset.mem_filter.mp hS).2
      congr 1; unfold walshChar
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hagree i (hSJ hi)]
    · have hfg_eq : ∫ y, (f y - g y) ^ 2 ∂(uniformBoolPi n) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J)),
            (walshCoeff n f S) ^ 2 := by
        let d : (Fin n → Bool) → ℝ := fun y ↦
          ∑ S : Finset (Fin n),
            (if S ⊆ J then (0 : ℝ) else walshCoeff n f S) * walshChar S y
        have hfg_exp : ∀ y, f y - g y = d y := fun y ↦ by
          dsimp only [d, g]
          conv_lhs => rw [walsh_expansion f y]
          rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases h : S ⊆ J <;> simp [h]
        simp_rw [hfg_exp]
        rw [walsh_parseval]
        simp_rw [show ∀ S, walshCoeff n d S =
          if S ⊆ J then (0 : ℝ) else walshCoeff n f S from fun S ↦ walshCoeff_of_expansion _ S]
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases h : S ⊆ J <;> simp [h]
      rw [hfg_eq]
      have hsplit : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J)),
            (walshCoeff n f S) ^ 2 ≤
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k < S.card), (walshCoeff n f S) ^ 2 +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J) ∧ S.card ≤ k),
            (walshCoeff n f S) ^ 2 := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hS : S ⊆ J <;> by_cases hc : k < S.card
        · simp only [hS, hc, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          exact sq_nonneg _
        · simp [hS, hc]
        · simp [hS, hc, show ¬(S.card ≤ k) by omega]
        · push Not at hc; simp [hS, hc, show ¬(k < S.card) by omega]
      have htail : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k < S.card),
            (walshCoeff n f S) ^ 2 ≤ ε / 2 := by
        have hkp : (0 : ℝ) < k := by positivity
        have hmul : (k : ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k < S.card),
            (walshCoeff n f S) ^ 2 ≤ I := by
          rw [Finset.mul_sum]; dsimp only [I]; rw [totalInfluence_eq_sum_card]
          refine (Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_filter.mp hS).2.le) (sq_nonneg _)).trans
            (Finset.sum_le_univ_sum_of_nonneg fun S ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        rw [show ε / 2 = I / (2 * x) by dsimp only [x]; field_simp [hε.ne', hI_pos.ne']]
        exact ((le_div_iff₀' hkp).mpr hmul).trans
          (div_le_div_of_nonneg_left hI_nn (by positivity) hk_ge)
      have hlow : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J) ∧ S.card ≤ k),
            (walshCoeff n f S) ^ 2 ≤ ε / 2 := by
        have hcover : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J) ∧ S.card ≤ k),
              (walshCoeff n f S) ^ 2 ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ J),
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S ∧ S.card ≤ k),
                (walshCoeff n f S) ^ 2 := by
          simp_rw [Finset.sum_filter]
          have hpull : (∑ i : Fin n, if i ∉ J then
                ∑ S : Finset (Fin n),
                  if i ∈ S ∧ S.card ≤ k then (walshCoeff n f S) ^ 2 else 0
                else 0) =
              ∑ i : Fin n, ∑ S : Finset (Fin n),
                if i ∉ J then (if i ∈ S ∧ S.card ≤ k then (walshCoeff n f S) ^ 2 else 0) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∉ J <;> simp [h]
          rw [hpull, Finset.sum_comm]
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hcond : ¬(S ⊆ J) ∧ S.card ≤ k
          · rw [ite_eq_left hcond]
            obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.mp hcond.1
            exact (by simp [hiS, hiJ, hcond.2] : (walshCoeff n f S) ^ 2 =
              if i ∉ J then (if i ∈ S ∧ S.card ≤ k then (walshCoeff n f S) ^ 2 else 0) else 0
              ).le.trans (Finset.single_le_sum
                (f := fun j : Fin n ↦
                  if j ∉ J then if j ∈ S ∧ S.card ≤ k then (walshCoeff n f S) ^ 2 else 0 else 0)
                (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i))
          · rw [ite_eq_right hcond]
            exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        have hcoord : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ J),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S ∧ S.card ≤ k),
              (walshCoeff n f S) ^ 2 ≤
            (2 : ℝ) ^ k * δ ^ (1 / (3 : ℝ)) * influence n i f := fun i hi ↦ by
          have hi_lt : influence n i f < δ := lt_of_not_ge (by
            simpa [J] using (Finset.mem_filter.mp hi).2)
          have hdual := dual_hypercontractive_deriv_bool (p := 3 / 2)
            (by norm_num) (by norm_num) i hf
          have hsub : ((1 : ℝ) / 2) ^ k *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S ∧ S.card ≤ k),
                (walshCoeff n f S) ^ 2 ≤
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
                ((3 / 2 : ℝ) - 1) ^ (S.card - 1) * (walshCoeff n f S) ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_le_sum fun S _ ↦ ?_
            by_cases hc : i ∈ S ∧ S.card ≤ k
            · simp only [hc, ↓reduceIte]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            · simp only [hc, ↓reduceIte]; split_ifs <;> positivity
          have hmul := mul_le_mul_of_nonneg_left (hsub.trans hdual)
            (by positivity : 0 ≤ (2 : ℝ) ^ k)
          rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow,
            one_mul, show (2 : ℝ) / (3 / 2) = 1 + 1 / 3 by norm_num] at hmul
          have hinf_nn : 0 ≤ influence n i f := integral_nonneg fun _ ↦ sq_nonneg _
          have hrp : (influence n i f) ^ (1 + 1 / (3 : ℝ)) ≤
              δ ^ (1 / (3 : ℝ)) * influence n i f := by
            rw [Real.rpow_add' hinf_nn (by norm_num), Real.rpow_one, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hinf_nn hi_lt.le (by norm_num)) hinf_nn
          exact hmul.trans ((mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring))
        have hδ3 : (2 : ℝ) ^ k * δ ^ (1 / (3 : ℝ)) * I = ε / 2 := by
          dsimp only [δ]
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (ε / (2 * I)) 3, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
            show ((1 : ℝ) / 8) ^ k = (((1 : ℝ) / 2) ^ k) ^ (3 : ℕ) by
              rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num,
            ← Real.rpow_natCast ((1 / 2 : ℝ) ^ k) 3, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
          have h2k : (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k = 1 := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ k * (ε / (2 * I) * ((1 : ℝ) / 2) ^ k) * I
              = ((2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k) * (ε / (2 * I) * I) := by ring
            _ = ε / 2 := by rw [h2k, one_mul]; field_simp [hI_pos.ne']
        calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬(S ⊆ J) ∧ S.card ≤ k),
                (walshCoeff n f S) ^ 2
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ J),
                (2 : ℝ) ^ k * δ ^ (1 / (3 : ℝ)) * influence n i f :=
              hcover.trans (Finset.sum_le_sum hcoord)
          _ = (2 : ℝ) ^ k * δ ^ (1 / (3 : ℝ)) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ J), influence n i f := by
              rw [← Finset.mul_sum]
          _ ≤ (2 : ℝ) ^ k * δ ^ (1 / (3 : ℝ)) * I :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i ↦
                integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = ε / 2 := hδ3
      linarith
    · have hmarkov : (J.card : ℝ) * δ ≤ I := by
        calc (J.card : ℝ) * δ
            = ∑ _i ∈ J, δ := by simp
          _ ≤ ∑ i ∈ J, influence n i f := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ ≤ I := Finset.sum_le_univ_sum_of_nonneg fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hcard_le : (J.card : ℝ) ≤ I / δ := (le_div_iff₀ hδ_pos).mpr hmarkov
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8_le : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hrew : I / δ = 8 * ε * x ^ 4 * (8 : ℝ) ^ k := by
        dsimp only [δ, x]; rw [one_div, inv_pow]; field_simp [hI_pos.ne', hε.ne']; ring
      have hb1 : 8 * ε ≤ Real.exp (6 * x) := by
        calc 8 * ε ≤ 8 * 1 := by linarith
          _ = 8 := by ring
          _ ≤ Real.exp 3 := h8_le
          _ ≤ Real.exp (6 * x) := Real.exp_le_exp.mpr (by linarith)
      have hb2 : x ^ 4 ≤ Real.exp (4 * x) := by
        calc x ^ 4 ≤ (Real.exp x) ^ 4 :=
              pow_le_pow_left₀ hx_pos.le (by linarith [Real.add_one_le_exp x]) 4
          _ = Real.exp (4 * x) := by rw [← Real.exp_nat_mul]; norm_num
      have hb3 : (8 : ℝ) ^ k ≤ Real.exp (12 * x) := by
        calc (8 : ℝ) ^ k ≤ (Real.exp 3) ^ k := pow_le_pow_left₀ (by norm_num) h8_le k
          _ = Real.exp (3 * k) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (12 * x) := Real.exp_le_exp.mpr (by linarith)
      calc (J.card : ℝ)
          ≤ 8 * ε * x ^ 4 * (8 : ℝ) ^ k := hrew ▸ hcard_le
        _ ≤ Real.exp (6 * x) * Real.exp (4 * x) * Real.exp (12 * x) := by gcongr
        _ = Real.exp (22 * totalInfluence n f / ε) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [x]; ring

/-- **Friedgut's (1998) Junta Theorem (Boolean-valued `{-1, 1}` corollary, [kallenberg2021]):**
rounding `g` to `sign(g) ∈ {-1, 1}` gives `ℙ(f ≠ h) ≤ ε` with `|J| ≤ exp(22 * I(f) / ε)`. This
differs from the `L²` statement by rounding the approximating junta to `{-1, 1}`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Friedgut junta theorem, Boolean-valued rounding)" (relation := adapted)]
theorem friedgut_junta_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (Fin n)) (h : (Fin n → Bool) → ℝ),
      (∀ x, h x = 1 ∨ h x = -1) ∧
      (∀ x y, (∀ i ∈ J, x i = y i) → h x = h y) ∧
      (uniformBoolPi n).real {x | f x ≠ h x} ≤ ε ∧
      (J.card : ℝ) ≤ Real.exp (22 * totalInfluence n f / ε) := by
  obtain ⟨J, g, hjunta, hL2, hcard⟩ := friedgut_junta hf hε
  let h : (Fin n → Bool) → ℝ := fun x ↦ if 0 ≤ g x then 1 else -1
  refine ⟨J, h, fun x ↦ by dsimp only [h]; split_ifs <;> simp,
    fun x y ha ↦ by dsimp only [h]; rw [hjunta x y ha], ?_, hcard⟩
  have hval : ∀ x, f x = 1 ∨ f x = -1 := fun x ↦ (abs_eq (by norm_num)).mp (hf x)
  have hpt : ∀ x, Set.indicator {y | f y ≠ h y} (fun _ ↦ (1 : ℝ)) x ≤ (f x - g x) ^ 2 := fun x ↦ by
    by_cases hne : f x ≠ h x
    · rw [Set.indicator_of_mem hne]
      dsimp only [h] at hne
      rcases hval x with hx | hx <;> by_cases hg : 0 ≤ g x <;> simp [hx, hg] at hne
      · nlinarith
      · nlinarith
    · rw [Set.indicator_of_notMem hne]; exact sq_nonneg _
  have hprob : (uniformBoolPi n).real {x | f x ≠ h x} =
      ∫ x, Set.indicator {y | f y ≠ h y} (fun _ ↦ (1 : ℝ)) x ∂(uniformBoolPi n) := by
    rw [integral_indicator (Set.toFinite _).measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
  exact (hprob.le.trans (integral_mono Integrable.of_finite Integrable.of_finite hpt)).trans hL2

end OptimizationDynamics.Probability.TalagrandKKLFriedgut
