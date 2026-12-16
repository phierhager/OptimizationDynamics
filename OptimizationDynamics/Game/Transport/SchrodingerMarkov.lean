/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Schrodinger
public import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Meta.Provenance

/-!
# Original native Markov path laws and constructed Doob bridges

The original finite initial law and two stochastic transition families define
an actual native composition-product path probability through the existing
finite-kernel conversion. Its exact original path weights are proved.

The native Schrödinger theorem constructs endpoint factors. Original backward
expectations give positive stochastic Doob rows, and their native path law is
identified with the constructed entropy minimizer. Native KL Pythagoras and
uniqueness retain every competing original path probability, including
non-Markov competitors.
-/

@[expose] public section
noncomputable section
open Finset Set OptimizationDynamics MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace OptimizationDynamics.Transport.Schrodinger

section MarkovWeights

variable {A I B : Type*} [Fintype A] [Fintype I] [Fintype B]

/-- Original three-time path probabilities from an initial law and two transition rows. -/
def pathWeights (μ : A → ℝ) (K : A → I → ℝ) (L : I → B → ℝ) (ω : A × I × B) : ℝ :=
  μ ω.1 * K ω.1 ω.2.1 * L ω.2.1 ω.2.2

/-- Original positive stochastic data give an actual positive path probability. -/
@[folklore]
theorem pathWeights_mem_positiveSimplex {μ : A → ℝ} {K : A → I → ℝ} {L : I → B → ℝ}
    (hμ : μ ∈ positiveSimplex A) (hK : ∀ x, K x ∈ positiveSimplex I)
    (hL : ∀ i, L i ∈ positiveSimplex B) : pathWeights μ K L ∈ positiveSimplex (A × I × B) := by
  constructor
  · intro ω
    exact mul_pos (mul_pos (hμ.1 _) ((hK _).1 _)) ((hL _).1 _)
  · simp only [Fintype.sum_prod_type, pathWeights, ← mul_sum, fun i ↦ (hL i).2,
      mul_one, fun x ↦ (hK x).2, hμ.2]

/-- Original last-transition backward expectation of the endpoint factor. -/
def backwardOne (L : I → B → ℝ) (b : B → ℝ) (i : I) : ℝ := ∑ y, L i y * b y
/-- Original two-transition backward expectation of the endpoint factor. -/
def backwardZero (K : A → I → ℝ) (L : I → B → ℝ) (b : B → ℝ) (x : A) : ℝ :=
  ∑ i, K x i * backwardOne L b i

omit [Fintype I] in
/-- Positive original transition rows and endpoint factors give a positive backward expectation. -/
@[folklore]
theorem backwardOne_pos [Nonempty B] {L : I → B → ℝ} (hL : ∀ i y, 0 < L i y)
    {b : B → ℝ} (hb : ∀ y, 0 < b y) (i : I) : 0 < backwardOne L b i :=
  sum_pos (fun y _ ↦ mul_pos (hL i y) (hb y)) univ_nonempty

omit [Fintype A] in
/-- The original two-transition backward expectation is positive. -/
@[folklore]
theorem backwardZero_pos [Nonempty I] [Nonempty B] {K : A → I → ℝ} {L : I → B → ℝ}
    (hK : ∀ x i, 0 < K x i) (hL : ∀ i y, 0 < L i y)
    {b : B → ℝ} (hb : ∀ y, 0 < b y) (x : A) : 0 < backwardZero K L b x :=
  sum_pos (fun i _ ↦ mul_pos (hK x i) (backwardOne_pos hL hb i)) univ_nonempty

/-- The derived first Doob transition from actual backward expectations. -/
def doobFirst (K : A → I → ℝ) (L : I → B → ℝ) (b : B → ℝ) (x : A) (i : I) : ℝ :=
  K x i * backwardOne L b i / backwardZero K L b x
/-- The derived last Doob transition from the actual endpoint factor. -/
def doobLast (L : I → B → ℝ) (b : B → ℝ) (i : I) (y : B) : ℝ :=
  L i y * b y / backwardOne L b i

omit [Fintype A] in
/-- The derived first Doob row is a positive original probability vector. -/
@[folklore]
theorem doobFirst_mem_positiveSimplex [Nonempty I] [Nonempty B] {K : A → I → ℝ} {L : I → B → ℝ}
    (hK : ∀ x i, 0 < K x i) (hL : ∀ i y, 0 < L i y)
    {b : B → ℝ} (hb : ∀ y, 0 < b y) (x : A) : doobFirst K L b x ∈ positiveSimplex I := by
  refine ⟨fun i ↦ div_pos (mul_pos (hK x i) (backwardOne_pos hL hb i))
    (backwardZero_pos hK hL hb x), ?_⟩
  change (∑ i, K x i * backwardOne L b i / backwardZero K L b x) = 1
  rw [← sum_div]
  exact div_self (backwardZero_pos hK hL hb x).ne'

omit [Fintype I] in
/-- The derived last Doob row is a positive original probability vector. -/
@[folklore]
theorem doobLast_mem_positiveSimplex [Nonempty B] {L : I → B → ℝ} (hL : ∀ i y, 0 < L i y)
    {b : B → ℝ} (hb : ∀ y, 0 < b y) (i : I) : doobLast L b i ∈ positiveSimplex B := by
  refine ⟨fun y ↦ div_pos (mul_pos (hL i y) (hb y)) (backwardOne_pos hL hb i), ?_⟩
  change (∑ y, L i y * b y / backwardOne L b i) = 1
  rw [← sum_div]
  exact div_self (backwardOne_pos hL hb i).ne'

omit [Fintype A] in
private theorem scale_initial (μ a : A → ℝ) (K : A → I → ℝ) (L : I → B → ℝ) (b : B → ℝ) (x : A) :
    (∑ i, ∑ y, a x * pathWeights μ K L (x, i, y) * b y) =
      a x * μ x * backwardZero K L b x := by
  simp only [pathWeights, backwardZero, backwardOne, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

omit [Fintype A] in
private theorem doob_path_identity [Nonempty I] [Nonempty B]
    {μ a p : A → ℝ} {K : A → I → ℝ} {L : I → B → ℝ} {b : B → ℝ}
    (hK : ∀ x i, 0 < K x i) (hL : ∀ i y, 0 < L i y) (hb : ∀ y, 0 < b y)
    (hn : ∀ x, a x * μ x * backwardZero K L b x = p x) (ω : A × I × B) :
    pathWeights p (doobFirst K L b) (doobLast L b) ω = a ω.1 * pathWeights μ K L ω * b ω.2.2 := by
  rw [pathWeights, ← hn ω.1]
  dsimp only [doobFirst, doobLast, pathWeights]
  field_simp [(backwardOne_pos hL hb ω.2.1).ne', (backwardZero_pos hK hL hb ω.1).ne']

section Native
variable [MeasurableSpace A] [MeasurableSpace I] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass I] [MeasurableSingletonClass B]

/-- The original native two-step Markov path law, using the existing finite
PMF/kernel conversion and native kernel/measure composition products. -/
def markovPathLaw {μ : A → ℝ} {K : A → I → ℝ} {L : I → B → ℝ}
    (hμ : μ ∈ simplex A) (hK : ∀ x, K x ∈ simplex I) (hL : ∀ i, L i ∈ simplex B) :
    Measure (A × I × B) :=
  (FiniteProbability.toPMF hμ).toMeasure ⊗ₘ
    ((FiniteProbability.toKernel hK) ⊗ₖ
      (FiniteProbability.toKernel hL).comap Prod.snd measurable_snd)

/-- Original stochastic data make the native Markov path law a probability. -/
@[folklore]
instance isProbabilityMeasure_markovPathLaw {μ : A → ℝ} {K : A → I → ℝ} {L : I → B → ℝ}
    (hμ : μ ∈ simplex A) (hK : ∀ x, K x ∈ simplex I) (hL : ∀ i, L i ∈ simplex B) :
    IsProbabilityMeasure (markovPathLaw hμ hK hL) := by unfold markovPathLaw; infer_instance

/-- The original native composition-product path law has exactly the original
finite Markov path weights. -/
@[folklore]
theorem markovPathLaw_eq_weightMeasure {μ : A → ℝ} {K : A → I → ℝ} {L : I → B → ℝ}
    (hμ : μ ∈ simplex A) (hK : ∀ x, K x ∈ simplex I) (hL : ∀ i, L i ∈ simplex B) :
    markovPathLaw hμ hK hL = Transport.weightMeasure (pathWeights μ K L) := by
  classical
  have hKa (x : A) (i : I) : (FiniteProbability.toKernel hK x) {i} = ENNReal.ofReal (K x i) := by
    change (FiniteProbability.toPMF (hK x)).toMeasure {i} = _
    rw [(FiniteProbability.toPMF (hK x)).toMeasure_apply_singleton i (measurableSet_singleton i)]
    rfl
  have hLa (i : I) (y : B) : (FiniteProbability.toKernel hL i) {y} = ENNReal.ofReal (L i y) := by
    change (FiniteProbability.toPMF (hL i)).toMeasure {y} = _
    rw [(FiniteProbability.toPMF (hL i)).toMeasure_apply_singleton y (measurableSet_singleton y)]
    rfl
  apply Measure.ext_of_singleton
  rintro ⟨x, i, y⟩
  rw [markovPathLaw, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton (i, y)),
    lintegral_singleton]
  rw [← Set.singleton_prod_singleton,
    Kernel.compProd_apply_prod (measurableSet_singleton i) (measurableSet_singleton y),
    lintegral_singleton]
  simp only [Kernel.comap_apply, hKa, hLa, measurableSet_singleton,
    Set.singleton_prod_singleton, PMF.toMeasure_apply_singleton,
    FiniteProbability.toPMF_apply, Transport.weightMeasure, ← Measure.sum_fintype,
    Measure.sum_smul_dirac_singleton]
  change ENNReal.ofReal (L i y) * ENNReal.ofReal (K x i) * ENNReal.ofReal (μ x) =
    ENNReal.ofReal (μ x * K x i * L i y)
  rw [ENNReal.ofReal_mul (mul_nonneg (hμ.1 x) ((hK x).1 i)),
    ENNReal.ofReal_mul (hμ.1 x)]
  ring
end Native
end MarkovWeights

section Bridge

variable {A I B : Type*} [Fintype A] [Fintype I] [Fintype B]
  [MeasurableSpace A] [MeasurableSpace I] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass I] [MeasurableSingletonClass B]

/-- **Constructed native Markov Schrödinger bridge.** Original positive initial and
transition probabilities and positive endpoint targets construct a positive
endpoint factor and derived stochastic Doob rows. Their actual native
composition-product path law is the unique entropy minimizer among every
original feasible path probability. The competitor need not be Markov. -/
@[main_result, folklore]
theorem exists_markov_bridge {μ p : A → ℝ} {q : B → ℝ} {K : A → I → ℝ} {L : I → B → ℝ}
    (hμ : μ ∈ positiveSimplex A) (hK : ∀ x, K x ∈ positiveSimplex I)
    (hL : ∀ i, L i ∈ positiveSimplex B) (hp : p ∈ positiveSimplex A) (hq : q ∈ positiveSimplex B) :
    let P := markovPathLaw (positiveSimplex_subset_simplex hμ)
      (fun x ↦ positiveSimplex_subset_simplex (hK x))
      (fun i ↦ positiveSimplex_subset_simplex (hL i))
    ∃ (b : B → ℝ) (hF : ∀ x, doobFirst K L b x ∈ simplex I)
        (hG : ∀ i, doobLast L b i ∈ simplex B),
      let R := markovPathLaw (positiveSimplex_subset_simplex hp) hF hG
      (∀ y, 0 < b y) ∧ (∀ x i, 0 < doobFirst K L b x i) ∧
        (∀ i y, 0 < doobLast L b i y) ∧ HasEndpoints R (weightMeasure p) (weightMeasure q) ∧
        (∀ Q : ProbabilityMeasure (A × I × B),
          HasEndpoints (Q : Measure (A × I × B)) (weightMeasure p) (weightMeasure q) →
            klDiv (Q : Measure (A × I × B)) P = klDiv (Q : Measure (A × I × B)) R + klDiv R P) ∧
        (∀ Q : ProbabilityMeasure (A × I × B),
          HasEndpoints (Q : Measure (A × I × B)) (weightMeasure p) (weightMeasure q) →
            klDiv R P ≤ klDiv (Q : Measure (A × I × B)) P) ∧
        (∀ Q : ProbabilityMeasure (A × I × B),
          HasEndpoints (Q : Measure (A × I × B)) (weightMeasure p) (weightMeasure q) →
            (klDiv (Q : Measure (A × I × B)) P = klDiv R P ↔ (Q : Measure (A × I × B)) = R)) := by
  classical
  let hμ' := positiveSimplex_subset_simplex hμ
  let hK' := fun x ↦ positiveSimplex_subset_simplex (hK x)
  let hL' := fun i ↦ positiveSimplex_subset_simplex (hL i)
  let P := markovPathLaw hμ' hK' hL'
  have hPw := pathWeights_mem_positiveSimplex hμ hK hL
  have heP : P = weightMeasure (pathWeights μ K L) := markovPathLaw_eq_weightMeasure hμ' hK' hL'
  have hPa : ∀ ω, 0 < atomWeights P ω := by
    intro ω
    rw [heP, atomWeights, weightMeasure_real_singleton _ (fun ω ↦ (hPw.1 ω).le)]
    exact hPw.1 ω
  let := isProbabilityMeasure_weightMeasure (positiveSimplex_subset_simplex hp)
  let := isProbabilityMeasure_weightMeasure (positiveSimplex_subset_simplex hq)
  have hpa (x : A) : 0 < atomWeights (weightMeasure p) x := by
    rw [atomWeights, weightMeasure_real_singleton _ (fun x ↦ (hp.1 x).le)]
    exact hp.1 x
  have hqa (y : B) : 0 < atomWeights (weightMeasure q) y := by
    rw [atomWeights, weightMeasure_real_singleton _ (fun y ↦ (hq.1 y).le)]
    exact hq.1 y
  obtain ⟨R, a, b, ha, hb, he, hd, hgap, hmin, huniq⟩ :=
    exists_bridge P hPa (weightMeasure p) hpa (weightMeasure q) hqa
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  let : Nonempty I := ⟨ω.2.1⟩
  let : Nonempty B := ⟨ω.2.2⟩
  have hRpos (v : A × I × B) : 0 < endpointTilt a b (pathWeights μ K L) v :=
    mul_pos (mul_pos (ha _) (hPw.1 _)) (hb _)
  have hRw : (R : Measure (A × I × B)) = weightMeasure (endpointTilt a b (pathWeights μ K L)) := by
    rw [hd, heP, withDensity_endpointTilt _ (fun ω ↦ (hPw.1 ω).le)]
  have hRa : atomWeights (R : Measure (A × I × B)) = endpointTilt a b (pathWeights μ K L) := by
    rw [hRw]
    funext v
    exact weightMeasure_real_singleton _ (fun ω ↦ (hRpos ω).le) v
  have hpp : atomWeights (weightMeasure p) = p := funext fun x ↦
    weightMeasure_real_singleton _ (fun x ↦ (hp.1 x).le) x
  have hqq : atomWeights (weightMeasure q) = q := funext fun y ↦
    weightMeasure_real_singleton _ (fun y ↦ (hq.1 y).le) y
  have hRaw : HasEndpointWeights p q (endpointTilt a b (pathWeights μ K L)) := by
    have h := (hasEndpoints_iff_hasEndpointWeights (R : Measure (A × I × B))
      (weightMeasure p) (weightMeasure q)).mp he
    simpa only [hRa, hpp, hqq] using h
  have hn (x : A) : a x * μ x * backwardZero K L b x = p x := by
    have h := hRaw.2.1 x
    change (∑ i, ∑ y, a x * pathWeights μ K L (x, i, y) * b y) = p x at h
    rwa [scale_initial] at h
  have hkpos := fun x i ↦ (hK x).1 i
  have hlpos := fun i y ↦ (hL i).1 y
  let hF : ∀ x, doobFirst K L b x ∈ simplex I := fun x ↦
    positiveSimplex_subset_simplex (doobFirst_mem_positiveSimplex hkpos hlpos hb x)
  let hG : ∀ i, doobLast L b i ∈ simplex B := fun i ↦
    positiveSimplex_subset_simplex (doobLast_mem_positiveSimplex hlpos hb i)
  have hPath : pathWeights p (doobFirst K L b) (doobLast L b) =
      endpointTilt a b (pathWeights μ K L) :=
    funext fun ω ↦ doob_path_identity hkpos hlpos hb hn ω
  have hMarkov : markovPathLaw (positiveSimplex_subset_simplex hp) hF hG =
      (R : Measure (A × I × B)) := by
    rw [markovPathLaw_eq_weightMeasure, hPath, ← hRw]
  refine ⟨b, hF, hG, hb, fun x i ↦ (doobFirst_mem_positiveSimplex hkpos hlpos hb x).1 i,
    fun i y ↦ (doobLast_mem_positiveSimplex hlpos hb i).1 y, ?_, ?_, ?_, ?_⟩
  · simpa only [hMarkov] using he
  · intro Q hQ
    simpa only [hMarkov] using hgap Q hQ
  · intro Q hQ
    simpa only [hMarkov] using hmin Q hQ
  · intro Q hQ
    rw [hMarkov]
    constructor
    · intro h
      exact congrArg (fun S : ProbabilityMeasure (A × I × B) ↦ (S : Measure (A × I × B)))
        ((huniq Q hQ).mp h)
    · intro h
      exact (huniq Q hQ).mpr (Subtype.ext h)
end Bridge

end OptimizationDynamics.Transport.Schrodinger
