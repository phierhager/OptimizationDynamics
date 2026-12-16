/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import OptimizationDynamics.Game.Transport.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Game.Transport.FiniteEntropy
import OptimizationDynamics.Game.Transport.Scaling
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed finite native Schrödinger bridges

Paths have a first state, an arbitrary finite interior history and a last state.
A positive original native reference probability and positive prescribed native
endpoint laws construct a unique full-path entropy minimizer. The objective is
native measure KL divergence; every original competing probability with those
native endpoint push-forwards is included.

The existing positive finite scaling theorem constructs endpoint factors from
the actual reference endpoint masses. The actual density transformation retains
the interior reference weights. Native finite KL identification and a derived
log-likelihood pairing prove Pythagoras, global optimality and full-path uniqueness.
The minimizer, endpoint factors and density identity are conclusions.
-/

@[expose] public section
noncomputable section
open Finset Set OptimizationDynamics MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace OptimizationDynamics.Transport.Schrodinger

section FiniteWeights

variable {A I B : Type*}

/-- Original path weights reweighted by a factor at each endpoint. -/
def endpointTilt (a : A → ℝ) (b : B → ℝ) (P : A × I × B → ℝ) (ω : A × I × B) : ℝ :=
  a ω.1 * P ω * b ω.2.2

private theorem tilt_log {a : A → ℝ} {b : B → ℝ} {P : A × I × B → ℝ}
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hP : ∀ ω, 0 < P ω) (ω : A × I × B) :
    Real.log (endpointTilt a b P ω) - Real.log (P ω) = Real.log (a ω.1) + Real.log (b ω.2.2) := by
  rw [endpointTilt, Real.log_mul (mul_pos (ha _) (hP _)).ne' (hb _).ne',
    Real.log_mul (ha _).ne' (hP _).ne']
  ring

variable [Fintype A] [Fintype I] [Fintype B]

/-- A finite path probability with the prescribed first and last marginal weights.
The interior distribution is unrestricted. -/
def HasEndpointWeights (p : A → ℝ) (q : B → ℝ) (Q : A × I × B → ℝ) : Prop :=
  Q ∈ simplex (A × I × B) ∧
    (∀ x, ∑ i, ∑ y, Q (x, i, y) = p x) ∧ ∀ y, ∑ x, ∑ i, Q (x, i, y) = q y

omit [Fintype A] [Fintype B] in
private def endpointWeights (P : A × I × B → ℝ) (x : A) (y : B) : ℝ := ∑ i, P (x, i, y)

private theorem left_pairing (Q : A × I × B → ℝ) (f : A → ℝ) :
    (∑ ω, Q ω * f ω.1) = ∑ x, (∑ i, ∑ y, Q (x, i, y)) * f x := by
  simp only [Fintype.sum_prod_type, ← sum_mul]

private theorem right_pairing (Q : A × I × B → ℝ) (f : B → ℝ) :
    (∑ ω, Q ω * f ω.2.2) = ∑ y, (∑ x, ∑ i, Q (x, i, y)) * f y := by
  simp only [Fintype.sum_prod_type]
  calc
    ∑ x, ∑ i, ∑ y, Q (x, i, y) * f y = ∑ x, ∑ y, ∑ i, Q (x, i, y) * f y :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ y, ∑ x, ∑ i, Q (x, i, y) * f y := sum_comm
    _ = _ := by simp only [← sum_mul]

private theorem log_pairing {p : A → ℝ} {q : B → ℝ} {Q : A × I × B → ℝ}
    (hQ : HasEndpointWeights p q Q) (a : A → ℝ) (b : B → ℝ) :
    (∑ ω, Q ω * (Real.log (a ω.1) + Real.log (b ω.2.2))) =
      (∑ x, p x * Real.log (a x)) + ∑ y, q y * Real.log (b y) := by
  simp only [mul_add, sum_add_distrib]
  rw [left_pairing Q (fun x ↦ Real.log (a x)), right_pairing Q (fun y ↦ Real.log (b y))]
  simp only [hQ.2.1, hQ.2.2]

private theorem finite_pythagorean {p : A → ℝ} {q : B → ℝ} {P Q : A × I × B → ℝ}
    {a : A → ℝ} {b : B → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hP : ∀ ω, 0 < P ω) (hQ : HasEndpointWeights p q Q)
    (hR : HasEndpointWeights p q (endpointTilt a b P)) :
    relativeEntropy Q P - relativeEntropy (endpointTilt a b P) P =
      relativeEntropy Q (endpointTilt a b P) := by
  have he (R : A × I × B → ℝ) (hR : HasEndpointWeights p q R) :
      relativeEntropy R P - relativeEntropy R (endpointTilt a b P) =
        (∑ x, p x * Real.log (a x)) + ∑ y, q y * Real.log (b y) := by
    rw [relativeEntropy_sub_relativeEntropy]
    simp_rw [tilt_log ha hb hP]
    exact log_pairing hR a b
  have h1 := he Q hQ
  have h2 := he (endpointTilt a b P) hR
  rw [relativeEntropy_self, sub_zero] at h2
  linarith

omit [Fintype A] [Fintype B] in
private theorem endpoint_pos [Nonempty I] {P : A × I × B → ℝ} (hP : ∀ ω, 0 < P ω) :
    ∀ x y, 0 < endpointWeights P x y := fun x y ↦ sum_pos (fun i _ ↦ hP (x, i, y)) univ_nonempty

omit [Fintype A] [Fintype B] in
private theorem tilt_endpoint (a : A → ℝ) (b : B → ℝ) (P : A × I × B → ℝ) (x : A) (y : B) :
    (∑ i, endpointTilt a b P (x, i, y)) = a x * endpointWeights P x y * b y := by
  simp only [endpointTilt, endpointWeights, ← sum_mul, ← mul_sum]

omit [Fintype A] [Fintype B] in
/-- The actual finite conditional interior weights given the two endpoints are
preserved by positive endpoint reweighting. All denominators are proved positive. -/
@[folklore]
theorem endpointTilt_interior_ratio [Nonempty I]
    {a : A → ℝ} {b : B → ℝ} {P : A × I × B → ℝ}
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hP : ∀ v, 0 < P v)
    (x : A) (i : I) (y : B) :
    endpointTilt a b P (x, i, y) / (∑ j, endpointTilt a b P (x, j, y)) =
      P (x, i, y) / (∑ j, P (x, j, y)) := by
  rw [tilt_endpoint]
  change (a x * P (x, i, y) * b y) / (a x * endpointWeights P x y * b y) =
    P (x, i, y) / endpointWeights P x y
  field_simp [(ha x).ne', (hb y).ne', (endpoint_pos hP x y).ne']

private theorem exists_scaling_path [Nonempty A] [Nonempty I] [Nonempty B]
    (P : A × I × B → ℝ) (hP : P ∈ positiveSimplex (A × I × B))
    (p : A → ℝ) (hp : p ∈ positiveSimplex A)
    (q : B → ℝ) (hq : q ∈ positiveSimplex B) :
    ∃ (a : A → ℝ) (b : B → ℝ), (∀ x, 0 < a x) ∧ (∀ y, 0 < b y) ∧
      HasEndpointWeights p q (endpointTilt a b P) := by
  let K := endpointWeights P
  have hK : ∀ x y, 0 < K x y := endpoint_pos hP.1
  obtain ⟨b, hb, _, hc⟩ := Transport.Scaling.exists_scaling K hK p hp.1 q hq.1
    (by rw [hp.2, hq.2])
  let a := Transport.Scaling.rowScale K p b
  have ha : ∀ x, 0 < a x := Transport.Scaling.rowScale_pos K hK p hp.1 (fun y ↦ (hb.1 y).le)
    (by rw [hb.2]; norm_num)
  have hpos (ω : A × I × B) : 0 < endpointTilt a b P ω := mul_pos (mul_pos (ha _) (hP.1 _)) (hb.1 _)
  have hl (x : A) : (∑ i, ∑ y, endpointTilt a b P (x, i, y)) = p x := by
    rw [sum_comm]
    simp_rw [tilt_endpoint]
    exact hc.2.1 x
  have hr (y : B) : (∑ x, ∑ i, endpointTilt a b P (x, i, y)) = q y := by
    simp_rw [tilt_endpoint]
    exact hc.2.2 y
  have hmass : (∑ ω, endpointTilt a b P ω) = 1 := by
    simp only [Fintype.sum_prod_type, hl]
    exact hp.2
  have hR : HasEndpointWeights p q (endpointTilt a b P) := ⟨⟨fun ω ↦ (hpos ω).le, hmass⟩, hl, hr⟩
  exact ⟨a, b, ha, hb.1, hR⟩

end FiniteWeights

section Native

variable {A I B : Type*} [Fintype A] [Fintype I] [Fintype B]
  [MeasurableSpace A] [MeasurableSpace I] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass I] [MeasurableSingletonClass B]

/-- The original native first and last push-forward laws of a path measure. -/
def HasEndpoints (R : Measure (A × I × B)) (p : Measure A) (q : Measure B) : Prop :=
  R.map Prod.fst = p ∧ R.map (fun ω ↦ ω.2.2) = q

omit [MeasurableSingletonClass A] [MeasurableSingletonClass I] [MeasurableSingletonClass B] in
private theorem map_initial_weightMeasure (R : A × I × B → ℝ) (hR : ∀ ω, 0 ≤ R ω) :
    (weightMeasure R).map Prod.fst = weightMeasure (fun x ↦ ∑ i, ∑ y, R (x, i, y)) := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs, weightMeasure_apply _ (measurable_fst hs),
    weightMeasure_apply _ hs, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ s
  · simp only [Set.indicator_apply, Set.mem_preimage, hx, ite_true, Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sum_nonneg fun y _ ↦ hR _)]
    apply sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hR _)]
  · simp [hx]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass I] [MeasurableSingletonClass B] in
private theorem map_terminal_weightMeasure (R : A × I × B → ℝ) (hR : ∀ ω, 0 ≤ R ω) :
    (weightMeasure R).map (fun ω ↦ ω.2.2) = weightMeasure (fun y ↦ ∑ x, ∑ i, R (x, i, y)) := by
  classical
  apply Measure.ext
  intro s hs
  have hf : Measurable (fun ω : A × I × B ↦ ω.2.2) := measurable_snd.snd
  rw [Measure.map_apply hf hs, weightMeasure_apply _ (hf hs), weightMeasure_apply _ hs,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ i, ∑ y, _) = ∑ x, ∑ y, ∑ i,
        ((fun ω : A × I × B ↦ ω.2.2) ⁻¹' s).indicator
          (fun ω : A × I × B ↦ ENNReal.ofReal (R ω)) (x, i, y) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      by_cases hy : y ∈ s
      · simp only [Set.indicator_apply, Set.mem_preimage, hy, ite_true]
        rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ sum_nonneg fun i _ ↦ hR _)]
        apply sum_congr rfl
        intro x _
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hR _)]
      · simp [hy]

/-- Native endpoint push-forwards are exactly the original finite marginal constraints. -/
@[folklore]
theorem hasEndpoints_iff_hasEndpointWeights (R : Measure (A × I × B)) [IsProbabilityMeasure R]
    (p : Measure A) [IsProbabilityMeasure p] (q : Measure B) [IsProbabilityMeasure q] :
    HasEndpoints (R : Measure (A × I × B)) p q ↔
      HasEndpointWeights (atomWeights p) (atomWeights q) (atomWeights R) := by
  constructor
  · intro h
    refine ⟨atomWeights_mem_simplex R, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hm := map_initial_weightMeasure (atomWeights R) (atomWeights_nonneg R)
      rw [weightMeasure_atomWeights] at hm
      have he := congrArg (fun μ : Measure A ↦ μ.real {x}) (hm.symm.trans h.1)
      rw [weightMeasure_real_singleton _
        (fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun y _ ↦ atomWeights_nonneg R _) x] at he
      exact he
    · have hm := map_terminal_weightMeasure (atomWeights R) (atomWeights_nonneg R)
      rw [weightMeasure_atomWeights] at hm
      have he := congrArg (fun μ : Measure B ↦ μ.real {y}) (hm.symm.trans h.2)
      rw [weightMeasure_real_singleton _
        (fun y ↦ sum_nonneg fun x _ ↦ sum_nonneg fun i _ ↦ atomWeights_nonneg R _) y] at he
      exact he
  · intro h
    constructor
    · simpa only [weightMeasure_atomWeights, h.2.1] using
        map_initial_weightMeasure (atomWeights R) (atomWeights_nonneg R)
    · simpa only [weightMeasure_atomWeights, h.2.2] using
        map_terminal_weightMeasure (atomWeights R) (atomWeights_nonneg R)

/-- Endpoint reweighting is the actual native density transformation of the original
finite path measure. Nonnegative original path weights are retained. -/
@[folklore]
theorem withDensity_endpointTilt (P : A × I × B → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (a : A → ℝ) (b : B → ℝ) :
    (weightMeasure P).withDensity (fun ω ↦ ENNReal.ofReal (a ω.1 * b ω.2.2)) =
      weightMeasure (endpointTilt a b P) := by
  simp only [weightMeasure, ← Measure.sum_fintype, withDensity_sum,
    withDensity_smul_measure, dirac_withDensity, smul_smul]
  congr 1
  funext ω
  congr 1
  rw [← ENNReal.ofReal_mul (hP ω)]
  congr 1
  simp only [endpointTilt]
  ring

omit [Fintype A] [Fintype I] [Fintype B] in
/-- Positive endpoint factors and the actual native density identity imply the native
KL Pythagorean identity, global path-law optimality and full-path uniqueness.
The existence theorem constructs these factors from original problem data. -/
@[folklore]
theorem endpoint_tilt_optimality [Finite A] [Finite I] [Finite B]
    (P : Measure (A × I × B)) [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < atomWeights P ω)
    (p : Measure A) [IsProbabilityMeasure p] (q : Measure B) [IsProbabilityMeasure q]
    (R : ProbabilityMeasure (A × I × B)) (a : A → ℝ) (b : B → ℝ)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (he : HasEndpoints (R : Measure (A × I × B)) p q)
    (hd : (R : Measure (A × I × B)) = P.withDensity (fun ω ↦ ENNReal.ofReal (a ω.1 * b ω.2.2))) :
    (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
      klDiv (Q : Measure (A × I × B)) P =
        klDiv (Q : Measure (A × I × B)) (R : Measure (A × I × B)) +
          klDiv (R : Measure (A × I × B)) P) ∧
    (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
      klDiv (R : Measure (A × I × B)) P ≤ klDiv (Q : Measure (A × I × B)) P) ∧
    (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
      (klDiv (Q : Measure (A × I × B)) P = klDiv (R : Measure (A × I × B)) P ↔ Q = R)) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite I
  let := Fintype.ofFinite B
  have hpos (v : A × I × B) : 0 < endpointTilt a b (atomWeights P) v :=
    mul_pos (mul_pos (ha _) (hP _)) (hb _)
  have hRw : (R : Measure (A × I × B)) = weightMeasure (endpointTilt a b (atomWeights P)) := by
    have h := withDensity_endpointTilt (atomWeights P) (atomWeights_nonneg P) a b
    rw [weightMeasure_atomWeights] at h
    exact hd.trans h
  have hRa : atomWeights (R : Measure (A × I × B)) = endpointTilt a b (atomWeights P) := by
    rw [hRw]
    exact funext fun v ↦ weightMeasure_real_singleton _ (fun v ↦ (hpos v).le) v
  have hRaw : HasEndpointWeights (atomWeights p) (atomWeights q)
      (endpointTilt a b (atomWeights P)) := by
    have h := (hasEndpoints_iff_hasEndpointWeights (R : Measure (A × I × B)) p q).mp he
    simpa only [hRa] using h
  have hPw : atomWeights P ∈ positiveSimplex (A × I × B) :=
    ⟨hP, (atomWeights_mem_simplex P).2⟩
  have hRpos (v : A × I × B) : 0 < atomWeights (R : Measure (A × I × B)) v := by
    rw [hRa]; exact hpos v
  have hgap (Q : ProbabilityMeasure (A × I × B))
      (hQ : HasEndpoints (Q : Measure (A × I × B)) p q) :
      klDiv (Q : Measure (A × I × B)) P =
        klDiv (Q : Measure (A × I × B)) (R : Measure (A × I × B)) +
          klDiv (R : Measure (A × I × B)) P := by
    have hQw := (hasEndpoints_iff_hasEndpointWeights (Q : Measure (A × I × B)) p q).mp hQ
    rw [klDiv_eq_relativeEntropy (Q : Measure (A × I × B)) P hP,
      klDiv_eq_relativeEntropy (Q : Measure (A × I × B)) (R : Measure (A × I × B)) hRpos,
      klDiv_eq_relativeEntropy (R : Measure (A × I × B)) P hP, hRa,
      ← ENNReal.ofReal_add (relativeEntropy_nonneg_of_mem hQw.1 ⟨hpos, hRaw.1.2⟩)
        (relativeEntropy_nonneg_of_mem hRaw.1 hPw)]
    congr 1
    linarith [finite_pythagorean ha hb hP hQw hRaw]
  have hfinite : klDiv (R : Measure (A × I × B)) P ≠ ∞ := by
    rw [klDiv_eq_relativeEntropy (R : Measure (A × I × B)) P hP]
    exact ENNReal.ofReal_ne_top
  refine ⟨hgap, ?_, ?_⟩
  · intro Q hQ
    rw [hgap Q hQ]
    exact le_add_of_nonneg_left (show 0 ≤ klDiv (Q : Measure (A × I × B))
      (R : Measure (A × I × B)) from bot_le)
  · intro Q hQ
    constructor
    · intro h
      have heq : klDiv (Q : Measure (A × I × B)) (R : Measure (A × I × B)) +
          klDiv (R : Measure (A × I × B)) P = 0 + klDiv (R : Measure (A × I × B)) P := by
        rw [← hgap Q hQ, h, zero_add]
      have hz : klDiv (Q : Measure (A × I × B)) (R : Measure (A × I × B)) = 0 :=
        (ENNReal.add_left_inj hfinite).mp heq
      exact Subtype.ext ((InformationTheory.klDiv_eq_zero_iff
        (μ := (Q : Measure (A × I × B))) (ν := (R : Measure (A × I × B)))).mp hz)
    · rintro rfl
      rfl

omit [Fintype A] [Fintype I] [Fintype B] in
/-- **Constructed finite native Schrödinger bridge.** A positive native reference
path law and positive prescribed endpoint laws construct an actual native
probability with those endpoints and an actual endpoint-factor density. Native
KL Pythagoras, global minimality and full-path uniqueness hold against every
original competing probability, including non-Markov laws and zero competitor atoms.
No optimizer, scaling, density or bridge certificate is supplied. -/
@[main_result, folklore]
theorem exists_bridge [Finite A] [Finite I] [Finite B]
    (P : Measure (A × I × B)) [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < atomWeights P ω)
    (p : Measure A) [IsProbabilityMeasure p] (hp : ∀ x, 0 < atomWeights p x)
    (q : Measure B) [IsProbabilityMeasure q] (hq : ∀ y, 0 < atomWeights q y) :
    ∃ (R : ProbabilityMeasure (A × I × B)) (a : A → ℝ) (b : B → ℝ),
      (∀ x, 0 < a x) ∧ (∀ y, 0 < b y) ∧ HasEndpoints (R : Measure (A × I × B)) p q ∧
      (R : Measure (A × I × B)) = P.withDensity (fun ω ↦ ENNReal.ofReal (a ω.1 * b ω.2.2)) ∧
      (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
        klDiv (Q : Measure (A × I × B)) P =
          klDiv (Q : Measure (A × I × B)) (R : Measure (A × I × B)) +
            klDiv (R : Measure (A × I × B)) P) ∧
      (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
        klDiv (R : Measure (A × I × B)) P ≤ klDiv (Q : Measure (A × I × B)) P) ∧
      (∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
        (klDiv (Q : Measure (A × I × B)) P = klDiv (R : Measure (A × I × B)) P ↔ Q = R)) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite I
  let := Fintype.ofFinite B
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  let : Nonempty A := ⟨ω.1⟩
  let : Nonempty I := ⟨ω.2.1⟩
  let : Nonempty B := ⟨ω.2.2⟩
  have hPw : atomWeights P ∈ positiveSimplex (A × I × B) :=
    ⟨hP, (atomWeights_mem_simplex P).2⟩
  obtain ⟨a, b, ha, hb, hR⟩ := exists_scaling_path (atomWeights P) hPw
    (atomWeights p) ⟨hp, (atomWeights_mem_simplex p).2⟩
    (atomWeights q) ⟨hq, (atomWeights_mem_simplex q).2⟩
  let R : ProbabilityMeasure (A × I × B) :=
    ⟨weightMeasure (endpointTilt a b (atomWeights P)), isProbabilityMeasure_weightMeasure hR.1⟩
  have hRa : atomWeights (R : Measure (A × I × B)) = endpointTilt a b (atomWeights P) := by
    funext v
    exact weightMeasure_real_singleton _ hR.1.1 v
  have he : HasEndpoints (R : Measure (A × I × B)) p q := by
    apply (hasEndpoints_iff_hasEndpointWeights (R : Measure (A × I × B)) p q).mpr
    rw [hRa]
    exact hR
  have hd : (R : Measure (A × I × B)) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (a ω.1 * b ω.2.2)) := by
    have h := withDensity_endpointTilt (atomWeights P) (atomWeights_nonneg P) a b
    rw [weightMeasure_atomWeights] at h
    exact h.symm
  obtain ⟨hg, hm, hu⟩ := endpoint_tilt_optimality P hP p q R a b ha hb he hd
  exact ⟨R, a, b, ha, hb, he, hd, hg, hm, hu⟩

omit [Fintype A] [Fintype I] [Fintype B] in
/-- A unique native finite path probability minimizes native KL under the original
endpoint push-forward constraints. -/
@[folklore]
theorem existsUnique_bridge [Finite A] [Finite I] [Finite B]
    (P : Measure (A × I × B)) [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < atomWeights P ω)
    (p : Measure A) [IsProbabilityMeasure p] (hp : ∀ x, 0 < atomWeights p x)
    (q : Measure B) [IsProbabilityMeasure q] (hq : ∀ y, 0 < atomWeights q y) :
    ∃! R : ProbabilityMeasure (A × I × B), HasEndpoints (R : Measure (A × I × B)) p q ∧
      ∀ Q : ProbabilityMeasure (A × I × B), HasEndpoints (Q : Measure (A × I × B)) p q →
        klDiv (R : Measure (A × I × B)) P ≤ klDiv (Q : Measure (A × I × B)) P := by
  obtain ⟨R, _, _, _, _, he, _, _, hm, hu⟩ := exists_bridge P hP p hp q hq
  refine ⟨R, ⟨he, hm⟩, ?_⟩
  intro Q hQ
  exact (hu Q hQ.1).mp (le_antisymm (hQ.2 R he) (hm Q hQ.1))
end Native

end OptimizationDynamics.Transport.Schrodinger
