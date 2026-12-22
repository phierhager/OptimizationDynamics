/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Unification.ConvergenceModeTaxonomy
import OptimizationDynamics.Unification.EquilibriumExistenceTaxonomy
import OptimizationDynamics.Unification.ComplexityTaxonomy
import OptimizationDynamics.Unification.TheoremDependencyGraph
import OptimizationDynamics.Unification.ReusableCertificates

/-!
# Section 27 taxonomies, dependency graphs, and certificates checks

Concrete witnesses and `#print axioms` checks covering roadmap items `27.11`, `27.12`, `27.14`,
`27.19`, and `27.23`.
-/

open OptimizationDynamics.Unification
open Matrix

-- Concrete witness for 27.11: weak vs strong separation on ℓ² and law vs prob on Bool.
example := weak_not_implies_strong_hilbert_separation
example := in_distribution_not_in_measure_separation

-- Concrete witness for 27.12: strict CE ⊋ product Nash in 2×2 coordination game.
example := ce_strictly_larger_than_product_nash

-- Concrete witness for 27.14: regret-to-sample conversion for α = 1/2 (C = 2, ε = 1/2, T = 16).
example : (4 : ℝ) / 16 ≤ 1 / 2 :=
  (regret_to_sample_complexity_conversion (C := 2) (ε := 1 / 2) (α := 1 / 2) (T := 16) (R := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1

-- Concrete witness for 27.19: 3-node DAG 2 → 1 → 0 with rank = id.
example : ∀ u : Fin 3, ¬Relation.TransGen (fun a b : Fin 3 ↦ b.val < a.val) u u :=
  (dep_dag_acyclic_of_topo_rank ⟨fun a b : Fin 3 ↦ b.val < a.val⟩
    (rank := fun a : Fin 3 ↦ a.val) (fun _ _ h ↦ h)).2

-- Concrete witness for 27.23: 1×1 discrete Lyapunov decay with A = 1/2, ρ = 1/2, P = 1, Q = 0.
def samplePSD1 : RatPSDMatrixCert (Fin 1) (Fin 1) where
  B := 1
  d := fun _ ↦ 1
  eval := 1

def sampleZero1 : RatPSDMatrixCert (Fin 1) (Fin 1) where
  B := 0
  d := fun _ ↦ 0
  eval := 0

def sampleLyap1 : RatDiscreteLyapunovCert (Fin 1) (Fin 1) (Fin 1) where
  A := Matrix.of fun _ _ ↦ (1 / 2 : ℚ)
  ρ := 1 / 2
  P := samplePSD1
  Q := sampleZero1

example (k : ℕ) :
    dotProduct (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) ^ k))
      ((OptimizationDynamics.Complexity.PEP.ratCastMatrix sampleLyap1.P.eval).mulVec
        (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) ^ k))) ≤
      (((1 / 2 : ℚ) : ℝ) ^ 2) ^ k *
        dotProduct (fun _ : Fin 1 ↦ (1 : ℝ))
          ((OptimizationDynamics.Complexity.PEP.ratCastMatrix sampleLyap1.P.eval).mulVec
            (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  (rat_lyapunov_cert_discrete_decay sampleLyap1
    (by
      simp only [RatPSDMatrixCert.verify, sampleLyap1, samplePSD1, Bool.and_eq_true]
      exact ⟨decide_eq_true (fun _ ↦ by norm_num),
        decide_eq_true (by ext i j; fin_cases i; fin_cases j; simp)⟩)
    (by
      simp only [RatPSDMatrixCert.verify, sampleLyap1, sampleZero1, Bool.and_eq_true]
      exact ⟨decide_eq_true (fun _ ↦ by norm_num),
        decide_eq_true (by ext i j; fin_cases i; fin_cases j; simp)⟩)
    (by
      ext i j; fin_cases i; fin_cases j
      simp [sampleLyap1, samplePSD1, sampleZero1, Matrix.mul_apply]; norm_num)
    (fun t _ ↦ (1 / 2 : ℝ) ^ t)
    (fun t ↦ by
      ext i; fin_cases i
      simp [sampleLyap1, OptimizationDynamics.Complexity.PEP.ratCastMatrix, Matrix.mulVec,
        dotProduct, pow_succ'])
    k).2

-- Concrete witness for 27.23: rational duality gap certificate.
example : (2.1 : ℝ) - 2.0 ≤ ((1 / 2 : ℚ) : ℝ) :=
  (rat_duality_gap_cert_sound ⟨11 / 5, 9 / 5, 1 / 2⟩
    (by simp only [decide_eq_true_eq]; norm_num)
    (primalVal := 2.1) (dualVal := 1.9) (optVal := 2.0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

-- Axiom audits for all 22 @[main_result] declarations.
#print axioms strong_implies_weak_convergence_hilbert
#print axioms strong_iff_weak_and_norm_hilbert
#print axioms weak_not_implies_strong_hilbert_separation
#print axioms lp_implies_in_measure_convergence
#print axioms as_implies_in_measure_and_bounded_lipschitz_law
#print axioms in_distribution_not_in_measure_separation
#print axioms finite_equilibrium_existence_chain
#print axioms ce_strictly_larger_than_product_nash
#print axioms tvs_convex_nash_subsumes_finite_mixed
#print axioms markov_perfect_subsumes_stage_nash
#print axioms regret_to_sample_complexity_conversion
#print axioms pac_median_majority_amplification
#print axioms first_order_oracle_vs_sample_rate_separation
#print axioms communication_rounds_consensus_taxonomy
#print axioms dep_dag_acyclic_of_topo_rank
#print axioms dep_dag_well_founded_induction
#print axioms dep_dag_axiom_closure_sound
#print axioms rat_psd_cert_sound_hilbert
#print axioms rat_psd_cert_compose_conic
#print axioms rat_lyapunov_cert_discrete_decay
#print axioms rat_lyapunov_cert_continuous_decay
#print axioms rat_duality_gap_cert_sound
