/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.EvolutionaryESS

/-!
# Tests for Evolutionary Game Dynamics, ESS Stability, and Fisher Ascent

Concrete instantiations:
1. **Rock–Paper–Scissors** (`rpsGameMatrix`): skew-symmetric, exact KL conservation, and
   non-convergence of every non-equilibrium interior orbit to `(1/3, 1/3, 1/3)`.
2. **Hawk–Dove** (`hawkDoveMatrix v c`, `0 < v < c`): exact interior ESS `p* = (v/c, 1 - v/c)` and
   global KL Lyapunov antitonicity on `int Δ(2)`.
3. **Symmetric Coordination Game** (`[[2, 0], [0, 1]]`): Fisher's fundamental theorem variance
   ascent `(d/dt)(xᵀ A x) = 2 Var_x(A x) ≥ 0`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.EvolutionaryESS

open Filter Topology
open scoped Matrix
open OptimizationDynamics.Game
open OptimizationDynamics.Game.Learning.EvolutionaryESS

/-- Classic 3×3 **Rock–Paper–Scissors** payoff matrix. -/
def rpsGameMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i.val + 1) % 3 = j.val then -1
    else 1

theorem rpsGameMatrix_skew : rpsGameMatrixᵀ = -rpsGameMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rpsGameMatrix]

/-- Interior Nash equilibrium `(1/3, 1/3, 1/3)` of Rock–Paper–Scissors. -/
noncomputable def rpsNash : Fin 3 → ℝ := fun _ ↦ 1 / 3

theorem rps_kl_conserved_and_not_tendsto
    {x : ℝ → Fin 3 → ℝ} (hx : IsReplicatorOrbit rpsGameMatrix x)
    (hx0_pos : ∀ i, 0 < x 0 i) (hH0 : 0 < klLyapunov rpsNash (x 0)) :
    (∀ t : ℝ, klLyapunov rpsNash (x t) = klLyapunov rpsNash (x 0)) ∧
    ¬ Tendsto x atTop (𝓝 rpsNash) := by
  have hp_mem : rpsNash ∈ simplex (Fin 3) :=
    ⟨fun _ ↦ by norm_num [rpsNash], by simp [rpsNash]⟩
  have hp_pos : ∀ i, 0 < rpsNash i := fun _ ↦ by norm_num [rpsNash]
  have hnash : ∀ i : Fin 3, (rpsGameMatrix.mulVec rpsNash) i = 0 := fun i ↦ by
    fin_cases i <;> simp [rpsGameMatrix, rpsNash, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨skew_replicator_kl_conserved rpsGameMatrix_skew hp_mem hnash hx hx0_pos,
    skew_replicator_not_tendsto rpsGameMatrix_skew hp_mem hp_pos hnash hx hx0_pos hH0⟩

/-- Classic 2×2 **Hawk–Dove** payoff matrix with reward `v` and fight cost `c` (`0 < v < c`). -/
noncomputable def hawkDoveMatrix (v c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (v - c) / 2 else v)
    else (if j = 0 then 0 else v / 2)

/-- Interior ESS `p* = (v/c, 1 - v/c)` of Hawk–Dove for `0 < v < c`. -/
noncomputable def hawkDoveESS (v c : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then v / c else 1 - v / c

theorem hawkDove_isESS {v c : ℝ} (hv : 0 < v) (hvc : v < c) :
    IsESS (hawkDoveMatrix v c) (hawkDoveESS v c) := by
  have hc : 0 < c := hv.trans hvc
  have hp : hawkDoveESS v c ∈ simplex (Fin 2) :=
    ⟨fun i ↦ by
      fin_cases i
      · exact div_nonneg hv.le hc.le
      · exact sub_nonneg.mpr ((div_le_one hc).mpr hvc.le),
     by simp [hawkDoveESS, Fin.sum_univ_two]⟩
  refine ⟨hp, fun q hq hne ↦ ⟨?_, fun _ ↦ ?_⟩⟩
  · have hrow : ∀ i : Fin 2, ((hawkDoveMatrix v c).mulVec (hawkDoveESS v c)) i =
        (v / 2) * (1 - v / c) := fun i ↦ by
      fin_cases i
      · simp [hawkDoveMatrix, hawkDoveESS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp [hc.ne']; ring
      · simp [hawkDoveMatrix, hawkDoveESS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have heq : symmetricExpectedPayoff (hawkDoveMatrix v c) q (hawkDoveESS v c) =
        symmetricExpectedPayoff (hawkDoveMatrix v c) (hawkDoveESS v c) (hawkDoveESS v c) := by
      have h1 : ∀ w : Fin 2 → ℝ, ∑ i, w i = 1 →
          symmetricExpectedPayoff (hawkDoveMatrix v c) w (hawkDoveESS v c) =
          (v / 2) * (1 - v / c) := fun w hw ↦ by
        simp only [symmetricExpectedPayoff_apply, Matrix.mulVec, dotProduct] at hrow ⊢
        calc ∑ i : Fin 2, ∑ j : Fin 2, w i * hawkDoveMatrix v c i j * hawkDoveESS v c j
            = ∑ i : Fin 2, w i * ∑ j : Fin 2, hawkDoveMatrix v c i j * hawkDoveESS v c j :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i : Fin 2, w i * ((v / 2) * (1 - v / c)) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
          _ = (v / 2) * (1 - v / c) := by rw [← Finset.sum_mul, hw, one_mul]
      rw [h1 q hq.2, h1 (hawkDoveESS v c) hp.2]
    exact heq.le
  · have hq1 : q 1 = 1 - q 0 := by linarith [hq.2, Fin.sum_univ_two q]
    have hq_ne : q 0 ≠ v / c := fun heq ↦ hne (funext fun i ↦ by
      fin_cases i
      · exact heq
      · simp [hawkDoveESS, hq1, heq])
    have hdiff : symmetricExpectedPayoff (hawkDoveMatrix v c) (hawkDoveESS v c) q -
        symmetricExpectedPayoff (hawkDoveMatrix v c) q q =
        (c / 2) * (q 0 - v / c) ^ 2 := by
      simp only [symmetricExpectedPayoff_apply, hawkDoveMatrix, hawkDoveESS, Fin.sum_univ_two, hq1]
      simp; field_simp [hc.ne']; ring
    have hpos : 0 < (c / 2) * (q 0 - v / c) ^ 2 :=
      mul_pos (half_pos hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq_ne))
    linarith

theorem hawkDove_kl_antitone {v c : ℝ} (hv : 0 < v) (hvc : v < c)
    {x : ℝ → Fin 2 → ℝ} (hx : IsReplicatorOrbit (hawkDoveMatrix v c) x)
    (hx0_mem : x 0 ∈ simplex (Fin 2)) (hx0_pos : ∀ i, 0 < x 0 i) :
    Antitone (fun t ↦ klLyapunov (hawkDoveESS v c) (x t)) :=
  ess_interior_kl_antitone (hawkDove_isESS hv hvc)
    (fun i ↦ by
      fin_cases i
      · exact div_pos hv (hv.trans hvc)
      · exact sub_pos.mpr ((div_lt_one (hv.trans hvc)).mpr hvc))
    hx hx0_mem hx0_pos

/-- Symmetric coordination game `[[2, 0], [0, 1]]`: Fisher ascent holds along every orbit. -/
def coordMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0

theorem coord_fisher_ascent {x : ℝ → Fin 2 → ℝ} (hx : IsReplicatorOrbit coordMatrix x)
    (hx0_mem : x 0 ∈ simplex (Fin 2)) (hx0_pos : ∀ i, 0 < x 0 i) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ symmetricExpectedPayoff coordMatrix (x s) (x s)) d t ∧ 0 ≤ d := by
  have hsym : coordMatrixᵀ = coordMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coordMatrix]
  have hf := fisher_fundamental_theorem hsym hx hx0_mem t
    (fun i ↦ (replicator_pos_invariant hx (hx0_pos i) t).le)
  exact ⟨_, hf.1, hf.2⟩

end OptimizationDynamics.Test.Game.Learning.EvolutionaryESS
