/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.HartmanGrobman
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Banach-space stable and unstable invariant manifolds via Lyapunov–Perron (`3.18`)

Formalizes the Hirsch–Pugh–Shub invariant manifold graph theorems on arbitrary real Banach spaces
`E` using the Lyapunov–Perron contraction operator on exponentially weighted path spaces `ℕ →ᵇ E`
(`x n = γ ^ n • y n`) (`[hirsch1977]`):

1. `stable_manifold_graph_banach`: given `S : HyperbolicLinearMap E`, a Lipschitz perturbation
   `g : E → E` with `g 0 = 0`, and any rate `γ` with `S.rs < γ`, `γ * S.ru < 1`, and
   `θ := L * (‖Q‖ / (γ - rs) + ‖P‖ * ru / (1 - γ * ru)) < 1` (requiring no `γ ≤ 1`!), there
   exists a Lipschitz graph `φ_s : S.stableSub → S.unstableSub` with `φ_s 0 = 0` whose graph
   `W^s = {x | S.toUnstable x = φ_s (S.toStable x)}` is forward invariant under `F(x) = A x + g x`,
   satisfies `‖F^[n] x‖ ≤ (1 / (1 - θ)) * ‖S.Q x‖ * γ ^ n`, and equals the exact set of points
   with `O(γ^n)`-bounded forward orbits.
2. `unstable_manifold_graph_banach`: obtained directly by applying
   `stable_manifold_graph_banach` to the reversed hyperbolic splitting `S.symm` and inverse
   homeomorphism `F.symm` (zero duplicated Lyapunov–Perron proof).
3. `stable_manifold_tangent_banach`: when `HasFDerivAt g 0 0` (i.e., `g x = o(‖x‖)`), the stable
   manifold graph is tangent to the linear stable subspace at `0`: `HasFDerivAt φ_s 0 0`.
-/

@[expose] public section

open Filter Metric Set Topology BoundedContinuousFunction

namespace OptimizationDynamics.Dynamics

section LyapunovPerron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma HyperbolicLinearMap.P_A_pow_eq_zero (S : HyperbolicLinearMap E) (k : ℕ)
    {x : E} (hx : S.P x = 0) : S.P ((S.A ^ k) x) = 0 := by
  induction k with
  | zero => rw [pow_zero]; exact hx
  | succ m ihm => rw [pow_succ']; change S.P (S.A ((S.A ^ m) x)) = 0; rw [S.P_A, ihm, map_zero]

omit [CompleteSpace E] in
lemma HyperbolicLinearMap.P_A_symm_pow_eq_self (S : HyperbolicLinearMap E) (k : ℕ)
    {x : E} (hx : S.P x = x) : S.P ((S.A.symm ^ k) x) = (S.A.symm ^ k) x := by
  induction k with
  | zero => rw [pow_zero]; exact hx
  | succ m ihm =>
      rw [pow_succ']
      change S.P (S.A.symm ((S.A.symm ^ m) x)) = (S.A.symm * S.A.symm ^ m) x
      rw [S.P_A_symm, ihm]; rfl

omit [CompleteSpace E] in
/-- Power bound for `A` on `E_s = ker P`. -/
lemma HyperbolicLinearMap.norm_A_pow_s_le (S : HyperbolicLinearMap E) (k : ℕ)
    {x : E} (hx : S.P x = 0) : ‖(S.A ^ k) x‖ ≤ S.rs ^ k * ‖x‖ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
      have hPk : S.P ((S.A ^ k) x) = 0 := S.P_A_pow_eq_zero k hx
      rw [pow_succ']
      change ‖S.A ((S.A ^ k) x)‖ ≤ _
      calc ‖S.A ((S.A ^ k) x)‖ ≤ S.rs * ‖(S.A ^ k) x‖ := S.norm_s_le _ hPk
        _ ≤ S.rs * (S.rs ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih S.r_s_nonneg
        _ = S.rs ^ (k + 1) * ‖x‖ := by rw [pow_succ']; ring

omit [CompleteSpace E] in
/-- Power bound for `A⁻¹` on `E_u = range P`. -/
lemma HyperbolicLinearMap.norm_A_symm_pow_u_le (S : HyperbolicLinearMap E) (k : ℕ)
    {x : E} (hx : S.P x = x) : ‖(S.A.symm ^ k) x‖ ≤ S.ru ^ k * ‖x‖ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
      have hPk : S.P ((S.A.symm ^ k) x) = (S.A.symm ^ k) x := S.P_A_symm_pow_eq_self k hx
      rw [pow_succ']
      change ‖S.A.symm ((S.A.symm ^ k) x)‖ ≤ _
      calc ‖S.A.symm ((S.A.symm ^ k) x)‖ ≤ S.ru * ‖(S.A.symm ^ k) x‖ := S.norm_u_inv_le _ hPk
        _ ≤ S.ru * (S.ru ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih S.r_u_nonneg
        _ = S.ru ^ (k + 1) * ‖x‖ := by rw [pow_succ']; ring

/-- Summability of the unweighted unstable tail for any `O(γ^n)`-bounded sequence `x`. -/
lemma lp_unweighted_tail_summable (S : HyperbolicLinearMap E) {g : E → E} {L : NNReal}
    (hg0 : g 0 = 0) (hg : LipschitzWith L g) {γ C : ℝ} (hγ_pos : 0 < γ)
    (hγ_u : γ * S.ru < 1) {x : ℕ → E} (hx : ∀ m : ℕ, ‖x m‖ ≤ C * γ ^ m) (n : ℕ) :
    Summable fun k : ℕ ↦ (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦
      S.ru * (‖S.P‖ * (L : ℝ) * C * γ ^ n) * (γ * S.ru) ^ k)
    ((summable_geometric_of_lt_one (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u).mul_left _) fun k ↦ ?_
  have hAu := S.norm_A_symm_pow_u_le (k + 1) (S.P_apply_idem (g (x (n + k))))
  have hg_b : ‖g (x (n + k))‖ ≤ (L : ℝ) * (C * γ ^ (n + k)) := by
    have hl : ‖g (x (n + k)) - g 0‖ ≤ (L : ℝ) * ‖x (n + k) - 0‖ := by
      simpa [dist_eq_norm] using hg.dist_le_mul (x (n + k)) 0
    rw [hg0, sub_zero, sub_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hx (n + k)) L.2)
  have hP_b := (S.P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg_b (norm_nonneg _))
  calc ‖(S.A.symm ^ (k + 1)) (S.P (g (x (n + k))))‖
      ≤ S.ru ^ (k + 1) * (‖S.P‖ * ((L : ℝ) * (C * γ ^ (n + k)))) :=
        hAu.trans (mul_le_mul_of_nonneg_left hP_b (pow_nonneg S.r_u_nonneg _))
    _ = S.ru * (‖S.P‖ * (L : ℝ) * C * γ ^ n) * (γ * S.ru) ^ k := by
        rw [pow_succ, pow_add, mul_pow]; ring

/-- **Exact rescaled Lyapunov–Perron operator** on `ℕ →ᵇ E` (representing `x n = γ ^ n • y n`). -/
noncomputable def lyapPerronOp (S : HyperbolicLinearMap E) (g : E → E) {L : NNReal}
    (hg0 : g 0 = 0) (hg : LipschitzWith L g) {γ : ℝ} (hγ_s : S.rs < γ)
    (hγ_u : γ * S.ru < 1) (ξ : S.stableSub) (y : ℕ →ᵇ E) : ℕ →ᵇ E :=
  have hγ_pos : 0 < γ := lt_of_le_of_lt S.r_s_nonneg hγ_s
  let fn : ℕ → E := fun n ↦
    (γ ^ n)⁻¹ • ((S.A ^ n) ξ.1 +
      ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k))) -
      ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k)))))
  have hbound : ∀ n : ℕ, ‖fn n‖ ≤
      ‖ξ‖ + (‖S.Q‖ * (L : ℝ) / (γ - S.rs) +
        ‖S.P‖ * S.ru * (L : ℝ) / (1 - γ * S.ru)) * ‖y‖ := fun n ↦ by
    have hterm1 : (γ ^ n)⁻¹ * ‖(S.A ^ n) ξ.1‖ ≤ ‖ξ‖ := by
      have hs := S.norm_A_pow_s_le n ξ.2
      have hrat : (S.rs / γ) ^ n ≤ 1 :=
        pow_le_one₀ (div_nonneg S.r_s_nonneg hγ_pos.le) ((div_le_one hγ_pos).mpr hγ_s.le)
      calc (γ ^ n)⁻¹ * ‖(S.A ^ n) ξ.1‖
          ≤ (γ ^ n)⁻¹ * (S.rs ^ n * ‖ξ.1‖) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
        _ = (S.rs / γ) ^ n * ‖ξ‖ := by rw [div_pow]; change _ = _ * ‖ξ.1‖; ring
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
        _ = ‖ξ‖ := one_mul _
    have hterm2 : (γ ^ n)⁻¹ * ‖∑ k ∈ Finset.range n,
        (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k)))‖ ≤
        ‖S.Q‖ * (L : ℝ) / (γ - S.rs) * ‖y‖ := by
      have hgeom : ∑ k ∈ Finset.range n, (S.rs / γ) ^ (n - 1 - k) ≤ γ / (γ - S.rs) := by
        rw [Finset.sum_range_reflect (fun j ↦ (S.rs / γ) ^ j) n]
        have hlt : S.rs / γ < 1 := (div_lt_one hγ_pos).mpr hγ_s
        have hnn : 0 ≤ S.rs / γ := div_nonneg S.r_s_nonneg hγ_pos.le
        calc ∑ j ∈ Finset.range n, (S.rs / γ) ^ j
            ≤ ∑' j : ℕ, (S.rs / γ) ^ j :=
              (summable_geometric_of_lt_one hnn hlt).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hnn _)
          _ = (1 - S.rs / γ)⁻¹ := tsum_geometric_of_lt_one hnn hlt
          _ = γ / (γ - S.rs) := by field_simp [hγ_pos.ne', (sub_pos.mpr hγ_s).ne']
      calc (γ ^ n)⁻¹ * ‖∑ k ∈ Finset.range n, _‖
          ≤ (γ ^ n)⁻¹ * ∑ k ∈ Finset.range n, ‖(S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
        _ ≤ ∑ k ∈ Finset.range n,
              γ⁻¹ * (S.rs / γ) ^ (n - 1 - k) * (‖S.Q‖ * (L : ℝ) * ‖y‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hexp : n = (n - 1 - k) + 1 + k := by omega
            have hAs := S.norm_A_pow_s_le (n - 1 - k) (S.P_Q (g (γ ^ k • y k)))
            have hg_b : ‖g (γ ^ k • y k)‖ ≤ (L : ℝ) * (‖y‖ * γ ^ k) := by
              have hl : ‖g (γ ^ k • y k) - g 0‖ ≤ (L : ℝ) * ‖γ ^ k • y k - 0‖ := by
                simpa [dist_eq_norm] using hg.dist_le_mul (γ ^ k • y k) 0
              rw [hg0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (pow_nonneg hγ_pos.le _)]
                at hl
              have hle_k : γ ^ k * ‖y k‖ ≤ ‖y‖ * γ ^ k := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm k) (pow_nonneg hγ_pos.le k)
              exact hl.trans (mul_le_mul_of_nonneg_left hle_k L.2)
            have hQ_b := (S.Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg_b (norm_nonneg _))
            calc (γ ^ n)⁻¹ * ‖(S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k)))‖
                ≤ (γ ^ n)⁻¹ *
                    (S.rs ^ (n - 1 - k) * (‖S.Q‖ * ((L : ℝ) * (‖y‖ * γ ^ k)))) :=
                  mul_le_mul_of_nonneg_left
                    (hAs.trans (mul_le_mul_of_nonneg_left hQ_b (pow_nonneg S.r_s_nonneg _)))
                    (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
              _ = γ⁻¹ * (S.rs / γ) ^ (n - 1 - k) * (‖S.Q‖ * (L : ℝ) * ‖y‖) := by
                  have hgn : γ ^ n = γ ^ (n - 1 - k) * γ * γ ^ k := by
                    calc γ ^ n = γ ^ ((n - 1 - k) + 1 + k) := congrArg (γ ^ ·) hexp
                      _ = γ ^ (n - 1 - k) * γ * γ ^ k := by rw [pow_add, pow_succ]
                  rw [hgn, div_pow]; field_simp [hγ_pos.ne']
        _ = (∑ k ∈ Finset.range n, (S.rs / γ) ^ (n - 1 - k)) *
              (γ⁻¹ * (‖S.Q‖ * (L : ℝ) * ‖y‖)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (γ / (γ - S.rs)) * (γ⁻¹ * (‖S.Q‖ * (L : ℝ) * ‖y‖)) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = ‖S.Q‖ * (L : ℝ) / (γ - S.rs) * ‖y‖ := by
            field_simp [hγ_pos.ne', (sub_pos.mpr hγ_s).ne']
    have hterm3 : (γ ^ n)⁻¹ * ‖∑' k : ℕ,
        (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ ≤
        ‖S.P‖ * S.ru * (L : ℝ) / (1 - γ * S.ru) * ‖y‖ := by
      have hx : ∀ m : ℕ, ‖γ ^ m • y m‖ ≤ ‖y‖ * γ ^ m := fun m ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ_pos.le m), mul_comm]
        exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm m) (pow_nonneg hγ_pos.le m)
      have hs := lp_unweighted_tail_summable S hg0 hg hγ_pos hγ_u hx n
      have hdom : ∀ k : ℕ, ‖(S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ ≤
          S.ru * (‖S.P‖ * (L : ℝ) * ‖y‖ * γ ^ n) * (γ * S.ru) ^ k := fun k ↦ by
        have hAu := S.norm_A_symm_pow_u_le (k + 1) (S.P_apply_idem (g (γ ^ (n + k) • y (n + k))))
        have hl : ‖g (γ ^ (n + k) • y (n + k)) - g 0‖ ≤
            (L : ℝ) * ‖γ ^ (n + k) • y (n + k) - 0‖ := by
          simpa [dist_eq_norm] using hg.dist_le_mul _ 0
        rw [hg0, sub_zero, sub_zero] at hl
        have hg_b := hl.trans (mul_le_mul_of_nonneg_left (hx (n + k)) L.2)
        have hP_b := (S.P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg_b (norm_nonneg _))
        calc ‖(S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖
            ≤ S.ru ^ (k + 1) * (‖S.P‖ * ((L : ℝ) * (‖y‖ * γ ^ (n + k)))) :=
              hAu.trans (mul_le_mul_of_nonneg_left hP_b (pow_nonneg S.r_u_nonneg _))
          _ = S.ru * (‖S.P‖ * (L : ℝ) * ‖y‖ * γ ^ n) * (γ * S.ru) ^ k := by
              rw [pow_succ, pow_add, mul_pow]; ring
      have hs_dom : Summable fun k : ℕ ↦
          S.ru * (‖S.P‖ * (L : ℝ) * ‖y‖ * γ ^ n) * (γ * S.ru) ^ k :=
        (summable_geometric_of_lt_one (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u).mul_left _
      have hs_norm : Summable fun k : ℕ ↦
          ‖(S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hs_dom
      calc (γ ^ n)⁻¹ * ‖∑' k : ℕ, _‖
          ≤ (γ ^ n)⁻¹ * ∑' k : ℕ, S.ru * (‖S.P‖ * (L : ℝ) * ‖y‖ * γ ^ n) * (γ * S.ru) ^ k :=
            mul_le_mul_of_nonneg_left
              (norm_tsum_le_tsum_norm hs_norm |>.trans (hs_norm.tsum_le_tsum hdom hs_dom))
              (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
        _ = (γ ^ n)⁻¹ * (S.ru * (‖S.P‖ * (L : ℝ) * ‖y‖ * γ ^ n) *
              (1 - γ * S.ru)⁻¹) := by
            rw [tsum_mul_left,
              tsum_geometric_of_lt_one (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u]
        _ = ‖S.P‖ * S.ru * (L : ℝ) / (1 - γ * S.ru) * ‖y‖ := by
            field_simp [hγ_pos.ne', (sub_pos.mpr hγ_u).ne']
    have hnorm_fn : ‖fn n‖ = (γ ^ n)⁻¹ * ‖(S.A ^ n) ξ.1 +
        ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k))) -
        ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ := by
      dsimp only [fn]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))]
    rw [hnorm_fn]
    have htri : ‖(S.A ^ n) ξ.1 +
        ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k))) -
        ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ ≤
        ‖(S.A ^ n) ξ.1‖ +
        ‖∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k)))‖ +
        ‖∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
    linarith
  BoundedContinuousFunction.mkOfBound ⟨fn, continuous_of_discreteTopology⟩
    (2 * (‖ξ‖ + (‖S.Q‖ * (L : ℝ) / (γ - S.rs) +
      ‖S.P‖ * S.ru * (L : ℝ) / (1 - γ * S.ru)) * ‖y‖))
    fun n m ↦ by
      calc dist (fn n) (fn m) = ‖fn n - fn m‖ := dist_eq_norm _ _
        _ ≤ ‖fn n‖ + ‖fn m‖ := norm_sub_le _ _
        _ ≤ _ + _ := add_le_add (hbound n) (hbound m)
        _ = _ := by ring

lemma lyapPerronOp_apply (S : HyperbolicLinearMap E) (g : E → E) {L : NNReal}
    (hg0 : g 0 = 0) (hg : LipschitzWith L g) {γ : ℝ} (hγ_s : S.rs < γ)
    (hγ_u : γ * S.ru < 1) (ξ : S.stableSub) (y : ℕ →ᵇ E) (n : ℕ) :
    lyapPerronOp S g hg0 hg hγ_s hγ_u ξ y n =
      (γ ^ n)⁻¹ • ((S.A ^ n) ξ.1 +
        ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y k))) -
        ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k))))) := rfl

end LyapunovPerron

section InvariantManifoldTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space stable manifold graph theorem via Lyapunov–Perron (`[hirsch1977]`).**
Let `S : HyperbolicLinearMap E` be a hyperbolic linear automorphism on an arbitrary real Banach
space `E`, and let `g : E → E` satisfy `g 0 = 0` and `LipschitzWith L g`. For any rate `γ` with
`S.rs < γ`, `γ * S.ru < 1`, and spectral gap condition
`θ := (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru)) < 1`, let
`F x := S.A x + g x`. Then there exists a Lipschitz map `φ_s : S.stableSub → S.unstableSub`
such that `W^s := {x : E | S.toUnstable x = φ_s (S.toStable x)}` satisfies:
1. `φ_s 0 = 0`,
2. `φ_s` is Lipschitz with explicit constant `‖S.P‖ * S.ru * L / ((1 - γ * S.ru) * (1 - θ))`,
3. exact forward invariance `x ∈ W^s → F x ∈ W^s`,
4. exponential decay `x ∈ W^s → ∀ n, ‖F^[n] x‖ ≤ (1 / (1 - θ)) * ‖S.Q x‖ * γ ^ n`, and
5. exact dynamical characterization: `x ∈ W^s ↔ ∃ C ≥ 0, ∀ n, ‖F^[n] x‖ ≤ C * γ ^ n`.
This differs from `[hirsch1977]` by working directly in `ℕ →ᵇ E` via `x n = γ ^ n • y n` with
explicit quantitative constants and without requiring `γ ≤ 1`. -/
@[main_result, cite hirsch1977 "Theorem 4.1, stable manifold graph theorem"
  (relation := adapted)]
theorem stable_manifold_graph_banach (S : HyperbolicLinearMap E) (g : E → E) {L : NNReal}
    (hg0 : g 0 = 0) (hg : LipschitzWith L g) {γ : ℝ}
    (hγ_s : S.rs < γ) (hγ_u : γ * S.ru < 1)
    (hgap : (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru)) < 1) :
    let F : E → E := fun x ↦ S.A x + g x
    let θ : ℝ := (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru))
    let Kφ : NNReal :=
      ⟨‖S.P‖ * S.ru * (L : ℝ) / ((1 - γ * S.ru) * (1 - θ)), by
        exact div_nonneg (by positivity [S.r_u_nonneg])
          (mul_pos (sub_pos.mpr hγ_u) (sub_pos.mpr hgap)).le⟩
    ∃ φ : S.stableSub → S.unstableSub,
      φ 0 = 0 ∧
      LipschitzWith Kφ φ ∧
      let Ws : Set E := {x : E | S.toUnstable x = φ (S.toStable x)}
      MapsTo F Ws Ws ∧
      (∀ x ∈ Ws, ∀ n : ℕ, ‖F^[n] x‖ ≤ (1 / (1 - θ)) * ‖S.Q x‖ * γ ^ n) ∧
      (∀ x : E, x ∈ Ws ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖F^[n] x‖ ≤ C * γ ^ n) := by
  intro F θ Kφ
  have hγ_pos : 0 < γ := lt_of_le_of_lt S.r_s_nonneg hγ_s
  have hθ_nn : 0 ≤ θ := mul_nonneg L.2 (add_nonneg
    (div_nonneg (norm_nonneg _) (sub_pos.mpr hγ_s).le)
    (div_nonneg (mul_nonneg (norm_nonneg _) S.r_u_nonneg) (sub_pos.mpr hγ_u).le))
  let θN : NNReal := ⟨θ, hθ_nn⟩
  let LP : S.stableSub → (ℕ →ᵇ E) → (ℕ →ᵇ E) :=
    fun ξ y ↦ lyapPerronOp S g hg0 hg hγ_s hγ_u ξ y
  have hy_bound : ∀ y : ℕ →ᵇ E, ∀ m : ℕ, ‖γ ^ m • y m‖ ≤ ‖y‖ * γ ^ m := fun y m ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ_pos.le m), mul_comm]
    exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm m) (pow_nonneg hγ_pos.le m)
  have htail_sum : ∀ (y : ℕ →ᵇ E) (n : ℕ), Summable fun k : ℕ ↦
      (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y (n + k)))) :=
    fun y n ↦ lp_unweighted_tail_summable S hg0 hg hγ_pos hγ_u (hy_bound y) n
  have hg_diff_b : ∀ (y₁ y₂ : ℕ →ᵇ E) (m : ℕ),
      ‖g (γ ^ m • y₁ m) - g (γ ^ m • y₂ m)‖ ≤ (L : ℝ) * dist y₁ y₂ * γ ^ m := fun y₁ y₂ m ↦ by
    have hl : ‖g (γ ^ m • y₁ m) - g (γ ^ m • y₂ m)‖ ≤
        (L : ℝ) * ‖γ ^ m • y₁ m - γ ^ m • y₂ m‖ := by
      simpa [dist_eq_norm] using hg.dist_le_mul _ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hγ_pos.le m)] at hl
    have hsub : ‖y₁ m - y₂ m‖ ≤ dist y₁ y₂ := by
      simpa [dist_eq_norm] using dist_coe_le_dist (f := y₁) (g := y₂) m
    calc ‖g (γ ^ m • y₁ m) - g (γ ^ m • y₂ m)‖
        ≤ (L : ℝ) * (γ ^ m * ‖y₁ m - y₂ m‖) := hl
      _ ≤ (L : ℝ) * (γ ^ m * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsub (pow_nonneg hγ_pos.le m)) L.2
      _ = (L : ℝ) * dist y₁ y₂ * γ ^ m := by ring
  have hdiff_s : ∀ (y₁ y₂ : ℕ →ᵇ E) (n : ℕ),
      (γ ^ n)⁻¹ * ‖∑ k ∈ Finset.range n,
          (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k)))‖ ≤
        (L : ℝ) * (‖S.Q‖ / (γ - S.rs)) * dist y₁ y₂ := fun y₁ y₂ n ↦ by
    have hgeom : ∑ k ∈ Finset.range n, (S.rs / γ) ^ (n - 1 - k) ≤ γ / (γ - S.rs) := by
      rw [Finset.sum_range_reflect (fun j ↦ (S.rs / γ) ^ j) n]
      have hlt : S.rs / γ < 1 := (div_lt_one hγ_pos).mpr hγ_s
      have hnn : 0 ≤ S.rs / γ := div_nonneg S.r_s_nonneg hγ_pos.le
      calc ∑ j ∈ Finset.range n, (S.rs / γ) ^ j
          ≤ ∑' j : ℕ, (S.rs / γ) ^ j :=
            (summable_geometric_of_lt_one hnn hlt).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hnn _)
        _ = (1 - S.rs / γ)⁻¹ := tsum_geometric_of_lt_one hnn hlt
        _ = γ / (γ - S.rs) := by field_simp [hγ_pos.ne', (sub_pos.mpr hγ_s).ne']
    calc (γ ^ n)⁻¹ * ‖∑ k ∈ Finset.range n, _‖
        ≤ (γ ^ n)⁻¹ * ∑ k ∈ Finset.range n,
            ‖(S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k)))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
      _ ≤ ∑ k ∈ Finset.range n,
            γ⁻¹ * (S.rs / γ) ^ (n - 1 - k) * (‖S.Q‖ * (L : ℝ) * dist y₁ y₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < n := Finset.mem_range.mp hk
          have hexp : n = (n - 1 - k) + 1 + k := by omega
          have hAs := S.norm_A_pow_s_le (n - 1 - k) (S.P_Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k)))
          have hQ_b := (S.Q.le_opNorm (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k))).trans
            (mul_le_mul_of_nonneg_left (hg_diff_b y₁ y₂ k) (norm_nonneg _))
          calc (γ ^ n)⁻¹ * ‖(S.A ^ (n - 1 - k)) _‖
              ≤ (γ ^ n)⁻¹ * (S.rs ^ (n - 1 - k) * (‖S.Q‖ * ((L : ℝ) * dist y₁ y₂ * γ ^ k))) :=
                mul_le_mul_of_nonneg_left
                  (hAs.trans (mul_le_mul_of_nonneg_left hQ_b (pow_nonneg S.r_s_nonneg _)))
                  (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
            _ = γ⁻¹ * (S.rs / γ) ^ (n - 1 - k) * (‖S.Q‖ * (L : ℝ) * dist y₁ y₂) := by
                have hgn : γ ^ n = γ ^ (n - 1 - k) * γ * γ ^ k := by
                  calc γ ^ n = γ ^ ((n - 1 - k) + 1 + k) := congrArg (γ ^ ·) hexp
                    _ = γ ^ (n - 1 - k) * γ * γ ^ k := by rw [pow_add, pow_succ]
                rw [hgn, div_pow]; field_simp [hγ_pos.ne']
      _ = (∑ k ∈ Finset.range n, (S.rs / γ) ^ (n - 1 - k)) *
            (γ⁻¹ * (‖S.Q‖ * (L : ℝ) * dist y₁ y₂)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (γ / (γ - S.rs)) * (γ⁻¹ * (‖S.Q‖ * (L : ℝ) * dist y₁ y₂)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (L : ℝ) * (‖S.Q‖ / (γ - S.rs)) * dist y₁ y₂ := by
          field_simp [hγ_pos.ne', (sub_pos.mpr hγ_s).ne']
  have hdiff_u : ∀ (y₁ y₂ : ℕ →ᵇ E) (n : ℕ),
      (γ ^ n)⁻¹ * ‖(∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k))))) -
       (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k)))))‖ ≤
        (L : ℝ) * (‖S.P‖ * S.ru / (1 - γ * S.ru)) * dist y₁ y₂ := fun y₁ y₂ n ↦ by
    rw [← (htail_sum y₁ n).tsum_sub (htail_sum y₂ n)]
    have hdom : ∀ k : ℕ, ‖(S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k)))) -
        (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k))))‖ ≤
        S.ru * (‖S.P‖ * (L : ℝ) * dist y₁ y₂ * γ ^ n) * (γ * S.ru) ^ k := fun k ↦ by
      rw [← map_sub, ← map_sub]
      have hAu := S.norm_A_symm_pow_u_le (k + 1)
        (S.P_apply_idem (g (γ ^ (n + k) • y₁ (n + k)) - g (γ ^ (n + k) • y₂ (n + k))))
      have hP_b := (S.P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hg_diff_b y₁ y₂ (n + k)) (norm_nonneg _))
      calc ‖(S.A.symm ^ (k + 1)) _‖
          ≤ S.ru ^ (k + 1) * (‖S.P‖ * ((L : ℝ) * dist y₁ y₂ * γ ^ (n + k))) :=
            hAu.trans (mul_le_mul_of_nonneg_left hP_b (pow_nonneg S.r_u_nonneg _))
        _ = S.ru * (‖S.P‖ * (L : ℝ) * dist y₁ y₂ * γ ^ n) * (γ * S.ru) ^ k := by
            rw [pow_succ, pow_add, mul_pow]; ring
    have hs_dom : Summable fun k : ℕ ↦
        S.ru * (‖S.P‖ * (L : ℝ) * dist y₁ y₂ * γ ^ n) * (γ * S.ru) ^ k :=
      (summable_geometric_of_lt_one (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u).mul_left _
    have hs_diff_norm : Summable fun k : ℕ ↦
        ‖(S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k)))) -
          (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k))))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hs_dom
    calc (γ ^ n)⁻¹ * ‖∑' k : ℕ, _‖
        ≤ (γ ^ n)⁻¹ * ∑' k : ℕ,
            S.ru * (‖S.P‖ * (L : ℝ) * dist y₁ y₂ * γ ^ n) * (γ * S.ru) ^ k :=
          mul_le_mul_of_nonneg_left
            (norm_tsum_le_tsum_norm hs_diff_norm |>.trans
              (hs_diff_norm.tsum_le_tsum hdom hs_dom))
            (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
      _ = (γ ^ n)⁻¹ * (S.ru * (‖S.P‖ * (L : ℝ) * dist y₁ y₂ * γ ^ n) * (1 - γ * S.ru)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u]
      _ = (L : ℝ) * (‖S.P‖ * S.ru / (1 - γ * S.ru)) * dist y₁ y₂ := by
          field_simp [hγ_pos.ne', (sub_pos.mpr hγ_u).ne']
  have hLP_contr : ∀ ξ : S.stableSub, ContractingWith θN (LP ξ) := fun ξ ↦ by
    refine ⟨by exact_mod_cast hgap, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    refine (dist_le (mul_nonneg hθ_nn dist_nonneg)).mpr fun n ↦ ?_
    rw [dist_eq_norm]
    have hsplit : LP ξ y₁ n - LP ξ y₂ n =
        (γ ^ n)⁻¹ • (∑ k ∈ Finset.range n,
          (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k))) -
        ((∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k))))) -
         (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k))))))) := by
      dsimp only [LP]; rw [lyapPerronOp_apply, lyapPerronOp_apply]
      rw [← smul_sub]; congr 1
      have hs_eq : (∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k)))) -
          (∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₂ k)))) =
          ∑ k ∈ Finset.range n,
            (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← map_sub, ← map_sub]
      rw [← hs_eq]; abel
    rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))]
    have htri : ‖∑ k ∈ Finset.range n,
          (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k))) -
        ((∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k))))) -
         (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k))))))‖ ≤
        ‖∑ k ∈ Finset.range n,
          (S.A ^ (n - 1 - k)) (S.Q (g (γ ^ k • y₁ k) - g (γ ^ k • y₂ k)))‖ +
        ‖(∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₁ (n + k))))) -
         (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (n + k) • y₂ (n + k)))))‖ :=
      norm_sub_le _ _
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
    have hs := hdiff_s y₁ y₂ n
    have hu := hdiff_u y₁ y₂ n
    change _ ≤ θ * dist y₁ y₂
    dsimp only [θ]
    linarith
  let yStar : S.stableSub → (ℕ →ᵇ E) := fun ξ ↦ (hLP_contr ξ).fixedPoint (LP ξ)
  have hyStar_zero : yStar 0 = 0 := by
    have hfix0 : LP 0 0 = 0 := by
      ext n
      dsimp only [LP]; rw [lyapPerronOp_apply]
      simp [hg0]
    exact ((hLP_contr 0).fixedPoint_unique hfix0).symm
  have hyStar_lip : ∀ ξ₁ ξ₂ : S.stableSub,
      dist (yStar ξ₁) (yStar ξ₂) ≤ (1 / (1 - θ)) * ‖ξ₁ - ξ₂‖ := fun ξ₁ ξ₂ ↦ by
    have h1 : yStar ξ₁ = LP ξ₁ (yStar ξ₁) := (hLP_contr ξ₁).fixedPoint_isFixedPt.symm
    have h2 : yStar ξ₂ = LP ξ₂ (yStar ξ₂) := (hLP_contr ξ₂).fixedPoint_isFixedPt.symm
    have hd_ξ : dist (LP ξ₁ (yStar ξ₂)) (LP ξ₂ (yStar ξ₂)) ≤ ‖ξ₁ - ξ₂‖ := by
      refine (dist_le (norm_nonneg _)).mpr fun n ↦ ?_
      rw [dist_eq_norm]
      have heq : LP ξ₁ (yStar ξ₂) n - LP ξ₂ (yStar ξ₂) n =
          (γ ^ n)⁻¹ • (S.A ^ n) (ξ₁.1 - ξ₂.1) := by
        dsimp only [LP]; rw [lyapPerronOp_apply, lyapPerronOp_apply]
        rw [← smul_sub, map_sub]; congr 1; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))]
      have hP0 : S.P (ξ₁.1 - ξ₂.1) = 0 := by
        rw [map_sub, show S.P ξ₁.1 = 0 from ξ₁.2, show S.P ξ₂.1 = 0 from ξ₂.2, sub_self]
      have hs := S.norm_A_pow_s_le n hP0
      have hrat : (S.rs / γ) ^ n ≤ 1 :=
        pow_le_one₀ (div_nonneg S.r_s_nonneg hγ_pos.le) ((div_le_one hγ_pos).mpr hγ_s.le)
      calc (γ ^ n)⁻¹ * ‖(S.A ^ n) (ξ₁.1 - ξ₂.1)‖
          ≤ (γ ^ n)⁻¹ * (S.rs ^ n * ‖ξ₁.1 - ξ₂.1‖) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (pow_nonneg hγ_pos.le n))
        _ = (S.rs / γ) ^ n * ‖ξ₁ - ξ₂‖ := by
            rw [div_pow]; change _ = _ * ‖ξ₁.1 - ξ₂.1‖; ring
        _ ≤ 1 * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
        _ = ‖ξ₁ - ξ₂‖ := one_mul _
    have htri : dist (yStar ξ₁) (yStar ξ₂) ≤ θ * dist (yStar ξ₁) (yStar ξ₂) + ‖ξ₁ - ξ₂‖ := by
      calc dist (yStar ξ₁) (yStar ξ₂)
          = dist (LP ξ₁ (yStar ξ₁)) (LP ξ₂ (yStar ξ₂)) := by rw [← h1, ← h2]
        _ ≤ dist (LP ξ₁ (yStar ξ₁)) (LP ξ₁ (yStar ξ₂)) +
              dist (LP ξ₁ (yStar ξ₂)) (LP ξ₂ (yStar ξ₂)) := dist_triangle _ _ _
        _ ≤ θ * dist (yStar ξ₁) (yStar ξ₂) + ‖ξ₁ - ξ₂‖ :=
            add_le_add ((hLP_contr ξ₁).2.dist_le_mul _ _) hd_ξ
    have hpos : 0 < 1 - θ := sub_pos.mpr hgap
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]; linarith
  -- Equivalence: `LP ξ y = y` iff `x n = γ^n • y n` is an orbit of `F` with `Q (x 0) = ξ`.
  have hfix_iff : ∀ (ξ : S.stableSub) (y : ℕ →ᵇ E),
      LP ξ y = y ↔
        S.Q (y 0) = ξ.1 ∧ ∀ n : ℕ, γ ^ (n + 1) • y (n + 1) = F (γ ^ n • y n) := by
    intro ξ y
    let x : ℕ → E := fun n ↦ γ ^ n • y n
    have hx_b : ∀ m, ‖x m‖ ≤ ‖y‖ * γ ^ m := hy_bound y
    constructor
    · intro hy
      have hx_eq : ∀ n : ℕ, x n = (S.A ^ n) ξ.1 +
          ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (x k))) -
          ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))) := fun n ↦ by
        have h := congrArg (fun z : ℕ →ᵇ E ↦ γ ^ n • z n) hy
        dsimp only [LP] at h; rw [lyapPerronOp_apply] at h
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hγ_pos.ne'), one_smul] at h
        exact h.symm
      constructor
      · have h0 := hx_eq 0
        have hP3 : S.Q (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (0 + k))))) = 0 := by
          rw [S.Q.map_tsum (htail_sum y 0)]
          rw [show (fun k : ℕ ↦ S.Q ((S.A.symm ^ (k + 1)) (S.P (g (x (0 + k)))))) = 0 from
            funext fun k ↦ by
              change S.Q ((S.A.symm ^ (k + 1)) (S.P (g (x (0 + k))))) = 0
              rw [S.Q_apply, S.P_A_symm_pow_eq_self (k + 1) (S.P_apply_idem _), sub_self]]
          exact tsum_zero
        have h0' := congrArg S.Q h0
        have hq1 : S.Q ((1 : E ≃L[ℝ] E) ξ.1) = ξ.1 := by
          change S.Q ξ.1 = ξ.1; rw [S.Q_apply, show S.P ξ.1 = 0 from ξ.2, sub_zero]
        simp only [x, pow_zero, one_smul, Finset.range_zero, Finset.sum_empty, add_zero,
          map_sub, hP3, sub_zero, hq1] at h0'
        exact h0'
      · intro n
        have hQ_step : S.Q (x (n + 1)) = S.A (S.Q (x n)) + S.Q (g (x n)) := by
          have hQ : ∀ m, S.Q (x m) = (S.A ^ m) ξ.1 +
              ∑ k ∈ Finset.range m, (S.A ^ (m - 1 - k)) (S.Q (g (x k))) := fun m ↦ by
            have := congrArg S.Q (hx_eq m)
            have h3 : S.Q (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (m + k))))) = 0 := by
              rw [S.Q.map_tsum (htail_sum y m)]
              rw [show (fun k : ℕ ↦ S.Q ((S.A.symm ^ (k + 1)) (S.P (g (x (m + k)))))) = 0 from
                funext fun k ↦ by
                  change S.Q ((S.A.symm ^ (k + 1)) (S.P (g (x (m + k))))) = 0
                  rw [S.Q_apply, S.P_A_symm_pow_eq_self (k + 1) (S.P_apply_idem _), sub_self]]
              exact tsum_zero
            have h1 : S.Q ((S.A ^ m) ξ.1) = (S.A ^ m) ξ.1 := by
              rw [S.Q_apply, S.P_A_pow_eq_zero m ξ.2, sub_zero]
            have h2 : S.Q (∑ k ∈ Finset.range m, (S.A ^ (m - 1 - k)) (S.Q (g (x k)))) =
                ∑ k ∈ Finset.range m, (S.A ^ (m - 1 - k)) (S.Q (g (x k))) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
                rw [S.Q_apply, S.P_A_pow_eq_zero _ (S.P_Q _), sub_zero]
            rw [map_sub, map_add, h1, h2, h3, sub_zero] at this
            exact this
          rw [hQ (n + 1), hQ n, Finset.sum_range_succ, map_add, map_sum]
          have hsum_eq : ∑ k ∈ Finset.range n, (S.A ^ (n + 1 - 1 - k)) (S.Q (g (x k))) =
              ∑ k ∈ Finset.range n, S.A ((S.A ^ (n - 1 - k)) (S.Q (g (x k)))) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
            rw [hexp, pow_succ']; rfl
          rw [hsum_eq, show n + 1 - 1 - n = 0 by omega, pow_zero]
          change (S.A ^ (n + 1)) ξ.1 + (_ + S.Q (g (x n))) = _
          rw [pow_succ']; change S.A ((S.A ^ n) ξ.1) + _ = _; abel
        have hP_step : S.P (x (n + 1)) = S.A (S.P (x n)) + S.P (g (x n)) := by
          have hP : ∀ m, S.P (x m) =
              - ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (m + k)))) := fun m ↦ by
            have := congrArg S.P (hx_eq m)
            have h1 : S.P ((S.A ^ m) ξ.1) = 0 := S.P_A_pow_eq_zero m ξ.2
            have h2 : S.P (∑ k ∈ Finset.range m, (S.A ^ (m - 1 - k)) (S.Q (g (x k)))) = 0 := by
              rw [map_sum]; exact Finset.sum_eq_zero fun k _ ↦ S.P_A_pow_eq_zero _ (S.P_Q _)
            have h3 : S.P (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (m + k))))) =
                ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (m + k)))) := by
              rw [S.P.map_tsum (htail_sum y m)]
              exact tsum_congr fun k ↦ S.P_A_symm_pow_eq_self (k + 1) (S.P_apply_idem _)
            rw [map_sub, map_add, h1, h2, h3, add_zero, zero_sub] at this
            exact this
          rw [hP n, hP (n + 1)]
          have hshift := (htail_sum y n).tsum_eq_zero_add
          simp only [zero_add, pow_one, add_zero] at hshift
          have hrew : ∑' k : ℕ, (S.A.symm ^ (k + 1 + 1)) (S.P (g (x (n + (k + 1))))) =
              S.A.symm (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (n + 1 + k))))) := by
            rw [S.A.symm.map_tsum]
            refine tsum_congr fun k ↦ ?_
            rw [show n + (k + 1) = n + 1 + k by omega, pow_succ']; rfl
          rw [hrew] at hshift
          have happ := congrArg S.A hshift
          rw [map_add, S.A.apply_symm_apply, S.A.apply_symm_apply] at happ
          change _ = S.A (- _) + S.P (g (x n))
          rw [map_neg, happ]; abel
        calc x (n + 1) = S.Q (x (n + 1)) + S.P (x (n + 1)) := (S.add_Q_P _).symm
          _ = (S.A (S.Q (x n)) + S.Q (g (x n))) + (S.A (S.P (x n)) + S.P (g (x n))) := by
              rw [hQ_step, hP_step]
          _ = S.A (S.Q (x n) + S.P (x n)) + (S.Q (g (x n)) + S.P (g (x n))) := by
              rw [S.A.map_add]; abel
          _ = S.A (x n) + g (x n) := by rw [S.add_Q_P, S.add_Q_P]
    · rintro ⟨hQ0, hstep⟩
      have hQ : ∀ n : ℕ, S.Q (x n) = (S.A ^ n) ξ.1 +
          ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (x k))) := by
        intro n
        induction n with
        | zero =>
            rw [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]
            have h1ξ : (1 : E ≃L[ℝ] E) ξ.1 = ξ.1 := rfl
            rw [h1ξ]; simpa [x] using hQ0
        | succ n ih =>
            have hs : S.Q (x (n + 1)) = S.A (S.Q (x n)) + S.Q (g (x n)) := by
              have := congrArg S.Q (hstep n)
              simpa only [F, map_add, S.Q_A] using this
            rw [hs, ih, map_add, map_sum, Finset.sum_range_succ]
            have hsum_eq : ∑ k ∈ Finset.range n, S.A ((S.A ^ (n - 1 - k)) (S.Q (g (x k)))) =
                ∑ k ∈ Finset.range n, (S.A ^ (n + 1 - 1 - k)) (S.Q (g (x k))) :=
              Finset.sum_congr rfl fun k hk ↦ by
                have hk_lt : k < n := Finset.mem_range.mp hk
                rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ']; rfl
            rw [hsum_eq, show n + 1 - 1 - n = 0 by omega, pow_zero]
            have h1g : (1 : E ≃L[ℝ] E) (S.Q (g (x n))) = S.Q (g (x n)) := rfl
            have hmulA : (S.A * S.A ^ n) ξ.1 = S.A ((S.A ^ n) ξ.1) := rfl
            rw [h1g, pow_succ', hmulA]; abel
      have hP : ∀ n : ℕ, S.P (x n) =
          - ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))) := fun n ↦ by
        have htelescope : ∀ N : ℕ, S.P (x n) =
            (S.A.symm ^ N) (S.P (x (n + N))) -
              ∑ k ∈ Finset.range N, (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))) := by
          intro N
          induction N with
          | zero => rw [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.add_zero]; rfl
          | succ N ih =>
              have hs : S.P (x (n + N)) =
                  S.A.symm (S.P (x (n + N + 1))) - S.A.symm (S.P (g (x (n + N)))) := by
                have := congrArg (fun z ↦ S.A.symm (S.P z)) (hstep (n + N))
                simp only [F, map_add, S.P_A, S.A.symm_apply_apply] at this
                exact eq_sub_of_add_eq this.symm
              rw [ih, show n + (N + 1) = n + N + 1 by omega, Finset.sum_range_succ, hs, map_sub]
              have h1 : (S.A.symm ^ N) (S.A.symm (S.P (x (n + N + 1)))) =
                  (S.A.symm ^ (N + 1)) (S.P (x (n + N + 1))) := by rw [pow_succ]; rfl
              have h2 : (S.A.symm ^ N) (S.A.symm (S.P (g (x (n + N))))) =
                  (S.A.symm ^ (N + 1)) (S.P (g (x (n + N)))) := by rw [pow_succ]; rfl
              rw [h1, h2]; abel
        have hrem_lim : Tendsto (fun N : ℕ ↦ (S.A.symm ^ N) (S.P (x (n + N)))) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
            (g := fun N : ℕ ↦ (‖S.P‖ * ‖y‖ * γ ^ n) * (γ * S.ru) ^ N)
            (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_)
          · calc ‖(S.A.symm ^ N) (S.P (x (n + N)))‖
                ≤ S.ru ^ N * (‖S.P‖ * (‖y‖ * γ ^ (n + N))) :=
                  (S.norm_A_symm_pow_u_le N (S.P_apply_idem _)).trans
                    (mul_le_mul_of_nonneg_left ((S.P.le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left (hx_b (n + N)) (norm_nonneg _)))
                      (pow_nonneg S.r_u_nonneg N))
              _ = (‖S.P‖ * ‖y‖ * γ ^ n) * (γ * S.ru) ^ N := by rw [pow_add, mul_pow]; ring
          · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
              (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u).const_mul (‖S.P‖ * ‖y‖ * γ ^ n)
        have hsum_lim := (htail_sum y n).hasSum.tendsto_sum_nat
        have hlim := hrem_lim.sub hsum_lim
        rw [zero_sub] at hlim
        have hconst : Tendsto (fun N : ℕ ↦ (S.A.symm ^ N) (S.P (x (n + N))) -
            ∑ k ∈ Finset.range N, (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))))
            atTop (𝓝 (S.P (x n))) :=
          tendsto_const_nhds.congr fun N ↦ htelescope N
        exact tendsto_nhds_unique hconst hlim
      ext n
      have hsum_eq : x n = (S.A ^ n) ξ.1 +
          ∑ k ∈ Finset.range n, (S.A ^ (n - 1 - k)) (S.Q (g (x k))) -
          ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (x (n + k)))) := by
        rw [← S.add_Q_P (x n), hQ n, hP n]; abel
      dsimp only [LP]; rw [lyapPerronOp_apply]
      rw [← hsum_eq]; simp [x, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hγ_pos.ne')]
  -- Define `φ : S.stableSub → S.unstableSub` as `φ ξ = S.toUnstable (yStar ξ 0)`.
  let φ : S.stableSub → S.unstableSub := fun ξ ↦ S.toUnstable (yStar ξ 0)
  have hφ0 : φ 0 = 0 := by simp [φ, hyStar_zero]
  have hφ_lip : LipschitzWith Kφ φ := LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    have hp : ∀ ξ : S.stableSub, (φ ξ).1 =
        - ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (0 + k) • yStar ξ (0 + k)))) := fun ξ ↦ by
      have h := congrArg (fun z : ℕ →ᵇ E ↦ S.P (z 0))
        ((hLP_contr ξ).fixedPoint_isFixedPt.symm : yStar ξ = LP ξ (yStar ξ))
      have h3 : S.P (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (0 + k) • yStar ξ (0 + k))))) =
          ∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (0 + k) • yStar ξ (0 + k)))) := by
        rw [S.P.map_tsum (htail_sum (yStar ξ) 0)]
        exact tsum_congr fun k ↦ S.P_A_symm_pow_eq_self (k + 1) (S.P_apply_idem _)
      dsimp only [LP] at h; rw [lyapPerronOp_apply] at h
      have h1 : S.P ((1 : E ≃L[ℝ] E) ξ.1) = 0 := ξ.2
      simp only [pow_zero, inv_one, one_smul, Finset.range_zero, Finset.sum_empty, add_zero,
        map_sub, h1, zero_sub] at h
      rw [h3] at h
      exact h
    calc dist (φ ξ₁) (φ ξ₂) = ‖(φ ξ₁).1 - (φ ξ₂).1‖ := dist_eq_norm _ _
      _ = ‖(∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (0 + k) • yStar ξ₁ (0 + k))))) -
           (∑' k : ℕ, (S.A.symm ^ (k + 1)) (S.P (g (γ ^ (0 + k) • yStar ξ₂ (0 + k)))))‖ := by
          rw [hp ξ₁, hp ξ₂, neg_sub_neg, norm_sub_rev]
      _ ≤ (L : ℝ) * (‖S.P‖ * S.ru / (1 - γ * S.ru)) * dist (yStar ξ₁) (yStar ξ₂) := by
          simpa using hdiff_u (yStar ξ₁) (yStar ξ₂) 0
      _ ≤ (L : ℝ) * (‖S.P‖ * S.ru / (1 - γ * S.ru)) * ((1 / (1 - θ)) * ‖ξ₁ - ξ₂‖) :=
          mul_le_mul_of_nonneg_left (hyStar_lip ξ₁ ξ₂) (by positivity [S.r_u_nonneg])
      _ = (Kφ : ℝ) * dist ξ₁ ξ₂ := by
          rw [dist_eq_norm]
          change _ = (‖S.P‖ * S.ru * (L : ℝ) / ((1 - γ * S.ru) * (1 - θ))) * _
          field_simp [(sub_pos.mpr hγ_u).ne', (sub_pos.mpr hgap).ne']
  -- Exact characterization: `x ∈ Ws ↔ ∃ C ≥ 0, ∀ n, ‖F^[n] x‖ ≤ C * γ ^ n`.
  have hchar : ∀ x : E, S.toUnstable x = φ (S.toStable x) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖F^[n] x‖ ≤ C * γ ^ n := fun x ↦ by
    constructor
    · intro hx
      let ξ := S.toStable x
      have hy_fix := (hfix_iff ξ (yStar ξ)).mp (hLP_contr ξ).fixedPoint_isFixedPt
      have hy0_eq : yStar ξ 0 = x := by
        rw [← S.add_Q_P (yStar ξ 0), ← S.add_Q_P x, hy_fix.1]
        have hP : S.P (yStar ξ 0) = S.P x := (congrArg Subtype.val hx).symm
        rw [hP]; rfl
      have horb : ∀ n : ℕ, F^[n] x = γ ^ n • yStar ξ n := fun n ↦ by
        induction n with
        | zero => simpa using hy0_eq.symm
        | succ n ih => rw [Function.iterate_succ_apply', ih, ← hy_fix.2 n]
      exact ⟨‖yStar ξ‖, norm_nonneg _, fun n ↦ by rw [horb n]; exact hy_bound (yStar ξ) n⟩
    · rintro ⟨C, hC_nn, hC⟩
      let y : ℕ →ᵇ E := BoundedContinuousFunction.mkOfBound
        ⟨fun n ↦ (γ ^ n)⁻¹ • F^[n] x, continuous_of_discreteTopology⟩ (2 * C) fun n m ↦ by
          have hb : ∀ k, ‖(γ ^ k)⁻¹ • F^[k] x‖ ≤ C := fun k ↦ by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hγ_pos.le k))]
            calc (γ ^ k)⁻¹ * ‖F^[k] x‖ ≤ (γ ^ k)⁻¹ * (C * γ ^ k) :=
                  mul_le_mul_of_nonneg_left (hC k) (inv_nonneg.mpr (pow_nonneg hγ_pos.le k))
              _ = C := by field_simp [pow_ne_zero k hγ_pos.ne']
          calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
            _ ≤ _ + _ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (hb n) (hb m)
            _ = 2 * C := by ring
      have hy_fix : LP (S.toStable x) y = y := (hfix_iff (S.toStable x) y).mpr
        ⟨by simp [y]; rfl, fun n ↦ by
          change γ ^ (n + 1) • ((γ ^ (n + 1))⁻¹ • F^[n + 1] x) =
            F (γ ^ n • ((γ ^ n)⁻¹ • F^[n] x))
          rw [smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hγ_pos.ne'),
            mul_inv_cancel₀ (pow_ne_zero _ hγ_pos.ne'), one_smul, one_smul,
            Function.iterate_succ_apply']⟩
      have hy_eq : y = yStar (S.toStable x) := (hLP_contr _).fixedPoint_unique hy_fix
      apply Subtype.ext
      have h0 := congrArg (fun z : ℕ →ᵇ E ↦ S.P (z 0)) hy_eq
      change S.P (y 0) = S.P (yStar (S.toStable x) 0) at h0
      rw [show y 0 = x by simp [y]] at h0
      exact h0
  refine ⟨φ, hφ0, hφ_lip, ?_, ?_, hchar⟩
  · intro x hx
    obtain ⟨C, hC_nn, hC⟩ := (hchar x).mp hx
    exact (hchar (F x)).mpr ⟨C * γ, mul_nonneg hC_nn hγ_pos.le, fun n ↦ by
      rw [← Function.iterate_succ_apply F n x]
      calc ‖F^[n + 1] x‖ ≤ C * γ ^ (n + 1) := hC (n + 1)
        _ = C * γ * γ ^ n := by rw [pow_succ]; ring⟩
  · intro x hx n
    let ξ := S.toStable x
    have hy_fix := (hfix_iff ξ (yStar ξ)).mp (hLP_contr ξ).fixedPoint_isFixedPt
    have hy0_eq : yStar ξ 0 = x := by
      rw [← S.add_Q_P (yStar ξ 0), ← S.add_Q_P x, hy_fix.1]
      have hP : S.P (yStar ξ 0) = S.P x := (congrArg Subtype.val hx).symm
      rw [hP]; rfl
    have horb : F^[n] x = γ ^ n • yStar ξ n := by
      induction n with
      | zero => simpa using hy0_eq.symm
      | succ n ih => rw [Function.iterate_succ_apply', ih, ← hy_fix.2 n]
    have hnorm_y : ‖yStar ξ‖ ≤ (1 / (1 - θ)) * ‖S.Q x‖ := by
      have := hyStar_lip ξ 0
      rw [hyStar_zero, dist_zero_right, sub_zero] at this
      exact this
    rw [horb]
    calc ‖γ ^ n • yStar ξ n‖ ≤ ‖yStar ξ‖ * γ ^ n := hy_bound (yStar ξ) n
      _ ≤ (1 / (1 - θ)) * ‖S.Q x‖ * γ ^ n :=
          mul_le_mul_of_nonneg_right hnorm_y (pow_nonneg hγ_pos.le n)

/-- **Banach-space unstable manifold graph theorem (`[hirsch1977]`).** Obtained directly by
applying `stable_manifold_graph_banach` to the reversed hyperbolic splitting `S.symm` and inverse
homeomorphism `F.symm` (zero duplicated Lyapunov–Perron proof). This differs from `[hirsch1977]`
by deriving the unstable manifold as an immediate symmetry corollary of the weighted Banach-space
stable manifold theorem. -/
@[main_result, cite hirsch1977 "Theorem 4.1, unstable manifold graph theorem"
  (relation := adapted)]
theorem unstable_manifold_graph_banach (S : HyperbolicLinearMap E) (g : E →ᵇ E) {L : NNReal}
    (hg0 : g 0 = 0) (hg : LipschitzWith L g)
    (hLinv : ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) < 1) {γ : ℝ}
    (hγ_u : S.ru < γ) (hγ_s : γ * S.rs < 1)
    (hgap : (‖S.A.symm.toContinuousLinearMap‖ ^ 2 * (L : ℝ) /
        (1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ))) *
      (‖S.P‖ / (γ - S.ru) + ‖S.Q‖ * S.rs / (1 - γ * S.rs)) < 1) :
    let F := S.perturbedHomeomorph g hg hLinv
    let Lg : ℝ := ‖S.A.symm.toContinuousLinearMap‖ ^ 2 * (L : ℝ) /
      (1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ))
    let θ : ℝ := Lg * (‖S.P‖ / (γ - S.ru) + ‖S.Q‖ * S.rs / (1 - γ * S.rs))
    ∃ φ : S.symm.stableSub → S.symm.unstableSub,
      φ 0 = 0 ∧
      (∀ x ∈ {z : E | S.symm.toUnstable z = φ (S.symm.toStable z)},
        F.symm x ∈ {z : E | S.symm.toUnstable z = φ (S.symm.toStable z)}) ∧
      (∀ x ∈ {z : E | S.symm.toUnstable z = φ (S.symm.toStable z)},
        ∀ n : ℕ, ‖F.symm^[n] x‖ ≤ (1 / (1 - θ)) * ‖S.P x‖ * γ ^ n) ∧
      (∀ x : E, x ∈ {z : E | S.symm.toUnstable z = φ (S.symm.toStable z)} ↔
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖F.symm^[n] x‖ ≤ C * γ ^ n) := by
  intro F Lg θ
  let gInv : E → E := fun y ↦ F.symm y - S.A.symm y
  have hgInv0 : gInv 0 = 0 := by
    have hF0 : F 0 = 0 := by
      change S.A 0 + g 0 = 0; rw [map_zero, hg0, add_zero]
    have hsym0 : F.symm 0 = 0 := F.symm_apply_eq.mpr hF0.symm
    simp [gInv, hsym0]
  have hL_nn : 0 ≤ Lg := by
    have hpos : 0 < 1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) := sub_pos.mpr hLinv
    exact div_nonneg (mul_nonneg (sq_nonneg _) L.2) hpos.le
  let LN : NNReal := ⟨Lg, hL_nn⟩
  have hgInv_lip : LipschitzWith LN gInv := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    have heq : gInv y₁ - gInv y₂ = S.A.symm (g (F.symm y₂) - g (F.symm y₁)) := by
      have hg_id : ∀ y : E, gInv y = - S.A.symm (g (F.symm y)) := fun y ↦ by
        have h : S.A (F.symm y) + g (F.symm y) = y := F.apply_symm_apply y
        have hA : F.symm y = S.A.symm (y - g (F.symm y)) := by
          apply S.A.injective; rw [S.A.apply_symm_apply]; exact eq_sub_of_add_eq h
        calc gInv y = F.symm y - S.A.symm y := rfl
          _ = S.A.symm (y - g (F.symm y)) - S.A.symm y := congrArg (· - S.A.symm y) hA
          _ = S.A.symm ((y - g (F.symm y)) - y) := (S.A.symm.map_sub _ _).symm
          _ = S.A.symm (- g (F.symm y)) := by congr 1; abel
          _ = - S.A.symm (g (F.symm y)) := S.A.symm.map_neg _
      rw [hg_id y₁, hg_id y₂]
      rw [neg_sub_neg, ← S.A.symm.map_sub]
    have hFsym_lip : ‖F.symm y₂ - F.symm y₁‖ ≤
        (‖S.A.symm.toContinuousLinearMap‖ /
          (1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ))) * ‖y₂ - y₁‖ := by
      have hsub1 : S.A (F.symm y₁) = y₁ - g (F.symm y₁) := eq_sub_of_add_eq (F.apply_symm_apply y₁)
      have hsub2 : S.A (F.symm y₂) = y₂ - g (F.symm y₂) := eq_sub_of_add_eq (F.apply_symm_apply y₂)
      have hd : ‖F.symm y₂ - F.symm y₁‖ ≤
          ‖S.A.symm.toContinuousLinearMap‖ * ‖y₂ - y₁‖ +
            ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) * ‖F.symm y₂ - F.symm y₁‖ := by
        have hsub : F.symm y₂ - F.symm y₁ =
            S.A.symm ((y₂ - y₁) - (g (F.symm y₂) - g (F.symm y₁))) := by
          apply S.A.injective
          rw [S.A.apply_symm_apply, S.A.map_sub, hsub1, hsub2]; abel
        conv_lhs => rw [hsub]
        calc ‖S.A.symm ((y₂ - y₁) - (g (F.symm y₂) - g (F.symm y₁)))‖
            ≤ ‖S.A.symm.toContinuousLinearMap‖ *
                ‖(y₂ - y₁) - (g (F.symm y₂) - g (F.symm y₁))‖ :=
              S.A.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * (‖y₂ - y₁‖ + ‖g (F.symm y₂) - g (F.symm y₁)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ ‖S.A.symm.toContinuousLinearMap‖ *
                (‖y₂ - y₁‖ + (L : ℝ) * ‖F.symm y₂ - F.symm y₁‖) :=
              mul_le_mul_of_nonneg_left (add_le_add_right
                (by simpa [dist_eq_norm] using hg.dist_le_mul (F.symm y₂) (F.symm y₁)) _)
                (norm_nonneg _)
          _ = ‖S.A.symm.toContinuousLinearMap‖ * ‖y₂ - y₁‖ +
                ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) * ‖F.symm y₂ - F.symm y₁‖ := by ring
      have hpos : 0 < 1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ) := sub_pos.mpr hLinv
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
    rw [dist_eq_norm, dist_eq_norm, heq]
    calc ‖S.A.symm (g (F.symm y₂) - g (F.symm y₁))‖
        ≤ ‖S.A.symm.toContinuousLinearMap‖ * ‖g (F.symm y₂) - g (F.symm y₁)‖ :=
          S.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * ((L : ℝ) * ‖F.symm y₂ - F.symm y₁‖) :=
          mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using hg.dist_le_mul (F.symm y₂) (F.symm y₁)) (norm_nonneg _)
      _ ≤ ‖S.A.symm.toContinuousLinearMap‖ * ((L : ℝ) *
            ((‖S.A.symm.toContinuousLinearMap‖ /
              (1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ))) * ‖y₂ - y₁‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFsym_lip L.2) (norm_nonneg _)
      _ = (LN : ℝ) * ‖y₁ - y₂‖ := by
          rw [norm_sub_rev y₂ y₁]
          change _ = (‖S.A.symm.toContinuousLinearMap‖ ^ 2 * (L : ℝ) /
            (1 - ‖S.A.symm.toContinuousLinearMap‖ * (L : ℝ))) * _
          field_simp [(sub_pos.mpr hLinv).ne']
  have hS_symm_Q : S.symm.Q = S.P := by
    ext x; change x - S.Q x = S.P x; rw [S.Q_apply]; abel
  have hgap' : (LN : ℝ) * (‖S.symm.Q‖ / (γ - S.symm.rs) +
      ‖S.symm.P‖ * S.symm.ru / (1 - γ * S.symm.ru)) < 1 := by
    rw [hS_symm_Q]; exact hgap
  obtain ⟨φ, hφ0, _, hinv, hdec, hchar⟩ :=
    stable_manifold_graph_banach S.symm gInv hgInv0 hgInv_lip hγ_u hγ_s hgap'
  have hF_eq : (fun x ↦ S.symm.A x + gInv x) = F.symm := funext fun x ↦ by
    dsimp only [gInv, HyperbolicLinearMap.symm]; abel
  rw [hF_eq] at hinv hdec hchar
  have hdec' : ∀ x ∈ {z : E | S.symm.toUnstable z = φ (S.symm.toStable z)},
      ∀ n : ℕ, ‖F.symm^[n] x‖ ≤ (1 / (1 - θ)) * ‖S.P x‖ * γ ^ n := fun x hx n ↦ by
    have h := hdec x hx n
    rw [hS_symm_Q] at h
    exact h
  exact ⟨φ, hφ0, hinv, hdec', hchar⟩

omit [CompleteSpace E] in
/-- **Tangency of the stable manifold to the linear stable subspace (`[hirsch1977]`).**
When the nonlinearity `g` satisfies `g 0 = 0`, `HasFDerivAt g 0 0`, and global Lipschitz bound `L`
with spectral gap `< 1`, the invariant stable manifold graph `φ` satisfies `HasFDerivAt φ 0 0`.
This differs from `[hirsch1977]` by establishing tangency directly via the quantitative
`ε`-ball Lipschitz bound on the forward orbit. -/
@[main_result, cite hirsch1977 "Theorem 4.1, tangency of the stable manifold"
  (relation := adapted)]
theorem stable_manifold_tangent_banach (S : HyperbolicLinearMap E) (g : E → E) {L : NNReal}
    (hg0 : g 0 = 0) (_hg : LipschitzWith L g) (hgd : HasFDerivAt g (0 : E →L[ℝ] E) 0) {γ : ℝ}
    (hγ_s : S.rs < γ) (hγ_u : γ * S.ru < 1)
    (hgap : (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru)) < 1)
    {φ : S.stableSub → S.unstableSub} (hφ0 : φ 0 = 0)
    (hdec : ∀ x ∈ {z : E | S.toUnstable z = φ (S.toStable z)},
      ∀ n : ℕ, ‖(fun w ↦ S.A w + g w)^[n] x‖ ≤
        (1 / (1 - (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru)))) *
          ‖S.Q x‖ * γ ^ n)
    (_hchar : ∀ x : E, x ∈ {z : E | S.toUnstable z = φ (S.toStable z)} ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(fun w ↦ S.A w + g w)^[n] x‖ ≤ C * γ ^ n)
    (hγ_le1 : γ ≤ 1) :
    HasFDerivAt φ (0 : S.stableSub →L[ℝ] S.unstableSub) 0 := by
  let θ : ℝ := (L : ℝ) * (‖S.Q‖ / (γ - S.rs) + ‖S.P‖ * S.ru / (1 - γ * S.ru))
  let M : ℝ := 1 / (1 - θ)
  have hM_pos : 0 < M := div_pos zero_lt_one (sub_pos.mpr hgap)
  have hγ_pos : 0 < γ := lt_of_le_of_lt S.r_s_nonneg hγ_s
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := ‖S.P‖ * S.ru / (1 - γ * S.ru) * M
  have hK_nn : 0 ≤ K := by positivity [S.r_u_nonneg, hM_pos.le, (sub_pos.mpr hγ_u).le]
  let ε : ℝ := c / (K + 1)
  have hε_pos : 0 < ε := div_pos hc (by linarith)
  have ho := hgd.isLittleO
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (ho.bound hε_pos)
  refine Metric.eventually_nhds_iff.mpr ⟨δ / M, div_pos hδ_pos hM_pos, fun ξ hξ ↦ ?_⟩
  simp only [zero_add, hφ0, sub_zero, zero_apply]
  have hξ_lt : ‖ξ‖ < δ / M := by simpa [dist_zero_right] using hξ
  let x : E := ξ.1 + (φ ξ).1
  have hx_Q : S.Q x = ξ.1 := by
    have hq_ξ : S.Q ξ.1 = ξ.1 := by rw [S.Q_apply, show S.P ξ.1 = 0 from ξ.2, sub_zero]
    simp only [x, map_add, hq_ξ, show S.Q (φ ξ).1 = 0 from (φ ξ).2, add_zero]
  have hx_P : S.P x = (φ ξ).1 := by
    have hp_φ : S.P (φ ξ).1 = (φ ξ).1 := by
      have : (φ ξ).1 - S.P (φ ξ).1 = 0 := (φ ξ).2
      exact (sub_eq_zero.mp this).symm
    simp only [x, map_add, show S.P ξ.1 = 0 from ξ.2, zero_add, hp_φ]
  have hx_mem : x ∈ {z : E | S.toUnstable z = φ (S.toStable z)} := by
    apply Subtype.ext
    change S.P x = (φ (S.toStable x)).1
    have hst : S.toStable x = ξ := Subtype.ext hx_Q
    rw [hst, hx_P]
  let F : E → E := fun w ↦ S.A w + g w
  have horb_b : ∀ n : ℕ, ‖F^[n] x‖ ≤ M * ‖ξ‖ * γ ^ n := fun n ↦ by
    have := hdec x hx_mem n
    rwa [hx_Q] at this
  have hg_b : ∀ n : ℕ, ‖g (F^[n] x)‖ ≤ ε * (M * ‖ξ‖ * γ ^ n) := fun n ↦ by
    have hnorm_lt : ‖F^[n] x‖ < δ := by
      calc ‖F^[n] x‖ ≤ M * ‖ξ‖ * γ ^ n := horb_b n
        _ ≤ M * ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ_pos.le hγ_le1) (by positivity)
        _ = M * ‖ξ‖ := mul_one _
        _ < M * (δ / M) := mul_lt_mul_of_pos_left hξ_lt hM_pos
        _ = δ := mul_div_cancel₀ δ hM_pos.ne'
    have hstep := hδ (by simpa [dist_zero_right] using hnorm_lt)
    simp only [sub_zero, hg0, zero_apply] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (horb_b n) hε_pos.le)
  have htelescope : ∀ N : ℕ, S.P x =
      (S.A.symm ^ N) (S.P (F^[N] x)) -
        ∑ k ∈ Finset.range N, (S.A.symm ^ (k + 1)) (S.P (g (F^[k] x))) := fun N ↦ by
    induction N with
    | zero => rw [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero]; rfl
    | succ N ih =>
        have hs : S.P (F^[N] x) =
            S.A.symm (S.P (F^[N + 1] x)) - S.A.symm (S.P (g (F^[N] x))) := by
          have : F^[N + 1] x = S.A (F^[N] x) + g (F^[N] x) := Function.iterate_succ_apply' F N x
          have h := congrArg (fun z ↦ S.A.symm (S.P z)) this
          simp only [map_add, S.P_A, S.A.symm_apply_apply] at h
          exact eq_sub_of_add_eq h.symm
        rw [ih, Finset.sum_range_succ, hs, map_sub]
        have h1 : (S.A.symm ^ N) (S.A.symm (S.P (F^[N + 1] x))) =
            (S.A.symm ^ (N + 1)) (S.P (F^[N + 1] x)) := by rw [pow_succ]; rfl
        have h2 : (S.A.symm ^ N) (S.A.symm (S.P (g (F^[N] x)))) =
            (S.A.symm ^ (N + 1)) (S.P (g (F^[N] x))) := by rw [pow_succ]; rfl
        rw [h1, h2]; abel
  have hnorm_N : ∀ N : ℕ, ‖S.P x‖ ≤
      ‖S.P‖ * (M * ‖ξ‖) * (γ * S.ru) ^ N + ε * K * ‖ξ‖ := fun N ↦ by
    rw [htelescope N]
    have hrem : ‖(S.A.symm ^ N) (S.P (F^[N] x))‖ ≤ ‖S.P‖ * (M * ‖ξ‖) * (γ * S.ru) ^ N := by
      calc ‖(S.A.symm ^ N) (S.P (F^[N] x))‖
          ≤ S.ru ^ N * (‖S.P‖ * (M * ‖ξ‖ * γ ^ N)) :=
            (S.norm_A_symm_pow_u_le N (S.P_apply_idem _)).trans
              (mul_le_mul_of_nonneg_left ((S.P.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (horb_b N) (norm_nonneg _)))
                (pow_nonneg S.r_u_nonneg N))
        _ = ‖S.P‖ * (M * ‖ξ‖) * (γ * S.ru) ^ N := by rw [mul_pow]; ring
    have hsum : ‖∑ k ∈ Finset.range N, (S.A.symm ^ (k + 1)) (S.P (g (F^[k] x)))‖ ≤
        ε * K * ‖ξ‖ := by
      calc ‖∑ k ∈ Finset.range N, _‖
          ≤ ∑ k ∈ Finset.range N, ‖(S.A.symm ^ (k + 1)) (S.P (g (F^[k] x)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, (S.ru * (‖S.P‖ * (ε * (M * ‖ξ‖)))) * (γ * S.ru) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc ‖(S.A.symm ^ (k + 1)) (S.P (g (F^[k] x)))‖
                ≤ S.ru ^ (k + 1) * (‖S.P‖ * (ε * (M * ‖ξ‖ * γ ^ k))) :=
                  (S.norm_A_symm_pow_u_le (k + 1) (S.P_apply_idem _)).trans
                    (mul_le_mul_of_nonneg_left ((S.P.le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left (hg_b k) (norm_nonneg _)))
                      (pow_nonneg S.r_u_nonneg _))
              _ = _ := by rw [pow_succ, mul_pow]; ring
        _ = (S.ru * (‖S.P‖ * (ε * (M * ‖ξ‖)))) * ∑ k ∈ Finset.range N, (γ * S.ru) ^ k := by
            rw [Finset.mul_sum]
        _ ≤ (S.ru * (‖S.P‖ * (ε * (M * ‖ξ‖)))) * (1 - γ * S.ru)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity [S.r_u_nonneg])
            have hnn : 0 ≤ γ * S.ru := mul_nonneg hγ_pos.le S.r_u_nonneg
            exact ((summable_geometric_of_lt_one hnn hγ_u).sum_le_tsum _
              (fun _ _ ↦ pow_nonneg hnn _)).trans_eq (tsum_geometric_of_lt_one hnn hγ_u)
        _ = ε * K * ‖ξ‖ := by dsimp only [K]; field_simp [(sub_pos.mpr hγ_u).ne']
    exact (norm_sub_le _ _).trans (add_le_add hrem hsum)
  have hlim : Tendsto (fun N : ℕ ↦ ‖S.P‖ * (M * ‖ξ‖) * (γ * S.ru) ^ N + ε * K * ‖ξ‖)
      atTop (𝓝 (ε * K * ‖ξ‖)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hγ_pos.le S.r_u_nonneg) hγ_u).const_mul (‖S.P‖ * (M * ‖ξ‖))).add
      tendsto_const_nhds
  have hle : ‖φ ξ‖ ≤ ε * K * ‖ξ‖ := by
    change ‖(φ ξ).1‖ ≤ _
    rw [← hx_P]
    exact ge_of_tendsto hlim (Eventually.of_forall hnorm_N)
  calc ‖φ ξ‖ ≤ ε * K * ‖ξ‖ := hle
    _ ≤ c * ‖ξ‖ := by
        have : ε * K ≤ c := by
          dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

end InvariantManifoldTheorems

end OptimizationDynamics.Dynamics
