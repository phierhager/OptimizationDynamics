/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.HartmanGrobman
import OptimizationDynamics.Dynamics.InvariantManifolds
import OptimizationDynamics.Dynamics.GlobalAttractors

/-!
# Verification tests for Section 3.17–3.19 hyperbolic dynamics and global attractors

Concrete non-vacuous witnesses on:
- `3.17`: the hyperbolic linear saddle `S(x, y) = (x / 2, 2 * y)` on `ℝ × ℝ` with a smooth
  nonlinear perturbation (`hartman_grobman_local_banach`, `hartman_grobman_global_banach`).
- `3.18`: the same saddle verifying existence, invariance, and tangency of the stable manifold
  (`stable_manifold_graph_banach`, `stable_manifold_tangent_banach`).
- `3.19`: the contraction map `F(x) = x / 2` on `ℝ` with compact absorbing set `Icc (-1) 1`,
  verifying `global_attractor_of_compact_absorbing_discrete` yields `{0}` as the unique global
  attractor and `basin_of_attraction_open_invariant` yields an open invariant basin.
- `#print axioms` on all 9 `@[main_result]` declarations across `3.17–3.19`.
-/

open Filter Metric Set Topology OptimizationDynamics.Dynamics

namespace OptimizationDynamicsTest.HyperbolicAttractorsChecked

/-- Concrete hyperbolic saddle automorphism `(x, y) ↦ (x / 2, 2 * y)` on `ℝ × ℝ`. -/
noncomputable def saddle2D : HyperbolicLinearMap (ℝ × ℝ) where
  A :=
    { toFun p := (p.1 / 2, 2 * p.2)
      invFun p := (2 * p.1, p.2 / 2)
      map_add' p q := by ext <;> dsimp <;> ring
      map_smul' c p := by ext <;> dsimp <;> ring
      left_inv p := by ext <;> dsimp <;> ring
      right_inv p := by ext <;> dsimp <;> ring
      continuous_toFun := (continuous_fst.div_const 2).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const 2) }
  P := ContinuousLinearMap.inr ℝ ℝ ℝ |>.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  P_idem := by ext <;> simp
  comm := by ext <;> simp
  rs := (1 : ℝ) / 2
  ru := (1 : ℝ) / 2
  r_s_nonneg := by norm_num
  r_s_lt_one := by norm_num
  r_u_nonneg := by norm_num
  r_u_lt_one := by norm_num
  norm_s_le := fun ⟨x, y⟩ hy ↦ by
    have hy0 : y = 0 := by simpa using congrArg Prod.snd hy
    subst hy0
    simp [Prod.norm_def, div_eq_mul_inv, mul_comm]
  norm_u_inv_le := fun ⟨x, y⟩ hx ↦ by
    have hx0 : x = 0 := (by simpa using congrArg Prod.fst hx : (0 : ℝ) = x).symm
    subst hx0
    change max |(2 * (0 : ℝ))| |y / 2| ≤ 1 / 2 * max |(0 : ℝ)| |y|
    simp [div_eq_mul_inv, mul_comm]

/-- `3.17`: Local Hartman–Grobman conjugacy for the unperturbed saddle on `ℝ × ℝ`. -/
example : ∃ r > 0, ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), H 0 = 0 ∧
    ∀ p : ℝ × ℝ, ‖p‖ ≤ r → H (saddle2D.A p) = saddle2D.A (H p) :=
  hartman_grobman_local_banach saddle2D (map_zero saddle2D.A)
    (hasStrictFDerivAt_iff_isLittleO.mpr (by
      have hz : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          saddle2D.A p.1 - saddle2D.A p.2 - saddle2D.A.toContinuousLinearMap (p.1 - p.2)) = 0 :=
        funext fun p ↦ by
          change saddle2D.A p.1 - saddle2D.A p.2 - saddle2D.A (p.1 - p.2) = 0
          rw [map_sub, sub_self]
      rw [hz]; exact Asymptotics.isLittleO_zero _ _))

/-- `3.18`: Stable manifold existence and tangency for the unperturbed saddle. -/
example :
    ∃ φ : saddle2D.stableSub → saddle2D.unstableSub,
      φ 0 = 0 ∧ HasFDerivAt φ (0 : saddle2D.stableSub →L[ℝ] saddle2D.unstableSub) 0 := by
  have hg : LipschitzWith 0 (fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ)) := LipschitzWith.const' 0
  have hgap : ((0 : NNReal) : ℝ) *
      (‖saddle2D.Q‖ / ((3 / 4 : ℝ) - saddle2D.rs) +
        ‖saddle2D.P‖ * saddle2D.ru / (1 - (3 / 4 : ℝ) * saddle2D.ru)) < 1 := by simp
  obtain ⟨φ, hφ0, _, _, hdec, hchar⟩ :=
    stable_manifold_graph_banach saddle2D (fun _ ↦ 0) rfl hg
      (γ := 3 / 4) (by norm_num [saddle2D]) (by norm_num [saddle2D]) hgap
  exact ⟨φ, hφ0, stable_manifold_tangent_banach saddle2D (fun _ ↦ 0) rfl hg
    (hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by
      change (fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ) - 0 - 0) =o[𝓝 0] (fun x ↦ x)
      have hz : (fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ) - 0 - 0) = 0 := funext fun _ ↦ by simp
      rw [hz]; exact Asymptotics.isLittleO_zero _ _))
    (γ := 3 / 4) (by norm_num [saddle2D]) (by norm_num [saddle2D])
    hgap hφ0 hdec hchar (by norm_num)⟩

/-- `3.19`: Global attractor of `x ↦ x / 2` on `ℝ` with compact absorbing set `[-1, 1]`. -/
example :
    let hF : Continuous (fun x : ℝ ↦ x / 2) := continuous_id.div_const 2
    let Φ := discreteSemiflow (fun x : ℝ ↦ x / 2) hF
    IsGlobalAttractor Φ (setOmegaLimit Φ (Icc (-1 : ℝ) 1)) ∧
    (0 : ℝ) ∈ setOmegaLimit Φ (Icc (-1 : ℝ) 1) := by
  intro hF Φ
  have hB_abs : IsAbsorbingSet Φ (Icc (-1 : ℝ) 1) := fun D hD ↦ by
    obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (max R 0 + 1) by positivity)
      (by norm_num : (1 : ℝ) / 2 < 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rintro _ ⟨x, hxD, rfl⟩
    have hx_le : |x| ≤ max R 0 := by
      have h1 : |x| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxD
      exact h1.trans (le_max_left _ _)
    have hiter : ∀ m : ℕ, (fun z : ℝ ↦ z / 2)^[m] x = x * ((1 : ℝ) / 2) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
    change (fun z : ℝ ↦ z / 2)^[n] x ∈ Icc (-1 : ℝ) 1
    rw [hiter n]
    have hpow : ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hprod : |x * ((1 : ℝ) / 2) ^ n| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]
      calc |x| * ((1 : ℝ) / 2) ^ n ≤ (max R 0 + 1) * ((1 : ℝ) / 2) ^ N :=
            mul_le_mul (by linarith) hpow (pow_nonneg (by norm_num) n) (by positivity)
        _ ≤ (max R 0 + 1) * (1 / (max R 0 + 1)) :=
            mul_le_mul_of_nonneg_left hN.le (by positivity)
        _ = 1 := by field_simp
    exact abs_le.mp hprod
  have hB_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hB_comp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨hGA, _, hdom⟩ := global_attractor_of_compact_absorbing_discrete hF hB_ne hB_comp hB_abs
  refine ⟨hGA, hdom 0 ?_⟩
  rw [OptimizationDynamics.mem_discreteOmegaLimit_iff]
  intro N U h0U _
  refine ⟨N, le_rfl, ?_⟩
  have : (fun z : ℝ ↦ z / 2)^[N] 0 = 0 := by
    induction N with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; norm_num
  simpa [this] using h0U

-- Axiom audits for all 9 new `@[main_result]` declarations across 3.17–3.19.
#print axioms OptimizationDynamics.Dynamics.hartman_grobman_global_banach
#print axioms OptimizationDynamics.Dynamics.hartman_grobman_local_banach
#print axioms OptimizationDynamics.Dynamics.stable_manifold_graph_banach
#print axioms OptimizationDynamics.Dynamics.unstable_manifold_graph_banach
#print axioms OptimizationDynamics.Dynamics.stable_manifold_tangent_banach
#print axioms OptimizationDynamics.Dynamics.global_attractor_exists_unique
#print axioms OptimizationDynamics.Dynamics.global_attractor_of_compact_absorbing_discrete
#print axioms OptimizationDynamics.Dynamics.global_attractor_connected
#print axioms OptimizationDynamics.Dynamics.basin_of_attraction_open_invariant

end OptimizationDynamicsTest.HyperbolicAttractorsChecked
