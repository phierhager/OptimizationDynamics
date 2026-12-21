/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Accretive
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # The Crandall–Liggett exponential generation theorem on real Banach spaces

For any `ω`-m-accretive (possibly nonlinear, multivalued) operator `A : E → Set E` on an
arbitrary real Banach space `E` and any `ω : ℝ`, this module constructs the generated
strongly continuous nonlinear semigroup `hA.mildEvolution : ℝ → E → E` on `closure A.opDomain`
without Hilbert inner products, reflexivity, or separability:

- **Mesh comparison** (`crandallLiggett_mesh_comparison`, Crandall–Liggett Lemma 1.3):
  for `0 < μ ≤ λ` with `λ * max ω 0 < 1` and `v ∈ A p`,
  `‖J_λ^[m] p - J_μ^[n] p‖ ≤ W(m, n) * ‖v‖ * √((m λ - n μ)² + m λ² + n μ²)`.
- **Exponential formula** (`crandall_liggett_exponential_formula`):
  `lim_{n → ∞} (I + (t / n) • A)^{-n} p = S(t) p` for every `t ≥ 0` and `p ∈ closure A.opDomain`.
- **Uniform convergence on bounded intervals** (`crandall_liggett_uniform_euler_convergence`):
  for any positive step sequence `h_k → 0`, any `T : ℝ`, and any `p ∈ closure A.opDomain`,
  `(I + h_k • A)^{-⌊t / h_k⌋} p → S(t) p` uniformly on `[0, T]`.
- **Sharp `ω`-growth / contraction bound** (`crandall_liggett_exp_bound`):
  `‖S(t) x - S(t) y‖ ≤ exp (ω * t) * ‖x - y‖` for all `ω : ℝ`, `t ≥ 0`, `x, y ∈ closure A.opDomain`.
- **Semigroup law, joint continuity, and native `Flow NNReal` bundling** (`mildSemiflow`).

## References

* [crandall1971]
* [barbu2010]
* [pazy1983]
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace OptimizationDynamics.SetValuedOperator

section Combinatorial

/-- Crandall–Liggett two-mesh comparison inequality (Lemma 1.3) for nonnegative `ω₀ ≥ 0`.
Uses only the Cauchy–Schwarz inequality for convex combinations and a telescoping algebraic
identity; no inner products are needed. -/
private theorem crandallLiggett_recurrence_bound {D : ℕ → ℕ → ℝ} {M lam mu ω₀ : ℝ}
    (hM : 0 ≤ M) (hlam : 0 < lam) (hmu : 0 < mu) (hmule : mu ≤ lam)
    (hω₀ : 0 ≤ ω₀) (hlamω : lam * ω₀ < 1)
    (hleft : ∀ m, D m 0 ≤ (1 - lam * ω₀)⁻¹ ^ m * (M * ((m : ℝ) * lam)))
    (hright : ∀ n, D 0 n ≤ (1 - mu * ω₀)⁻¹ ^ n * (M * ((n : ℝ) * mu)))
    (hstep : ∀ m n, D (m + 1) (n + 1) ≤ (1 - mu * ω₀)⁻¹ *
      ((mu / lam) * D m n + (1 - mu / lam) * D (m + 1) n))
    (m n : ℕ) :
    D m n ≤ (1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n *
      (M * Real.sqrt
        (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 + (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2)) := by
  let Q : ℕ → ℕ → ℝ := fun i j ↦
    ((i : ℝ) * lam - (j : ℝ) * mu) ^ 2 + (i : ℝ) * lam ^ 2 + (j : ℝ) * mu ^ 2
  have hQ_nn : ∀ i j, 0 ≤ Q i j := fun i j ↦ by
    dsimp only [Q]; positivity
  have hα_pos : 0 < mu / lam := div_pos hmu hlam
  have hα_le : mu / lam ≤ 1 := (div_le_one hlam).mpr hmule
  have hβ_nn : 0 ≤ 1 - mu / lam := sub_nonneg.mpr hα_le
  have hdl : 0 < 1 - lam * ω₀ := sub_pos.mpr hlamω
  have hdm : 0 < 1 - mu * ω₀ := by nlinarith only [hmule, hω₀, hlamω]
  have hdl_le1 : 1 - lam * ω₀ ≤ 1 := by nlinarith only [hlam, hω₀]
  let α : ℝ := mu / lam
  let β : ℝ := 1 - mu / lam
  change D m n ≤ (1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n * (M * Real.sqrt (Q m n))
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul]
    refine (hright n).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (by positivity))
    refine Real.le_sqrt_of_sq_le ?_
    dsimp only [Q]; simp only [Nat.cast_zero, zero_mul, zero_sub, neg_sq]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg mu)]
  | succ m ihm =>
    induction n with
    | zero =>
      simp only [pow_zero, mul_one]
      refine (hleft (m + 1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (by positivity))
      refine Real.le_sqrt_of_sq_le ?_
      dsimp only [Q]; simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
      linarith [mul_nonneg (Nat.cast_nonneg (m + 1)) (sq_nonneg lam)]
    | succ n ihn =>
      have h1 := ihm n
      have h2 := ihn
      have hQ_step : α * Q m n + β * Q (m + 1) n ≤ Q (m + 1) (n + 1) := by
        have hident : Q (m + 1) (n + 1) - (α * Q m n + β * Q (m + 1) n) = 2 * mu ^ 2 := by
          dsimp only [Q, α, β]
          simp only [Nat.cast_add, Nat.cast_one]
          field_simp [hlam.ne']
          ring
        linarith [sq_nonneg mu]
      -- Weighted AM-GM / Cauchy–Schwarz: `α √A + β √B ≤ √(α A + β B)`.
      have hcs : α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n) ≤
          Real.sqrt (α * Q m n + β * Q (m + 1) n) := by
        have hsq : (α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) ^ 2 ≤
            α * Q m n + β * Q (m + 1) n := by
          have hgap : α * Q m n + β * Q (m + 1) n -
              (α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) ^ 2 =
              α * β * (Real.sqrt (Q m n) - Real.sqrt (Q (m + 1) n)) ^ 2 := by
            have hs1 : Real.sqrt (Q m n) ^ 2 = Q m n := Real.sq_sqrt (hQ_nn m n)
            have hs2 : Real.sqrt (Q (m + 1) n) ^ 2 = Q (m + 1) n := Real.sq_sqrt (hQ_nn (m + 1) n)
            have hsum : α + β = 1 := by dsimp [α, β]; ring
            calc α * Q m n + β * Q (m + 1) n -
                  (α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) ^ 2
                = α * (α + β) * Real.sqrt (Q m n) ^ 2 +
                  β * (α + β) * Real.sqrt (Q (m + 1) n) ^ 2 -
                  (α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) ^ 2 := by
                  rw [hs1, hs2, hsum, mul_one, mul_one]
              _ = α * β * (Real.sqrt (Q m n) - Real.sqrt (Q (m + 1) n)) ^ 2 := by ring
          have hnn : 0 ≤ α * β * (Real.sqrt (Q m n) - Real.sqrt (Q (m + 1) n)) ^ 2 := by
            positivity
          linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hweight_cancel : (1 - mu * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n) =
          (1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ (n + 1) * (1 - lam * ω₀) := by
        rw [pow_succ (1 - lam * ω₀)⁻¹, pow_succ (1 - mu * ω₀)⁻¹]
        have : (1 - lam * ω₀)⁻¹ * (1 - lam * ω₀) = 1 := inv_mul_cancel₀ hdl.ne'
        calc (1 - mu * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n)
            = ((1 - lam * ω₀)⁻¹ ^ m * ((1 - lam * ω₀)⁻¹ * (1 - lam * ω₀))) *
              ((1 - mu * ω₀)⁻¹ ^ n * (1 - mu * ω₀)⁻¹) := by rw [this, mul_one]; ring
          _ = (1 - lam * ω₀)⁻¹ ^ m * (1 - lam * ω₀)⁻¹ *
              ((1 - mu * ω₀)⁻¹ ^ n * (1 - mu * ω₀)⁻¹) * (1 - lam * ω₀) := by ring
      have hweight_same : (1 - mu * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ n) =
          (1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ (n + 1) := by
        rw [pow_succ (1 - mu * ω₀)⁻¹]; ring
      let W : ℝ := (1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ (n + 1)
      have hW_nn : 0 ≤ W := by dsimp [W]; positivity
      calc D (m + 1) (n + 1)
          ≤ (1 - mu * ω₀)⁻¹ * (α * D m n + β * D (m + 1) n) := hstep m n
        _ ≤ (1 - mu * ω₀)⁻¹ *
            (α * ((1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n * (M * Real.sqrt (Q m n))) +
             β * ((1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ n *
               (M * Real.sqrt (Q (m + 1) n)))) := by
            gcongr
        _ = W * M * (α * (1 - lam * ω₀) * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) := by
            calc (1 - mu * ω₀)⁻¹ *
                  (α * ((1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n * (M * Real.sqrt (Q m n))) +
                   β * ((1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ n *
                     (M * Real.sqrt (Q (m + 1) n))))
                = α * ((1 - mu * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ m * (1 - mu * ω₀)⁻¹ ^ n)) *
                    (M * Real.sqrt (Q m n)) +
                  β * ((1 - mu * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ (m + 1) * (1 - mu * ω₀)⁻¹ ^ n)) *
                    (M * Real.sqrt (Q (m + 1) n)) := by ring
              _ = α * (W * (1 - lam * ω₀)) * (M * Real.sqrt (Q m n)) +
                  β * W * (M * Real.sqrt (Q (m + 1) n)) := by
                  rw [hweight_cancel, hweight_same]
              _ = W * M *
                  (α * (1 - lam * ω₀) * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) := by
                  ring
        _ ≤ W * M * (α * Real.sqrt (Q m n) + β * Real.sqrt (Q (m + 1) n)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg hW_nn hM)
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right hα_pos.le hdl_le1) (Real.sqrt_nonneg _)
        _ ≤ W * M * Real.sqrt (α * Q m n + β * Q (m + 1) n) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg hW_nn hM)
        _ ≤ W * M * Real.sqrt (Q (m + 1) (n + 1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ_step) (mul_nonneg hW_nn hM)
        _ = W * (M * Real.sqrt (Q (m + 1) (n + 1))) := by ring

/-- Elementary exponential upper bound: for `0 ≤ x ≤ 1/2`, `(1 - x)⁻¹ ≤ exp (2 * x)`. -/
private lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hd : 0 < 1 - x := by linarith
  have h1 : 1 - 2 * x ≤ (1 - x) * (1 - 2 * x) + 2 * x := by nlinarith only [hx0, hx1]
  have h2 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith only [hx0, hx1]
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hd).mpr h2
  exact h3.trans (by linarith [Real.add_one_le_exp (2 * x)])

/-- Elementary limit: `lim_{n → ∞} (1 - (t / n) * ω)⁻¹ ^ n = exp (ω * t)` for all `t, ω : ℝ`. -/
private lemma tendsto_inv_one_sub_pow_exp (t ω : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - (t / (n : ℝ)) * ω)⁻¹ ^ n) atTop (𝓝 (Real.exp (ω * t))) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 - (ω * t) * s)) (-(ω * t)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (ω * t) * s) (-(ω * t)) 0 := by
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (0 : ℝ) := hasDerivAt_id 0
      simpa only [mul_one, zero_sub] using (hid.const_mul (ω * t)).const_sub 1
    simpa only [mul_zero, sub_zero, div_one] using h1.log (by norm_num)
  have hstep : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-Real.log (1 - (t / (n : ℝ)) * ω)))
      atTop (𝓝 (ω * t)) := by
    have hlim_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        ((eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ inv_pos.mpr (by exact_mod_cast hn))
    have hs := (hd.tendsto_slope_zero_right.comp hlim_zero).neg
    simp only [neg_neg] at hs
    refine hs.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n _ ↦ ?_)
    simp only [Function.comp_def, smul_eq_mul, inv_inv, mul_zero, sub_zero, Real.log_one]
    rw [zero_add, show ω * t * (n : ℝ)⁻¹ = (t / (n : ℝ)) * ω by ring]; ring
  have hexp := (Real.continuous_exp.tendsto (ω * t)).comp hstep
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < 1 - (t / (n : ℝ)) * ω := by
    have ht : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) * ω) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const ω
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ sub_pos.mpr hn
  refine hexp.congr' (hpos_ev.mono fun n hn ↦ ?_)
  simp only [Function.comp_def, mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn, inv_pow]

end Combinatorial

section BanachGeneration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : SetValuedOperator E} {ω : ℝ}

omit [CompleteSpace E] in
/-- Iterated resolvent Lipschitz bound for any `ω : ℝ` with `λ * ω < 1`. -/
theorem IsOmegaAccretive.norm_iterate_resolvent_sub_le (hA : A.IsOmegaAccretive ω)
    {lam : ℝ} {J : E → E} (hlam : 0 < lam) (hlamω : lam * ω < 1)
    (hJ : A.IsAccretiveResolvent lam J) (n : ℕ) (x y : E) :
    ‖(J^[n]) x - (J^[n]) y‖ ≤ (1 - lam * ω)⁻¹ ^ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ]
    have hstep := hA.norm_resolvent_sub_le hlam hlamω hJ ((J^[n]) x) ((J^[n]) y)
    have hd : 0 ≤ (1 - lam * ω)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hlamω).le
    calc ‖J ((J^[n]) x) - J ((J^[n]) y)‖
        ≤ (1 - lam * ω)⁻¹ * ‖(J^[n]) x - (J^[n]) y‖ := hstep
      _ ≤ (1 - lam * ω)⁻¹ * ((1 - lam * ω)⁻¹ ^ n * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ih hd
      _ = (1 - lam * ω)⁻¹ ^ n * (1 - lam * ω)⁻¹ * ‖x - y‖ := by ring

omit [CompleteSpace E] in
/-- Multi-step displacement estimate from a graph-domain point for nonnegative `ω₀ ≥ 0`. -/
theorem IsOmegaAccretive.norm_iterate_resolvent_sub_self_le {ω₀ : ℝ}
    (hA : A.IsOmegaAccretive ω₀) (hω₀ : 0 ≤ ω₀)
    {lam : ℝ} {J : E → E} (hlam : 0 < lam) (hlamω : lam * ω₀ < 1)
    (hJ : A.IsAccretiveResolvent lam J) {p v : E} (hv : v ∈ A p) (m : ℕ) :
    ‖(J^[m]) p - p‖ ≤ (1 - lam * ω₀)⁻¹ ^ m * ((m : ℝ) * lam * ‖v‖) := by
  have hd : 0 < 1 - lam * ω₀ := sub_pos.mpr hlamω
  have hge1 : 1 ≤ (1 - lam * ω₀)⁻¹ := (one_le_inv₀ hd).mpr (by nlinarith only [hlam, hω₀])
  have hstep1 := hA.norm_resolvent_sub_self_le hlam hlamω hJ hv
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    have htri := norm_sub_le_norm_sub_add_norm_sub (J ((J^[m]) p)) (J p) p
    have hlip := hA.norm_resolvent_sub_le hlam hlamω hJ ((J^[m]) p) p
    have hpow_ge : 1 ≤ (1 - lam * ω₀)⁻¹ ^ m := one_le_pow₀ hge1
    calc ‖J ((J^[m]) p) - p‖
        ≤ ‖J ((J^[m]) p) - J p‖ + ‖J p - p‖ := htri
      _ ≤ (1 - lam * ω₀)⁻¹ * ‖(J^[m]) p - p‖ + lam * (1 - lam * ω₀)⁻¹ * ‖v‖ :=
          add_le_add hlip hstep1
      _ ≤ (1 - lam * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ m * ((m : ℝ) * lam * ‖v‖)) +
          lam * (1 - lam * ω₀)⁻¹ * ((1 - lam * ω₀)⁻¹ ^ m * ‖v‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (norm_nonneg v) hpow_ge) (by positivity)
      _ = (1 - lam * ω₀)⁻¹ ^ (m + 1) * (((m : ℝ) + 1) * lam * ‖v‖) := by
          rw [pow_succ]; ring

omit [CompleteSpace E] in
/-- **Crandall–Liggett two-mesh comparison theorem** on an arbitrary real Banach space
(Lemma 1.3 of [crandall1971]), with no inner product or Hilbert structure. -/
@[main_result, cite crandall1971 "Two-mesh implicit-Euler estimate in Banach spaces"
  (relation := exact)]
theorem IsOmegaAccretive.crandallLiggett_mesh_comparison (hA : A.IsOmegaAccretive ω)
    {lam mu : ℝ} {J K : E → E} (hlam : 0 < lam) (hmu : 0 < mu) (hmule : mu ≤ lam)
    (hlamω : lam * max ω 0 < 1)
    (hJ : A.IsAccretiveResolvent lam J) (hK : A.IsAccretiveResolvent mu K)
    {p v : E} (hv : v ∈ A p) (m n : ℕ) :
    ‖(J^[m]) p - (K^[n]) p‖ ≤
      (1 - lam * max ω 0)⁻¹ ^ m * (1 - mu * max ω 0)⁻¹ ^ n *
        (‖v‖ * Real.sqrt
          (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 + (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2)) := by
  let ω₀ : ℝ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  have hA0 : A.IsOmegaAccretive ω₀ := hA.mono (le_max_left _ _)
  have hmuω : mu * ω₀ < 1 := by nlinarith only [hmule, hω₀, hlamω]
  refine crandallLiggett_recurrence_bound (D := fun i j ↦ ‖(J^[i]) p - (K^[j]) p‖)
    (norm_nonneg v) hlam hmu hmule hω₀ hlamω
    (fun i ↦ by
      have h := hA0.norm_iterate_resolvent_sub_self_le hω₀ hlam hlamω hJ hv i
      simpa only [iterate_zero_apply, mul_comm ‖v‖, mul_assoc] using h)
    (fun j ↦ by
      have h := hA0.norm_iterate_resolvent_sub_self_le hω₀ hmu hmuω hK hv j
      rw [iterate_zero_apply, norm_sub_rev]
      simpa only [mul_comm ‖v‖, mul_assoc] using h)
    (fun i j ↦ ?_) m n
  simp only [iterate_succ_apply']
  have hid := hA0.resolvent_identity hlam hmu hmuω hJ hK ((J^[i]) p)
  have hlip := hA0.norm_resolvent_sub_le hmu hmuω hK
    ((mu / lam) • (J^[i]) p + (1 - mu / lam) • J ((J^[i]) p)) ((K^[j]) p)
  rw [hid] at hlip
  have hα0 : 0 ≤ mu / lam := by positivity
  have hβ0 : 0 ≤ 1 - mu / lam := sub_nonneg.mpr ((div_le_one hlam).mpr hmule)
  have hcomb : ((mu / lam) • (J^[i]) p + (1 - mu / lam) • J ((J^[i]) p)) - (K^[j]) p =
      (mu / lam) • ((J^[i]) p - (K^[j]) p) + (1 - mu / lam) • (J ((J^[i]) p) - (K^[j]) p) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, add_sub_cancel, one_smul]
  have htri : ‖((mu / lam) • (J^[i]) p + (1 - mu / lam) • J ((J^[i]) p)) - (K^[j]) p‖ ≤
      (mu / lam) * ‖(J^[i]) p - (K^[j]) p‖ + (1 - mu / lam) * ‖J ((J^[i]) p) - (K^[j]) p‖ := by
    rw [hcomb]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0, Real.norm_of_nonneg hβ0])
  exact hlip.trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (sub_pos.mpr hmuω).le))

omit [CompleteSpace E] in
/-- Symmetric version of `crandallLiggett_mesh_comparison` without requiring `mu ≤ lam`. -/
theorem IsOmegaAccretive.crandallLiggett_mesh_comparison_symm (hA : A.IsOmegaAccretive ω)
    {lam mu : ℝ} {J K : E → E} (hlam : 0 < lam) (hmu : 0 < mu)
    (hlamω : lam * max ω 0 < 1) (hmuω : mu * max ω 0 < 1)
    (hJ : A.IsAccretiveResolvent lam J) (hK : A.IsAccretiveResolvent mu K)
    {p v : E} (hv : v ∈ A p) (m n : ℕ) :
    ‖(J^[m]) p - (K^[n]) p‖ ≤
      (1 - lam * max ω 0)⁻¹ ^ m * (1 - mu * max ω 0)⁻¹ ^ n *
        (‖v‖ * Real.sqrt
          (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 + (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2)) := by
  rcases le_total mu lam with hmule | hlamle
  · exact hA.crandallLiggett_mesh_comparison hlam hmu hmule hlamω hJ hK hv m n
  · rw [norm_sub_rev]
    have h := hA.crandallLiggett_mesh_comparison hmu hlam hlamle hmuω hK hJ hv n m
    calc ‖(K^[n]) p - (J^[m]) p‖
        ≤ (1 - mu * max ω 0)⁻¹ ^ n * (1 - lam * max ω 0)⁻¹ ^ m *
            (‖v‖ * Real.sqrt
              (((n : ℝ) * mu - (m : ℝ) * lam) ^ 2 + (n : ℝ) * mu ^ 2 + (m : ℝ) * lam ^ 2)) := h
      _ = (1 - lam * max ω 0)⁻¹ ^ m * (1 - mu * max ω 0)⁻¹ ^ n *
            (‖v‖ * Real.sqrt
              (((m : ℝ) * lam - (n : ℝ) * mu) ^ 2 + (m : ℝ) * lam ^ 2 + (n : ℝ) * mu ^ 2)) := by
          congr 1
          · ring
          · congr 2; ring

private lemma step_weight_le_exp {h t ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) (hh : 0 < h)
    (ht : 0 ≤ t) (hhω : h * ω₀ ≤ 1 / 2) :
    (1 - h * ω₀)⁻¹ ^ ⌊t / h⌋₊ ≤ Real.exp (2 * ω₀ * t) := by
  have h1 : (1 - h * ω₀)⁻¹ ≤ Real.exp (2 * (h * ω₀)) :=
    inv_one_sub_le_exp_two_mul (mul_nonneg hh.le hω₀) hhω
  calc (1 - h * ω₀)⁻¹ ^ ⌊t / h⌋₊
      ≤ Real.exp (2 * (h * ω₀)) ^ ⌊t / h⌋₊ :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 _
    _ = Real.exp (2 * ω₀ * ((⌊t / h⌋₊ : ℝ) * h)) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (2 * ω₀ * t) := by
        gcongr
        exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))

private lemma mesh_sqrt_le {h k t T : ℝ} (hh : 0 < h) (hk : 0 < k)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.sqrt ((((⌊t / h⌋₊ : ℝ) * h - (⌊t / k⌋₊ : ℝ) * k) ^ 2) +
      (⌊t / h⌋₊ : ℝ) * h ^ 2 + (⌊t / k⌋₊ : ℝ) * k ^ 2) ≤
      Real.sqrt ((h + k) ^ 2 + T * (h + k)) := by
  refine Real.sqrt_le_sqrt ?_
  have hh_lo : (⌊t / h⌋₊ : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0 hh.le))
  have hh_hi : t - (⌊t / h⌋₊ : ℝ) * h < h := by
    have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    linarith
  have hk_lo : (⌊t / k⌋₊ : ℝ) * k ≤ t := (le_div_iff₀ hk).mp (Nat.floor_le (div_nonneg ht0 hk.le))
  have hk_hi : t - (⌊t / k⌋₊ : ℝ) * k < k := by
    have := (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (t / k))
    linarith
  have hdiff_abs : |(⌊t / h⌋₊ : ℝ) * h - (⌊t / k⌋₊ : ℝ) * k| ≤ h + k := by
    rw [abs_le]; constructor <;> linarith
  have hsq : ((⌊t / h⌋₊ : ℝ) * h - (⌊t / k⌋₊ : ℝ) * k) ^ 2 ≤ (h + k) ^ 2 := by
    have := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ h + k) |>.mpr hdiff_abs
    rwa [sq_abs] at this
  have hm1 : (⌊t / h⌋₊ : ℝ) * h ^ 2 ≤ T * h := by nlinarith only [hh_lo, htT, hh]
  have hm2 : (⌊t / k⌋₊ : ℝ) * k ^ 2 ≤ T * k := by nlinarith only [hk_lo, htT, hk]
  linarith

omit [CompleteSpace E] in
/-- Uniform Cauchy property of implicit-Euler paths `(J (h_n))^[⌊t / h_n⌋] p` on `[0, T]`
for `p ∈ A.opDomain` and any positive step sequence `h_n → 0`. -/
theorem IsOmegaMAccretive.euler_cauchy_on_domain (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ A.opDomain) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) (T : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ∀ t ∈ Icc (0 : ℝ) T,
      ‖(hA.resolvent (h m))^[⌊t / h m⌋₊] p - (hA.resolvent (h n))^[⌊t / h n⌋₊] p‖ < ε := by
  obtain ⟨v, hv⟩ := hp
  let ω₀ : ℝ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  let T₀ : ℝ := max T 0
  let C : ℝ := Real.exp (4 * ω₀ * T₀) * ‖v‖
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  intro ε hε
  have hsmall_h : ∀ᶠ n in atTop, h n * ω₀ ≤ 1 / 2 := by
    have ht : Tendsto (fun n ↦ h n * ω₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const ω₀
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hsmall_h
  have hcont : Continuous (fun q : ℝ × ℝ ↦ C * Real.sqrt ((q.1 + q.2) ^ 2 + T₀ * (q.1 + q.2))) := by
    fun_prop
  have h0 : C * Real.sqrt (((0 : ℝ) + 0) ^ 2 + T₀ * (0 + 0)) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt (x := (0, 0)) |>.preimage_mem_nhds (by rw [h0]; exact gt_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max N₁ N₂, fun m n hm hn t ht ↦ ?_⟩
  have hm1 : h m * ω₀ ≤ 1 / 2 := hN₁ m ((le_max_left _ _).trans hm)
  have hn1 : h n * ω₀ ≤ 1 / 2 := hN₁ n ((le_max_left _ _).trans hn)
  have hmω : h m * ω < 1 := by nlinarith only [hm1, hh m, le_max_left ω 0]
  have hnω : h n * ω < 1 := by nlinarith only [hn1, hh n, le_max_left ω 0]
  have hcomp := hA.1.crandallLiggett_mesh_comparison_symm (hh m) (hh n)
    (by linarith) (by linarith)
    (hA.isAccretiveResolvent_resolvent (hh m) hmω)
    (hA.isAccretiveResolvent_resolvent (hh n) hnω) hv ⌊t / h m⌋₊ ⌊t / h n⌋₊
  have htT₀ : t ≤ T₀ := ht.2.trans (le_max_left T 0)
  have hw1 := step_weight_le_exp hω₀ (hh m) ht.1 hm1
  have hw2 := step_weight_le_exp hω₀ (hh n) ht.1 hn1
  have hw : (1 - h m * ω₀)⁻¹ ^ ⌊t / h m⌋₊ * (1 - h n * ω₀)⁻¹ ^ ⌊t / h n⌋₊ ≤
      Real.exp (4 * ω₀ * T₀) := by
    calc (1 - h m * ω₀)⁻¹ ^ ⌊t / h m⌋₊ * (1 - h n * ω₀)⁻¹ ^ ⌊t / h n⌋₊
        ≤ Real.exp (2 * ω₀ * t) * Real.exp (2 * ω₀ * t) :=
          mul_le_mul hw1 hw2 (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (Real.exp_pos _).le
      _ = Real.exp (4 * ω₀ * t) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * ω₀ * T₀) := by gcongr
  have hsq := mesh_sqrt_le (hh m) (hh n) ht.1 htT₀
  have hle : ‖(hA.resolvent (h m))^[⌊t / h m⌋₊] p - (hA.resolvent (h n))^[⌊t / h n⌋₊] p‖ ≤
      C * Real.sqrt ((h m + h n) ^ 2 + T₀ * (h m + h n)) := by
    refine hcomp.trans ?_
    calc (1 - h m * ω₀)⁻¹ ^ ⌊t / h m⌋₊ * (1 - h n * ω₀)⁻¹ ^ ⌊t / h n⌋₊ *
          (‖v‖ * Real.sqrt ((((⌊t / h m⌋₊ : ℝ) * h m - (⌊t / h n⌋₊ : ℝ) * h n) ^ 2) +
            (⌊t / h m⌋₊ : ℝ) * h m ^ 2 + (⌊t / h n⌋₊ : ℝ) * h n ^ 2))
        ≤ Real.exp (4 * ω₀ * T₀) * (‖v‖ * Real.sqrt ((h m + h n) ^ 2 + T₀ * (h m + h n))) :=
          mul_le_mul hw (mul_le_mul_of_nonneg_left hsq (norm_nonneg v))
            (by positivity) (by positivity)
      _ = C * Real.sqrt ((h m + h n) ^ 2 + T₀ * (h m + h n)) := by dsimp [C]; ring
  have hmem_ball : (h m, h n) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq, abs_of_pos (hh m)] using hN₂ m ((le_max_right _ _).trans hm),
           by simpa [Real.dist_eq, abs_of_pos (hh n)] using hN₂ n ((le_max_right _ _).trans hn)⟩
  exact hle.trans_lt (hball hmem_ball)

/-- The canonical Crandall–Liggett mild evolution `S(t) p = lim_{n → ∞} (I + (t / n) • A)^{-n} p`
(with `S(0) p = p` and extended by `p` outside `closure A.opDomain` or for `t ≤ 0`). -/
noncomputable def IsOmegaMAccretive.mildEvolution (hA : A.IsOmegaMAccretive ω)
    (t : ℝ) (p : E) : E :=
  open scoped Classical in
  if 0 < t ∧ p ∈ closure A.opDomain then
    limUnder atTop fun n : ℕ ↦ (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p
  else p

/-- Exponential-formula convergence on `A.opDomain`. -/
private theorem tendsto_exp_formula_of_mem_domain (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ A.opDomain) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p)
      atTop (𝓝 (hA.mildEvolution t p)) := by
  let h : ℕ → ℝ := fun n ↦ t / (n + 1 : ℝ)
  have hh : ∀ n, 0 < h n := fun n ↦ div_pos ht (by positivity)
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcauchy : CauchySeq (fun n : ℕ ↦ (hA.resolvent (h n))^[n + 1] p) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hA.euler_cauchy_on_domain hp hh hlim t ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hfl : ∀ k : ℕ, ⌊t / h k⌋₊ = k + 1 := fun k ↦ by
      have heq : t / h k = (k + 1 : ℕ) := by
        dsimp only [h]; field_simp [ht.ne']; norm_cast
      rw [heq, Nat.floor_natCast]
    have := hN m n hm hn t ⟨ht.le, le_rfl⟩
    rwa [hfl m, hfl n] at this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem_cl : p ∈ closure A.opDomain := subset_closure hp
  have heq : hA.mildEvolution t p = y := by
    classical
    simp only [IsOmegaMAccretive.mildEvolution, ite_eq_left (And.intro ht hmem_cl)]
    exact hy.limUnder_eq
  rw [heq]
  exact hy

/-- **Sharp `ω`-growth / contraction bound on `A.opDomain`** for all `ω : ℝ`
(positive, zero, and negative!). -/
private theorem norm_mildEvolution_sub_le_domain (hA : A.IsOmegaMAccretive ω)
    {x y : E} (hx : x ∈ A.opDomain) (hy : y ∈ A.opDomain) {t : ℝ} (ht : 0 ≤ t) :
    ‖hA.mildEvolution t x - hA.mildEvolution t y‖ ≤ Real.exp (ω * t) * ‖x - y‖ := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [IsOmegaMAccretive.mildEvolution]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have htx := tendsto_exp_formula_of_mem_domain hA hx htp
    have hty := tendsto_exp_formula_of_mem_domain hA hy htp
    have hlhs : Tendsto (fun n : ℕ ↦
        ‖(hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] x - (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] y‖)
        atTop (𝓝 ‖hA.mildEvolution t x - hA.mildEvolution t y‖) :=
      (htx.sub hty).norm
    have hrhs_base := (tendsto_inv_one_sub_pow_exp t ω).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n : ℕ ↦ (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1) * ‖x - y‖)
        atTop (𝓝 (Real.exp (ω * t) * ‖x - y‖)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hrhs_base.mul_const ‖x - y‖
    have hlim_step : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const ω
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [hlim_step.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hlam : 0 < t / (n + 1 : ℝ) := div_pos htp (by positivity)
    exact hA.1.norm_iterate_resolvent_sub_le hlam hn
      (hA.isAccretiveResolvent_resolvent hlam hn) (n + 1) x y

/-- **Crandall–Liggett uniform implicit-Euler error bound on `A.opDomain`** ([crandall1971]). -/
@[main_result, cite crandall1971 "Uniform error estimate for implicit-Euler approximations"
  (relation := exact)]
theorem IsOmegaMAccretive.euler_time_error (hA : A.IsOmegaMAccretive ω)
    {p v : E} (hv : v ∈ A p) {h T t : ℝ} (hh : 0 < h)
    (hhω : h * max ω 0 ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(hA.resolvent h)^[⌊t / h⌋₊] p - hA.mildEvolution t p‖ ≤
      Real.exp (4 * max ω 0 * max T 0) * ‖v‖ * Real.sqrt (h ^ 2 + max T 0 * h) := by
  let ω₀ : ℝ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  let T₀ : ℝ := max T 0
  have htT₀ : t ≤ T₀ := ht.2.trans (le_max_left T 0)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_div, Nat.floor_zero, iterate_zero_apply, IsOmegaMAccretive.mildEvolution,
      lt_self_iff_false, false_and, ↓reduceIte, sub_self, norm_zero]
    positivity
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htx := tendsto_exp_formula_of_mem_domain hA ⟨v, hv⟩ htp
    have hlhs : Tendsto (fun n : ℕ ↦
        ‖(hA.resolvent h)^[⌊t / h⌋₊] p - (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p‖)
        atTop (𝓝 ‖(hA.resolvent h)^[⌊t / h⌋₊] p - hA.mildEvolution t p‖) :=
      (tendsto_const_nhds.sub htx).norm
    have hstep_lim : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrhs : Tendsto (fun n : ℕ ↦
        Real.exp (4 * ω₀ * T₀) * ‖v‖ *
          Real.sqrt ((h + t / (n + 1 : ℝ)) ^ 2 + T₀ * (h + t / (n + 1 : ℝ))))
        atTop (𝓝 (Real.exp (4 * ω₀ * T₀) * ‖v‖ * Real.sqrt (h ^ 2 + T₀ * h))) := by
      have hadd := hstep_lim.const_add h
      have hinner : Tendsto (fun n : ℕ ↦
          (h + t / (n + 1 : ℝ)) ^ 2 + T₀ * (h + t / (n + 1 : ℝ)))
          atTop (𝓝 (h ^ 2 + T₀ * h)) := by
        simpa only [add_zero] using (hadd.pow 2).add (hadd.const_mul T₀)
      exact ((Real.continuous_sqrt.tendsto _).comp hinner).const_mul
        (Real.exp (4 * ω₀ * T₀) * ‖v‖)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    have hmul_lim : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using hstep_lim.mul_const ω₀
    have hsmall : ∀ᶠ n : ℕ in atTop, (t / (n + 1 : ℝ)) * ω₀ ≤ 1 / 2 :=
      (hmul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
    filter_upwards [hsmall] with n hn
    let k : ℝ := t / (n + 1 : ℝ)
    have hk : 0 < k := div_pos htp (by positivity)
    have hhω' : h * ω < 1 := by nlinarith only [hhω, hh, le_max_left ω 0]
    have hkω' : k * ω < 1 := by nlinarith only [hn, hk, le_max_left ω 0]
    have hcomp := hA.1.crandallLiggett_mesh_comparison_symm hh hk (by linarith) (by linarith)
      (hA.isAccretiveResolvent_resolvent hh hhω')
      (hA.isAccretiveResolvent_resolvent hk hkω') hv ⌊t / h⌋₊ (n + 1)
    have hfl : ⌊t / k⌋₊ = n + 1 := by
      have : t / k = (n + 1 : ℕ) := by dsimp [k]; field_simp [htp.ne']; norm_cast
      rw [this, Nat.floor_natCast]
    have hw1 := step_weight_le_exp hω₀ hh ht.1 hhω
    have hw2 := step_weight_le_exp hω₀ hk ht.1 hn
    rw [hfl] at hw2
    have hw : (1 - h * ω₀)⁻¹ ^ ⌊t / h⌋₊ * (1 - k * ω₀)⁻¹ ^ (n + 1) ≤ Real.exp (4 * ω₀ * T₀) := by
      calc (1 - h * ω₀)⁻¹ ^ ⌊t / h⌋₊ * (1 - k * ω₀)⁻¹ ^ (n + 1)
          ≤ Real.exp (2 * ω₀ * t) * Real.exp (2 * ω₀ * t) :=
            mul_le_mul hw1 hw2 (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (Real.exp_pos _).le
        _ = Real.exp (4 * ω₀ * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (4 * ω₀ * T₀) := by gcongr
    have hsq := mesh_sqrt_le hh hk ht.1 htT₀
    rw [hfl] at hsq
    exact hcomp.trans (by
      calc (1 - h * ω₀)⁻¹ ^ ⌊t / h⌋₊ * (1 - k * ω₀)⁻¹ ^ (n + 1) *
            (‖v‖ * Real.sqrt ((((⌊t / h⌋₊ : ℝ) * h - ((n + 1 : ℕ) : ℝ) * k) ^ 2) +
              (⌊t / h⌋₊ : ℝ) * h ^ 2 + ((n + 1 : ℕ) : ℝ) * k ^ 2))
          ≤ Real.exp (4 * ω₀ * T₀) * (‖v‖ * Real.sqrt ((h + k) ^ 2 + T₀ * (h + k))) :=
            mul_le_mul hw (mul_le_mul_of_nonneg_left hsq (norm_nonneg v))
              (by positivity) (by positivity)
        _ = Real.exp (4 * ω₀ * T₀) * ‖v‖ * Real.sqrt ((h + k) ^ 2 + T₀ * (h + k)) := by ring)

/-- **Uniform convergence of implicit-Euler paths on every bounded interval `[0, T]`**
for arbitrary `ω`-m-accretive operators on arbitrary real Banach spaces and initial states
in `closure A.opDomain` (Theorem I of [crandall1971]). -/
@[main_result, cite crandall1971 "Crandall-Liggett uniform convergence of implicit Euler"
  (relation := exact)]
theorem IsOmegaMAccretive.crandall_liggett_uniform_euler_convergence (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ closure A.opDomain) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ (hA.resolvent (h n))^[⌊t / h n⌋₊] p)
      (fun t ↦ hA.mildEvolution t p) atTop (Icc 0 T) := by
  let ω₀ : ℝ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  let T₀ : ℝ := max T 0
  let B : ℝ := Real.exp (2 * ω₀ * T₀)
  have hB_pos : 0 < B := Real.exp_pos _
  -- First prove uniform convergence for `q ∈ A.opDomain`.
  have hdom : ∀ {q : E}, q ∈ A.opDomain →
      TendstoUniformlyOn (fun n t ↦ (hA.resolvent (h n))^[⌊t / h n⌋₊] q)
        (fun t ↦ hA.mildEvolution t q) atTop (Icc 0 T) := by
    intro q hq
    obtain ⟨v, hv⟩ := hq
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hmul_lim : Tendsto (fun n ↦ h n * ω₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const ω₀
    have hsmall : ∀ᶠ n in atTop, h n * ω₀ ≤ 1 / 2 :=
      (hmul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
    have hinner : Tendsto (fun n ↦ (h n) ^ 2 + T₀ * h n) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
        (hlim.pow 2).add (hlim.const_mul T₀)
    have herr : Tendsto (fun n ↦
        Real.exp (4 * ω₀ * T₀) * ‖v‖ * Real.sqrt ((h n) ^ 2 + T₀ * h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hinner).const_mul (Real.exp (4 * ω₀ * T₀) * ‖v‖)
    filter_upwards [hsmall, herr.eventually (gt_mem_nhds hε)] with n hn hlt t ht
    rw [dist_comm, dist_eq_norm]
    exact (hA.euler_time_error hv (hh n) hn ht).trans_lt hlt
  -- Now extend to `p ∈ closure A.opDomain` using the uniform `e^{ω₀ T₀}` Lipschitz bound!
  -- First note that for any `q₁, q₂ ∈ A.opDomain`, `‖S(t) q₁ - S(t) q₂‖ ≤ B * ‖q₁ - q₂‖`,
  -- and we compare via the Cauchy property of `S(t) q_k` directly.
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / (3 * B)) (by positivity)
  have hmul_lim : Tendsto (fun n ↦ h n * ω₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const ω₀
  have hsmall : ∀ᶠ n in atTop, h n * ω₀ ≤ 1 / 2 :=
    (hmul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
  -- Bound `‖S(t) p - S(t) q‖ ≤ exp (ω * t) * ‖p - q‖` directly from the exponential formula!
  have hS_lip : ∀ t ∈ Icc (0 : ℝ) T,
      dist (hA.mildEvolution t p) (hA.mildEvolution t q) ≤ B * dist p q := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [IsOmegaMAccretive.mildEvolution, lt_self_iff_false, false_and, ↓reduceIte]
      have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
      nlinarith only [hB1, dist_nonneg (x := p) (y := q)]
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      -- Show `(hA.resolvent (t / (n+1)))^[n+1] p` converges to `hA.mildEvolution t p` first.
      have hp_cauchy : CauchySeq (fun n : ℕ ↦ (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p) := by
        rw [Metric.cauchySeq_iff]
        intro η hη
        obtain ⟨r, hr, hpr⟩ := Metric.mem_closure_iff.mp hp (η / (3 * B)) (by positivity)
        have hrc := hdom hr
        have ht_lim : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht_mul_lim : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω₀) atTop (𝓝 0) := by
          simpa only [zero_mul] using ht_lim.mul_const ω₀
        have hsm : ∀ᶠ n : ℕ in atTop, (t / (n + 1 : ℝ)) * ω₀ ≤ 1 / 2 :=
          (ht_mul_lim.eventually
            (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
        have hr_unif : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T,
            dist (hA.mildEvolution s r)
              ((hA.resolvent (t / (n + 1 : ℝ)))^[⌊s / (t / (n + 1 : ℝ))⌋₊] r) < η / 6 := by
          obtain ⟨vr, hvr⟩ := hr
          have hinner' : Tendsto (fun n : ℕ ↦
              (t / (n + 1 : ℝ)) ^ 2 + T₀ * (t / (n + 1 : ℝ))) atTop (𝓝 0) := by
            simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
              (ht_lim.pow 2).add (ht_lim.const_mul T₀)
          have herr' : Tendsto (fun n : ℕ ↦
              Real.exp (4 * ω₀ * T₀) * ‖vr‖ *
                Real.sqrt ((t / (n + 1 : ℝ)) ^ 2 + T₀ * (t / (n + 1 : ℝ)))) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
              ((Real.continuous_sqrt.tendsto 0).comp hinner').const_mul
                (Real.exp (4 * ω₀ * T₀) * ‖vr‖)
          filter_upwards [hsm,
            herr'.eventually (gt_mem_nhds (by positivity : 0 < η / 6))] with n hn hlt s hs
          rw [dist_comm, dist_eq_norm]
          exact (hA.euler_time_error hvr (div_pos htp (by positivity)) hn hs).trans_lt hlt
        obtain ⟨Nr, hNr⟩ := eventually_atTop.mp hr_unif
        obtain ⟨Ns, hNs⟩ := eventually_atTop.mp hsm
        refine ⟨max Nr Ns, fun m hm n hn ↦ ?_⟩
        have hfl : ∀ k : ℕ, ⌊t / (t / (k + 1 : ℝ))⌋₊ = k + 1 := fun k ↦ by
          have : t / (t / (k + 1 : ℝ)) = (k + 1 : ℕ) := by field_simp [htp.ne']; norm_cast
          rw [this, Nat.floor_natCast]
        have hpr_bound : ∀ k : ℕ, max Nr Ns ≤ k →
            dist ((hA.resolvent (t / (k + 1 : ℝ)))^[k + 1] p)
              ((hA.resolvent (t / (k + 1 : ℝ)))^[k + 1] r) < η / 3 := fun k hk ↦ by
          have hkω : (t / (k + 1 : ℝ)) * ω₀ ≤ 1 / 2 := hNs k ((le_max_right _ _).trans hk)
          have hlam : 0 < t / (k + 1 : ℝ) := div_pos htp (by positivity)
          have hlamω : (t / (k + 1 : ℝ)) * ω < 1 := by
            nlinarith only [hkω, hlam, le_max_left ω 0]
          have hlip := hA.1.norm_iterate_resolvent_sub_le hlam hlamω
            (hA.isAccretiveResolvent_resolvent hlam hlamω) (k + 1) p r
          have hw := step_weight_le_exp hω₀ hlam ht.1 hkω
          rw [hfl k] at hw
          have hw_le : (1 - (t / (k + 1 : ℝ)) * ω)⁻¹ ^ (k + 1) ≤ B := by
            have h1 : (1 - (t / (k + 1 : ℝ)) * ω)⁻¹ ≤ (1 - (t / (k + 1 : ℝ)) * ω₀)⁻¹ := by
              apply inv_anti₀ (by linarith)
              nlinarith only [hlam, le_max_left ω 0]
            have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hlamω).le) h1 (k + 1)
            exact (h2.trans hw).trans
              (Real.exp_le_exp.mpr (by nlinarith only [hω₀, ht.2, le_max_left T 0]))
          rw [dist_eq_norm]
          calc ‖(hA.resolvent (t / (k + 1 : ℝ)))^[k + 1] p -
                (hA.resolvent (t / (k + 1 : ℝ)))^[k + 1] r‖
              ≤ B * ‖p - r‖ := hlip.trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
            _ < B * (η / (3 * B)) := by
                rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hpr hB_pos
            _ = η / 3 := by field_simp [hB_pos.ne']
        have hm_r := hNr m ((le_max_left _ _).trans hm) t ht
        have hn_r := hNr n ((le_max_left _ _).trans hn) t ht
        rw [hfl m] at hm_r; rw [hfl n] at hn_r
        have htri := dist_triangle4
          ((hA.resolvent (t / (m + 1 : ℝ)))^[m + 1] p)
          ((hA.resolvent (t / (m + 1 : ℝ)))^[m + 1] r)
          (hA.mildEvolution t r)
          ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] r)
        have htri2 := dist_triangle
          ((hA.resolvent (t / (m + 1 : ℝ)))^[m + 1] p)
          ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] r)
          ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p)
        rw [dist_comm ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] r)
          ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p)] at htri2
        have hm_r' : dist ((hA.resolvent (t / (m + 1 : ℝ)))^[m + 1] r)
            (hA.mildEvolution t r) < η / 6 := by
          rwa [dist_comm]
        linarith [hpr_bound m hm, hpr_bound n hn, hm_r', hn_r, htri, htri2]
      obtain ⟨yp, hyp⟩ := cauchySeq_tendsto_of_complete hp_cauchy
      have hyp_eq : hA.mildEvolution t p = yp := by
        classical
        simp only [IsOmegaMAccretive.mildEvolution, ite_eq_left (And.intro htp hp)]
        exact hyp.limUnder_eq
      rw [hyp_eq]
      have hq_tend := tendsto_exp_formula_of_mem_domain hA hq htp
      have hlhs : Tendsto (fun n : ℕ ↦
          dist ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p)
            ((hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] q))
          atTop (𝓝 (dist yp (hA.mildEvolution t q))) := hyp.dist hq_tend
      have ht_lim : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht_mul_lim : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using ht_lim.mul_const ω₀
      have hsm : ∀ᶠ n : ℕ in atTop, (t / (n + 1 : ℝ)) * ω₀ ≤ 1 / 2 :=
        (ht_mul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
      refine le_of_tendsto hlhs ?_
      filter_upwards [hsm] with n hn
      have hlam : 0 < t / (n + 1 : ℝ) := div_pos htp (by positivity)
      have hlamω : (t / (n + 1 : ℝ)) * ω < 1 := by nlinarith only [hn, hlam, le_max_left ω 0]
      have hfl : ⌊t / (t / (n + 1 : ℝ))⌋₊ = n + 1 := by
        have : t / (t / (n + 1 : ℝ)) = (n + 1 : ℕ) := by field_simp [htp.ne']; norm_cast
        rw [this, Nat.floor_natCast]
      have hlip := hA.1.norm_iterate_resolvent_sub_le hlam hlamω
        (hA.isAccretiveResolvent_resolvent hlam hlamω) (n + 1) p q
      have hw := step_weight_le_exp hω₀ hlam ht.1 hn
      rw [hfl] at hw
      have hw_le : (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1) ≤ B := by
        have h1 : (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ≤ (1 - (t / (n + 1 : ℝ)) * ω₀)⁻¹ := by
          apply inv_anti₀ (by linarith)
          nlinarith only [hlam, le_max_left ω 0]
        exact ((pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hlamω).le) h1 (n + 1)).trans hw).trans
          (Real.exp_le_exp.mpr (by nlinarith only [hω₀, ht.2, le_max_left T 0]))
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip.trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
  filter_upwards [hsmall,
    Metric.tendstoUniformlyOn_iff.mp (hdom hq) (ε / 3) (by positivity)] with n hn hqn t ht
  have hlam : 0 < h n := hh n
  have hlamω : h n * ω < 1 := by nlinarith only [hn, hlam, le_max_left ω 0]
  have hleft := hS_lip t ht
  have hright : dist ((hA.resolvent (h n))^[⌊t / h n⌋₊] q)
      ((hA.resolvent (h n))^[⌊t / h n⌋₊] p) ≤ B * dist p q := by
    rw [dist_eq_norm, dist_eq_norm]
    have hlip := hA.1.norm_iterate_resolvent_sub_le hlam hlamω
      (hA.isAccretiveResolvent_resolvent hlam hlamω) ⌊t / h n⌋₊ p q
    have hw := step_weight_le_exp hω₀ hlam ht.1 hn
    have hw_le : (1 - h n * ω)⁻¹ ^ ⌊t / h n⌋₊ ≤ B := by
      have h1 : (1 - h n * ω)⁻¹ ≤ (1 - h n * ω₀)⁻¹ := by
        apply inv_anti₀ (by linarith)
        nlinarith only [hlam, le_max_left ω 0]
      exact ((pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hlamω).le) h1 _).trans hw).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hω₀, ht.2, le_max_left T 0]))
    rw [norm_sub_rev] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
  have hBpq : B * dist p q < ε / 3 := by
    calc B * dist p q < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hpq hB_pos
      _ = ε / 3 := by field_simp [hB_pos.ne']
  have htri := dist_triangle4 (hA.mildEvolution t p) (hA.mildEvolution t q)
    ((hA.resolvent (h n))^[⌊t / h n⌋₊] q) ((hA.resolvent (h n))^[⌊t / h n⌋₊] p)
  linarith [hleft, hright, hBpq, hqn t ht, htri]

/-- **Crandall–Liggett exponential formula** on `closure A.opDomain` for every `t ≥ 0`
([crandall1971]). -/
@[main_result, cite crandall1971 "Exponential formula for ω-m-accretive operators"
  (relation := exact)]
theorem IsOmegaMAccretive.crandall_liggett_exponential_formula (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ closure A.opDomain) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (hA.resolvent (t / (n + 1 : ℝ)))^[n + 1] p)
      atTop (𝓝 (hA.mildEvolution t p)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_div, IsOmegaMAccretive.mildEvolution, lt_self_iff_false, false_and, ↓reduceIte]
    have : ∀ n : ℕ, (hA.resolvent 0)^[n + 1] p = p := fun n ↦ by
      simp [IsOmegaMAccretive.resolvent]
    simpa only [this] using tendsto_const_nhds
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let h : ℕ → ℝ := fun n ↦ t / (n + 1 : ℝ)
    have hh : ∀ n, 0 < h n := fun n ↦ div_pos htp (by positivity)
    have hlim : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu := (hA.crandall_liggett_uniform_euler_convergence hp hh hlim t).tendsto_at
      ⟨ht, le_rfl⟩
    refine hu.congr fun n ↦ ?_
    have : t / h n = (n + 1 : ℕ) := by dsimp [h]; field_simp [htp.ne']; norm_cast
    rw [this, Nat.floor_natCast]

/-- **Sharp `ω`-growth / contraction bound** on `closure A.opDomain` for ALL `ω : ℝ`
([crandall1971]). -/
@[main_result, cite crandall1971 "Sharp exponential growth bound for generated semigroups"
  (relation := exact)]
theorem IsOmegaMAccretive.mildEvolution_norm_sub_le (hA : A.IsOmegaMAccretive ω)
    {x y : E} (hx : x ∈ closure A.opDomain) (hy : y ∈ closure A.opDomain)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖hA.mildEvolution t x - hA.mildEvolution t y‖ ≤ Real.exp (ω * t) * ‖x - y‖ := by
  by_cases ht0 : t = 0
  · subst ht0; simp [IsOmegaMAccretive.mildEvolution]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have htx := hA.crandall_liggett_exponential_formula hx ht
    have hty := hA.crandall_liggett_exponential_formula hy ht
    have hlhs := (htx.sub hty).norm
    have hrhs_base := (tendsto_inv_one_sub_pow_exp t ω).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n : ℕ ↦ (1 - (t / (n + 1 : ℝ)) * ω)⁻¹ ^ (n + 1) * ‖x - y‖)
        atTop (𝓝 (Real.exp (ω * t) * ‖x - y‖)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hrhs_base.mul_const ‖x - y‖
    have hlim_step : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const ω
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [hlim_step.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hlam : 0 < t / (n + 1 : ℝ) := div_pos htp (by positivity)
    exact hA.1.norm_iterate_resolvent_sub_le hlam hn
      (hA.isAccretiveResolvent_resolvent hlam hn) (n + 1) x y

omit [CompleteSpace E] in
theorem IsOmegaMAccretive.mildEvolution_zero (hA : A.IsOmegaMAccretive ω) (p : E) :
    hA.mildEvolution 0 p = p := by
  simp [IsOmegaMAccretive.mildEvolution]

theorem IsOmegaMAccretive.mildEvolution_mem_closure_opDomain (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ closure A.opDomain) {t : ℝ} (ht : 0 ≤ t) :
    hA.mildEvolution t p ∈ closure A.opDomain := by
  by_cases ht0 : t = 0
  · subst ht0; simpa only [hA.mildEvolution_zero] using hp
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hlim := hA.crandall_liggett_exponential_formula hp ht
    have hlim_step : Tendsto (fun n : ℕ ↦ (t / (n + 1 : ℝ)) * ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ t / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const ω
    refine isClosed_closure.mem_of_tendsto hlim ?_
    filter_upwards [hlim_step.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hlam : 0 < t / (n + 1 : ℝ) := div_pos htp (by positivity)
    refine subset_closure ?_
    rw [iterate_succ_apply']
    exact hA.resolvent_mem_opDomain hlam hn _

/-- Local Lipschitz regularity in time on `A.opDomain`. -/
theorem IsOmegaMAccretive.norm_mildEvolution_time_sub_le (hA : A.IsOmegaMAccretive ω)
    {p v : E} (hv : v ∈ A p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖hA.mildEvolution t p - hA.mildEvolution s p‖ ≤
      Real.exp (2 * max ω 0 * t) * ‖v‖ * (t - s) := by
  let ω₀ : ℝ := max ω 0
  have hω₀ : 0 ≤ ω₀ := le_max_right _ _
  have hA0 : A.IsOmegaAccretive ω₀ := hA.1.mono (le_max_left _ _)
  let h : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu := hA.crandall_liggett_uniform_euler_convergence (subset_closure ⟨v, hv⟩) hh hlim t
  have htend_t := hu.tendsto_at ⟨hs.trans hst, le_rfl⟩
  have htend_s := hu.tendsto_at ⟨hs, hst⟩
  have hlhs := (htend_t.sub htend_s).norm
  have hrhs : Tendsto (fun n : ℕ ↦
      Real.exp (2 * ω₀ * t) * ‖v‖ * ((t - s) + h n))
      atTop (𝓝 (Real.exp (2 * ω₀ * t) * ‖v‖ * (t - s))) := by
    simpa only [add_zero] using (hlim.const_add (t - s)).const_mul (Real.exp (2 * ω₀ * t) * ‖v‖)
  have hmul_lim : Tendsto (fun n ↦ h n * ω₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const ω₀
  have hsmall : ∀ᶠ n : ℕ in atTop, h n * ω₀ ≤ 1 / 2 :=
    (hmul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hsmall] with n hn
  have hlam : 0 < h n := hh n
  have hlamω : h n * ω < 1 := by nlinarith only [hn, hlam, le_max_left ω 0]
  have hlamω₀ : h n * ω₀ < 1 := by linarith
  let m : ℕ := ⌊s / h n⌋₊
  let k : ℕ := ⌊t / h n⌋₊
  have hmk : m ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right hst hlam.le)
  have hdiff_eq : (hA.resolvent (h n))^[k] p - (hA.resolvent (h n))^[m] p =
      (hA.resolvent (h n))^[m] ((hA.resolvent (h n))^[k - m] p) - (hA.resolvent (h n))^[m] p := by
    rw [← iterate_add_apply, Nat.add_sub_cancel' hmk]
  rw [hdiff_eq]
  have hlip := hA0.norm_iterate_resolvent_sub_le hlam hlamω₀
    (hA.isAccretiveResolvent_resolvent hlam hlamω) m ((hA.resolvent (h n))^[k - m] p) p
  have hstep := hA0.norm_iterate_resolvent_sub_self_le hω₀ hlam hlamω₀
    (hA.isAccretiveResolvent_resolvent hlam hlamω) hv (k - m)
  have hw : (1 - h n * ω₀)⁻¹ ^ m * (1 - h n * ω₀)⁻¹ ^ (k - m) ≤ Real.exp (2 * ω₀ * t) := by
    rw [← pow_add, Nat.add_sub_cancel' hmk]
    exact step_weight_le_exp hω₀ hlam (hs.trans hst) hn
  have htime : ((k - m : ℕ) : ℝ) * h n ≤ (t - s) + h n := by
    have h1 : (k : ℝ) * h n ≤ t :=
      (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg (hs.trans hst) hlam.le))
    have h2 : s - (m : ℝ) * h n < h n := by
      have := (div_lt_iff₀ hlam).mp (Nat.lt_floor_add_one (s / h n))
      linarith
    rw [Nat.cast_sub hmk]
    linarith
  calc ‖(hA.resolvent (h n))^[m] ((hA.resolvent (h n))^[k - m] p) - (hA.resolvent (h n))^[m] p‖
      ≤ (1 - h n * ω₀)⁻¹ ^ m * ((1 - h n * ω₀)⁻¹ ^ (k - m) * (((k - m : ℕ) : ℝ) * h n * ‖v‖)) :=
        hlip.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
    _ = ((1 - h n * ω₀)⁻¹ ^ m * (1 - h n * ω₀)⁻¹ ^ (k - m)) * ‖v‖ * (((k - m : ℕ) : ℝ) * h n) := by
        ring
    _ ≤ Real.exp (2 * ω₀ * t) * ‖v‖ * ((t - s) + h n) := by
        gcongr

/-- Strong continuity of `t ↦ hA.mildEvolution t p` on `[0, ∞)` for `p ∈ closure A.opDomain`. -/
theorem IsOmegaMAccretive.continuousOn_mildEvolution (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ closure A.opDomain) :
    ContinuousOn (fun t : ℝ ↦ hA.mildEvolution t p) (Ici 0) := by
  have hdom : ∀ {q : E}, q ∈ A.opDomain →
      ContinuousOn (fun t : ℝ ↦ hA.mildEvolution t q) (Ici 0) := by
    intro q ⟨v, hv⟩ t ht
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    let C : ℝ := Real.exp (2 * max ω 0 * (t + 1)) * ‖v‖ + 1
    have hC : 0 < C := by positivity
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst
    have hst1 : |s - t| < 1 := hst.trans_le (min_le_left _ _)
    have hstε : C * |s - t| < ε := by
      have := (lt_div_iff₀ hC).mp (hst.trans_le (min_le_right _ _))
      linarith
    rw [dist_eq_norm]
    have hbound : ‖hA.mildEvolution s q - hA.mildEvolution t q‖ ≤
        Real.exp (2 * max ω 0 * (t + 1)) * ‖v‖ * |s - t| := by
      rcases le_total s t with hle | hge
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h1 := hA.norm_mildEvolution_time_sub_le hv hs hle
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith only [le_max_right ω 0])) (norm_nonneg v))
          (sub_nonneg.mpr hle))
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hs1 : s ≤ t + 1 := by linarith [(abs_lt.mp hst1).2]
        have h1 := hA.norm_mildEvolution_time_sub_le hv ht hge
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith only [le_max_right ω 0, hs1])) (norm_nonneg v))
          (sub_nonneg.mpr hge))
    exact hbound.trans_lt (by nlinarith only [hstε, abs_nonneg (s - t)])
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  let B : ℝ := Real.exp (max ω 0 * (t + 1))
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / (3 * B)) (by positivity)
  obtain ⟨δ, hδ, hqcont⟩ := Metric.continuousWithinAt_iff.mp (hdom hq t ht) (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hst ↦ ?_⟩
  have hstδ : dist s t < δ := hst.trans_le (min_le_left _ _)
  have hs1 : s ≤ t + 1 := by
    rw [Real.dist_eq] at hst
    linarith [(abs_lt.mp (hst.trans_le (min_le_right _ _))).2]
  have h1 : dist (hA.mildEvolution s p) (hA.mildEvolution s q) < ε / 3 := by
    rw [dist_eq_norm]
    calc ‖hA.mildEvolution s p - hA.mildEvolution s q‖
        ≤ Real.exp (ω * s) * ‖p - q‖ := hA.mildEvolution_norm_sub_le hp (subset_closure hq) hs
      _ ≤ B * ‖p - q‖ := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (calc ω * s ≤ max ω 0 * s :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hs
            _ ≤ max ω 0 * (t + 1) := mul_le_mul_of_nonneg_left hs1 (le_max_right _ _)))
          (norm_nonneg _)
      _ < B * (ε / (3 * B)) := by rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hpq hB
      _ = ε / 3 := by field_simp [hB.ne']
  have h2 : dist (hA.mildEvolution s q) (hA.mildEvolution t q) < ε / 3 := hqcont hs hstδ
  have h3 : dist (hA.mildEvolution t q) (hA.mildEvolution t p) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    calc ‖hA.mildEvolution t p - hA.mildEvolution t q‖
        ≤ Real.exp (ω * t) * ‖p - q‖ := hA.mildEvolution_norm_sub_le hp (subset_closure hq) ht
      _ ≤ B * ‖p - q‖ := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (calc ω * t ≤ max ω 0 * t :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) ht
            _ ≤ max ω 0 * (t + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)))
          (norm_nonneg _)
      _ < B * (ε / (3 * B)) := by rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hpq hB
      _ = ε / 3 := by field_simp [hB.ne']
  have htri := dist_triangle4 (hA.mildEvolution s p) (hA.mildEvolution s q)
    (hA.mildEvolution t q) (hA.mildEvolution t p)
  linarith

/-- **Semigroup law** `S(s + t) p = S(s) (S(t) p)` on `closure A.opDomain` for all `s, t ≥ 0`
([crandall1971]). -/
@[main_result, cite crandall1971 "Semigroup property of the Crandall-Liggett evolution"
  (relation := exact)]
theorem IsOmegaMAccretive.mildEvolution_add (hA : A.IsOmegaMAccretive ω)
    {p : E} (hp : p ∈ closure A.opDomain) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    hA.mildEvolution (s + t) p = hA.mildEvolution s (hA.mildEvolution t p) := by
  have hdom : ∀ {q : E}, q ∈ A.opDomain →
      hA.mildEvolution (s + t) q = hA.mildEvolution s (hA.mildEvolution t q) := by
    intro q ⟨v, hv⟩
    let ω₀ : ℝ := max ω 0
    have hω₀ : 0 ≤ ω₀ := le_max_right _ _
    have hA0 : A.IsOmegaAccretive ω₀ := hA.1.mono (le_max_left _ _)
    let h : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
    have hlim : Tendsto h atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hst_conv := (hA.crandall_liggett_uniform_euler_convergence (subset_closure ⟨v, hv⟩)
      hh hlim (s + t)).tendsto_at ⟨add_nonneg hs ht, le_rfl⟩
    have ht_conv := (hA.crandall_liggett_uniform_euler_convergence (subset_closure ⟨v, hv⟩)
      hh hlim t).tendsto_at ⟨ht, le_rfl⟩
    have hSt_mem : hA.mildEvolution t q ∈ closure A.opDomain :=
      hA.mildEvolution_mem_closure_opDomain (subset_closure ⟨v, hv⟩) ht
    have hs_conv := (hA.crandall_liggett_uniform_euler_convergence hSt_mem
      hh hlim s).tendsto_at ⟨hs, le_rfl⟩
    have hmul_lim : Tendsto (fun n ↦ h n * ω₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const ω₀
    have hsmall : ∀ᶠ n : ℕ in atTop, h n * ω₀ ≤ 1 / 2 :=
      (hmul_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ hn.le
    -- Show `‖J_{h n}^[⌊(s+t)/h n⌋] q - S s (S t q)‖ → 0`.
    have hgoal : Tendsto (fun n : ℕ ↦
        dist ((hA.resolvent (h n))^[⌊(s + t) / h n⌋₊] q)
          (hA.mildEvolution s (hA.mildEvolution t q)))
        atTop (𝓝 0) := by
      let B : ℝ := Real.exp (2 * ω₀ * (s + t + 1))
      have h1 : Tendsto (fun n ↦ B * h n * ‖v‖) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hlim.const_mul B).mul_const ‖v‖
      have h2 : Tendsto (fun n ↦ B * dist ((hA.resolvent (h n))^[⌊t / h n⌋₊] q)
          (hA.mildEvolution t q)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp ht_conv).const_mul B
      have h3 : Tendsto (fun n ↦ dist ((hA.resolvent (h n))^[⌊s / h n⌋₊] (hA.mildEvolution t q))
          (hA.mildEvolution s (hA.mildEvolution t q))) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hs_conv
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (by simpa only [add_zero] using (h1.add h2).add h3)
      filter_upwards [hsmall, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt1
      have hlam : 0 < h n := hh n
      have hlamω : h n * ω < 1 := by nlinarith only [hn, hlam, le_max_left ω 0]
      have hlamω₀ : h n * ω₀ < 1 := by linarith
      let ms : ℕ := ⌊s / h n⌋₊
      let mt : ℕ := ⌊t / h n⌋₊
      let mst : ℕ := ⌊(s + t) / h n⌋₊
      have hlo : ms + mt ≤ mst := by
        have hs' := (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg hs hlam.le))
        have ht' := (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg ht hlam.le))
        exact Nat.le_floor ((le_div_iff₀ hlam).mpr (by push_cast; linarith))
      have hhi : mst ≤ ms + mt + 1 := by
        have hs' := (div_lt_iff₀ hlam).mp (Nat.lt_floor_add_one (s / h n))
        have ht' := (div_lt_iff₀ hlam).mp (Nat.lt_floor_add_one (t / h n))
        have hlt : (s + t) / h n < ((ms + mt + 2 : ℕ) : ℝ) :=
          (div_lt_iff₀ hlam).mpr (by push_cast; linarith)
        exact Nat.lt_succ_iff.mp (Nat.floor_lt (div_nonneg (add_nonneg hs ht) hlam.le) |>.mpr hlt)
      have hgap : dist ((hA.resolvent (h n))^[mst] q) ((hA.resolvent (h n))^[ms + mt] q) ≤
          B * h n * ‖v‖ := by
        rw [dist_eq_norm]
        rcases eq_or_lt_of_le hlo with heq | hlt'
        · rw [heq, sub_self, norm_zero]; positivity
        · have heq : mst = ms + mt + 1 := le_antisymm hhi hlt'
          rw [heq, show (hA.resolvent (h n))^[ms + mt + 1] q - (hA.resolvent (h n))^[ms + mt] q =
              (hA.resolvent (h n))^[ms + mt] (hA.resolvent (h n) q) -
                (hA.resolvent (h n))^[ms + mt] q by rw [← iterate_succ_apply]]
          have hlip := hA0.norm_iterate_resolvent_sub_le hlam hlamω₀
            (hA.isAccretiveResolvent_resolvent hlam hlamω) (ms + mt) (hA.resolvent (h n) q) q
          have hstep := hA0.norm_resolvent_sub_self_le hlam hlamω₀
            (hA.isAccretiveResolvent_resolvent hlam hlamω) hv
          have hw : (1 - h n * ω₀)⁻¹ ^ (ms + mt) * (1 - h n * ω₀)⁻¹ ≤ B := by
            rw [← pow_succ]
            have hb1 := step_weight_le_exp hω₀ hlam (add_nonneg hs ht) hn
            have hle_m : ms + mt + 1 ≤ ⌊(s + t + h n) / h n⌋₊ := by
              have hs' := (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg hs hlam.le))
              have ht' := (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg ht hlam.le))
              exact Nat.le_floor ((le_div_iff₀ hlam).mpr (by push_cast; linarith))
            have hge1 : 1 ≤ (1 - h n * ω₀)⁻¹ :=
              (one_le_inv₀ (sub_pos.mpr hlamω₀)).mpr (by nlinarith only [hlam, hω₀])
            exact (pow_le_pow_right₀ hge1 hle_m).trans
              ((step_weight_le_exp hω₀ hlam (by linarith) hn).trans
                (Real.exp_le_exp.mpr (by nlinarith only [hω₀, hlt1])))
          calc ‖(hA.resolvent (h n))^[ms + mt] (hA.resolvent (h n) q) -
                (hA.resolvent (h n))^[ms + mt] q‖
              ≤ (1 - h n * ω₀)⁻¹ ^ (ms + mt) * (h n * (1 - h n * ω₀)⁻¹ * ‖v‖) :=
                hlip.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
            _ = ((1 - h n * ω₀)⁻¹ ^ (ms + mt) * (1 - h n * ω₀)⁻¹) * h n * ‖v‖ := by ring
            _ ≤ B * h n * ‖v‖ := by gcongr
      have hmid : dist ((hA.resolvent (h n))^[ms + mt] q)
          ((hA.resolvent (h n))^[ms] (hA.mildEvolution t q)) ≤
          B * dist ((hA.resolvent (h n))^[mt] q) (hA.mildEvolution t q) := by
        rw [iterate_add_apply, dist_eq_norm, dist_eq_norm]
        have hlip := hA0.norm_iterate_resolvent_sub_le hlam hlamω₀
          (hA.isAccretiveResolvent_resolvent hlam hlamω) ms
          ((hA.resolvent (h n))^[mt] q) (hA.mildEvolution t q)
        have hw : (1 - h n * ω₀)⁻¹ ^ ms ≤ B :=
          (step_weight_le_exp hω₀ hlam hs hn).trans
            (Real.exp_le_exp.mpr (by nlinarith only [hω₀, ht]))
        exact hlip.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
      have htri := dist_triangle4
        ((hA.resolvent (h n))^[mst] q)
        ((hA.resolvent (h n))^[ms + mt] q)
        ((hA.resolvent (h n))^[ms] (hA.mildEvolution t q))
        (hA.mildEvolution s (hA.mildEvolution t q))
      linarith
    exact tendsto_nhds_unique hst_conv (tendsto_iff_dist_tendsto_zero.mpr hgoal)
  -- Extend from `A.opDomain` to `closure A.opDomain` by continuity.
  have h1 : ContinuousOn (fun q ↦ hA.mildEvolution (s + t) q) (closure A.opDomain) := by
    refine LipschitzOnWith.continuousOn (K := ⟨Real.exp (ω * (s + t)), (Real.exp_pos _).le⟩) ?_
    intro x hx y hy
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (⟨Real.exp (ω * (s + t)), (Real.exp_pos _).le⟩ : NNReal) =
        Real.toNNReal (Real.exp (ω * (s + t))) by
          ext; exact (Real.coe_toNNReal _ (Real.exp_pos _).le).symm,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hA.mildEvolution_norm_sub_le hx hy (add_nonneg hs ht))
  have h2 : ContinuousOn (fun q ↦ hA.mildEvolution s (hA.mildEvolution t q))
      (closure A.opDomain) := by
    refine LipschitzOnWith.continuousOn (K := ⟨Real.exp (ω * (s + t)), (Real.exp_pos _).le⟩) ?_
    intro x hx y hy
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (⟨Real.exp (ω * (s + t)), (Real.exp_pos _).le⟩ : NNReal) =
        Real.toNNReal (Real.exp (ω * (s + t))) by
          ext; exact (Real.coe_toNNReal _ (Real.exp_pos _).le).symm,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖hA.mildEvolution s (hA.mildEvolution t x) - hA.mildEvolution s (hA.mildEvolution t y)‖
        ≤ Real.exp (ω * s) * ‖hA.mildEvolution t x - hA.mildEvolution t y‖ :=
          hA.mildEvolution_norm_sub_le
            (hA.mildEvolution_mem_closure_opDomain hx ht)
            (hA.mildEvolution_mem_closure_opDomain hy ht) hs
      _ ≤ Real.exp (ω * s) * (Real.exp (ω * t) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hA.mildEvolution_norm_sub_le hx hy ht) (Real.exp_pos _).le
      _ = Real.exp (ω * (s + t)) * ‖x - y‖ := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hclosed : IsClosed {q ∈ closure A.opDomain |
      hA.mildEvolution (s + t) q = hA.mildEvolution s (hA.mildEvolution t q)} :=
    isClosed_eq (f := fun q : closure A.opDomain ↦ hA.mildEvolution (s + t) q)
      (g := fun q : closure A.opDomain ↦ hA.mildEvolution s (hA.mildEvolution t q))
      h1.domRestrict h2.domRestrict |> fun hc ↦ by
      have : {q ∈ closure A.opDomain |
          hA.mildEvolution (s + t) q = hA.mildEvolution s (hA.mildEvolution t q)} =
          Subtype.val '' {q : closure A.opDomain |
            hA.mildEvolution (s + t) q = hA.mildEvolution s (hA.mildEvolution t q)} := by
        ext q; simp [and_comm]
      rw [this]
      exact isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  exact (hclosed.closure_subset_iff.mpr (fun q hq ↦ ⟨subset_closure hq, hdom hq⟩) hp).2

/-- Joint continuity of `(t, p) ↦ hA.mildEvolution t p` on `NNReal × closure A.opDomain`. -/
theorem IsOmegaMAccretive.continuous_mildEvolution_joint (hA : A.IsOmegaMAccretive ω) :
    Continuous (fun q : NNReal × closure A.opDomain ↦ hA.mildEvolution (q.1 : ℝ) (q.2 : E)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, p⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let B : ℝ := Real.exp (max ω 0 * ((t : ℝ) + 1))
  have hle : ∀ᶠ q : NNReal × closure A.opDomain in 𝓝 (t, p),
      dist (hA.mildEvolution (q.1 : ℝ) (q.2 : E)) (hA.mildEvolution (t : ℝ) (p : E)) ≤
        B * dist (q.2 : E) p +
          dist (hA.mildEvolution (q.1 : ℝ) p) (hA.mildEvolution (t : ℝ) p) := by
    filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (t : ℝ)))] with q hq
    refine (dist_triangle _ (hA.mildEvolution (q.1 : ℝ) p) _).trans (add_le_add ?_ le_rfl)
    rw [dist_eq_norm, dist_eq_norm]
    exact (hA.mildEvolution_norm_sub_le q.2.property p.property q.1.property).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by
          have hq' : (q.1 : ℝ) < (t : ℝ) + 1 := hq
          calc ω * (q.1 : ℝ) ≤ max ω 0 * (q.1 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) q.1.property
            _ ≤ max ω 0 * ((t : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hq'.le (le_max_right _ _)))
        (norm_nonneg _))
  have hfirst : Tendsto (fun q : NNReal × closure A.opDomain ↦ B * dist (q.2 : E) p)
      (𝓝 (t, p)) (𝓝 0) := by
    have hc : Continuous (fun q : NNReal × closure A.opDomain ↦ B * dist (q.2 : E) p) := by fun_prop
    simpa only [dist_self, mul_zero] using (hc.continuousAt (x := (t, p))).tendsto
  have htime : Continuous (fun s : NNReal ↦ hA.mildEvolution (s : ℝ) (p : E)) :=
    (hA.continuousOn_mildEvolution p.property).comp_continuous continuous_subtype_val
      (fun s ↦ s.property)
  have hsecond : Tendsto (fun q : NNReal × closure A.opDomain ↦
      dist (hA.mildEvolution (q.1 : ℝ) p) (hA.mildEvolution (t : ℝ) p)) (𝓝 (t, p)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (htime.continuousAt.comp continuous_fst.continuousAt)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hle
    (by simpa only [zero_add] using hfirst.add hsecond)

/-- **The Crandall–Liggett nonlinear semigroup as a native `Flow NNReal (closure A.opDomain)`**
([crandall1971]). -/
@[cite crandall1971 "Nonlinear quasi-contraction semigroup on closure of domain"
  (relation := exact)]
noncomputable def IsOmegaMAccretive.mildSemiflow (hA : A.IsOmegaMAccretive ω) :
    Flow NNReal (closure A.opDomain) where
  toFun t p := ⟨hA.mildEvolution (t : ℝ) (p : E),
    hA.mildEvolution_mem_closure_opDomain p.property t.property⟩
  cont' := hA.continuous_mildEvolution_joint.subtype_mk _
  map_add' s t p := Subtype.ext (hA.mildEvolution_add p.property s.property t.property)
  map_zero' p := Subtype.ext (hA.mildEvolution_zero p)

theorem IsOmegaMAccretive.mildSemiflow_apply (hA : A.IsOmegaMAccretive ω)
    (t : NNReal) (p : closure A.opDomain) :
    (hA.mildSemiflow t p : E) = hA.mildEvolution (t : ℝ) (p : E) := rfl

theorem IsOmegaMAccretive.mildSemiflow_exp_bound (hA : A.IsOmegaMAccretive ω)
    (t : NNReal) (p q : closure A.opDomain) :
    dist (hA.mildSemiflow t p) (hA.mildSemiflow t q) ≤ Real.exp (ω * (t : ℝ)) * dist p q := by
  change dist (hA.mildEvolution (t : ℝ) (p : E)) (hA.mildEvolution (t : ℝ) (q : E)) ≤
    Real.exp (ω * (t : ℝ)) * dist (p : E) (q : E)
  rw [dist_eq_norm, dist_eq_norm]
  exact hA.mildEvolution_norm_sub_le p.property q.property t.property

end BanachGeneration

end OptimizationDynamics.SetValuedOperator
