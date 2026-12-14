/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.PDE.Viscosity.Comparison

/-!
# Comparison and uniqueness for the singular metric pricing equation

The doubling argument uses positivity of the damping and monotonicity of the weighted
restoring term. An exponential tilt absorbs the Lipschitz dependence of the direct
payoff term. Comparison gives uniqueness on each closed time horizon.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open PDE.Viscosity TransportDamping

/-! ### Two elementary facts -/

/-- A positive continuous multiple of an upper semicontinuous function is upper
semicontinuous. -/
private theorem upperSemicontinuousOn_pos_mul {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {S : Set α} (hf : UpperSemicontinuousOn f S) (hg : ContinuousOn g S)
    (hgpos : ∀ x ∈ S, 0 < g x) : UpperSemicontinuousOn (fun x ↦ g x * f x) S := by
  intro x hx y hy
  have hgx := hgpos x hx
  have hfy : f x < y / g x := by
    rw [lt_div_iff₀ hgx]
    linarith [mul_comm (g x) (f x)]
  set a : ℝ := (f x + y / g x) / 2 with hadef
  have ha1 : f x < a := by rw [hadef]; linarith
  have ha2 : g x * a < y := by
    have h : a < y / g x := by rw [hadef]; linarith
    calc g x * a < g x * (y / g x) := mul_lt_mul_of_pos_left h hgx
      _ = y := by field_simp
  have h1 : ∀ᶠ x' in 𝓝[S] x, f x' < a := hf x hx a ha1
  have h2 : ∀ᶠ x' in 𝓝[S] x, g x' * a < y :=
    Filter.Tendsto.eventually_lt_const ha2 ((hg x hx).mul continuousWithinAt_const)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with x' h1 h2 h3
  have := hgpos x' h3
  nlinarith

/-- Multiplying `e^{−a} X ≤ Y` by `e^{a}`. -/
private theorem metric_exp_le {a X Y : ℝ} (h : Real.exp (-a) * X ≤ Y) : X ≤ Real.exp a * Y := by
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1

/-! ### The two viscosity tests at a maximiser of the doubled functional -/

/-- **The tests at a maximiser.**  If `(tb, cb, sb, xb)` maximises the weighted doubled
functional on the box, the four coordinates are parabolically interior and the subsolution is
above the anchor at `(tb, cb)`, then the zero-order part `E` and the damping part `F` of the
subtracted tests cannot both be positive. -/
private theorem metric_doubling_test {A B μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T lam ε : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hsub : IsMetricSub φ A B μ T u) (hsuper : IsMetricSuper φ A B μ T v) (hε : 0 < ε)
    {tb cb sb xb : ℝ} (hW1 : ((tb, cb) : ℝ × ℝ) ∈ (strip T 0 1))
    (hW2 : ((sb, xb) : ℝ × ℝ) ∈ (strip T 0 1))
    (hmax : ∀ a b s x : ℝ, ((a, b) : ℝ × ℝ) ∈ (strip T 0 1) →
      ((s, x) : ℝ × ℝ) ∈ (strip T 0 1) →
      Real.exp (-(lam * a)) * (u a b - v s x) - ((a - s) ^ 2 + (b - x) ^ 2) / (2 * ε)
        ≤ Real.exp (-(lam * tb)) * (u tb cb - v sb xb)
          - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε))
    (ht : 0 < tb) (hs : 0 < sb) (hc : cb < 1) (hx : xb < 1) (habove : μ cb < u tb cb)
    (hE : 0 < lam * (u tb cb - v sb xb) - φ cb (u tb cb) * A cb + φ xb (v sb xb) * A xb)
    (hF : 0 < φ cb (u tb cb) * B cb * (u tb cb - μ cb)
      - φ xb (v sb xb) * B xb * (v sb xb - μ xb)) : False := by
  have hεne : ε ≠ 0 := hε.ne'
  set z1 := u tb cb with hz1
  set z2 := v sb xb with hz2
  set pen := ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε) with hpen
  set M := Real.exp (-(lam * tb)) * (z1 - z2) - pen with hM
  set e := Real.exp (lam * tb) with he
  have hid : e * (M + pen) = z1 - z2 := by
    rw [hM, sub_add_cancel, ← mul_assoc, he, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hexp : ∀ σ : ℝ, HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * σ) * lam) σ :=
    fun σ ↦ (((hasDerivAt_id' (x := σ)).const_mul lam).exp).congr_deriv (by ring)
  -- the subsolution test at `(tb, cb)`
  have hsubT : 0 < e * ((cb - xb) / ε) ∧
      e * lam * (M + pen) + e * ((tb - sb) / ε)
        + φ cb z1 * singularH A B μ cb z1 (e * ((cb - xb) / ε)) ≤ 0 := by
    refine (hsub
      (fun t c ↦ z2 + Real.exp (lam * t) * (M + ((t - sb) ^ 2 + (c - xb) ^ 2) / (2 * ε)))
      (fun t c ↦ Real.exp (lam * t) * lam * (M + ((t - sb) ^ 2 + (c - xb) ^ 2) / (2 * ε))
        + Real.exp (lam * t) * ((t - sb) / ε))
      (fun t c ↦ Real.exp (lam * t) * ((c - xb) / ε)) tb cb ⟨ht, hW1.1.2⟩ ⟨hW1.2.1, hc⟩
      (fun s x ↦ ((hexp s).mul (hasDerivAt_quadPos sb xb ε M hεne s x)).const_add z2)
      (fun s x ↦ ((hasDerivAt_quadPos2 sb xb ε M hεne s x).const_mul
        (Real.exp (lam * s))).const_add z2)
      (by fun_prop) (by fun_prop) ?_).1 habove
    intro q hq
    have h := hmax q.1 q.2 sb xb hq hW2
    have h2 : u q.1 q.2 - z2
        ≤ Real.exp (lam * q.1) * (M + ((q.1 - sb) ^ 2 + (q.2 - xb) ^ 2) / (2 * ε)) :=
      metric_exp_le (by linarith)
    change u q.1 q.2 - (z2 + Real.exp (lam * q.1)
        * (M + ((q.1 - sb) ^ 2 + (q.2 - xb) ^ 2) / (2 * ε)))
      ≤ z1 - (z2 + e * (M + pen))
    linarith
  -- the supersolution test at `(sb, xb)`, with the same slope
  have hsupT : 0 ≤ e * ((tb - sb) / ε)
      + φ xb z2 * singularH A B μ xb z2 (e * ((cb - xb) / ε)) := by
    refine hsuper (fun s x ↦ (z1 - e * M) + e * (0 - ((tb - s) ^ 2 + (cb - x) ^ 2) / (2 * ε)))
      (fun s _ ↦ e * ((tb - s) / ε)) (fun _ x ↦ e * ((cb - x) / ε)) sb xb
      ⟨hs, hW2.1.2⟩ ⟨hW2.2.1, hx⟩
      (fun s x ↦ ((hasDerivAt_quadNeg tb cb ε 0 hεne s x).const_mul e).const_add (z1 - e * M))
      (fun s x ↦ ((hasDerivAt_quadNeg2 tb cb ε 0 hεne s x).const_mul e).const_add
        (z1 - e * M))
      (by fun_prop) (by fun_prop) ?_ hsubT.1
    intro q hq
    have h := hmax tb cb q.1 q.2 hW1 hq
    have h2 : z1 - v q.1 q.2 ≤ e * (M + ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε)) :=
      metric_exp_le (a := lam * tb) (by linarith)
    change z2 - ((z1 - e * M) + e * (0 - pen))
      ≤ v q.1 q.2 - ((z1 - e * M) + e * (0 - ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε)))
    have k1 : e * (0 - pen) = -(e * pen) := by ring
    have k2 : e * (0 - ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε))
        = -(e * (((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε))) := by ring
    have k3 : e * (M + ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε))
        = e * M + e * (((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε)) := by ring
    have k4 : e * (M + pen) = e * M + e * pen := by ring
    linarith
  -- subtracting the tests
  obtain ⟨hP, hsubH⟩ := hsubT
  unfold singularH at hsubH hsupT
  set P := e * ((cb - xb) / ε) with hPdef
  have k1 : φ cb z1 * (-A cb + B cb * (z1 - μ cb) / P)
      = -(φ cb z1 * A cb) + φ cb z1 * B cb * (z1 - μ cb) / P := by ring
  have k2 : φ xb z2 * (-A xb + B xb * (z2 - μ xb) / P)
      = -(φ xb z2 * A xb) + φ xb z2 * B xb * (z2 - μ xb) / P := by ring
  have k3 : φ cb z1 * B cb * (z1 - μ cb) / P - φ xb z2 * B xb * (z2 - μ xb) / P
      = (φ cb z1 * B cb * (z1 - μ cb) - φ xb z2 * B xb * (z2 - μ xb)) / P := by ring
  have k4 : 0 < (φ cb z1 * B cb * (z1 - μ cb) - φ xb z2 * B xb * (z2 - μ xb)) / P :=
    div_pos hF hP
  have k5 : e * lam * (M + pen) = lam * (z1 - z2) := by rw [← hid]; ring
  linarith

/-! ### The comparison principle -/

/-- **Comparison in a separable geometry.**  Let `A, B, μ` be continuous on `[0,1]` with
`B > 0` on `[0,1)` and let `φ` be a separable metric for `μ` (neither the sign of `A`, the
monotonicity of `μ` nor the bounds `φmin`, `φmax` are used).  If `u ≤ μ(1)` is an upper
semicontinuous metric subsolution and `μ ≤ v ≤ μ(1)` a lower semicontinuous metric
supersolution, and `u ≤ v` at `t = 0` and at `c = 1`, then `u ≤ v` on `[0,T] × [0,1]`. -/
theorem metric_comparison {A B μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {φmin φmax L T : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hφ : SeparableMetric μ φ φmin φmax L)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) ((strip T 0 1)))
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) ((strip T 0 1)))
    (hucap : ∀ q ∈ (strip T 0 1), u q.1 q.2 ≤ μ 1)
    (hvμ : ∀ q ∈ (strip T 0 1), μ q.2 ≤ v q.1 q.2 ∧ v q.1 q.2 ≤ μ 1)
    (hsub : IsMetricSub φ A B μ T u) (hsuper : IsMetricSuper φ A B μ T v)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0 : ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, u t c ≤ v t c := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨t₀, ht₀, c₀, hc₀, hlt⟩ := hcon
  have hQc : IsCompact ((strip T 0 1)) := isCompact_strip T 0 1
  have hp₀Q : ((t₀, c₀) : ℝ × ℝ) ∈ (strip T 0 1) := ⟨ht₀, hc₀⟩
  -- the constants: `Ā ≥ |A|`, `−Cμ ≤ μ`, `λ = L Ā + 1`
  obtain ⟨Amax, hAmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨Cμ, hCμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ
  have hAmax0 : 0 ≤ Amax := (norm_nonneg _).trans (hAmax 0 ⟨le_rfl, zero_le_one⟩)
  have hμlow : ∀ c ∈ Icc (0 : ℝ) 1, -Cμ ≤ μ c := fun c hc ↦ by
    have h := hCμ c hc
    rw [Real.norm_eq_abs] at h
    linarith [neg_abs_le (μ c)]
  have hL := hφ.lip_nonneg
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = L * Amax + 1 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  obtain ⟨ε, hεpos, hεtend⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  -- the doubled functionals and their maximisers
  have hΦusc : ∀ n, UpperSemicontinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      Real.exp (-(lam * w.1.1)) * (u w.1.1 w.1.2 - v w.2.1 w.2.2)
        - ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n))
      ((strip T 0 1) ×ˢ (strip T 0 1)) := by
    intro n
    have hvneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -v q.1 q.2) ((strip T 0 1)) := hv.neg
    have h1 : UpperSemicontinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ u w.1.1 w.1.2 + -v w.2.1 w.2.2)
        ((strip T 0 1) ×ˢ (strip T 0 1)) :=
      (usc_comp_fst hu).add (usc_comp_snd (f := fun q : ℝ × ℝ ↦ -v q.1 q.2) hvneg)
    have h2 := upperSemicontinuousOn_pos_mul h1
      (g := fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ Real.exp (-(lam * w.1.1))) (by fun_prop)
      (fun _ _ ↦ Real.exp_pos _)
    have h3 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)))
        ((strip T 0 1) ×ˢ (strip T 0 1)) := by fun_prop
    have h4 := h2.add h3.upperSemicontinuousOn
    have hfun : (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        Real.exp (-(lam * w.1.1)) * (u w.1.1 w.1.2 + -v w.2.1 w.2.2)
          + -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)))
        = (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
          Real.exp (-(lam * w.1.1)) * (u w.1.1 w.1.2 - v w.2.1 w.2.2)
            - ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)) := by
      funext w; ring
    rw [← hfun]
    exact h4
  have hprodc : IsCompact ((strip T 0 1) ×ˢ (strip T 0 1)) := hQc.prod hQc
  have hprodne : ((strip T 0 1) ×ˢ (strip T 0 1)).Nonempty :=
    ⟨((t₀, c₀), (t₀, c₀)), ⟨hp₀Q, hp₀Q⟩⟩
  choose W hWQ hWmax using fun n ↦ (hΦusc n).exists_isMaxOn hprodne hprodc
  have hWmax' : ∀ n, ∀ a b s x : ℝ, ((a, b) : ℝ × ℝ) ∈ (strip T 0 1) →
      ((s, x) : ℝ × ℝ) ∈ (strip T 0 1) →
      Real.exp (-(lam * a)) * (u a b - v s x) - ((a - s) ^ 2 + (b - x) ^ 2) / (2 * ε n)
        ≤ Real.exp (-(lam * (W n).1.1)) * (u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2)
          - (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n) :=
    fun n a b s x ha hs ↦ hWmax n (Set.mk_mem_prod ha hs)
  -- the maximum is at least the initial gap `M₀ > 0`
  have hgap : ∀ n, Real.exp (-(lam * t₀)) * (u t₀ c₀ - v t₀ c₀)
      + (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
      ≤ Real.exp (-(lam * (W n).1.1)) * (u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2) := by
    intro n
    have h := hWmax' n t₀ c₀ t₀ c₀ hp₀Q hp₀Q
    have h0 : ((t₀ - t₀) ^ 2 + (c₀ - c₀) ^ 2) / (2 * ε n) = 0 := by simp
    linarith
  have hM₀ : 0 < Real.exp (-(lam * t₀)) * (u t₀ c₀ - v t₀ c₀) :=
    mul_pos (Real.exp_pos _) (by linarith)
  obtain ⟨M₀, hM₀pos, hgap⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ n, M₀
      + (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
      ≤ Real.exp (-(lam * (W n).1.1)) * (u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2) :=
    ⟨_, hM₀, hgap⟩
  have hpen0 : ∀ n,
      0 ≤ (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n) :=
    fun n ↦ by have := hεpos n; positivity
  have hdiff : ∀ n, 0 < u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2 := by
    intro n
    have h : 0 < Real.exp (-(lam * (W n).1.1))
        * (u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2) := by
      linarith [hgap n, hpen0 n]
    exact pos_of_mul_pos_right h (Real.exp_pos _).le
  have hvlow : ∀ n, -Cμ ≤ v (W n).2.1 (W n).2.2 :=
    fun n ↦ (hμlow _ (hWQ n).2.2).trans (hvμ _ (hWQ n).2).1
  -- the penalisation is `O(ε)`
  have hpenle : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2
      ≤ (μ 1 + Cμ) * (2 * ε n) := by
    intro n
    have hexp1 : Real.exp (-(lam * (W n).1.1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := (hWQ n).1.1.1
      nlinarith
    have h2 : Real.exp (-(lam * (W n).1.1)) * (u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2)
        ≤ u (W n).1.1 (W n).1.2 - v (W n).2.1 (W n).2.2 := by
      have := hdiff n
      nlinarith
    have h3 : u (W n).1.1 (W n).1.2 ≤ μ 1 := hucap _ (hWQ n).1
    have h5 : (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
        ≤ μ 1 + Cμ := by linarith [hgap n, hvlow n]
    rwa [div_le_iff₀ (by linarith [hεpos n] : (0 : ℝ) < 2 * ε n)] at h5
  -- a convergent subsequence of maximisers and values
  have hSc : IsCompact (((strip T 0 1) ×ˢ (strip T 0 1))
      ×ˢ (Icc (-Cμ) (μ 1) ×ˢ Icc (-Cμ) (μ 1))) :=
    hprodc.prod (isCompact_Icc.prod isCompact_Icc)
  have hYS : ∀ n, (W n, (u (W n).1.1 (W n).1.2, v (W n).2.1 (W n).2.2)) ∈
      ((strip T 0 1) ×ˢ (strip T 0 1)) ×ˢ (Icc (-Cμ) (μ 1) ×ˢ Icc (-Cμ) (μ 1)) := by
    intro n
    refine ⟨hWQ n, ⟨⟨?_, hucap _ (hWQ n).1⟩, ⟨hvlow n, (hvμ _ (hWQ n).2).2⟩⟩⟩
    linarith [hdiff n, hvlow n]
  obtain ⟨⟨⟨⟨tl, cl⟩, ⟨sl, xl⟩⟩, ⟨ζ1, ζ2⟩⟩, hlimS, ρ, hρ, hρt⟩ := hSc.tendsto_subseq hYS
  have hW1t : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 (tl, cl)) := hρt.fst_nhds.fst_nhds
  have hW2t : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 (sl, xl)) := hρt.fst_nhds.snd_nhds
  have htt : Tendsto (fun n ↦ (W (ρ n)).1.1) atTop (𝓝 tl) := hW1t.fst_nhds
  have hct : Tendsto (fun n ↦ (W (ρ n)).1.2) atTop (𝓝 cl) := hW1t.snd_nhds
  have hst : Tendsto (fun n ↦ (W (ρ n)).2.1) atTop (𝓝 sl) := hW2t.fst_nhds
  have hxt : Tendsto (fun n ↦ (W (ρ n)).2.2) atTop (𝓝 xl) := hW2t.snd_nhds
  have hz1t : Tendsto (fun n ↦ u (W (ρ n)).1.1 (W (ρ n)).1.2) atTop (𝓝 ζ1) :=
    hρt.snd_nhds.fst_nhds
  have hz2t : Tendsto (fun n ↦ v (W (ρ n)).2.1 (W (ρ n)).2.2) atTop (𝓝 ζ2) :=
    hρt.snd_nhds.snd_nhds
  -- the two limit points coincide
  have hsq0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ hpenle (ρ n)) ?_
    have := ((hεtend.comp hρ.tendsto_atTop).const_mul 2).const_mul (μ 1 + Cμ)
    simpa using this
  have hsqlim : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) atTop (𝓝 ((tl - sl) ^ 2 + (cl - xl) ^ 2)) :=
    ((htt.sub hst).pow 2).add ((hct.sub hxt).pow 2)
  have hsum0 := tendsto_nhds_unique hsqlim hsq0
  obtain ⟨hts, hcx⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum0
  have hsl : tl = sl := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hts)
  have hxl : cl = xl := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hcx)
  subst hsl hxl
  -- semicontinuity at the limit point
  have hPQ : ((tl, cl) : ℝ × ℝ) ∈ (strip T 0 1) := hlimS.1.1
  have hW1Q : ∀ n, (W (ρ n)).1 ∈ (strip T 0 1) := fun n ↦ (hWQ (ρ n)).1
  have hW2Q : ∀ n, (W (ρ n)).2 ∈ (strip T 0 1) := fun n ↦ (hWQ (ρ n)).2
  have hζ1u : ζ1 ≤ u tl cl := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 := usc_eventually_lt hu hPQ hW1Q hW1t (y := (u tl cl + ζ1) / 2)
      (show u tl cl < (u tl cl + ζ1) / 2 by linarith)
    have h2 := hz1t.eventually_const_lt (show (u tl cl + ζ1) / 2 < ζ1 by linarith)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact lt_asymm hn1 hn2
  have hζ2v : v tl cl ≤ ζ2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hW2t' : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝[(strip T 0 1)] (tl, cl)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hW2t, Eventually.of_forall hW2Q⟩
    have h1 := hW2t'.eventually (hv (tl, cl) hPQ ((ζ2 + v tl cl) / 2)
      (show (ζ2 + v tl cl) / 2 < v tl cl by linarith))
    have h2 := hz2t.eventually_lt_const (show ζ2 < (ζ2 + v tl cl) / 2 by linarith)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact lt_asymm hn1 hn2
  -- the limit gap
  have hgaplim : M₀ ≤ Real.exp (-(lam * tl)) * (ζ1 - ζ2) := by
    have hlim : Tendsto (fun n ↦ Real.exp (-(lam * (W (ρ n)).1.1))
        * (u (W (ρ n)).1.1 (W (ρ n)).1.2 - v (W (ρ n)).2.1 (W (ρ n)).2.2)) atTop
        (𝓝 (Real.exp (-(lam * tl)) * (ζ1 - ζ2))) :=
      ((htt.const_mul lam).neg.rexp).mul (hz1t.sub hz2t)
    exact ge_of_tendsto' hlim (fun n ↦ by linarith [hgap (ρ n), hpen0 (ρ n)])
  have hζ : 0 < ζ1 - ζ2 := pos_of_mul_pos_right (hM₀pos.trans_le hgaplim) (Real.exp_pos _).le
  have hgapP : 0 < u tl cl - v tl cl := by linarith
  -- the limit point is parabolically interior
  have htl0 : 0 ≤ tl := hPQ.1.1
  have hcl1 : cl ≤ 1 := hPQ.2.2
  have hclI : cl ∈ Icc (0 : ℝ) 1 := hPQ.2
  have htl : 0 < tl := by
    rcases eq_or_lt_of_le htl0 with h | h
    · exfalso
      have := hinit cl hclI
      rw [← h] at hgapP
      linarith
    · exact h
  have hcl : cl < 1 := by
    rcases eq_or_lt_of_le hcl1 with h | h
    · exfalso
      have := hright tl hPQ.1
      rw [h] at hgapP
      linarith
    · exact h
  -- limits of the coefficients
  have hcI : ∀ n, (W (ρ n)).1.2 ∈ Icc (0 : ℝ) 1 := fun n ↦ (hW1Q n).2
  have hxI : ∀ n, (W (ρ n)).2.2 ∈ Icc (0 : ℝ) 1 := fun n ↦ (hW2Q n).2
  have hwithin : ∀ {g : ℕ → ℝ}, Tendsto g atTop (𝓝 cl) → (∀ n, g n ∈ Icc (0 : ℝ) 1) →
      ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → Tendsto (fun n ↦ f (g n)) atTop (𝓝 (f cl)) :=
    fun hg hgm _ hf ↦
      (hf _ hclI).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg, Eventually.of_forall hgm⟩)
  have hAc := hwithin hct hcI hA
  have hAx := hwithin hxt hxI hA
  have hBc := hwithin hct hcI hB
  have hBx := hwithin hxt hxI hB
  have hμc := hwithin hct hcI hμ
  have hμx := hwithin hxt hxI hμ
  have hζ2μ : μ cl ≤ ζ2 := le_of_tendsto_of_tendsto' hμx hz2t (fun n ↦ (hvμ _ (hW2Q n)).1)
  have hζ1le : ζ1 ≤ μ 1 := hlimS.2.1.2
  have hζ2le : ζ2 ≤ μ 1 := hlimS.2.2.2
  have hK1 : ((cl, ζ1) : ℝ × ℝ) ∈ feasibleRegion μ := ⟨hclI, by linarith, hζ1le⟩
  have hK2 : ((cl, ζ2) : ℝ × ℝ) ∈ feasibleRegion μ := ⟨hclI, hζ2μ, hζ2le⟩
  have hev_above : ∀ᶠ n in atTop, μ (W (ρ n)).1.2 < u (W (ρ n)).1.1 (W (ρ n)).1.2 := by
    have h := (hz1t.sub hμc).eventually_const_lt (show (0 : ℝ) < ζ1 - μ cl by linarith)
    filter_upwards [h] with n hn
    linarith
  have hφ1 : Tendsto (fun n ↦ φ (W (ρ n)).1.2 (u (W (ρ n)).1.1 (W (ρ n)).1.2)) atTop
      (𝓝 (φ cl ζ1)) := by
    have hin : Tendsto (fun n ↦ ((W (ρ n)).1.2, u (W (ρ n)).1.1 (W (ρ n)).1.2)) atTop
        (𝓝[feasibleRegion μ] (cl, ζ1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hct.prodMk_nhds hz1t, ?_⟩
      filter_upwards [hev_above] with n hn
      exact ⟨hcI n, hn.le, hucap _ (hW1Q n)⟩
    exact (hφ.cont (cl, ζ1) hK1).tendsto.comp hin
  have hφ2 : Tendsto (fun n ↦ φ (W (ρ n)).2.2 (v (W (ρ n)).2.1 (W (ρ n)).2.2)) atTop
      (𝓝 (φ cl ζ2)) := by
    have hin : Tendsto (fun n ↦ ((W (ρ n)).2.2, v (W (ρ n)).2.1 (W (ρ n)).2.2)) atTop
        (𝓝[feasibleRegion μ] (cl, ζ2)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxt.prodMk_nhds hz2t, Eventually.of_forall fun n ↦
        ⟨hxI n, (hvμ _ (hW2Q n)).1, (hvμ _ (hW2Q n)).2⟩⟩
    exact (hφ.cont (cl, ζ2) hK2).tendsto.comp hin
  -- the zero-order part tends to a positive limit (Lipschitz bound)
  have hElim : Tendsto (fun n ↦
      lam * (u (W (ρ n)).1.1 (W (ρ n)).1.2 - v (W (ρ n)).2.1 (W (ρ n)).2.2)
        - φ (W (ρ n)).1.2 (u (W (ρ n)).1.1 (W (ρ n)).1.2) * A (W (ρ n)).1.2
        + φ (W (ρ n)).2.2 (v (W (ρ n)).2.1 (W (ρ n)).2.2) * A (W (ρ n)).2.2) atTop
      (𝓝 (lam * (ζ1 - ζ2) - φ cl ζ1 * A cl + φ cl ζ2 * A cl)) :=
    (((hz1t.sub hz2t).const_mul lam).sub (hφ1.mul hAc)).add (hφ2.mul hAx)
  have hEpos : 0 < lam * (ζ1 - ζ2) - φ cl ζ1 * A cl + φ cl ζ2 * A cl := by
    have hlip := hφ.lip cl hclI ζ2 ζ1 hζ2μ (by linarith) hζ1le
    have hAb : |A cl| ≤ Amax := by
      have := hAmax cl hclI
      rwa [Real.norm_eq_abs] at this
    have h1 : A cl * (φ cl ζ1 - φ cl ζ2) ≤ Amax * (L * (ζ1 - ζ2)) :=
      calc A cl * (φ cl ζ1 - φ cl ζ2) ≤ |A cl * (φ cl ζ1 - φ cl ζ2)| := le_abs_self _
        _ = |A cl| * |φ cl ζ1 - φ cl ζ2| := abs_mul _ _
        _ ≤ Amax * (L * (ζ1 - ζ2)) := mul_le_mul hAb hlip (abs_nonneg _) hAmax0
    have h2 : lam * (ζ1 - ζ2) - φ cl ζ1 * A cl + φ cl ζ2 * A cl
        = (ζ1 - ζ2) + (Amax * (L * (ζ1 - ζ2)) - A cl * (φ cl ζ1 - φ cl ζ2)) := by
      rw [hlam]; ring
    rw [h2]
    linarith
  -- the damping part tends to a positive limit
  have hFlim : Tendsto (fun n ↦
      φ (W (ρ n)).1.2 (u (W (ρ n)).1.1 (W (ρ n)).1.2) * B (W (ρ n)).1.2
          * (u (W (ρ n)).1.1 (W (ρ n)).1.2 - μ (W (ρ n)).1.2)
        - φ (W (ρ n)).2.2 (v (W (ρ n)).2.1 (W (ρ n)).2.2) * B (W (ρ n)).2.2
          * (v (W (ρ n)).2.1 (W (ρ n)).2.2 - μ (W (ρ n)).2.2)) atTop
      (𝓝 (φ cl ζ1 * B cl * (ζ1 - μ cl) - φ cl ζ2 * B cl * (ζ2 - μ cl))) :=
    ((hφ1.mul hBc).mul (hz1t.sub hμc)).sub ((hφ2.mul hBx).mul (hz2t.sub hμx))
  have hFpos : 0 < φ cl ζ1 * B cl * (ζ1 - μ cl) - φ cl ζ2 * B cl * (ζ2 - μ cl) := by
    have hdamp := hφ.damp cl hclI ζ2 ζ1 hζ2μ (by linarith) hζ1le
    have hBcl : 0 < B cl := hBpos cl ⟨hclI.1, hcl⟩
    have e : φ cl ζ1 * B cl * (ζ1 - μ cl) - φ cl ζ2 * B cl * (ζ2 - μ cl)
        = B cl * (φ cl ζ1 * (ζ1 - μ cl) - φ cl ζ2 * (ζ2 - μ cl)) := by ring
    rw [e]
    exact mul_pos hBcl (sub_pos.2 hdamp)
  -- eventually everything holds at the maximiser: contradiction with the tests
  have ev1 : ∀ᶠ n in atTop, 0 < (W (ρ n)).1.1 := htt.eventually_const_lt htl
  have ev2 : ∀ᶠ n in atTop, 0 < (W (ρ n)).2.1 := hst.eventually_const_lt htl
  have ev3 : ∀ᶠ n in atTop, (W (ρ n)).1.2 < 1 := hct.eventually_lt_const hcl
  have ev4 : ∀ᶠ n in atTop, (W (ρ n)).2.2 < 1 := hxt.eventually_lt_const hcl
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ := (ev1.and (ev2.and (ev3.and (ev4.and
    (hev_above.and ((hElim.eventually_const_lt hEpos).and
      (hFlim.eventually_const_lt hFpos))))))).exists
  exact metric_doubling_test (tb := (W (ρ n)).1.1) (cb := (W (ρ n)).1.2)
    (sb := (W (ρ n)).2.1) (xb := (W (ρ n)).2.2) hsub hsuper (hεpos (ρ n))
    (hW1Q n) (hW2Q n) (hWmax' (ρ n)) h1 h2 h3 h4 h5 h6 h7

/-- **The comparison principle for `(GF_φ)`** in every separable geometry. -/
theorem PricingGame.metricComparison (G : PricingGame) {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) : G.MetricComparison φ :=
  fun _ _ _ _ hv hw hvcap hwμ hsub hsuper hinit hright ↦
    metric_comparison G.hAc G.hBc G.hμc G.hBpos hφ hv hw hvcap hwμ hsub hsuper hinit hright

/-- **Uniqueness of the solution of `(GF_φ)`** in a separable geometry: two solutions from the
same strategy `b` agree on `[0, ∞) × [0,1]`. See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 1(i), uniqueness of the metric viscosity solution"
    (relation := specializes)]
theorem PricingGame.IsMetricSolution.unique (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L : ℝ} (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β γ : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) (hγ : G.IsMetricSolution φ b γ) :
    ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, β t c = γ t c := by
  have hle : ∀ {β γ : ℝ → ℝ → ℝ}, G.IsMetricSolution φ b β → G.IsMetricSolution φ b γ →
      ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, β t c ≤ γ t c := by
    intro β γ hβ hγ t ht c hc
    obtain ⟨hβc, hβtop, hβmem, hβsub, -⟩ := hβ.2 t ht
    obtain ⟨hγc, hγtop, hγmem, -, hγsup⟩ := hγ.2 t ht
    exact G.metricComparison hφ t ht β γ hβc.upperSemicontinuousOn hγc.lowerSemicontinuousOn
      (fun q hq ↦ (hβmem q.1 hq.1 q.2 hq.2).2) (fun q hq ↦ hγmem q.1 hq.1 q.2 hq.2) hβsub hγsup
      (fun c hc ↦ (hβ.1 c hc).le.trans (hγ.1 c hc).ge)
      (fun s hs ↦ (hβtop s hs).le.trans (hγtop s hs).ge) t ⟨ht, le_rfl⟩ c hc
  intro t ht c hc
  exact le_antisymm (hle hβ hγ t ht c hc) (hle hγ hβ t ht c hc)

end OptimizationDynamics.Game.MobiusPricing
