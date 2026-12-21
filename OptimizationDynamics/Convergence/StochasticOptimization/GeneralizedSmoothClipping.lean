/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OptimizationDynamics.Convergence.StochasticOptimization.HeavyTailClippedSGD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Generalized `(L₀, L₁)`-smoothness and gradient clipping (`8.12`)

Formalizes `(L₀, L₁)`-smoothness (Zhang et al., ICLR 2020) and clipped gradient descent / SGD on
arbitrary complete real Hilbert spaces `E` and filtered probability spaces `(Ω, ℱ, μ)`
([zhang2020clip]):

- `IsL0L1Smooth f F L₀ L₁`: Hessian-free first-order generalized smoothness on any real Hilbert
  space `E`: whenever `L₁ * ‖y - x‖ ≤ 1`, `‖F y - F x‖ ≤ (L₀ + L₁ * ‖F x‖) * ‖y - x‖`.
- `l0l1_of_hessian_bound`: proves that the classical second-order condition
  `‖∇²f(x)‖ ≤ L₀ + L₁ * ‖∇f(x)‖` implies `IsL0L1Smooth f F (2 * L₀) (2 * L₁)` via Grönwall.
- `l0l1_descent_lemma`: local quadratic upper model
  `f y ≤ f x + ⟪F x, y - x⟫ + ((L₀ + L₁ * ‖F x‖) / 2) * ‖y - x‖²` whenever `L₁ * ‖y - x‖ ≤ 1`.
- `clipped_gd_l0l1_smooth_descent`: exact one-step descent of clipped gradient descent
  `x_{k+1} = x_k - η * normClip M (F x_k)` combining both the unclipped (`O(‖F‖²)`) and clipped
  (`O(M ‖F‖)`) regimes into `-(η / 2) * min (‖F x_k‖²) (M * ‖F x_k‖)`.
- `clipped_gd_l0l1_smooth_iteration_complexity`: telescoping rate giving
  `∑_{k<T} min (‖F x_k‖²) (M * ‖F x_k‖) ≤ 2 * (f x₀ - fLow) / η` and explicit `O(ε⁻² + ε⁻¹)`
  best-iterate bound.
- `clipped_sgd_l0l1_smooth_nonconvex_le`: stochastic clipped gradient descent under
  `(L₀, L₁)`-smoothness with a.s. bounded noise `‖ξ_k‖ ≤ σ` and `M ≥ 4 σ`, handling both the
  unclipped small-gradient regime (zero bias!) and the large-gradient regime pointwise.
- `unclipped_gd_fails_on_l0l1_smooth`: concrete separation witness on `f(x) = x⁴` (which is
  globally second-order `(108, 1)`-smooth on `ℝ`): unclipped GD with ANY fixed `η > 0` diverges
  from `|x₀| > (1 / (2 η))^(1/2)`, whereas clipped GD achieves the `O(1/T)` stationarity bound.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

section L0L1Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order `(L₀, L₁)`-smoothness on a real Hilbert space `E` ([zhang2020clip]):
`f` has gradient `F` everywhere, and whenever `L₁ * ‖y - x‖ ≤ 1`,
`‖F y - F x‖ ≤ (L₀ + L₁ * ‖F x‖) * ‖y - x‖`. Note that `L₁ = 0` recovers global `L₀`-smoothness. -/
structure IsL0L1Smooth (f : E → ℝ) (F : E → E) (L₀ L₁ : ℝ) : Prop where
  /-- `F` is the Hilbert-space gradient of `f`. -/
  hasFDerivAt : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x
  /-- Nonnegativity of `L₀`. -/
  hL₀ : 0 ≤ L₀
  /-- Nonnegativity of `L₁`. -/
  hL₁ : 0 ≤ L₁
  /-- Local gradient Lipschitz bound growing linearly with `‖F x‖`. -/
  grad_lip : ∀ x y, L₁ * ‖y - x‖ ≤ 1 → ‖F y - F x‖ ≤ (L₀ + L₁ * ‖F x‖) * ‖y - x‖

attribute [nolint provenance taxonomy] IsL0L1Smooth.hasFDerivAt IsL0L1Smooth.hL₀
  IsL0L1Smooth.hL₁ IsL0L1Smooth.grad_lip

/-- **Second-order to first-order `(L₀, L₁)`-smoothness (`8.12`, `[zhang2020clip]`).**
On any real Hilbert space `E`, if `F = ∇f` is Fréchet differentiable with `‖DF(x)‖ ≤ L₀ + L₁ ‖F x‖`
everywhere, then `f` satisfies `IsL0L1Smooth f F (2 * L₀) (2 * L₁)`.
Proved by a self-contained Grönwall differential inequality along `x + t (y - x)`. -/
@[folklore, nolint taxonomy]
theorem l0l1_of_hessian_bound {f : E → ℝ} {F : E → E} {H : E → E →L[ℝ] E} {L₀ L₁ : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hH : ∀ x, HasFDerivAt F (H x) x)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hbd : ∀ x, ‖H x‖ ≤ L₀ + L₁ * ‖F x‖) :
    IsL0L1Smooth f F (2 * L₀) (2 * L₁) := by
  refine ⟨hF, by linarith, by linarith, fun x y hrad ↦ ?_⟩
  have hrad1 : L₁ * ‖y - x‖ ≤ 1 / 2 := by linarith
  by_cases hL10 : L₁ = 0
  · subst hL10
    have hlip : ∀ z, ‖H z‖ ≤ L₀ := fun z ↦ by simpa using hbd z
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := F) (s := univ)
      (fun z _ ↦ (hH z).hasFDerivWithinAt) (fun z _ ↦ hlip z) convex_univ (mem_univ x) (mem_univ y)
    have : L₀ * ‖y - x‖ ≤ (2 * L₀ + 2 * 0 * ‖F x‖) * ‖y - x‖ := by
      nlinarith [norm_nonneg (y - x)]
    exact hmvt.trans this
  · have hL1_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm hL10)
    let d : E := y - x
    let K : ℝ := L₀ + L₁ * ‖F x‖
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    let C : ℝ := L₁ * ‖d‖
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hC_le : C ≤ 1 / 2 := by dsimp [C, d]; linarith
    have hboot : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖F (x + t • d) - F x‖ ≤ ((K + ε) / L₁) * (Real.exp (C * t) - 1) := by
      intro ε hε
      let φ : ℝ → ℝ := fun t ↦ ‖F (x + t • d) - F x‖
      let ψ : ℝ → ℝ := fun t ↦ ((K + ε) / L₁) * (Real.exp (C * t) - 1)
      have hφ_cont : Continuous φ :=
        continuous_norm.comp (((continuous_iff_continuousAt.mpr fun z ↦ (hH z).continuousAt).comp
          (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const)
      have hψ_cont : Continuous ψ :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const)
      let bad : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ψ t < φ t}
      by_contra hnot
      push Not at hnot
      obtain ⟨t₁, ht₁, hlt₁⟩ := hnot
      have hbad_ne : bad.Nonempty := ⟨t₁, ht₁, hlt₁⟩
      have hbad_bdd : BddBelow bad := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf bad
      have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨le_csInf hbad_ne fun t ht ↦ ht.1.1, (csInf_le hbad_bdd ⟨ht₁, hlt₁⟩).trans ht₁.2⟩
      have hφ_le_ψ : φ t₀ ≤ ψ t₀ := by
        rcases eq_or_lt_of_le ht₀_Icc.1 with h0 | hpos
        · rw [← h0]; simp [φ, ψ]
        · have htend_φ : Tendsto φ (𝓝[<] t₀) (𝓝 (φ t₀)) :=
            hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have htend_ψ : Tendsto ψ (𝓝[<] t₀) (𝓝 (ψ t₀)) :=
            hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ t in 𝓝[<] t₀, φ t ≤ ψ t := by
            filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
            by_contra hsg; push Not at hsg
            have : t₀ ≤ s := csInf_le hbad_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀_Icc.2⟩, hsg⟩
            linarith [hs.2]
          exact le_of_tendsto_of_tendsto htend_φ htend_ψ hev
      have hφ_eq_ψ : φ t₀ = ψ t₀ := by
        refine le_antisymm hφ_le_ψ ?_
        have hclosed : IsClosed {t : ℝ | ψ t ≤ φ t} := isClosed_le hψ_cont hφ_cont
        have hex : ∀ n : ℕ, ∃ s ∈ bad, s < t₀ + 1 / (n + 1 : ℝ) := fun n ↦
          (Real.lt_sInf_add_pos hbad_ne (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).imp
            fun s hs ↦ ⟨hs.1, hs.2⟩
        obtain ⟨seq, hseq⟩ := Classical.axiomOfChoice hex
        have htop : Tendsto (fun n : ℕ ↦ t₀ + 1 / (n + 1 : ℝ)) atTop (𝓝 t₀) := by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hlim : Tendsto seq atTop (𝓝 t₀) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
            (fun n ↦ csInf_le hbad_bdd (hseq n).1) (fun n ↦ (hseq n).2.le)
        exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hseq n).1.2.le)
      have ht₀_lt1 : t₀ < 1 := by
        by_contra hge
        have ht01 : t₀ = 1 := le_antisymm ht₀_Icc.2 (not_lt.mp hge)
        have hsub : t₁ = 1 :=
          le_antisymm ht₁.2 (by rw [← ht01]; exact csInf_le hbad_bdd ⟨ht₁, hlt₁⟩)
        rw [ht01] at hφ_eq_ψ; rw [hsub] at hlt₁; linarith
      let g : ℝ → E := fun t ↦ F (x + t • d)
      have hg_d (t : ℝ) : HasDerivAt g (H (x + t • d) d) t := by
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
          simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
        exact (hH _).comp_hasDerivAt t hline
      have hψ_d (t : ℝ) : HasDerivAt ψ (((K + ε) / L₁) * C * Real.exp (C * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ C * s) C t := by
          simpa using (hasDerivAt_id t).const_mul C
        have h2 := (Real.hasDerivAt_exp (C * t)).comp t h1
        have h3 := (h2.sub_const 1).const_mul ((K + ε) / L₁)
        have heq_d : ((K + ε) / L₁) * (Real.exp (C * t) * C) =
            ((K + ε) / L₁) * C * Real.exp (C * t) := by ring
        rwa [heq_d] at h3
      let U : ℝ → ℝ := fun t ↦ (K + L₁ * φ t) * ‖d‖
      let V : ℝ → ℝ := fun t ↦ ((K + ε) / L₁) * C * Real.exp (C * t)
      have hU_cont : Continuous U :=
        (continuous_const.add (continuous_const.mul hφ_cont)).mul continuous_const
      have hV_cont : Continuous V :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hd_pos : 0 < ‖d‖ := by
        by_contra h0
        have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg d))
        simp [hd0, C] at hlt₁
      have hUV_t0 : U t₀ < V t₀ := by
        have h4 : K + L₁ * φ t₀ = (K + ε) * Real.exp (C * t₀) - ε := by
          rw [hφ_eq_ψ]; dsimp [ψ]; field_simp [hL1_pos.ne']; ring
        dsimp [U, V]; rw [h4]
        have heq_r : (K + ε) / L₁ * C * Real.exp (C * t₀) =
            (K + ε) * Real.exp (C * t₀) * ‖d‖ := by dsimp [C]; field_simp [hL1_pos.ne']
        rw [heq_r]; nlinarith [hε, hd_pos]
      have hev_UV : ∀ᶠ t in 𝓝 t₀, U t ≤ V t :=
        Filter.Eventually.mono ((isOpen_lt hU_cont hV_cont).mem_nhds hUV_t0) fun _ h ↦ le_of_lt h
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_UV
      have hle_ext : ∀ t ∈ Icc t₀ (min 1 (t₀ + δ / 2)), φ t ≤ ψ t := by
        intro t ht
        have hnorm_diff : ‖g t - g t₀‖ ≤ ψ t - ψ t₀ := by
          have hbound : ∀ s ∈ Ico t₀ t, ‖H (x + s • d) d‖ ≤ V s := fun s hs ↦ by
            have hs_dist : dist s t₀ < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
              have hle : s ≤ t₀ + δ / 2 := hs.2.le.trans (ht.2.trans (min_le_right _ _))
              linarith
            have hUs : ‖H (x + s • d) d‖ ≤ U s := by
              have h1 := ((H (x + s • d)).le_opNorm d).trans
                (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg d))
              have h2 : ‖F (x + s • d)‖ ≤ ‖F x‖ + φ s := by
                simpa [φ] using norm_add_le (F x) (F (x + s • d) - F x)
              have h3 : L₀ + L₁ * ‖F (x + s • d)‖ ≤ K + L₁ * φ s := by
                dsimp [K]; nlinarith [hL1_pos, h2]
              exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg d))
            exact hUs.trans (hδ hs_dist)
          have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
            (a := t₀) (b := t)
            (f := fun s ↦ g s - g t₀) (f' := fun s ↦ H (x + s • d) d)
            (B := fun s ↦ ψ s - ψ t₀) (B' := V)
            (fun s _ ↦ ((hg_d s).sub_const _).continuousAt.continuousWithinAt)
            (fun s _ ↦ ((hg_d s).sub_const _).hasDerivWithinAt)
            (by simp)
            (fun s ↦ (hψ_d s).sub_const _)
            hbound
            (right_mem_Icc.mpr ht.1)
          exact hmv
        have htri : φ t ≤ φ t₀ + ‖g t - g t₀‖ := by
          have := norm_add_le (g t₀ - F x) (g t - g t₀)
          simpa [φ, g] using this
        linarith [hφ_eq_ψ, hnorm_diff]
      have hbad_mem : ∃ s ∈ bad, s < min 1 (t₀ + δ / 2) := by
        have hpos : 0 < min 1 (t₀ + δ / 2) - t₀ := by
          have : t₀ < min 1 (t₀ + δ / 2) := lt_min ht₀_lt1 (by linarith)
          linarith
        exact (Real.lt_sInf_add_pos hbad_ne hpos).imp fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
      obtain ⟨s, hs_bad, hs_lt⟩ := hbad_mem
      have hs_ge : t₀ ≤ s := csInf_le hbad_bdd hs_bad
      linarith [hle_ext s ⟨hs_ge, hs_lt.le⟩, hs_bad.2]
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ ((K + ε) / L₁) * (Real.exp C - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((K / L₁) * (Real.exp C - 1))) := by
      have ht : Tendsto (fun ε : ℝ ↦ ((K + ε) / L₁) * (Real.exp C - 1))
          (𝓝 (0 : ℝ)) (𝓝 (((K + 0) / L₁) * (Real.exp C - 1))) :=
        (((tendsto_const_nhds.add tendsto_id).div_const L₁).mul tendsto_const_nhds)
      simpa using ht.mono_left nhdsWithin_le_nhds
    have hfin : ‖F y - F x‖ ≤ (K / L₁) * (Real.exp C - 1) :=
      ge_of_tendsto hlim_rhs (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
        simpa [d] using hboot ε hε 1 ⟨zero_le_one, le_rfl⟩)
    have hexp_le : Real.exp C - 1 ≤ 2 * C := by
      have h1 := Real.exp_bound (show |C| ≤ 1 by rw [abs_of_nonneg hC_nn]; linarith)
        (show 0 < 2 by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, abs_of_nonneg hC_nn, Nat.factorial_two, Nat.cast_ofNat] at h1
      have hup := (abs_le.mp h1).2
      nlinarith [hC_nn, hC_le]
    calc ‖F y - F x‖
        ≤ (K / L₁) * (Real.exp C - 1) := hfin
      _ ≤ (K / L₁) * (2 * C) := mul_le_mul_of_nonneg_left hexp_le (div_nonneg hK_nn hL1_pos.le)
      _ = (2 * L₀ + 2 * L₁ * ‖F x‖) * ‖y - x‖ := by
          dsimp [K, C, d]; field_simp [hL1_pos.ne']

/-- **Local `(L₀, L₁)` descent lemma (`8.12`, `[zhang2020clip]`).**
For any `IsL0L1Smooth f F L₀ L₁` function on a real Hilbert space `E`, whenever `L₁ * ‖y - x‖ ≤ 1`,
`f y ≤ f x + ⟪F x, y - x⟫ + ((L₀ + L₁ * ‖F x‖) / 2) * ‖y - x‖ ^ 2`. -/
@[folklore, nolint taxonomy]
theorem l0l1_descent_lemma {f : E → ℝ} {F : E → E} {L₀ L₁ : ℝ}
    (hs : IsL0L1Smooth f F L₀ L₁) {x y : E} (hrad : L₁ * ‖y - x‖ ≤ 1) :
    f y ≤ f x + ⟪F x, y - x⟫_ℝ + ((L₀ + L₁ * ‖F x‖) / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let z : ℝ → E := fun t ↦ x + t • d
  let Lx : ℝ := L₀ + L₁ * ‖F x‖
  let Q : ℝ → ℝ := fun t ↦ f (z t) - t * ⟪F x, d⟫_ℝ - (Lx / 2) * ‖d‖ ^ 2 * t ^ 2
  have hQ (t : ℝ) :
      HasDerivAt Q (⟪F (z t) - F x, d⟫_ℝ - Lx * ‖d‖ ^ 2 * t) t := by
    have hd : HasDerivAt z d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hcomp := (hs.hasFDerivAt (z t)).comp_hasDerivAt t hd
    have hlin := (hasDerivAt_id' t).mul_const ⟪F x, d⟫_ℝ
    have hquad := (hasDerivAt_pow 2 t).const_mul ((Lx / 2) * ‖d‖ ^ 2)
    have hsub := (hcomp.sub hlin).sub hquad
    refine hsub.congr_deriv ?_
    simp only [innerSL_apply_apply, inner_sub_left, one_mul, Nat.cast_ofNat]
    ring
  have hanti : AntitoneOn Q (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hQ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hQ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hQ t).deriv]
    have hzd : z t - x = t • d := by dsimp [z]; abel
    have hnorm_zd : ‖z t - x‖ = t * ‖d‖ := by
      rw [hzd, norm_smul, Real.norm_of_nonneg htI.1]
    have hrad_t : L₁ * ‖z t - x‖ ≤ 1 := by
      rw [hnorm_zd]
      have h1 : t * ‖d‖ ≤ ‖d‖ := mul_le_of_le_one_left (norm_nonneg d) htI.2
      exact (mul_le_mul_of_nonneg_left h1 hs.hL₁).trans hrad
    have hcs := real_inner_le_norm (F (z t) - F x) d
    have hlip := hs.grad_lip x (z t) hrad_t
    rw [hnorm_zd] at hlip
    have h1 := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
    nlinarith [hcs, h1]
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hQ0 : Q 0 = f x := by simp [Q, z]
  have hQ1 : Q 1 = f y - ⟪F x, d⟫_ℝ - (Lx / 2) * ‖d‖ ^ 2 := by simp [Q, z, d]
  linarith

end L0L1Smoothness

section ClippedGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step descent of clipped gradient descent under `(L₀, L₁)`-smoothness (`8.12`,
`[zhang2020clip]`).**
On any real Hilbert space `E`, if `IsL0L1Smooth f F L₀ L₁`, `0 < η`, `0 < M`,
`η * M * L₁ ≤ 1`, and `η * (L₀ + L₁ * M) ≤ 1`, then `x' = x - η • normClip M (F x)` satisfies:
`f x' ≤ f x - (η / 2) * min (‖F x‖ ^ 2) (M * ‖F x‖)`.

This differs from `[zhang2020clip]` by using first-order Hessian-free `(L₀, L₁)`-smoothness on
arbitrary real Hilbert spaces. -/
@[main_result, nolint taxonomy,
  cite zhang2020clip "Theorem 4 (Clipped GD under (L₀,L₁)-smoothness)" (relation := adapted)]
theorem clipped_gd_l0l1_smooth_descent {f : E → ℝ} {F : E → E} {L₀ L₁ η M : ℝ}
    (hs : IsL0L1Smooth f F L₀ L₁)
    (hη : 0 < η) (hM : 0 < M)
    (hηML1 : η * M * L₁ ≤ 1)
    (hηL : η * (L₀ + L₁ * M) ≤ 1)
    (x : E) :
    f (x - η • normClip M (F x)) ≤ f x - (η / 2) * min (‖F x‖ ^ 2) (M * ‖F x‖) := by
  let x' : E := x - η • normClip M (F x)
  have hdiff : x' - x = -(η • normClip M (F x)) := by dsimp [x']; abel
  have hnorm_diff : ‖x' - x‖ = η * ‖normClip M (F x)‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
  have hrad : L₁ * ‖x' - x‖ ≤ 1 := by
    rw [hnorm_diff]
    calc L₁ * (η * ‖normClip M (F x)‖)
        ≤ L₁ * (η * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_normClip_le hM.le _) hη.le) hs.hL₁
      _ = η * M * L₁ := by ring
      _ ≤ 1 := hηML1
  have hdesc := l0l1_descent_lemma hs hrad
  change f x' ≤ f x + ⟪F x, x' - x⟫_ℝ + ((L₀ + L₁ * ‖F x‖) / 2) * ‖x' - x‖ ^ 2 at hdesc
  rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hη.le] at hdesc
  by_cases hsmall : ‖F x‖ ≤ M
  · have hclip : normClip M (F x) = F x := by simp [normClip, hsmall]
    rw [hclip, real_inner_self_eq_norm_sq] at hdesc
    have hcoeff : η * (L₀ + L₁ * ‖F x‖) ≤ 1 := by
      have : L₀ + L₁ * ‖F x‖ ≤ L₀ + L₁ * M := by nlinarith [hs.hL₁, hsmall]
      nlinarith [hη, hηL]
    have h1 : f x' ≤ f x - (η / 2) * ‖F x‖ ^ 2 := by
      have hsub : ((L₀ + L₁ * ‖F x‖) / 2) * (η * ‖F x‖) ^ 2 ≤ (η / 2) * ‖F x‖ ^ 2 := by
        calc ((L₀ + L₁ * ‖F x‖) / 2) * (η * ‖F x‖) ^ 2
            = (η * (L₀ + L₁ * ‖F x‖)) * ((η / 2) * ‖F x‖ ^ 2) := by ring
          _ ≤ 1 * ((η / 2) * ‖F x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) (sq_nonneg _))
          _ = (η / 2) * ‖F x‖ ^ 2 := one_mul _
      linarith
    exact h1.trans (by
      have := min_le_left (‖F x‖ ^ 2) (M * ‖F x‖)
      nlinarith [hη])
  · have hgt : M < ‖F x‖ := not_le.mp hsmall
    have hFx_pos : 0 < ‖F x‖ := hM.trans hgt
    have hclip : normClip M (F x) = (M / ‖F x‖) • F x := by simp [normClip, hsmall]
    have hnorm_c : ‖normClip M (F x)‖ = M := by
      rw [hclip, norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hFx_pos.le),
        div_mul_cancel₀ _ hFx_pos.ne']
    have hinner_c : ⟪F x, normClip M (F x)⟫_ℝ = M * ‖F x‖ := by
      rw [hclip, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hFx_pos.ne']
    rw [hinner_c, hnorm_c] at hdesc
    have hquad_le : ((L₀ + L₁ * ‖F x‖) / 2) * (η * M) ^ 2 ≤ (η / 2) * M * ‖F x‖ := by
      have h1 : (L₀ + L₁ * ‖F x‖) * η * M ≤ ‖F x‖ := by
        have hL0M : L₀ * η * M ≤ L₀ * η * ‖F x‖ :=
          mul_le_mul_of_nonneg_left hgt.le (mul_nonneg hs.hL₀ hη.le)
        have hL1M : L₁ * ‖F x‖ * η * M = (L₁ * M * η) * ‖F x‖ := by ring
        calc (L₀ + L₁ * ‖F x‖) * η * M
            = L₀ * η * M + (L₁ * M * η) * ‖F x‖ := by ring
          _ ≤ L₀ * η * ‖F x‖ + (L₁ * M * η) * ‖F x‖ := by linarith
          _ = (η * (L₀ + L₁ * M)) * ‖F x‖ := by ring
          _ ≤ 1 * ‖F x‖ := mul_le_mul_of_nonneg_right hηL hFx_pos.le
          _ = ‖F x‖ := one_mul _
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * M / 2)
      linarith
    have h1 : f x' ≤ f x - (η / 2) * (M * ‖F x‖) := by linarith
    exact h1.trans (by
      have := min_le_right (‖F x‖ ^ 2) (M * ‖F x‖)
      nlinarith [hη])

/-- **Iteration complexity of clipped gradient descent under `(L₀, L₁)`-smoothness (`8.12`,
`[zhang2020clip]`).**
Telescoping `clipped_gd_l0l1_smooth_descent` over `T` steps gives:
`∑_{k<T} min (‖F (x k)‖²) (M * ‖F (x k)‖) ≤ 2 * (f x₀ - fLow) / η`,
and hence there exists an iterate `k < T` with
`‖F (x k)‖ ≤ max (√(2 (f x₀ - fLow) / (T η))) (2 (f x₀ - fLow) / (T η M))`.

This differs from `[zhang2020clip]` by establishing the exact mixed `O(ε⁻² + ε⁻¹)` guarantee
under Hessian-free first-order `(L₀, L₁)`-smoothness on arbitrary real Hilbert spaces. -/
@[main_result,
  cite zhang2020clip "Theorem 4 (Clipped GD complexity under (L₀,L₁)-smoothness)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := bestIterate)
    (rate := "O(1/T + 1/sqrt(T))")]
theorem clipped_gd_l0l1_smooth_iteration_complexity {f : E → ℝ} {F : E → E}
    {L₀ L₁ η M fLow : ℝ} {x₀ : E} {T : ℕ}
    (hs : IsL0L1Smooth f F L₀ L₁)
    (hLow : ∀ z, fLow ≤ f z)
    (hη : 0 < η) (hM : 0 < M)
    (hηML1 : η * M * L₁ ≤ 1)
    (hηL : η * (L₀ + L₁ * M) ≤ 1)
    (hT : 0 < T) :
    let x : ℕ → E := fun k ↦ Nat.iterate (fun z ↦ z - η • normClip M (F z)) k x₀
    (∑ k ∈ range T, min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖)) ≤ 2 * (f x₀ - fLow) / η ∧
      ∃ k ∈ range T, ‖F (x k)‖ ≤
        max (Real.sqrt (2 * (f x₀ - fLow) / ((T : ℝ) * η)))
            (2 * (f x₀ - fLow) / ((T : ℝ) * η * M)) := by
  let x : ℕ → E := fun k ↦ Nat.iterate (fun z ↦ z - η • normClip M (F z)) k x₀
  have htel : ∀ n : ℕ,
      f (x n) + (η / 2) * ∑ k ∈ range n, min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖) ≤ f x₀ := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have hstep : f (x (n + 1)) ≤ f (x n) - (η / 2) * min (‖F (x n)‖ ^ 2) (M * ‖F (x n)‖) := by
        simpa [x, Function.iterate_succ_apply'] using
          clipped_gd_l0l1_smooth_descent hs hη hM hηML1 hηL (x n)
      rw [sum_range_succ]; linarith
  have hsum_le : ∑ k ∈ range T, min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖) ≤ 2 * (f x₀ - fLow) / η := by
    rw [le_div_iff₀ hη]
    linarith [htel T, hLow (x T)]
  refine ⟨hsum_le, ?_⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hne : (range T).Nonempty := ⟨0, mem_range.mpr hT⟩
  obtain ⟨k₀, hk₀, hmin_k⟩ := exists_min_image (range T)
    (fun k ↦ min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖)) hne
  refine ⟨k₀, hk₀, ?_⟩
  have havg : min (‖F (x k₀)‖ ^ 2) (M * ‖F (x k₀)‖) ≤ 2 * (f x₀ - fLow) / ((T : ℝ) * η) := by
    have h1 : (T : ℝ) * min (‖F (x k₀)‖ ^ 2) (M * ‖F (x k₀)‖) ≤
        ∑ k ∈ range T, min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖) := by
      calc (T : ℝ) * min (‖F (x k₀)‖ ^ 2) (M * ‖F (x k₀)‖)
          = ∑ _k ∈ range T, min (‖F (x k₀)‖ ^ 2) (M * ‖F (x k₀)‖) := by simp
        _ ≤ ∑ k ∈ range T, min (‖F (x k)‖ ^ 2) (M * ‖F (x k)‖) :=
            sum_le_sum fun k hk ↦ hmin_k k hk
    have h2 := h1.trans hsum_le
    rw [le_div_iff₀ (mul_pos hTpos hη)]
    have h3 := (le_div_iff₀ hη).mp h2
    linarith
  rcases min_le_iff.mp havg with hsq | hlin
  · refine (le_max_left _ _).trans' ?_
    calc ‖F (x k₀)‖ = Real.sqrt (‖F (x k₀)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * (f x₀ - fLow) / ((T : ℝ) * η)) := Real.sqrt_le_sqrt hsq
  · refine (le_max_right _ _).trans' ?_
    rw [le_div_iff₀ (mul_pos (mul_pos hTpos hη) hM)]
    have h3 := (le_div_iff₀ (mul_pos hTpos hη)).mp hlin
    linarith

end ClippedGD

section ClippedSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Clipped SGD under `(L₀, L₁)`-smoothness (`8.12`, `[zhang2020clip]`).**
On an arbitrary complete real Hilbert space `E`, consider
`x_{k+1} = x_k - η • normClip M (F x_k + ξ_k)`
for an `(L₀, L₁)`-smooth objective `f` bounded below by `fLow`, with adapted zero-mean noise
`μ[ξ_k | ℱ_k] = 0` satisfying `‖ξ_k‖ ≤ σ` a.s., clipping level `M ≥ 4 σ`, and step size satisfying
`η M L₁ ≤ 1/12` and `η L₀ ≤ 1/24`.
Combining the zero-bias small-gradient regime (`‖F x_k‖ ≤ M / 2`) and the pointwise-aligned
large-gradient regime (`‖F x_k‖ > M / 2`) gives:
`E[(∑_{k<T} min (‖F x_k‖²) (M ‖F x_k‖)) / T] ≤ 6 (f x₀ - fLow) / (T η) + 6 (L₀ + L₁ M) η σ²`.

This differs from `[zhang2020clip]` by using Hessian-free first-order `(L₀, L₁)`-smoothness and
proving the explicit zero-bias / pointwise-alignment two-regime bound on arbitrary complete real
Hilbert spaces. -/
@[main_result,
  cite zhang2020clip "Theorem 6 (Clipped SGD under (L₀,L₁)-smoothness)" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem clipped_sgd_l0l1_smooth_nonconvex_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L₀ L₁ η M σ fLow : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hs : IsL0L1Smooth f F L₀ L₁)
    (hLow : ∀ z, fLow ≤ f z)
    (hη : 0 < η) (_hσ : 0 ≤ σ) (hM : 0 < M) (hMσ : 4 * σ ≤ M)
    (hηML1 : η * M * L₁ ≤ 1 / 12)
    (hηL0 : η * L₀ ≤ 1 / 24)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ σ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hT : 0 < T) :
    let x : ℕ → Ω → E := Nat.rec (fun _ ↦ x₀)
      (fun k xk ω ↦ xk ω - η • normClip M (F (xk ω) + ξ k ω))
    (∫ ω, (∑ k ∈ range T, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) / (T : ℝ) ∂μ) ≤
      6 * (f x₀ - fLow) / ((T : ℝ) * η) + 6 * (L₀ + L₁ * M) * η * σ ^ 2 := by
  have hηL : η * (L₀ + L₁ * M) ≤ 1 / 8 := by nlinarith [hηML1, hηL0]
  let x : ℕ → Ω → E := Nat.rec (fun _ ↦ x₀)
    (fun k xk ω ↦ xk ω - η • normClip M (F (xk ω) + ξ k ω))
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let K : ℝ := L₀ + L₁ * ‖F z‖ + 1
    have hK_pos : 0 < K := by dsimp [K]; linarith [hs.hL₀, mul_nonneg hs.hL₁ (norm_nonneg (F z))]
    let δ₁ : ℝ := ε / K
    let δ : ℝ := if L₁ = 0 then δ₁ else min δ₁ (1 / L₁)
    have hδ_pos : 0 < δ := by
      dsimp [δ, δ₁]
      split_ifs with h0
      · positivity
      · exact lt_min (by positivity) (one_div_pos.mpr (lt_of_le_of_ne hs.hL₁ (Ne.symm h0)))
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hrad : L₁ * ‖y - z‖ ≤ 1 := by
      by_cases h0 : L₁ = 0
      · simp [h0]
      · have hL1p : 0 < L₁ := lt_of_le_of_ne hs.hL₁ (Ne.symm h0)
        have hle : ‖y - z‖ ≤ 1 / L₁ := hy.le.trans (by simp [δ, h0])
        exact (mul_le_mul_of_nonneg_left hle hL1p.le).trans_eq (mul_one_div_cancel hL1p.ne')
    have hlip := hs.grad_lip z y hrad
    have hy1 : ‖y - z‖ < δ₁ := hy.trans_le (by dsimp [δ]; split_ifs <;> simp)
    calc ‖F y - F z‖ ≤ (L₀ + L₁ * ‖F z‖) * ‖y - z‖ := hlip
      _ ≤ K * ‖y - z‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
      _ < K * δ₁ := mul_lt_mul_of_pos_left hy1 hK_pos
      _ = ε := by dsimp [δ₁]; field_simp [hK_pos.ne']
  have hadapt : StronglyAdapted ℱ x := fun k ↦ by
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hg_m : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (x k ω) + ξ k ω) :=
        (hF_cont.comp_stronglyMeasurable (ih.mono (ℱ.mono (Nat.le_succ k)))).add (hξ_m k)
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).sub
        (((continuous_normClip hM).comp_stronglyMeasurable hg_m).const_smul η)
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hs.hasFDerivAt z).continuousAt
  have hstep_norm (k : ℕ) (ω : Ω) : ‖x (k + 1) ω - x k ω‖ ≤ η * M := by
    change ‖x k ω - η • normClip M (F (x k ω) + ξ k ω) - x k ω‖ ≤ η * M
    rw [show x k ω - η • normClip M (F (x k ω) + ξ k ω) - x k ω =
      -(η • normClip M (F (x k ω) + ξ k ω)) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (norm_normClip_le hM.le _) hη.le
  have hF_grow (k : ℕ) : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ ω, ‖F (x k ω)‖ ≤ CF := by
    induction k with
    | zero => exact ⟨‖F x₀‖, norm_nonneg _, fun _ ↦ le_rfl⟩
    | succ k ih =>
      obtain ⟨CF, hCF_nn, hCF⟩ := ih
      refine ⟨CF + (L₀ + L₁ * CF) * (η * M),
        add_nonneg hCF_nn (mul_nonneg (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hCF_nn))
          (mul_nonneg hη.le hM.le)), fun ω ↦ ?_⟩
      have hrad : L₁ * ‖x (k + 1) ω - x k ω‖ ≤ 1 := by
        calc L₁ * ‖x (k + 1) ω - x k ω‖
            ≤ L₁ * (η * M) := mul_le_mul_of_nonneg_left (hstep_norm k ω) hs.hL₁
          _ = η * M * L₁ := by ring
          _ ≤ 1 := by linarith
      have hlip := hs.grad_lip (x k ω) (x (k + 1) ω) hrad
      have htri : ‖F (x (k + 1) ω)‖ ≤ ‖F (x k ω)‖ + ‖F (x (k + 1) ω) - F (x k ω)‖ := by
        simpa using norm_add_le (F (x k ω)) (F (x (k + 1) ω) - F (x k ω))
      have h1 : (L₀ + L₁ * ‖F (x k ω)‖) * ‖x (k + 1) ω - x k ω‖ ≤
          (L₀ + L₁ * CF) * (η * M) :=
        mul_le_mul (by nlinarith [hs.hL₁, hCF ω]) (hstep_norm k ω) (norm_nonneg _)
          (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hCF_nn))
      linarith [hCF ω]
  have hf_int (k : ℕ) : Integrable (fun ω ↦ f (x k ω)) μ := by
    induction k with
    | zero => exact integrable_const (f x₀)
    | succ k ih =>
      obtain ⟨CF, hCF_nn, hCF⟩ := hF_grow k
      let B : ℝ := CF * (η * M) + ((L₀ + L₁ * CF) / 2) * (η * M) ^ 2
      have hup (ω : Ω) : f (x (k + 1) ω) ≤ f (x k ω) + B := by
        have hrad : L₁ * ‖x (k + 1) ω - x k ω‖ ≤ 1 := by
          calc L₁ * ‖x (k + 1) ω - x k ω‖
              ≤ L₁ * (η * M) := mul_le_mul_of_nonneg_left (hstep_norm k ω) hs.hL₁
            _ = η * M * L₁ := by ring
            _ ≤ 1 := by linarith
        have hd := l0l1_descent_lemma hs hrad
        have hcs := real_inner_le_norm (F (x k ω)) (x (k + 1) ω - x k ω)
        have h1 : ‖F (x k ω)‖ * ‖x (k + 1) ω - x k ω‖ ≤ CF * (η * M) :=
          mul_le_mul (hCF ω) (hstep_norm k ω) (norm_nonneg _) hCF_nn
        have h2 : ((L₀ + L₁ * ‖F (x k ω)‖) / 2) * ‖x (k + 1) ω - x k ω‖ ^ 2 ≤
            ((L₀ + L₁ * CF) / 2) * (η * M) ^ 2 :=
          mul_le_mul (by nlinarith [hs.hL₁, hCF ω])
            (pow_le_pow_left₀ (norm_nonneg _) (hstep_norm k ω) 2) (sq_nonneg _)
            (div_nonneg (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hCF_nn)) (by norm_num))
        dsimp [B]; linarith
      have hdom : Integrable (fun ω ↦ (f (x k ω) + B) + 2 * |fLow|) μ :=
        (ih.add (integrable_const B)).add (integrable_const (2 * |fLow|))
      refine hdom.mono'
        (hf_cont.comp_stronglyMeasurable ((hadapt (k + 1)).mono (ℱ.le _))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have hlo := hLow (x (k + 1) ω)
          have hhi := hup ω
          have hB_nn : 0 ≤ B := by
            dsimp [B]
            exact add_nonneg (mul_nonneg hCF_nn (mul_nonneg hη.le hM.le))
              (mul_nonneg (div_nonneg (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hCF_nn))
                (by norm_num)) (sq_nonneg _))
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hLow (x k ω), neg_abs_le fLow, hlo, hB_nn],
            by linarith [hhi, abs_nonneg fLow]⟩)
  have hmin_int (k : ℕ) : Integrable (fun ω ↦ min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) μ := by
    obtain ⟨CF, _, hCF⟩ := hF_grow k
    have hFm : Measurable (fun ω ↦ ‖F (x k ω)‖) :=
      (hF_cont.comp_stronglyMeasurable ((hadapt k).mono (ℱ.le _))).norm.measurable
    have hm : Measurable (fun ω ↦ min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) :=
      (hFm.pow_const 2).min (hFm.const_mul M)
    exact Integrable.of_bound hm.aestronglyMeasurable (CF ^ 2)
      (ae_of_all _ fun ω ↦ by
        have hnn : 0 ≤ min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) :=
          le_min (sq_nonneg _) (mul_nonneg hM.le (norm_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        exact (min_le_left _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hCF ω) 2))
  have hstep_int (k : ℕ) :
      ∫ ω, f (x (k + 1) ω) ∂μ + (η / 6) * ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ ≤
        ∫ ω, f (x k ω) ∂μ + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
    let S : Set Ω := {ω | ‖F (x k ω)‖ ≤ M / 2}
    have hSm : MeasurableSet[ℱ k] S :=
      measurableSet_le ((hF_cont.comp_stronglyMeasurable (hadapt k)).norm.measurable)
        measurable_const
    have hSm' : MeasurableSet S := ℱ.le k S hSm
    let linNoise : Ω → ℝ := fun ω ↦ S.indicator (fun ω ↦ -η * ⟪F (x k ω), ξ k ω⟫_ℝ) ω
    have hξ_L2 : MemLp (ξ k) 2 μ :=
      MemLp.of_bound ((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable σ (hξ_bd k)
    obtain ⟨CF, hCF_nn, hCF⟩ := hF_grow k
    have hlin_int : Integrable linNoise μ := by
      have hFm := hF_cont.comp_stronglyMeasurable ((hadapt k).mono (ℱ.le _))
      have hin_int : Integrable (fun ω ↦ -η * ⟪F (x k ω), ξ k ω⟫_ℝ) μ :=
        Integrable.of_bound
          (((hFm.inner ((hξ_m k).mono (ℱ.le _))).const_mul (-η))).aestronglyMeasurable
          (η * CF * σ) ((hξ_bd k).mono fun ω hω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hη]
            have hcs := abs_real_inner_le_norm (F (x k ω)) (ξ k ω)
            have h1 := mul_le_mul (hCF ω) hω (norm_nonneg _) hCF_nn
            nlinarith [hη])
      exact hin_int.indicator hSm'
    have hlin_zero : ∫ ω, linNoise ω ∂μ = 0 := by
      have hFm := hF_cont.comp_stronglyMeasurable (hadapt k)
      have hIF : StronglyMeasurable[ℱ k] (fun ω ↦ S.indicator (F ∘ x k) ω) :=
        hFm.indicator hSm
      have hrew : linNoise = fun ω ↦ -η * ⟪S.indicator (F ∘ x k) ω, ξ k ω⟫_ℝ := by
        ext ω; dsimp [linNoise]; by_cases h : ω ∈ S <;> simp [h]
      have hint_in : Integrable (fun ω ↦ ⟪S.indicator (F ∘ x k) ω, ξ k ω⟫_ℝ) μ :=
        Integrable.of_bound
          (((hIF.mono (ℱ.le k)).inner ((hξ_m k).mono (ℱ.le _))).aestronglyMeasurable)
          (CF * σ) ((hξ_bd k).mono fun ω hω ↦ by
            rw [Real.norm_eq_abs]
            have hcs := abs_real_inner_le_norm (S.indicator (F ∘ x k) ω) (ξ k ω)
            have h1 : ‖S.indicator (F ∘ x k) ω‖ ≤ CF := by
              by_cases h : ω ∈ S
              · simp only [Set.indicator_of_mem h, Function.comp_apply]; exact hCF ω
              · simp only [Set.indicator_of_notMem h, norm_zero]; exact hCF_nn
            exact hcs.trans (mul_le_mul h1 hω (norm_nonneg _) hCF_nn))
      have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hIF
        hint_in (hξ_L2.integrable one_le_two)
      rw [hrew, integral_const_mul, ← integral_condExp (ℱ.le k)]
      have hce0 : μ[fun ω ↦ ⟪S.indicator (F ∘ x k) ω, ξ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
        filter_upwards [hpull, hξ_zero k] with ω h1 h2
        change μ[fun ω ↦ ⟪S.indicator (F ∘ x k) ω, ξ k ω⟫_ℝ | ℱ k] ω = _ at h1
        change μ[ξ k | ℱ k] ω = 0 at h2
        rw [h1, h2, map_zero]; rfl
      rw [integral_eq_zero_of_ae hce0, mul_zero]
    have hpt : ∀ᵐ ω ∂μ,
        f (x (k + 1) ω) + (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ≤
          f (x k ω) + linNoise ω + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
      filter_upwards [hξ_bd k] with ω hω
      have hdiff : x (k + 1) ω - x k ω = -(η • normClip M (F (x k ω) + ξ k ω)) := by
        change x k ω - η • normClip M (F (x k ω) + ξ k ω) - x k ω = _; abel
      have hrad : L₁ * ‖x (k + 1) ω - x k ω‖ ≤ 1 := by
        calc L₁ * ‖x (k + 1) ω - x k ω‖
            ≤ L₁ * (η * M) := mul_le_mul_of_nonneg_left (hstep_norm k ω) hs.hL₁
          _ = η * M * L₁ := by ring
          _ ≤ 1 := by linarith
      have hd := l0l1_descent_lemma hs hrad
      rw [hdiff, inner_neg_right, inner_smul_right,
        norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hd
      by_cases hS : ω ∈ S
      · have hF_le : ‖F (x k ω)‖ ≤ M / 2 := hS
        have hg_le : ‖F (x k ω) + ξ k ω‖ ≤ M := by
          calc ‖F (x k ω) + ξ k ω‖ ≤ ‖F (x k ω)‖ + ‖ξ k ω‖ := norm_add_le _ _
            _ ≤ M / 2 + σ := add_le_add hF_le hω
            _ ≤ M := by linarith
        have hclip : normClip M (F (x k ω) + ξ k ω) = F (x k ω) + ξ k ω := by
          simp [normClip, hg_le]
        rw [hclip, inner_add_right, real_inner_self_eq_norm_sq] at hd
        have hsq : ‖F (x k ω) + ξ k ω‖ ^ 2 ≤ 2 * ‖F (x k ω)‖ ^ 2 + 2 * ‖ξ k ω‖ ^ 2 := by
          have h1 := norm_add_le (F (x k ω)) (ξ k ω)
          nlinarith [norm_nonneg (F (x k ω) + ξ k ω), norm_nonneg (F (x k ω)),
            norm_nonneg (ξ k ω), sq_nonneg (‖F (x k ω)‖ - ‖ξ k ω‖)]
        have hcoeff_le : L₀ + L₁ * ‖F (x k ω)‖ ≤ L₀ + L₁ * M := by nlinarith [hs.hL₁, hF_le, hM]
        have hquad_le : ((L₀ + L₁ * ‖F (x k ω)‖) / 2) * (η ^ 2 * ‖F (x k ω) + ξ k ω‖ ^ 2) ≤
            (L₀ + L₁ * M) * η ^ 2 * ‖F (x k ω)‖ ^ 2 + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
          have hξsq : ‖ξ k ω‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
          have hcM_nn : 0 ≤ ((L₀ + L₁ * M) / 2) * η ^ 2 :=
            mul_nonneg (div_nonneg (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hM.le)) (by norm_num))
              (sq_nonneg η)
          calc ((L₀ + L₁ * ‖F (x k ω)‖) / 2) * (η ^ 2 * ‖F (x k ω) + ξ k ω‖ ^ 2)
              = (((L₀ + L₁ * ‖F (x k ω)‖) / 2) * η ^ 2) * ‖F (x k ω) + ξ k ω‖ ^ 2 := by ring
            _ ≤ (((L₀ + L₁ * M) / 2) * η ^ 2) * ‖F (x k ω) + ξ k ω‖ ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg η)) (sq_nonneg _)
            _ ≤ (((L₀ + L₁ * M) / 2) * η ^ 2) * (2 * ‖F (x k ω)‖ ^ 2 + 2 * ‖ξ k ω‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq hcM_nn
            _ ≤ (((L₀ + L₁ * M) / 2) * η ^ 2) * (2 * ‖F (x k ω)‖ ^ 2 + 2 * σ ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) hcM_nn
            _ = (L₀ + L₁ * M) * η ^ 2 * ‖F (x k ω)‖ ^ 2 + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
                ring
        have hη_abs : (L₀ + L₁ * M) * η ^ 2 * ‖F (x k ω)‖ ^ 2 ≤ (5 / 6) * η * ‖F (x k ω)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by
              calc (L₀ + L₁ * M) * η ^ 2 = (η * (L₀ + L₁ * M)) * η := by ring
                _ ≤ (1 / 8) * η := mul_le_mul_of_nonneg_right hηL hη.le
                _ ≤ (5 / 6) * η := by linarith)
            (sq_nonneg _)
        have hlin_eq : linNoise ω = -η * ⟪F (x k ω), ξ k ω⟫_ℝ := by simp [linNoise, hS]
        have hmin_l : (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ≤
            (η / 6) * ‖F (x k ω)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        linarith [hd, hquad_le, hη_abs, hlin_eq, hmin_l]
      · have hF_gt : M / 2 < ‖F (x k ω)‖ := not_le.mp hS
        have hFx_pos : 0 < ‖F (x k ω)‖ := by linarith
        have hσ_lt : σ ≤ ‖F (x k ω)‖ / 2 := by linarith
        have halign : (1 / 3 : ℝ) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ≤
            ⟪F (x k ω), normClip M (F (x k ω) + ξ k ω)⟫_ℝ := by
          let g := F (x k ω) + ξ k ω
          have hgin : (1 / 2 : ℝ) * ‖F (x k ω)‖ ^ 2 ≤ ⟪F (x k ω), g⟫_ℝ := by
            dsimp [g]; rw [inner_add_right, real_inner_self_eq_norm_sq]
            have hcs := abs_real_inner_le_norm (F (x k ω)) (ξ k ω)
            have hneg : -⟪F (x k ω), ξ k ω⟫_ℝ ≤ ‖F (x k ω)‖ * ‖ξ k ω‖ :=
              (neg_le_abs _).trans hcs
            have h1 := mul_le_mul_of_nonneg_left (hω.trans hσ_lt) (norm_nonneg (F (x k ω)))
            linarith
          have hg_le : ‖g‖ ≤ (3 / 2 : ℝ) * ‖F (x k ω)‖ := by
            have := norm_add_le (F (x k ω)) (ξ k ω)
            linarith
          change (1 / 3 : ℝ) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ≤
            ⟪F (x k ω), normClip M g⟫_ℝ
          rw [normClip]
          split_ifs with hcl
          · have hm1 := mul_le_mul_of_nonneg_left
              (min_le_left (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have h13 : (1 / 3 : ℝ) * ‖F (x k ω)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F (x k ω)‖ ^ 2 := by
              nlinarith [sq_nonneg ‖F (x k ω)‖]
            exact (hm1.trans h13).trans hgin
          · have hg_pos : 0 < ‖g‖ := lt_of_le_of_lt hM.le (not_le.mp hcl)
            rw [inner_smul_right]
            have hratio : (2 / 3 : ℝ) * M / ‖F (x k ω)‖ ≤ M / ‖g‖ := by
              rw [div_le_div_iff₀ hFx_pos hg_pos]; nlinarith [hg_le, hM]
            have h1 := mul_le_mul hratio hgin (by positivity) (by positivity)
            have hsimp : (2 / 3 : ℝ) * M / ‖F (x k ω)‖ * ((1 / 2 : ℝ) * ‖F (x k ω)‖ ^ 2) =
                (1 / 3 : ℝ) * (M * ‖F (x k ω)‖) := by field_simp [hFx_pos.ne']
            rw [hsimp] at h1
            exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans h1
        have hquad_le :
            ((L₀ + L₁ * ‖F (x k ω)‖) / 2) * (η ^ 2 * ‖normClip M (F (x k ω) + ξ k ω)‖ ^ 2) ≤
            (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) := by
          have hc_sq : ‖normClip M (F (x k ω) + ξ k ω)‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_normClip_le hM.le _) 2
          have hcoef_nn : 0 ≤ ((L₀ + L₁ * ‖F (x k ω)‖) / 2) * η ^ 2 :=
            mul_nonneg (div_nonneg (add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hFx_pos.le))
              (by norm_num)) (sq_nonneg η)
          have h1 : ((L₀ + L₁ * ‖F (x k ω)‖) / 2) *
                (η ^ 2 * ‖normClip M (F (x k ω) + ξ k ω)‖ ^ 2) ≤
              (((L₀ + L₁ * ‖F (x k ω)‖) / 2) * η ^ 2) * M ^ 2 := by
            rw [show ((L₀ + L₁ * ‖F (x k ω)‖) / 2) *
              (η ^ 2 * ‖normClip M (F (x k ω) + ξ k ω)‖ ^ 2) =
              (((L₀ + L₁ * ‖F (x k ω)‖) / 2) * η ^ 2) *
              ‖normClip M (F (x k ω) + ξ k ω)‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_left hc_sq hcoef_nn
          have hmin_ge : (M / 2) * ‖F (x k ω)‖ ≤ min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) := by
            refine le_min ?_ ?_ <;> nlinarith [hF_gt, hM, hFx_pos]
          have h2 : (L₀ + L₁ * ‖F (x k ω)‖) * η * M ≤ (1 / 6 : ℝ) * ‖F (x k ω)‖ := by
            have ha : L₀ * η * M ≤ L₀ * η * (2 * ‖F (x k ω)‖) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs.hL₀ hη.le)
            have hL0_t : L₀ * η * M ≤ (1 / 12 : ℝ) * ‖F (x k ω)‖ := by
              have hb : (2 * (η * L₀)) * ‖F (x k ω)‖ ≤ (1 / 12 : ℝ) * ‖F (x k ω)‖ :=
                mul_le_mul_of_nonneg_right (by linarith) hFx_pos.le
              linarith
            have hL1_t : L₁ * ‖F (x k ω)‖ * η * M ≤ (1 / 12 : ℝ) * ‖F (x k ω)‖ := by
              have : L₁ * ‖F (x k ω)‖ * η * M = (η * M * L₁) * ‖F (x k ω)‖ := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hηML1 hFx_pos.le
            linarith
          have h3 : (((L₀ + L₁ * ‖F (x k ω)‖) / 2) * η ^ 2) * M ^ 2 ≤
              (η / 12) * (M * ‖F (x k ω)‖) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * M / 2)
            linarith
          have h4 : (η / 12) * (M * ‖F (x k ω)‖) ≤
              (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) := by
            have hm := mul_le_mul_of_nonneg_left hmin_ge (by positivity : 0 ≤ η / 6)
            linarith
          exact (h1.trans h3).trans h4
        have hlin_eq : linNoise ω = 0 := by simp [linNoise, hS]
        have hnn : 0 ≤ (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
          have : 0 ≤ L₀ + L₁ * M := add_nonneg hs.hL₀ (mul_nonneg hs.hL₁ hM.le)
          positivity
        have hη_al : (η / 3) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ≤
            η * ⟪F (x k ω), normClip M (F (x k ω) + ξ k ω)⟫_ℝ := by
          have := mul_le_mul_of_nonneg_left halign hη.le
          linarith
        linarith [hd, hη_al, hquad_le, hlin_eq, hnn]
    have hint_lhs : Integrable (fun ω ↦
        f (x (k + 1) ω) + (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) μ :=
      (hf_int (k + 1)).add ((hmin_int k).const_mul (η / 6))
    have hint_rhs : Integrable (fun ω ↦
        f (x k ω) + linNoise ω + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2) μ :=
      ((hf_int k).add hlin_int).add (integrable_const _)
    have hm := integral_mono_ae hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ ω, (f (x (k + 1) ω) + (η / 6) * min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) ∂μ =
        ∫ ω, f (x (k + 1) ω) ∂μ + (η / 6) * ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ := by
      rw [integral_add (hf_int (k + 1)) ((hmin_int k).const_mul _), integral_const_mul]
    have hrhs_eq : ∫ ω, (f (x k ω) + linNoise ω + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2) ∂μ =
        ∫ ω, f (x k ω) ∂μ + (L₀ + L₁ * M) * η ^ 2 * σ ^ 2 := by
      have h1 := integral_add ((hf_int k).add hlin_int)
        (integrable_const ((L₀ + L₁ * M) * η ^ 2 * σ ^ 2))
      have h2 := integral_add (hf_int k) hlin_int
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, hlin_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hlhs_eq, hrhs_eq] at hm
    exact hm
  have htel : ∀ n : ℕ,
      ∫ ω, f (x n ω) ∂μ + (η / 6) * ∑ k ∈ range n,
        ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ ≤
        f x₀ + (n : ℝ) * ((L₀ + L₁ * M) * η ^ 2 * σ ^ 2) := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      linarith [hstep_int n]
  have hlow_int : fLow ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa using integral_mono (integrable_const fLow) (hf_int T) (fun ω ↦ hLow (x T ω))
  have hsum_eq : (∫ ω, (∑ k ∈ range T, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) / (T : ℝ) ∂μ) =
      (∑ k ∈ range T, ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ) / (T : ℝ) := by
    rw [integral_div, integral_finsetSum _ fun k _ ↦ hmin_int k]
  change (∫ ω, (∑ k ∈ range T, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖)) / (T : ℝ) ∂μ) ≤ _
  rw [hsum_eq]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hbound : (η / 6) * ∑ k ∈ range T, ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ ≤
      (f x₀ - fLow) + (T : ℝ) * ((L₀ + L₁ * M) * η ^ 2 * σ ^ 2) := by
    linarith [htel T, hlow_int]
  rw [div_le_iff₀ hTpos]
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 6 / η)
  have hsimp_lhs : (6 / η) * ((η / 6) *
      ∑ k ∈ range T, ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ) =
      ∑ k ∈ range T, ∫ ω, min (‖F (x k ω)‖ ^ 2) (M * ‖F (x k ω)‖) ∂μ := by
    rw [← mul_assoc, show (6 / η) * (η / 6) = 1 by field_simp [hη.ne'], one_mul]
  rw [hsimp_lhs] at hmul
  refine hmul.trans_eq ?_
  field_simp [hη.ne', hTpos.ne']

/-- **Concrete separation: unclipped GD diverges on globally `(L₀, L₁)`-smooth `f(x) = x⁴`
(`8.12`, `[zhang2020clip]`).**
The function `f : ℝ → ℝ := fun x ↦ x ^ 4` has gradient `F x = 4 * x ^ 3` and Hessian
`H x = 12 * x ^ 2 ≤ 108 + 1 * |F x|` everywhere on `ℝ` (hence is globally `(216, 2)`-smooth!).
Yet for ANY fixed step size `η > 0` and any initial point with `|x₀| > (2 * η) ^ (-1 / 2)`
(i.e. `2 * η * x₀ ^ 2 > 1`), unclipped GD diverges (`∀ B, ∃ k, B < |x_k|`).

This differs from `[zhang2020clip]` by giving an explicit elementary proof for `f(x) = x⁴` on
`ℝ` covering every `η > 0` and `2 * η * x₀ ^ 2 > 1`. -/
@[main_result,
  cite zhang2020clip "Theorem 1 (Unclipped GD fails under (L₀,L₁)-smoothness)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := nonConvergence)]
theorem unclipped_gd_fails_on_l0l1_smooth :
    let f : ℝ → ℝ := fun x ↦ x ^ 4
    let F : ℝ → ℝ := fun x ↦ 4 * x ^ 3
    let H : ℝ → ℝ := fun x ↦ 12 * x ^ 2
    (∀ x : ℝ, HasDerivAt f (F x) x) ∧
    (∀ x : ℝ, HasDerivAt F (H x) x) ∧
    (∀ x : ℝ, |H x| ≤ 108 + 1 * |F x|) ∧
    (∀ (η x₀ : ℝ), 0 < η → 1 < 2 * η * x₀ ^ 2 →
      let x : ℕ → ℝ := Nat.rec x₀ (fun _ xk ↦ xk - η * F xk)
      ∀ B : ℝ, ∃ k : ℕ, B < |x k|) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun η x₀ hη hx₀ ↦ ?_⟩
  · simpa [pow_succ] using hasDerivAt_pow 4 x
  · have h := (hasDerivAt_pow 3 x).const_mul 4
    refine h.congr_deriv (by ring)
  · rw [abs_of_nonneg (by positivity : 0 ≤ 12 * x ^ 2), abs_mul, abs_of_nonneg (by norm_num),
      abs_pow]
    by_cases h : |x| ≤ 3
    · have hsq : x ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      nlinarith [pow_nonneg (abs_nonneg x) 3]
    · have hgt : 3 < |x| := not_le.mp h
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hsq]; nlinarith [sq_nonneg |x|]
  · dsimp only
    intro B
    let x : ℕ → ℝ := Nat.rec x₀ (fun _ xk ↦ xk - η * (4 * xk ^ 3))
    let c : ℝ := 4 * η * x₀ ^ 2 - 1
    have hc_gt1 : 1 < c := by dsimp [c]; linarith
    have hstep_grow : ∀ k : ℕ, c ^ k * |x₀| ≤ |x k| := by
      intro k
      induction k with
      | zero => simp [x]
      | succ k ih =>
        have hx0_le : |x₀| ≤ |x k| := by
          have : 1 ≤ c ^ k := one_le_pow₀ hc_gt1.le
          exact (le_mul_of_one_le_left (abs_nonneg x₀) this).trans ih
        have hsq_le : x₀ ^ 2 ≤ (x k) ^ 2 := by
          rw [← sq_abs x₀, ← sq_abs (x k)]
          exact pow_le_pow_left₀ (abs_nonneg _) hx0_le 2
        have hcoef : c ≤ 4 * η * (x k) ^ 2 - 1 := by dsimp [c]; nlinarith [hη, hsq_le]
        have hrew : x (k + 1) = (1 - 4 * η * (x k) ^ 2) * x k := by
          change x k - η * (4 * (x k) ^ 3) = _; ring
        rw [hrew, abs_mul, abs_of_neg (by linarith [hc_gt1, hcoef] : 1 - 4 * η * (x k) ^ 2 < 0)]
        have hneg : -(1 - 4 * η * (x k) ^ 2) = 4 * η * (x k) ^ 2 - 1 := by ring
        rw [hneg, pow_succ']
        have hmul1 : c * (c ^ k * |x₀|) ≤ c * |x k| :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        have hmul2 : c * |x k| ≤ (4 * η * (x k) ^ 2 - 1) * |x k| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        linarith
    have hx0_pos : 0 < |x₀| := by
      by_contra h0
      have : x₀ = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg _))
      simp [this] at hx₀; linarith
    have hmax_pos : 0 < max B (1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hx0_pos hmax_pos)
      (inv_lt_one_of_one_lt₀ hc_gt1)
    refine ⟨k, ?_⟩
    have hpow_pos : 0 < c ^ k := pow_pos (by linarith) k
    have hB_lt : B < c ^ k * |x₀| := by
      have h1 : (c ^ k)⁻¹ < |x₀| / max B 1 := by simpa [inv_pow] using hk
      have h1' : max B 1 < c ^ k * |x₀| := by
        rw [lt_div_iff₀ hmax_pos] at h1
        have := mul_lt_mul_of_pos_right h1 hpow_pos
        rw [mul_comm (c ^ k)⁻¹, mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at this
        linarith
      exact (le_max_left B 1).trans_lt h1'
    exact hB_lt.trans_le (hstep_grow k)

end ClippedSGD

end OptimizationDynamics.StochasticOptimization
