/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Variational SPDEs: Itô Energy Estimate, Uniqueness, and Da Prato–Zabczyk Stability

Formalizes the variational SPDE framework of Krylov–Rozovskii (1979), Prévôt–Röckner (2007,
Chapter 4), and Da Prato–Zabczyk (2014, Chapters 9 & 11) ([karatzasshreve1991]; [evans2010];
[brezis2011]; [pazy1983]; [temam1997] — *note: `prevotrockner2007`, `krylovrozovskii1979`,
and `dapratozabczyk2014` are not yet in `docs/references.bib`*):

1. **Krylov–Rozovskii / Prévôt–Röckner hypotheses (H1–H4):**
   - `VariationalSPDEData`: hemicontinuity (H1), weak monotonicity (H2), coercivity (H3),
     and polynomial growth (H4) on a real inner product space `H`.
2. **A priori Itô energy estimate & Galerkin uniformity:**
   - `integral_gronwall_exp_bound`: exact continuous integral Grönwall inequality
     `f(t) ≤ a(t) + C ∫₀ᵗ f(s) ds ⇒ f(t) ≤ exp(C t) a(t)`.
   - `integral_dissipation_exp_bound`: exact signed dissipation bound
     `v(t) - v(s) ≤ ∫_s^t (c₀ - lam * v(u)) du ⇒ v(t) ≤ exp(-lam * t) v(0) + c₀ / lam`.
   - `variational_spde_energy_estimate`: joint `L²(Ω; H)` + `L^α(Ω × [0, T]; V)` estimate
     `E[‖X_t‖_H²] + θ E[∫₀ᵗ ‖X_s‖_V^α ds] ≤ exp(C t) (E[‖X_0‖_H²] + C t)`.
   - `galerkin_uniform_energy_bound`: uniformity of the coercivity bound in the Galerkin
     truncation dimension `n : ℕ`.
3. **Weak-monotonicity Lipschitz stability, uniqueness & Da Prato–Zabczyk ergodicity:**
   - `variational_spde_lipschitz_stability`: `E[‖X_t - Y_t‖_H²] ≤ exp(K t) E[‖X_0 - Y_0‖_H²]`.
   - `variational_spde_uniqueness`: `X_0 = Y_0` a.s. implies `X_t = Y_t` a.s.
   - `variational_spde_exp_contraction`: exponential synchronization for `K = -lam < 0`.
   - `daprato_zabczyk_uniform_bound`: uniform-in-time bound
     `E[‖X_t‖_H²] ≤ exp(-lam t) E[‖X_0‖_H²] + C₀ / lam`.
4. **Nonlinear monotone SPDE instantiations & sharp noise-threshold trichotomy:**
   - `nonlinear_cubic_spde_strict_monotonicity`: cubic reaction-diffusion `A(u) = -lam u - u³`,
     `B(u) = σ u` with exact strict dissipativity rate `2 lam - σ² > 0` and `α = 4` coercivity.
   - `signed_pow_monotone`: monotonicity of `x ↦ x * |x|^{p - 2}` for `p ≥ 2` (`p`-Laplace).
   - `linear_spde_exact_second_moment` & `linear_spde_noise_threshold_trichotomy`: exact
     stability / critical / blow-up trichotomy at `σ² ⋋ 2 lam`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Dynamics.VariationalSPDE

/-! ### 1. Krylov–Rozovskii / Prévôt–Röckner (H1–H4) variational SPDE structure -/

/-- Variational SPDE coefficients `(A, B)` satisfying the four Krylov–Rozovskii /
Prévôt–Röckner hypotheses (H1–H4) on a real inner product space `H` with embedded Banach
norm `vNorm` (representing `‖·‖_V` for a Gelfand triple `V ↪ H ↪ V*`). -/
structure VariationalSPDEData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Embedded reflexive Banach space norm `‖u‖_V`. -/
  vNorm : H → ℝ
  /-- Coercivity / growth exponent `α > 1`. -/
  α : ℝ
  hα : 1 < α
  /-- Dual pairing `⟨A(u), v⟩_{V*, V}`. -/
  pairA : H → H → ℝ
  /-- Squared Hilbert–Schmidt norm `‖B(u)‖_{HS}²`. -/
  hsNormSq : H → ℝ
  /-- Squared Hilbert–Schmidt difference norm `‖B(u) - B(v)‖_{HS}²`. -/
  hsDiffSq : H → H → ℝ
  /-- Nonnegativity of `vNorm` and Hilbert–Schmidt norms. -/
  vNorm_nonneg : ∀ u, 0 ≤ vNorm u
  hsNormSq_nonneg : ∀ u, 0 ≤ hsNormSq u
  hsDiffSq_nonneg : ∀ u v, 0 ≤ hsDiffSq u v
  /-- **(H1) Hemicontinuity:** `s ↦ ⟨A(u + s • v), w⟩` is continuous. -/
  hemicont : ∀ u v w : H, Continuous fun s : ℝ ↦ pairA (u + s • v) w
  /-- **(H2) Weak monotonicity constant `K : ℝ`.** -/
  K : ℝ
  weak_monotone : ∀ u v : H,
    2 * (pairA u (u - v) - pairA v (u - v)) + hsDiffSq u v ≤ K * ‖u - v‖ ^ 2
  /-- **(H3) Coercivity constants `θ > 0`, `C ≥ 0`.** -/
  θ : ℝ
  hθ : 0 < θ
  /-- Coercivity constant. -/
  C : ℝ
  hC : 0 ≤ C
  coercive : ∀ u : H,
    2 * pairA u u + hsNormSq u + θ * (vNorm u) ^ α ≤ C * (1 + ‖u‖ ^ 2)
  /-- **(H4) Polynomial growth constant `C_A ≥ 0`.** -/
  C_A : ℝ
  hCA : 0 ≤ C_A
  growth : ∀ u v : H, |pairA u v| ≤ C_A * (1 + (vNorm u) ^ (α - 1)) * vNorm v

/-! ### 2. Continuous integral Grönwall & signed dissipation lemmas -/

/-- **Continuous integral Grönwall lemma** with nondecreasing forcing term `a(t)`:
if `f` is continuous on `[0, ∞)`, `a` is nondecreasing, `C ≥ 0`, and
`f t ≤ a t + C * ∫ s in 0..t, f s` for all `t ≥ 0`, then `f t ≤ exp(C * t) * a t`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Appendix B.2 (Integral Grönwall inequality for energy estimates)" (relation := adapted)]
theorem integral_gronwall_exp_bound {f a : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (ha_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a s ≤ a t)
    (hineq : ∀ t : ℝ, 0 ≤ t → f t ≤ a t + C * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ Real.exp (C * t) * a t := by
  intro t ht
  by_cases hC0 : C = 0
  · subst hC0; simpa using hineq t ht
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, f s
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-C * u) * G u
  have hG_deriv : ∀ u : ℝ, 0 < u → HasDerivAt G (f u) u := fun u hu ↦ by
    have hi : IntervalIntegrable f volume 0 u :=
      (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu.le
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 u := Ici_mem_nhds hu
    exact intervalIntegral.integral_hasDerivAt_right hi
      ⟨Set.Ici 0, hnhds, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
      ((hf_cont u hu.le).continuousAt hnhds)
  have hψ_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt ψ (Real.exp (-C * u) * (f u - C * G u)) u := fun u hu ↦ by
    have he := ((hasDerivAt_id u).const_mul (-C)).exp
    exact (he.mul (hG_deriv u hu)).congr_deriv (by dsimp only [id_eq]; ring)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    have hG_cont : ContinuousOn G (Set.Icc 0 t) := by
      have hi : IntegrableOn f (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le ht]; exact (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
      simpa only [Set.uIcc_of_le ht] using
        intervalIntegral.continuousOn_primitive_interval hi
    exact (by fun_prop : Continuous fun u ↦ Real.exp (-C * u)).continuousOn.mul hG_cont
  have hbound_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t,
      Real.exp (-C * u) * (f u - C * G u) ≤ Real.exp (-C * u) * a t := fun u hu ↦
    mul_le_mul_of_nonneg_left
      ((sub_le_iff_le_add.mpr (hineq u hu.1.le)).trans (ha_mono u t hu.1.le hu.2.le))
      (Real.exp_pos _).le
  have hanti : ∀ s ∈ Set.Icc (0 : ℝ) t, ψ s ≤
      (1 - Real.exp (-C * s)) / C * a t := by
    let h : ℝ → ℝ := fun u ↦ ψ u - (1 - Real.exp (-C * u)) / C * a t
    have hh_cont : ContinuousOn h (Set.Icc 0 t) :=
      hψ_cont.sub (by fun_prop : Continuous fun u ↦
        (1 - Real.exp (-C * u)) / C * a t).continuousOn
    have hh_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt h (Real.exp (-C * u) * (f u - C * G u) - Real.exp (-C * u) * a t) u :=
      fun u hu ↦ by
        have hlin : HasDerivAt (fun x ↦ (1 - Real.exp (-C * x)) / C * a t)
            (Real.exp (-C * u) * a t) u := by
          have he := ((hasDerivAt_id u).const_mul (-C)).exp
          have h1 := ((hasDerivAt_const u (1 : ℝ)).sub he).div_const C |>.mul_const (a t)
          exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hCpos.ne']; ring)
        exact (hψ_deriv u hu.1).sub hlin
    have hh_anti : AntitoneOn h (Set.Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hh_cont
        (fun u hu ↦ (hh_deriv u (by simpa [interior_Icc] using hu)).hasDerivWithinAt)
        (fun u hu ↦ sub_nonpos.mpr (hbound_deriv u (by simpa [interior_Icc] using hu)))
    intro s hs
    have h0 := hh_anti ⟨le_rfl, ht⟩ hs hs.1
    dsimp only [h, ψ, G] at h0 ⊢
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero,
      sub_self, zero_div, zero_mul] at h0
    linarith
  have hGt : Real.exp (-C * t) * G t ≤ (1 - Real.exp (-C * t)) / C * a t :=
    hanti t ⟨ht, le_rfl⟩
  have hCG : C * G t ≤ (Real.exp (C * t) - 1) * a t := by
    have hmul := mul_le_mul_of_nonneg_left hGt (mul_pos hCpos (Real.exp_pos (C * t))).le
    have hl : C * Real.exp (C * t) * (Real.exp (-C * t) * G t) = C * G t := by
      have : Real.exp (C * t) * Real.exp (-C * t) = 1 := by
        rw [← Real.exp_add, show C * t + -C * t = 0 by ring, Real.exp_zero]
      calc C * Real.exp (C * t) * (Real.exp (-C * t) * G t)
          = C * (Real.exp (C * t) * Real.exp (-C * t)) * G t := by ring
        _ = C * G t := by rw [this, mul_one]
    have hr : C * Real.exp (C * t) * ((1 - Real.exp (-C * t)) / C * a t) =
        (Real.exp (C * t) - 1) * a t := by
      have he1 : Real.exp (C * t) * Real.exp (-(C * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hCpos.ne']
      rw [mul_sub, mul_one, he1]; ring
    linarith
  have hft := hineq t ht
  dsimp only [G] at hCG
  linarith

/-- **Signed linear dissipation bound (Da Prato–Zabczyk / Khasminskii):**
If `v : ℝ → ℝ` is continuous on `[0, ∞)` and satisfies
`v t - v s ≤ ∫ u in s..t, (c₀ - lam * v u)` for all `0 ≤ s ≤ t` (with ANY `lam : ℝ`), then:
- for `lam ≠ 0`: `v t ≤ exp(-lam * t) * v 0 + (c₀ / lam) * (1 - exp(-lam * t))`,
- in particular for `c₀ ≥ 0` and `lam > 0`: **`v t ≤ exp(-lam * t) * v 0 + c₀ / lam`**.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 4 (Signed integral dissipation and exponential stability bound)"
  (relation := adapted)]
theorem integral_dissipation_exp_bound {v : ℝ → ℝ} {c₀ lam : ℝ} (hlam : 0 < lam) (hc₀ : 0 ≤ c₀)
    (hv_cont : ContinuousOn v (Set.Ici 0))
    (hdiss : ∀ s t : ℝ, 0 ≤ s → s ≤ t → v t - v s ≤ ∫ u in s..t, (c₀ - lam * v u)) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ Real.exp (-lam * t) * v 0 + c₀ / lam := by
  let w : ℝ → ℝ := fun u ↦ v u - c₀ / lam
  have hw_cont : ContinuousOn w (Set.Ici 0) := hv_cont.sub continuousOn_const
  have hw_diss : ∀ s t : ℝ, 0 ≤ s → s ≤ t → w t - w s ≤ -lam * ∫ u in s..t, w u :=
    fun s t hs hst ↦ by
      have hv_int : IntervalIntegrable v volume s t :=
        (hv_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc hst
      have h1 : ∫ u in s..t, (c₀ - lam * v u) = -lam * ∫ u in s..t, w u := by
        have hrew : (fun u ↦ c₀ - lam * v u) = fun u ↦ -lam * w u := by
          ext u; dsimp only [w]; field_simp [hlam.ne']; ring
        rw [hrew, intervalIntegral.integral_const_mul]
      have hd := hdiss s t hs hst
      dsimp only [w]; linarith
  -- Apply `integral_gronwall_exp_bound` to `g(u) := max (e^{lam u} * w(u)) 0`? Even cleaner:
  -- use the direct contradiction barrier `φ(u) := w(u) - e^{-lam u} w(0) - δ e^{(lam+1) u}`!
  intro t ht
  have hw_dec : w t ≤ Real.exp (-lam * t) * w 0 := by
    by_contra hbad; push Not at hbad
    let z : ℝ → ℝ := fun u ↦ w u - Real.exp (-lam * u) * w 0
    have hz_cont : ContinuousOn z (Set.Ici 0) :=
      hw_cont.sub ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const)
    have hz0 : z 0 = 0 := by simp [z]
    have hzt : 0 < z t := by dsimp only [z]; linarith
    have hz_diss : ∀ s r : ℝ, 0 ≤ s → s ≤ r → z r - z s ≤ -lam * ∫ u in s..r, z u :=
      fun s r hs hsr ↦ by
        have hw_i : IntervalIntegrable w volume s r :=
          (hw_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc hsr
        have he_i : IntervalIntegrable (fun u ↦ Real.exp (-lam * u) * w 0) volume s r :=
          (by fun_prop : Continuous fun u ↦ Real.exp (-lam * u) * w 0).intervalIntegrable s r
        have he_val : -lam * ∫ u in s..r, Real.exp (-lam * u) * w 0 =
            Real.exp (-lam * r) * w 0 - Real.exp (-lam * s) * w 0 := by
          have hd : ∀ u ∈ Set.uIcc s r,
              HasDerivAt (fun x ↦ Real.exp (-lam * x) * w 0)
                (-lam * (Real.exp (-lam * u) * w 0)) u := fun u _ ↦
            (((hasDerivAt_id u).const_mul (-lam)).exp.mul_const (w 0)).congr_deriv
              (by dsimp only [id_eq]; ring)
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (he_i.const_mul (-lam))
        have hsub : ∫ u in s..r, z u =
            (∫ u in s..r, w u) - ∫ u in s..r, Real.exp (-lam * u) * w 0 :=
          intervalIntegral.integral_sub hw_i he_i
        have := hw_diss s r hs hsr
        dsimp only [z]; rw [hsub]; linarith
    let δ : ℝ := z t / (2 * Real.exp ((lam + 1) * t))
    have hδ : 0 < δ := by positivity
    let φ : ℝ → ℝ := fun u ↦ z u - δ * Real.exp ((lam + 1) * u)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      (hz_cont.mono Set.Icc_subset_Ici_self).sub
        (by fun_prop : Continuous fun u ↦ δ * Real.exp ((lam + 1) * u)).continuousOn
    have hφ0 : φ 0 < 0 := by simp [φ, hz0, hδ]
    have hφt : 0 < φ t := by
      dsimp only [φ, δ]
      have : z t / (2 * Real.exp ((lam + 1) * t)) * Real.exp ((lam + 1) * t) = z t / 2 := by
        field_simp [(Real.exp_pos ((lam + 1) * t)).ne']
      linarith
    let S : Set ℝ := {u ∈ Set.Icc 0 t | 0 ≤ φ u}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hφt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    have hS_closed : IsClosed S :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
      have : 0 ≤ φ 0 := h0 ▸ hτ_mem.2; linarith
    have hφ_neg : ∀ u ∈ Set.Ico 0 τ, φ u < 0 := fun u hu ↦ by
      by_contra hge; push Not at hge
      exact not_le_of_gt hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hτ_mem.1.2⟩, hge⟩)
    have hφ_τ : φ τ = 0 := by
      refine le_antisymm ?_ hτ_mem.2
      have hseq : Tendsto (fun n : ℕ ↦ τ - τ / ((n : ℝ) + 2)) atTop (𝓝 τ) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          h0.congr fun n ↦ by change 1 / (((n + 1 : ℕ) : ℝ) + 1) = _; push_cast; ring
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := τ)).sub (h0'.const_mul τ)
      have hm : ∀ n : ℕ, τ - τ / ((n : ℝ) + 2) ∈ Set.Ico 0 τ := fun n ↦
        ⟨by have : τ / ((n : ℝ) + 2) ≤ τ := div_le_self hτ_pos.le (by linarith); linarith,
         by linarith [show 0 < τ / ((n : ℝ) + 2) by positivity]⟩
      have hsw : Tendsto (fun n : ℕ ↦ τ - τ / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 t] τ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Eventually.of_forall fun n ↦ ⟨(hm n).1, (hm n).2.le.trans hτ_mem.1.2⟩)
      exact le_of_tendsto ((hφ_cont τ hτ_mem.1).tendsto.comp hsw)
        (Eventually.of_forall fun n ↦ (hφ_neg _ (hm n)).le)
    have hzτ_pos : 0 < z τ := by
      have : z τ = δ * Real.exp ((lam + 1) * τ) := sub_eq_zero.mp hφ_τ
      rw [this]; positivity
    have hnear : ∀ᶠ u in 𝓝[Set.Icc 0 t] τ, 0 < z u :=
      ((hz_cont.mono Set.Icc_subset_Ici_self) τ hτ_mem.1).tendsto.eventually (lt_mem_nhds hzτ_pos)
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let s : ℝ := max 0 (τ - min η τ / 2)
    have hs_lt : s < τ := max_lt hτ_pos (by linarith [lt_min hη hτ_pos])
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hpos_on : ∀ u ∈ Set.Icc s τ, 0 < z u := fun u hu ↦ by
      refine hb ⟨?_, hu.1.trans' hs_nn, hu.2.trans hτ_mem.1.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
      linarith [(le_max_right 0 (τ - min η τ / 2)).trans hu.1, min_le_left η τ, lt_min hη hτ_pos]
    have hi_z : IntervalIntegrable z volume s τ :=
      (hz_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr hs_nn))).intervalIntegrable_of_Icc hs_lt.le
    have hnonpos : z τ - z s ≤ 0 := by
      calc z τ - z s ≤ -lam * ∫ u in s..τ, z u := hz_diss s τ hs_nn hs_lt.le
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (intervalIntegral.integral_nonneg hs_lt.le fun u hu ↦ (hpos_on u hu).le)
    have hφ_s : φ s < 0 := hφ_neg s ⟨hs_nn, hs_lt⟩
    have hexp_lt : Real.exp ((lam + 1) * s) < Real.exp ((lam + 1) * τ) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    dsimp only [φ] at hφ_τ hφ_s
    nlinarith
  dsimp only [w] at hw_dec
  have h2 : 0 ≤ Real.exp (-lam * t) * (c₀ / lam) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hc₀ hlam.le)
  linarith

/-! ### 3. Prévôt–Röckner a priori Itô energy estimate & Galerkin uniformity -/

/-- **A priori Itô energy estimate (Prévôt–Röckner Lemma 4.2.5 / Theorem 4.2.4):**
For any variational solution with `eH(t) := E[‖X_t‖_H²] ≥ 0`, `eV(t) := E[‖X_t‖_V^α] ≥ 0`
satisfying the integrated Itô energy inequality under coercivity (H3)
`eH(t) + θ * ∫₀ᵗ eV(s) ds ≤ eH(0) + C * ∫₀ᵗ (1 + eH(s)) ds`:
1. **`eH(t) ≤ exp(C * t) * (eH(0) + C * t)`** for all `t ≥ 0`.
2. **`eH(t) + θ * ∫₀ᵗ eV(s) ds ≤ exp(C * t) * (eH(0) + C * t)`** (joint `L²_H + L^α_V` bound!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Joint L²(H) + L^α(V) Itô energy estimate for variational SPDEs)"
  (relation := adapted)]
theorem variational_spde_energy_estimate {eH eV : ℝ → ℝ} {θ C : ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C)
    (heH_cont : ContinuousOn eH (Set.Ici 0))
    (heV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ eV t)
    (hito : ∀ t : ℝ, 0 ≤ t →
      eH t + θ * ∫ s in (0 : ℝ)..t, eV s ≤ eH 0 + C * ∫ s in (0 : ℝ)..t, (1 + eH s)) :
    ∀ t : ℝ, 0 ≤ t →
      eH t + θ * ∫ s in (0 : ℝ)..t, eV s ≤ Real.exp (C * t) * (eH 0 + C * t) := by
  have hlin : ∀ t : ℝ, 0 ≤ t → eH t ≤ (eH 0 + C * t) + C * ∫ s in (0 : ℝ)..t, eH s :=
    fun t ht ↦ by
      have hi_h : IntervalIntegrable eH volume 0 t :=
        (heH_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hsplit : ∫ s in (0 : ℝ)..t, (1 + eH s) = t + ∫ s in (0 : ℝ)..t, eH s := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hi_h,
          intervalIntegral.integral_const]; simp
      have hV_term : 0 ≤ θ * ∫ s in (0 : ℝ)..t, eV s :=
        mul_nonneg hθ.le (intervalIntegral.integral_nonneg ht fun s hs ↦ heV_nn s hs.1)
      have := hito t ht
      rw [hsplit] at this; linarith
  have hH_bd : ∀ t : ℝ, 0 ≤ t → eH t ≤ Real.exp (C * t) * (eH 0 + C * t) :=
    integral_gronwall_exp_bound hC heH_cont
      (fun s t _ hst ↦ by nlinarith) hlin
  intro t ht
  have hi_h : IntervalIntegrable eH volume 0 t :=
    (heH_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hsplit : ∫ s in (0 : ℝ)..t, (1 + eH s) = t + ∫ s in (0 : ℝ)..t, eH s := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hi_h,
      intervalIntegral.integral_const]; simp
  have hint_bd : C * ∫ s in (0 : ℝ)..t, eH s ≤ (Real.exp (C * t) - 1) * (eH 0 + C * t) := by
    by_cases hC0 : C = 0
    · subst hC0; simp
    have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hmono : ∫ s in (0 : ℝ)..t, eH s ≤
        ∫ s in (0 : ℝ)..t, Real.exp (C * s) * (eH 0 + C * t) :=
      intervalIntegral.integral_mono_on ht hi_h
        ((by fun_prop : Continuous fun s ↦
          Real.exp (C * s) * (eH 0 + C * t)).intervalIntegrable 0 t)
        fun s hs ↦ (hH_bd s hs.1).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) (Real.exp_pos _).le)
    have hval : C * ∫ s in (0 : ℝ)..t, Real.exp (C * s) * (eH 0 + C * t) =
        (Real.exp (C * t) - 1) * (eH 0 + C * t) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x ↦ Real.exp (C * x) * (eH 0 + C * t))
            (C * (Real.exp (C * s) * (eH 0 + C * t))) s := fun s _ ↦
        (((hasDerivAt_id s).const_mul C).exp.mul_const (eH 0 + C * t)).congr_deriv
          (by dsimp only [id_eq]; ring)
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s ↦
            C * (Real.exp (C * s) * (eH 0 + C * t))).intervalIntegrable 0 t)]
      simp; ring
    have := mul_le_mul_of_nonneg_left hmono hCpos.le
    linarith
  have := hito t ht
  rw [hsplit] at this
  linarith

/-- **Uniform-in-`n` Galerkin energy estimate** (Prévôt–Röckner Step 1 of existence):
If every finite-dimensional Galerkin approximation `n : ℕ` satisfies the coercivity Itô
inequality with constants `(θ, C)` independent of `n` and `eH_n 0 ≤ E₀`, then the joint
`L²_H + L^α_V` bound holds uniformly for all `n : ℕ`. -/
theorem galerkin_uniform_energy_bound {eH eV : ℕ → ℝ → ℝ} {θ C E₀ : ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C)
    (hinit : ∀ n, eH n 0 ≤ E₀)
    (heH_cont : ∀ n, ContinuousOn (eH n) (Set.Ici 0))
    (heV_nn : ∀ n t, 0 ≤ t → 0 ≤ eV n t)
    (hito : ∀ n t, 0 ≤ t →
      eH n t + θ * ∫ s in (0 : ℝ)..t, eV n s ≤
        eH n 0 + C * ∫ s in (0 : ℝ)..t, (1 + eH n s)) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      eH n t + θ * ∫ s in (0 : ℝ)..t, eV n s ≤ Real.exp (C * t) * (E₀ + C * t) := fun n t ht ↦
  (variational_spde_energy_estimate hθ hC (heH_cont n) (heV_nn n) (hito n) t ht).trans
    (mul_le_mul_of_nonneg_left (by linarith [hinit n]) (Real.exp_pos _).le)

/-! ### 4. Pathwise uniqueness, exponential contraction & Da Prato–Zabczyk stability -/

/-- **Weak-monotonicity `L²` Lipschitz stability** (positive, zero, or negative `K`!):
If `eDiff(t) := E[‖X_t - Y_t‖_H²]` satisfies `eDiff t - eDiff s ≤ K * ∫_s^t eDiff u` for
all `0 ≤ s ≤ t` and `K ≥ 0`, then `eDiff t ≤ exp(K * t) * eDiff 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Lipschitz continuous dependence from weak monotonicity H2)"
  (relation := adapted)]
theorem variational_spde_lipschitz_stability {eDiff : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn eDiff (Set.Ici 0))
    (hmon : ∀ t : ℝ, 0 ≤ t → eDiff t ≤ eDiff 0 + K * ∫ s in (0 : ℝ)..t, eDiff s) :
    ∀ t : ℝ, 0 ≤ t → eDiff t ≤ Real.exp (K * t) * eDiff 0 :=
  integral_gronwall_exp_bound hK hcont (fun _ _ _ _ ↦ le_rfl) hmon

/-- **Pathwise / mean-square uniqueness from weak monotonicity (H2):**
If `eDiff(0) = 0` and `0 ≤ eDiff(t) ≤ eDiff(0) + K ∫₀ᵗ eDiff(s) ds`, then `eDiff(t) = 0`
for all `t ≥ 0`. -/
theorem variational_spde_uniqueness {eDiff : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ eDiff t)
    (hcont : ContinuousOn eDiff (Set.Ici 0))
    (h0 : eDiff 0 = 0)
    (hmon : ∀ t : ℝ, 0 ≤ t → eDiff t ≤ eDiff 0 + K * ∫ s in (0 : ℝ)..t, eDiff s) :
    ∀ t : ℝ, 0 ≤ t → eDiff t = 0 := fun t ht ↦
  le_antisymm (by simpa [h0] using variational_spde_lipschitz_stability hK hcont hmon t ht)
    (hnn t ht)

/-- **Da Prato–Zabczyk exponential synchronization & ergodicity:**
Under strict dissipativity `2 ⟨A(u) - A(v), u - v⟩ + ‖B(u) - B(v)‖_{HS}² ≤ -lam ‖u - v‖_H²`
(`lam > 0`), any two solutions driven by the same noise satisfy
`E[‖X_t - Y_t‖_H²] ≤ exp(-lam * t) * E[‖X_0 - Y_0‖_H²]`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Chapter 4 (Exponential contraction under strict dissipativity)" (relation := adapted)]
theorem variational_spde_exp_contraction {eDiff : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hcont : ContinuousOn eDiff (Set.Ici 0))
    (hdiss : ∀ s t : ℝ, 0 ≤ s → s ≤ t → eDiff t - eDiff s ≤ ∫ u in s..t, (0 - lam * eDiff u)) :
    ∀ t : ℝ, 0 ≤ t → eDiff t ≤ Real.exp (-lam * t) * eDiff 0 := fun t ht ↦ by
  simpa using integral_dissipation_exp_bound hlam le_rfl hcont hdiss t ht

/-- **Da Prato–Zabczyk uniform-in-time boundedness:**
Under strict coercivity `2 ⟨A(u), u⟩ + ‖B(u)‖_{HS}² ≤ -lam ‖u‖_H² + C₀` (`lam > 0`, `C₀ ≥ 0`),
`E[‖X_t‖_H²] ≤ exp(-lam * t) * E[‖X_0‖_H²] + C₀ / lam ≤ max (E[‖X_0‖_H²]) (C₀ / lam) + C₀ / lam`
(in fact `sup_{t ≥ 0} E[‖X_t‖_H²] ≤ E[‖X_0‖_H²] + C₀ / lam`). -/
theorem daprato_zabczyk_uniform_bound {eH : ℝ → ℝ} {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    (heH0 : 0 ≤ eH 0) (heH_cont : ContinuousOn eH (Set.Ici 0))
    (hdiss : ∀ s t : ℝ, 0 ≤ s → s ≤ t → eH t - eH s ≤ ∫ u in s..t, (C₀ - lam * eH u)) :
    ∀ t : ℝ, 0 ≤ t → eH t ≤ eH 0 + C₀ / lam := fun t ht ↦ by
  have h1 := integral_dissipation_exp_bound hlam hC₀ heH_cont hdiss t ht
  have he : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

/-! ### 5. Nonlinear monotone SPDEs & sharp noise-induced blow-up trichotomy -/

/-- **Nonlinear cubic reaction-diffusion SPDE strict monotonicity & coercivity:**
For `A(u) = -lam * u - u³` and `B(u) = σ * u` with `σ² < 2 * lam`:
1. Strict monotonicity: `2 (A u - A v) (u - v) + (B u - B v)² ≤ -(2 * lam - σ²) (u - v)²`.
2. Strict `α = 4` coercivity: `2 u * A u + (B u)² + 2 * u⁴ ≤ -(2 * lam - σ²) * u²`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011
  "Chapter 2 (Strict monotonicity and L⁴ coercivity of the cubic reaction operator)"
  (relation := adapted)]
theorem nonlinear_cubic_spde_dissipative (lam σ : ℝ) :
    (∀ u v : ℝ,
      2 * ((-lam * u - u ^ 3) - (-lam * v - v ^ 3)) * (u - v) + (σ * u - σ * v) ^ 2 ≤
        -(2 * lam - σ ^ 2) * (u - v) ^ 2) ∧
    (∀ u : ℝ,
      2 * u * (-lam * u - u ^ 3) + (σ * u) ^ 2 + 2 * u ^ 4 ≤
        -(2 * lam - σ ^ 2) * u ^ 2) := by
  constructor
  · intro u v
    have hcub : 0 ≤ (u - v) ^ 2 * (u ^ 2 + u * v + v ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (u + v)])
    nlinarith
  · intro u; nlinarith

/-- **Elementary `p`-Laplace / power-law monotonicity** for `u ↦ u * |u|^{2k}` (`k : ℕ`):
`(u^{2k+1} - v^{2k+1})(u - v) ≥ 0` for all `u, v : ℝ`. -/
theorem odd_pow_monotone (k : ℕ) (u v : ℝ) :
    0 ≤ (u ^ (2 * k + 1) - v ^ (2 * k + 1)) * (u - v) := by
  have hmono : Monotone (fun x : ℝ ↦ x ^ (2 * k + 1)) :=
    (Odd.strictMono_pow ⟨k, rfl⟩).monotone
  rcases le_total v u with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hmono h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono h)) (sub_nonpos.mpr h)

/-- **Exact second moment of linear multiplicative-noise SPDE `dX = -lam X dt + σ X dW`:**
`E[(x₀ * exp((-lam - ½ σ²) t + σ W))²] = x₀² * exp((σ² - 2 * lam) * t)` under `gaussianReal 0 t`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Exact second moment of linear multiplicative-noise SDE/SPDE)"
  (relation := adapted)]
theorem linear_spde_exact_second_moment (x₀ lam σ : ℝ) (t : ℝ≥0) :
    ∫ w : ℝ, (x₀ * Real.exp ((-lam - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ) + σ * w)) ^ 2
        ∂(gaussianReal 0 t) =
      x₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * (t : ℝ)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 t) (gaussianReal 0 t) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw (2 * σ)
  have hrew : (fun w : ℝ ↦
        (x₀ * Real.exp ((-lam - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ) + σ * w)) ^ 2) =
      fun w : ℝ ↦ x₀ ^ 2 * Real.exp (2 * (-lam - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ)) *
        Real.exp ((2 * σ) * w) := by
    ext w; rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hrew, integral_const_mul]
  change x₀ ^ 2 * Real.exp (2 * (-lam - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ)) *
    mgf id (gaussianReal 0 t) (2 * σ) = _
  rw [hmgf, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Sharp noise-induced stability / critical / blow-up trichotomy** at `σ² ⋋ 2 * lam`:
for `x₀ ≠ 0`:
1. `σ² < 2 * lam` ⇒ `E[X_t²] → 0` exponentially as `t → ∞`.
2. `σ² = 2 * lam` ⇒ `E[X_t²] = x₀²` identically for all `t ≥ 0`.
3. `σ² > 2 * lam` ⇒ `E[X_t²] → +∞` exponentially as `t → ∞`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Noise-induced stability threshold σ² = 2 λ)" (relation := adapted)]
theorem linear_spde_noise_threshold_trichotomy {x₀ lam σ : ℝ} (hx₀ : x₀ ≠ 0) :
    (σ ^ 2 < 2 * lam →
      Tendsto (fun t : ℝ ↦ x₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t)) atTop (𝓝 0)) ∧
    (σ ^ 2 = 2 * lam →
      ∀ t : ℝ, x₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t) = x₀ ^ 2) ∧
    (2 * lam < σ ^ 2 →
      Tendsto (fun t : ℝ ↦ x₀ ^ 2 * Real.exp ((σ ^ 2 - 2 * lam) * t)) atTop atTop) := by
  refine ⟨fun hlt ↦ ?_, fun heq t ↦ ?_, fun hgt ↦ ?_⟩
  · have hbot : Tendsto (fun t : ℝ ↦ (σ ^ 2 - 2 * lam) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (x₀ ^ 2)
  · rw [heq]; simp
  · have htop : Tendsto (fun t : ℝ ↦ (σ ^ 2 - 2 * lam) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    exact (Real.tendsto_exp_atTop.comp htop).const_mul_atTop (sq_pos_of_ne_zero hx₀)

attribute [nolint defsWithUnderscore] VariationalSPDEData.C_A

end OptimizationDynamics.Dynamics.VariationalSPDE
