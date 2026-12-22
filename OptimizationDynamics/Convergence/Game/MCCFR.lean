/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Martingale.SharpFreedman
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Learning.CounterfactualRegret
import OptimizationDynamics.Convergence.Game.CFRPlus
import OptimizationDynamics.Convergence.Game.CounterfactualRegret
import OptimizationDynamics.Convergence.Game.RegretMatching

/-!
# Monte Carlo Counterfactual Regret Minimization (`11.09`)

Extends `CFRPlus.lean` and `CounterfactualRegret.lean` with Monte Carlo counterfactual regret
minimization (`[lanctot2009]`):

1. **`mccfr_unbiased_cf_estimator`**: exact conditional unbiasedness and conditional variance
   bound for importance-sampled counterfactual loss estimators over any finite sample space `S`
   (covering both external/node sampling and outcome sampling over `t.leaves`).
2. **`mccfr_zero_sum_nash_gap_high_prob`**: finite-time high-probability `O(1/√T)` two-player
   zero-sum behavioral Nash gap using `one_sided_freedman_sharp` and a union bound over all
   information-set / action pairs.
-/

@[expose] public section

open Finset Filter MeasureTheory Set

namespace OptimizationDynamics.Game

namespace GameTree

section MCCFR

/-- **Unbiased importance-sampled counterfactual loss estimator (`11.09`, `[lanctot2009]`).**
On a filtered probability space `(Ω, mΩ, μ, ℱ)`, let `S` be a finite sample space (e.g., sampled
decision nodes in external sampling or sampled terminal leaves `Fin t.leaves.length` in outcome
sampling). Suppose `q ω s` is `ℱ`-measurable with `0 < q ω s` and `∑ s, q ω s = 1`, `g ω s` is
`ℱ`-measurable, and the random sample `Z : Ω → S` satisfies
`μ[indicator {Z = s} 1 | ℱ] =ᵐ[μ] fun ω ↦ q ω s`.
Then the importance-weighted estimator `v̂ ω = g ω (Z ω) / q ω (Z ω)` satisfies:
1. **Exact conditional unbiasedness**: `μ[v̂ | ℱ] =ᵐ[μ] fun ω ↦ ∑ s, g ω s`.
2. **Exact conditional variance identity**:
   `μ[(v̂ - ∑ s, g · s)² | ℱ] ≤ᵐ[μ] fun ω ↦ ∑ s, (g ω s)² / q ω s`.

This differs from `[lanctot2009]` Lemma 1 by formalizing importance sampling abstractly for any
`ℱ`-measurable positive sampling kernel `q` over any finite sample space `S`. -/
@[main_result, cite lanctot2009 "Lemma 1 (Unbiasedness of importance-sampled MCCFR estimator)"
    (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := ergodic)]
theorem mccfr_unbiased_cf_estimator {Ω S : Type*} {m mΩ : MeasurableSpace Ω}
    [Fintype S]
    (hm : m ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g q : Ω → S → ℝ) (Z : Ω → S)
    (hg_m : ∀ s, StronglyMeasurable[m] (fun ω ↦ g ω s))
    (hq_m : ∀ s, StronglyMeasurable[m] (fun ω ↦ q ω s))
    (hq_pos : ∀ ω s, 0 < q ω s)
    (hZ_m : ∀ s, MeasurableSet {ω | Z ω = s})
    (hZ_law : ∀ s, μ[Set.indicator {ω | Z ω = s} (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun ω ↦ q ω s)
    (hprod_int : ∀ s, Integrable (fun ω ↦
      Set.indicator {ω' | Z ω' = s} (fun _ ↦ (1 : ℝ)) ω * (g ω s / q ω s)) μ)
    (hprod2_int : ∀ s, Integrable (fun ω ↦
      Set.indicator {ω' | Z ω' = s} (fun _ ↦ (1 : ℝ)) ω * ((g ω s) ^ 2 / (q ω s) ^ 2)) μ)
    (hsum2_int : Integrable (fun ω ↦ (∑ s : S, g ω s) ^ 2) μ) :
    let vHat : Ω → ℝ := fun ω ↦ g ω (Z ω) / q ω (Z ω)
    (μ[vHat | m] =ᵐ[μ] fun ω ↦ ∑ s : S, g ω s) ∧
    (μ[fun ω ↦ (vHat ω - ∑ s : S, g ω s) ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ ∑ s : S, (g ω s) ^ 2 / q ω s) := by
  intro vHat
  classical
  let ind (s : S) : Ω → ℝ := Set.indicator {ω | Z ω = s} (fun _ ↦ (1 : ℝ))
  have hv_eq : vHat = fun ω ↦ ∑ s : S, ind s ω * (g ω s / q ω s) := by
    funext ω; dsimp only [vHat, ind]
    rw [Fintype.sum_eq_single (Z ω)]
    · simp
    · intro s hs; simp [Set.indicator_of_notMem, Ne.symm hs]
  have hv2_eq : (fun ω ↦ (vHat ω) ^ 2) =
      fun ω ↦ ∑ s : S, ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) := by
    funext ω; dsimp only [vHat, ind]
    rw [Fintype.sum_eq_single (Z ω)]
    · simp [div_pow]
    · intro s hs; simp [Set.indicator_of_notMem, Ne.symm hs]
  have hunbias : μ[vHat | m] =ᵐ[μ] fun ω ↦ ∑ s : S, g ω s := by
    rw [hv_eq]
    have hlin : μ[fun ω ↦ ∑ s : S, ind s ω * (g ω s / q ω s) | m] =ᵐ[μ]
        ∑ s : S, μ[fun ω ↦ ind s ω * (g ω s / q ω s) | m] := by
      have hfun : (fun ω ↦ ∑ s : S, ind s ω * (g ω s / q ω s)) =
          ∑ s : S, fun ω ↦ ind s ω * (g ω s / q ω s) := by funext ω; simp [Finset.sum_apply]
      rw [hfun]
      exact condExp_finsetSum (s := Finset.univ) (m := m) (μ := μ)
        (f := fun s ω ↦ ind s ω * (g ω s / q ω s)) (fun s _ ↦ hprod_int s)
    refine hlin.trans ?_
    have hterm (s : S) : μ[fun ω ↦ ind s ω * (g ω s / q ω s) | m] =ᵐ[μ] fun ω ↦ g ω s := by
      have hsm : StronglyMeasurable[m] (fun ω ↦ g ω s / q ω s) := (hg_m s).div (hq_m s)
      refine (condExp_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)).trans ?_
      have hpull : μ[(fun ω ↦ g ω s / q ω s) * ind s | m] =ᵐ[μ]
          (fun ω ↦ g ω s / q ω s) * μ[ind s | m] :=
        condExp_mul_of_stronglyMeasurable_left hsm
          (by
            have : ((fun ω ↦ g ω s / q ω s) * ind s) =
                fun ω ↦ ind s ω * (g ω s / q ω s) := funext fun ω ↦ mul_comm _ _
            rw [this]; exact hprod_int s)
          ((integrable_const (1 : ℝ)).indicator (hZ_m s))
      refine hpull.trans ?_
      filter_upwards [hZ_law s] with ω hω
      change (g ω s / q ω s) * μ[ind s | m] ω = g ω s
      rw [hω, div_mul_cancel₀ _ (hq_pos ω s).ne']
    have hall : ∀ᵐ ω ∂μ, ∀ s : S,
        μ[fun ω' ↦ ind s ω' * (g ω' s / q ω' s) | m] ω = g ω s :=
      ae_all_iff.mpr hterm
    filter_upwards [hall] with ω hω
    simpa only [Finset.sum_apply] using sum_congr rfl fun s _ ↦ hω s
  have hv_int : Integrable vHat μ := by
    rw [hv_eq]; exact integrable_finsetSum _ fun s _ ↦ hprod_int s
  have hv2_int : Integrable (fun ω ↦ (vHat ω) ^ 2) μ := by
    rw [hv2_eq]; exact integrable_finsetSum _ fun s _ ↦ hprod2_int s
  have hsec : μ[fun ω ↦ (vHat ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ ∑ s : S, (g ω s) ^ 2 / q ω s := by
    rw [hv2_eq]
    have hlin : μ[fun ω ↦ ∑ s : S, ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) | m] =ᵐ[μ]
        ∑ s : S, μ[fun ω ↦ ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) | m] := by
      have hfun : (fun ω ↦ ∑ s : S, ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2)) =
          ∑ s : S, fun ω ↦ ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) := by
        funext ω; simp [Finset.sum_apply]
      rw [hfun]
      exact condExp_finsetSum (s := Finset.univ) (m := m) (μ := μ)
        (f := fun s ω ↦ ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2)) (fun s _ ↦ hprod2_int s)
    refine hlin.trans ?_
    have hterm (s : S) : μ[fun ω ↦ ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) | m] =ᵐ[μ]
        fun ω ↦ (g ω s) ^ 2 / q ω s := by
      have hsm : StronglyMeasurable[m] (fun ω ↦ (g ω s) ^ 2 / (q ω s) ^ 2) :=
        ((hg_m s).pow 2).div ((hq_m s).pow 2)
      refine (condExp_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)).trans ?_
      have hpull : μ[(fun ω ↦ (g ω s) ^ 2 / (q ω s) ^ 2) * ind s | m] =ᵐ[μ]
          (fun ω ↦ (g ω s) ^ 2 / (q ω s) ^ 2) * μ[ind s | m] :=
        condExp_mul_of_stronglyMeasurable_left hsm
          (by
            have : ((fun ω ↦ (g ω s) ^ 2 / (q ω s) ^ 2) * ind s) =
                fun ω ↦ ind s ω * ((g ω s) ^ 2 / (q ω s) ^ 2) := funext fun ω ↦ mul_comm _ _
            rw [this]; exact hprod2_int s)
          ((integrable_const (1 : ℝ)).indicator (hZ_m s))
      refine hpull.trans ?_
      filter_upwards [hZ_law s] with ω hω
      change ((g ω s) ^ 2 / (q ω s) ^ 2) * μ[ind s | m] ω = (g ω s) ^ 2 / q ω s
      rw [hω]
      have hqne := (hq_pos ω s).ne'
      field_simp [hqne]
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    simpa only [Finset.sum_apply] using sum_congr rfl fun s _ ↦ hω s
  refine ⟨hunbias, ?_⟩
  let fsum : Ω → ℝ := fun ω ↦ ∑ s : S, g ω s
  have hfs_m : StronglyMeasurable[m] fsum := Finset.stronglyMeasurable_fun_sum _ fun s _ ↦ hg_m s
  have hexp : (fun ω ↦ (vHat ω - fsum ω) ^ 2) =
      fun ω ↦ (vHat ω) ^ 2 - (2 * fsum ω) * vHat ω + (fsum ω) ^ 2 := by
    funext ω; ring
  have hcross_int : Integrable (fun ω ↦ (2 * fsum ω) * vHat ω) μ := by
    have hv_sm : StronglyMeasurable[mΩ] vHat := by
      rw [hv_eq]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun s _ ↦
        (stronglyMeasurable_const.indicator (hZ_m s)).mul (((hg_m s).div (hq_m s)).mono hm)
    refine Integrable.mono' (hv2_int.add (hsum2_int.const_mul 4)) ?_ ?_
    · exact ((hfs_m.mono hm).const_mul 2 |>.mul hv_sm).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hsq := sq_nonneg (|vHat ω| - 2 * |fsum ω|)
      have h1 : |2 * fsum ω| = 2 * |fsum ω| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      have habs : |vHat ω| ^ 2 = (vHat ω) ^ 2 := sq_abs _
      have habs2 : |fsum ω| ^ 2 = (fsum ω) ^ 2 := sq_abs _
      rw [h1]; change 2 * |fsum ω| * |vHat ω| ≤ (vHat ω) ^ 2 + 4 * (fsum ω) ^ 2
      nlinarith [hsq, habs, habs2]
  have hsub_cond := condExp_sub hv2_int hcross_int m
  have hadd_cond := condExp_add (hv2_int.sub hcross_int) hsum2_int m
  have hcross_cond : μ[fun ω ↦ (2 * fsum ω) * vHat ω | m] =ᵐ[μ] fun ω ↦ 2 * (fsum ω) ^ 2 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hfs_m.const_mul 2) hcross_int hv_int
    refine hpull.trans ?_
    filter_upwards [hunbias] with ω hω
    change (2 * fsum ω) * μ[vHat | m] ω = 2 * (fsum ω) ^ 2
    rw [hω]; ring
  have hsq_cond : μ[fun ω ↦ (fsum ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ (fsum ω) ^ 2 := by
    have hsm2 : StronglyMeasurable[m] (fun ω ↦ (fsum ω) ^ 2) := hfs_m.pow 2
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hsm2 hsum2_int)
  change μ[fun ω ↦ (vHat ω - fsum ω) ^ 2 | m] ≤ᵐ[μ] _
  rw [hexp]
  filter_upwards [hadd_cond, hsub_cond, hsec, hcross_cond, hsq_cond] with ω ha hs h2 hc hfsq
  change μ[((fun ω' ↦ (vHat ω') ^ 2) - fun ω' ↦ 2 * fsum ω' * vHat ω') +
    fun ω' ↦ (∑ s, g ω' s) ^ 2 | m] ω ≤ _
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, h2, hc, hfsq]
  nlinarith [sq_nonneg (fsum ω)]

/-- **Finite-time high-probability two-player zero-sum Nash gap for MCCFR (`11.09`,
`[lanctot2009]`).**
In a two-player zero-sum perfect-recall extensive-form game with terminal losses bounded in
`[-M, M]`, suppose both players run CFR with regret matching on any sequence of conditionally
unbiased counterfactual loss estimators `vHat r ω k u a` bounded in `[-B, B]` (`B ≥ M`) whose
per-action regret error variance satisfies `predictableVar ≤ T * σ²`.
Then for every `δ ∈ (0, 1)`, using the sharp one-sided Freedman inequality
(`one_sided_freedman_sharp`) and a union bound over all `K_tot = ∑ k, ∑ u, |A k u|`
information-set / action pairs, with probability at least `1 - δ` the reach-weighted average
behavioral profile `bAvg ω` is an approximate behavioral Nash equilibrium with gap at most
`(∑ k, ∑ u, (2 * B) * √|A k u|) / √T + (∑ k, ∑ u, 1) * (√(2 * T * σ² * L) + (4*(B+M)/3) * L) / T`,
where `L = log (K_tot / δ)`.

This differs from `[lanctot2009]` Theorem 4 by deriving the exact finite-time constant via
`one_sided_freedman_sharp` (exact classical constant `1/3`) rather than Hoeffding's inequality. -/
@[main_result, cite lanctot2009 "Theorem 4 (High-probability MCCFR Nash convergence)"
    (relation := adapted),
  convergence (problem := convexConcave) (algorithm := betterResponse) (mode := ergodic)
    (rate := "O((B * sqrt(|A|) + sigma * sqrt(log(K/delta))) / sqrt(T)) w.p. 1 - delta")]
theorem mccfr_zero_sum_nash_gap_high_prob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {I : Fin 2 → Type*} {A : ∀ j, I j → Type*}
    [∀ j : Fin 2, Fintype (I j)] [∀ j : Fin 2, DecidableEq (I j)]
    [∀ j (v : I j), Fintype (A j v)] [∀ j (v : I j), Nonempty (A j v)]
    (t : GameTree (Fin 2) I A) (hpr : t.IsPerfectRecall) (hcv : t.ChanceValid)
    (hzs : ∀ ℓ ∈ t.leaves, ℓ.loss 0 + ℓ.loss 1 = 0)
    {M B σ : ℝ} (hM : 0 ≤ M) (hMB : M ≤ B)
    (hbound : ∀ ℓ ∈ t.leaves, ∀ i, |ℓ.loss i| ≤ M)
    (vHat : ℕ → Ω → ∀ k : Fin 2, ∀ u : I k, A k u → ℝ)
    (b : ℕ → Ω → ∀ k : Fin 2, ∀ u : I k, A k u → ℝ)
    (hb_mem : ∀ r ω k u, b r ω k u ∈ simplex (A k u))
    (hb_m : ∀ r k u a, StronglyMeasurable[ℱ r] (fun ω ↦ b r ω k u a))
    (hb_rm : ∀ r ω k u, b r ω k u = regretMatchingStrategy (fun s a ↦ vHat s ω k u a) r)
    (hv_m : ∀ r k u a, StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ vHat r ω k u a))
    (hv_bd : ∀ r ω k u a, |vHat r ω k u a| ≤ B)
    (hcf_m : ∀ r k u a, StronglyMeasurable[ℱ r] (fun ω ↦ cfActionLoss t k (b r ω) u a))
    (hunbias : ∀ r k u a,
      μ[fun ω ↦ vHat r ω k u a | ℱ r] =ᵐ[μ] fun ω ↦ cfActionLoss t k (b r ω) u a)
    {T : ℕ} (hT : 0 < T)
    (hvar : ∀ (k : Fin 2) (u : I k) (a : A k u), ∀ᵐ ω ∂μ,
      predictableVar μ ℱ (fun r ω' ↦
        ((∑ c, b r ω' k u c * cfActionLoss t k (b r ω') u c) - cfActionLoss t k (b r ω') u a) -
        ((∑ c, b r ω' k u c * vHat r ω' k u c) - vHat r ω' k u a)) T ω ≤ (T : ℝ) * σ ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let K_tot : ℕ := ∑ k : Fin 2, ∑ u : I k, Fintype.card (A k u)
    let L : ℝ := Real.log ((K_tot : ℝ) / δ)
    let t_dev : ℝ := Real.sqrt (2 * ((T : ℝ) * σ ^ 2) * L) + (4 * (B + M) / 3) * L
    let gap : ℝ :=
      (∑ k : Fin 2, ∑ u : I k, (2 * B) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T +
      (∑ k : Fin 2, ∑ _u : I k, (1 : ℝ)) * (t_dev / (T : ℝ))
    1 - δ ≤ μ.real {ω |
      let bAvg := cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T
      (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
      ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤ gap} := by
  intro K_tot L t_dev gap
  -- Trivial degenerate cases: `B = 0` or `K_tot = 0`.
  have hB : 0 ≤ B := hM.trans hMB
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  -- Degenerate case `K_tot = 0`: no information sets exist, so all profiles evaluate identically.
  by_cases hK0 : K_tot = 0
  · have hno_info (k : Fin 2) : IsEmpty (I k) := by
      refine ⟨fun u ↦ ?_⟩
      have hpos : 0 < ∑ k' : Fin 2, ∑ u' : I k', Fintype.card (A k' u') :=
        lt_of_lt_of_le Fintype.card_pos <|
          (Finset.single_le_sum (f := fun u' : I k ↦ Fintype.card (A k u'))
            (fun _ _ ↦ Nat.zero_le _) (mem_univ u)).trans
          (Finset.single_le_sum (f := fun k' : Fin 2 ↦ ∑ u' : I k', Fintype.card (A k' u'))
            (fun _ _ ↦ Nat.zero_le _) (mem_univ k))
      exact absurd hK0 hpos.ne'
    have hgood_univ : {ω |
        let bAvg := cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T
        (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
        ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
          evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤ gap} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      refine ⟨fun i u ↦ (hno_info i).elim u, fun i q _ ↦ ?_⟩
      have heq : Function.update (cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T) i q =
          cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T := by
        funext j u; exact (hno_info j).elim u
      rw [heq, sub_self]
      dsimp only [gap]
      have := hno_info 0; have := hno_info 1
      simp
    rw [hgood_univ, probReal_univ]; linarith
  -- Degenerate case `B = 0`: then `M = 0`, so every leaf loss is `0`.
  by_cases hB0 : B = 0
  · have hM0 : M = 0 := le_antisymm (hMB.trans_eq hB0) hM
    have hloss0 : ∀ ℓ ∈ t.leaves, ∀ i, ℓ.loss i = 0 := fun ℓ hℓ i ↦
      abs_nonpos_iff.mp (hM0 ▸ hbound ℓ hℓ i)
    have heval0 : ∀ (bb : ∀ j (v : I j), A j v → ℝ) (i : Fin 2), evalBehavioral t bb i = 0 :=
      fun bb i ↦ by
        rw [evalBehavioral_eq_leafSum]
        have hzero : ∀ L : List (Leaf (Fin 2) I A), (∀ ℓ ∈ L, ℓ.loss i = 0) →
            (L.map fun ℓ ↦ ℓ.chanceWeight * (∏ j : Fin 2, histBehavWeight (ℓ.hist j) bb) *
              ℓ.loss i).sum = 0 := by
          intro L hL; induction L with
          | nil => simp
          | cons ℓ L ih =>
            simp only [List.map_cons, List.sum_cons, hL ℓ List.mem_cons_self, mul_zero, zero_add]
            exact ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
        exact hzero t.leaves fun ℓ hℓ ↦ hloss0 ℓ hℓ i
    have hgood_univ : {ω |
        let bAvg := cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T
        (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
        ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
          evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤ gap} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      refine ⟨fun i u ↦ cfrAverageBehavioral_mem_simplex hpr.2.choose (fun r ↦ b r ω)
        (fun r ↦ hb_mem r ω) hT i u, fun i q _ ↦ ?_⟩
      rw [heval0, heval0, sub_self]
      dsimp only [gap]
      have hK1 : (1 : ℝ) ≤ K_tot := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hK0)
      have hLnn : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
      have ht_nn0 : 0 ≤ t_dev := by dsimp [t_dev]; positivity
      have hterm1 : 0 ≤ (∑ k : Fin 2, ∑ u : I k, (2 * B) *
          Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T :=
        div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) hsqrt_pos.le
      have hterm2 : 0 ≤ (∑ k : Fin 2, ∑ _u : I k, (1 : ℝ)) * (t_dev / (T : ℝ)) :=
        mul_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one)
          (div_nonneg ht_nn0 hTpos.le)
      linarith
    rw [hgood_univ, probReal_univ]; linarith
  -- Generic nondegenerate case: `0 < K_tot` and `0 < B`.
  have hKpos : (0 : ℝ) < K_tot := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  let idx := Σ (k : Fin 2) (u : I k), A k u
  let d (p : idx) (r : ℕ) (ω : Ω) : ℝ :=
    ((∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c) -
      cfActionLoss t p.1 (b r ω) p.2.1 p.2.2) -
    ((∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c) - vHat r ω p.1 p.2.1 p.2.2)
  have hK_eq : Fintype.card idx = K_tot := by
    simp [idx, K_tot, Fintype.card_sigma]
  have hL_pos : 0 < L := by
    dsimp only [L]
    have hK1 : (1 : ℝ) ≤ K_tot := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hK0)
    exact Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hL_nn : 0 ≤ L := hL_pos.le
  have ht_pos : 0 < t_dev := by dsimp [t_dev]; positivity
  have ht_nn : 0 ≤ t_dev := ht_pos.le
  let bad (p : idx) : Set Ω :=
    {ω | t_dev ≤ ∑ r ∈ range T, d p r ω ∧ predictableVar μ ℱ (d p) T ω ≤ (T : ℝ) * σ ^ 2}
  have hbad_le (p : idx) : μ.real (bad p) ≤ δ / (K_tot : ℝ) := by
    have hd_m (r : ℕ) : StronglyMeasurable[ℱ (r + 1)] (d p r) := by
      have hb1 (c) : StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ b r ω p.1 p.2.1 c) :=
        (hb_m r p.1 p.2.1 c).mono (ℱ.mono (Nat.le_succ r))
      have hc1 (c) : StronglyMeasurable[ℱ (r + 1)] (fun ω ↦ cfActionLoss t p.1 (b r ω) p.2.1 c) :=
        (hcf_m r p.1 p.2.1 c).mono (ℱ.mono (Nat.le_succ r))
      exact ((Finset.stronglyMeasurable_fun_sum _ fun c _ ↦ (hb1 c).mul (hc1 c)).sub
        (hc1 p.2.2)).sub
        ((Finset.stronglyMeasurable_fun_sum _ fun c _ ↦ (hb1 c).mul (hv_m r p.1 p.2.1 c)).sub
          (hv_m r p.1 p.2.1 p.2.2))
    have hd_bd (r : ℕ) (ω : Ω) : |d p r ω| ≤ 2 * (B + M) := by
      have hcf_bd (c) : |cfActionLoss t p.1 (b r ω) p.2.1 c| ≤ M :=
        cfActionLoss_abs_le_gen t hpr hcv hM (fun ℓ hℓ ↦ hbound ℓ hℓ p.1)
          (b r ω) (hb_mem r ω) p.2.1 c
      have hs1 : |∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c| ≤ M :=
        (abs_sum_le_sum_abs _ _).trans <| by
          calc ∑ c, |b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c|
              ≤ ∑ c, b r ω p.1 p.2.1 c * M := sum_le_sum fun c _ ↦ by
                rw [abs_mul, abs_of_nonneg ((hb_mem r ω p.1 p.2.1).1 c)]
                exact mul_le_mul_of_nonneg_left (hcf_bd c)
                  ((hb_mem r ω p.1 p.2.1).1 c)
            _ = M := by rw [← sum_mul, (hb_mem r ω p.1 p.2.1).2, one_mul]
      have hs2 : |∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c| ≤ B :=
        (abs_sum_le_sum_abs _ _).trans <| by
          calc ∑ c, |b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c|
              ≤ ∑ c, b r ω p.1 p.2.1 c * B := sum_le_sum fun c _ ↦ by
                rw [abs_mul, abs_of_nonneg ((hb_mem r ω p.1 p.2.1).1 c)]
                exact mul_le_mul_of_nonneg_left (hv_bd r ω p.1 p.2.1 c)
                  ((hb_mem r ω p.1 p.2.1).1 c)
            _ = B := by rw [← sum_mul, (hb_mem r ω p.1 p.2.1).2, one_mul]
      have ha1 := hcf_bd p.2.2
      have ha2 := hv_bd r ω p.1 p.2.1 p.2.2
      dsimp only [d]
      linarith [abs_sub
        ((∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c) -
          cfActionLoss t p.1 (b r ω) p.2.1 p.2.2)
        ((∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c) - vHat r ω p.1 p.2.1 p.2.2),
        abs_sub (∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c)
          (cfActionLoss t p.1 (b r ω) p.2.1 p.2.2),
        abs_sub (∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c) (vHat r ω p.1 p.2.1 p.2.2)]
    have hd_L2 (r : ℕ) : MemLp (d p r) 2 μ :=
      MemLp.of_bound ((hd_m r).mono (ℱ.le (r + 1))).aestronglyMeasurable (2 * (B + M))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hd_bd r ω)
    have hd_c (r : ℕ) : μ[d p r | ℱ r] =ᵐ[μ] 0 := by
      have hv_int (c) : Integrable (fun ω ↦ vHat r ω p.1 p.2.1 c) μ :=
        Integrable.of_bound ((hv_m r p.1 p.2.1 c).mono (ℱ.le (r + 1))).aestronglyMeasurable B
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hv_bd r ω p.1 p.2.1 c)
      have hcf_int (c) : Integrable (fun ω ↦ cfActionLoss t p.1 (b r ω) p.2.1 c) μ :=
        Integrable.of_bound ((hcf_m r p.1 p.2.1 c).mono (ℱ.le r)).aestronglyMeasurable M
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using cfActionLoss_abs_le_gen t hpr hcv hM
              (fun ℓ hℓ ↦ hbound ℓ hℓ p.1) (b r ω) (hb_mem r ω) p.2.1 c)
      have hbm_int (c) : Integrable (fun ω ↦ b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c) μ :=
        Integrable.of_bound (((hb_m r p.1 p.2.1 c).mono (ℱ.le r)).mul
          ((hv_m r p.1 p.2.1 c).mono (ℱ.le (r + 1)))).aestronglyMeasurable B
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg ((hb_mem r ω p.1 p.2.1).1 c)]
            exact (mul_le_mul_of_nonneg_left (hv_bd r ω p.1 p.2.1 c)
              ((hb_mem r ω p.1 p.2.1).1 c)).trans
              (mul_le_of_le_one_left hB (le_one_of_mem_simplex (hb_mem r ω p.1 p.2.1) c)))
      have hbcf_int (c) : Integrable (fun ω ↦ b r ω p.1 p.2.1 c *
          cfActionLoss t p.1 (b r ω) p.2.1 c) μ :=
        Integrable.of_bound (((hb_m r p.1 p.2.1 c).mono (ℱ.le r)).mul
          ((hcf_m r p.1 p.2.1 c).mono (ℱ.le r))).aestronglyMeasurable M
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg ((hb_mem r ω p.1 p.2.1).1 c)]
            exact (mul_le_mul_of_nonneg_left (cfActionLoss_abs_le_gen t hpr hcv hM
              (fun ℓ hℓ ↦ hbound ℓ hℓ p.1) (b r ω) (hb_mem r ω) p.2.1 c)
              ((hb_mem r ω p.1 p.2.1).1 c)).trans
              (mul_le_of_le_one_left hM (le_one_of_mem_simplex (hb_mem r ω p.1 p.2.1) c)))
      have hmul_c (c) : μ[fun ω ↦ b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c | ℱ r] =ᵐ[μ]
          fun ω ↦ b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hb_m r p.1 p.2.1 c)
          (hbm_int c) (hv_int c)
        refine hpull.trans ?_
        filter_upwards [hunbias r p.1 p.2.1 c] with ω hω
        change b r ω p.1 p.2.1 c * μ[fun ω ↦ vHat r ω p.1 p.2.1 c | ℱ r] ω = _
        rw [hω]
      have hsum_v : μ[fun ω ↦ ∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c | ℱ r] =ᵐ[μ]
          ∑ c, μ[fun ω ↦ b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c | ℱ r] := by
        have hfun : (fun ω ↦ ∑ c, b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c) =
            ∑ c, fun ω ↦ b r ω p.1 p.2.1 c * vHat r ω p.1 p.2.1 c := by
          funext ω; simp [Finset.sum_apply]
        rw [hfun]
        exact condExp_finsetSum (s := Finset.univ) (m := ℱ r) (μ := μ)
          (fun c _ ↦ hbm_int c)
      have hsum_cf : μ[fun ω ↦ ∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c | ℱ r] =
          fun ω ↦ ∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c :=
        condExp_of_stronglyMeasurable (ℱ.le r)
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦
            (hb_m r p.1 p.2.1 c).mul (hcf_m r p.1 p.2.1 c))
          (integrable_finsetSum Finset.univ fun c _ ↦ hbcf_int c)
      have hcf_self := condExp_of_stronglyMeasurable (ℱ.le r) (hcf_m r p.1 p.2.1 p.2.2)
        (hcf_int p.2.2)
      have hsub1 := condExp_sub (integrable_finsetSum Finset.univ fun c _ ↦ hbcf_int c)
        (hcf_int p.2.2) (ℱ r)
      have hsub2 := condExp_sub (integrable_finsetSum Finset.univ fun c _ ↦ hbm_int c)
        (hv_int p.2.2) (ℱ r)
      have hsub3 := condExp_sub
        ((integrable_finsetSum Finset.univ fun c _ ↦ hbcf_int c).sub (hcf_int p.2.2))
        ((integrable_finsetSum Finset.univ fun c _ ↦ hbm_int c).sub (hv_int p.2.2)) (ℱ r)
      filter_upwards [hsub3, hsub1, hsub2, hsum_v, ae_all_iff.mpr hmul_c,
        Filter.EventuallyEq.of_eq hsum_cf,
        Filter.EventuallyEq.of_eq hcf_self, hunbias r p.1 p.2.1 p.2.2]
        with ω h3 h1 h2 hsv hmc hsce hce hu
      change μ[d p r | ℱ r] ω = 0
      have hd_eq : d p r =
          ((fun a ↦ ∑ i, b r a p.1 p.2.1 i * cfActionLoss t p.1 (b r a) p.2.1 i) -
            fun ω' ↦ cfActionLoss t p.1 (b r ω') p.2.1 p.2.2) -
          ((fun a ↦ ∑ i, b r a p.1 p.2.1 i * vHat r a p.1 p.2.1 i) -
            fun ω' ↦ vHat r ω' p.1 p.2.1 p.2.2) := rfl
      rw [hd_eq, h3, Pi.sub_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, hsv, hsce, hce, hu]
      have heq_s : (∑ c, μ[fun ω' ↦ b r ω' p.1 p.2.1 c * vHat r ω' p.1 p.2.1 c | ℱ r]) ω =
          ∑ c, b r ω p.1 p.2.1 c * cfActionLoss t p.1 (b r ω) p.2.1 c := by
        rw [Finset.sum_apply]; exact sum_congr rfl fun c _ ↦ hmc c
      rw [heq_s]; ring
    have hfr := one_sided_freedman_sharp (μ := μ) (ℱ := ℱ) (d := d p) hd_m hd_L2 hd_c
      (M := 2 * (B + M)) (by linarith) (fun r ↦ ae_of_all _ fun ω ↦ (abs_le.mp (hd_bd r ω)).2)
      (v := (T : ℝ) * σ ^ 2) (t := t_dev) (by positivity) ht_nn
    have hsub_ev : bad p ⊆ {ω | ∃ N, t_dev ≤ ∑ r ∈ range N, d p r ω ∧
        predictableVar μ ℱ (d p) N ω ≤ (T : ℝ) * σ ^ 2} :=
      fun ω hω ↦ ⟨T, hω.1, hω.2⟩
    have hmono := (measureReal_mono hsub_ev).trans hfr
    refine hmono.trans ?_
    have hexp_le : -t_dev ^ 2 / (2 * ((T : ℝ) * σ ^ 2 + 2 * (B + M) * t_dev / 3)) ≤ -L := by
      set v := (T : ℝ) * σ ^ 2
      set Md := 2 * (B + M)
      have hv_nn : 0 ≤ v := by positivity
      have hMd_pos : 0 < Md := by linarith
      have ht_eq : t_dev = Real.sqrt (2 * v * L) + (2 * Md / 3) * L := by
        dsimp [t_dev, v, Md]; ring
      have hsq : t_dev ^ 2 ≥ 2 * L * (v + Md * t_dev / 3) := by
        rw [ht_eq]
        have hs := Real.sq_sqrt (show 0 ≤ 2 * v * L by positivity)
        have hsr : 0 ≤ Real.sqrt (2 * v * L) := Real.sqrt_nonneg _
        nlinarith [hs, mul_nonneg (mul_nonneg hMd_pos.le hL_nn) hsr]
      have hden_pos : 0 < 2 * (v + Md * t_dev / 3) := by positivity
      rw [div_le_iff₀ hden_pos]; linarith
    calc Real.exp (-t_dev ^ 2 / (2 * ((T : ℝ) * σ ^ 2 + 2 * (B + M) * t_dev / 3)))
        ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_le
      _ = δ / (K_tot : ℝ) := by
          dsimp only [L]; rw [Real.exp_neg, Real.exp_log (div_pos hKpos hδ0), inv_div]
  let varBad : Set Ω := ⋃ p : idx, {ω | ¬ (predictableVar μ ℱ (d p) T ω ≤ (T : ℝ) * σ ^ 2)}
  have hvarBad_null : μ varBad = 0 :=
    measure_iUnion_null fun p ↦ ae_iff.mp (hvar p.1 p.2.1 p.2.2)
  let totalBad : Set Ω := (⋃ p : idx, bad p) ∪ varBad
  have htotal_le : μ.real totalBad ≤ δ := by
    calc μ.real totalBad
        ≤ μ.real (⋃ p : idx, bad p) + μ.real varBad := measureReal_union_le _ _
      _ = μ.real (⋃ p : idx, bad p) := by simp [measureReal_def, hvarBad_null]
      _ ≤ ∑ p : idx, μ.real (bad p) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : idx, (δ / (K_tot : ℝ)) := sum_le_sum fun p _ ↦ hbad_le p
      _ = (K_tot : ℝ) * (δ / (K_tot : ℝ)) := by simp [hK_eq]
      _ = δ := mul_div_cancel₀ δ hKpos.ne'
  have hgood_sub : totalBadᶜ ⊆ {ω |
      let bAvg := cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T
      (∀ i u, bAvg i u ∈ simplex (A i u)) ∧
      ∀ (i : Fin 2) (q : ∀ u : I i, A i u → ℝ), (∀ u, q u ∈ simplex (A i u)) →
        evalBehavioral t bAvg i - evalBehavioral t (Function.update bAvg i q) i ≤ gap} := by
    intro ω hω
    have hnot_bad (p : idx) : ∑ r ∈ range T, d p r ω ≤ t_dev := by
      have hvb : predictableVar μ ℱ (d p) T ω ≤ (T : ℝ) * σ ^ 2 := by
        by_contra h
        exact hω (Or.inr (mem_iUnion.mpr ⟨p, h⟩))
      by_contra hgt
      exact hω (Or.inl (mem_iUnion.mpr ⟨p, (not_le.mp hgt).le, hvb⟩))
    have hreg_u (k : Fin 2) (u : I k) (a : A k u) :
        ∑ r ∈ range T, ((∑ c, b r ω k u c * cfActionLoss t k (b r ω) u c) -
          cfActionLoss t k (b r ω) u a) ≤
        (2 * B) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) + t_dev := by
      let ℓ_u : ℕ → A k u → ℝ := fun r c ↦ vHat r ω k u c
      have hdiff (r : ℕ) (c e : A k u) : |ℓ_u r c - ℓ_u r e| ≤ 2 * B := by
        linarith [abs_sub (ℓ_u r c) (ℓ_u r e), hv_bd r ω k u c, hv_bd r ω k u e]
      have hrm := regretMatching_external_regret_le ℓ_u (by linarith) hdiff T a
      have hstrat (r : ℕ) : regretMatchingStrategy ℓ_u r = b r ω k u := (hb_rm r ω k u).symm
      simp_rw [hstrat] at hrm
      have hdev := hnot_bad ⟨k, u, a⟩
      dsimp only [d] at hdev
      rw [sum_sub_distrib] at hdev
      linarith
    have hreg_k (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ) (hqk : ∀ u, q_k u ∈ simplex (A k u)) :
        (∑ r ∈ range T, (evalBehavioral t (b r ω) k -
          evalBehavioral t (Function.update (b r ω) k q_k) k)) / (T : ℝ) ≤
        (∑ u : I k, (2 * B) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T +
        (∑ _u : I k, (1 : ℝ)) * (t_dev / (T : ℝ)) := by
      have hdecomp := cfr_regret_decomposition k t hpr (fun r ↦ b r ω) q_k hqk T
      have hsum_le : ∑ r ∈ range T, (evalBehavioral t (b r ω) k -
            evalBehavioral t (Function.update (b r ω) k q_k) k) ≤
          ∑ u : I k, ((2 * B) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) + t_dev) := by
        refine hdecomp.trans (sum_le_sum fun u _ ↦ sup'_le univ_nonempty _ fun a _ ↦
          max_le (hreg_u k u a) (by positivity))
      calc (∑ r ∈ range T, (evalBehavioral t (b r ω) k -
              evalBehavioral t (Function.update (b r ω) k q_k) k)) / (T : ℝ)
          ≤ (∑ u : I k, ((2 * B) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) + t_dev)) /
              (T : ℝ) := div_le_div_of_nonneg_right hsum_le hTpos.le
        _ = (∑ u : I k, (2 * B) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T +
            (∑ _u : I k, (1 : ℝ)) * (t_dev / (T : ℝ)) := by
              rw [sum_add_distrib, add_div]
              congr 1
              · have hs : ∑ u : I k, (2 * B) * Real.sqrt ((Fintype.card (A k u) : ℝ) * T) =
                    (∑ u : I k, (2 * B) * Real.sqrt (Fintype.card (A k u) : ℝ)) * Real.sqrt T := by
                  rw [sum_mul]; refine sum_congr rfl fun u _ ↦ ?_
                  rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
                rw [hs]
                have hsq := Real.mul_self_sqrt hTpos.le
                have hfrac : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
                  field_simp [hTpos.ne', hsqrt_pos.ne']
                  linarith [hsq]
                rw [mul_div_assoc, hfrac]; ring
              · simp [sum_const, nsmul_eq_mul, mul_div_assoc]
    -- Apply uniform-weight zero-sum Nash gap reduction directly via `empiricalMixed`.
    let bAvg := cfrAverageBehavioral hpr.2.choose (fun r ↦ b r ω) T
    let μBar := empiricalMixed (fun r ↦ b r ω) T
    have hμBar_mem : ∀ j, μBar j ∈ simplex (PureStrat I A j) :=
      fun j ↦ empiricalMixed_mem_simplex (fun r ↦ b r ω) (fun r ↦ hb_mem r ω) hT j
    refine ⟨fun i u ↦ cfrAverageBehavioral_mem_simplex hpr.2.choose (fun r ↦ b r ω)
        (fun r ↦ hb_mem r ω) hT i u, fun i q hq ↦ ?_⟩
    have hreg_m (k : Fin 2) (q_k : ∀ u : I k, A k u → ℝ) (hqk : ∀ u, q_k u ∈ simplex (A k u)) :
        (∑ r ∈ range T, evalBehavioral t (b r ω) k) / (T : ℝ) -
          evalMixed t (deviate μBar k (fun s ↦ ∏ u : I k, q_k u (s u))) k ≤
        (∑ u : I k, (2 * B) * Real.sqrt (Fintype.card (A k u) : ℝ)) / Real.sqrt T +
        (∑ _u : I k, (1 : ℝ)) * (t_dev / (T : ℝ)) := by
      have hev_avg : evalMixed t (deviate μBar k (fun s ↦ ∏ u : I k, q_k u (s u))) k =
          (∑ r ∈ range T, evalMixed t (deviate (behavioralToMixed (b r ω)) k
            (fun s ↦ ∏ u : I k, q_k u (s u))) k) / (T : ℝ) := by
        classical
        rw [evalMixed_eq_leafSum]; simp_rw [evalMixed_eq_leafSum]
        have hact_emp (j : Fin 2) (h : List (Σ v : I j, A j v)) :
            activeSum μBar j h =
              (∑ r ∈ range T, activeSum (behavioralToMixed (b r ω)) j h) / (T : ℝ) := by
          dsimp only [activeSum, μBar, empiricalMixed]
          have h1 : ∀ s : PureStrat I A j,
              (if matchesHist h s then
                (∑ r ∈ range T, behavioralToMixed (b r ω) j s) / (T : ℝ) else 0) =
              (∑ r ∈ range T,
                (if matchesHist h s then behavioralToMixed (b r ω) j s else 0)) / (T : ℝ) := by
            intro s; split_ifs <;> simp
          simp_rw [h1, ← Finset.sum_div]; congr 1; exact sum_comm
        have hleaf : ∀ ℓ ∈ t.leaves,
            ℓ.chanceWeight * (∏ j : Fin 2, activeSum (deviate μBar k
              (fun s ↦ ∏ u : I k, q_k u (s u))) j (ℓ.hist j)) * ℓ.loss k =
            (∑ r ∈ range T, ℓ.chanceWeight * (∏ j : Fin 2,
              activeSum (deviate (behavioralToMixed (b r ω)) k
                (fun s ↦ ∏ u : I k, q_k u (s u))) j (ℓ.hist j)) * ℓ.loss k) / (T : ℝ) := by
          intro ℓ _
          by_cases hk : k = 0
          · subst hk
            have hne : (1 : Fin 2) ≠ 0 := by decide
            rw [Fin.prod_univ_two]
            simp_rw [Fin.prod_univ_two, activeSum, deviate_same,
              deviate_of_ne μBar hne, deviate_of_ne _ hne]
            have h1 := hact_emp 1 (ℓ.hist 1); dsimp only [activeSum] at h1
            rw [h1]
            calc _ = (ℓ.chanceWeight * (∑ s : PureStrat I A 0,
                    if matchesHist (ℓ.hist 0) s then ∏ u : I 0, q_k u (s u) else 0) * ℓ.loss 0 *
                    ∑ r ∈ range T, ∑ s : PureStrat I A 1,
                      if matchesHist (ℓ.hist 1) s then behavioralToMixed (b r ω) 1 s else 0) /
                    (T : ℝ) := by ring
              _ = _ := by
                    congr 1; rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
          · have hk1 : k = 1 := by omega
            subst hk1
            have hne : (0 : Fin 2) ≠ 1 := by decide
            rw [Fin.prod_univ_two]
            simp_rw [Fin.prod_univ_two, activeSum, deviate_same,
              deviate_of_ne μBar hne, deviate_of_ne _ hne]
            have h0 := hact_emp 0 (ℓ.hist 0); dsimp only [activeSum] at h0
            rw [h0]
            calc _ = (ℓ.chanceWeight * (∑ s : PureStrat I A 1,
                    if matchesHist (ℓ.hist 1) s then ∏ u : I 1, q_k u (s u) else 0) * ℓ.loss 1 *
                    ∑ r ∈ range T, ∑ s : PureStrat I A 0,
                      if matchesHist (ℓ.hist 0) s then behavioralToMixed (b r ω) 0 s else 0) /
                    (T : ℝ) := by ring
              _ = _ := by
                    congr 1; rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
        have hL_sum : ∀ L : List (Leaf (Fin 2) I A), ∀ g : ℕ → Leaf (Fin 2) I A → ℝ,
            (L.map fun ℓ ↦ (∑ r ∈ range T, g r ℓ) / (T : ℝ)).sum =
              (∑ r ∈ range T, (L.map fun ℓ ↦ g r ℓ).sum) / (T : ℝ) := by
          intro L g; induction L with
          | nil => simp
          | cons ℓ L ih => simp [ih, sum_add_distrib, add_div]
        calc _ = (t.leaves.map fun ℓ ↦ (∑ r ∈ range T, ℓ.chanceWeight * (∏ j : Fin 2,
                activeSum (deviate (behavioralToMixed (b r ω)) k
                  (fun s ↦ ∏ u : I k, q_k u (s u))) j (ℓ.hist j)) * ℓ.loss k) / (T : ℝ)).sum :=
                by congr 1; exact List.map_congr_left hleaf
          _ = _ := hL_sum t.leaves _
      rw [hev_avg]
      have hdev_eq (r : ℕ) : evalMixed t (deviate (behavioralToMixed (b r ω)) k
            (fun s ↦ ∏ u : I k, q_k u (s u))) k =
          evalBehavioral t (Function.update (b r ω) k q_k) k :=
        evalMixed_deviate_behavioralToMixed_gen t hpr.1 (b r ω) (hb_mem r ω) k q_k hqk k
      simp_rw [hdev_eq, ← sub_div, ← sum_sub_distrib]
      exact hreg_k k q_k hqk
    have hbAvg_eq : evalBehavioral t bAvg i = evalMixed t μBar i := by
      rw [evalBehavioral_eq_leafSum, evalMixed_eq_leafSum]
      congr 1; refine List.map_congr_left fun ℓ hℓ ↦ ?_
      congr 2; exact Finset.prod_congr rfl fun j _ ↦
        histBehavWeight_kuhnBehavioral_eq t hpr.2.choose
          (fun ℓ hℓ k p q u a heq ↦ (hpr.2.choose_spec ℓ hℓ k u p q a heq).symm) μBar hμBar_mem hℓ j
    have hdev_eq : evalBehavioral t (Function.update bAvg i q) i =
        evalMixed t (deviate μBar i (fun s ↦ ∏ u : I i, q u (s u))) i :=
      evalBehavioral_update_kuhnBehavioral_gen t hpr μBar hμBar_mem i q hq
    have hbAvg_dev (k : Fin 2) :
        evalMixed t (deviate μBar k (fun s ↦ ∏ u : I k, bAvg k u (s u))) k =
          evalMixed t μBar k := by
      rw [evalMixed_eq_leafSum, evalMixed_eq_leafSum]
      congr 1; refine List.map_congr_left fun ℓ hℓ ↦ ?_
      congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj
        have hact : activeSum (deviate μBar j (fun s ↦ ∏ u : I j, bAvg j u (s u))) j
              (ℓ.hist j) = activeSum (behavioralToMixed bAvg) j (ℓ.hist j) := by
          simp [activeSum, behavioralToMixed, deviate_same]
        rw [hact, activeSum_behavioralToMixed_eq bAvg j
          (fun u ↦ (cfrAverageBehavioral_mem_simplex hpr.2.choose (fun r ↦ b r ω)
            (fun r ↦ hb_mem r ω) hT j u).2) (ℓ.hist j) (hpr.1 ℓ hℓ j)]
        exact histBehavWeight_kuhnBehavioral_eq t hpr.2.choose
          (fun ℓ hℓ k p q u a heq ↦ (hpr.2.choose_spec ℓ hℓ k u p q a heq).symm) μBar hμBar_mem hℓ j
      · simp only [activeSum]; exact sum_congr rfl fun s _ ↦ by rw [deviate_of_ne _ hj]
    have havg_zs : (∑ r ∈ range T, evalBehavioral t (b r ω) 0) / (T : ℝ) +
        (∑ r ∈ range T, evalBehavioral t (b r ω) 1) / (T : ℝ) = 0 := by
      rw [← add_div, ← sum_add_distrib]
      have h0 : ∑ r ∈ range T, (evalBehavioral t (b r ω) 0 + evalBehavioral t (b r ω) 1) = 0 :=
        sum_eq_zero fun r _ ↦ evalBehavioral_zeroSum_gen t hzs (b r ω)
      rw [h0, zero_div]
    have hμBar_zs : evalMixed t μBar 0 + evalMixed t μBar 1 = 0 := evalMixed_zeroSum_gen t hzs μBar
    have hgap_eq :
        ((∑ u : I 0, (2 * B) * Real.sqrt (Fintype.card (A 0 u) : ℝ)) / Real.sqrt T +
          (∑ _u : I 0, (1 : ℝ)) * (t_dev / (T : ℝ))) +
        ((∑ u : I 1, (2 * B) * Real.sqrt (Fintype.card (A 1 u) : ℝ)) / Real.sqrt T +
          (∑ _u : I 1, (1 : ℝ)) * (t_dev / (T : ℝ))) = gap := by
      dsimp only [gap]; rw [Fin.sum_univ_two, Fin.sum_univ_two, add_div, add_mul]; ring
    rw [hbAvg_eq, hdev_eq]
    by_cases hi : i = 0
    · subst hi
      have h0 := hreg_m 0 q hq
      have h1 := hreg_m 1 (bAvg 1) (fun u ↦ cfrAverageBehavioral_mem_simplex hpr.2.choose
        (fun r ↦ b r ω) (fun r ↦ hb_mem r ω) hT 1 u)
      rw [hbAvg_dev 1] at h1; linarith
    · have hi1 : i = 1 := by omega
      subst hi1
      have h1 := hreg_m 1 q hq
      have h0 := hreg_m 0 (bAvg 0) (fun u ↦ cfrAverageBehavioral_mem_simplex hpr.2.choose
        (fun r ↦ b r ω) (fun r ↦ hb_mem r ω) hT 0 u)
      rw [hbAvg_dev 0] at h0; linarith
  have hcomp : 1 - δ ≤ μ.real totalBadᶜ := by
    by_cases hm : MeasurableSet totalBad
    · rw [measureReal_compl hm, probReal_univ]; linarith
    · -- Wait: `bad p` is measurable because `d p` and `predictableVar` are measurable!
      have hbd_m (p : idx) : MeasurableSet (bad p) := by
        have hs_m : Measurable (fun ω ↦ ∑ r ∈ range T, d p r ω) :=
          Finset.measurable_sum _ fun r _ ↦ by
            have hb1 (c) : Measurable (fun ω ↦ b r ω p.1 p.2.1 c) :=
              ((hb_m r p.1 p.2.1 c).mono (ℱ.le r)).measurable
            have hc1 (c) : Measurable (fun ω ↦ cfActionLoss t p.1 (b r ω) p.2.1 c) :=
              ((hcf_m r p.1 p.2.1 c).mono (ℱ.le r)).measurable
            have hv1 (c) : Measurable (fun ω ↦ vHat r ω p.1 p.2.1 c) :=
              ((hv_m r p.1 p.2.1 c).mono (ℱ.le (r + 1))).measurable
            exact ((Finset.measurable_sum _ fun c _ ↦ (hb1 c).mul (hc1 c)).sub (hc1 p.2.2)).sub
              ((Finset.measurable_sum _ fun c _ ↦ (hb1 c).mul (hv1 c)).sub (hv1 p.2.2))
        have hv_m' : Measurable (predictableVar μ ℱ (d p) T) := by
          unfold predictableVar
          exact Finset.measurable_sum _ fun r _ ↦
            ((stronglyMeasurable_condExp (μ := μ) (m := ℱ r)
              (f := fun ω' ↦ (d p r ω') ^ 2)).mono (ℱ.le r)).measurable
        exact (measurableSet_le measurable_const hs_m).inter
          (measurableSet_le hv_m' measurable_const)
      have hvb_m : MeasurableSet varBad := MeasurableSet.iUnion fun p ↦ by
        have hv_m' : Measurable (predictableVar μ ℱ (d p) T) := by
          unfold predictableVar
          exact Finset.measurable_sum _ fun r _ ↦
            ((stronglyMeasurable_condExp (μ := μ) (m := ℱ r)
              (f := fun ω' ↦ (d p r ω') ^ 2)).mono (ℱ.le r)).measurable
        exact (measurableSet_le hv_m' measurable_const).compl
      exact absurd ((MeasurableSet.iUnion hbd_m).union hvb_m) hm
  exact hcomp.trans (measureReal_mono hgood_sub)

end MCCFR

end GameTree

end OptimizationDynamics.Game
