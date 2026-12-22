/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.Gossip
import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Extended Randomized Gossip: Almost-Sure Convergence and Asynchronous Clocks (`21.06`)

Complements `OptimizationDynamics.Convergence.Distributed.Gossip` (`[boyd2006]`) over an
arbitrary real Hilbert space `H` and product probability space `Measure.infinitePi`:

* **Almost-sure geometric gossip convergence** (`[boyd2006]`, Theorem 3 & Section II):
  `randomized_gossip_almost_sure_convergence` upgrades `randomized_gossip_expected_contraction`
  via Markov's inequality and the first Borel–Cantelli lemma (`measure_limsup_eq_zero`), proving
  both almost-sure exponential decay `consensusEnergy (gossipTrajectory e x₀ ω n) ≤ r ^ n`
  eventually for every `r ∈ (ρ, 1)` and almost-sure node-wise convergence
  `gossipTrajectory e x₀ ω n i → avgVec x₀`.
* **Asynchronous clock-model pairwise gossip** (`[boyd2006]`, Section II–III):
  `clockEdgePMF pNode P` models asynchronous node wake-ups with arbitrary activation distribution
  `pNode : PMF V` and row-stochastic neighbor-selection matrix `P : Matrix V V ℝ`;
  `async_clock_gossip_expected_contraction` proves expected geometric contraction
  `(1 - η * λ₂(G)) ^ n` when every edge of a connected graph `G` carries activation probability
  `(pNode i).toReal * P i j ≥ η > 0`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Matrix OptimizationDynamics
open OptimizationDynamics.Distributed
open scoped BigOperators ENNReal InnerProductSpace Topology

section GossipExtensions

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
private lemma gossipMatrix_isDS (u v : V) : IsDoublyStochastic (gossipMatrix u v) := by
  have hnn : ∀ i j, 0 ≤ gossipMatrix u v i j := fun i j ↦ by
    dsimp [gossipMatrix]; split_ifs <;> norm_num
  have hrow : ∀ i, ∑ j : V, gossipMatrix u v i j = 1 := fun i ↦ by
    by_cases huv : u = v
    · subst huv; simp [gossipMatrix]
    · by_cases hi : i = u ∨ i = v
      · rw [← sum_subset (subset_univ ({u, v} : Finset V)) fun j _ hj ↦ by
          simp only [mem_insert, mem_singleton, not_or] at hj
          have hne : i ≠ j := by rcases hi with rfl | rfl <;> tauto
          simp [gossipMatrix, huv, hi, hj.1, hj.2, hne]]
        rw [sum_pair huv]; simp [gossipMatrix, huv, hi]; norm_num
      · simp [gossipMatrix, huv, hi]
  refine ⟨⟨hnn, hrow⟩, fun j ↦ ?_⟩
  have hsym : ∀ i, gossipMatrix u v i j = gossipMatrix u v j i := fun i ↦ by
    dsimp [gossipMatrix]; split_ifs <;> tauto
  simp_rw [hsym]; exact hrow j

omit [Nonempty V] in
private lemma gossipMatrix_mix_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : V) (x : V → H) (i : V) :
    mixVec (gossipMatrix u v) x i =
      if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i := by
  dsimp [mixVec, gossipMatrix]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, or_self, ite_smul, zero_smul, sum_ite_eq, mem_univ]
    split_ifs with hiu
    · subst hiu; rw [← two_smul ℝ (x i), smul_smul]; norm_num
    · rw [one_smul]
  · by_cases hi : i = u ∨ i = v
    · rw [← sum_subset (subset_univ ({u, v} : Finset V)) fun j _ hj ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hj
        have hij : i ≠ j := by rcases hi with rfl | rfl <;> tauto
        simp [huv, hi, hj.1, hj.2, hij]]
      rw [sum_pair huv]; simp [huv, hi, smul_add]
    · have ht (j : V) :
          (if u = v then (if i = j then (1 : ℝ) else 0)
            else if (i = u ∨ i = v) ∧ (j = u ∨ j = v) then (1 / 2 : ℝ)
            else if i = j then 1 else 0) • x j = if i = j then x i else 0 := by
        by_cases hij : i = j
        · subst hij; simp [huv, hi]
        · simp [huv, hi, hij]
      simp_rw [ht]; simp [hi]

omit [Nonempty V] in
private lemma gossipMatrix_ce_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : V) (x : V → H) :
    consensusEnergy (mixVec (gossipMatrix u v) x) =
      consensusEnergy x - (1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by
  have havg : avgVec (mixVec (gossipMatrix u v) x) = avgVec x :=
    avgVec_mixVec (gossipMatrix_isDS u v).2 x
  simp only [consensusEnergy, havg, gossipMatrix_mix_eq]
  by_cases huv : u = v
  · subst huv
    simp only [or_self, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hiu
    · subst hiu; rw [← two_smul ℝ (x i), smul_smul]; norm_num
    · rfl
  · have hpair (a b : H) :
        ‖(1 / 2 : ℝ) • (a + b) - avgVec x‖ ^ 2 + ‖(1 / 2 : ℝ) • (a + b) - avgVec x‖ ^ 2 =
          ‖a - avgVec x‖ ^ 2 + ‖b - avgVec x‖ ^ 2 - (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
      have h1 : (1 / 2 : ℝ) • (a + b) - avgVec x =
          (1 / 2 : ℝ) • ((a - avgVec x) + (b - avgVec x)) := by module
      have h2 : a - b = (a - avgVec x) - (b - avgVec x) := by abel
      rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      linarith [parallelogram_law_with_norm ℝ (a - avgVec x) (b - avgVec x)]
    have hdiff : ∑ i : V,
        (‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2 -
          ‖x i - avgVec x‖ ^ 2) = -(1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by
      rw [← sum_subset (subset_univ ({u, v} : Finset V)) fun i _ hi ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [not_or.mpr hi]]
      rw [sum_pair huv]; simp only [true_or, or_true, ↓reduceIte]; linarith [hpair (x u) (x v)]
    calc ∑ i : V, ‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2
        = ∑ i : V, ‖x i - avgVec x‖ ^ 2 +
            ∑ i : V, (‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2 -
              ‖x i - avgVec x‖ ^ 2) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : V, ‖x i - avgVec x‖ ^ 2 - (1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by rw [hdiff]; ring

omit [Nonempty V] in
private lemma gossipTrajectory_avg_eq {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) (ω : ℕ → ι) (n : ℕ) :
    avgVec (gossipTrajectory e x₀ ω n) = avgVec x₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change avgVec (mixVec (gossipMatrix (e (ω n)).1 (e (ω n)).2)
      (gossipTrajectory e x₀ ω n)) = avgVec x₀
    rw [avgVec_mixVec (gossipMatrix_isDS _ _).2, ih]

omit [Nonempty V] in
private lemma gossipTrajectory_ce_le {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) (ω : ℕ → ι) (n : ℕ) :
    consensusEnergy (gossipTrajectory e x₀ ω n) ≤ consensusEnergy x₀ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hg : gossipTrajectory e x₀ ω (n + 1) =
        mixVec (gossipMatrix (e (ω n)).1 (e (ω n)).2) (gossipTrajectory e x₀ ω n) := rfl
    rw [hg, gossipMatrix_ce_eq]
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (sq_nonneg ‖gossipTrajectory e x₀ ω n (e (ω n)).1 -
        gossipTrajectory e x₀ ω n (e (ω n)).2‖)]

omit [Nonempty V] in
private lemma gossipTrajectory_ce_measurable {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (i0 : ι) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) (n : ℕ) :
    Measurable (fun ω : ℕ → ι ↦ consensusEnergy (gossipTrajectory e x₀ ω n)) := by
  let := Fintype.ofFinite ι
  have hfin : Measurable (fun u : Fin n → ι ↦
      consensusEnergy (gossipTrajectory e x₀ (fun k ↦
        if h : k < n then u ⟨k, h⟩ else i0) n)) :=
    measurable_of_finite _
  have hproj : Measurable (fun ω : ℕ → ι ↦ fun k : Fin n ↦ ω k.val) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.val
  have hfun : (fun ω : ℕ → ι ↦ consensusEnergy (gossipTrajectory e x₀ ω n)) =
      (fun u : Fin n → ι ↦ consensusEnergy (gossipTrajectory e x₀ (fun k ↦
        if h : k < n then u ⟨k, h⟩ else i0) n)) ∘
      (fun ω : ℕ → ι ↦ fun k : Fin n ↦ ω k.val) := funext fun ω ↦ by
    have heq : ∀ m ≤ n, gossipTrajectory e x₀ (fun k ↦
          if h : k < n then ω k else i0) m =
        gossipTrajectory e x₀ ω m := fun m hm ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hlt : m < n := Nat.lt_of_succ_le hm
        change mixVec (gossipMatrix
            (e (if h : m < n then ω m else i0)).1
            (e (if h : m < n then ω m else i0)).2)
          (gossipTrajectory e x₀ (fun k ↦ if h : k < n then ω k else i0) m) = _
        simp only [hlt, ↓reduceDIte, ih hlt.le]; rfl
    exact congrArg consensusEnergy (heq n le_rfl).symm
  rw [hfun]; exact hfin.comp hproj

/-- **Almost-sure geometric randomized gossip convergence (`21.06`, [boyd2006], Theorem 3).**
On the infinite product space `Measure.infinitePi (fun _ ↦ p.toMeasure)` over an arbitrary real
Hilbert space `H`, if the expected gossip matrix `expectedGossipMatrix p e` has spectral mixing
factor `ρ ∈ [0, 1)`, then:
1. for every `r ∈ (ρ, 1)`, almost surely `consensusEnergy (gossipTrajectory e x₀ ω n) ≤ r ^ n`
   eventually as `n → ∞`, and
2. almost surely every node converges to the exact initial network average:
   `∀ i, Tendsto (fun n ↦ gossipTrajectory e x₀ ω n i) atTop (nhds (avgVec x₀))`.

This formalization differs from [boyd2006] Theorem 3 by deriving almost-sure exponential decay
directly from `randomized_gossip_expected_contraction`, Markov's inequality, and the first
Borel–Cantelli lemma on `Measure.infinitePi` over an arbitrary real Hilbert space `H`. -/
@[main_result, cite boyd2006 "Theorem 3, almost-sure geometric convergence of randomized gossip"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := almostSure)
    (rate := "Almost-sure consensus energy ≤ rⁿ eventually for every r ∈ (ρ, 1)")]
theorem randomized_gossip_almost_sure_convergence {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : PMF ι) (e : ι → V × V) {ρ : ℝ}
    (hGap : HasSpectralMixingGap (expectedGossipMatrix p e) ρ)
    (x₀ : V → H) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    (∀ r : ℝ, ρ < r → r < 1 →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, consensusEnergy (gossipTrajectory e x₀ ω n) ≤ r ^ n) ∧
    (∀ᵐ ω ∂μ, ∀ i : V,
      Tendsto (fun n ↦ gossipTrajectory e x₀ ω n i) atTop (nhds (avgVec x₀))) := by
  intro μ
  have hρ_nn : 0 ≤ ρ := hGap.2.2.1
  have hρ_lt : ρ < 1 := hGap.2.2.2.1
  have hge_as : ∀ r : ℝ, ρ < r → r < 1 →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, consensusEnergy (gossipTrajectory e x₀ ω n) ≤ r ^ n := by
    intro r hr_gt _
    have hr_pos : 0 < r := lt_of_le_of_lt hρ_nn hr_gt
    let s : ℕ → Set (ℕ → ι) := fun n ↦ {ω | r ^ n < consensusEnergy (gossipTrajectory e x₀ ω n)}
    have hmarkov : ∀ n : ℕ, μ (s n) ≤ ENNReal.ofReal ((ρ / r) ^ n * consensusEnergy x₀) := by
      intro n
      obtain ⟨i0, _⟩ := p.support_nonempty
      have hint : Integrable (fun ω ↦ consensusEnergy (gossipTrajectory e x₀ ω n)) μ :=
        Integrable.of_bound (gossipTrajectory_ce_measurable i0 e x₀ n).aestronglyMeasurable
          (consensusEnergy x₀) (ae_of_all μ fun ω ↦ by
            have hnn : 0 ≤ consensusEnergy (gossipTrajectory e x₀ ω n) :=
              sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.norm_of_nonneg hnn]
            exact gossipTrajectory_ce_le e x₀ ω n)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun ω ↦ sum_nonneg (s := univ) fun _ _ ↦ sq_nonneg _) hint (r ^ n)
      have hexp := randomized_gossip_expected_contraction p e hGap x₀ n
      have hreal : (μ (s n)).toReal ≤ (ρ / r) ^ n * consensusEnergy x₀ := by
        have h1 : (μ (s n)).toReal ≤
            (μ {ω | r ^ n ≤ consensusEnergy (gossipTrajectory e x₀ ω n)}).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ (h : r ^ n < _) ↦ le_of_lt h)
        have h2 : r ^ n * (μ {ω | r ^ n ≤ consensusEnergy (gossipTrajectory e x₀ ω n)}).toReal ≤
            ρ ^ n * consensusEnergy x₀ := hmk.trans hexp
        have h3 := div_le_div_of_nonneg_right h2 (pow_pos hr_pos n).le
        rw [mul_div_cancel_left₀ _ (pow_pos hr_pos n).ne'] at h3
        exact h1.trans (h3.trans_eq (by rw [div_pow]; ring))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s n))]
      exact ENNReal.ofReal_le_ofReal hreal
    have htsum : ∑' n : ℕ, μ (s n) ≠ ∞ := by
      have hratio_nn : 0 ≤ ρ / r := div_nonneg hρ_nn hr_pos.le
      have hratio_lt : ρ / r < 1 := (div_lt_one hr_pos).mpr hr_gt
      have hce_nn : 0 ≤ consensusEnergy x₀ := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsumm : Summable (fun n : ℕ ↦ (ρ / r) ^ n * consensusEnergy x₀) :=
        (summable_geometric_of_lt_one hratio_nn hratio_lt).mul_right _
      have hle := ENNReal.tsum_le_tsum hmarkov
      have hfin : ∑' n : ℕ, ENNReal.ofReal ((ρ / r) ^ n * consensusEnergy x₀) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (pow_nonneg hratio_nn n) hce_nn)
          hsumm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hle
    have hbc : μ (limsup s atTop) = 0 := measure_limsup_atTop_eq_zero htsum
    have hae : ∀ᵐ ω ∂μ, ω ∉ limsup s atTop :=
      ae_iff.mpr (by
        have hset : {a | ¬a ∉ limsup s atTop} = limsup s atTop := by ext a; simp
        rwa [hset])
    filter_upwards [hae] with ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    filter_upwards [hω] with n hn
    exact le_of_not_gt hn
  refine ⟨hge_as, ?_⟩
  let r₀ : ℝ := (ρ + 1) / 2
  filter_upwards [hge_as r₀ (by dsimp [r₀]; linarith) (by dsimp [r₀]; linarith)] with ω hω i
  have hpow : Tendsto (fun n : ℕ ↦ r₀ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [r₀]; linarith) (by dsimp [r₀]; linarith)
  have hce0 : Tendsto (fun n : ℕ ↦ consensusEnergy (gossipTrajectory e x₀ ω n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hω
  have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖gossipTrajectory e x₀ ω n i - avgVec x₀‖ ^ 2)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hce0
      (fun _ ↦ sq_nonneg _) fun n ↦ by
        rw [← gossipTrajectory_avg_eq e x₀ ω n]
        exact single_le_sum (fun j _ ↦ sq_nonneg ‖gossipTrajectory e x₀ ω n j -
          avgVec (gossipTrajectory e x₀ ω n)‖) (mem_univ i)
  have hnorm0 : Tendsto (fun n : ℕ ↦ ‖gossipTrajectory e x₀ ω n i - avgVec x₀‖)
      atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

/-- Edge-selection PMF induced by an asynchronous Poisson-clock gossip model (`[boyd2006]`):
node `i` wakes up with probability `pNode i` and picks neighbor `j` with probability `P i j`,
where `P` is row-stochastic. -/
def clockEdgePMF (pNode : PMF V) {P : Matrix V V ℝ} (hP : IsRowStochastic P) :
    PMF (V × V) :=
  PMF.ofFintype (fun e ↦ pNode e.1 * ENNReal.ofReal (P e.1 e.2)) (by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : V, ∑ j : V, pNode i * ENNReal.ofReal (P i j) = pNode i := fun i ↦ by
      rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hP.1 i j), hP.2 i,
        ENNReal.ofReal_one, mul_one]
    simp_rw [hinner]
    simpa only [tsum_fintype] using pNode.tsum_coe)

/-- Hilbert-space Rayleigh quotient / Poincaré inequality for the combinatorial graph Laplacian:
`2 λ₂(G) consensusEnergy z ≤ ∑ i, ∑ j, 1_{G.Adj i j} ‖z i - z j‖²`. -/
private lemma laplacian_hilbert_poincare (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (z : V → H) :
    2 * algebraicConnectivity G * consensusEnergy z ≤
      ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ‖z i - z j‖ ^ 2 := by
  let lmax := laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩
  have hlmax_nn : 0 ≤ lmax := (laplacian_eigenvalues_nonneg G).1 _
  let α : ℝ := 1 / (1 + lmax)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α * lmax < 2 := by
    have : α * lmax = lmax / (1 + lmax) := by dsimp [α]; ring
    rw [this, div_lt_iff₀ (by positivity)]; linarith
  have hGap := laplacian_mixing_spectral_gap G hV hconn hα_pos hα_lt
  let W := laplacianMixingMatrix G α
  let dz : V → H := fun i ↦ z i - avgVec z
  have hsum0 : ∑ i : V, dz i = 0 := sum_sub_avgVec z
  have hspec : algebraicConnectivity G * consensusEnergy z ≤
      ∑ i : V, ⟪dz i, mixVec (G.lapMatrix ℝ) dz i⟫_ℝ := by
    have hL_eq : ∀ i, mixVec (G.lapMatrix ℝ) dz i = α⁻¹ • (dz i - mixVec W dz i) := fun i ↦ by
      simp only [W, laplacianMixingMatrix, mixVec, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul,
        sum_ite_eq, mem_univ, ↓reduceIte, sub_sub_cancel]
      rw [smul_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [smul_smul, inv_mul_cancel_left₀ hα_pos.ne']
    simp_rw [hL_eq, inner_smul_right, inner_sub_right, ← mul_sum, sum_sub_distrib]
    have hcs : ∑ i : V, ⟪dz i, mixVec W dz i⟫_ℝ ≤
        max (1 - α * algebraicConnectivity G) (α * lmax - 1) * consensusEnergy z := by
      have h1 : (∑ i : V, ⟪dz i, mixVec W dz i⟫_ℝ) ^ 2 ≤
          consensusEnergy z * ∑ i : V, ‖mixVec W dz i‖ ^ 2 := by
        have ha : ∑ i : V, ⟪dz i, mixVec W dz i⟫_ℝ ≤
            ∑ i : V, ‖dz i‖ * ‖mixVec W dz i‖ :=
          sum_le_sum fun i _ ↦ real_inner_le_norm _ _
        by_cases hnn : 0 ≤ ∑ i : V, ⟪dz i, mixVec W dz i⟫_ℝ
        · exact (pow_le_pow_left₀ hnn ha 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖dz i‖) (fun i ↦ ‖mixVec W dz i‖))
        · exfalso; apply hnn
          have hW_quad := sum_inner_mixVec_spectralMatrix W hGap.1 id dz dz
          have hid : spectralMatrix W hGap.1 id = W :=
            (spectralMatrix_eq_of_mulVec_basis hGap.1 id fun c ↦
              hGap.1.mulVec_eigenvectorBasis c).symm
          rw [hid] at hW_quad; rw [hW_quad]
          refine sum_nonneg fun a _ ↦ ?_
          rw [real_inner_self_eq_norm_sq]
          refine mul_nonneg ?_ (sq_nonneg _)
          have hL := G.isHermitian_lapMatrix (R := ℝ)
          let b := hGap.1.eigenvectorBasis
          let v : V → ℝ := (b a).ofLp
          have hv_norm : ∑ i : V, v i ^ 2 = 1 := by
            have hn := b.orthonormal.1 a
            rw [EuclideanSpace.norm_eq] at hn
            have hsq := congrArg (· ^ 2) hn
            rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
            simpa only [Real.norm_eq_abs, sq_abs] using hsq
          have hW_quad : ∑ i : V, v i * (W *ᵥ v) i = hGap.1.eigenvalues a := by
            rw [hGap.1.mulVec_eigenvectorBasis a]
            simp only [Pi.smul_apply, smul_eq_mul]
            have : ∑ i : V, v i * (hGap.1.eigenvalues a * v i) =
                hGap.1.eigenvalues a * ∑ i : V, v i ^ 2 := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
            rw [this, hv_norm, mul_one]
          have hL_quad : ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i ≤ lmax := by
            have hsp := sum_inner_mixVec_spectralMatrix (G.lapMatrix ℝ) hL id v v
            have hid : spectralMatrix (G.lapMatrix ℝ) hL id = G.lapMatrix ℝ :=
              (spectralMatrix_eq_of_mulVec_basis hL id fun c ↦
                hL.mulVec_eigenvectorBasis c).symm
            rw [hid] at hsp
            have hlhs : ∑ i : V, ⟪v i, mixVec (G.lapMatrix ℝ) v i⟫_ℝ =
                ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i :=
              sum_congr rfl fun i _ ↦ by
                simp only [mixVec, mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
                  smul_eq_mul]; ring
            rw [← hlhs, hsp]
            calc ∑ c : V, id (hL.eigenvalues c) *
                    ⟪basisCoeff hL.eigenvectorBasis v c, basisCoeff hL.eigenvectorBasis v c⟫_ℝ
                = ∑ c : V, hL.eigenvalues c * (basisCoeff hL.eigenvectorBasis v c) ^ 2 :=
                  sum_congr rfl fun c _ ↦ by
                    simp only [id_eq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
              _ ≤ ∑ c : V, lmax * (basisCoeff hL.eigenvectorBasis v c) ^ 2 :=
                  sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (by
                    have hmax : lmax = hL.eigenvalues₀ ⟨0, by omega⟩ := by
                      change hL.eigenvalues₀ ⟨Fintype.card V - 1 - (Fintype.card V - 1), _⟩ =
                        hL.eigenvalues₀ ⟨0, _⟩
                      exact congrArg hL.eigenvalues₀ (Fin.ext (Nat.sub_self _))
                    rw [hmax]; dsimp only [IsHermitian.eigenvalues]
                    exact hL.eigenvalues₀_antitone (Fin.zero_le _))
                    (sq_nonneg _)
              _ = lmax * ∑ c : V, ‖basisCoeff hL.eigenvectorBasis v c‖ ^ 2 := by
                  rw [← mul_sum]
                  exact congrArg (lmax * ·) (sum_congr rfl fun _ _ ↦ by
                    rw [Real.norm_eq_abs, sq_abs])
              _ = lmax * ∑ i : V, v i ^ 2 := by
                  simp only [basisCoeff]
                  rw [sum_norm_sq_eq_basis_sum hL.eigenvectorBasis v]
                  exact congrArg (lmax * ·) (sum_congr rfl fun _ _ ↦ by
                    rw [Real.norm_eq_abs, sq_abs])
              _ = lmax := by rw [hv_norm, mul_one]
          have hrel : ∑ i : V, v i * (W *ᵥ v) i =
              (∑ i : V, v i ^ 2) - α * ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i := by
            simp only [W, laplacianMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec,
              Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, mul_sum]
            congr 1
            · exact sum_congr rfl fun _ _ ↦ by ring
            · exact sum_congr rfl fun _ _ ↦ by ring
          have hαl : α * lmax ≤ 1 := by
            dsimp [α]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
          calc (0 : ℝ)
              ≤ 1 - α * lmax := by linarith only [hαl]
            _ ≤ 1 - α * ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i :=
                sub_le_sub_left (mul_le_mul_of_nonneg_left hL_quad hα_pos.le) 1
            _ = (∑ i : V, v i ^ 2) - α * ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i := by rw [hv_norm]
            _ = ∑ i : V, v i * (W *ᵥ v) i := hrel.symm
            _ = hGap.1.eigenvalues a := hW_quad
      have hsq : (∑ i : V, ⟪dz i, mixVec W dz i⟫_ℝ) ^ 2 ≤
          (max (1 - α * algebraicConnectivity G) (α * lmax - 1) * consensusEnergy z) ^ 2 := by
        calc _ ≤ consensusEnergy z * ∑ i : V, ‖mixVec W dz i‖ ^ 2 := h1
          _ ≤ consensusEnergy z *
                (max (1 - α * algebraicConnectivity G) (α * lmax - 1) ^ 2 * consensusEnergy z) :=
              mul_le_mul_of_nonneg_left (hGap.hilbert_contraction hsum0)
                (sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = _ := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg hGap.2.2.1 (sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hmax_eq : max (1 - α * algebraicConnectivity G) (α * lmax - 1) =
        1 - α * algebraicConnectivity G := by
      have h1 : α * lmax - 1 ≤ 0 := by
        have : α * lmax ≤ 1 := by
          dsimp [α]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
        linarith
      have h2 : 0 ≤ 1 - α * algebraicConnectivity G := by
        have hle : algebraicConnectivity G ≤ lmax := by
          simp only [algebraicConnectivity, hV, ↓reduceDIte]
          exact laplacianEigenvaluesAsc_monotone G (by change 1 ≤ Fintype.card V - 1; omega)
        have h1' : α * algebraicConnectivity G ≤ α * lmax :=
          mul_le_mul_of_nonneg_left hle hα_pos.le
        have h2' : α * lmax ≤ 1 := by
          dsimp [α]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
        linarith
      exact max_eq_left (h1.trans h2)
    rw [hmax_eq] at hcs
    have hself : ∑ i : V, ⟪dz i, dz i⟫_ℝ = consensusEnergy z :=
      sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _
    rw [hself] at ⊢
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hcs (consensusEnergy z))
      (inv_nonneg.mpr hα_pos.le)
    have hrew : α⁻¹ * (consensusEnergy z - (1 - α * algebraicConnectivity G) * consensusEnergy z) =
        algebraicConnectivity G * consensusEnergy z := by field_simp [hα_pos.ne']; ring
    linarith only [hm, hrew]
  have hlap_eq : 2 * ∑ i : V, ⟪dz i, mixVec (G.lapMatrix ℝ) dz i⟫_ℝ =
      ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ‖z i - z j‖ ^ 2 := by
    have hLdz : ∀ i : V, mixVec (G.lapMatrix ℝ) dz i =
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • (dz i - dz j) := fun i ↦ by
      simp only [mixVec, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, sub_smul, sum_sub_distrib,
        ite_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]
      have hdeg : (G.degree i : ℝ) • dz i = ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • dz i := by
        rw [← sum_smul]; congr 1
        rw [sum_boole, ← G.card_neighborFinset_eq_degree]
        exact congrArg (fun s : Finset V ↦ (s.card : ℝ))
          (by ext j; simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset])
      rw [hdeg, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ by split_ifs <;> simp [sub_eq_add_neg]
    simp_rw [hLdz, inner_sum, inner_smul_right]
    have hswap : ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ⟪dz i, dz i - dz j⟫_ℝ =
        ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ⟪dz j, dz j - dz i⟫_ℝ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      simp [G.adj_comm]
    calc 2 * ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ⟪dz i, dz i - dz j⟫_ℝ
        = (∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ⟪dz i, dz i - dz j⟫_ℝ) +
            ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ⟪dz j, dz j - dz i⟫_ℝ := by
          rw [← hswap]; ring
      _ = ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ‖dz i - dz j‖ ^ 2 := by
          simp_rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          rw [← mul_add]; congr 1
          rw [show ⟪dz j, dz j - dz i⟫_ℝ = -⟪dz j, dz i - dz j⟫_ℝ by
            rw [← inner_neg_right]; exact congrArg (⟪dz j, ·⟫_ℝ) (by abel)]
          rw [← sub_eq_add_neg, ← inner_sub_left, real_inner_self_eq_norm_sq]
      _ = ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ‖z i - z j‖ ^ 2 := by
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          congr 2; dsimp only [dz]; abel
  linarith only [hspec, hlap_eq]

/-- **Asynchronous clock-model pairwise gossip contraction (`21.06`, [boyd2006], Section II–III).**
In the asynchronous Poisson-clock gossip model where node `i` wakes up with probability `pNode i`
and contacts neighbor `j` with row-stochastic probability `P i j`, if every edge of a connected
graph `G` carries activation probability `(pNode i).toReal * P i j ≥ η > 0`, then the expected
squared consensus energy contracts at explicit rate `(1 - η * λ₂(G)) ^ n`.

This formalization differs from [boyd2006] Sections II–III by expressing the asynchronous clock
model directly via the induced edge distribution `clockEdgePMF pNode hP` on `Measure.infinitePi`
over an arbitrary real Hilbert space `H`. -/
@[main_result, cite boyd2006 "Sections II-III, asynchronous clock-model gossip contraction"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := inExpectation)
    (rate := "Expected squared consensus factor (1 − η λ₂(G))ⁿ under clock activation")]
theorem async_clock_gossip_expected_contraction
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (pNode : PMF V) {P : Matrix V V ℝ} (hP : IsRowStochastic P)
    {η : ℝ} (hη_pos : 0 < η)
    (hEdge_lb : ∀ i j : V, G.Adj i j → η ≤ (pNode i).toReal * P i j)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace (V × V)] [MeasurableSingletonClass (V × V)]
    (x₀ : V → H) (n : ℕ) :
    let p := clockEdgePMF pNode hP
    let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    ∫ ω, consensusEnergy (gossipTrajectory id x₀ ω n) ∂μ ≤
      (1 - η * algebraicConnectivity G) ^ n * consensusEnergy x₀ := by
  intro p μ
  have hp_sum : ∑ a : V × V, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
    rw [show ∑ a : V × V, p a = 1 by simpa [tsum_fintype] using p.tsum_coe, ENNReal.toReal_one]
  have hp_toReal : ∀ a : V × V, (p a).toReal = (pNode a.1).toReal * P a.1 a.2 := fun a ↦ by
    simp [p, clockEdgePMF, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.1 a.1 a.2)]
  have h1_sub_nn : 0 ≤ 1 - η * algebraicConnectivity G := by
    have hL := G.isHermitian_lapMatrix (R := ℝ)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i2 : V := e ⟨Fintype.card V - 1 - 1, by omega⟩
    let v : V → ℝ := (hL.eigenvectorBasis i2).ofLp
    have hlam_eq : algebraicConnectivity G = hL.eigenvalues i2 := by
      simp only [algebraicConnectivity, hV, ↓reduceDIte, laplacianEigenvaluesAsc,
        IsHermitian.eigenvalues, i2, e]
      rw [Equiv.symm_apply_apply]
    have hv_norm : ∑ i : V, v i ^ 2 = 1 := by
      have hn := hL.eigenvectorBasis.orthonormal.1 i2
      rw [EuclideanSpace.norm_eq] at hn
      have hsq := congrArg (· ^ 2) hn
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hv_ce : consensusEnergy v = 1 := by
      have hv_sum : ∑ i : V, v i = 0 := by
        have hvL : G.lapMatrix ℝ *ᵥ v = hL.eigenvalues i2 • v := hL.mulVec_eigenvectorBasis i2
        have hlam_pos : 0 < hL.eigenvalues i2 := by
          rw [← hlam_eq]
          exact (algebraic_connectivity_pos_iff_connected G hV).mpr hconn
        have h0 : ∑ i : V, (G.lapMatrix ℝ *ᵥ v) i = 0 := by
          simp only [mulVec, dotProduct]; rw [sum_comm]
          refine sum_eq_zero fun j _ ↦ ?_
          rw [← sum_mul, show ∑ i : V, G.lapMatrix ℝ i j = 0 by
            simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, sum_sub_distrib,
              sum_ite_eq', mem_univ, ↓reduceIte]
            have hcnt : ∑ i : V, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree j : ℝ) := by
              rw [sum_boole, ← G.card_neighborFinset_eq_degree]
              exact congrArg (fun s : Finset V ↦ (s.card : ℝ))
                (by ext i; simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset,
                  G.adj_comm])
            rw [hcnt, sub_self], zero_mul]
        rw [hvL] at h0; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h0
        exact (mul_eq_zero.mp h0).resolve_left hlam_pos.ne'
      simp [consensusEnergy, avgVec, hv_sum, hv_norm]
    have hquad_drop : η * algebraicConnectivity G * consensusEnergy v ≤
        (1 / 2 : ℝ) * ∑ a : V × V, (p a).toReal * ‖v a.1 - v a.2‖ ^ 2 := by
      have hLquad : 2 * ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i =
          ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (v i - v j) ^ 2 := by
        have hLdz : ∀ i : V, (G.lapMatrix ℝ *ᵥ v) i =
            ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (v i - v j) := fun i ↦ by
          simp only [mulVec, dotProduct, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
            sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
          have hdeg : (G.degree i : ℝ) * v i =
              ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v i := by
            rw [← sum_mul]; congr 1
            rw [sum_boole, ← G.card_neighborFinset_eq_degree]
            exact congrArg (fun s : Finset V ↦ (s.card : ℝ))
              (by ext j; simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset])
          rw [hdeg, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        simp_rw [hLdz]
        have hmul : ∀ i : V,
            v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (v i - v j) =
              ∑ j : V, v i * ((if G.Adj i j then (1 : ℝ) else 0) * (v i - v j)) :=
          fun i ↦ mul_sum ..
        simp_rw [hmul]
        have hswap :
            ∑ i : V, ∑ j : V, v i * ((if G.Adj i j then (1 : ℝ) else 0) * (v i - v j)) =
              ∑ i : V, ∑ j : V, v j * ((if G.Adj i j then (1 : ℝ) else 0) * (v j - v i)) := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]
        rw [show 2 * ∑ i : V, ∑ j : V, v i * ((if G.Adj i j then (1 : ℝ) else 0) * (v i - v j)) =
            (∑ i : V, ∑ j : V, v i * ((if G.Adj i j then (1 : ℝ) else 0) * (v i - v j))) +
            ∑ i : V, ∑ j : V, v j * ((if G.Adj i j then (1 : ℝ) else 0) * (v j - v i)) by
              rw [← hswap]; ring]
        simp_rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      have hlam_val : ∑ i : V, v i * (G.lapMatrix ℝ *ᵥ v) i = algebraicConnectivity G := by
        rw [hlam_eq, hL.mulVec_eigenvectorBasis]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show ∑ i : V, v i * (hL.eigenvalues i2 * v i) =
          hL.eigenvalues i2 * ∑ i : V, v i ^ 2 by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
          hv_norm, mul_one]
      rw [hv_ce, mul_one, ← hlam_val]
      have hcomp : η * ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (v i - v j) ^ 2 ≤
          ∑ a : V × V, (p a).toReal * ‖v a.1 - v a.2‖ ^ 2 := by
        rw [mul_sum, Fintype.sum_prod_type]
        refine sum_le_sum fun i _ ↦ ?_
        rw [mul_sum]
        refine sum_le_sum fun j _ ↦ ?_
        rw [hp_toReal (i, j), Real.norm_eq_abs, sq_abs]
        by_cases hadj : G.Adj i j
        · simp only [hadj, ↓reduceIte, one_mul]
          exact mul_le_mul_of_nonneg_right (hEdge_lb i j hadj) (sq_nonneg _)
        · simp only [hadj, ↓reduceIte, zero_mul, mul_zero]
          exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hP.1 i j)) (sq_nonneg _)
      have hm1 := congrArg (fun t ↦ (η / 2) * t) hLquad
      have hm2 := mul_le_mul_of_nonneg_left hcomp (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      linarith only [hm1, hm2]
    have hdrop : consensusEnergy v - (1 / 2 : ℝ) * ∑ a : V × V, (p a).toReal * ‖v a.1 - v a.2‖ ^ 2 =
        ∑ a : V × V, (p a).toReal * consensusEnergy (mixVec (gossipMatrix a.1 a.2) v) := by
      simp_rw [gossipMatrix_ce_eq, mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, one_mul, mul_sum]
      congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ ∑ a : V × V, (p a).toReal * consensusEnergy (mixVec (gossipMatrix a.1 a.2) v) :=
      sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← hdrop] at hnn; rw [hv_ce] at hquad_drop hnn
    linarith only [hquad_drop, hnn]
  have hstep_dec : ∀ z : V → H,
      ∑ a : V × V, (p a).toReal * consensusEnergy (mixVec (gossipMatrix a.1 a.2) z) ≤
        (1 - η * algebraicConnectivity G) * consensusEnergy z := fun z ↦ by
    have hpair_drop :
        ∑ a : V × V, (p a).toReal * consensusEnergy (mixVec (gossipMatrix a.1 a.2) z) =
        consensusEnergy z - (1 / 2 : ℝ) * ∑ a : V × V, (p a).toReal * ‖z a.1 - z a.2‖ ^ 2 := by
      simp_rw [gossipMatrix_ce_eq, mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, one_mul, mul_sum]
      congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    have hray := laplacian_hilbert_poincare G hV hconn z
    have hcomp : η * ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ‖z i - z j‖ ^ 2 ≤
        ∑ a : V × V, (p a).toReal * ‖z a.1 - z a.2‖ ^ 2 := by
      rw [mul_sum, Fintype.sum_prod_type]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [hp_toReal (i, j)]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte, one_mul]
        exact mul_le_mul_of_nonneg_right (hEdge_lb i j hadj) (sq_nonneg _)
      · simp only [hadj, ↓reduceIte, zero_mul, mul_zero]
        exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hP.1 i j)) (sq_nonneg _)
    linarith only [hpair_drop, mul_le_mul_of_nonneg_left hray hη_pos.le, hcomp]
  have hrec := le_pow_mul_of_le_mul
    (u := fun k ↦ ∫ ω, consensusEnergy (gossipTrajectory id x₀ ω k) ∂μ) h1_sub_nn (fun k ↦ by
      have hstep : ∫ ω, consensusEnergy (gossipTrajectory id x₀ ω (k + 1)) ∂μ =
          ∫ ω, ∑ a : V × V, (p a).toReal *
            consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k)) ∂μ := by
        let d0 : V × V := Classical.arbitrary _
        let pref (u : Fin k → V × V) : ℕ → V × V := fun m ↦ if h : m < k then u ⟨m, h⟩ else d0
        have aux : ∀ (ω : ℕ → V × V) (m : ℕ), m ≤ k →
            gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) m = gossipTrajectory id x₀ ω m :=
          fun ω m hm ↦ by
            induction m with
            | zero => rfl
            | succ m ih =>
              have hlt : m < k := Nat.lt_of_succ_le hm
              have h1 : gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) (m + 1) =
                  mixVec (gossipMatrix (pref (ω ∘ Fin.val) m).1 (pref (ω ∘ Fin.val) m).2)
                    (gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) m) := rfl
              have h2 : gossipTrajectory id x₀ ω (m + 1) =
                  mixVec (gossipMatrix (ω m).1 (ω m).2) (gossipTrajectory id x₀ ω m) := rfl
              have hp : pref (ω ∘ Fin.val) m = ω m := by dsimp [pref]; simp [hlt]
              rw [h1, h2, hp, ih hlt.le]
        let g : (Fin k → V × V) → V × V → ℝ := fun u a ↦
          consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ (pref u) k))
        have hh := integral_infinitePi_finPrefix_step (fun _ ↦ p) k g
        have heq_l : (fun ω : ℕ → V × V ↦ g (ω ∘ Fin.val) (ω k)) =
            fun ω ↦ consensusEnergy (gossipTrajectory id x₀ ω (k + 1)) := funext fun ω ↦ by
          dsimp only [g]; rw [aux ω k le_rfl]; rfl
        have heq_r : (fun ω : ℕ → V × V ↦ ∑ a : V × V, (p a).toReal • g (ω ∘ Fin.val) a) =
            fun ω ↦ ∑ a : V × V, (p a).toReal * consensusEnergy
              (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k)) := funext fun ω ↦
          sum_congr rfl fun a _ ↦ by dsimp only [g]; rw [smul_eq_mul, aux ω k le_rfl]
        rwa [heq_l, heq_r] at hh
      rw [hstep]
      have hmeas_sum : Measurable (fun ω : ℕ → V × V ↦ ∑ a : V × V, (p a).toReal *
          consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k))) :=
        Finset.measurable_sum univ fun a _ ↦ measurable_const.mul <| by
          let d0 : V × V := Classical.arbitrary _
          let pref (u : Fin k → V × V) : ℕ → V × V := fun m ↦ if h : m < k then u ⟨m, h⟩ else d0
          have hfin : Measurable (fun u : Fin k → V × V ↦
              consensusEnergy (mixVec (gossipMatrix a.1 a.2)
                (gossipTrajectory id x₀ (pref u) k))) := measurable_of_finite _
          have hproj : Measurable (fun ω : ℕ → V × V ↦ fun m : Fin k ↦ ω m.val) :=
            Measurable.of_eval fun m ↦ measurable_pi_apply m.val
          have hfun : (fun ω : ℕ → V × V ↦
                consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k))) =
              (fun u : Fin k → V × V ↦
                consensusEnergy (mixVec (gossipMatrix a.1 a.2)
                  (gossipTrajectory id x₀ (pref u) k))) ∘
              (fun ω : ℕ → V × V ↦ fun m : Fin k ↦ ω m.val) := funext fun ω ↦ by
            congr 2
            have aux : ∀ m ≤ k, gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) m =
                gossipTrajectory id x₀ ω m := fun m hm ↦ by
              induction m with
              | zero => rfl
              | succ m ih =>
                have hlt : m < k := Nat.lt_of_succ_le hm
                have h1 : gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) (m + 1) =
                    mixVec (gossipMatrix (pref (ω ∘ Fin.val) m).1 (pref (ω ∘ Fin.val) m).2)
                      (gossipTrajectory id x₀ (pref (ω ∘ Fin.val)) m) := rfl
                have h2 : gossipTrajectory id x₀ ω (m + 1) =
                    mixVec (gossipMatrix (ω m).1 (ω m).2) (gossipTrajectory id x₀ ω m) := rfl
                have hp : pref (ω ∘ Fin.val) m = ω m := by dsimp [pref]; simp [hlt]
                rw [h1, h2, hp, ih hlt.le]
            exact (aux k le_rfl).symm
          rw [hfun]; exact hfin.comp hproj
      have hint1 : Integrable (fun ω ↦ ∑ a : V × V, (p a).toReal *
          consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k))) μ :=
        Integrable.of_bound hmeas_sum.aestronglyMeasurable (consensusEnergy x₀)
          (ae_of_all μ fun ω ↦ by
            have hnn : 0 ≤ ∑ a : V × V, (p a).toReal *
                consensusEnergy (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k)) :=
              sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                (sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [Real.norm_of_nonneg hnn]
            calc ∑ a : V × V, (p a).toReal * consensusEnergy
                    (mixVec (gossipMatrix a.1 a.2) (gossipTrajectory id x₀ ω k))
                ≤ ∑ a : V × V, (p a).toReal * consensusEnergy x₀ :=
                  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
                    rw [gossipMatrix_ce_eq]
                    linarith [gossipTrajectory_ce_le id x₀ ω k,
                      mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
                        (sq_nonneg ‖gossipTrajectory id x₀ ω k a.1 -
                          gossipTrajectory id x₀ ω k a.2‖)]) ENNReal.toReal_nonneg
              _ = consensusEnergy x₀ := by rw [← sum_mul, hp_sum, one_mul])
      have hint2 : Integrable (fun ω ↦ (1 - η * algebraicConnectivity G) *
          consensusEnergy (gossipTrajectory id x₀ ω k)) μ :=
        (Integrable.of_bound (gossipTrajectory_ce_measurable (Classical.arbitrary _) id x₀ k
          ).aestronglyMeasurable (consensusEnergy x₀) (ae_of_all μ fun ω ↦ by
            have hnn : 0 ≤ consensusEnergy (gossipTrajectory id x₀ ω k) :=
              sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.norm_of_nonneg hnn]
            exact gossipTrajectory_ce_le id x₀ ω k)).const_mul _
      exact (integral_mono hint1 hint2 fun ω ↦ hstep_dec _).trans_eq (integral_const_mul _ _)) n
  have h0 : ∫ _ω : ℕ → V × V, consensusEnergy (gossipTrajectory id x₀ _ω 0) ∂μ =
      consensusEnergy x₀ := by
    change ∫ _ω : ℕ → V × V, consensusEnergy x₀ ∂μ = consensusEnergy x₀
    simp [integral_const, Measure.real]
  rw [h0] at hrec
  exact hrec

end GossipExtensions

end

end OptimizationDynamics.Convergence.Distributed
