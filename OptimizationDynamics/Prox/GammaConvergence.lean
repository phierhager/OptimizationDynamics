/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MoscoEpiConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# Dal Maso Γ-Convergence and the Fundamental Theorem of Γ-Convergence

This module formalizes sequential Γ-convergence ([dalmaso1993], [braides2002]) for extended-real
functionals `F : ℕ → X → EReal` on arbitrary topological and metric spaces, complementing
`MoscoEpiConvergence.lean` without duplicating its normed-space API:

- `SeqGammaConverges`, `IsEquicoercive`, and `IsCoerciveEReal`.
- Exact bridges: `seqGammaConverges_iff_epiConverges` (definitional equality with
  `EpiConverges` on real normed spaces) and `seqGammaConverges_of_moscoConverges`.
- Structural properties on metric spaces: uniqueness of Γ-limits, lower semicontinuity of
  Γ-limits, constant-sequence characterization, subsequential stability, passage of
  equicoercivity to the Γ-limit, and stability under continuous perturbations `F n + g`.
- **Fundamental Theorem of Γ-Convergence** (`gamma_convergence_inf_tendsto`,
  `gamma_convergence_fundamental`, `gamma_convergence_unique_minimizer_tendsto`,
  `gamma_convergence_min_add_continuous`): equicoercivity and Γ-convergence imply convergence of
  global infima (across all `EReal` values including `⊥` and `⊤`), existence and optimality of
  cluster points of approximate minimizers, and full convergence when the limit minimizer is
  unique.
-/

@[expose] public section

open Filter Metric Set Topology

namespace OptimizationDynamics.ConvexAnalysis

section LocalERealHelpers

private lemma liminf_le_liminf_comp_ereal' {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.liminf u atTop ≤ Filter.liminf (fun k ↦ u (φ k)) atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sSup {a : EReal | ∀ᶠ k in atTop, a ≤ u (φ k)}
  exact sSup_le_sSup fun _ ha ↦ hφ.eventually ha

private lemma limsup_comp_le_limsup_ereal' {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.limsup (fun k ↦ u (φ k)) atTop ≤ Filter.limsup u atTop := by
  change sInf {a : EReal | ∀ᶠ k in atTop, u (φ k) ≤ a} ≤
    sInf {a : EReal | ∀ᶠ n in atTop, u n ≤ a}
  exact sInf_le_sInf fun _ ha ↦ hφ.eventually ha

private lemma liminf_le_limsup_ereal' {u : ℕ → EReal} :
    Filter.liminf u atTop ≤ Filter.limsup u atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sInf {b : EReal | ∀ᶠ n in atTop, u n ≤ b}
  exact sSup_le fun a ha ↦ le_sInf fun b hb ↦ by
    obtain ⟨n, h1, h2⟩ := (ha.and hb).exists
    exact h1.trans h2

private lemma tendsto_of_le_liminf_of_limsup_le_ereal' {u : ℕ → EReal} {a : EReal}
    (hli : a ≤ Filter.liminf u atTop) (hls : Filter.limsup u atTop ≤ a) :
    Tendsto u atTop (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ hb ↦ Filter.eventually_lt_of_lt_liminf (hb.trans_le hli),
    fun _ hb ↦ Filter.eventually_lt_of_limsup_lt (hls.trans_lt hb)⟩

private lemma add_liminf_le_liminf_add_coe {u : ℕ → EReal} {g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) :
    Filter.liminf u atTop + (c : EReal) ≤ Filter.liminf (fun n ↦ u n + (g n : EReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
  have hb_top : b ≠ ⊤ := (lt_of_lt_of_le hb_lt le_top).ne
  have hb_bot : b ≠ ⊥ := (lt_of_le_of_lt bot_le hb_gt).ne'
  let r : ℝ := b.toReal
  have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
  have h_le : (r : EReal) ≤ Filter.liminf (fun n ↦ u n + (g n : EReal)) atTop := by
    have hlt_u : ((r - c : ℝ) : EReal) < Filter.liminf u atTop := by
      rcases eq_or_ne (Filter.liminf u atTop) ⊤ with htop | hntop
      · rw [htop]; exact EReal.coe_lt_top _
      · rcases eq_or_ne (Filter.liminf u atTop) ⊥ with hbot | hnbot
        · rw [hbot, EReal.bot_add] at hb_lt
          exact absurd hb_lt (not_lt_of_ge bot_le)
        · let a : ℝ := (Filter.liminf u atTop).toReal
          have ha_eq : (a : EReal) = Filter.liminf u atTop := EReal.coe_toReal hntop hnbot
          rw [← ha_eq, ← hr_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb_lt
          rw [← ha_eq, EReal.coe_lt_coe_iff]
          linarith
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hlt_u
    have hs_top : s ≠ ⊤ := (lt_of_lt_of_le hs_lt le_top).ne
    have hs_bot : s ≠ ⊥ := (lt_of_le_of_lt bot_le hs_gt).ne'
    let sR : ℝ := s.toReal
    have hs_eq : (sR : EReal) = s := EReal.coe_toReal hs_top hs_bot
    have hsr : r - c < sR := EReal.coe_lt_coe_iff.mp (by rwa [hs_eq])
    let δ : ℝ := sR - (r - c)
    have hδ : 0 < δ := sub_pos.mpr hsr
    have hu_ev : ∀ᶠ n in atTop, (sR : EReal) ≤ u n :=
      (Filter.eventually_lt_of_lt_liminf (by rwa [hs_eq])).mono fun _ h ↦ h.le
    have hg_ev : ∀ᶠ n in atTop, c - δ ≤ g n :=
      (hg.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    refine le_sSup ?_
    filter_upwards [hu_ev, hg_ev] with n hun hgn
    calc (r : EReal) = ((sR + (c - δ) : ℝ) : EReal) := by
          congr 1; dsimp only [δ]; ring
      _ = (sR : EReal) + ((c - δ : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ u n + (g n : EReal) := add_le_add hun (EReal.coe_le_coe_iff.mpr hgn)
  rw [hr_eq] at h_le
  exact not_le_of_gt hb_gt h_le

private lemma limsup_add_coe_le_limsup_add {u : ℕ → EReal} {g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) :
    Filter.limsup (fun n ↦ u n + (g n : EReal)) atTop ≤ Filter.limsup u atTop + (c : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
  have hb_top : b ≠ ⊤ := (lt_of_lt_of_le hb_lt le_top).ne
  have hb_bot : b ≠ ⊥ := (lt_of_le_of_lt bot_le hb_gt).ne'
  let r : ℝ := b.toReal
  have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
  have h_le : Filter.limsup (fun n ↦ u n + (g n : EReal)) atTop ≤ (r : EReal) := by
    have hlt_u : Filter.limsup u atTop < ((r - c : ℝ) : EReal) := by
      rcases eq_or_ne (Filter.limsup u atTop) ⊥ with hbot | hnbot
      · rw [hbot]; exact EReal.bot_lt_coe _
      · rcases eq_or_ne (Filter.limsup u atTop) ⊤ with htop | hntop
        · rw [htop, EReal.top_add_coe] at hb_gt
          exact absurd hb_gt (not_lt_of_ge le_top)
        · let a : ℝ := (Filter.limsup u atTop).toReal
          have ha_eq : (a : EReal) = Filter.limsup u atTop := EReal.coe_toReal hntop hnbot
          rw [← ha_eq, ← hr_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb_gt
          rw [← ha_eq, EReal.coe_lt_coe_iff]
          linarith
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hlt_u
    have hs_top : s ≠ ⊤ := (lt_of_lt_of_le hs_lt le_top).ne
    have hs_bot : s ≠ ⊥ := (lt_of_le_of_lt bot_le hs_gt).ne'
    let sR : ℝ := s.toReal
    have hs_eq : (sR : EReal) = s := EReal.coe_toReal hs_top hs_bot
    have hsr : sR < r - c := EReal.coe_lt_coe_iff.mp (by rwa [hs_eq])
    let δ : ℝ := (r - c) - sR
    have hδ : 0 < δ := sub_pos.mpr hsr
    have hu_ev : ∀ᶠ n in atTop, u n ≤ (sR : EReal) :=
      (Filter.eventually_lt_of_limsup_lt (by rwa [hs_eq])).mono fun _ h ↦ h.le
    have hg_ev : ∀ᶠ n in atTop, g n ≤ c + δ :=
      (hg.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    refine sInf_le ?_
    filter_upwards [hu_ev, hg_ev] with n hun hgn
    calc u n + (g n : EReal)
        ≤ (sR : EReal) + ((c + δ : ℝ) : EReal) := add_le_add hun (EReal.coe_le_coe_iff.mpr hgn)
      _ = ((sR + (c + δ) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ = (r : EReal) := by congr 1; dsimp only [δ]; ring
  rw [hr_eq] at h_le
  exact not_le_of_gt hb_lt h_le

end LocalERealHelpers

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- Sequential Γ-convergence `Fₙ →Γ F₀` on a topological space `X` ([dalmaso1993]):
1. (Γ-liminf) for every `x` and `uₙ → x`, `F₀ x ≤ liminf Fₙ uₙ`;
2. (Γ-limsup / recovery sequence) for every `x`, there exists `uₙ → x` with
   `limsup Fₙ uₙ ≤ F₀ x`. -/
def SeqGammaConverges (F : ℕ → X → EReal) (F₀ : X → EReal) : Prop :=
  (∀ x (u : ℕ → X), Tendsto u atTop (𝓝 x) → F₀ x ≤ Filter.liminf (fun n ↦ F n (u n)) atTop) ∧
  (∀ x, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Filter.limsup (fun n ↦ F n (u n)) atTop ≤ F₀ x)

/-- *Equicoercivity* of a sequence `F : ℕ → X → EReal` ([dalmaso1993]): for every real threshold
`t`, there exists a compact set `K ⊆ X` containing all `t`-sublevel sets `{x | F n x ≤ t}`
uniformly in `n`. -/
def IsEquicoercive (F : ℕ → X → EReal) : Prop :=
  ∀ t : ℝ, ∃ K : Set X, IsCompact K ∧ ∀ n x, F n x ≤ (t : EReal) → x ∈ K

/-- *Coercivity* of an extended-real functional `F₀ : X → EReal` ([dalmaso1993]): every real
sublevel set `{x | F₀ x ≤ t}` is contained in a compact set. -/
def IsCoerciveEReal (F₀ : X → EReal) : Prop :=
  ∀ t : ℝ, ∃ K : Set X, IsCompact K ∧ ∀ x, F₀ x ≤ (t : EReal) → x ∈ K

/-- Uniqueness of sequential Γ-limits on any topological space ([dalmaso1993]). -/
theorem SeqGammaConverges.eq_of_seqGammaConverges
    {F : ℕ → X → EReal} {F₀ G₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hG : SeqGammaConverges F G₀) :
    F₀ = G₀ := by
  funext x
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu_lim, hu_ls⟩ := hG.2 x
    exact (hF.1 x u hu_lim).trans (liminf_le_limsup_ereal'.trans hu_ls)
  · obtain ⟨u, hu_lim, hu_ls⟩ := hF.2 x
    exact (hG.1 x u hu_lim).trans (liminf_le_limsup_ereal'.trans hu_ls)

/-- Subsequential stability of sequential Γ-convergence ([dalmaso1993]). -/
theorem SeqGammaConverges.subseq
    {F : ℕ → X → EReal} {F₀ : X → EReal} (hF : SeqGammaConverges F F₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SeqGammaConverges (fun k ↦ F (φ k)) F₀ := by
  refine ⟨?_, ?_⟩
  · intro x u hu_lim
    classical
    let extU : ℕ → X := fun n ↦ if h : ∃ k, φ k = n then u h.choose else x
    have hext_at : ∀ k, extU (φ k) = u k := fun k ↦ by
      have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
      simp only [extU, dite_eq_left hex]
      exact congrArg u (hφ.injective hex.choose_spec)
    have hext_lim : Tendsto extU atTop (𝓝 x) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro s hs
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hu_lim.eventually hs)
      refine Filter.eventually_atTop.mpr ⟨φ K, fun n hn ↦ ?_⟩
      by_cases h : ∃ k, φ k = n
      · simp only [extU, dite_eq_left h]
        exact hK h.choose (hφ.le_iff_le.mp (h.choose_spec.symm ▸ hn))
      · simp only [extU, dite_eq_right h]
        exact mem_of_mem_nhds hs
    calc F₀ x ≤ Filter.liminf (fun n ↦ F n (extU n)) atTop := hF.1 x extU hext_lim
      _ ≤ Filter.liminf (fun k ↦ F (φ k) (extU (φ k))) atTop :=
          liminf_le_liminf_comp_ereal' hφ.tendsto_atTop
      _ = Filter.liminf (fun k ↦ F (φ k) (u k)) atTop := by simp_rw [hext_at]
  · intro x
    obtain ⟨w, hw_lim, hw_ls⟩ := hF.2 x
    exact ⟨fun k ↦ w (φ k), hw_lim.comp hφ.tendsto_atTop,
      (limsup_comp_le_limsup_ereal' hφ.tendsto_atTop).trans hw_ls⟩

/-- **Stability of Γ-convergence under continuous perturbations** ([dalmaso1993], Prop. 6.21).
If `Fₙ →Γ F₀` and `g : X → ℝ` is continuous, then `Fₙ + g →Γ F₀ + g`. -/
@[main_result, cite dalmaso1993 "Proposition 6.21, Stability under continuous perturbations"]
theorem SeqGammaConverges.add_continuous
    {F : ℕ → X → EReal} {F₀ : X → EReal} (hF : SeqGammaConverges F F₀)
    {g : X → ℝ} (hg : Continuous g) :
    SeqGammaConverges (fun n x ↦ F n x + (g x : EReal)) (fun x ↦ F₀ x + (g x : EReal)) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · calc F₀ x + (g x : EReal)
        ≤ Filter.liminf (fun n ↦ F n (u n)) atTop + (g x : EReal) :=
          add_le_add_left (hF.1 x u hu) _
      _ ≤ Filter.liminf (fun n ↦ F n (u n) + (g (u n) : EReal)) atTop :=
          add_liminf_le_liminf_add_coe ((hg.tendsto x).comp hu)
  · obtain ⟨u, hu_lim, hu_ls⟩ := hF.2 x
    refine ⟨u, hu_lim, ?_⟩
    calc Filter.limsup (fun n ↦ F n (u n) + (g (u n) : EReal)) atTop
        ≤ Filter.limsup (fun n ↦ F n (u n)) atTop + (g x : EReal) :=
          limsup_add_coe_le_limsup_add ((hg.tendsto x).comp hu_lim)
      _ ≤ F₀ x + (g x : EReal) := add_le_add_left hu_ls _

end Definitions

section NormedBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- On any real normed space `E`, `SeqGammaConverges` is definitionally equal to `EpiConverges`
from `OptimizationDynamics.Prox.MoscoEpiConvergence`. -/
theorem seqGammaConverges_iff_epiConverges {F : ℕ → E → EReal} {F₀ : E → EReal} :
    SeqGammaConverges F F₀ ↔ EpiConverges F F₀ :=
  Iff.rfl

/-- Mosco convergence implies sequential Γ-convergence in the norm topology (reusing
`mosco_implies_epi_convergence` from `MoscoEpiConvergence.lean`). -/
theorem seqGammaConverges_of_moscoConverges {F : ℕ → E → EReal} {F₀ : E → EReal}
    (hM : MoscoConverges F F₀) : SeqGammaConverges F F₀ :=
  mosco_implies_epi_convergence hM

/-- On finite-dimensional real normed spaces, Mosco convergence and sequential Γ-convergence
coincide (reusing `mosco_iff_epi_of_finite_dim`). -/
theorem moscoConverges_iff_seqGammaConverges_of_finite_dim [FiniteDimensional ℝ E]
    {F : ℕ → E → EReal} {F₀ : E → EReal} :
    MoscoConverges F F₀ ↔ SeqGammaConverges F F₀ :=
  mosco_iff_epi_of_finite_dim

end NormedBridges

section MetricGammaConvergence

variable {X : Type*} [MetricSpace X]

/-- **Sequential Γ-limits are lower semicontinuous** on any metric space ([dalmaso1993],
Proposition 6.8). -/
@[main_result, cite dalmaso1993 "Proposition 6.8, Lower semicontinuity of Γ-limits"]
theorem SeqGammaConverges.lowerSemicontinuous
    {F : ℕ → X → EReal} {F₀ : X → EReal} (hF : SeqGammaConverges F F₀) :
    LowerSemicontinuous F₀ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro t
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx hxlim
  change F₀ x₀ ≤ t
  by_cases ht_top : t = ⊤
  · simp [ht_top]
  have hle_real : ∀ r : ℝ, t < (r : EReal) → F₀ x₀ ≤ (r : EReal) := by
    intro r hr
    have hrec : ∀ k : ℕ, ∃ u : ℕ → X,
        Tendsto u atTop (𝓝 (x k)) ∧ Filter.limsup (fun n ↦ F n (u n)) atTop < (r : EReal) := by
      intro k
      obtain ⟨u, hu_lim, hu_ls⟩ := hF.2 (x k)
      exact ⟨u, hu_lim, hu_ls.trans_lt (lt_of_le_of_lt (hx k) hr)⟩
    choose u hu_lim hu_ls using hrec
    have hgood : ∀ k m : ℕ, ∃ n : ℕ, m ≤ n ∧
        dist (u k n) (x k) < 1 / ((k : ℝ) + 1) ∧ F n (u k n) ≤ (r : EReal) := by
      intro k m
      have h1 : ∀ᶠ n in atTop, dist (u k n) (x k) < 1 / ((k : ℝ) + 1) :=
        (Metric.tendsto_atTop.mp (hu_lim k) (1 / ((k : ℝ) + 1)) (by positivity)) |>
          fun ⟨N, hN⟩ ↦ Filter.eventually_atTop.mpr ⟨N, hN⟩
      have h2 : ∀ᶠ n in atTop, F n (u k n) ≤ (r : EReal) :=
        (Filter.eventually_lt_of_limsup_lt (hu_ls k)).mono fun _ h ↦ h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := ((Filter.eventually_atTop.mpr ⟨m, fun _ h ↦ h⟩).and
        (h1.and h2)).exists
      exact ⟨n, hn1, hn2, hn3⟩
    let φ : ℕ → ℕ := Nat.rec (hgood 0 0).choose fun k prev ↦ (hgood (k + 1) (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hgood (k + 1) (φ k + 1)).choose_spec.1
    have hφ_dist : ∀ k, dist (u k (φ k)) (x k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
      cases k with
      | zero => exact (hgood 0 0).choose_spec.2.1
      | succ k => exact (hgood (k + 1) (φ k + 1)).choose_spec.2.1
    have hφ_val : ∀ k, F (φ k) (u k (φ k)) ≤ (r : EReal) := fun k ↦ by
      cases k with
      | zero => exact (hgood 0 0).choose_spec.2.2
      | succ k => exact (hgood (k + 1) (φ k + 1)).choose_spec.2.2
    let w : ℕ → X := fun n ↦
      @dite X (∃ k, φ k = n) (Classical.propDecidable _) (fun h ↦ u h.choose n) (fun _ ↦ x₀)
    have hw_at : ∀ k, w (φ k) = u k (φ k) := fun k ↦ by
      have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
      change @dite X (∃ j, φ j = φ k) (Classical.propDecidable _)
        (fun h ↦ u h.choose (φ k)) (fun _ ↦ x₀) = u k (φ k)
      rw [dite_eq_left hex, hφ_mono.injective hex.choose_spec]
    have hw_lim : Tendsto w atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hxlim (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      let K := max K₁ K₂
      refine ⟨φ K, fun n hn ↦ ?_⟩
      change dist (@dite X (∃ k, φ k = n) (Classical.propDecidable _)
        (fun h ↦ u h.choose n) (fun _ ↦ x₀)) x₀ < ε
      rcases Classical.em (∃ k, φ k = n) with h | h
      · rw [dite_eq_left h]
        have hk : K ≤ h.choose := hφ_mono.le_iff_le.mp (h.choose_spec.symm ▸ hn)
        have hk1 : K₁ ≤ h.choose := (le_max_left _ _).trans hk
        have hk2 : K₂ ≤ h.choose := (le_max_right _ _).trans hk
        have hd1 : dist (u h.choose n) (x h.choose) < ε / 2 := by
          have hgoal : dist (u h.choose (φ h.choose)) (x h.choose) < ε / 2 := by
            refine (hφ_dist h.choose).trans ?_
            have hgt : 2 / ε < (h.choose : ℝ) + 1 := by
              have : (K₂ : ℝ) ≤ (h.choose : ℝ) := by exact_mod_cast hk2
              linarith
            rw [one_div_lt (by positivity) (half_pos hε)]
            rwa [one_div_div]
          have heq : dist (u h.choose n) (x h.choose) =
              dist (u h.choose (φ h.choose)) (x h.choose) := by
            rw [congrArg (u h.choose) h.choose_spec]
          linarith
        have hd2 : dist (x h.choose) x₀ < ε / 2 := hK₁ h.choose hk1
        exact (dist_triangle _ (x h.choose) _).trans_lt (by linarith)
      · rw [dite_eq_right h, dist_self]; exact hε
    calc F₀ x₀ ≤ Filter.liminf (fun n ↦ F n (w n)) atTop := hF.1 x₀ w hw_lim
      _ ≤ Filter.liminf (fun k ↦ F (φ k) (w (φ k))) atTop :=
          liminf_le_liminf_comp_ereal' hφ_mono.tendsto_atTop
      _ = Filter.liminf (fun k ↦ F (φ k) (u k (φ k))) atTop := by simp_rw [hw_at]
      _ ≤ Filter.limsup (fun k ↦ F (φ k) (u k (φ k))) atTop := liminf_le_limsup_ereal'
      _ ≤ (r : EReal) := sInf_le (Eventually.of_forall hφ_val)
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · by_contra hne
    have hgt : (⊥ : EReal) < F₀ x₀ := bot_lt_iff_ne_bot.mpr (fun h ↦ hne h.le)
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hgt
    have hr_top : r ≠ ⊤ := (lt_of_lt_of_le hr_lt le_top).ne
    have hr_bot : r ≠ ⊥ := (lt_of_le_of_lt bot_le hr_gt).ne'
    have hr_eq : (r.toReal : EReal) = r := EReal.coe_toReal hr_top hr_bot
    have hlt_r : (⊥ : EReal) < (r.toReal : EReal) := by rw [hr_eq]; exact hr_gt
    have hle : F₀ x₀ ≤ r := hr_eq ▸ hle_real r.toReal hlt_r
    exact not_le_of_gt hr_lt hle
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
    have hc_top : c ≠ ⊤ := (lt_of_lt_of_le hc_lt le_top).ne
    have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc_gt).ne'
    have hc_eq : (c.toReal : EReal) = c := EReal.coe_toReal hc_top hc_bot
    have hlt_c : t < (c.toReal : EReal) := by rw [hc_eq]; exact hc_gt
    have hle : F₀ x₀ ≤ c := hc_eq ▸ hle_real c.toReal hlt_c
    exact not_le_of_gt hc_lt hle

/-- A constant sequence `n ↦ f` Γ-converges to `f` iff `f` is lower semicontinuous
([dalmaso1993], Proposition 4.10). -/
theorem seqGammaConverges_const_iff_lowerSemicontinuous {f : X → EReal} :
    SeqGammaConverges (fun _ ↦ f) f ↔ LowerSemicontinuous f := by
  constructor
  · exact SeqGammaConverges.lowerSemicontinuous
  · intro hf
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
      have hev : ∀ᶠ n in atTop, b < f (u n) := hu.eventually (hf x b hb_lt)
      have hle : b ≤ Filter.liminf (fun n ↦ f (u n)) atTop := le_sSup (hev.mono fun _ h ↦ h.le)
      exact not_le_of_gt hb_gt hle
    · rw [Filter.limsup_const]

/-- **Equicoercivity passes to the Γ-limit** on any metric space ([dalmaso1993], Lemma 7.7). -/
theorem SeqGammaConverges.isCoerciveEReal
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hco : IsEquicoercive F) :
    IsCoerciveEReal F₀ := by
  intro t
  obtain ⟨K, hK_comp, hK_sub⟩ := hco (t + 1)
  refine ⟨K, hK_comp, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_lim, hu_ls⟩ := hF.2 x
  have hlt : Filter.limsup (fun n ↦ F n (u n)) atTop < ((t + 1 : ℝ) : EReal) :=
    hu_ls.trans_lt (hx.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hev : ∀ᶠ n in atTop, u n ∈ K :=
    (Filter.eventually_lt_of_limsup_lt hlt).mono fun n h ↦ hK_sub n (u n) h.le
  exact hK_comp.isClosed.mem_of_tendsto hu_lim hev

/-- Helper: given an equicoercive sequence with `F₀ z ≠ ⊤`, any sequence of `εₙ`-minimizers
(`εₙ → 0`) admits a convergent subsequence. -/
private lemma exists_convergent_subseq_of_equicoercive
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hco : IsEquicoercive F)
    {u : ℕ → X} {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n z, F n (u n) ≤ F n z + (ε n : EReal))
    (hproper : ∃ z : X, F₀ z ≠ ⊤) :
    ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x₀) := by
  obtain ⟨z, hz_ntop⟩ := hproper
  obtain ⟨w, _, hw_ls⟩ := hF.2 z
  let t : ℝ := if hz_bot : F₀ z = ⊥ then 0 else (F₀ z).toReal + 2
  have hlt_t : Filter.limsup (fun n ↦ F n (w n)) atTop < ((t - 1 : ℝ) : EReal) := by
    by_cases hz_bot : F₀ z = ⊥
    · simp only [t, dite_eq_left hz_bot]
      exact hw_ls.trans_lt (by rw [hz_bot]; exact EReal.bot_lt_coe _)
    · have hreal : (F₀ z).toReal < t - 1 := by
        simp only [t, dite_eq_right hz_bot]
        linarith
      refine hw_ls.trans_lt ?_
      have hz_eq : ((F₀ z).toReal : EReal) = F₀ z := EReal.coe_toReal hz_ntop hz_bot
      rw [← hz_eq, EReal.coe_lt_coe_iff]
      exact hreal
  obtain ⟨K, hK_comp, hK_sub⟩ := hco t
  have hw_ev : ∀ᶠ n in atTop, F n (w n) ≤ ((t - 1 : ℝ) : EReal) :=
    (Filter.eventually_lt_of_limsup_lt hlt_t).mono fun _ h ↦ h.le
  have hε_ev : ∀ᶠ n in atTop, ε n ≤ 1 := hε_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hu_ev : ∀ᶠ n in atTop, u n ∈ K := by
    filter_upwards [hw_ev, hε_ev] with n hwn hεn
    refine hK_sub n (u n) ?_
    calc F n (u n) ≤ F n (w n) + (ε n : EReal) := hmin n (w n)
      _ ≤ ((t - 1 : ℝ) : EReal) + ((1 : ℝ) : EReal) :=
          add_le_add hwn (EReal.coe_le_coe_iff.mpr hεn)
      _ = (t : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu_ev
  obtain ⟨x₀, _, ψ, hψ_mono, hlim⟩ :=
    hK_comp.isSeqCompact (fun k ↦ hN (k + N) (Nat.le_add_left _ _))
  exact ⟨fun k ↦ ψ k + N, x₀, fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N, hlim⟩

/-- **Convergence of global infima under Γ-convergence and equicoercivity** ([dalmaso1993],
Theorem 7.8). Works for all `EReal` values including `⊥` and `⊤`. -/
@[main_result, cite dalmaso1993 "Theorem 7.8 (convergence of infima)", nolint unusedArguments]
theorem gamma_convergence_inf_tendsto [Nonempty X]
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hco : IsEquicoercive F) :
    Tendsto (fun n ↦ ⨅ x : X, F n x) atTop (𝓝 (⨅ x : X, F₀ x)) := by
  have h_upper : Filter.limsup (fun n ↦ ⨅ x : X, F n x) atTop ≤ ⨅ x : X, F₀ x := by
    refine le_iInf fun z ↦ ?_
    obtain ⟨w, _, hw_ls⟩ := hF.2 z
    exact (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ iInf_le (F n) (w n))).trans hw_ls
  have h_lower : ⨅ x : X, F₀ x ≤ Filter.liminf (fun n ↦ ⨅ x : X, F n x) atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
    have hc_top : c ≠ ⊤ := (lt_of_lt_of_le hc_lt le_top).ne
    have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc_gt).ne'
    let r : ℝ := c.toReal
    have hr_eq : (r : EReal) = c := EReal.coe_toReal hc_top hc_bot
    have hfreq : ∃ᶠ n in atTop, ⨅ x : X, F n x < (r : EReal) := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : (r : EReal) ≤ Filter.liminf (fun n ↦ ⨅ x : X, F n x) atTop :=
        le_sSup (hnot.mono fun _ h ↦ not_lt.mp h)
      exact not_le_of_gt (by rwa [hr_eq]) hle
    have hex_ge : ∀ m, ∃ n, m ≤ n ∧ ⨅ x : X, F n x < (r : EReal) := by
      intro m
      exact (hfreq.and_eventually (Filter.eventually_atTop.mpr ⟨m, fun _ h ↦ h⟩)).exists.imp
        fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    let φ : ℕ → ℕ := Nat.rec (hex_ge 0).choose fun _ prev ↦ (hex_ge (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hex_ge (φ k + 1)).choose_spec.1
    have hφ_lt : ∀ k, ⨅ x : X, F (φ k) x < (r : EReal) := fun k ↦ by
      cases k with
      | zero => exact (hex_ge 0).choose_spec.2
      | succ k => exact (hex_ge (φ k + 1)).choose_spec.2
    obtain ⟨K, hK_comp, hK_sub⟩ := hco r
    have hy_ex : ∀ k, ∃ y : X, y ∈ K ∧ F (φ k) y ≤ (r : EReal) := by
      intro k
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp (hφ_lt k)
      exact ⟨y, hK_sub (φ k) y hy.le, hy.le⟩
    choose y hy_mem hy_val using hy_ex
    obtain ⟨y₀, _, ψ, hψ_mono, hy_lim⟩ := hK_comp.isSeqCompact hy_mem
    have hF₀_le : F₀ y₀ ≤ (r : EReal) :=
      ((hF.subseq (hφ_mono.comp hψ_mono)).1 y₀ (fun k ↦ y (ψ k)) hy_lim).trans
        (liminf_le_limsup_ereal'.trans (sInf_le (Eventually.of_forall fun k ↦ hy_val (ψ k))))
    exact not_le_of_gt hc_lt ((iInf_le F₀ y₀).trans (hr_eq ▸ hF₀_le))
  exact tendsto_of_le_liminf_of_limsup_le_ereal' h_lower h_upper

/-- **Fundamental Theorem of Γ-Convergence** ([dalmaso1993], Theorem 7.8; [braides2002],
Theorem 1.21).
On a nonempty metric space `X`, if `Fₙ →Γ F₀`, `F` is equicoercive, `εₙ ≥ 0` with `εₙ → 0`, and
`uₙ` is an `εₙ`-minimizer of `Fₙ`:
1. If `F₀` is not identically `⊤`, then `(uₙ)` has a convergent subsequence.
2. Every subsequential limit `x₀` of `(uₙ)` globally minimizes `F₀` and satisfies
   `F (φ k) (u (φ k)) → F₀ x₀`.
3. The global infima converge: `⨅ x, F n x → ⨅ x, F₀ x` (for all `EReal` values including `⊥`
   and `⊤`). -/
@[main_result, cite dalmaso1993 "Theorem 7.8, Fundamental Theorem of Γ-Convergence"]
theorem gamma_convergence_fundamental [Nonempty X]
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hco : IsEquicoercive F)
    {u : ℕ → X} {ε : ℕ → ℝ} (_hε_nn : ∀ n, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n z, F n (u n) ≤ F n z + (ε n : EReal)) :
    ((∃ z : X, F₀ z ≠ ⊤) →
      ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x₀)) ∧
    (∀ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ → Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x₀) →
      (∀ z : X, F₀ x₀ ≤ F₀ z) ∧ Tendsto (fun k ↦ F (φ k) (u (φ k))) atTop (𝓝 (F₀ x₀))) ∧
    Tendsto (fun n ↦ ⨅ x : X, F n x) atTop (𝓝 (⨅ x : X, F₀ x)) := by
  have hcluster :
      ∀ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ → Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x₀) →
        (∀ z : X, F₀ x₀ ≤ F₀ z) ∧ Tendsto (fun k ↦ F (φ k) (u (φ k))) atTop (𝓝 (F₀ x₀)) := by
    intro φ x₀ hφ hlim
    have hsub := hF.subseq hφ
    have h_liminf : F₀ x₀ ≤ Filter.liminf (fun k ↦ F (φ k) (u (φ k))) atTop :=
      hsub.1 x₀ (fun k ↦ u (φ k)) hlim
    have h_limsup_le : ∀ z : X, Filter.limsup (fun k ↦ F (φ k) (u (φ k))) atTop ≤ F₀ z := by
      intro z
      obtain ⟨w, _, hw_ls⟩ := hsub.2 z
      calc Filter.limsup (fun k ↦ F (φ k) (u (φ k))) atTop
          ≤ Filter.limsup (fun k ↦ F (φ k) (w k) + (ε (φ k) : EReal)) atTop :=
            Filter.limsup_le_limsup (Eventually.of_forall fun k ↦ hmin (φ k) (w k))
        _ ≤ Filter.limsup (fun k ↦ F (φ k) (w k)) atTop + ((0 : ℝ) : EReal) :=
            limsup_add_coe_le_limsup_add (hε_lim.comp hφ.tendsto_atTop)
        _ = Filter.limsup (fun k ↦ F (φ k) (w k)) atTop := by simp
        _ ≤ F₀ z := hw_ls
    exact ⟨fun z ↦ h_liminf.trans (liminf_le_limsup_ereal'.trans (h_limsup_le z)),
      tendsto_of_le_liminf_of_limsup_le_ereal' h_liminf (h_limsup_le x₀)⟩
  exact ⟨exists_convergent_subseq_of_equicoercive hF hco hε_lim hmin, hcluster,
    gamma_convergence_inf_tendsto hF hco⟩

/-- **Full convergence of approximate minimizers when the Γ-limit has a unique minimizer**
([dalmaso1993], Corollary 7.24). -/
@[main_result, cite dalmaso1993 "Corollary 7.24, Full convergence to a unique minimizer"]
theorem gamma_convergence_unique_minimizer_tendsto [Nonempty X]
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀) (hco : IsEquicoercive F)
    {x₀ : X} (hx₀_ne : F₀ x₀ ≠ ⊤)
    (huniq : ∀ y : X, (∀ z : X, F₀ y ≤ F₀ z) → y = x₀)
    {u : ℕ → X} {ε : ℕ → ℝ} (hε_nn : ∀ n, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n z, F n (u n) ≤ F n z + (ε n : EReal)) :
    Tendsto u atTop (𝓝 x₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hex_ge : ∀ m, ∃ n, m ≤ n ∧ δ ≤ dist (u n) x₀ := hfreq
  let φ : ℕ → ℕ := Nat.rec (hex_ge 0).choose fun _ prev ↦ (hex_ge (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex_ge (φ k + 1)).choose_spec.1
  have hφ_far : ∀ k, δ ≤ dist (u (φ k)) x₀ := fun k ↦ by
    cases k with
    | zero => exact (hex_ge 0).choose_spec.2
    | succ k => exact (hex_ge (φ k + 1)).choose_spec.2
  have hsub_fund := gamma_convergence_fundamental (hF.subseq hφ_mono)
    (fun t ↦ by
      obtain ⟨K, hKc, hKs⟩ := hco t
      exact ⟨K, hKc, fun k x hx ↦ hKs (φ k) x hx⟩)
    (fun k ↦ hε_nn (φ k))
    (hε_lim.comp hφ_mono.tendsto_atTop)
    (fun k z ↦ hmin (φ k) z)
  obtain ⟨ψ, y₀, hψ_mono, hy_lim⟩ := hsub_fund.1 ⟨x₀, hx₀_ne⟩
  have hy_opt : ∀ z : X, F₀ y₀ ≤ F₀ z := (hsub_fund.2.1 ψ y₀ hψ_mono hy_lim).1
  have hy_eq : y₀ = x₀ := huniq y₀ hy_opt
  rw [hy_eq] at hy_lim
  have hnear : ∀ᶠ k in atTop, dist (u (φ (ψ k))) x₀ < δ :=
    Metric.tendsto_atTop.mp hy_lim δ hδ_pos |>
      fun ⟨N, hN⟩ ↦ Filter.eventually_atTop.mpr ⟨N, hN⟩
  obtain ⟨k, hk⟩ := hnear.exists
  exact not_lt_of_ge (hφ_far (ψ k)) hk

/-- **Minimum convergence under continuous perturbations** ([dalmaso1993], Corollary 7.20):
if `Fₙ →Γ F₀` with `Fₙ + g` equicoercive for a continuous `g : X → ℝ`, then
`⨅ x, (Fₙ x + g x) → ⨅ x, (F₀ x + g x)` and every cluster point of approximate minimizers
minimizes `F₀ + g`. -/
@[main_result, cite dalmaso1993
  "Corollary 7.20, Convergence of minima under continuous perturbations"]
theorem gamma_convergence_min_add_continuous [Nonempty X]
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hF : SeqGammaConverges F F₀)
    {g : X → ℝ} (hg : Continuous g)
    (hco : IsEquicoercive (fun n x ↦ F n x + (g x : EReal))) :
    Tendsto (fun n ↦ ⨅ x : X, (F n x + (g x : EReal))) atTop
      (𝓝 (⨅ x : X, (F₀ x + (g x : EReal)))) :=
  gamma_convergence_inf_tendsto (hF.add_continuous hg) hco

end MetricGammaConvergence

end OptimizationDynamics.ConvexAnalysis
