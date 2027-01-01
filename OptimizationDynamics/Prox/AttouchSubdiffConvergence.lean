/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MoscoEpiConvergence
public import OptimizationDynamics.Prox.GammaConvergence
public import OptimizationDynamics.Prox.MoreauEnvelope
public import OptimizationDynamics.Prox.Existence
public import OptimizationDynamics.Operator.GraphClosedness
public import OptimizationDynamics.Operator.Minty
public import OptimizationDynamics.Operator.NormalCone
import OptimizationDynamics.Prox.EnvelopeRecovery
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# Painlevé–Kuratowski Set Convergence and Attouch's Graphical Subdifferential Theorem

Formalizes sequential Painlevé–Kuratowski set convergence, operator graphical convergence,
Attouch's Moreau–Yosida convergence theorem (closing the gap referenced in the docstring of
`MoscoEpiConvergence.lean`), and the **bidirectional Hilbert Attouch theorem** (`φₙ →M φ₀ ↔
∂φₙ →G ∂φ₀` under graph normalization):

- `pkOuterLimit`, `pkInnerLimit`, `PKConverges`, `opGraph`, `GraphConverges`, `erealOfOn`.
- `pkConverges_isClosed`: Painlevé–Kuratowski limits on metric spaces are closed.
- `setMoscoConverges_implies_pkConverges` and `pkConverges_iff_setMoscoConverges_of_finite_dim`.
- `graphConverges_iff_resolvent_tendsto`: Minty/resolvent characterization of graphical
  convergence for maximal monotone operators on arbitrary complete real Hilbert spaces.
- `mosco_moreau_envelope_tendsto_hilbert`: Attouch's Moreau–Yosida envelope and strong proximal
  point convergence under Mosco convergence with a convergent subgradient anchor pair.
- `attouch_subdiff_graph_iff_mosco`: full bidirectional Hilbert Attouch theorem relating Mosco
  convergence of proper closed convex functionals to graphical convergence of their
  subdifferentials plus a normalized convergent graph sequence.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.Prox
open scoped InnerProductSpace

set_option linter.style.longFile 1700

namespace OptimizationDynamics.ConvexAnalysis

section LocalERealHelpers

private lemma liminf_le_liminf_comp_ereal'' {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.liminf u atTop ≤ Filter.liminf (fun k ↦ u (φ k)) atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sSup {a : EReal | ∀ᶠ k in atTop, a ≤ u (φ k)}
  exact sSup_le_sSup fun _ ha ↦ hφ.eventually ha

private lemma limsup_comp_le_limsup_ereal'' {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.limsup (fun k ↦ u (φ k)) atTop ≤ Filter.limsup u atTop := by
  change sInf {a : EReal | ∀ᶠ k in atTop, u (φ k) ≤ a} ≤
    sInf {a : EReal | ∀ᶠ n in atTop, u n ≤ a}
  exact sInf_le_sInf fun _ ha ↦ hφ.eventually ha

private lemma liminf_le_limsup_ereal'' {u : ℕ → EReal} :
    Filter.liminf u atTop ≤ Filter.limsup u atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sInf {b : EReal | ∀ᶠ n in atTop, u n ≤ b}
  exact sSup_le fun a ha ↦ le_sInf fun b hb ↦ by
    obtain ⟨n, h1, h2⟩ := (ha.and hb).exists
    exact h1.trans h2

private lemma add_liminf_le_liminf_add_coe'' {u : ℕ → EReal} {g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) :
    Filter.liminf u atTop + (c : EReal) ≤ Filter.liminf (fun n ↦ u n + (g n : EReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
  have hb_top : b ≠ ⊤ := (lt_of_lt_of_le hb_lt le_top).ne
  have hb_bot : b ≠ ⊥ := (lt_of_le_of_lt bot_le hb_gt).ne'
  let r : ℝ := b.toReal
  have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
  have hlt_u : ((r - c : ℝ) : EReal) < Filter.liminf u atTop := by
    rcases eq_or_ne (Filter.liminf u atTop) ⊤ with htop | hntop
    · rw [htop]; exact EReal.coe_lt_top _
    · rcases eq_or_ne (Filter.liminf u atTop) ⊥ with hbot | hnbot
      · rw [hbot, EReal.bot_add] at hb_lt
        exact absurd hb_lt (not_lt_of_ge bot_le)
      · let a : ℝ := (Filter.liminf u atTop).toReal
        have ha_eq : (a : EReal) = Filter.liminf u atTop := EReal.coe_toReal hntop hnbot
        rw [← ha_eq, ← hr_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb_lt
        rw [← ha_eq, EReal.coe_lt_coe_iff]; linarith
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
  have h_le : (r : EReal) ≤ Filter.liminf (fun n ↦ u n + (g n : EReal)) atTop := by
    refine le_sSup ?_
    filter_upwards [hu_ev, hg_ev] with n hun hgn
    calc (r : EReal) = ((sR + (c - δ) : ℝ) : EReal) := by congr 1; dsimp only [δ]; ring
      _ = (sR : EReal) + ((c - δ : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ u n + (g n : EReal) := add_le_add hun (EReal.coe_le_coe_iff.mpr hgn)
  rw [hr_eq] at h_le
  exact not_le_of_gt hb_gt h_le

private lemma limsup_add_coe_le_limsup_add'' {u : ℕ → EReal} {g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) :
    Filter.limsup (fun n ↦ u n + (g n : EReal)) atTop ≤ Filter.limsup u atTop + (c : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
  have hb_top : b ≠ ⊤ := (lt_of_lt_of_le hb_lt le_top).ne
  have hb_bot : b ≠ ⊥ := (lt_of_le_of_lt bot_le hb_gt).ne'
  let r : ℝ := b.toReal
  have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
  have hlt_u : Filter.limsup u atTop < ((r - c : ℝ) : EReal) := by
    rcases eq_or_ne (Filter.limsup u atTop) ⊥ with hbot | hnbot
    · rw [hbot]; exact EReal.bot_lt_coe _
    · rcases eq_or_ne (Filter.limsup u atTop) ⊤ with htop | hntop
      · rw [htop, EReal.top_add_coe] at hb_gt
        exact absurd hb_gt (not_lt_of_ge le_top)
      · let a : ℝ := (Filter.limsup u atTop).toReal
        have ha_eq : (a : EReal) = Filter.limsup u atTop := EReal.coe_toReal hntop hnbot
        rw [← ha_eq, ← hr_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb_gt
        rw [← ha_eq, EReal.coe_lt_coe_iff]; linarith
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
  have h_le : Filter.limsup (fun n ↦ u n + (g n : EReal)) atTop ≤ (r : EReal) := by
    refine sInf_le ?_
    filter_upwards [hu_ev, hg_ev] with n hun hgn
    calc u n + (g n : EReal)
        ≤ (sR : EReal) + ((c + δ : ℝ) : EReal) := add_le_add hun (EReal.coe_le_coe_iff.mpr hgn)
      _ = ((sR + (c + δ) : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ = (r : EReal) := by congr 1; dsimp only [δ]; ring
  rw [hr_eq] at h_le
  exact not_le_of_gt hb_lt h_le

private lemma exists_strictMono_of_tendsto_atTop'' {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ StrictMono (φ ∘ ρ) := by
  let step : ℕ → ℕ := Nat.rec 0 fun _ m ↦
    (Filter.eventually_atTop.mp (hφ.eventually (Ioi_mem_atTop (φ m)))).choose.max (m + 1)
  have hρ : StrictMono step := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hφρ : StrictMono (φ ∘ step) := strictMono_nat_of_lt_succ fun k ↦ by
    have hspec := (Filter.eventually_atTop.mp
      (hφ.eventually (Ioi_mem_atTop (φ (step k))))).choose_spec
    exact hspec (step (k + 1)) (Nat.le_max_left _ _)
  exact ⟨step, hρ, hφρ⟩

end LocalERealHelpers

section PainleveKuratowski

variable {X : Type*} [TopologicalSpace X]

/-- Sequential Painlevé–Kuratowski outer limit `Limsup Cₙ`: points attained as limits of
subsequences `uₖ ∈ C (φ k)` along strictly increasing `φ`. -/
def pkOuterLimit (C : ℕ → Set X) : Set X :=
  {x | ∃ (φ : ℕ → ℕ) (u : ℕ → X), StrictMono φ ∧ (∀ k, u k ∈ C (φ k)) ∧ Tendsto u atTop (𝓝 x)}

/-- Sequential Painlevé–Kuratowski inner limit `Liminf Cₙ`: points attained as limits of
sequences `uₙ` eventually in `C n`. -/
def pkInnerLimit (C : ℕ → Set X) : Set X :=
  {x | ∃ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ C n) ∧ Tendsto u atTop (𝓝 x)}

/-- Sequential Painlevé–Kuratowski set convergence `Cₙ →PK C₀`:
`pkOuterLimit C ⊆ C₀ ∧ C₀ ⊆ pkInnerLimit C`. -/
def PKConverges (C : ℕ → Set X) (C₀ : Set X) : Prop :=
  pkOuterLimit C ⊆ C₀ ∧ C₀ ⊆ pkInnerLimit C

theorem pkInnerLimit_subset_pkOuterLimit (C : ℕ → Set X) :
    pkInnerLimit C ⊆ pkOuterLimit C := by
  rintro x ⟨u, hev, hlim⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨fun k ↦ k + N, fun k ↦ u (k + N), fun _ _ h ↦ Nat.add_lt_add_right h N,
    fun k ↦ hN (k + N) (Nat.le_add_left _ _), hlim.comp (tendsto_add_atTop_nat N)⟩

theorem pkOuterLimit_eq_of_pkConverges {C : ℕ → Set X} {C₀ : Set X} (h : PKConverges C C₀) :
    pkOuterLimit C = C₀ :=
  Subset.antisymm h.1 (h.2.trans (pkInnerLimit_subset_pkOuterLimit C))

theorem pkInnerLimit_eq_of_pkConverges {C : ℕ → Set X} {C₀ : Set X} (h : PKConverges C C₀) :
    pkInnerLimit C = C₀ :=
  Subset.antisymm ((pkInnerLimit_subset_pkOuterLimit C).trans h.1) h.2

/-- Painlevé–Kuratowski limits on any metric space are closed. -/
theorem pkConverges_isClosed {Y : Type*} [MetricSpace Y] {C : ℕ → Set Y} {C₀ : Set Y}
    (h : PKConverges C C₀) : IsClosed C₀ := by
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx hx_lim
  have hinner : ∀ k : ℕ, ∃ u : ℕ → Y, (∀ᶠ n in atTop, u n ∈ C n) ∧ Tendsto u atTop (𝓝 (x k)) :=
    fun k ↦ h.2 (hx k)
  choose u hu_mem hu_lim using hinner
  have hgood : ∀ k m : ℕ, ∃ n : ℕ,
      m ≤ n ∧ u k n ∈ C n ∧ dist (u k n) (x k) < 1 / ((k : ℝ) + 1) := by
    intro k m
    have hd : ∀ᶠ n in atTop, dist (u k n) (x k) < 1 / ((k : ℝ) + 1) :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hu_lim k) _ (by positivity))
    obtain ⟨n, hn1, hn2, hn3⟩ := ((Filter.eventually_atTop.mpr ⟨m, fun _ h ↦ h⟩).and
      ((hu_mem k).and hd)).exists
    exact ⟨n, hn1, hn2, hn3⟩
  let φ : ℕ → ℕ := Nat.rec (hgood 0 0).choose fun k prev ↦ (hgood (k + 1) (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hgood (k + 1) (φ k + 1)).choose_spec.1
  have hφ_mem : ∀ k, u k (φ k) ∈ C (φ k) := fun k ↦ by
    cases k with
    | zero => exact (hgood 0 0).choose_spec.2.1
    | succ k => exact (hgood (k + 1) (φ k + 1)).choose_spec.2.1
  have hφ_dist : ∀ k, dist (u k (φ k)) (x k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => exact (hgood 0 0).choose_spec.2.2
    | succ k => exact (hgood (k + 1) (φ k + 1)).choose_spec.2.2
  have hdiag_lim : Tendsto (fun k ↦ u k (φ k)) atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hd1 : dist (u k (φ k)) (x k) < ε / 2 := by
      refine (hφ_dist k).trans ?_
      have hk2 : (K₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right _ _).trans hk
      rw [one_div_lt (by positivity) (half_pos hε), one_div_div]
      linarith
    have hd2 : dist (x k) x₀ < ε / 2 := hK₁ k ((le_max_left _ _).trans hk)
    exact (dist_triangle _ (x k) _).trans_lt (by linarith)
  exact h.1 ⟨φ, fun k ↦ u k (φ k), hφ_mono, hφ_mem, hdiag_lim⟩

end PainleveKuratowski

section NormedPKMosco

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mosco set convergence implies Painlevé–Kuratowski set convergence on any real normed space. -/
theorem setMoscoConverges_implies_pkConverges {C : ℕ → Set E} {C₀ : Set E}
    (hM : SetMoscoConverges C C₀) : PKConverges C C₀ := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨φ, u, hφ, hu_mem, hu_lim⟩
    exact hM.1 φ u x hφ hu_mem hu_lim.toWeakSpace
  · intro x hx
    obtain ⟨u, hu_lim, hu_mem⟩ := hM.2 x hx
    exact ⟨u, hu_mem, hu_lim⟩

/-- In finite dimensions, Painlevé–Kuratowski and Mosco set convergence coincide ([mosco1969]). -/
@[main_result, cite mosco1969 "Section 1, PK vs Mosco set convergence in finite dimensions"]
theorem pkConverges_iff_setMoscoConverges_of_finite_dim [FiniteDimensional ℝ E]
    {C : ℕ → Set E} {C₀ : Set E} :
    PKConverges C C₀ ↔ SetMoscoConverges C C₀ := by
  constructor
  · intro hPK
    refine ⟨?_, ?_⟩
    · intro φ u x hφ hu_mem hu_wlim
      have hu_lim : Tendsto u atTop (𝓝 x) :=
        (tendsto_toWeakSpace_iff_of_finiteDimensional (E := E)).mp hu_wlim
      exact hPK.1 ⟨φ, u, hφ, hu_mem, hu_lim⟩
    · intro x hx
      obtain ⟨u, hu_mem, hu_lim⟩ := hPK.2 hx
      exact ⟨u, hu_lim, hu_mem⟩
  · exact setMoscoConverges_implies_pkConverges

end NormedPKMosco

section GraphicalConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The graph `gph A := {(x, u) | u ∈ A x}` of a set-valued operator `A : SetValuedOperator H`. -/
def opGraph (A : SetValuedOperator H) : Set (H × H) :=
  {p : H × H | p.2 ∈ A p.1}

/-- Sequential graphical (Painlevé–Kuratowski) convergence `Aₙ →G A₀` of set-valued operators. -/
def GraphConverges (A : ℕ → SetValuedOperator H) (A₀ : SetValuedOperator H) : Prop :=
  PKConverges (fun n ↦ opGraph (A n)) (opGraph A₀)

/-- Extended-real representation of a real function `f` with effective domain `s`. -/
noncomputable def erealOfOn (f : H → ℝ) (s : Set H) (x : H) : EReal := by
  classical exact if x ∈ s then (f x : EReal) else ⊤

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem erealOfOn_of_mem {f : H → ℝ} {s : Set H} {x : H} (hx : x ∈ s) :
    erealOfOn f s x = (f x : EReal) := by
  classical simp [erealOfOn, hx]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem erealOfOn_of_notMem {f : H → ℝ} {s : Set H} {x : H} (hx : x ∉ s) :
    erealOfOn f s x = ⊤ := by
  classical simp [erealOfOn, hx]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem erealOfOn_ne_bot (f : H → ℝ) (s : Set H) (x : H) :
    erealOfOn f s x ≠ ⊥ := by
  classical by_cases hx : x ∈ s <;> simp [erealOfOn, hx]

/-- **Resolvent characterization of graphical convergence** for maximal monotone operators on
arbitrary complete real Hilbert spaces: `Aₙ →G A₀` iff `J_{γ, Aₙ} z → J_{γ, A₀} z` strongly for
every `z ∈ H` (for any fixed `γ > 0`).
Adapted from [bauschke2017]; differs from the cited statement in formalization scope. -/
@[main_result, cite bauschke2017 "Section 23.1, graphical convergence and resolvents"
  (relation := adapted), nolint unusedArguments]
theorem graphConverges_iff_resolvent_tendsto [CompleteSpace H]
    {A : ℕ → SetValuedOperator H} {A₀ : SetValuedOperator H}
    {J : ℕ → H → H} {J₀ : H → H} {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ n, (A n).IsMaximallyMonotone) (hA₀ : A₀.IsMaximallyMonotone)
    (hJ : ∀ n, (A n).IsResolvent γ (J n)) (hJ₀ : A₀.IsResolvent γ J₀) :
    GraphConverges A A₀ ↔ ∀ z : H, Tendsto (fun n ↦ J n z) atTop (𝓝 (J₀ z)) := by
  constructor
  · intro hG z
    let p₀ : H := J₀ z
    let u₀ : H := γ⁻¹ • (z - p₀)
    have hu₀ : (p₀, u₀) ∈ opGraph A₀ := hJ₀.yosida_mem hγ.ne' z
    obtain ⟨w, hw_ev, hw_lim⟩ := hG.2 hu₀
    let x : ℕ → H := fun n ↦ (w n).1
    let v : ℕ → H := fun n ↦ (w n).2
    have hx_lim : Tendsto x atTop (𝓝 p₀) := continuous_fst.continuousAt.tendsto.comp hw_lim
    have hv_lim : Tendsto v atTop (𝓝 u₀) := continuous_snd.continuousAt.tendsto.comp hw_lim
    have hnorm_sq : ∀ᶠ n in atTop,
        ‖J n z - p₀‖ ^ 2 ≤
          (γ * ‖u₀ - v n‖ + ‖x n - p₀‖) * ‖J n z - p₀‖ +
          γ * ‖u₀ - v n‖ * ‖x n - p₀‖ := by
      filter_upwards [hw_ev] with n hwn
      have hp_mem : γ⁻¹ • (z - J n z) ∈ A n (J n z) := (hJ n).yosida_mem hγ.ne' z
      have hmono := (hA n).isMonotone hp_mem hwn
      have hsplit : γ⁻¹ • (z - J n z) - v n = (u₀ - v n) - γ⁻¹ • (J n z - p₀) := by
        dsimp only [u₀]
        have : z - J n z = (z - p₀) - (J n z - p₀) := by abel
        rw [this, smul_sub]; abel
      rw [hsplit, inner_sub_left, real_inner_smul_left] at hmono
      have hpx : J n z - x n = (J n z - p₀) - (x n - p₀) := by abel
      have h1 : ⟪J n z - p₀, J n z - x n⟫_ℝ =
          ‖J n z - p₀‖ ^ 2 - ⟪J n z - p₀, x n - p₀⟫_ℝ := by
        rw [hpx, inner_sub_right, real_inner_self_eq_norm_sq]
      rw [h1] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hγ.le
      rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
      have hcs1 : ⟪u₀ - v n, J n z - x n⟫_ℝ ≤
          ‖u₀ - v n‖ * ‖J n z - p₀‖ + ‖u₀ - v n‖ * ‖x n - p₀‖ := by
        calc ⟪u₀ - v n, J n z - x n⟫_ℝ
            ≤ ‖u₀ - v n‖ * ‖J n z - x n‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖u₀ - v n‖ * (‖J n z - p₀‖ + ‖x n - p₀‖) := by
              rw [hpx]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ = _ := mul_add _ _ _
      have hcs1' : γ * ⟪u₀ - v n, J n z - (w n).1⟫_ℝ ≤
          γ * (‖u₀ - v n‖ * ‖J n z - p₀‖ + ‖u₀ - v n‖ * ‖x n - p₀‖) :=
        mul_le_mul_of_nonneg_left hcs1 hγ.le
      have hcs2 : ⟪J n z - p₀, x n - p₀⟫_ℝ ≤ ‖J n z - p₀‖ * ‖x n - p₀‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hu_t : Tendsto (fun n ↦ ‖u₀ - v n‖) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using (hv_lim.sub_const u₀).norm
    have hx_t : Tendsto (fun n ↦ ‖x n - p₀‖) atTop (𝓝 0) := by
      simpa using (hx_lim.sub_const p₀).norm
    have hcoeff_t : Tendsto (fun n ↦ γ * ‖u₀ - v n‖ + ‖x n - p₀‖) atTop (𝓝 0) := by
      simpa using (hu_t.const_mul γ).add hx_t
    have hconst_t : Tendsto (fun n ↦ γ * ‖u₀ - v n‖ * ‖x n - p₀‖) atTop (𝓝 0) := by
      simpa using (hu_t.const_mul γ).mul hx_t
    have h1 := hcoeff_t.eventually (Iio_mem_nhds (half_pos hε))
    have h2 := hconst_t.eventually (Iio_mem_nhds (show 0 < ε ^ 2 / 4 by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnorm_sq.and (h1.and h2))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hsq, hc1, hc2⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra hge
    push Not at hge
    nlinarith [norm_nonneg (J n z - p₀)]
  · intro hres
    refine ⟨?_, ?_⟩
    · rintro ⟨x₀, u₀⟩ ⟨φ, w, hφ, hw_mem, hw_lim⟩
      let x : ℕ → H := fun k ↦ (w k).1
      let u : ℕ → H := fun k ↦ (w k).2
      have hx_lim : Tendsto x atTop (𝓝 x₀) := continuous_fst.continuousAt.tendsto.comp hw_lim
      have hu_lim : Tendsto u atTop (𝓝 u₀) := continuous_snd.continuousAt.tendsto.comp hw_lim
      let z : ℕ → H := fun k ↦ x k + γ • u k
      let z₀ : H := x₀ + γ • u₀
      have hz_lim : Tendsto z atTop (𝓝 z₀) := hx_lim.add (hu_lim.const_smul γ)
      have hx_eq : ∀ k, x k = J (φ k) (z k) := fun k ↦
        (((hJ (φ k)).apply_eq_iff_residual_mem (hA (φ k)).isMonotone hγ).mpr
          (by
            have hres_eq : γ⁻¹ • (z k - x k) = u k := by
              dsimp only [z]; rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
            rw [hres_eq]; exact hw_mem k)).symm
      have hJ_lip : ∀ k, ‖J (φ k) (z k) - J (φ k) z₀‖ ≤ ‖z k - z₀‖ := fun k ↦ by
        have hfne := (hJ (φ k)).firmlyNonexpansive (hA (φ k)).isMonotone hγ.le (z k) z₀
        have hcs :=
          (le_abs_self _).trans (abs_real_inner_le_norm (J (φ k) (z k) - J (φ k) z₀) (z k - z₀))
        by_cases heq : J (φ k) (z k) = J (φ k) z₀
        · simp [heq]
        · have hpos : 0 < ‖J (φ k) (z k) - J (φ k) z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_mul_le_mul_left (by simpa [sq, mul_comm] using hfne.trans hcs) hpos
      have hx_to_J₀ : Tendsto x atTop (𝓝 (J₀ z₀)) := by
        have hz_norm : Tendsto (fun k ↦ ‖z k - z₀‖) atTop (𝓝 0) := by
          simpa using (hz_lim.sub_const z₀).norm
        have hsub_t : Tendsto (fun k ↦ x k - J (φ k) z₀) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun k ↦ by change ‖x k - J (φ k) z₀‖ ≤ _; rw [hx_eq k]; exact hJ_lip k)
              hz_norm)
        have hJ_sub : Tendsto (fun k ↦ J (φ k) z₀) atTop (𝓝 (J₀ z₀)) :=
          (hres z₀).comp hφ.tendsto_atTop
        simpa only [sub_add_cancel, zero_add] using hsub_t.add hJ_sub
      have hx₀_eq : x₀ = J₀ z₀ := tendsto_nhds_unique hx_lim hx_to_J₀
      change u₀ ∈ A₀ x₀
      rw [hx₀_eq]
      have hu₀_eq : u₀ = γ⁻¹ • (z₀ - J₀ z₀) := by
        rw [← hx₀_eq]; dsimp only [z₀]; rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
      rw [hu₀_eq]
      exact hJ₀.yosida_mem hγ.ne' z₀
    · rintro ⟨x₀, u₀⟩ hu₀
      let z₀ : H := x₀ + γ • u₀
      have hJ₀_eq : J₀ z₀ = x₀ :=
        (hJ₀.apply_eq_iff_residual_mem hA₀.isMonotone hγ).mpr
          (by rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']; exact hu₀)
      refine ⟨fun n ↦ (J n z₀, γ⁻¹ • (z₀ - J n z₀)),
        Eventually.of_forall fun n ↦ (hJ n).yosida_mem hγ.ne' z₀, ?_⟩
      have hx_lim : Tendsto (fun n ↦ J n z₀) atTop (𝓝 x₀) := by
        simpa only [hJ₀_eq] using hres z₀
      have hu_lim : Tendsto (fun n ↦ γ⁻¹ • (z₀ - J n z₀)) atTop (𝓝 u₀) := by
        have := (tendsto_const_nhds (x := z₀).sub hx_lim).const_smul γ⁻¹
        simpa [z₀, inv_smul_smul₀ hγ.ne'] using this
      exact hx_lim.prodMk_nhds hu_lim

end GraphicalConvergence

section AttouchTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma resolvent_lipschitz_one {A : SetValuedOperator H} {J : H → H} {γ : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 ≤ γ) (z₁ z₂ : H) :
    ‖J z₁ - J z₂‖ ≤ ‖z₁ - z₂‖ := by
  have hfne := hJ.firmlyNonexpansive hA hγ z₁ z₂
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (J z₁ - J z₂) (z₁ - z₂))
  by_cases heq : J z₁ = J z₂
  · simp [heq]
  · have hpos : 0 < ‖J z₁ - J z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    exact le_of_mul_le_mul_left (by simpa [sq, mul_comm] using hfne.trans hcs) hpos

omit [CompleteSpace H] in
private lemma proximalPoint_unique_of_convex {f : H → ℝ} {s : Set H} {γ : ℝ} {z p₁ p₂ : H}
    (hf : ConvexOn ℝ s f) (hγ : 0 < γ)
    (hp₁ : p₁ ∈ proximalPoints γ f s z) (hp₂ : p₂ ∈ proximalPoints γ f s z) :
    p₁ = p₂ := by
  have hA := isMonotone_subdifferentialOn f s
  have h1 : p₁ ∈ (subdifferentialOn f s).resolvent γ z := by
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ]; exact hp₁
  have h2 : p₂ ∈ (subdifferentialOn f s).resolvent γ z := by
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ]; exact hp₂
  exact hA.eq_of_mem_resolvent hγ.le h1 h2

/-- **Attouch's Moreau–Yosida convergence theorem** on arbitrary complete real Hilbert spaces
(closing the theorem referenced in `MoscoEpiConvergence.lean`): under Mosco convergence
`erealOfOn (f n) (s n) →M erealOfOn f₀ s₀` and a convergent anchor subgradient sequence
`uₙ ∈ ∂fₙ(xₙ)` with `xₙ → x₀`, `uₙ → u₀`, `fₙ(xₙ) → f₀(x₀)`, both the Moreau envelopes and the
resolvent (proximal) points converge strongly for every `γ > 0` and `z ∈ H`.
Adapted from [mosco1969]; differs from the cited statement in formalization scope. -/
@[main_result, cite mosco1969
  "Theorem 1.13 / Attouch Moreau–Yosida convergence under Mosco convergence"
  (relation := adapted)]
theorem mosco_moreau_envelope_tendsto_hilbert
    {f : ℕ → H → ℝ} {s : ℕ → Set H} {f₀ : H → ℝ} {s₀ : Set H}
    {J : ℕ → H → H} {J₀ : H → H} {γ : ℝ} (hγ : 0 < γ)
    (hf : ∀ n, ConvexOn ℝ (s n) (f n))
    (hJ : ∀ n, (subdifferentialOn (f n) (s n)).IsResolvent γ (J n))
    (hf₀ : ConvexOn ℝ s₀ f₀)
    (hJ₀ : (subdifferentialOn f₀ s₀).IsResolvent γ J₀)
    (hM : MoscoConverges (fun n ↦ erealOfOn (f n) (s n)) (erealOfOn f₀ s₀))
    {x₀ u₀ : H} {x u : ℕ → H}
    (hu_mem : ∀ n, u n ∈ subdifferentialOn (f n) (s n) (x n))
    (hx_lim : Tendsto x atTop (𝓝 x₀)) (hu_lim : Tendsto u atTop (𝓝 u₀))
    (hf_lim : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (f₀ x₀)))
    (z : H) :
    Tendsto (fun n ↦ moreauEnvelope γ (f n) (s n) z) atTop (𝓝 (moreauEnvelope γ f₀ s₀ z)) ∧
    Tendsto (fun n ↦ J n z) atTop (𝓝 (J₀ z)) := by
  let p : ℕ → H := fun n ↦ J n z
  let p₀ : H := J₀ z
  have hp_mem : ∀ n, p n ∈ proximalPoints γ (f n) (s n) z := fun n ↦ by
    rw [proximalPoints_eq_resolvent_subdifferentialOn (hf n) hγ]; exact hJ n z
  have hp₀_mem : p₀ ∈ proximalPoints γ f₀ s₀ z := by
    rw [proximalPoints_eq_resolvent_subdifferentialOn hf₀ hγ]; exact hJ₀ z
  have he_eq : ∀ n, moreauEnvelope γ (f n) (s n) z =
      f n (p n) + γ⁻¹ * ‖p n - z‖ ^ 2 / 2 := fun n ↦
    moreauEnvelope_eq_of_mem_proximalPoints (hp_mem n)
  have he₀_eq : moreauEnvelope γ f₀ s₀ z = f₀ p₀ + γ⁻¹ * ‖p₀ - z‖ ^ 2 / 2 :=
    moreauEnvelope_eq_of_mem_proximalPoints hp₀_mem
  -- Upper bound on `limsup e_n(z)` via recovery sequence for any `y ∈ s₀`.
  have h_env_limsup : ∀ y ∈ s₀,
      Filter.limsup (fun n ↦ ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal)) atTop ≤
        ((f₀ y + γ⁻¹ * ‖y - z‖ ^ 2 / 2 : ℝ) : EReal) := by
    intro y hy
    obtain ⟨w, hw_lim, hw_ls⟩ := hM.2 y
    have hle_w : ∀ n, ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal) ≤
        erealOfOn (f n) (s n) (w n) + ((γ⁻¹ * ‖w n - z‖ ^ 2 / 2 : ℝ) : EReal) := by
      intro n
      by_cases hwn : w n ∈ s n
      · rw [erealOfOn_of_mem hwn, ← EReal.coe_add, EReal.coe_le_coe_iff, he_eq n]
        exact (hp_mem n).2 hwn
      · rw [erealOfOn_of_notMem hwn, EReal.top_add_coe]; exact le_top
    have hqt : Tendsto (fun n ↦ γ⁻¹ * ‖w n - z‖ ^ 2 / 2) atTop
        (𝓝 (γ⁻¹ * ‖y - z‖ ^ 2 / 2)) :=
      (((hw_lim.sub_const z).norm.pow 2).const_mul γ⁻¹).div_const 2
    calc Filter.limsup (fun n ↦ ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal)) atTop
        ≤ Filter.limsup (fun n ↦ erealOfOn (f n) (s n) (w n) +
            ((γ⁻¹ * ‖w n - z‖ ^ 2 / 2 : ℝ) : EReal)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hle_w)
      _ ≤ Filter.limsup (fun n ↦ erealOfOn (f n) (s n) (w n)) atTop +
            ((γ⁻¹ * ‖y - z‖ ^ 2 / 2 : ℝ) : EReal) :=
          limsup_add_coe_le_limsup_add'' hqt
      _ ≤ erealOfOn f₀ s₀ y + ((γ⁻¹ * ‖y - z‖ ^ 2 / 2 : ℝ) : EReal) :=
          add_le_add hw_ls le_rfl
      _ = ((f₀ y + γ⁻¹ * ‖y - z‖ ^ 2 / 2 : ℝ) : EReal) := by
          rw [erealOfOn_of_mem hy, ← EReal.coe_add]
  -- Uniform boundedness of `p n` via the anchor subgradient pair `(x n, u n)`.
  have hC_ev : ∀ᶠ n in atTop,
      moreauEnvelope γ (f n) (s n) z ≤ moreauEnvelope γ f₀ s₀ z + 1 := by
    have hlt : Filter.limsup (fun n ↦ ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal)) atTop <
        ((moreauEnvelope γ f₀ s₀ z + 1 : ℝ) : EReal) :=
      (h_env_limsup p₀ hp₀_mem.1).trans_lt (by rw [← he₀_eq, EReal.coe_lt_coe_iff]; linarith)
    exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le
  have hp_bdd : ∃ R : ℝ, ∀ n, ‖p n‖ ≤ R := by
    let C : ℝ := moreauEnvelope γ f₀ s₀ z + 1
    let M₁ : ℝ := ‖u₀‖ + 1
    let M₂ : ℝ := ‖z - x₀‖ + 1
    let B : ℝ := max (C - (f₀ x₀ - 1) + M₁ * M₂) 0
    let R₀ : ℝ := 2 * γ * M₁ + Real.sqrt (2 * γ * B) + 1
    have hf_lo : ∀ᶠ n in atTop, f₀ x₀ - 1 ≤ f n (x n) :=
      (hf_lim.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hu_hi : ∀ᶠ n in atTop, ‖u n‖ ≤ M₁ :=
      (hu_lim.norm.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hx_hi : ∀ᶠ n in atTop, ‖z - x n‖ ≤ M₂ :=
      ((tendsto_const_nhds.sub hx_lim).norm.eventually (Iio_mem_nhds (by linarith))).mono
        fun _ h ↦ h.le
    have h_ev : ∀ᶠ n in atTop, ‖p n - z‖ ≤ R₀ := by
      filter_upwards [hC_ev, hf_lo, hu_hi, hx_hi] with n hCn hfn hun hxn
      have hsub := (hu_mem n).2 (p n) (hp_mem n).1
      rw [he_eq n] at hCn
      have hcs : -⟪u n, p n - x n⟫_ℝ ≤ M₁ * (‖p n - z‖ + M₂) := by
        have h1 : -⟪u n, p n - x n⟫_ℝ ≤ ‖u n‖ * ‖p n - x n‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have h2 : ‖p n - x n‖ ≤ ‖p n - z‖ + ‖z - x n‖ := by
          have : p n - x n = (p n - z) + (z - x n) := by abel
          rw [this]; exact norm_add_le _ _
        have h3 : ‖u n‖ * ‖p n - x n‖ ≤ M₁ * (‖p n - z‖ + M₂) :=
          mul_le_mul hun (by linarith) (norm_nonneg _) (by positivity)
        linarith
      have hquad : γ⁻¹ * ‖p n - z‖ ^ 2 / 2 ≤ M₁ * ‖p n - z‖ + B := by
        have : C - (f₀ x₀ - 1) + M₁ * M₂ ≤ B := le_max_left _ _
        linarith
      have hsq : ‖p n - z‖ ^ 2 ≤ 2 * γ * M₁ * ‖p n - z‖ + 2 * γ * B := by
        have h := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2 * γ by positivity)
        have hcancel : 2 * γ * (γ⁻¹ * ‖p n - z‖ ^ 2 / 2) = ‖p n - z‖ ^ 2 := by
          field_simp [hγ.ne']
        linarith
      by_contra hgt
      push Not at hgt
      have hsq_r : Real.sqrt (2 * γ * B) ^ 2 = 2 * γ * B :=
        Real.sq_sqrt (mul_nonneg (by positivity) (le_max_right _ _))
      dsimp only [R₀] at hgt
      have hM1_nn : 0 ≤ 2 * γ * M₁ := by positivity
      have hrt_nn : 0 ≤ Real.sqrt (2 * γ * B) := Real.sqrt_nonneg _
      nlinarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k ↦ ‖p k‖) + R₀ + ‖z‖, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · have hle := Finset.le_sup' (fun k ↦ ‖p k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      have : 0 ≤ R₀ := by dsimp only [R₀]; positivity
      linarith [norm_nonneg z]
    · have h1 := hN n (Nat.le_of_not_le hn)
      have htri := norm_add_le (p n - z) z
      rw [sub_add_cancel] at htri
      have hnn : 0 ≤ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun k ↦ ‖p k‖) :=
        (norm_nonneg (p 0)).trans
          (Finset.le_sup' (fun k ↦ ‖p k‖) (Finset.mem_range.mpr (Nat.succ_pos N)))
      linarith
  obtain ⟨R, hR⟩ := hp_bdd
  -- Prove a single paired subsequential convergence lemma for `(e_n(z), p_n)`.
  have hsub_pair : ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧
        Tendsto (fun k ↦ moreauEnvelope γ (f (ψ (ρ k))) (s (ψ (ρ k))) z) atTop
          (𝓝 (moreauEnvelope γ f₀ s₀ z)) ∧
        Tendsto (fun k ↦ p (ψ (ρ k))) atTop (𝓝 p₀) := by
    intro ψ hψ
    have hbdd_ψ : Bornology.IsBounded (range fun k ↦ p (ψ k)) :=
      isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR (ψ k)⟩
    obtain ⟨q, ρ, hρ, hq_wlim⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd_ψ
    let χ : ℕ → ℕ := ψ ∘ ρ
    have hχ : StrictMono χ := hψ.comp hρ
    classical
    let extP : ℕ → H := fun n ↦ if h : ∃ k, χ k = n then p (χ h.choose) else q
    have hext_at : ∀ k, extP (χ k) = p (χ k) := fun k ↦ by
      have hex : ∃ j, χ j = χ k := ⟨k, rfl⟩
      simp only [extP, dite_eq_left hex]
      exact congrArg (fun j ↦ p (χ j)) (hχ.injective hex.choose_spec)
    have hext_wlim : Tendsto (fun n ↦ toWeakSpace ℝ H (extP n)) atTop (𝓝 (toWeakSpace ℝ H q)) := by
      rw [tendsto_toWeakSpace_iff]
      intro ℓ
      have hℓ := Metric.tendsto_atTop.mp (tendsto_toWeakSpace_iff.mp hq_wlim ℓ)
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨K, hK⟩ := hℓ δ hδ
      refine ⟨χ K, fun n hn ↦ ?_⟩
      by_cases h : ∃ k, χ k = n
      · simp only [extP, dite_eq_left h]
        exact hK h.choose (hχ.le_iff_le.mp (h.choose_spec.symm ▸ hn))
      · simp [extP, dite_eq_right h, hδ]
    have hf_liminf : erealOfOn f₀ s₀ q ≤
        Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (p (χ k))) atTop := by
      calc erealOfOn f₀ s₀ q
          ≤ Filter.liminf (fun n ↦ erealOfOn (f n) (s n) (extP n)) atTop := hM.1 q extP hext_wlim
        _ ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (extP (χ k))) atTop :=
            liminf_le_liminf_comp_ereal'' hχ.tendsto_atTop
        _ = _ := by simp_rw [hext_at]
    have hq_quad_lim : Tendsto (fun k ↦ γ⁻¹ * (‖q - z‖ ^ 2 + 2 * ⟪p (χ k) - q, q - z⟫_ℝ) / 2)
        atTop (𝓝 (γ⁻¹ * ‖q - z‖ ^ 2 / 2)) := by
      have hw : Tendsto (fun k ↦ ⟪p (χ k) - q, q - z⟫_ℝ) atTop (𝓝 0) := by
        have h0 := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (q - z)
        have hsub := h0.sub_const ⟪q, q - z⟫_ℝ
        simpa [χ, Function.comp_def, inner_sub_left, sub_self] using hsub
      simpa using (((hw.const_mul 2).const_add (‖q - z‖ ^ 2)).const_mul γ⁻¹).div_const 2
    have h_env_liminf :
        erealOfOn f₀ s₀ q + ((γ⁻¹ * ‖q - z‖ ^ 2 / 2 : ℝ) : EReal) ≤
          Filter.liminf (fun k ↦ ((moreauEnvelope γ (f (χ k)) (s (χ k)) z : ℝ) : EReal)) atTop := by
      calc erealOfOn f₀ s₀ q + ((γ⁻¹ * ‖q - z‖ ^ 2 / 2 : ℝ) : EReal)
          ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (p (χ k))) atTop +
              ((γ⁻¹ * ‖q - z‖ ^ 2 / 2 : ℝ) : EReal) := add_le_add hf_liminf le_rfl
        _ ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (p (χ k)) +
              ((γ⁻¹ * (‖q - z‖ ^ 2 + 2 * ⟪p (χ k) - q, q - z⟫_ℝ) / 2 : ℝ) : EReal)) atTop :=
            add_liminf_le_liminf_add_coe'' hq_quad_lim
        _ ≤ Filter.liminf
              (fun k ↦ ((moreauEnvelope γ (f (χ k)) (s (χ k)) z : ℝ) : EReal)) atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
            rw [erealOfOn_of_mem (hp_mem (χ k)).1, ← EReal.coe_add, EReal.coe_le_coe_iff,
              he_eq (χ k)]
            have hexp : ‖p (χ k) - z‖ ^ 2 =
                ‖q - z‖ ^ 2 + 2 * ⟪p (χ k) - q, q - z⟫_ℝ + ‖p (χ k) - q‖ ^ 2 := by
              rw [show p (χ k) - z = (p (χ k) - q) + (q - z) by abel, norm_add_sq_real]
              ring
            rw [hexp]
            have : 0 ≤ γ⁻¹ * ‖p (χ k) - q‖ ^ 2 / 2 := by positivity
            linarith
    have h_env_ls_p₀ :
        Filter.limsup (fun k ↦ ((moreauEnvelope γ (f (χ k)) (s (χ k)) z : ℝ) : EReal)) atTop ≤
          ((moreauEnvelope γ f₀ s₀ z : ℝ) : EReal) := by
      let ev : ℕ → EReal := fun n ↦ ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal)
      have h1 : Filter.limsup (fun k ↦ ev (χ k)) atTop ≤ Filter.limsup ev atTop :=
        limsup_comp_le_limsup_ereal'' (u := ev) hχ.tendsto_atTop
      have h2 : Filter.limsup ev atTop ≤ ((f₀ p₀ + γ⁻¹ * ‖p₀ - z‖ ^ 2 / 2 : ℝ) : EReal) :=
        h_env_limsup p₀ hp₀_mem.1
      rw [← he₀_eq] at h2
      exact h1.trans h2
    have hq_le_p₀ : erealOfOn f₀ s₀ q + ((γ⁻¹ * ‖q - z‖ ^ 2 / 2 : ℝ) : EReal) ≤
        ((f₀ p₀ + γ⁻¹ * ‖p₀ - z‖ ^ 2 / 2 : ℝ) : EReal) :=
      h_env_liminf.trans (liminf_le_limsup_ereal''.trans (by rwa [he₀_eq] at h_env_ls_p₀))
    have hq_s₀ : q ∈ s₀ := by
      by_contra hnot
      rw [erealOfOn_of_notMem hnot, EReal.top_add_coe] at hq_le_p₀
      exact absurd hq_le_p₀ (not_le_of_gt (EReal.coe_lt_top _))
    have hq_mem : q ∈ proximalPoints γ f₀ s₀ z := by
      refine ⟨hq_s₀, fun y hy ↦ ?_⟩
      rw [erealOfOn_of_mem hq_s₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq_le_p₀
      exact hq_le_p₀.trans (hp₀_mem.2 hy)
    have hq_eq : q = p₀ := proximalPoint_unique_of_convex hf₀ hγ hq_mem hp₀_mem
    subst hq_eq
    have he_tend : Tendsto (fun k ↦ moreauEnvelope γ (f (χ k)) (s (χ k)) z) atTop
        (𝓝 (moreauEnvelope γ f₀ s₀ z)) := by
      have he_ereal : Tendsto (fun k ↦ ((moreauEnvelope γ (f (χ k)) (s (χ k)) z : ℝ) : EReal))
          atTop (𝓝 ((moreauEnvelope γ f₀ s₀ z : ℝ) : EReal)) := by
        refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
        · exact Filter.eventually_lt_of_lt_liminf (hb.trans_le (by
            rwa [erealOfOn_of_mem hp₀_mem.1, ← EReal.coe_add, ← he₀_eq] at h_env_liminf))
        · exact Filter.eventually_lt_of_limsup_lt (h_env_ls_p₀.trans_lt hb)
      exact (EReal.tendsto_coe.mp he_ereal)
    have hp_tend : Tendsto (fun k ↦ p (χ k)) atTop (𝓝 p₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := γ⁻¹ * ε ^ 2 / 8
      have hδ : 0 < δ := by positivity
      have hf_ev : ∀ᶠ k in atTop, f₀ p₀ - δ < f (χ k) (p (χ k)) := by
        have hlt : ((f₀ p₀ - δ : ℝ) : EReal) <
            Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (p (χ k))) atTop :=
          (by rw [erealOfOn_of_mem hp₀_mem.1, EReal.coe_lt_coe_iff]; linarith :
            ((f₀ p₀ - δ : ℝ) : EReal) < erealOfOn f₀ s₀ p₀).trans_le hf_liminf
        exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun k hk ↦ by
          rw [erealOfOn_of_mem (hp_mem (χ k)).1, EReal.coe_lt_coe_iff] at hk; exact hk
      have he_ev : ∀ᶠ k in atTop,
          moreauEnvelope γ (f (χ k)) (s (χ k)) z < moreauEnvelope γ f₀ s₀ z + δ :=
        he_tend.eventually (Iio_mem_nhds (by linarith))
      have hin_ev : ∀ᶠ k in atTop, -δ < γ⁻¹ * ⟪p (χ k) - p₀, p₀ - z⟫_ℝ := by
        have hw : Tendsto (fun k ↦ γ⁻¹ * ⟪p (χ k) - p₀, p₀ - z⟫_ℝ) atTop (𝓝 0) := by
          have h0 := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (p₀ - z)
          simpa [χ, Function.comp_def, inner_sub_left, sub_self] using
            (h0.sub_const ⟪p₀, p₀ - z⟫_ℝ).const_mul γ⁻¹
        exact hw.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf_ev.and (he_ev.and hin_ev))
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hN k hk
      rw [dist_eq_norm]
      have hexp : ‖p (χ k) - z‖ ^ 2 =
          ‖p₀ - z‖ ^ 2 + 2 * ⟪p (χ k) - p₀, p₀ - z⟫_ℝ + ‖p (χ k) - p₀‖ ^ 2 := by
        rw [show p (χ k) - z = (p (χ k) - p₀) + (p₀ - z) by abel, norm_add_sq_real]; ring
      have hsq_lt : γ⁻¹ * ‖p (χ k) - p₀‖ ^ 2 / 2 < 3 * δ := by
        rw [he_eq (χ k), he₀_eq] at h2
        rw [hexp] at h2
        linarith
      have hε_sq : ‖p (χ k) - p₀‖ ^ 2 < ε ^ 2 := by
        have h := mul_lt_mul_of_pos_left hsq_lt (show 0 < 2 * γ by positivity)
        have hc1 : 2 * γ * (γ⁻¹ * ‖p (χ k) - p₀‖ ^ 2 / 2) = ‖p (χ k) - p₀‖ ^ 2 := by
          field_simp [hγ.ne']
        have hc2 : 2 * γ * (3 * δ) = (3 / 4) * ε ^ 2 := by
          dsimp only [δ]; field_simp [hγ.ne']; ring
        rw [hc1, hc2] at h; linarith [sq_pos_of_pos hε]
      nlinarith [norm_nonneg (p (χ k) - p₀)]
    exact ⟨ρ, hρ, he_tend, hp_tend⟩
  constructor
  · refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨ρ₁, _, hφρ₁⟩ := exists_strictMono_of_tendsto_atTop'' hφ
    obtain ⟨ρ₂, _, he, _⟩ := hsub_pair (φ ∘ ρ₁) hφρ₁
    exact ⟨ρ₁ ∘ ρ₂, he⟩
  · refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨ρ₁, _, hφρ₁⟩ := exists_strictMono_of_tendsto_atTop'' hφ
    obtain ⟨ρ₂, _, _, hp⟩ := hsub_pair (φ ∘ ρ₁) hφρ₁
    exact ⟨ρ₁ ∘ ρ₂, hp⟩

/-- **Attouch's theorem on arbitrary complete real Hilbert spaces** (Attouch 1984 / Mosco 1969):
for proper closed convex functionals `fₙ, f₀` on `H`, Mosco convergence
`erealOfOn (f n) (s n) →M erealOfOn f₀ s₀` holds **if and only if** the subdifferentials converge
graphically (`subdifferentialOn (f n) (s n) →G subdifferentialOn f₀ s₀`) AND there exists a
normalized convergent graph sequence `uₙ ∈ ∂fₙ(xₙ)` with `xₙ → x₀`, `uₙ → u₀`,
`fₙ(xₙ) → f₀(x₀)`.
Adapted from [mosco1969]; differs from the cited statement in formalization scope. -/
@[main_result, cite mosco1969
  "Theorem 1.13 / Attouch graphical convergence of convex subdifferentials"
  (relation := adapted)]
theorem attouch_subdiff_graph_iff_mosco
    {f : ℕ → H → ℝ} {s : ℕ → Set H} {f₀ : H → ℝ} {s₀ : Set H}
    (hf : ∀ n, ConvexOn ℝ (s n) (f n)) (hne : ∀ n, (s n).Nonempty)
    (hepi : ∀ n, IsClosed {p : H × ℝ | p.1 ∈ s n ∧ f n p.1 ≤ p.2})
    (hf₀ : ConvexOn ℝ s₀ f₀) (hne₀ : s₀.Nonempty)
    (hepi₀ : IsClosed {p : H × ℝ | p.1 ∈ s₀ ∧ f₀ p.1 ≤ p.2}) :
    MoscoConverges (fun n ↦ erealOfOn (f n) (s n)) (erealOfOn f₀ s₀) ↔
      GraphConverges (fun n ↦ subdifferentialOn (f n) (s n)) (subdifferentialOn f₀ s₀) ∧
      ∃ (x₀ u₀ : H) (x u : ℕ → H),
        u₀ ∈ subdifferentialOn f₀ s₀ x₀ ∧
        (∀ n, u n ∈ subdifferentialOn (f n) (s n) (x n)) ∧
        Tendsto x atTop (𝓝 x₀) ∧
        Tendsto u atTop (𝓝 u₀) ∧
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (f₀ x₀)) := by
  have hA : ∀ n, (subdifferentialOn (f n) (s n)).IsMaximallyMonotone :=
    fun n ↦ isMaximallyMonotone_subdifferentialOn (hf n) (hne n) (hepi n)
  have hA₀ : (subdifferentialOn f₀ s₀).IsMaximallyMonotone :=
    isMaximallyMonotone_subdifferentialOn hf₀ hne₀ hepi₀
  have hres_ex : ∀ (γ : ℝ), 0 < γ →
      ∃ (J : ℕ → H → H) (J₀ : H → H),
        (∀ n, (subdifferentialOn (f n) (s n)).IsResolvent γ (J n)) ∧
        (subdifferentialOn f₀ s₀).IsResolvent γ J₀ := by
    intro γ hγ
    choose J hJ using fun n ↦ (hA n).exists_isResolvent hγ
    obtain ⟨J₀, hJ₀⟩ := hA₀.exists_isResolvent hγ
    exact ⟨J, J₀, hJ, hJ₀⟩
  constructor
  · intro hM
    -- Pick a base point `(x₀, u₀) ∈ gph ∂f₀` via the resolvent at `γ = 1`.
    obtain ⟨J, J₀, hJ, hJ₀⟩ := hres_ex 1 one_pos
    obtain ⟨a₀, ha₀⟩ := hne₀
    let x₀ : H := J₀ a₀
    let u₀ : H := (1 : ℝ)⁻¹ • (a₀ - x₀)
    have hu₀ : u₀ ∈ subdifferentialOn f₀ s₀ x₀ := hJ₀.yosida_mem one_ne_zero a₀
    have hanchor : ∃ (x' u' : ℕ → H),
        (∀ n, u' n ∈ subdifferentialOn (f n) (s n) (x' n)) ∧
        Tendsto x' atTop (𝓝 x₀) ∧ Tendsto u' atTop (𝓝 u₀) ∧
        Tendsto (fun n ↦ f n (x' n)) atTop (𝓝 (f₀ x₀)) := by
      obtain ⟨w₀, hw₀_lim, hw₀_ls⟩ := hM.2 x₀
      have hw₀_ev : ∀ᶠ n in atTop, w₀ n ∈ s n ∧ f n (w₀ n) ≤ f₀ x₀ + 1 := by
        have hlt : Filter.limsup (fun n ↦ erealOfOn (f n) (s n) (w₀ n)) atTop <
            ((f₀ x₀ + 1 : ℝ) : EReal) :=
          hw₀_ls.trans_lt (by rw [erealOfOn_of_mem hu₀.1, EReal.coe_lt_coe_iff]; linarith)
        refine (Filter.eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ ?_
        by_cases hmem : w₀ n ∈ s n
        · rw [erealOfOn_of_mem hmem, EReal.coe_lt_coe_iff] at hn
          exact ⟨hmem, hn.le⟩
        · rw [erealOfOn_of_notMem hmem] at hn
          exact absurd hn (not_lt_of_ge le_top)
      -- Attouch uniform linear minorization lemma via convex combination along recovery sequence.
      have h_unif_minor : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
          ∀ y ∈ s n, -M * (‖y - w₀ n‖ + 1) ≤ f n y := by
        by_contra hno
        push Not at hno
        have hstep : ∀ k m : ℕ, ∃ n : ℕ, m ≤ n ∧ w₀ n ∈ s n ∧ f n (w₀ n) ≤ f₀ x₀ + 1 ∧
            ∃ y ∈ s n, f n y < -(((k : ℝ) + 1) ^ 2) * (‖y - w₀ n‖ + 1) := by
          intro k m
          have hfreq : ∃ᶠ n in atTop,
              ∃ y ∈ s n, f n y < -(((k : ℝ) + 1) ^ 2) * (‖y - w₀ n‖ + 1) :=
            hno (((k : ℝ) + 1) ^ 2) (by positivity)
          obtain ⟨n, ⟨hn_y, hn_m⟩, hw_n⟩ :=
            ((hfreq.and_eventually (Filter.eventually_atTop.mpr ⟨m, fun _ h ↦ h⟩)).and_eventually
              hw₀_ev).exists
          exact ⟨n, hn_m, hw_n.1, hw_n.2, hn_y⟩
        let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) (prev + 1)).choose
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
          Nat.lt_of_succ_le (hstep (k + 1) (φ k + 1)).choose_spec.1
        have hφ_spec : ∀ k : ℕ, w₀ (φ k) ∈ s (φ k) ∧ f (φ k) (w₀ (φ k)) ≤ f₀ x₀ + 1 ∧
            ∃ y ∈ s (φ k), f (φ k) y < -(((k : ℝ) + 1) ^ 2) * (‖y - w₀ (φ k)‖ + 1) := by
          intro k; cases k with
          | zero => exact (hstep 0 0).choose_spec.2
          | succ k => exact (hstep (k + 1) (φ k + 1)).choose_spec.2
        choose y hy_mem hy_lt using fun k ↦ (hφ_spec k).2.2
        let t : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * (‖y k - w₀ (φ k)‖ + 1))
        let z : ℕ → H := fun k ↦ (1 - t k) • w₀ (φ k) + t k • y k
        have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
        have ht_le1 : ∀ k, t k ≤ 1 := fun k ↦ by
          dsimp only [t]; rw [div_le_one (by positivity)]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hd1 : (1 : ℝ) ≤ ‖y k - w₀ (φ k)‖ + 1 := by linarith [norm_nonneg (y k - w₀ (φ k))]
          nlinarith
        have hz_mem : ∀ k, z k ∈ s (φ k) := fun k ↦
          (hf (φ k)).1 (hφ_spec k).1 (hy_mem k) (sub_nonneg.mpr (ht_le1 k)) (ht_pos k).le
            (sub_add_cancel 1 (t k))
        have hz_lim : Tendsto z atTop (𝓝 x₀) := by
          have hdiff : Tendsto (fun k ↦ z k - w₀ (φ k)) atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
            have hzw : z k - w₀ (φ k) = t k • (y k - w₀ (φ k)) := by
              dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
            rw [hzw, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
            dsimp only [t]
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [norm_nonneg (y k - w₀ (φ k))]
          simpa [Function.comp_def, sub_add_cancel, zero_add] using
            hdiff.add (hw₀_lim.comp hφ_mono.tendsto_atTop)
        have hz_val : ∀ k, f (φ k) (z k) ≤ max (f₀ x₀ + 1) 0 - ((k : ℝ) + 1) := by
          intro k
          have hconv := (hf (φ k)).2 (hφ_spec k).1 (hy_mem k)
            (sub_nonneg.mpr (ht_le1 k)) (ht_pos k).le (sub_add_cancel 1 (t k))
          simp only [smul_eq_mul] at hconv
          have h1 : (1 - t k) * f (φ k) (w₀ (φ k)) ≤ max (f₀ x₀ + 1) 0 :=
            calc (1 - t k) * f (φ k) (w₀ (φ k))
                ≤ (1 - t k) * max (f₀ x₀ + 1) 0 :=
                  mul_le_mul_of_nonneg_left ((hφ_spec k).2.1.trans (le_max_left _ _))
                    (sub_nonneg.mpr (ht_le1 k))
              _ ≤ 1 * max (f₀ x₀ + 1) 0 :=
                  mul_le_mul_of_nonneg_right (by linarith [ht_pos k]) (le_max_right _ _)
              _ = max (f₀ x₀ + 1) 0 := one_mul _
          have h2 : t k * f (φ k) (y k) ≤ -((k : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left (hy_lt k).le (ht_pos k).le
            refine this.trans_eq ?_
            dsimp only [t]
            have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            have hd_ne : ‖y k - w₀ (φ k)‖ + 1 ≠ 0 := by positivity
            field_simp [hk_ne, hd_ne]
          dsimp only [z]; linarith
        classical
        let _ : DecidablePred (fun n : ℕ ↦ ∃ k, φ k = n) := Classical.decPred _
        let extZ : ℕ → H := fun n ↦ if h : ∃ k, φ k = n then z h.choose else x₀
        have hext_at : ∀ k, extZ (φ k) = z k := fun k ↦ by
          have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
          simp only [extZ, dite_eq_left hex]
          exact congrArg z (hφ_mono.injective hex.choose_spec)
        have hext_lim : Tendsto extZ atTop (𝓝 x₀) := by
          rw [Metric.tendsto_atTop]; intro δ hδ
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz_lim δ hδ
          refine ⟨φ K, fun n hn ↦ ?_⟩
          by_cases h : ∃ k, φ k = n
          · simp only [extZ, dite_eq_left h]
            exact hK h.choose (hφ_mono.le_iff_le.mp (h.choose_spec.symm ▸ hn))
          · simp [extZ, dite_eq_right h, hδ]
        have hli := hM.1 x₀ extZ hext_lim.toWeakSpace
        have hli_sub : erealOfOn f₀ s₀ x₀ ≤
            Filter.liminf (fun k ↦ erealOfOn (f (φ k)) (s (φ k)) (z k)) atTop := by
          calc erealOfOn f₀ s₀ x₀
              ≤ Filter.liminf (fun n ↦ erealOfOn (f n) (s n) (extZ n)) atTop := hli
            _ ≤ Filter.liminf (fun k ↦ erealOfOn (f (φ k)) (s (φ k)) (extZ (φ k))) atTop :=
                liminf_le_liminf_comp_ereal'' hφ_mono.tendsto_atTop
            _ = _ := by simp_rw [hext_at]
        have hlt_bot : Filter.liminf (fun k ↦ erealOfOn (f (φ k)) (s (φ k)) (z k)) atTop <
            ((f₀ x₀ : ℝ) : EReal) := by
          obtain ⟨K, hK⟩ := exists_nat_gt (max (f₀ x₀ + 1) 0 - f₀ x₀ + 1)
          have hev : ∀ᶠ k in atTop,
              erealOfOn (f (φ k)) (s (φ k)) (z k) ≤ ((f₀ x₀ - 1 : ℝ) : EReal) := by
            filter_upwards [Filter.eventually_atTop.mpr ⟨K, fun _ h ↦ h⟩] with k hk
            rw [erealOfOn_of_mem (hz_mem k), EReal.coe_le_coe_iff]
            have hk_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith [hz_val k]
          have hls : Filter.limsup (fun k ↦ erealOfOn (f (φ k)) (s (φ k)) (z k)) atTop ≤
              ((f₀ x₀ - 1 : ℝ) : EReal) := sInf_le hev
          exact (liminf_le_limsup_ereal''.trans hls).trans_lt
            (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [erealOfOn_of_mem hu₀.1] at hli_sub
        exact not_lt_of_ge hli_sub hlt_bot
      obtain ⟨M, hM_nn, hM_ev⟩ := h_unif_minor
      -- Now use `xₙ := J n a₀` and `uₙ := a₀ - xₙ ∈ ∂fₙ(xₙ)`.
      let x' : ℕ → H := fun n ↦ J n a₀
      let u' : ℕ → H := fun n ↦ (1 : ℝ)⁻¹ • (a₀ - x' n)
      have hp_mem : ∀ n, x' n ∈ proximalPoints 1 (f n) (s n) a₀ := fun n ↦ by
        rw [proximalPoints_eq_resolvent_subdifferentialOn (hf n) one_pos]; exact hJ n a₀
      have hp₀_mem : x₀ ∈ proximalPoints 1 f₀ s₀ a₀ := by
        rw [proximalPoints_eq_resolvent_subdifferentialOn hf₀ one_pos]; exact hJ₀ a₀
      have h_bdd : ∃ R : ℝ, ∀ n, ‖x' n‖ ≤ R := by
        let D₀ : ℝ := ‖a₀ - x₀‖ + 1
        let C₀ : ℝ := f₀ x₀ + 2 + ‖x₀ - a₀‖ ^ 2 / 2
        let B : ℝ := max (C₀ + M * (D₀ + 1)) 0
        let R₀ : ℝ := 2 * M + 2 * B + 1
        have h_ev : ∀ᶠ n in atTop, ‖x' n - a₀‖ ≤ R₀ := by
          have hw_a : ∀ᶠ n in atTop, ‖a₀ - w₀ n‖ ≤ D₀ :=
            ((tendsto_const_nhds.sub hw₀_lim).norm.eventually (Iio_mem_nhds (by linarith))).mono
              fun _ h ↦ h.le
          have hw_q : ∀ᶠ n in atTop, ‖w₀ n - a₀‖ ^ 2 / 2 ≤ ‖x₀ - a₀‖ ^ 2 / 2 + 1 :=
            ((((hw₀_lim.sub_const a₀).norm.pow 2).div_const 2).eventually
              (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
          filter_upwards [hw₀_ev, hM_ev, hw_a, hw_q] with n hwn hMn hwa hwq
          have hle : f n (x' n) + ‖x' n - a₀‖ ^ 2 / 2 ≤ f n (w₀ n) + ‖w₀ n - a₀‖ ^ 2 / 2 := by
            have h0 : proximalObjective 1 (f n) a₀ (x' n) ≤ proximalObjective 1 (f n) a₀ (w₀ n) :=
              (hp_mem n).2 hwn.1
            dsimp only [proximalObjective] at h0
            simpa only [inv_one, one_mul] using h0
          have hmin := hMn (x' n) (hp_mem n).1
          have htri : ‖x' n - w₀ n‖ ≤ ‖x' n - a₀‖ + ‖a₀ - w₀ n‖ := by
            have : x' n - w₀ n = (x' n - a₀) + (a₀ - w₀ n) := by abel
            rw [this]; exact norm_add_le _ _
          have hquad : ‖x' n - a₀‖ ^ 2 / 2 ≤ M * ‖x' n - a₀‖ + B := by
            have hleB : C₀ + M * (D₀ + 1) ≤ B := le_max_left _ _
            have hMw : M * (‖x' n - w₀ n‖ + 1) ≤ M * (‖x' n - a₀‖ + (D₀ + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hM_nn
            dsimp only [C₀] at hleB
            linarith
          have hsq : ‖x' n - a₀‖ ^ 2 ≤ 2 * M * ‖x' n - a₀‖ + 2 * B := by linarith
          by_contra hgt
          push Not at hgt
          have hB_nn : 0 ≤ B := le_max_right _ _
          have hs1 : 1 ≤ ‖x' n - a₀‖ := by linarith
          have hs2 : 2 * B + 1 < ‖x' n - a₀‖ - 2 * M := by linarith
          nlinarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
        refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun k ↦ ‖x' k‖) + R₀ + ‖a₀‖, fun n ↦ ?_⟩
        by_cases hn : n ≤ N
        · have hle := Finset.le_sup' (fun k ↦ ‖x' k‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
          have hR₀_nn : 0 ≤ R₀ := by
            dsimp only [R₀]; positivity [le_max_right (C₀ + M * (D₀ + 1)) 0]
          linarith [norm_nonneg a₀]
        · have h1 := hN n (Nat.le_of_not_le hn)
          have htri := norm_add_le (x' n - a₀) a₀
          rw [sub_add_cancel] at htri
          have hnn : 0 ≤ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
              (fun k ↦ ‖x' k‖) :=
            (norm_nonneg (x' 0)).trans
              (Finset.le_sup' (fun k ↦ ‖x' k‖) (Finset.mem_range.mpr (Nat.succ_pos N)))
          linarith
      obtain ⟨R, hR⟩ := h_bdd
      have h_env_ls : Filter.limsup (fun n ↦
          ((f n (x' n) + ‖x' n - a₀‖ ^ 2 / 2 : ℝ) : EReal)) atTop ≤
          ((f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) := by
        have hle_w : ∀ n, ((f n (x' n) + ‖x' n - a₀‖ ^ 2 / 2 : ℝ) : EReal) ≤
            erealOfOn (f n) (s n) (w₀ n) + ((‖w₀ n - a₀‖ ^ 2 / 2 : ℝ) : EReal) := by
          intro n
          by_cases hwn : w₀ n ∈ s n
          · rw [erealOfOn_of_mem hwn, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have h0 : proximalObjective 1 (f n) a₀ (x' n) ≤ proximalObjective 1 (f n) a₀ (w₀ n) :=
              (hp_mem n).2 hwn
            dsimp only [proximalObjective] at h0
            simpa only [inv_one, one_mul] using h0
          · rw [erealOfOn_of_notMem hwn, EReal.top_add_coe]; exact le_top
        have hqt : Tendsto (fun n ↦ ‖w₀ n - a₀‖ ^ 2 / 2) atTop (𝓝 (‖x₀ - a₀‖ ^ 2 / 2)) :=
          ((hw₀_lim.sub_const a₀).norm.pow 2).div_const 2
        calc Filter.limsup (fun n ↦ ((f n (x' n) + ‖x' n - a₀‖ ^ 2 / 2 : ℝ) : EReal)) atTop
            ≤ Filter.limsup (fun n ↦ erealOfOn (f n) (s n) (w₀ n) +
                ((‖w₀ n - a₀‖ ^ 2 / 2 : ℝ) : EReal)) atTop :=
              Filter.limsup_le_limsup (Eventually.of_forall hle_w)
          _ ≤ Filter.limsup (fun n ↦ erealOfOn (f n) (s n) (w₀ n)) atTop +
                ((‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) :=
              limsup_add_coe_le_limsup_add'' hqt
          _ ≤ erealOfOn f₀ s₀ x₀ + ((‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) :=
              add_le_add hw₀_ls le_rfl
          _ = ((f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) := by
              rw [erealOfOn_of_mem hu₀.1, ← EReal.coe_add]
      have hsub_anc : ∀ (ψ : ℕ → ℕ), StrictMono ψ →
          ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧
            Tendsto (fun k ↦ x' (ψ (ρ k))) atTop (𝓝 x₀) ∧
            Tendsto (fun k ↦ f (ψ (ρ k)) (x' (ψ (ρ k)))) atTop (𝓝 (f₀ x₀)) := by
        intro ψ hψ
        have hbdd_ψ : Bornology.IsBounded (range fun k ↦ x' (ψ k)) :=
          isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR (ψ k)⟩
        obtain ⟨q, ρ, hρ, hq_wlim⟩ :=
          NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd_ψ
        let χ : ℕ → ℕ := ψ ∘ ρ
        have hχ : StrictMono χ := hψ.comp hρ
        classical
        let extP : ℕ → H := fun n ↦ if h : ∃ k, χ k = n then x' (χ h.choose) else q
        have hext_at : ∀ k, extP (χ k) = x' (χ k) := fun k ↦ by
          have hex : ∃ j, χ j = χ k := ⟨k, rfl⟩
          simp only [extP, dite_eq_left hex]
          exact congrArg (fun j ↦ x' (χ j)) (hχ.injective hex.choose_spec)
        have hext_wlim : Tendsto (fun n ↦ toWeakSpace ℝ H (extP n)) atTop
            (𝓝 (toWeakSpace ℝ H q)) := by
          rw [tendsto_toWeakSpace_iff]; intro ℓ
          have hℓ := Metric.tendsto_atTop.mp (tendsto_toWeakSpace_iff.mp hq_wlim ℓ)
          rw [Metric.tendsto_atTop]; intro δ hδ
          obtain ⟨K, hK⟩ := hℓ δ hδ
          refine ⟨χ K, fun n hn ↦ ?_⟩
          by_cases h : ∃ k, χ k = n
          · simp only [extP, dite_eq_left h]
            exact hK h.choose (hχ.le_iff_le.mp (h.choose_spec.symm ▸ hn))
          · simp [extP, dite_eq_right h, hδ]
        have hf_liminf : erealOfOn f₀ s₀ q ≤
            Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (x' (χ k))) atTop := by
          calc erealOfOn f₀ s₀ q
              ≤ Filter.liminf (fun n ↦ erealOfOn (f n) (s n) (extP n)) atTop :=
                hM.1 q extP hext_wlim
            _ ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (extP (χ k))) atTop :=
                liminf_le_liminf_comp_ereal'' hχ.tendsto_atTop
            _ = _ := by simp_rw [hext_at]
        have hq_quad : Tendsto (fun k ↦ (‖q - a₀‖ ^ 2 + 2 * ⟪x' (χ k) - q, q - a₀⟫_ℝ) / 2)
            atTop (𝓝 (‖q - a₀‖ ^ 2 / 2)) := by
          have hw : Tendsto (fun k ↦ ⟪x' (χ k) - q, q - a₀⟫_ℝ) atTop (𝓝 0) := by
            have h0 := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (q - a₀)
            simpa [χ, Function.comp_def, inner_sub_left, sub_self] using h0.sub_const ⟪q, q - a₀⟫_ℝ
          simpa using ((hw.const_mul 2).const_add (‖q - a₀‖ ^ 2)).div_const 2
        have he_li : erealOfOn f₀ s₀ q + ((‖q - a₀‖ ^ 2 / 2 : ℝ) : EReal) ≤
            Filter.liminf (fun k ↦ ((f (χ k) (x' (χ k)) + ‖x' (χ k) - a₀‖ ^ 2 / 2 : ℝ) : EReal))
              atTop := by
          calc erealOfOn f₀ s₀ q + ((‖q - a₀‖ ^ 2 / 2 : ℝ) : EReal)
              ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (x' (χ k))) atTop +
                  ((‖q - a₀‖ ^ 2 / 2 : ℝ) : EReal) := add_le_add hf_liminf le_rfl
            _ ≤ Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (x' (χ k)) +
                  (((‖q - a₀‖ ^ 2 + 2 * ⟪x' (χ k) - q, q - a₀⟫_ℝ) / 2 : ℝ) : EReal)) atTop :=
                add_liminf_le_liminf_add_coe'' hq_quad
            _ ≤ Filter.liminf (fun k ↦
                  ((f (χ k) (x' (χ k)) + ‖x' (χ k) - a₀‖ ^ 2 / 2 : ℝ) : EReal)) atTop := by
                refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
                rw [erealOfOn_of_mem (hp_mem (χ k)).1, ← EReal.coe_add, EReal.coe_le_coe_iff]
                have hexp : ‖x' (χ k) - a₀‖ ^ 2 =
                    ‖q - a₀‖ ^ 2 + 2 * ⟪x' (χ k) - q, q - a₀⟫_ℝ + ‖x' (χ k) - q‖ ^ 2 := by
                  rw [show x' (χ k) - a₀ = (x' (χ k) - q) + (q - a₀) by abel, norm_add_sq_real]
                  ring
                linarith [sq_nonneg ‖x' (χ k) - q‖]
        have he_ls : Filter.limsup (fun k ↦
            ((f (χ k) (x' (χ k)) + ‖x' (χ k) - a₀‖ ^ 2 / 2 : ℝ) : EReal)) atTop ≤
            ((f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) :=
          (limsup_comp_le_limsup_ereal'' hχ.tendsto_atTop).trans h_env_ls
        have hq_le : erealOfOn f₀ s₀ q + ((‖q - a₀‖ ^ 2 / 2 : ℝ) : EReal) ≤
            ((f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2 : ℝ) : EReal) :=
          he_li.trans (liminf_le_limsup_ereal''.trans he_ls)
        have hq_s₀ : q ∈ s₀ := by
          by_contra hnot
          rw [erealOfOn_of_notMem hnot, EReal.top_add_coe] at hq_le
          exact absurd hq_le (not_le_of_gt (EReal.coe_lt_top _))
        have hq_mem : q ∈ proximalPoints 1 f₀ s₀ a₀ := by
          refine ⟨hq_s₀, fun y hy ↦ ?_⟩
          rw [erealOfOn_of_mem hq_s₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq_le
          have h1 := hp₀_mem.2 hy
          dsimp only [proximalObjective] at h1 ⊢
          simp only [inv_one, one_mul] at h1 ⊢
          exact hq_le.trans h1
        have hq_eq : q = x₀ := proximalPoint_unique_of_convex hf₀ one_pos hq_mem hp₀_mem
        subst hq_eq
        have he_tend : Tendsto (fun k ↦ f (χ k) (x' (χ k)) + ‖x' (χ k) - a₀‖ ^ 2 / 2)
            atTop (𝓝 (f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2)) := by
          refine EReal.tendsto_coe.mp (tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩)
          · exact Filter.eventually_lt_of_lt_liminf (hb.trans_le (by
              rwa [erealOfOn_of_mem hu₀.1, ← EReal.coe_add] at he_li))
          · exact Filter.eventually_lt_of_limsup_lt (he_ls.trans_lt hb)
        have hx_tend : Tendsto (fun k ↦ x' (χ k)) atTop (𝓝 x₀) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          let δ : ℝ := ε ^ 2 / 8
          have hδ : 0 < δ := by positivity
          have hf_ev : ∀ᶠ k in atTop, f₀ x₀ - δ < f (χ k) (x' (χ k)) := by
            have hlt : ((f₀ x₀ - δ : ℝ) : EReal) <
                Filter.liminf (fun k ↦ erealOfOn (f (χ k)) (s (χ k)) (x' (χ k))) atTop :=
              (by rw [erealOfOn_of_mem hu₀.1, EReal.coe_lt_coe_iff]; linarith :
                ((f₀ x₀ - δ : ℝ) : EReal) < erealOfOn f₀ s₀ x₀).trans_le hf_liminf
            exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun k hk ↦ by
              rw [erealOfOn_of_mem (hp_mem (χ k)).1, EReal.coe_lt_coe_iff] at hk; exact hk
          have he_ev : ∀ᶠ k in atTop,
              f (χ k) (x' (χ k)) + ‖x' (χ k) - a₀‖ ^ 2 / 2 < f₀ x₀ + ‖x₀ - a₀‖ ^ 2 / 2 + δ :=
            he_tend.eventually (Iio_mem_nhds (by linarith))
          have hin_ev : ∀ᶠ k in atTop, -δ < ⟪x' (χ k) - x₀, x₀ - a₀⟫_ℝ := by
            have hw : Tendsto (fun k ↦ ⟪x' (χ k) - x₀, x₀ - a₀⟫_ℝ) atTop (𝓝 0) := by
              have h0 := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (x₀ - a₀)
              simpa [χ, Function.comp_def, inner_sub_left, sub_self] using
                h0.sub_const ⟪x₀, x₀ - a₀⟫_ℝ
            exact hw.eventually (Ioi_mem_nhds (by linarith))
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf_ev.and (he_ev.and hin_ev))
          refine ⟨N, fun k hk ↦ ?_⟩
          obtain ⟨h1, h2, h3⟩ := hN k hk
          rw [dist_eq_norm]
          have hexp : ‖x' (χ k) - a₀‖ ^ 2 =
              ‖x₀ - a₀‖ ^ 2 + 2 * ⟪x' (χ k) - x₀, x₀ - a₀⟫_ℝ + ‖x' (χ k) - x₀‖ ^ 2 := by
            rw [show x' (χ k) - a₀ = (x' (χ k) - x₀) + (x₀ - a₀) by abel, norm_add_sq_real]; ring
          rw [hexp] at h2
          dsimp only [δ] at h1 h2 h3
          nlinarith [norm_nonneg (x' (χ k) - x₀)]
        have hf_tend : Tendsto (fun k ↦ f (χ k) (x' (χ k))) atTop (𝓝 (f₀ x₀)) := by
          have hq : Tendsto (fun k ↦ ‖x' (χ k) - a₀‖ ^ 2 / 2) atTop (𝓝 (‖x₀ - a₀‖ ^ 2 / 2)) :=
            ((hx_tend.sub_const a₀).norm.pow 2).div_const 2
          simpa only [add_sub_cancel_right] using he_tend.sub hq
        exact ⟨ρ, hρ, hx_tend, hf_tend⟩
      have hx'_lim : Tendsto x' atTop (𝓝 x₀) :=
        tendsto_of_subseq_tendsto fun φ hφ ↦ by
          obtain ⟨ρ₁, _, hφρ₁⟩ := exists_strictMono_of_tendsto_atTop'' hφ
          obtain ⟨ρ₂, _, hx, _⟩ := hsub_anc (φ ∘ ρ₁) hφρ₁
          exact ⟨ρ₁ ∘ ρ₂, hx⟩
      have hf'_lim : Tendsto (fun n ↦ f n (x' n)) atTop (𝓝 (f₀ x₀)) :=
        tendsto_of_subseq_tendsto fun φ hφ ↦ by
          obtain ⟨ρ₁, _, hφρ₁⟩ := exists_strictMono_of_tendsto_atTop'' hφ
          obtain ⟨ρ₂, _, _, hf_t⟩ := hsub_anc (φ ∘ ρ₁) hφρ₁
          exact ⟨ρ₁ ∘ ρ₂, hf_t⟩
      have hu'_lim : Tendsto u' atTop (𝓝 u₀) :=
        ((tendsto_const_nhds.sub hx'_lim).const_smul (1 : ℝ)⁻¹)
      exact ⟨x', u', fun n ↦ (hJ n).yosida_mem one_ne_zero a₀, hx'_lim, hu'_lim, hf'_lim⟩
    obtain ⟨x', u', hu'_mem, hx'_lim, hu'_lim, hf'_lim⟩ := hanchor
    have hres_all : ∀ z : H, Tendsto (fun n ↦ J n z) atTop (𝓝 (J₀ z)) :=
      fun z ↦ (mosco_moreau_envelope_tendsto_hilbert one_pos hf hJ hf₀ hJ₀ hM
        hu'_mem hx'_lim hu'_lim hf'_lim z).2
    exact ⟨(graphConverges_iff_resolvent_tendsto one_pos hA hA₀ hJ hJ₀).mpr hres_all,
      x₀, u₀, x', u', hu₀, hu'_mem, hx'_lim, hu'_lim, hf'_lim⟩
  · rintro ⟨hG, x₀, u₀, x, u, hu₀, hu_mem, hx_lim, hu_lim, hf_lim⟩
    -- Converse: `GraphConverges` ⇒ strong resolvent convergence for all `γ > 0`.
    have hres_tend : ∀ (γ : ℝ) (hγ : 0 < γ)
        {J : ℕ → H → H} {J₀ : H → H}
        (hJ : ∀ n, (subdifferentialOn (f n) (s n)).IsResolvent γ (J n))
        (hJ₀ : (subdifferentialOn f₀ s₀).IsResolvent γ J₀),
        ∀ z : H, Tendsto (fun n ↦ J n z) atTop (𝓝 (J₀ z)) := fun γ hγ J J₀ hJ hJ₀ ↦
      (graphConverges_iff_resolvent_tendsto hγ hA hA₀ hJ hJ₀).mp hG
    -- By FTC + DCT, Moreau envelopes converge pointwise for every `γ > 0` and `z ∈ H`.
    have henv_tend : ∀ (γ : ℝ) (hγ : 0 < γ)
        {J : ℕ → H → H} {J₀ : H → H}
        (hJ : ∀ n, (subdifferentialOn (f n) (s n)).IsResolvent γ (J n))
        (hJ₀ : (subdifferentialOn f₀ s₀).IsResolvent γ J₀),
        ∀ z : H, Tendsto (fun n ↦ moreauEnvelope γ (f n) (s n) z) atTop
          (𝓝 (moreauEnvelope γ f₀ s₀ z)) := by
      intro γ hγ J J₀ hJ hJ₀ z
      let z₀ : H := x₀ + γ • u₀
      let zn : ℕ → H := fun n ↦ x n + γ • u n
      have hzn_lim : Tendsto zn atTop (𝓝 z₀) := hx_lim.add (hu_lim.const_smul γ)
      have hJ_anchor : ∀ n, J n (zn n) = x n := fun n ↦
        ((hJ n).apply_eq_iff_residual_mem (hA n).isMonotone hγ).mpr
          (by dsimp only [zn]; rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']; exact hu_mem n)
      have hJ₀_anchor : J₀ z₀ = x₀ :=
        (hJ₀.apply_eq_iff_residual_mem hA₀.isMonotone hγ).mpr
          (by dsimp only [z₀]; rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']; exact hu₀)
      have henv_anchor : ∀ n, moreauEnvelope γ (f n) (s n) (zn n) =
          f n (x n) + γ * ‖u n‖ ^ 2 / 2 := fun n ↦ by
        rw [moreauEnvelope_eq_proximalObjective (hf n) hγ (hJ n) (zn n), hJ_anchor n]
        dsimp only [proximalObjective, zn]
        rw [show x n - (x n + γ • u n) = -(γ • u n) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hγ.le, mul_pow]
        field_simp [hγ.ne']
      have henv₀_anchor : moreauEnvelope γ f₀ s₀ z₀ = f₀ x₀ + γ * ‖u₀‖ ^ 2 / 2 := by
        rw [moreauEnvelope_eq_proximalObjective hf₀ hγ hJ₀ z₀, hJ₀_anchor]
        dsimp only [proximalObjective, z₀]
        rw [show x₀ - (x₀ + γ • u₀) = -(γ • u₀) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hγ.le, mul_pow]
        field_simp [hγ.ne']
      have henv_at_zn_lim : Tendsto (fun n ↦ moreauEnvelope γ (f n) (s n) (zn n)) atTop
          (𝓝 (moreauEnvelope γ f₀ s₀ z₀)) := by
        simp_rw [henv_anchor, henv₀_anchor]
        exact hf_lim.add (((hu_lim.norm.pow 2).const_mul γ).div_const 2)
      -- Compare `e_n(z)` and `e_n(z₀)` using `γ⁻¹`-Lipschitzness of `∇ e_n` and FTC.
      have hgrad_lip : ∀ n w₁ w₂,
          ‖SetValuedOperator.yosida γ (J n) w₁ - SetValuedOperator.yosida γ (J n) w₂‖ ≤
            γ⁻¹ * ‖w₁ - w₂‖ := fun n w₁ w₂ ↦ by
        have := (hJ n).norm_yosida_sub_le (hA n).isMonotone hγ w₁ w₂
        simpa [div_eq_inv_mul] using this
      have hline_deriv : ∀ (a b : H) (t : ℝ),
          HasDerivAt (fun r : ℝ ↦ a + r • (b - a)) (b - a) t := fun a b t ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r • (b - a)) (b - a) t := by
          have hd := (ContinuousLinearMap.toSpanSingleton ℝ (b - a)).hasFDerivAt.hasDerivAt (x := t)
          have hfn : ⇑(ContinuousLinearMap.toSpanSingleton ℝ (b - a)) = fun r : ℝ ↦ r • (b - a) :=
            funext fun r ↦ ContinuousLinearMap.toSpanSingleton_apply ℝ (b - a) r
          rw [hfn] at hd; dsimp only at hd; rw [one_smul] at hd
          exact hd
        exact h1.const_add a
      have h_anchor_z₀ : Tendsto (fun n ↦ moreauEnvelope γ (f n) (s n) z₀) atTop
          (𝓝 (moreauEnvelope γ f₀ s₀ z₀)) := by
        have hdiff_t : Tendsto (fun n ↦
            moreauEnvelope γ (f n) (s n) z₀ - moreauEnvelope γ (f n) (s n) (zn n)) atTop (𝓝 0) := by
          have hftc : ∀ n, moreauEnvelope γ (f n) (s n) z₀ - moreauEnvelope γ (f n) (s n) (zn n) =
              ∫ t in (0 : ℝ)..1,
                ⟪SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)), z₀ - zn n⟫_ℝ := by
            intro n
            have hd : ∀ t : ℝ, HasDerivAt
                (fun r : ℝ ↦ moreauEnvelope γ (f n) (s n) (zn n + r • (z₀ - zn n)))
                ⟪SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)), z₀ - zn n⟫_ℝ t := by
              intro t
              have hg := (hasGradientAt_moreauEnvelope (hf n) hγ (hJ n)
                (zn n + t • (z₀ - zn n))).hasFDerivAt
              exact hg.comp_hasDerivAt t (hline_deriv (zn n) z₀ t)
            have hcont : Continuous (fun t : ℝ ↦
                ⟪SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)), z₀ - zn n⟫_ℝ) := by
              refine Continuous.inner ?_ continuous_const
              have hjc : Continuous (SetValuedOperator.yosida γ (J n)) :=
                (LipschitzWith.of_dist_le_mul (K := Real.toNNReal γ⁻¹) fun w₁ w₂ ↦ by
                  simpa [dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr hγ).le] using
                    hgrad_lip n w₁ w₂).continuous
              exact hjc.comp (by fun_prop)
            simpa [one_smul, zero_smul] using
              (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
                (hcont.intervalIntegrable 0 1)).symm
          have hbd : ∀ n, |moreauEnvelope γ (f n) (s n) z₀ - moreauEnvelope γ (f n) (s n) (zn n)| ≤
              (‖u n‖ + γ⁻¹ * ‖z₀ - zn n‖) * ‖z₀ - zn n‖ := by
            intro n
            rw [hftc n]
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (C := (‖u n‖ + γ⁻¹ * ‖z₀ - zn n‖) * ‖z₀ - zn n‖) fun t ht ↦ by
              have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using ht)
              have hyos_zn : SetValuedOperator.yosida γ (J n) (zn n) = u n := by
                dsimp only [SetValuedOperator.yosida, zn]
                rw [hJ_anchor n, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
              have hyn : ‖SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n))‖ ≤
                  ‖u n‖ + γ⁻¹ * ‖z₀ - zn n‖ := by
                have h1 := norm_add_le
                  (SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)) -
                    SetValuedOperator.yosida γ (J n) (zn n))
                  (SetValuedOperator.yosida γ (J n) (zn n))
                rw [sub_add_cancel, hyos_zn] at h1
                have h2 := hgrad_lip n (zn n + t • (z₀ - zn n)) (zn n)
                rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.1, hyos_zn] at h2
                have h3 : t * ‖z₀ - zn n‖ ≤ ‖z₀ - zn n‖ :=
                  mul_le_of_le_one_left (norm_nonneg _) ht'.2
                have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hγ).le
                linarith
              exact (show ‖⟪SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)),
                    z₀ - zn n⟫_ℝ‖ = |⟪SetValuedOperator.yosida γ (J n) (zn n + t • (z₀ - zn n)),
                    z₀ - zn n⟫_ℝ| from Real.norm_eq_abs _).trans_le
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right hyn (norm_nonneg _)))
            simpa [Real.norm_eq_abs] using hle
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun n ↦ by simpa [Real.norm_eq_abs] using hbd n) ?_)
          have hd0 : Tendsto (fun n ↦ ‖z₀ - zn n‖) atTop (𝓝 0) := by
            simpa [norm_sub_rev] using (hzn_lim.sub_const z₀).norm
          simpa using (hu_lim.norm.add (hd0.const_mul γ⁻¹)).mul hd0
        simpa only [sub_add_cancel, zero_add] using hdiff_t.add henv_at_zn_lim
      -- FTC along `[z₀, z]` + Dominated Convergence gives `e_n(z) - e_n(z₀) → e_0(z) - e_0(z₀)`.
      have hftc_z : ∀ n, moreauEnvelope γ (f n) (s n) z - moreauEnvelope γ (f n) (s n) z₀ =
          ∫ t in (0 : ℝ)..1,
            ⟪SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)), z - z₀⟫_ℝ := by
        intro n
        have hd : ∀ t : ℝ, HasDerivAt
            (fun r : ℝ ↦ moreauEnvelope γ (f n) (s n) (z₀ + r • (z - z₀)))
            ⟪SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)), z - z₀⟫_ℝ t := by
          intro t
          have hg := (hasGradientAt_moreauEnvelope (hf n) hγ (hJ n) (z₀ + t • (z - z₀))).hasFDerivAt
          exact hg.comp_hasDerivAt t (hline_deriv z₀ z t)
        have hcont : Continuous (fun t : ℝ ↦
            ⟪SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)), z - z₀⟫_ℝ) := by
          refine Continuous.inner ?_ continuous_const
          have hjc : Continuous (SetValuedOperator.yosida γ (J n)) :=
            (LipschitzWith.of_dist_le_mul (K := Real.toNNReal γ⁻¹) fun w₁ w₂ ↦ by
              simpa [dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr hγ).le] using
                hgrad_lip n w₁ w₂).continuous
          exact hjc.comp (by fun_prop)
        simpa [one_smul, zero_smul] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
            (hcont.intervalIntegrable 0 1)).symm
      have hftc_z₀ : moreauEnvelope γ f₀ s₀ z - moreauEnvelope γ f₀ s₀ z₀ =
          ∫ t in (0 : ℝ)..1,
            ⟪SetValuedOperator.yosida γ J₀ (z₀ + t • (z - z₀)), z - z₀⟫_ℝ := by
        have hd : ∀ t : ℝ, HasDerivAt
            (fun r : ℝ ↦ moreauEnvelope γ f₀ s₀ (z₀ + r • (z - z₀)))
            ⟪SetValuedOperator.yosida γ J₀ (z₀ + t • (z - z₀)), z - z₀⟫_ℝ t := by
          intro t
          have hg := (hasGradientAt_moreauEnvelope hf₀ hγ hJ₀ (z₀ + t • (z - z₀))).hasFDerivAt
          exact hg.comp_hasDerivAt t (hline_deriv z₀ z t)
        have hcont : Continuous (fun t : ℝ ↦
            ⟪SetValuedOperator.yosida γ J₀ (z₀ + t • (z - z₀)), z - z₀⟫_ℝ) := by
          refine Continuous.inner ?_ continuous_const
          have hjc : Continuous (SetValuedOperator.yosida γ J₀) :=
            (LipschitzWith.of_dist_le_mul (K := Real.toNNReal γ⁻¹) fun w₁ w₂ ↦ by
              simpa [dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr hγ).le, div_eq_inv_mul] using
                (hJ₀.norm_yosida_sub_le hA₀.isMonotone hγ w₁ w₂)).continuous
          exact hjc.comp (by fun_prop)
        simpa [one_smul, zero_smul] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
            (hcont.intervalIntegrable 0 1)).symm
      have h_int_lim : Tendsto (fun n ↦
          ∫ t in (0 : ℝ)..1,
            ⟪SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)), z - z₀⟫_ℝ) atTop
          (𝓝 (∫ t in (0 : ℝ)..1,
            ⟪SetValuedOperator.yosida γ J₀ (z₀ + t • (z - z₀)), z - z₀⟫_ℝ)) := by
        have hzn_j : Tendsto (fun n ↦ J n z₀) atTop (𝓝 x₀) := by
          simpa only [hJ₀_anchor] using hres_tend γ hγ hJ hJ₀ z₀
        have hC₀_ex : ∃ C₀ : ℝ, ∀ n, ‖J n z₀‖ ≤ C₀ := by
          obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzn_j 1 one_pos
          let F₀ : ℝ := (Finset.range (N₀ + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ (fun k ↦ ‖J k z₀‖)
          refine ⟨max F₀ (‖x₀‖ + 1), fun n ↦ ?_⟩
          by_cases hn : n ≤ N₀
          · exact (Finset.le_sup' (fun k ↦ ‖J k z₀‖)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
          · have h1 := hN₀ n (Nat.le_of_not_le hn)
            rw [dist_eq_norm] at h1
            have htri := norm_add_le (J n z₀ - x₀) x₀
            rw [sub_add_cancel] at htri
            exact (by linarith : ‖J n z₀‖ ≤ ‖x₀‖ + 1).trans (le_max_right _ _)
        obtain ⟨C₀, hC₀⟩ := hC₀_ex
        let B : ℝ := (γ⁻¹ * (‖z₀‖ + C₀) + γ⁻¹ * ‖z - z₀‖) * ‖z - z₀‖
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n ↦ by
            have hjc : Continuous (SetValuedOperator.yosida γ (J n)) :=
              (LipschitzWith.of_dist_le_mul (K := Real.toNNReal γ⁻¹) fun w₁ w₂ ↦ by
                simpa [dist_eq_norm, Real.coe_toNNReal _ (inv_pos.mpr hγ).le] using
                  hgrad_lip n w₁ w₂).continuous
            exact (hjc.comp (by fun_prop) |>.inner continuous_const).aestronglyMeasurable
        · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht
            have h1 := norm_add_le
              (SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)) -
                SetValuedOperator.yosida γ (J n) z₀)
              (SetValuedOperator.yosida γ (J n) z₀)
            rw [sub_add_cancel] at h1
            have h2 := hgrad_lip n (z₀ + t • (z - z₀)) z₀
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h2
            have h3 : t * ‖z - z₀‖ ≤ ‖z - z₀‖ :=
              mul_le_of_le_one_left (norm_nonneg _) ht.2
            have h4 : ‖SetValuedOperator.yosida γ (J n) z₀‖ ≤ γ⁻¹ * (‖z₀‖ + C₀) := by
              dsimp only [SetValuedOperator.yosida]
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le]
              exact mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (add_le_add le_rfl (hC₀ n)))
                (inv_pos.mpr hγ).le
            have hyn : ‖SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀))‖ ≤
                γ⁻¹ * (‖z₀‖ + C₀) + γ⁻¹ * ‖z - z₀‖ := by
              have := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hγ).le
              linarith
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hyn (norm_nonneg _))
        · exact Eventually.of_forall fun t _ ↦ by
            have hj_t := hres_tend γ hγ hJ hJ₀ (z₀ + t • (z - z₀))
            have hy_t : Tendsto (fun n ↦ SetValuedOperator.yosida γ (J n) (z₀ + t • (z - z₀)))
                atTop (𝓝 (SetValuedOperator.yosida γ J₀ (z₀ + t • (z - z₀)))) :=
              ((tendsto_const_nhds.sub hj_t).const_smul γ⁻¹)
            exact hy_t.inner tendsto_const_nhds
      have hsub_lim : Tendsto (fun n ↦
          moreauEnvelope γ (f n) (s n) z - moreauEnvelope γ (f n) (s n) z₀) atTop
          (𝓝 (moreauEnvelope γ f₀ s₀ z - moreauEnvelope γ f₀ s₀ z₀)) := by
        simpa only [hftc_z, hftc_z₀] using h_int_lim
      simpa only [sub_add_cancel] using hsub_lim.add h_anchor_z₀
    -- Deduce `MoscoConverges` from pointwise convergence of Moreau envelopes & resolvents.
    refine ⟨?_, ?_⟩
    · -- Weak epi-liminf via `mem_epigraph_iff_forall_moreauEnvelope_le`.
      intro z w hw_wlim
      have h_ge_env : ∀ (γ : ℝ) (hγ : 0 < γ),
          ((moreauEnvelope γ f₀ s₀ z : ℝ) : EReal) ≤
            Filter.liminf (fun n ↦ erealOfOn (f n) (s n) (w n)) atTop := by
        intro γ hγ
        obtain ⟨J, J₀, hJ, hJ₀⟩ := hres_ex γ hγ
        have hJt := hres_tend γ hγ hJ hJ₀ z
        have het := henv_tend γ hγ hJ hJ₀ z
        have hle_n : ∀ n, ((moreauEnvelope γ (f n) (s n) z : ℝ) : EReal) +
            ((⟪γ⁻¹ • (z - J n z), w n - z⟫_ℝ : ℝ) : EReal) ≤
            erealOfOn (f n) (s n) (w n) := by
          intro n
          by_cases hwn : w n ∈ s n
          · rw [erealOfOn_of_mem hwn, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have hsub : f n (J n z) + ⟪γ⁻¹ • (z - J n z), w n - J n z⟫_ℝ ≤ f n (w n) :=
              ((hJ n).yosida_mem hγ.ne' z).2 (w n) hwn
            have heq_e := moreauEnvelope_eq_proximalObjective (hf n) hγ (hJ n) z
            have hinner_eq : ⟪γ⁻¹ • (z - J n z), w n - J n z⟫_ℝ =
                ⟪γ⁻¹ • (z - J n z), w n - z⟫_ℝ + γ⁻¹ * ‖J n z - z‖ ^ 2 := by
              rw [show w n - J n z = (w n - z) + (z - J n z) by abel, inner_add_right]
              congr 1
              rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev z (J n z)]
            rw [hinner_eq] at hsub
            have hnn : 0 ≤ γ⁻¹ * ‖J n z - z‖ ^ 2 / 2 := by positivity
            dsimp only [proximalObjective] at heq_e
            linarith
          · rw [erealOfOn_of_notMem hwn]; exact le_top
        have hlin_lim : Tendsto (fun n ↦ ⟪γ⁻¹ • (z - J n z), w n - z⟫_ℝ) atTop (𝓝 0) := by
          have hw_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (w n - z)) atTop
              (𝓝 (toWeakSpace ℝ H 0)) := by
            rw [tendsto_toWeakSpace_iff]
            intro ℓ
            simpa [map_sub, sub_self] using (tendsto_toWeakSpace_iff.mp hw_wlim ℓ).sub_const (ℓ z)
          obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto_toWeakSpace hw_sub).exists_norm_le
          have hy_lim : Tendsto (fun n ↦ γ⁻¹ • (z - J n z)) atTop (𝓝 (γ⁻¹ • (z - J₀ z))) :=
            (tendsto_const_nhds.sub hJt).const_smul γ⁻¹
          have h1 : Tendsto (fun n ↦ ⟪γ⁻¹ • (z - J₀ z), w n - z⟫_ℝ) atTop (𝓝 0) := by
            have h0 := (tendsto_toWeakSpace_iff.mp hw_sub) (innerSL ℝ (γ⁻¹ • (z - J₀ z)))
            rw [map_zero] at h0
            exact h0.congr fun n ↦ rfl
          have h2 : Tendsto (fun n ↦ ⟪γ⁻¹ • (z - J n z) - γ⁻¹ • (z - J₀ z), w n - z⟫_ℝ)
              atTop (𝓝 0) := by
            have hny : Tendsto (fun n ↦ ‖γ⁻¹ • (z - J n z) - γ⁻¹ • (z - J₀ z)‖ * C)
                atTop (𝓝 0) := by
              simpa using (hy_lim.sub_const (γ⁻¹ • (z - J₀ z))).norm.mul_const C
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hny)
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hC _ (mem_range_self n)) (norm_nonneg _))
          have hadd := h1.add h2
          rw [add_zero] at hadd
          refine hadd.congr fun n ↦ by rw [← inner_add_left]; congr 1; abel
        have hlhs_t : Tendsto (fun n ↦ moreauEnvelope γ (f n) (s n) z +
            ⟪γ⁻¹ • (z - J n z), w n - z⟫_ℝ) atTop (𝓝 (moreauEnvelope γ f₀ s₀ z)) := by
          simpa only [add_zero] using het.add hlin_lim
        calc ((moreauEnvelope γ f₀ s₀ z : ℝ) : EReal)
            = Filter.liminf (fun n ↦ ((moreauEnvelope γ (f n) (s n) z +
                ⟪γ⁻¹ • (z - J n z), w n - z⟫_ℝ : ℝ) : EReal)) atTop :=
              ((continuous_coe_real_ereal.tendsto _).comp hlhs_t).liminf_eq.symm
          _ ≤ Filter.liminf (fun n ↦ erealOfOn (f n) (s n) (w n)) atTop :=
              Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ by
                rw [EReal.coe_add]; exact hle_n n)
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlt
      have hb_top : b ≠ ⊤ := (lt_of_lt_of_le hb_lt le_top).ne
      have hb_bot : b ≠ ⊥ := (lt_of_le_of_lt bot_le hb_gt).ne'
      let r : ℝ := b.toReal
      have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
      have hall : ∀ γ : ℝ, 0 < γ → moreauEnvelope γ f₀ s₀ z ≤ r := fun γ hγ ↦
        EReal.coe_le_coe_iff.mp (by rw [hr_eq]; exact (h_ge_env γ hγ).trans hb_gt.le)
      have hepi_mem := (mem_epigraph_iff_forall_moreauEnvelope_le hf₀ hne₀ hepi₀).mpr hall
      have hle : erealOfOn f₀ s₀ z ≤ (r : EReal) := by
        rw [erealOfOn_of_mem hepi_mem.1, EReal.coe_le_coe_iff]; exact hepi_mem.2
      rw [hr_eq] at hle
      exact not_le_of_gt hb_lt hle
    · -- Strong epi-limsup (recovery sequence) via diagonalization of `J_{1/(k+1), n} z`.
      classical
      intro z
      by_cases hz : z ∈ s₀
      · have hseq : ∀ k : ℕ, ∃ (J : ℕ → H → H) (J₀ : H → H),
            (∀ n, (subdifferentialOn (f n) (s n)).IsResolvent (1 / ((k : ℝ) + 1)) (J n)) ∧
            (subdifferentialOn f₀ s₀).IsResolvent (1 / ((k : ℝ) + 1)) J₀ :=
          fun k ↦ hres_ex (1 / ((k : ℝ) + 1)) (by positivity)
        choose J J₀ hJ hJ₀ using hseq
        have hJ₀_lim : Tendsto (fun k ↦ J₀ k z) atTop (𝓝 z) := by
          obtain ⟨ℓ, d, haff⟩ := exists_affineMinorant_of_isClosed_epigraph hf₀ hne₀ hepi₀
          have h_bd : ∀ k : ℕ, ‖J₀ k z - z‖ ^ 2 ≤
              (2 / ((k : ℝ) + 1)) * (f₀ z - (ℓ z + d) + ‖ℓ‖ * ‖J₀ k z - z‖) := by
            intro k
            let γk : ℝ := 1 / ((k : ℝ) + 1)
            have hγk : 0 < γk := by dsimp only [γk]; positivity
            have hp : J₀ k z ∈ proximalPoints γk f₀ s₀ z := by
              rw [proximalPoints_eq_resolvent_subdifferentialOn hf₀ hγk]; exact hJ₀ k z
            have hle : proximalObjective γk f₀ z (J₀ k z) ≤ proximalObjective γk f₀ z z :=
              hp.2 hz
            dsimp only [proximalObjective] at hle
            rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hle
            have hmin := haff (J₀ k z) hp.1
            have hlin : -(ℓ (J₀ k z - z)) ≤ ‖ℓ‖ * ‖J₀ k z - z‖ :=
              (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm _)
            rw [map_sub] at hlin
            have hq : γk⁻¹ * ‖J₀ k z - z‖ ^ 2 / 2 ≤ f₀ z - (ℓ z + d) + ‖ℓ‖ * ‖J₀ k z - z‖ := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * γk by positivity)
            have hc1 : 2 * γk * (γk⁻¹ * ‖J₀ k z - z‖ ^ 2 / 2) = ‖J₀ k z - z‖ ^ 2 := by
              field_simp [hγk.ne']
            rw [hc1] at hmul
            simpa only [γk, mul_one_div] using hmul
          rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
          intro ε hε
          let C₁ : ℝ := max (f₀ z - (ℓ z + d)) 0
          obtain ⟨K, hK⟩ := exists_nat_gt (2 * (C₁ + ‖ℓ‖ * ε) / ε ^ 2 + 1)
          refine ⟨K, fun k hk ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          by_contra hge
          push Not at hge
          have h1 := h_bd k
          have hk_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hgt_div : 2 * (C₁ + ‖ℓ‖ * ε) < ((k : ℝ) + 1) * ε ^ 2 := by
            have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (by linarith :
              2 * (C₁ + ‖ℓ‖ * ε) / ε ^ 2 < (k : ℝ) + 1)
            linarith
          have h2 : ‖J₀ k z - z‖ ^ 2 ≤
              (2 / ((k : ℝ) + 1)) * (C₁ + ‖ℓ‖ * ‖J₀ k z - z‖) := by
            have hleC : f₀ z - (ℓ z + d) ≤ C₁ := le_max_left _ _
            have := mul_le_mul_of_nonneg_left (show f₀ z - (ℓ z + d) + ‖ℓ‖ * ‖J₀ k z - z‖ ≤
              C₁ + ‖ℓ‖ * ‖J₀ k z - z‖ by linarith) (show 0 ≤ 2 / ((k : ℝ) + 1) by positivity)
            exact h1.trans this
          have h3 : ((k : ℝ) + 1) * ‖J₀ k z - z‖ ^ 2 ≤
              2 * (C₁ + ‖ℓ‖ * ‖J₀ k z - z‖) := by
            have h := mul_le_mul_of_nonneg_left h2 hpos_k.le
            have hc : ((k : ℝ) + 1) * (2 / ((k : ℝ) + 1) * (C₁ + ‖ℓ‖ * ‖J₀ k z - z‖)) =
                2 * (C₁ + ‖ℓ‖ * ‖J₀ k z - z‖) := by field_simp [hpos_k.ne']
            linarith
          have h4 : 0 ≤ C₁ := le_max_right _ _
          have hs_pos : 0 < ‖J₀ k z - z‖ := hε.trans_le hge
          have h5 : 2 * C₁ / ‖J₀ k z - z‖ ≤ 2 * C₁ / ε :=
            div_le_div_of_nonneg_left (by linarith) hε hge
          have h6 : ((k : ℝ) + 1) * ‖J₀ k z - z‖ ≤ 2 * C₁ / ‖J₀ k z - z‖ + 2 * ‖ℓ‖ := by
            have hdiv := (le_div_iff₀ hs_pos).mpr (by
              linarith : ((k : ℝ) + 1) * ‖J₀ k z - z‖ * ‖J₀ k z - z‖ ≤
                2 * C₁ + 2 * ‖ℓ‖ * ‖J₀ k z - z‖)
            have hsplit : (2 * C₁ + 2 * ‖ℓ‖ * ‖J₀ k z - z‖) / ‖J₀ k z - z‖ =
                2 * C₁ / ‖J₀ k z - z‖ + 2 * ‖ℓ‖ := by field_simp [hs_pos.ne']
            linarith
          have h7 : ((k : ℝ) + 1) * ε ≤ 2 * C₁ / ε + 2 * ‖ℓ‖ := by
            have := mul_le_mul_of_nonneg_left hge hpos_k.le
            linarith
          have h8 : ((k : ℝ) + 1) * ε ^ 2 ≤ 2 * (C₁ + ‖ℓ‖ * ε) := by
            have := mul_le_mul_of_nonneg_right h7 hε.le
            have hc : (2 * C₁ / ε + 2 * ‖ℓ‖) * ε = 2 * (C₁ + ‖ℓ‖ * ε) := by
              field_simp [hε.ne']
            linarith
          linarith
        have hgood : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
            dist (J k n z) (J₀ k z) < 1 / ((k : ℝ) + 1) ∧
            f n (J k n z) ≤ f₀ z + 1 / ((k : ℝ) + 1) ∧
            J k n z ∈ s n := by
          intro k
          let γk : ℝ := 1 / ((k : ℝ) + 1)
          have hγk : 0 < γk := by dsimp only [γk]; positivity
          have hJt := hres_tend γk hγk (hJ k) (hJ₀ k) z
          have het := henv_tend γk hγk (hJ k) (hJ₀ k) z
          have he₀_le : moreauEnvelope γk f₀ s₀ z ≤ f₀ z := by
            have hp₀ : J₀ k z ∈ proximalPoints γk f₀ s₀ z := by
              rw [proximalPoints_eq_resolvent_subdifferentialOn hf₀ hγk]; exact hJ₀ k z
            rw [moreauEnvelope_eq_of_mem_proximalPoints hp₀]
            have hle : proximalObjective γk f₀ z (J₀ k z) ≤ proximalObjective γk f₀ z z :=
              hp₀.2 hz
            dsimp only [proximalObjective] at hle
            rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hle
            exact hle
          have hd : ∀ᶠ n in atTop, dist (J k n z) (J₀ k z) < 1 / ((k : ℝ) + 1) :=
            Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hJt _ (by positivity))
          have he : ∀ᶠ n in atTop, moreauEnvelope γk (f n) (s n) z < f₀ z + 1 / ((k : ℝ) + 1) :=
            het.eventually (Iio_mem_nhds (by linarith))
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hd.and he)
          refine ⟨N, fun n hn ↦ ?_⟩
          obtain ⟨hdn, hen⟩ := hN n hn
          have hpn : J k n z ∈ proximalPoints γk (f n) (s n) z := by
            rw [proximalPoints_eq_resolvent_subdifferentialOn (hf n) hγk]; exact hJ k n z
          refine ⟨hdn, ?_, hpn.1⟩
          rw [moreauEnvelope_eq_of_mem_proximalPoints hpn] at hen
          dsimp only [proximalObjective] at hen
          have : 0 ≤ γk⁻¹ * ‖J k n z - z‖ ^ 2 / 2 := by positivity
          linarith
        choose N hN using hgood
        let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
        have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
          Nat.lt_of_succ_le (le_max_left _ _)
        have hN_le_M : ∀ k, N k ≤ M k := fun k ↦ by
          cases k with
          | zero => exact le_rfl
          | succ k => exact le_max_right _ _
        have hexM : ∀ n : ℕ, ∃ k, n < M (k + 1) := fun n ↦
          ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hM_mono.id_le (n + 1))⟩
        let kOf : ℕ → ℕ := fun n ↦
          @ite _ (n < M 0) (Classical.propDecidable _) 0 (Nat.find (hexM n))
        have hM_le_kOf : ∀ n, M 0 ≤ n → N (kOf n) ≤ n := by
          intro n hn
          have hk_eq : kOf n = Nat.find (hexM n) := ite_eq_right (not_lt_of_ge hn)
          rw [hk_eq]
          cases hk : Nat.find (hexM n) with
          | zero => exact (hN_le_M 0).trans hn
          | succ j =>
            have hj_lt : j < Nat.find (hexM n) := by omega
            have hmin := Nat.find_min (hexM n) hj_lt
            exact (hN_le_M (j + 1)).trans (Nat.le_of_not_lt hmin)
        have hkOf_top : Tendsto kOf atTop atTop := by
          refine Filter.tendsto_atTop.mpr fun K ↦
            Filter.eventually_atTop.mpr ⟨M (K + 1), fun n hn ↦ ?_⟩
          have hnot : ¬ n < M 0 := by
            have := hM_mono.monotone (Nat.zero_le (K + 1)); omega
          have hk_eq : kOf n = Nat.find (hexM n) := ite_eq_right hnot
          rw [hk_eq]
          by_contra hlt
          push Not at hlt
          have hspec : n < M (Nat.find (hexM n) + 1) := Nat.find_spec (hexM n)
          have hle : M (Nat.find (hexM n) + 1) ≤ M (K + 1) :=
            hM_mono.monotone (Nat.succ_le_succ hlt.le)
          omega
        let w : ℕ → H := fun n ↦ J (kOf n) n z
        refine ⟨w, ?_, ?_⟩
        · rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hJ₀_lim (ε / 2) (half_pos hε)
          obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
          obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
            (hkOf_top.eventually (Filter.eventually_atTop.mpr ⟨max K₁ K₂, fun _ h ↦ h⟩))
          refine ⟨max (M 0) N₁, fun n hn ↦ ?_⟩
          have hNn := hN (kOf n) n (hM_le_kOf n ((le_max_left _ _).trans hn))
          have hk_ge := hN₁ n ((le_max_right _ _).trans hn)
          have hd1 : dist (w n) (J₀ (kOf n) z) < ε / 2 := by
            refine hNn.1.trans ?_
            have hk2 : (K₂ : ℝ) ≤ (kOf n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hk_ge
            rw [one_div_lt (by positivity) (half_pos hε), one_div_div]; linarith
          have hd2 : dist (J₀ (kOf n) z) z < ε / 2 := hK₁ (kOf n) ((le_max_left _ _).trans hk_ge)
          exact (dist_triangle _ (J₀ (kOf n) z) _).trans_lt (by linarith)
        · rw [erealOfOn_of_mem hz]
          refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
          induction c using EReal.rec with
          | bot => exact absurd hc (not_lt_bot)
          | top => exact le_top
          | coe r =>
            have hr : f₀ z < r := EReal.coe_lt_coe_iff.mp hc
            obtain ⟨K, hK⟩ := exists_nat_gt (1 / (r - f₀ z))
            obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
              (hkOf_top.eventually (Filter.eventually_atTop.mpr ⟨K, fun _ h ↦ h⟩))
            refine sInf_le (Filter.eventually_atTop.mpr ⟨max (M 0) N₁, fun n hn ↦ ?_⟩)
            have hNn := hN (kOf n) n (hM_le_kOf n ((le_max_left _ _).trans hn))
            have hk_ge : (K : ℝ) ≤ (kOf n : ℝ) := by
              exact_mod_cast hN₁ n ((le_max_right _ _).trans hn)
            change erealOfOn (f n) (s n) (J (kOf n) n z) ≤ (r : EReal)
            rw [erealOfOn_of_mem hNn.2.2, EReal.coe_le_coe_iff]
            have hinv : 1 / ((kOf n : ℝ) + 1) ≤ r - f₀ z := by
              rw [one_div_le (by positivity) (sub_pos.mpr hr)]
              have := (one_div_lt (by positivity) (sub_pos.mpr hr)).mp
                (show 1 / ((kOf n : ℝ) + 1) < r - f₀ z by
                  rw [one_div_lt (by positivity) (sub_pos.mpr hr)]; linarith)
              exact this.le
            linarith [hNn.2.1]
      · refine ⟨fun _ ↦ z, tendsto_const_nhds, ?_⟩
        rw [erealOfOn_of_notMem hz]; exact le_top

end AttouchTheorem

end OptimizationDynamics.ConvexAnalysis

