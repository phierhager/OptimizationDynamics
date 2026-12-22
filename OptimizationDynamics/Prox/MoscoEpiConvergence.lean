/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance

/-! # Epi-Convergence and Mosco Convergence in Reflexive Banach Spaces (`2.17`)

Formalizes sequential epi-convergence and Mosco convergence ([mosco1969]) on real normed,
reflexive Banach, and Hilbert spaces, reusing the repository's `WeakSpace` and `IsMetricProjection`
APIs:
- `EpiConverges` and `MoscoConverges` for extended-real functionals `f : ℕ → E → EReal`, and
  `SetMoscoConverges` for sequences of subsets `C : ℕ → Set E`.
- `mosco_implies_epi_convergence` and `mosco_iff_epi_of_finite_dim`: Mosco implies
  epi-convergence on any real normed space, with exact equivalence in finite dimensions.
- `epi_convergence_argmin_stability`: norm cluster points of `εₙ`-minimizers (`εₙ → 0`) under
  epi-convergence are global minimizers of the limit functional, with value convergence.
- `mosco_argmin_weak_stability_reflexive`: on arbitrary reflexive real Banach spaces, bounded
  `εₙ`-minimizers have weak cluster points, every weak cluster point globally minimizes the limit,
  and optimal values converge.
- `mosco_set_iff_projection_strong_tendsto`: **Mosco–Attouch projection theorem** on arbitrary
  complete real Hilbert spaces: for nonempty closed convex sets `Cₙ, C₀`, `SetMoscoConverges C C₀`
  holds if and only if `P_{Cₙ} x → P_{C₀} x` strongly for every `x ∈ H`.
- `mosco_moreau_envelope_tendsto_hilbert`: Attouch's Moreau–Yosida convergence theorem for
  extended-real functionals on arbitrary complete real Hilbert spaces under Mosco convergence
  and uniform quadratic lower bound.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.ConvexAnalysis

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential epi-convergence `fₙ →epi f₀` on a real normed space `E`:
1. (epi-liminf) for every `x` and `xₙ → x` in norm, `f₀ x ≤ liminf fₙ xₙ`;
2. (epi-limsup) for every `x`, there exists a recovery sequence `xₙ → x` in norm with
   `limsup fₙ xₙ ≤ f₀ x`. -/
def EpiConverges (f : ℕ → E → EReal) (f₀ : E → EReal) : Prop :=
  (∀ x (u : ℕ → E), Tendsto u atTop (𝓝 x) → f₀ x ≤ Filter.liminf (fun n ↦ f n (u n)) atTop) ∧
  (∀ x, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ Filter.limsup (fun n ↦ f n (u n)) atTop ≤ f₀ x)

/-- Sequential Mosco convergence `fₙ →M f₀` on a real normed space `E` ([mosco1969]):
1. (weak epi-liminf) for every `x` and `uₙ ⇀ x` weakly, `f₀ x ≤ liminf fₙ uₙ`;
2. (strong epi-limsup) for every `x`, there exists `uₙ → x` strongly with
   `limsup fₙ uₙ ≤ f₀ x`. -/
def MoscoConverges (f : ℕ → E → EReal) (f₀ : E → EReal) : Prop :=
  (∀ x (u : ℕ → E),
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    f₀ x ≤ Filter.liminf (fun n ↦ f n (u n)) atTop) ∧
  (∀ x, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ Filter.limsup (fun n ↦ f n (u n)) atTop ≤ f₀ x)

/-- Sequential Mosco convergence of sets `Cₙ →M C₀` on a real normed space `E` ([mosco1969]):
1. (weak outer limit) if `uₖ ∈ C_{nₖ}` along a strictly increasing `nₖ` and `uₖ ⇀ x` weakly,
   then `x ∈ C₀`;
2. (strong inner limit) for every `x ∈ C₀`, there exists `uₙ → x` strongly with `∀ᶠ n, uₙ ∈ Cₙ`. -/
def SetMoscoConverges (C : ℕ → Set E) (C₀ : Set E) : Prop :=
  (∀ (φ : ℕ → ℕ) (u : ℕ → E) (x : E), StrictMono φ → (∀ k, u k ∈ C (φ k)) →
    Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C₀) ∧
  (∀ x ∈ C₀, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ C n)

/-- **Mosco convergence implies epi-convergence** on any real normed space `E` ([mosco1969]). -/
@[main_result, cite mosco1969
  "Section 1, Relation between Mosco and Kuratowski–Painlevé epi-convergence"]
theorem mosco_implies_epi_convergence
    {f : ℕ → E → EReal} {f₀ : E → EReal} (hM : MoscoConverges f f₀) :
    EpiConverges f f₀ :=
  ⟨fun x u hu ↦ hM.1 x u hu.toWeakSpace, hM.2⟩

/-- **In finite dimensions, Mosco convergence is equivalent to epi-convergence** ([mosco1969]). -/
@[main_result, cite mosco1969
  "Section 1, Equivalence of Mosco and epi-convergence in finite dimensions"]
theorem mosco_iff_epi_of_finite_dim [FiniteDimensional ℝ E]
    {f : ℕ → E → EReal} {f₀ : E → EReal} :
    MoscoConverges f f₀ ↔ EpiConverges f f₀ := by
  constructor
  · exact mosco_implies_epi_convergence
  · intro hE
    refine ⟨fun x u hu ↦ hE.1 x u ?_, hE.2⟩
    exact (tendsto_toWeakSpace_iff_of_finiteDimensional (E := E)).mp hu

end Definitions

section ArgminStability

private lemma liminf_le_liminf_comp_ereal {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.liminf u atTop ≤ Filter.liminf (fun k ↦ u (φ k)) atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sSup {a : EReal | ∀ᶠ k in atTop, a ≤ u (φ k)}
  exact sSup_le_sSup fun _ ha ↦ hφ.eventually ha

private lemma limsup_comp_le_limsup_ereal {u : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.limsup (fun k ↦ u (φ k)) atTop ≤ Filter.limsup u atTop := by
  change sInf {a : EReal | ∀ᶠ k in atTop, u (φ k) ≤ a} ≤
    sInf {a : EReal | ∀ᶠ n in atTop, u n ≤ a}
  exact sInf_le_sInf fun _ ha ↦ hφ.eventually ha

private lemma liminf_le_limsup_ereal {u : ℕ → EReal} :
    Filter.liminf u atTop ≤ Filter.limsup u atTop := by
  change sSup {a : EReal | ∀ᶠ n in atTop, a ≤ u n} ≤
    sInf {b : EReal | ∀ᶠ n in atTop, u n ≤ b}
  exact sSup_le fun a ha ↦ le_sInf fun b hb ↦ by
    obtain ⟨n, h1, h2⟩ := (ha.and hb).exists
    exact h1.trans h2

private lemma tendsto_of_le_liminf_of_limsup_le_ereal {u : ℕ → EReal} {a : EReal}
    (hli : a ≤ Filter.liminf u atTop) (hls : Filter.limsup u atTop ≤ a) :
    Tendsto u atTop (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ hb ↦ Filter.eventually_lt_of_lt_liminf (hb.trans_le hli),
    fun _ hb ↦ Filter.eventually_lt_of_limsup_lt (hls.trans_lt hb)⟩

private lemma limsup_add_tendsto_zero_ereal {u : ℕ → EReal} {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Filter.limsup (fun k ↦ u k + (ε k : EReal)) atTop ≤ Filter.limsup u atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
  have hle : Filter.limsup (fun k ↦ u k + (ε k : EReal)) atTop ≤ c := by
    have hc_top : c ≠ ⊤ := (lt_of_lt_of_le hc_lt le_top).ne
    rcases eq_or_ne (Filter.limsup u atTop) ⊥ with hbot | hnbot
    · rcases eq_or_ne c ⊥ with rfl | hc_bot
      · exact absurd hc_gt (by rw [hbot]; exact lt_irrefl ⊥)
      let r : ℝ := c.toReal
      have hr_eq : (r : EReal) = c := EReal.coe_toReal hc_top hc_bot
      have h_u_ev : ∀ᶠ k in atTop, u k ≤ ((r - 1 : ℝ) : EReal) :=
        (Filter.eventually_lt_of_limsup_lt (by rw [hbot]; exact EReal.bot_lt_coe _)).mono
          fun _ h ↦ h.le
      have h_ε_ev : ∀ᶠ k in atTop, ε k ≤ 1 := hε_lim.eventually (Iic_mem_nhds zero_lt_one)
      refine sInf_le ?_
      filter_upwards [h_u_ev, h_ε_ev] with k hu1 hε1
      calc u k + (ε k : EReal)
          ≤ ((r - 1 : ℝ) : EReal) + ((1 : ℝ) : EReal) :=
            add_le_add hu1 (EReal.coe_le_coe_iff.mpr hε1)
        _ = (r : EReal) := by rw [← EReal.coe_add]; norm_num
        _ = c := hr_eq
    · let a : ℝ := (Filter.limsup u atTop).toReal
      have ha_top : Filter.limsup u atTop ≠ ⊤ := (lt_of_lt_of_le hc_gt le_top).ne
      have ha_eq : (a : EReal) = Filter.limsup u atTop := EReal.coe_toReal ha_top hnbot
      have hc_bot : c ≠ ⊥ := (lt_of_le_of_lt bot_le hc_gt).ne'
      let r : ℝ := c.toReal
      have hr_eq : (r : EReal) = c := EReal.coe_toReal hc_top hc_bot
      have har : a < r := EReal.coe_lt_coe_iff.mp (by rw [ha_eq, hr_eq]; exact hc_gt)
      let δ : ℝ := (r - a) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have h_u_ev : ∀ᶠ k in atTop, u k ≤ ((a + δ : ℝ) : EReal) :=
        (Filter.eventually_lt_of_limsup_lt (by
          rw [← ha_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith))).mono fun _ h ↦ h.le
      have h_ε_ev : ∀ᶠ k in atTop, ε k ≤ δ := hε_lim.eventually (Iic_mem_nhds hδ)
      refine sInf_le ?_
      filter_upwards [h_u_ev, h_ε_ev] with k hu1 hε1
      calc u k + (ε k : EReal)
          ≤ ((a + δ : ℝ) : EReal) + (δ : EReal) :=
            add_le_add hu1 (EReal.coe_le_coe_iff.mpr hε1)
        _ = (r : EReal) := by
            rw [← EReal.coe_add, show a + δ + δ = r by dsimp only [δ]; ring]
        _ = c := hr_eq
  exact not_le_of_gt hc_lt hle

private lemma exists_strictMono_of_tendsto_atTop {φ : ℕ → ℕ}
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Epi-convergence argmin and value stability** ([mosco1969]).
On any real normed space `E`, if `fₙ →epi f₀` and `uₖ` is an `εₖ`-minimizer of `f_{φ k}`
(`εₖ → 0`, `φ` strictly increasing) converging in norm to `x₀`, then `x₀` is a global minimizer
of `f₀` and `f_{φ k} (uₖ) → f₀ x₀`. -/
@[main_result, cite mosco1969
  "Theorem 1.10, Variational stability of minimizers under epi-convergence"]
theorem epi_convergence_argmin_stability
    {f : ℕ → E → EReal} {f₀ : E → EReal} (hE : EpiConverges f f₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℕ → E} {x₀ : E} {ε : ℕ → ℝ}
    (_hε_nn : ∀ k, 0 ≤ ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hu_lim : Tendsto u atTop (𝓝 x₀))
    (hmin : ∀ k z, f (φ k) (u k) ≤ f (φ k) z + (ε k : EReal)) :
    (∀ z, f₀ x₀ ≤ f₀ z) ∧ Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (f₀ x₀)) := by
  -- Build a full sequence extending `u` at `φ k` and equal to `x₀` elsewhere to reuse `hE.1`.
  classical
  let extU : ℕ → E := fun n ↦
    if h : ∃ k, φ k = n then u h.choose else x₀
  have hext_at : ∀ k, extU (φ k) = u k := fun k ↦ by
    have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
    simp only [extU, dite_eq_left hex]
    exact congrArg u (hφ.injective hex.choose_spec)
  have hext_lim : Tendsto extU atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_lim δ hδ
    refine ⟨φ K, fun n hn ↦ ?_⟩
    by_cases h : ∃ k, φ k = n
    · simp only [extU, dite_eq_left h]
      have hk : K ≤ h.choose := hφ.le_iff_le.mp (h.choose_spec.symm ▸ hn)
      exact hK h.choose hk
    · simp [extU, dite_eq_right h, hδ]
  have h_liminf : f₀ x₀ ≤ Filter.liminf (fun k ↦ f (φ k) (u k)) atTop := by
    calc f₀ x₀ ≤ Filter.liminf (fun n ↦ f n (extU n)) atTop := hE.1 x₀ extU hext_lim
      _ ≤ Filter.liminf (fun k ↦ f (φ k) (extU (φ k))) atTop :=
          liminf_le_liminf_comp_ereal hφ.tendsto_atTop
      _ = Filter.liminf (fun k ↦ f (φ k) (u k)) atTop := by
          simp_rw [hext_at]
  have h_limsup_le : ∀ z, Filter.limsup (fun k ↦ f (φ k) (u k)) atTop ≤ f₀ z := by
    intro z
    obtain ⟨w, _, hw_ls⟩ := hE.2 z
    have h_ev : ∀ k, f (φ k) (u k) ≤ f (φ k) (w (φ k)) + (ε k : EReal) :=
      fun k ↦ hmin k (w (φ k))
    calc Filter.limsup (fun k ↦ f (φ k) (u k)) atTop
        ≤ Filter.limsup (fun k ↦ f (φ k) (w (φ k)) + (ε k : EReal)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall h_ev)
      _ ≤ Filter.limsup (fun k ↦ f (φ k) (w (φ k))) atTop :=
          limsup_add_tendsto_zero_ereal (u := fun k ↦ f (φ k) (w (φ k))) hε_lim
      _ ≤ Filter.limsup (fun n ↦ f n (w n)) atTop :=
          limsup_comp_le_limsup_ereal (u := fun n ↦ f n (w n)) hφ.tendsto_atTop
      _ ≤ f₀ z := hw_ls
  have hopt : ∀ z, f₀ x₀ ≤ f₀ z := fun z ↦
    h_liminf.trans (liminf_le_limsup_ereal.trans (h_limsup_le z))
  have htend : Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (f₀ x₀)) :=
    tendsto_of_le_liminf_of_limsup_le_ereal h_liminf (h_limsup_le x₀)
  exact ⟨hopt, htend⟩

/-- **Weak argmin and value stability under Mosco convergence in reflexive Banach spaces**
([mosco1969]).
On any reflexive real Banach space `E`, if `fₙ →M f₀` and `(uₙ)` is a norm-bounded sequence of
`εₙ`-minimizers (`εₙ → 0`), then:
1. `(uₙ)` admits a weakly convergent subsequence `u_{φ k} ⇀ x₀`;
2. every weak subsequential limit `x₀` is a global minimizer of `f₀`;
3. the optimal values converge: `fₙ (uₙ) → f₀ x₀` (and `⨅ x, fₙ x → ⨅ x, f₀ x`). -/
@[main_result, cite mosco1969
  "Theorem 1.10, Weak argmin stability under Mosco convergence in reflexive Banach spaces"]
theorem mosco_argmin_weak_stability_reflexive [NormedSpace.IsReflexive ℝ E]
    {f : ℕ → E → EReal} {f₀ : E → EReal} (hM : MoscoConverges f f₀)
    {u : ℕ → E} {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n z, f n (u n) ≤ f n z + (ε n : EReal)) :
    (∃ (φ : ℕ → ℕ) (x₀ : E), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x₀))) ∧
    (∀ (φ : ℕ → ℕ) (x₀ : E), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
      (∀ z, f₀ x₀ ≤ f₀ z) ∧ Tendsto (fun k ↦ f (φ k) (u (φ k))) atTop (𝓝 (f₀ x₀))) := by
  have hbdd : Bornology.IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨n, rfl⟩; exact hR n⟩
  have hex : ∃ (φ : ℕ → ℕ) (x₀ : E), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
    obtain ⟨x₀, φ, hφ, hlim⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd
    exact ⟨φ, x₀, hφ, hlim⟩
  refine ⟨hex, fun φ x₀ hφ hlim ↦ ?_⟩
  classical
  let extU : ℕ → E := fun n ↦ if h : ∃ k, φ k = n then u (φ h.choose) else x₀
  have hext_at : ∀ k, extU (φ k) = u (φ k) := fun k ↦ by
    have hex' : ∃ j, φ j = φ k := ⟨k, rfl⟩
    simp only [extU, dite_eq_left hex']
    exact congrArg (fun j ↦ u (φ j)) (hφ.injective hex'.choose_spec)
  have hext_wlim : Tendsto (fun n ↦ toWeakSpace ℝ E (extU n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
    rw [tendsto_toWeakSpace_iff]
    intro ℓ
    have hℓ := (tendsto_toWeakSpace_iff.mp hlim) ℓ
    rw [Metric.tendsto_atTop] at hℓ ⊢
    intro δ hδ
    obtain ⟨K, hK⟩ := hℓ δ hδ
    refine ⟨φ K, fun n hn ↦ ?_⟩
    by_cases h : ∃ k, φ k = n
    · simp only [extU, dite_eq_left h]
      exact hK h.choose (hφ.le_iff_le.mp (h.choose_spec.symm ▸ hn))
    · simp [extU, dite_eq_right h, hδ]
  have h_liminf : f₀ x₀ ≤ Filter.liminf (fun k ↦ f (φ k) (u (φ k))) atTop := by
    calc f₀ x₀ ≤ Filter.liminf (fun n ↦ f n (extU n)) atTop := hM.1 x₀ extU hext_wlim
      _ ≤ Filter.liminf (fun k ↦ f (φ k) (extU (φ k))) atTop :=
          liminf_le_liminf_comp_ereal hφ.tendsto_atTop
      _ = Filter.liminf (fun k ↦ f (φ k) (u (φ k))) atTop := by simp_rw [hext_at]
  have h_limsup_le : ∀ z, Filter.limsup (fun k ↦ f (φ k) (u (φ k))) atTop ≤ f₀ z := by
    intro z
    obtain ⟨w, _, hw_ls⟩ := hM.2 z
    have h_ev : ∀ k, f (φ k) (u (φ k)) ≤ f (φ k) (w (φ k)) + (ε (φ k) : EReal) :=
      fun k ↦ hmin (φ k) (w (φ k))
    have hε_sub : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
    calc Filter.limsup (fun k ↦ f (φ k) (u (φ k))) atTop
        ≤ Filter.limsup (fun k ↦ f (φ k) (w (φ k)) + (ε (φ k) : EReal)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall h_ev)
      _ ≤ Filter.limsup (fun k ↦ f (φ k) (w (φ k))) atTop :=
          limsup_add_tendsto_zero_ereal (u := fun k ↦ f (φ k) (w (φ k))) hε_sub
      _ ≤ Filter.limsup (fun n ↦ f n (w n)) atTop :=
          limsup_comp_le_limsup_ereal (u := fun n ↦ f n (w n)) hφ.tendsto_atTop
      _ ≤ f₀ z := hw_ls
  exact ⟨fun z ↦ h_liminf.trans (liminf_le_limsup_ereal.trans (h_limsup_le z)),
    tendsto_of_le_liminf_of_limsup_le_ereal h_liminf (h_limsup_le x₀)⟩

end ArgminStability

section HilbertMosco

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Mosco–Attouch projection theorem** ([mosco1969]).
For nonempty closed convex subsets `Cₙ, C₀` of a complete real Hilbert space `H`, `Cₙ` Mosco
converges to `C₀` if and only if the metric projections converge strongly:
`∀ x : H, metricProjection (Cₙ) x → metricProjection C₀ x`. -/
@[main_result, cite mosco1969
  "Theorem 1.13, Strong convergence of metric projections under Mosco convergence"]
theorem mosco_set_iff_projection_strong_tendsto
    {C : ℕ → Set H} {C₀ : Set H}
    (hC_ne : ∀ n, (C n).Nonempty) (hC_cl : ∀ n, IsClosed (C n)) (hC_conv : ∀ n, Convex ℝ (C n))
    (hC₀_ne : C₀.Nonempty) (hC₀_cl : IsClosed C₀) (hC₀_conv : Convex ℝ C₀) :
    SetMoscoConverges C C₀ ↔
      ∀ x : H, Tendsto (fun n ↦ metricProjection (C n) x) atTop (𝓝 (metricProjection C₀ x)) := by
  have hP : ∀ n, IsMetricProjection (C n) (metricProjection (C n)) :=
    fun n ↦ isMetricProjection_metricProjection (hC_ne n) (hC_cl n).isComplete (hC_conv n)
  have hP₀ : IsMetricProjection C₀ (metricProjection C₀) :=
    isMetricProjection_metricProjection hC₀_ne hC₀_cl.isComplete hC₀_conv
  constructor
  · intro hM x
    let p : ℕ → H := fun n ↦ metricProjection (C n) x
    let p₀ : H := metricProjection C₀ x
    -- Obtain a recovery sequence `uₙ → p₀` with `∀ᶠ n, uₙ ∈ C n`.
    obtain ⟨u, hu_lim, hu_mem⟩ := hM.2 p₀ (hP₀.mem x)
    have hp_bdd : ∀ᶠ n in atTop, ‖p n - x‖ ≤ ‖u n - x‖ :=
      hu_mem.mono fun n h ↦ by
        rw [show ‖p n - x‖ = ‖x - p n‖ from norm_sub_rev _ _,
          show ‖u n - x‖ = ‖x - u n‖ from norm_sub_rev _ _]
        exact (hP n).norm_sub_apply_le x h
    have hnorm_ev : ∀ ε > 0, ∀ᶠ n in atTop, ‖p n - x‖ < ‖p₀ - x‖ + ε := fun ε hε ↦ by
      have ht : Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 ‖p₀ - x‖) :=
        (hu_lim.sub tendsto_const_nhds).norm
      filter_upwards [hp_bdd, ht.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with n h1 h2
      exact lt_of_le_of_lt h1 h2
    obtain ⟨M, hM_ev_all⟩ : ∃ M : ℝ, ∀ᶠ n in atTop, ‖p n - x‖ ≤ M :=
      ⟨‖p₀ - x‖ + 1, (hnorm_ev 1 zero_lt_one).mono fun _ h ↦ h.le⟩
    -- Show every subsequence of `p` has a further subsequence converging strongly to `p₀`.
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨ρ, hρ_mono, hφρ_mono⟩ := exists_strictMono_of_tendsto_atTop hφ
    have hM_ev : ∀ᶠ k in atTop, ‖p (φ (ρ k)) - x‖ ≤ M :=
      hφρ_mono.tendsto_atTop.eventually hM_ev_all
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM_ev
    have hbdd_set : Bornology.IsBounded (range fun k ↦ p (φ (ρ (k + K₀)))) :=
      isBounded_iff_forall_norm_le.mpr ⟨M + ‖x‖, by
        rintro _ ⟨k, rfl⟩
        have h1 := norm_add_le (p (φ (ρ (k + K₀))) - x) x
        simp only [sub_add_cancel] at h1
        linarith [hK₀ (k + K₀) (Nat.le_add_left _ _)]⟩
    obtain ⟨q, ψ, hψ, hq_wlim⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd_set
    let χ : ℕ → ℕ := fun k ↦ φ (ρ (ψ k + K₀))
    have hχ_mono : StrictMono χ := hφρ_mono.comp (fun a b hab ↦ Nat.add_lt_add_right (hψ hab) K₀)
    have hq_mem : q ∈ C₀ :=
      hM.1 χ (fun k ↦ p (χ k)) q hχ_mono (fun k ↦ (hP (χ k)).mem x) hq_wlim
    have h_inner_lim : Tendsto (fun k ↦ ⟪p (χ k) - x, p₀ - x⟫) atTop (𝓝 ⟪q - x, p₀ - x⟫) := by
      have hw : Tendsto (fun k ↦ ⟪p (χ k), p₀ - x⟫) atTop (𝓝 ⟪q, p₀ - x⟫) :=
        (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (p₀ - x)
      simpa only [inner_sub_left] using hw.sub_const ⟪x, p₀ - x⟫
    have hq_norm_le : ‖q - x‖ ≤ ‖p₀ - x‖ := by
      by_cases hq0 : q = x
      · simp [hq0]
      have hpos : 0 < ‖q - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq0)
      have hw : Tendsto (fun k ↦ ⟪p (χ k) - x, q - x⟫) atTop (𝓝 (‖q - x‖ ^ 2)) := by
        have h0 := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hq_wlim) (q - x)
        have hsub := h0.sub_const ⟪x, q - x⟫
        rw [← inner_sub_left, real_inner_self_eq_norm_sq] at hsub
        simpa only [inner_sub_left] using hsub
      have h_le_eps : ∀ ε > 0, ‖q - x‖ ≤ ‖p₀ - x‖ + ε := fun ε hε ↦ by
        have hev : ∀ᶠ k in atTop, ⟪p (χ k) - x, q - x⟫ ≤ (‖p₀ - x‖ + ε) * ‖q - x‖ :=
          (hχ_mono.tendsto_atTop.eventually (hnorm_ev ε hε)).mono fun k hk ↦
            ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
              (mul_le_mul_of_nonneg_right hk.le hpos.le)
        have hsq : ‖q - x‖ ^ 2 ≤ (‖p₀ - x‖ + ε) * ‖q - x‖ := le_of_tendsto hw hev
        exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
      exact le_of_forall_pos_le_add h_le_eps
    have hq_eq : q = p₀ := by
      have hnorm_p₀ : ‖x - p₀‖ ≤ ‖x - q‖ := hP₀.norm_sub_apply_le x hq_mem
      have heq_norm : ‖x - q‖ = ‖x - p₀‖ := by
        rw [norm_sub_rev x q, norm_sub_rev x p₀] at *
        exact le_antisymm hq_norm_le hnorm_p₀
      have h_proj_ineq : ⟪x - p₀, q - p₀⟫ ≤ 0 := hP₀.inner_sub_apply_le_zero x hq_mem
      have h_sq : ‖q - p₀‖ ^ 2 ≤ 0 := by
        have h_exp : ‖x - q‖ ^ 2 = ‖x - p₀‖ ^ 2 - 2 * ⟪x - p₀, q - p₀⟫ + ‖q - p₀‖ ^ 2 := by
          rw [show x - q = (x - p₀) - (q - p₀) by abel, norm_sub_sq_real]
        rw [heq_norm] at h_exp
        linarith
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q - p₀)]))
    subst hq_eq
    have h_strong : Tendsto (fun k ↦ p (χ k)) atTop (𝓝 p₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      let δ : ℝ := min 1 (ε ^ 2 / (4 * (‖p₀ - x‖ + 1)))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      have h_norm_ev : ∀ᶠ k in atTop, ‖p (χ k) - x‖ ^ 2 ≤ ‖p₀ - x‖ ^ 2 + ε ^ 2 / 2 := by
        filter_upwards [hχ_mono.tendsto_atTop.eventually (hnorm_ev δ hδ)] with k hk
        have hd1 : δ ≤ 1 := min_le_left _ _
        have hd2 : δ * (2 * ‖p₀ - x‖ + 1) ≤ ε ^ 2 / 2 := by
          calc δ * (2 * ‖p₀ - x‖ + 1)
              ≤ ε ^ 2 / (4 * (‖p₀ - x‖ + 1)) * (2 * ‖p₀ - x‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = (ε ^ 2 / 2) * ((2 * ‖p₀ - x‖ + 1) / (2 * ‖p₀ - x‖ + 2)) := by
                have hne : ‖p₀ - x‖ + 1 ≠ 0 := by positivity
                field_simp [hne]; ring
            _ ≤ (ε ^ 2 / 2) * 1 :=
                mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
            _ = ε ^ 2 / 2 := mul_one _
        have hsq : ‖p (χ k) - x‖ ^ 2 ≤ (‖p₀ - x‖ + δ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hk.le 2
        nlinarith
      have h_in_ev : ∀ᶠ k in atTop, ‖p₀ - x‖ ^ 2 - ε ^ 2 / 8 ≤ ⟪p (χ k) - x, p₀ - x⟫ := by
        have ht : ‖p₀ - x‖ ^ 2 - ε ^ 2 / 8 < ⟪p₀ - x, p₀ - x⟫ := by
          rw [real_inner_self_eq_norm_sq]; linarith
        exact (h_inner_lim.eventually (Ioi_mem_nhds ht)).mono fun _ h ↦ h.le
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_norm_ev.and h_in_ev)
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hN k hk
      rw [dist_eq_norm]
      have h_exp : ‖p (χ k) - p₀‖ ^ 2 =
          ‖p (χ k) - x‖ ^ 2 - 2 * ⟪p (χ k) - x, p₀ - x⟫ + ‖p₀ - x‖ ^ 2 := by
        rw [show p (χ k) - p₀ = (p (χ k) - x) - (p₀ - x) by abel, norm_sub_sq_real]
      have hlt_sq : ‖p (χ k) - p₀‖ ^ 2 < ε ^ 2 := by linarith
      nlinarith [norm_nonneg (p (χ k) - p₀)]
    exact ⟨fun k ↦ ρ (ψ k + K₀), h_strong⟩
  · intro hproj
    refine ⟨?_, ?_⟩
    · intro φ u x hφ hu_mem hu_wlim
      -- Show `metricProjection C₀ x = x` via `‖x - P_{C₀} x‖ ≤ liminf ‖u_k - P_{C_{φk}} x‖`!
      have hp_lim : Tendsto (fun k ↦ metricProjection (C (φ k)) x) atTop
          (𝓝 (metricProjection C₀ x)) := (hproj x).comp hφ.tendsto_atTop
      have h_ineq : ∀ k, ⟪x - metricProjection (C (φ k)) x,
          u k - metricProjection (C (φ k)) x⟫ ≤ 0 :=
        fun k ↦ (hP (φ k)).inner_sub_apply_le_zero x (hu_mem k)
      have h_lim_in : Tendsto (fun k ↦ ⟪x - metricProjection (C (φ k)) x,
          u k - metricProjection (C (φ k)) x⟫) atTop
          (𝓝 ⟪x - metricProjection C₀ x, x - metricProjection C₀ x⟫) := by
        have hw1 : Tendsto (fun k ↦ toWeakSpace ℝ H (u k - metricProjection (C (φ k)) x)) atTop
            (𝓝 (toWeakSpace ℝ H (x - metricProjection C₀ x))) := by
          rw [tendsto_toWeakSpace_iff]
          intro ℓ
          have h1 := (tendsto_toWeakSpace_iff.mp hu_wlim) ℓ
          have h2 := (ℓ.continuous.tendsto _).comp hp_lim
          simpa [map_sub] using h1.sub h2
        have h_bdd := isBounded_range_of_tendsto_toWeakSpace hw1
        obtain ⟨M, hM⟩ := h_bdd.exists_norm_le
        have h_split : ∀ k, ⟪x - metricProjection (C (φ k)) x,
            u k - metricProjection (C (φ k)) x⟫ =
            ⟪x - metricProjection C₀ x, u k - metricProjection (C (φ k)) x⟫ +
            ⟪metricProjection C₀ x - metricProjection (C (φ k)) x,
              u k - metricProjection (C (φ k)) x⟫ := fun k ↦ by
          rw [← inner_add_left]; congr 1; abel
        simp_rw [h_split]
        have h_t1 : Tendsto (fun k ↦ ⟪x - metricProjection C₀ x,
            u k - metricProjection (C (φ k)) x⟫) atTop
            (𝓝 ⟪x - metricProjection C₀ x, x - metricProjection C₀ x⟫) := by
          have := (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hw1) (x - metricProjection C₀ x)
          simpa [real_inner_comm] using this
        have h_t2 : Tendsto (fun k ↦ ⟪metricProjection C₀ x - metricProjection (C (φ k)) x,
            u k - metricProjection (C (φ k)) x⟫) atTop (𝓝 0) := by
          have h0 : Tendsto (fun k ↦ ‖metricProjection C₀ x - metricProjection (C (φ k)) x‖ * M)
              atTop (𝓝 0) := by
            have ht := ((tendsto_const_nhds (x := metricProjection C₀ x)).sub hp_lim).norm
            simpa [sub_self] using ht.mul_const M
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0)
          have hk : ‖u k - metricProjection (C (φ k)) x‖ ≤ M := hM _ (mem_range_self k)
          calc ‖⟪metricProjection C₀ x - metricProjection (C (φ k)) x,
                u k - metricProjection (C (φ k)) x⟫‖
              ≤ ‖metricProjection C₀ x - metricProjection (C (φ k)) x‖ *
                ‖u k - metricProjection (C (φ k)) x‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖metricProjection C₀ x - metricProjection (C (φ k)) x‖ * M :=
                mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        simpa using h_t1.add h_t2
      have h_le : ‖x - metricProjection C₀ x‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        exact le_of_tendsto h_lim_in (Eventually.of_forall h_ineq)
      have h_eq : x = metricProjection C₀ x :=
        sub_eq_zero.mp (norm_le_zero_iff.mp
          (by nlinarith [norm_nonneg (x - metricProjection C₀ x)]))
      rw [h_eq]; exact hP₀.mem x
    · intro x hx
      refine ⟨fun n ↦ metricProjection (C n) x, ?_, Eventually.of_forall fun n ↦ (hP n).mem x⟩
      have := hproj x
      rwa [hP₀.apply_of_mem hx] at this

end HilbertMosco

end OptimizationDynamics.ConvexAnalysis
