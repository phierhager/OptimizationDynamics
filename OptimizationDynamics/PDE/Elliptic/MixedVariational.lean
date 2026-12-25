/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import OptimizationDynamics.PDE.Elliptic.Galerkin
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance

/-!
# Babuška–Brezzi Inf-Sup Stability and Saddle-Point Well-Posedness

This module develops abstract inf-sup stability and mixed variational well-posedness beyond
Lax–Milgram coercivity, building on `Variational.lean` and `Galerkin.lean`:

1. **Banach–Nečas–Babuška (BNB) theorem** ([babuska1971], [ern2004]):
   For a bounded bilinear form `a : U →L[ℝ] V →L[ℝ] ℝ` between a complete real Banach space `U`
   and a reflexive real Banach space `V`, the inf-sup condition `α ‖u‖ ≤ ‖a u‖` (`α > 0`) together
   with nondegeneracy on `V` holds if and only if the induced operator `U →L[ℝ] StrongDual ℝ V`
   is a continuous linear equivalence, yielding a unique solution `u` with `‖u‖ ≤ ‖ℓ‖ / α`.
2. **Babuška–Céa Petrov–Galerkin quasi-optimality** ([babuska1971]):
   For complete subspaces `U_h ≤ U`, `V_h ≤ V` satisfying the discrete inf-sup condition with
   constant `α_h > 0`, the discrete solution satisfies `‖u - u_h‖ ≤ (1 + ‖a‖ / α_h) ‖u - w_h‖`.
3. **Hilbert closed-range lifting lemma**:
   For a bounded bilinear form `b : V →L[ℝ] Q →L[ℝ] ℝ` on complete real Hilbert spaces satisfying
   the inf-sup condition `β ‖q‖ ≤ ‖b.flip q‖` (`β > 0`), the adjoint Riesz operator has closed
   range equal to `(ker B_H)ᗮ`, and every `g : StrongDual ℝ Q` admits a unique lifting
   `u_g ∈ (ker B_H)ᗮ` with `b u_g q = g q` and `‖u_g‖ ≤ ‖g‖ / β`.
4. **Brezzi's saddle-point theorem and mixed Galerkin estimate** ([brezzi1974], [boffi2013]):
   Under BNB stability of `a` on `ker b` (or coercivity via `isCoercive_restrictedForm`) and
   inf-sup stability of `b.flip`, the mixed system
   `a u v + b v p = f v`, `b u q = g q`
   admits a unique solution operator `(StrongDual ℝ V × StrongDual ℝ Q) →L[ℝ] V × Q` with the
   sharp Brezzi stability bounds and discrete mixed quasi-optimality estimate.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Submodule

namespace OptimizationDynamics.PDE.Elliptic

section InfSup

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bounded bilinear form `a : U →L[ℝ] V →L[ℝ] ℝ` satisfies the *inf-sup condition* with
constant `α`: `0 < α` and `α * ‖u‖ ≤ ‖a u‖` for all `u : U`.

Since `‖a u‖ = sup_{v ≠ 0} |a u v| / ‖v‖`, this is the canonical operator-norm form of the
classical Ladyzhenskaya–Babuška–Brezzi inf-sup inequality. -/
def SatisfiesInfSup (a : U →L[ℝ] V →L[ℝ] ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ u : U, α * ‖u‖ ≤ ‖a u‖

/-- A bilinear form satisfying the inf-sup condition is injective as a map into `StrongDual ℝ V`. -/
theorem SatisfiesInfSup.injective {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) : Function.Injective a := by
  intro u₁ u₂ h
  have h0 : a (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  have hle : α * ‖u₁ - u₂‖ ≤ 0 := by simpa [h0] using ha.2 (u₁ - u₂)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle ha.1))

/-- Explicit norm bound from the inf-sup inequality: `‖u‖ ≤ ‖a u‖ / α`. -/
theorem SatisfiesInfSup.norm_le_div {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (u : U) : ‖u‖ ≤ ‖a u‖ / α := by
  rw [le_div_iff₀ ha.1]
  linarith [ha.2 u]

/-- A coercive bilinear form satisfies the inf-sup condition with its coercivity constant. -/
theorem satisfiesInfSup_of_coercive {a : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 < c) (hco : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ a v v) :
    SatisfiesInfSup a c := by
  refine ⟨hc, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hb : c * ‖u‖ * ‖u‖ ≤ ‖a u‖ * ‖u‖ :=
      (hco u).trans ((le_abs_self _).trans ((a u).le_opNorm u))
    nlinarith only [hb, hpos]

/-- Construct `SatisfiesInfSup` from explicit test vectors realizing the lower bound. -/
theorem satisfiesInfSup_of_forall_exists {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (h : ∀ u : U, u ≠ 0 → ∃ v : V, v ≠ 0 ∧ α * ‖u‖ * ‖v‖ ≤ a u v) :
    SatisfiesInfSup a α := by
  refine ⟨hα, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨v, hv, hle⟩ := h u hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hb : α * ‖u‖ * ‖v‖ ≤ ‖a u‖ * ‖v‖ :=
      hle.trans ((le_abs_self _).trans ((a u).le_opNorm v))
    nlinarith only [hb, hv_pos]

/-- On a nontrivial test space `V`, `SatisfiesInfSup a α` is equivalent to the classical
supremum form `0 < α ∧ ∀ u, α * ‖u‖ ≤ ⨆ v : {v : V // v ≠ 0}, a u v / ‖(v : V)‖`. -/
theorem satisfiesInfSup_iff_ciSup [Nontrivial V] {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} :
    SatisfiesInfSup a α ↔
      0 < α ∧ ∀ u : U, α * ‖u‖ ≤ ⨆ v : {v : V // v ≠ 0}, a u v / ‖(v : V)‖ := by
  have : Nonempty {v : V // v ≠ 0} := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨v, hv⟩⟩
  have hbdd : ∀ u : U, BddAbove (Set.range fun v : {v : V // v ≠ 0} ↦ a u v / ‖(v : V)‖) := by
    intro u
    refine ⟨‖a u‖, ?_⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hv)]
    exact (le_abs_self _).trans ((a u).le_opNorm v)
  have hnorm_eq : ∀ u : U, ‖a u‖ = ⨆ v : {v : V // v ≠ 0}, a u v / ‖(v : V)‖ := by
    intro u
    refine le_antisymm ?_ (ciSup_le fun ⟨v, hv⟩ ↦ by
      rw [div_le_iff₀ (norm_pos_iff.mpr hv)]
      exact (le_abs_self _).trans ((a u).le_opNorm v))
    refine ContinuousLinearMap.opNorm_le_bound (a u) ?_ fun v ↦ ?_
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hnonneg : 0 ≤ max (a u v₀ / ‖v₀‖) (a u (-v₀) / ‖-v₀‖) := by
        rw [map_neg, norm_neg, neg_div]
        exact le_max_iff.mpr (le_total (a u v₀ / ‖v₀‖) (-(a u v₀ / ‖v₀‖)) |>.elim
          (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)))
      exact hnonneg.trans (max_le
        (le_ciSup (hbdd u) ⟨v₀, hv₀⟩)
        (le_ciSup (hbdd u) ⟨-v₀, neg_ne_zero.mpr hv₀⟩))
    · by_cases hv : v = 0
      · simp [hv]
      · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 := le_ciSup (hbdd u) ⟨-v, neg_ne_zero.mpr hv⟩
          rw [map_neg, norm_neg, neg_div] at h1
          have h2 : -(⨆ v : {v : V // v ≠ 0}, a u v / ‖(v : V)‖) ≤ a u v / ‖v‖ :=
            neg_le.mp h1
          rw [le_div_iff₀ hpos] at h2
          linarith
        · have h1 := le_ciSup (hbdd u) ⟨v, hv⟩
          rw [div_le_iff₀ hpos] at h1
          linarith
  simp_rw [SatisfiesInfSup, hnorm_eq]

/-- A bilinear form satisfying `SatisfiesInfSup` on a complete trial space `U` has closed range
in `StrongDual ℝ V`. -/
theorem SatisfiesInfSup.isClosed_range [CompleteSpace U] {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) : IsClosed (Set.range a) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hlim
  choose u hu using hy
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcy := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcy
    obtain ⟨N, hN⟩ := hcy (α * ε) (mul_pos ha.1 hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : α * ‖u m - u n‖ ≤ ‖a (u m - u n)‖ := ha.2 (u m - u n)
    rw [map_sub, hu m, hu n] at h1
    have h2 : ‖y m - y n‖ < α * ε := by simpa [dist_eq_norm] using hN m hm n hn
    nlinarith [ha.1]
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u₀, ?_⟩
  have hlim' : Filter.Tendsto (fun n ↦ a (u n)) Filter.atTop (nhds (a u₀)) :=
    (a.continuous.tendsto u₀).comp hu₀
  simp_rw [hu] at hlim'
  exact tendsto_nhds_unique hlim' hlim

end InfSup

section BanachNecasBabuska

private lemma eq_zero_on_submodule_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} {f : StrongDual ℝ E} {c : ℝ} (h : ∀ y ∈ S, f y < c) :
    ∀ y ∈ S, f y = 0 := by
  intro y hy
  by_contra hne
  have hmem : ((|c| + 1) / f y) • y ∈ S := S.smul_mem _ hy
  have hlt := h _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
  linarith [le_abs_self c]

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace.IsReflexive ℝ V]

/-- If `a : U →L[ℝ] V →L[ℝ] ℝ` satisfies `SatisfiesInfSup a α` and is nondegenerate in the second
argument (`∀ v, (∀ u, a u v = 0) → v = 0`), with `U` Banach and `V` reflexive Banach, then `a`
is surjective onto `StrongDual ℝ V`. -/
theorem SatisfiesInfSup.surjective_of_nondegenerate {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0) :
    Function.Surjective a := by
  intro ℓ
  by_contra hnot
  have hclosed : IsClosed (Set.range a) := ha.isClosed_range
  let S : Submodule ℝ (StrongDual ℝ V) := LinearMap.range a.toLinearMap
  have hS_closed : IsClosed (S : Set (StrongDual ℝ V)) := hclosed
  have hnot_S : ℓ ∉ (S : Set (StrongDual ℝ V)) := hnot
  obtain ⟨Φ, c, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point S.convex hS_closed hnot_S
  have hzero : ∀ y ∈ S, Φ y = 0 := eq_zero_on_submodule_of_lt hlt
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have h0' : 0 < c := by simpa [h0] using hlt 0 S.zero_mem
    have hℓ' : c < 0 := by simpa [h0] using hgt
    linarith
  obtain ⟨v, hv⟩ := NormedSpace.IsReflexive.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := V) Φ
  have hv_zero : ∀ u : U, a u v = 0 := by
    intro u
    have h1 := hzero (a u) ⟨u, rfl⟩
    rw [← hv] at h1
    exact h1
  have hv0 : v = 0 := hnd v hv_zero
  apply hΦ_ne
  rw [← hv, hv0, map_zero]

/-- The Banach–Nečas–Babuška continuous linear equivalence `U ≃L[ℝ] StrongDual ℝ V`. -/
def bnbEquiv {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0) :
    U ≃L[ℝ] StrongDual ℝ V :=
  ContinuousLinearEquiv.ofBijective a
    (LinearMap.ker_eq_bot.mpr ha.injective)
    (LinearMap.range_eq_top.mpr (ha.surjective_of_nondegenerate hnd))

/-- The constructed Banach–Nečas–Babuška solution operator `StrongDual ℝ V →L[ℝ] U`. -/
def bnbSolutionOperator {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0) :
    StrongDual ℝ V →L[ℝ] U :=
  (bnbEquiv ha hnd).symm.toContinuousLinearMap

/-- The constructed BNB solution satisfies `a u v = ℓ v` for every test vector `v`. -/
theorem bnbSolutionOperator_spec {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0)
    (ℓ : StrongDual ℝ V) (v : V) :
    a (bnbSolutionOperator ha hnd ℓ) v = ℓ v := by
  have h : bnbEquiv ha hnd ((bnbEquiv ha hnd).symm ℓ) = ℓ := (bnbEquiv ha hnd).apply_symm_apply ℓ
  have h' : a (bnbSolutionOperator ha hnd ℓ) = ℓ := h
  exact congrFun (congrArg DFunLike.coe h') v

/-- Uniqueness of weak solutions under the Banach–Nečas–Babuška hypotheses. -/
theorem bnbSolutionOperator_unique {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0)
    {ℓ : StrongDual ℝ V} {u : U} (hu : ∀ v : V, a u v = ℓ v) :
    u = bnbSolutionOperator ha hnd ℓ := by
  apply ha.injective
  ext v
  rw [hu, bnbSolutionOperator_spec]

/-- Sharp inverse-inf-sup norm bound: `‖bnbSolutionOperator ha hnd ℓ‖ ≤ ‖ℓ‖ / α`. -/
theorem bnbSolutionOperator_norm_le {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0)
    (ℓ : StrongDual ℝ V) :
    ‖bnbSolutionOperator ha hnd ℓ‖ ≤ ‖ℓ‖ / α := by
  have h := ha.norm_le_div (bnbSolutionOperator ha hnd ℓ)
  have heq : a (bnbSolutionOperator ha hnd ℓ) = ℓ :=
    ContinuousLinearMap.ext (bnbSolutionOperator_spec ha hnd ℓ)
  rwa [heq] at h

/-- **Banach–Nečas–Babuška (BNB) theorem** ([babuska1971], [ern2004]).
On a complete real Banach space `U` and a reflexive real Banach space `V`, a bounded bilinear form
`a : U →L[ℝ] V →L[ℝ] ℝ` defines a well-posed variational problem (bijective onto `StrongDual ℝ V`
with bounded inverse) if and only if it satisfies the inf-sup condition for some `α > 0` and is
nondegenerate in the second argument. -/
@[main_result, cite babuska1971 "Theorem 2.1, Generalized Lax–Milgram (Banach–Nečas–Babuška)"]
theorem bnb_well_posed_iff (a : U →L[ℝ] V →L[ℝ] ℝ) :
    Function.Bijective a ↔
      (∃ α : ℝ, SatisfiesInfSup a α) ∧ ∀ v : V, (∀ u : U, a u v = 0) → v = 0 := by
  constructor
  · intro hbij
    have : CompleteSpace V := NormedSpace.IsReflexive.completeSpace (𝕜 := ℝ)
    let e : U ≃L[ℝ] StrongDual ℝ V :=
      ContinuousLinearEquiv.ofBijective a
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    refine ⟨⟨(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun u ↦ ?_⟩, ?_⟩
    · have hpos : 0 < ‖e.symm.toContinuousLinearMap‖ + 1 := by positivity
      have h1 : ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖a u‖ := by
        simpa [e] using e.symm.toContinuousLinearMap.le_opNorm (a u)
      have h2 : ‖u‖ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖a u‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      rw [inv_mul_le_iff₀ hpos]
      linarith
    · intro v hv
      have hzero : ∀ ℓ : StrongDual ℝ V, ℓ v = 0 := by
        intro ℓ
        obtain ⟨u, rfl⟩ := hbij.2 ℓ
        exact hv u
      by_contra hv_ne
      obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv_ne)
      rw [hzero ℓ] at hℓ
      exact hv_ne (norm_eq_zero.mp (by simpa using hℓ.symm))
  · rintro ⟨⟨α, ha⟩, hnd⟩
    exact ⟨ha.injective, ha.surjective_of_nondegenerate hnd⟩

/-- Quantitative load perturbation stability of the BNB solution operator. -/
theorem bnbSolutionOperator_stability {a : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (ha : SatisfiesInfSup a α) (hnd : ∀ v : V, (∀ u : U, a u v = 0) → v = 0)
    (ℓ r : StrongDual ℝ V) :
    ‖bnbSolutionOperator ha hnd ℓ - bnbSolutionOperator ha hnd r‖ ≤ ‖ℓ - r‖ / α := by
  rw [← map_sub]
  exact bnbSolutionOperator_norm_le ha hnd _

end BanachNecasBabuska

section BabuskaCea

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restriction of a bounded bilinear form `a : U →L[ℝ] V →L[ℝ] ℝ` to trial/test subspaces
`Uh ≤ U` and `Vh ≤ V`. -/
def restrictedBilin (a : U →L[ℝ] V →L[ℝ] ℝ) (Uh : Submodule ℝ U) (Vh : Submodule ℝ V) :
    Uh →L[ℝ] Vh →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Vh V ℝ).flip Vh.subtypeL).comp (a.comp Uh.subtypeL)

@[simp]
theorem restrictedBilin_apply (a : U →L[ℝ] V →L[ℝ] ℝ) (Uh : Submodule ℝ U) (Vh : Submodule ℝ V)
    (u : Uh) (v : Vh) : restrictedBilin a Uh Vh u v = a u v := rfl

/-- **Babuška–Céa quasi-optimality for Petrov–Galerkin discretizations** ([babuska1971]).
If `u` solves `a u v = ℓ v` on `V`, `u_h ∈ Uh` solves `a u_h v_h = ℓ v_h` on `Vh`, and the
restricted form satisfies the discrete inf-sup condition with constant `α_h > 0`, then
`‖u - u_h‖ ≤ (1 + ‖a‖ / α_h) * ‖u - w_h‖` for every `w_h ∈ Uh`. -/
@[main_result, cite babuska1971 "Theorem 2.2, Quasi-optimality of Petrov–Galerkin error"]
theorem babuska_cea_error_le {a : U →L[ℝ] V →L[ℝ] ℝ} {Uh : Submodule ℝ U} {Vh : Submodule ℝ V}
    {αh : ℝ} (hah : SatisfiesInfSup (restrictedBilin a Uh Vh) αh)
    {ℓ : StrongDual ℝ V} {u : U} {uh : Uh}
    (hu : ∀ v : V, a u v = ℓ v) (huh : ∀ vh : Vh, a uh vh = ℓ vh) (wh : Uh) :
    ‖u - (uh : U)‖ ≤ (1 + ‖a‖ / αh) * ‖u - (wh : U)‖ := by
  have horth : ∀ vh : Vh, a ((uh : U) - (wh : U)) vh = a (u - (wh : U)) vh := by
    intro vh
    rw [map_sub, map_sub, sub_apply, sub_apply, huh vh, hu vh]
  have hnorm_res : ‖restrictedBilin a Uh Vh (uh - wh)‖ ≤ ‖a‖ * ‖u - (wh : U)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun vh ↦ ?_
    change |a ((uh : U) - (wh : U)) vh| ≤ ‖a‖ * ‖u - (wh : U)‖ * ‖vh‖
    rw [horth vh]
    exact a.le_opNorm₂ (u - (wh : U)) (vh : V)
  have hdiff : ‖(uh : U) - (wh : U)‖ ≤ (‖a‖ / αh) * ‖u - (wh : U)‖ := by
    have h1 : αh * ‖uh - wh‖ ≤ ‖restrictedBilin a Uh Vh (uh - wh)‖ := hah.2 (uh - wh)
    change ‖uh - wh‖ ≤ (‖a‖ / αh) * ‖u - (wh : U)‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hah.1]
    linarith
  calc ‖u - (uh : U)‖
      = ‖(u - (wh : U)) - ((uh : U) - (wh : U))‖ := by abel_nf
    _ ≤ ‖u - (wh : U)‖ + ‖(uh : U) - (wh : U)‖ := norm_sub_le _ _
    _ ≤ ‖u - (wh : U)‖ + (‖a‖ / αh) * ‖u - (wh : U)‖ := by linarith
    _ = (1 + ‖a‖ / αh) * ‖u - (wh : U)‖ := by ring

end BabuskaCea

section HilbertBrezzi

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- The Riesz operator `B : V →L[ℝ] Q` representing `b : V →L[ℝ] Q →L[ℝ] ℝ` via
`⟪B v, q⟫_ℝ = b v q`. -/
def rieszOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) : V →L[ℝ] Q :=
  (toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b

omit [CompleteSpace V] in
theorem inner_rieszOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) (q : Q) :
    inner ℝ (rieszOperator b v) q = b v q := by
  simp [rieszOperator, toDual_symm_apply]

theorem inner_adjoint_rieszOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) (q : Q) (v : V) :
    inner ℝ ((rieszOperator b).adjoint q) v = b v q := by
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, inner_rieszOperator]

theorem norm_adjoint_rieszOperator_eq (b : V →L[ℝ] Q →L[ℝ] ℝ) (q : Q) :
    ‖(rieszOperator b).adjoint q‖ = ‖b.flip q‖ := by
  have heq : b.flip q = toDual ℝ V ((rieszOperator b).adjoint q) := by
    ext v
    change b v q = inner ℝ ((rieszOperator b).adjoint q) v
    exact (inner_adjoint_rieszOperator b q v).symm
  rw [heq, LinearIsometryEquiv.norm_map]

/-- The kernel of `b : V →L[ℝ] Q →L[ℝ] ℝ` as a submodule of `V`, which equals
`ker (rieszOperator b)`. -/
def bilinKer (b : V →L[ℝ] Q →L[ℝ] ℝ) : Submodule ℝ V :=
  LinearMap.ker b.toLinearMap

omit [CompleteSpace V] [CompleteSpace Q] in
theorem mem_bilinKer_iff (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) :
    v ∈ bilinKer b ↔ ∀ q : Q, b v q = 0 := by
  change b v = 0 ↔ ∀ q, b v q = 0
  exact ⟨fun h q ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext h⟩

omit [CompleteSpace V] [CompleteSpace Q] in
theorem isClosed_bilinKer (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    IsClosed (bilinKer b : Set V) :=
  b.isClosed_ker

/-- **Hilbert closed-range identity**: if `b.flip` satisfies the inf-sup condition with constant
`β > 0`, then `range (rieszOperator b).adjoint = (bilinKer b)ᗮ`. -/
theorem range_adjoint_rieszOperator_eq_orthogonal (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : SatisfiesInfSup b.flip β) :
    LinearMap.range (rieszOperator b).adjoint.toLinearMap = (bilinKer b)ᗮ := by
  let Bh := rieszOperator b
  have hlow : ∀ q : Q, β * ‖q‖ ≤ ‖Bh.adjoint q‖ := fun q ↦ by
    rw [norm_adjoint_rieszOperator_eq]
    exact hb.2 q
  have hclosed : IsClosed (Set.range Bh.adjoint) := by
    rw [← isSeqClosed_iff_isClosed]
    intro y y₀ hy hlim
    choose q hq using hy
    have hcauchy : CauchySeq q := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (β * ε) (mul_pos hb.1 hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 : β * ‖q m - q n‖ ≤ ‖Bh.adjoint (q m - q n)‖ := hlow (q m - q n)
      rw [map_sub, hq m, hq n] at h1
      have h2 : ‖y m - y n‖ < β * ε := by simpa [dist_eq_norm] using hN m hm n hn
      nlinarith [hb.1]
    obtain ⟨q₀, hq₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨q₀, ?_⟩
    have hlim' : Filter.Tendsto (fun n ↦ Bh.adjoint (q n)) Filter.atTop (nhds (Bh.adjoint q₀)) :=
      (Bh.adjoint.continuous.tendsto q₀).comp hq₀
    simp_rw [hq] at hlim'
    exact tendsto_nhds_unique hlim' hlim
  have horth_eq : (LinearMap.range Bh.adjoint.toLinearMap)ᗮ = bilinKer b := by
    ext v
    rw [Submodule.mem_orthogonal, mem_bilinKer_iff]
    constructor
    · intro hv q
      rw [← inner_adjoint_rieszOperator b q v]
      exact hv (Bh.adjoint q) ⟨q, rfl⟩
    · rintro hv _ ⟨q, rfl⟩
      change inner ℝ (Bh.adjoint q) v = 0
      rw [inner_adjoint_rieszOperator]
      exact hv q
  have : CompleteSpace (LinearMap.range Bh.adjoint.toLinearMap) := hclosed.completeSpace_coe
  rw [← horth_eq, Submodule.orthogonal_orthogonal]

/-- **Right-inverse lifting lemma** ([brezzi1974], [ern2004]): under `SatisfiesInfSup b.flip β`,
every `g : StrongDual ℝ Q` admits a lifting `v₀ ∈ (bilinKer b)ᗮ` with `∀ q, b v₀ q = g q` and
`‖v₀‖ ≤ ‖g‖ / β`.

The proof applies `Variational.solutionOperator` to the coercive Gram form
`(q₁, q₂) ↦ ⟪B* q₁, B* q₂⟫_ℝ` (coercive with constant `β²`). -/
theorem exists_lifting_of_infSup (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : SatisfiesInfSup b.flip β) (g : StrongDual ℝ Q) :
    ∃ v₀ : V, v₀ ∈ (bilinKer b)ᗮ ∧ (∀ q : Q, b v₀ q = g q) ∧ ‖v₀‖ ≤ ‖g‖ / β := by
  let Bh := rieszOperator b
  let gram : Q →L[ℝ] Q →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ Q V ℝ).flip Bh.adjoint).comp
      ((innerSL ℝ).comp Bh.adjoint)
  have hgram_apply : ∀ q₁ q₂ : Q, gram q₁ q₂ = inner ℝ (Bh.adjoint q₁) (Bh.adjoint q₂) :=
    fun _ _ ↦ rfl
  have hcoercive : ∀ q : Q, β ^ 2 * ‖q‖ * ‖q‖ ≤ gram q q := by
    intro q
    rw [hgram_apply, real_inner_self_eq_norm_sq]
    have hlow : β * ‖q‖ ≤ ‖Bh.adjoint q‖ := by
      rw [norm_adjoint_rieszOperator_eq]
      exact hb.2 q
    have hsq : (β * ‖q‖) ^ 2 ≤ ‖Bh.adjoint q‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb.1.le (norm_nonneg q)) hlow 2
    nlinarith [hsq]
  have hgram_co : IsCoercive gram := ⟨β ^ 2, sq_pos_of_pos hb.1, hcoercive⟩
  let q₀ : Q := solutionOperator gram hgram_co g
  let v₀ : V := Bh.adjoint q₀
  have hspec : ∀ q : Q, b v₀ q = g q := by
    intro q
    rw [← inner_adjoint_rieszOperator b q v₀, real_inner_comm]
    exact solutionOperator_spec gram hgram_co g q
  have hv₀_mem : v₀ ∈ (bilinKer b)ᗮ := by
    rw [← range_adjoint_rieszOperator_eq_orthogonal b hb]
    exact ⟨q₀, rfl⟩
  have hnorm : ‖v₀‖ ≤ ‖g‖ / β := by
    have hsq : ‖v₀‖ ^ 2 = g q₀ := by
      rw [← real_inner_self_eq_norm_sq, ← hgram_apply]
      exact solutionOperator_spec gram hgram_co g q₀
    have hlow : β * ‖q₀‖ ≤ ‖v₀‖ := by
      rw [norm_adjoint_rieszOperator_eq]
      exact hb.2 q₀
    have hbound : ‖v₀‖ ^ 2 ≤ ‖g‖ * ‖q₀‖ := by
      rw [hsq]
      exact (le_abs_self _).trans (g.le_opNorm q₀)
    rw [le_div_iff₀ hb.1]
    by_cases hv : v₀ = 0
    · simp [hv]
    · have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv
      nlinarith only [hbound, hlow, hpos, norm_nonneg g, hb.1]
  exact ⟨v₀, hv₀_mem, hspec, hnorm⟩

/-- **Brezzi's saddle-point theorem** ([brezzi1974], [boffi2013], [ern2004]).
Let `V, Q` be complete real Hilbert spaces, `a : V →L[ℝ] V →L[ℝ] ℝ`, `b : V →L[ℝ] Q →L[ℝ] ℝ`,
and `K := bilinKer b`. Assume:
1. `a` restricted to `K` satisfies the BNB conditions with constant `α > 0`;
2. `b.flip` satisfies the inf-sup condition with constant `β > 0`.

Then for every `(f, g) : StrongDual ℝ V × StrongDual ℝ Q` there exists a unique pair
`(u, p) : V × Q` solving
`∀ v : V, a u v + b v p = f v` and `∀ q : Q, b u q = g q`,
with the sharp Brezzi stability bounds:
`‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖` and
`‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖`. -/
@[main_result, cite brezzi1974
  "Theorem 1.1, Existence, uniqueness and stability of saddle-point problems"]
theorem brezzi_saddle_point (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ}
    (ha : SatisfiesInfSup (restrictedForm a (bilinKer b)) α)
    (ha_nd : ∀ v : bilinKer b, (∀ u : bilinKer b, a u v = 0) → v = 0)
    (hb : SatisfiesInfSup b.flip β)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q,
      (∀ v : V, a up.1 v + b v up.2 = f v) ∧
      (∀ q : Q, b up.1 q = g q) ∧
      ‖up.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  let K := bilinKer b
  have : CompleteSpace K := (isClosed_bilinKer b).completeSpace_coe
  -- Step 1: lift `g` to `ug ∈ Kᗮ` with `b ug q = g q` and `‖ug‖ ≤ ‖g‖ / β`.
  obtain ⟨ug, _, hug_eq, hug_norm⟩ := exists_lifting_of_infSup b hb g
  -- Step 2: solve the kernel problem for `u0 ∈ K` with `a u0 v = f v - a ug v` on `K`.
  let fk : StrongDual ℝ K := (f - a ug).comp K.subtypeL
  let u0 : K := bnbSolutionOperator ha ha_nd fk
  let u : V := (u0 : V) + ug
  have hu_eq : ∀ q : Q, b u q = g q := by
    intro q
    rw [map_add, add_apply, (mem_bilinKer_iff b u0).mp u0.2 q, zero_add,
      hug_eq q]
  have hfk_norm : ‖fk‖ ≤ ‖f‖ + ‖a‖ * ‖ug‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change |f v - a ug v| ≤ (‖f‖ + ‖a‖ * ‖ug‖) * ‖v‖
    calc |f v - a ug v|
        ≤ |f v| + |a ug v| := abs_sub _ _
      _ ≤ ‖f‖ * ‖v‖ + ‖a‖ * ‖ug‖ * ‖v‖ := add_le_add (f.le_opNorm v) (a.le_opNorm₂ ug v)
      _ = (‖f‖ + ‖a‖ * ‖ug‖) * ‖v‖ := by ring
  have hu0_norm : ‖(u0 : V)‖ ≤ (‖f‖ + ‖a‖ * ‖ug‖) / α := by
    calc ‖(u0 : V)‖ = ‖u0‖ := rfl
      _ ≤ ‖fk‖ / α := bnbSolutionOperator_norm_le ha ha_nd fk
      _ ≤ (‖f‖ + ‖a‖ * ‖ug‖) / α := div_le_div_of_nonneg_right hfk_norm ha.1.le
  have hu_norm : ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hα_pos : 0 < α := ha.1
    have hβ_pos : 0 < β := hb.1
    calc ‖u‖ ≤ ‖(u0 : V)‖ + ‖ug‖ := norm_add_le _ _
      _ ≤ (‖f‖ + ‖a‖ * ‖ug‖) / α + ‖ug‖ := by linarith
      _ = (1 / α) * ‖f‖ + (1 + ‖a‖ / α) * ‖ug‖ := by field_simp [hα_pos.ne']; ring
      _ ≤ (1 / α) * ‖f‖ + (1 + ‖a‖ / α) * (‖g‖ / β) := by
          gcongr
      _ = (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by ring
  -- Step 3: recover the multiplier `p : Q` from the residual `r = f - a u ∈ Kᗮ = range B*`.
  let r : StrongDual ℝ V := f - a u
  have hr_ker : ∀ v : V, v ∈ K → r v = 0 := by
    intro v hv
    have h1 := bnbSolutionOperator_spec ha ha_nd fk ⟨v, hv⟩
    change a u0 v = f v - a ug v at h1
    change f v - a ((u0 : V) + ug) v = 0
    rw [map_add, add_apply, h1]
    ring
  let z : V := (toDual ℝ V).symm r
  have hz_mem : z ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    change inner ℝ z v = 0
    simp only [z, toDual_symm_apply]
    exact hr_ker v hv
  rw [← range_adjoint_rieszOperator_eq_orthogonal b hb] at hz_mem
  obtain ⟨p, hp⟩ := hz_mem
  have hp' : (rieszOperator b).adjoint p = z := hp
  have hup_eq1 : ∀ v : V, a u v + b v p = f v := by
    intro v
    have h1 : b v p = r v := by
      rw [← inner_adjoint_rieszOperator b p v, hp']
      simp [z, toDual_symm_apply]
    rw [h1]
    change a u v + (f v - a u v) = f v
    ring
  have hr_norm : ‖r‖ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change |f v - a u v| ≤ (‖f‖ + ‖a‖ * ‖u‖) * ‖v‖
    calc |f v - a u v|
        ≤ |f v| + |a u v| := abs_sub _ _
      _ ≤ ‖f‖ * ‖v‖ + ‖a‖ * ‖u‖ * ‖v‖ := add_le_add (f.le_opNorm v) (a.le_opNorm₂ u v)
      _ = (‖f‖ + ‖a‖ * ‖u‖) * ‖v‖ := by ring
  have hp_norm :
      ‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hα_pos : 0 < α := ha.1
    have hβ_pos : 0 < β := hb.1
    have hlow : β * ‖p‖ ≤ ‖r‖ := by
      have h1 : β * ‖p‖ ≤ ‖b.flip p‖ := hb.2 p
      rw [← norm_adjoint_rieszOperator_eq b p, hp'] at h1
      simpa [z] using h1
    have hstep : ‖p‖ ≤ (1 / β) * (‖f‖ + ‖a‖ * ‖u‖) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hβ_pos]
      linarith
    calc ‖p‖ ≤ (1 / β) * (‖f‖ + ‖a‖ * ‖u‖) := hstep
      _ ≤ (1 / β) * (‖f‖ + ‖a‖ * ((1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖)) := by
          gcongr
      _ = (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
          field_simp [hα_pos.ne', hβ_pos.ne']; ring
  refine ⟨(u, p), ⟨hup_eq1, hu_eq, hu_norm, hp_norm⟩, ?_⟩
  rintro ⟨u', p'⟩ ⟨h1', h2', _, _⟩
  have hdu_ker : u' - u ∈ K := by
    rw [mem_bilinKer_iff]
    intro q
    rw [map_sub, sub_apply, h2' q, hu_eq q, sub_self]
  have hdu_zero_form : ∀ v : K, a (u' - u) v = 0 := by
    intro v
    have hbv : b (v : V) (p' - p) = 0 := (mem_bilinKer_iff b v).mp v.2 (p' - p)
    have hsub : a (u' - u) v + b v (p' - p) = 0 := by
      rw [map_sub, map_sub, sub_apply]
      linarith [h1' v, hup_eq1 v]
    linarith
  have hdu_zero : (⟨u' - u, hdu_ker⟩ : K) = 0 := by
    apply ha.injective
    ext v
    simpa [restrictedForm_apply] using hdu_zero_form v
  have hu'_eq : u' = u := sub_eq_zero.mp (congrArg Subtype.val hdu_zero)
  have hdp_zero_form : ∀ v : V, b.flip (p' - p) v = 0 := by
    intro v
    change b v (p' - p) = 0
    rw [map_sub]
    have h := h1' v
    rw [hu'_eq] at h
    linarith [hup_eq1 v]
  have hp'_eq : p' = p := by
    apply sub_eq_zero.mp
    apply hb.injective
    ext v
    simpa using hdp_zero_form v
  exact Prod.ext hu'_eq hp'_eq

/-- **Brezzi's saddle-point theorem (coercive-on-kernel specialization)** ([brezzi1974]).
Direct corollary reusing `isCoercive_restrictedForm` and `satisfiesInfSup_of_coercive`. -/
@[main_result, cite brezzi1974
  "Corollary 1.1, Saddle-point well-posedness with coercive kernel form"]
theorem brezzi_saddle_point_of_coercive (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α)
    (hco : ∀ v : V, v ∈ bilinKer b → α * ‖v‖ * ‖v‖ ≤ a v v)
    (hb : SatisfiesInfSup b.flip β)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q,
      (∀ v : V, a up.1 v + b v up.2 = f v) ∧
      (∀ q : Q, b up.1 q = g q) ∧
      ‖up.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  have hcoK : ∀ v : bilinKer b, α * ‖v‖ * ‖v‖ ≤ restrictedForm a (bilinKer b) v v :=
    fun v ↦ hco v v.2
  have ha : SatisfiesInfSup (restrictedForm a (bilinKer b)) α :=
    satisfiesInfSup_of_coercive hα hcoK
  have ha_nd : ∀ v : bilinKer b, (∀ u : bilinKer b, a u v = 0) → v = 0 := by
    intro v hv
    have hle : α * ‖v‖ * ‖v‖ ≤ 0 := (hcoK v).trans (by rw [restrictedForm_apply, hv v])
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hmul : 0 < α * ‖v‖ * ‖v‖ := by positivity
    linarith
  exact brezzi_saddle_point a b ha ha_nd hb f g

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Mixed Galerkin quasi-optimality (Brezzi–Céa estimate)** ([brezzi1974], [boffi2013]).
For complete discrete subspaces `Vh ≤ V`, `Qh ≤ Q` with discrete kernel
`Kh := bilinKer (restrictedBilin b Vh Qh)`, discrete kernel inf-sup constant `α_h > 0`, and
discrete LBB inf-sup constant `β_h > 0`, the discrete mixed solution `(u_h, p_h)` satisfies the
coupled best-approximation bounds for every `(v_h, q_h) ∈ Vh × Qh`. -/
@[main_result, cite boffi2013 "Theorem 5.2.1, Mixed finite element quasi-optimality"]
theorem brezzi_galerkin_error_le (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {Vh : Submodule ℝ V} {Qh : Submodule ℝ Q} [CompleteSpace Vh] [CompleteSpace Qh]
    {αh βh : ℝ}
    (hah : SatisfiesInfSup (restrictedForm (restrictedBilin a Vh Vh)
      (bilinKer (restrictedBilin b Vh Qh))) αh)
    (hbh : SatisfiesInfSup (restrictedBilin b Vh Qh).flip βh)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q}
    {u : V} {p : Q} {uh : Vh} {ph : Qh}
    (hu1 : ∀ v : V, a u v + b v p = f v)
    (hu2 : ∀ q : Q, b u q = g q)
    (huh1 : ∀ vh : Vh, a uh vh + b vh ph = f vh)
    (huh2 : ∀ qh : Qh, b uh qh = g qh)
    (vh : Vh) (qh : Qh) :
    ‖u - (uh : V)‖ ≤
      (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ ∧
    ‖p - (ph : Q)‖ ≤
      (1 + ‖b‖ / βh) * ‖p - (qh : Q)‖ + (‖a‖ / βh) * ‖u - (uh : V)‖ := by
  let bh := restrictedBilin b Vh Qh
  let Kh := bilinKer bh
  -- Error equations on `Vh` and `Qh`.
  have herr1 : ∀ w : Vh, a (u - (uh : V)) w + b w (p - (ph : Q)) = 0 := by
    intro w
    have h1 := hu1 w
    have h2 := huh1 w
    rw [map_sub, sub_apply, map_sub]
    linarith
  have herr2 : ∀ q : Qh, b (u - (uh : V)) q = 0 := by
    intro q
    rw [map_sub, sub_apply, hu2 q, huh2 q, sub_self]
  -- Discrete multiplier error bound via `hbh`.
  have hp_err : ‖p - (ph : Q)‖ ≤
      (1 + ‖b‖ / βh) * ‖p - (qh : Q)‖ + (‖a‖ / βh) * ‖u - (uh : V)‖ := by
    have hres_norm : ‖bh.flip (qh - ph)‖ ≤ ‖a‖ * ‖u - (uh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change |b w ((qh : Q) - (ph : Q))| ≤ _
      have heq : b w ((qh : Q) - (ph : Q)) = b w ((qh : Q) - p) - a (u - (uh : V)) w := by
        have h := herr1 w
        simp only [map_sub, sub_apply] at h ⊢
        linarith
      rw [heq]
      calc |b w ((qh : Q) - p) - a (u - (uh : V)) w|
          ≤ |b w ((qh : Q) - p)| + |a (u - (uh : V)) w| := abs_sub _ _
        _ ≤ ‖b‖ * ‖w‖ * ‖(qh : Q) - p‖ + ‖a‖ * ‖u - (uh : V)‖ * ‖w‖ :=
            add_le_add (b.le_opNorm₂ w _) (a.le_opNorm₂ _ w)
        _ = (‖a‖ * ‖u - (uh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖) * ‖w‖ := by
            rw [norm_sub_rev (qh : Q) p]; ring
    have hq_err : ‖(qh : Q) - (ph : Q)‖ ≤
        (‖a‖ / βh) * ‖u - (uh : V)‖ + (‖b‖ / βh) * ‖p - (qh : Q)‖ := by
      have h1 : βh * ‖qh - ph‖ ≤ ‖bh.flip (qh - ph)‖ := hbh.2 (qh - ph)
      change ‖qh - ph‖ ≤ _
      rw [show (‖a‖ / βh) * ‖u - (uh : V)‖ + (‖b‖ / βh) * ‖p - (qh : Q)‖ =
        (‖a‖ * ‖u - (uh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖) / βh by ring, le_div_iff₀ hbh.1]
      linarith
    calc ‖p - (ph : Q)‖
        = ‖(p - (qh : Q)) + ((qh : Q) - (ph : Q))‖ := by abel_nf
      _ ≤ ‖p - (qh : Q)‖ + ‖(qh : Q) - (ph : Q)‖ := norm_add_le _ _
      _ ≤ ‖p - (qh : Q)‖ + ((‖a‖ / βh) * ‖u - (uh : V)‖ + (‖b‖ / βh) * ‖p - (qh : Q)‖) := by
          linarith
      _ = (1 + ‖b‖ / βh) * ‖p - (qh : Q)‖ + (‖a‖ / βh) * ‖u - (uh : V)‖ := by ring
  -- Construct `wh = vh + zh` with `bh (uh - wh) = 0` via the discrete lifting lemma.
  let glift : StrongDual ℝ Qh := (bh (uh - vh))
  obtain ⟨zh, _, hzh_eq, hzh_norm⟩ := exists_lifting_of_infSup bh hbh glift
  let wh : Vh := vh + zh
  have hdiff_ker : uh - wh ∈ Kh := by
    rw [mem_bilinKer_iff]
    intro q
    change b ((uh : V) - ((vh : V) + (zh : V))) q = 0
    have hz := hzh_eq q
    change b (zh : V) q = b ((uh : V) - (vh : V)) q at hz
    rw [show (uh : V) - ((vh : V) + (zh : V)) = ((uh : V) - (vh : V)) - (zh : V) by abel,
      map_sub, sub_apply, hz, sub_self]
  have hzh_le : ‖(zh : V)‖ ≤ (‖b‖ / βh) * ‖u - (vh : V)‖ := by
    have hg_norm : ‖glift‖ ≤ ‖b‖ * ‖u - (vh : V)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
      change |b ((uh : V) - (vh : V)) q| ≤ _
      have heq : b ((uh : V) - (vh : V)) q = b (u - (vh : V)) q := by
        have h := herr2 q
        simp only [map_sub, sub_apply] at h ⊢
        linarith
      rw [heq]
      exact b.le_opNorm₂ (u - (vh : V)) (q : Q)
    calc ‖(zh : V)‖ = ‖zh‖ := rfl
      _ ≤ ‖glift‖ / βh := hzh_norm
      _ ≤ (‖b‖ * ‖u - (vh : V)‖) / βh := div_le_div_of_nonneg_right hg_norm hbh.1.le
      _ = (‖b‖ / βh) * ‖u - (vh : V)‖ := by ring
  have hu_wh_le : ‖u - (wh : V)‖ ≤ (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ := by
    calc ‖u - (wh : V)‖
        = ‖(u - (vh : V)) - (zh : V)‖ := by change ‖u - ((vh : V) + (zh : V))‖ = _; abel_nf
      _ ≤ ‖u - (vh : V)‖ + ‖(zh : V)‖ := norm_sub_le _ _
      _ ≤ ‖u - (vh : V)‖ + (‖b‖ / βh) * ‖u - (vh : V)‖ := by linarith
      _ = (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ := by ring
  -- Bound `‖uh - wh‖` via discrete kernel inf-sup `hah`.
  have huh_wh_le : ‖(uh : V) - (wh : V)‖ ≤
      (‖a‖ / αh) * ‖u - (wh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ := by
    have hres_le : ‖restrictedForm (restrictedBilin a Vh Vh) Kh ⟨uh - wh, hdiff_ker⟩‖ ≤
        ‖a‖ * ‖u - (wh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change |a ((uh : V) - (wh : V)) (w : Vh)| ≤ _
      have hw_ker : ∀ q : Qh, b (w : Vh) q = 0 := (mem_bilinKer_iff bh w.1).mp w.2
      have heq : a ((uh : V) - (wh : V)) (w : Vh) =
          a (u - (wh : V)) (w : Vh) + b (w : Vh) (p - (qh : Q)) := by
        have h1 := herr1 w.1
        have h2 : b (w : Vh) ((qh : Q) - (ph : Q)) = 0 := hw_ker (qh - ph)
        simp only [map_sub, sub_apply] at h1 h2 ⊢
        linarith
      rw [heq]
      calc |a (u - (wh : V)) (w : Vh) + b (w : Vh) (p - (qh : Q))|
          ≤ |a (u - (wh : V)) (w : Vh)| + |b (w : Vh) (p - (qh : Q))| := abs_add_le _ _
        _ ≤ ‖a‖ * ‖u - (wh : V)‖ * ‖w‖ + ‖b‖ * ‖w‖ * ‖p - (qh : Q)‖ :=
            add_le_add (a.le_opNorm₂ _ _) (b.le_opNorm₂ _ _)
        _ = (‖a‖ * ‖u - (wh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖) * ‖w‖ := by ring
    have h1 := hah.2 ⟨uh - wh, hdiff_ker⟩
    change αh * ‖(uh : V) - (wh : V)‖ ≤ _ at h1
    have h2 : αh * ‖(uh : V) - (wh : V)‖ ≤ ‖a‖ * ‖u - (wh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖ :=
      h1.trans hres_le
    rw [show (‖a‖ / αh) * ‖u - (wh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ =
      (‖a‖ * ‖u - (wh : V)‖ + ‖b‖ * ‖p - (qh : Q)‖) / αh by ring, le_div_iff₀ hah.1]
    linarith
  have hu_err : ‖u - (uh : V)‖ ≤
      (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ := by
    have hα_pos : 0 < αh := hah.1
    calc ‖u - (uh : V)‖
        = ‖(u - (wh : V)) - ((uh : V) - (wh : V))‖ := by abel_nf
      _ ≤ ‖u - (wh : V)‖ + ‖(uh : V) - (wh : V)‖ := norm_sub_le _ _
      _ ≤ ‖u - (wh : V)‖ + ((‖a‖ / αh) * ‖u - (wh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖) := by
          linarith
      _ = (1 + ‖a‖ / αh) * ‖u - (wh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ := by ring
      _ ≤ (1 + ‖a‖ / αh) * ((1 + ‖b‖ / βh) * ‖u - (vh : V)‖) + (‖b‖ / αh) * ‖p - (qh : Q)‖ := by
          have hnn : 0 ≤ 1 + ‖a‖ / αh := by positivity
          exact add_le_add_left (mul_le_mul_of_nonneg_left hu_wh_le hnn) _
      _ = (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - (vh : V)‖ + (‖b‖ / αh) * ‖p - (qh : Q)‖ := by
          ring
  exact ⟨hu_err, hp_err⟩

end HilbertBrezzi

end OptimizationDynamics.PDE.Elliptic
