/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Conditional kernels: frozen predictable variables and fresh coordinates

## Main results

* `ProbabilityTheory.ae_eq_const_condExpKernel`: an `m`-measurable variable is almost surely
  constant under the conditional kernel `condExpKernel μ m ω'`, equal to its value at `ω'`.
* `ProbabilityTheory.map_eq_of_ae_condExpKernel_map_eq`: a conditional law that is almost surely
  `ν` is also the marginal law.
* `ProbabilityTheory.condExpKernel_map_eval_infinitePi`: under a product measure
  `Measure.infinitePi P` on `Π n, X n`, the conditional law of a coordinate `j > k` given the
  history `Filtration.piLE k` of the first `k + 1` coordinates is its marginal `P j`.
-/

@[expose] public section

open MeasureTheory Preorder

namespace ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- **Predictable variables are frozen by the conditional kernel.** If `g` is `m`-measurable, then
for `μ.trim hm`-almost every `ω'`, `g` is almost surely equal to the constant `g ω'` under the
conditional kernel `condExpKernel μ m ω'`. -/
theorem ae_eq_const_condExpKernel (hm : m ≤ mΩ) {F : Type*} [MeasurableSpace F]
    [StandardBorelSpace F] {g : Ω → F} (hg : Measurable[m] g) :
    ∀ᵐ ω' ∂μ.trim hm, g =ᵐ[condExpKernel μ m ω'] fun _ ↦ g ω' := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have key : (condExpKernel μ m).map g =ᵐ[μ.trim hm] Kernel.deterministic g hg := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [Measure.compProd_map (hg.mono hm le_rfl), compProd_trim_condExpKernel hm,
      Measure.compProd_deterministic hg]
    have hmeas2 : @Measurable (Ω × Ω) (Ω × F) (m.prod mΩ) (m.prod inferInstance)
        (Prod.map id g) := Measurable.prodMap measurable_id (hg.mono hm le_rfl)
    have hmeas3 : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
      Measurable.prodMk (measurable_id'' hm) measurable_id
    rw [Measure.map_map hmeas2 hmeas3, trim_eq_map hm,
      Measure.map_map (measurable_id'.prodMk hg) (measurable_id'' hm)]
    rfl
  filter_upwards [key] with ω' hω'
  rw [Kernel.map_apply _ (hg.mono hm le_rfl), Kernel.deterministic_apply] at hω'
  change condExpKernel μ m ω' (g ⁻¹' {g ω'}ᶜ) = 0
  rw [← Measure.map_apply (hg.mono hm le_rfl) (measurableSet_singleton _).compl, hω']
  simp

/-- **Marginal of a conditional law.** If the conditional law of `Z` given `m` is almost surely
`ν`, then `ν` is the law of `Z`. -/
theorem map_eq_of_ae_condExpKernel_map_eq {Ω β : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {mβ : MeasurableSpace β}
    (hm : m ≤ mΩ) {Z : Ω → β} (hZ : Measurable Z) {ν : Measure β}
    (h : ∀ᵐ ω' ∂μ.trim hm, (condExpKernel μ m ω').map Z = ν) :
    μ.map Z = ν := by
  have hcomp : μ.map Z = (condExpKernel μ m).map Z ∘ₘ μ.trim hm := by
    conv_lhs => rw [← condExpKernel_comp_trim (μ := μ) hm]
    exact Measure.map_comp _ _ hZ
  rw [hcomp, Measure.comp_congr (η := @Kernel.const Ω β m _ ν) ?_, Measure.const_comp,
    trim_measurableSet_eq hm MeasurableSet.univ, measure_univ, one_smul]
  filter_upwards [h] with ω' hω'
  rw [Kernel.map_apply _ hZ, hω', Kernel.const_apply]

section InfinitePi

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
  (P : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]

omit [∀ n, StandardBorelSpace (X n)] in
/-- The history `frestrictLe k` of the first `k + 1` coordinates is independent of every later
coordinate under a product measure. -/
theorem indepFun_frestrictLe_eval_infinitePi {k j : ℕ} (hkj : k < j) :
    IndepFun (frestrictLe (π := X) k) (fun ω : ∀ n, X n ↦ ω j) (Measure.infinitePi P) := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ∀ n, X n) ↦ ω n) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h := hind.indepFun_finset (Finset.Iic k) {j}
    (by simp [Finset.disjoint_right]; omega) (fun i ↦ measurable_pi_apply i)
  exact h.comp measurable_id (measurable_pi_apply (⟨j, by simp⟩ : ({j} : Finset ℕ)))

/-- **Fresh coordinates are independent of the past.** Under the product measure
`Measure.infinitePi P`, the conditional law of the coordinate `j` given the history
`Filtration.piLE k` of the coordinates `≤ k < j` is the marginal `P j`. -/
theorem condExpKernel_map_eval_infinitePi {k j : ℕ} (hkj : k < j) :
    ∀ᵐ ω' ∂(Measure.infinitePi P).trim (Filtration.piLE.le k),
      (condExpKernel (Measure.infinitePi P) (Filtration.piLE k) ω').map (fun ω ↦ ω j) = P j := by
  set μ := Measure.infinitePi P
  have hmle : (Filtration.piLE (X := X) k : MeasurableSpace (∀ n, X n)) ≤ MeasurableSpace.pi :=
    Filtration.piLE.le k
  have : IsFiniteMeasure (μ.trim hmle) := isFiniteMeasure_trim hmle
  have key : (condExpKernel μ (Filtration.piLE k)).map (fun ω ↦ ω j) =ᵐ[μ.trim hmle]
      @Kernel.const (∀ n, X n) (X j) (Filtration.piLE k) _ (P j) := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [Measure.compProd_map (measurable_pi_apply _), Measure.compProd_const,
      compProd_trim_condExpKernel hmle]
    have hmeas2 : @Measurable ((∀ n, X n) × (∀ n, X n)) ((∀ n, X n) × X j)
        ((Filtration.piLE (X := X) k).prod MeasurableSpace.pi)
        ((Filtration.piLE (X := X) k).prod inferInstance)
        (Prod.map id fun f : ∀ n, X n ↦ f j) :=
      Measurable.prodMap measurable_id (measurable_pi_apply j)
    have hmeas3 : @Measurable (∀ n, X n) ((∀ n, X n) × (∀ n, X n)) MeasurableSpace.pi
        ((Filtration.piLE (X := X) k).prod MeasurableSpace.pi) Function.diag :=
      Measurable.prodMk (measurable_id'' hmle) measurable_id
    rw [Measure.map_map hmeas2 hmeas3]
    refine (@Measure.prod_eq _ _ (Filtration.piLE (X := X) k) _ (μ.trim hmle) inferInstance (P j)
      _ _ fun S T hS hT ↦ ?_).symm
    have hpre : (Prod.map (id : (∀ n, X n) → (∀ n, X n)) fun f : ∀ n, X n ↦ f j) ∘
        Function.diag ⁻¹' (S ×ˢ T) = S ∩ (fun ω : ∀ n, X n ↦ ω j) ⁻¹' T := by
      ext ω; simp [Set.mem_prod]
    rw [Measure.map_apply (hmeas2.comp hmeas3) (hS.prod hT), hpre,
      trim_measurableSet_eq hmle hS]
    rw [Filtration.piLE_eq_comap_frestrictLe] at hS
    obtain ⟨S₀, hS₀, rfl⟩ := hS
    rw [(indepFun_frestrictLe_eval_infinitePi P hkj).measure_inter_preimage_eq_mul S₀ T hS₀ hT]
    congr 1
    rw [← Measure.infinitePi_map_eval P j, Measure.map_apply (measurable_pi_apply j) hT]
  filter_upwards [key] with ω' hω'
  rwa [Kernel.map_apply _ (measurable_pi_apply j), Kernel.const_apply] at hω'

end InfinitePi

end ProbabilityTheory
