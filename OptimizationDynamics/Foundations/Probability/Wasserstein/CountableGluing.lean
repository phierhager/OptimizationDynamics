/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory
import OptimizationDynamics.Meta.Provenance

/-!
# Actual countable gluing of adjacent probability couplings

Original time-dependent laws and adjacent couplings on a fixed standard Borel
space construct one probability on the full countable path space. Native
disintegration gives the transition kernels; the existing Ionescu–Tulcea
construction and actual prefix marginals give every prescribed pair marginal.
No path law, transition kernel, topology or moment bound is supplied.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Function Finset Preorder
namespace ProbabilityTheory

private lemma map_compProd_comap {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel B C) [IsMarkovKernel K]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (fun p ↦ (f p.1, p.2)) = (μ.map f) ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

private def historyKernel (π : ℕ → ProbabilityMeasure (X × X)) (n : ℕ) :
    Kernel (Finset.Iic n → X) X :=
  (π n : Measure (X × X)).condKernel.comap
    (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

private instance historyKernel_markov (π : ℕ → ProbabilityMeasure (X × X)) (n : ℕ) :
    IsMarkovKernel (historyKernel π n) := by
  unfold historyKernel
  infer_instance

private def joint (μ₀ : ProbabilityMeasure X) (π : ℕ → ProbabilityMeasure (X × X)) :
    Measure (ℕ → X) := Kernel.trajMeasure (μ₀ : Measure X) (historyKernel π)

private instance joint_probability (μ₀ : ProbabilityMeasure X)
    (π : ℕ → ProbabilityMeasure (X × X)) : IsProbabilityMeasure (joint μ₀ π) := by
  unfold joint
  infer_instance

private lemma joint_pair (μ₀ : ProbabilityMeasure X) (π : ℕ → ProbabilityMeasure (X × X))
    (n : ℕ) :
    (joint μ₀ π).map (fun ω ↦ (ω n, ω (n + 1))) =
      ((joint μ₀ π).map (fun ω ↦ ω n)) ⊗ₘ (π n : Measure (X × X)).condKernel := by
  let last : (Finset.Iic n → X) → X := fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hl : Measurable last := measurable_pi_apply _
  have hn := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ X) (μ₀ := (μ₀ : Measure X)) (κ := historyKernel π) (a := n)
  change (joint μ₀ π).map (frestrictLe n) ⊗ₘ historyKernel π n =
    (joint μ₀ π).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) at hn
  calc
    _ = ((joint μ₀ π).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map
        (fun p ↦ (last p.1, p.2)) :=
      (Measure.map_map (hl.comp measurable_fst |>.prodMk measurable_snd) (by fun_prop)).symm
    _ = (((joint μ₀ π).map (frestrictLe n)) ⊗ₘ historyKernel π n).map
        (fun p ↦ (last p.1, p.2)) := by rw [← hn]
    _ = (((joint μ₀ π).map (frestrictLe n)).map last) ⊗ₘ
        (π n : Measure (X × X)).condKernel := map_compProd_comap _ _ last hl
    _ = _ := by rw [Measure.map_map hl (measurable_frestrictLe n)]; rfl

omit [Nonempty X] in
/-- All original adjacent couplings are retained in a single native probability law. -/
theorem exists_probability_chain_coupling (μ : ℕ → ProbabilityMeasure X)
    (π : ℕ → ProbabilityMeasure (X × X))
    (hπ : ∀ n, IsCoupling (π n : Measure (X × X)) (μ n : Measure X) (μ (n + 1) : Measure X)) :
    ∃ Γ : ProbabilityMeasure (ℕ → X),
      (∀ n, (Γ : Measure (ℕ → X)).map (fun ω ↦ ω n) = (μ n : Measure X)) ∧
      ∀ n, (Γ : Measure (ℕ → X)).map (fun ω ↦ (ω n, ω (n + 1))) = (π n : Measure (X × X)) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ 0 : Measure X)
  let Γ := joint (μ 0) π
  have hm (n : ℕ) : Γ.map (fun ω ↦ ω n) = (μ n : Measure X) := by
    induction n with
    | zero => exact Kernel.trajMeasure_map_eval_zero _ _
    | succ n ih =>
      have hp : Γ.map (fun ω ↦ (ω n, ω (n + 1))) = (π n : Measure (X × X)) := by
        rw [joint_pair, ih, ← (hπ n).map_fst]
        exact (π n : Measure (X × X)).disintegrate _
      calc
        _ = (Γ.map (fun ω ↦ (ω n, ω (n + 1)))).map Prod.snd :=
          (Measure.map_map measurable_snd (by fun_prop)).symm
        _ = _ := by rw [hp, (hπ n).map_snd]
  refine ⟨⟨Γ, inferInstance⟩, hm, fun n ↦ ?_⟩
  change Γ.map (fun ω ↦ (ω n, ω (n + 1))) = _
  rw [joint_pair, hm, ← (hπ n).map_fst]
  exact (π n : Measure (X × X)).disintegrate _

omit [Nonempty X] in
/-- All original adjacent probability couplings on a fixed standard Borel state
space have a common countable joint law. Original one-coordinate marginals,
all adjacent pair marginals and the joint probability are retained. The
conditional kernels and trajectory law are constructed from the input measures. -/
@[main_result, folklore]
theorem exists_measure_chain_coupling (μ : ℕ → Measure X) (π : ℕ → Measure (X × X))
    [∀ n, IsProbabilityMeasure (μ n)] (hπ : ∀ n, IsCoupling (π n) (μ n) (μ (n + 1))) :
    ∃ Γ : Measure (ℕ → X), IsProbabilityMeasure Γ ∧
      (∀ n, Γ.map (fun ω ↦ ω n) = μ n) ∧
      ∀ n, Γ.map (fun ω ↦ (ω n, ω (n + 1))) = π n := by
  let m (n : ℕ) : ProbabilityMeasure X := ⟨μ n, inferInstance⟩
  let p (n : ℕ) : ProbabilityMeasure (X × X) := ⟨π n, (hπ n).isProbabilityMeasure⟩
  obtain ⟨Γ, h₁, h₂⟩ := exists_probability_chain_coupling m p hπ
  exact ⟨Γ, inferInstance, h₁, h₂⟩

end ProbabilityTheory
