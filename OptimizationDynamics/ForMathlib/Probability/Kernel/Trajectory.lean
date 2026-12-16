/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
/-!
# Initial marginal of Ionescu–Tulcea trajectory measures

The trajectory measure starts with exactly its prescribed initial law. These identities hold
for arbitrary initial measures, not just probability measures, and for dependent state types.
-/

@[expose] public section
open MeasureTheory Preorder Finset
namespace ProbabilityTheory.Kernel
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  (μ : Measure (X 0))
  (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1)))
  [∀ n, IsMarkovKernel (κ n)]

/-- The time-zero prefix has the supplied initial law under the canonical singleton equivalence. -/
theorem trajMeasure_map_frestrictLe_zero :
    (trajMeasure μ κ).map (frestrictLe 0) = μ.map (MeasurableEquiv.piUnique _).symm := by
  rw [trajMeasure, Measure.map_comp _ _ (by fun_prop), traj_map_frestrictLe,
    partialTraj_self, Measure.id_comp]

/-- Evaluating the constructed trajectory at time zero recovers its initial measure. -/
theorem trajMeasure_map_eval_zero : (trajMeasure μ κ).map (fun x ↦ x 0) = μ := by
  have heval : (fun x : (n : ℕ) → X n ↦ x 0) =
      (MeasurableEquiv.piUnique _ : ((i : Iic 0) → X i) ≃ᵐ X 0) ∘ frestrictLe 0 := by
    rfl
  rw [heval, ← Measure.map_map (MeasurableEquiv.piUnique _).measurable (measurable_frestrictLe 0),
    trajMeasure_map_frestrictLe_zero, MeasurableEquiv.map_map_symm]

end ProbabilityTheory.Kernel
