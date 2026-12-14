/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.T5

/-!
# Detectability: from vanishing Lyapunov quantities to convergence

Lyapunov arguments for learning dynamics typically show that a *dissipation* `D n` vanishes,
while the quantity of interest is a different, *detected* error `d n`. If the error is controlled
through a *detectability modulus* `α`, `α (d n) ≤ D n`, with `α` monotone and positive away from
`0`, then `d n → 0`; positivity of `α` away from `0` is also necessary for this conclusion. In the
other direction, a modulus `β` continuous at `0` upgrades a weak error to a strong one,
`strong n ≤ β (weak n)`, whereas no uniform linear comparison is possible when the strong error
stays away from `0`.

Finally, a continuous observable that vanishes along a trajectory vanishes at every cluster point
(ω-limit point) of the trajectory, which is the weak LaSalle principle.

## Main results

* `detectability`: detectability.
* `forall_pos_iff_forall_tendsto_zero`: positivity of the modulus away from `0` is necessary and
  sufficient.
* `tendsto_zero_of_le_comp`: convergence upgrade through a modulus continuous at `0`.
* `not_exists_mul_abs_le_of_tendsto_zero`: no uniform coercivity.
* `weakLasallePrinciple`: weak LaSalle principle for cluster points.
-/

public section

open Filter Topology

namespace OptimizationDynamics

/-- **Detectability.** If `D n → 0`, `α` is monotone and positive on `(0, ∞)`, `d ≥ 0` and
`α (d n) ≤ D n`, then `d n → 0`. -/
@[main_result, folklore]
theorem detectability {D d : ℕ → ℝ} {α : ℝ → ℝ}
    (hD : Tendsto D atTop (𝓝 0)) (hα : Monotone α) (hpos : ∀ r, 0 < r → 0 < α r)
    (hd : ∀ n, 0 ≤ d n) (hdetect : ∀ n, α (d n) ≤ D n) : Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hD ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hD (α ε) (hpos ε hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n)]
  by_contra hge
  have h1 := hα (not_lt.mp hge)
  have h2 := (hN n hn)
  rw [Real.dist_eq, sub_zero] at h2
  linarith [hdetect n, le_abs_self (D n)]

/-- **Positivity of the modulus is necessary for detectability.** For a monotone `α` with
`α 0 = 0`, the bound `α (d n) ≤ D n` forces `d n → 0` for all nonnegative sequences with
`D n → 0` if and only if `α` is positive on `(0, ∞)`. -/
theorem forall_pos_iff_forall_tendsto_zero {α : ℝ → ℝ} (hα : Monotone α) (h0 : α 0 = 0) :
    (∀ r, 0 < r → 0 < α r) ↔
      ∀ D d : ℕ → ℝ, Tendsto D atTop (𝓝 0) → (∀ n, 0 ≤ D n) → (∀ n, 0 ≤ d n) →
        (∀ n, α (d n) ≤ D n) → Tendsto d atTop (𝓝 0) := by
  refine ⟨fun hpos D d hD _ hd hdetect ↦ detectability hD hα hpos hd hdetect,
    fun h r hr ↦ ?_⟩
  have hnn : 0 ≤ α r := h0 ▸ hα hr.le
  by_contra hle
  have hzero : α r = 0 := le_antisymm (not_lt.mp hle) hnn
  have := h (fun _ ↦ 0) (fun _ ↦ r) tendsto_const_nhds (fun _ ↦ le_rfl) (fun _ ↦ hr.le)
    (fun _ ↦ by simp [hzero])
  exact hr.ne' (tendsto_nhds_unique tendsto_const_nhds this)

/-- **Convergence upgrade.** If a nonnegative weak error tends to `0` and a nonnegative strong error
satisfies `strong n ≤ β (weak n)` for a modulus `β` with `β r → 0` as `r ↓ 0` (in the sense that
`β r < ε` for `0 ≤ r < δ`), then the strong error tends to `0`. -/
theorem tendsto_zero_of_le_comp {weak strong : ℕ → ℝ} {β : ℝ → ℝ}
    (hweak : Tendsto weak atTop (𝓝 0)) (hw : ∀ n, 0 ≤ weak n) (hs : ∀ n, 0 ≤ strong n)
    (hβ : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ r, 0 ≤ r → r < δ → β r < ε)
    (hupgrade : ∀ n, strong n ≤ β (weak n)) : Tendsto strong atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hweak ⊢
  intro ε hε
  obtain ⟨δ, hδ, hβδ⟩ := hβ ε hε
  obtain ⟨N, hN⟩ := hweak δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw n)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs n)]
  exact (hupgrade n).trans_lt (hβδ _ (hw n) h)

/-- **No uniform coercivity.** If a weak error tends to `0` while a strong error stays above
`δ > 0`, no linear bound `c |strong n| ≤ |weak n|` with `c > 0` can hold. -/
theorem not_exists_mul_abs_le_of_tendsto_zero {weak strong : ℕ → ℝ}
    (hweak : Tendsto weak atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) (hstrong : ∀ n, δ ≤ |strong n|) :
    ¬ ∃ c, 0 < c ∧ ∀ n, c * |strong n| ≤ |weak n| := by
  rintro ⟨c, hc, hbound⟩
  rw [Metric.tendsto_atTop] at hweak
  obtain ⟨N, hN⟩ := hweak (c * δ) (mul_pos hc hδ)
  have h := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h
  nlinarith [hbound N, mul_le_mul_of_nonneg_left (hstrong N) hc.le]

/-- **Weak LaSalle principle.** If an observable `D` vanishes along a trajectory `u` (along any
filter, e.g. `atTop` on `ℕ` or on `ℝ`), and `D` is continuous at a cluster point `x` of the
trajectory, then `D x = 0`. -/
@[main_result, folklore]
theorem weakLasallePrinciple {α X : Type*} [TopologicalSpace X] {l : Filter α} {u : α → X}
    {D : X → ℝ} {x : X} (hD : Tendsto (D ∘ u) l (𝓝 0)) (hDx : ContinuousAt D x)
    (hx : MapClusterPt x l u) : D x = 0 := by
  have hcl : MapClusterPt (D x) l (D ∘ u) := hx.continuousAt_comp hDx
  have : ClusterPt (D x) (𝓝 0) := ClusterPt.mono hcl hD
  exact eq_of_nhds_neBot this


@[deprecated (since := "2026-12-13")]
alias tendsto_zero_of_le_of_monotone := detectability

@[deprecated (since := "2026-12-13")]
alias eq_zero_of_mapClusterPt := OptimizationDynamics.weakLasallePrinciple

end OptimizationDynamics
