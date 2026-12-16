/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MoreauEnvelope
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Prox.Existence

/-!
# Recovery of closed convex epigraphs from Moreau envelopes

The positive-parameter Moreau envelopes determine the full epigraph, including points outside
the effective domain. A uniformly bounded sequence of envelope values forces proximal points
to approach the center; closedness of the epigraph then recovers domain membership and the
objective bound. The effective domain itself need not be closed.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {s : Set H} {x : H}

variable [CompleteSpace H]

/-- **Moreau epigraph recovery.** A proper closed convex function's full epigraph is determined
by its positive-parameter Moreau envelopes. No closedness of the effective domain is assumed. -/
@[main_result, folklore]
theorem mem_epigraph_iff_forall_moreauEnvelope_le (hf : ConvexOn ℝ s f) (hne : s.Nonempty)
    (hepi : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}) {r : ℝ} :
    (x ∈ s ∧ f x ≤ r) ↔ ∀ γ : ℝ, 0 < γ → moreauEnvelope γ f s x ≤ r := by
  constructor
  · rintro ⟨hx, hr⟩ γ hγ
    obtain ⟨p, hp⟩ := proximalPoints_nonempty hf hne hepi hγ (z := x)
    rw [moreauEnvelope_eq_of_mem_proximalPoints hp]
    calc
      proximalObjective γ f x p ≤ proximalObjective γ f x x := hp.2 hx
      _ = f x := by simp [proximalObjective]
      _ ≤ r := hr
  · intro hbound
    obtain ⟨ℓ, d, hlow⟩ := exists_affineMinorant_of_isClosed_epigraph hf hne hepi
    let γ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
    have hγ n : 0 < γ n := by dsimp [γ]; positivity
    have hγlim : Tendsto γ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hex n : ∃ p, p ∈ proximalPoints (γ n) f s x :=
      proximalPoints_nonempty hf hne hepi (hγ n)
    choose p hp using hex
    have hval n : f (p n) + (γ n)⁻¹ * ‖p n - x‖ ^ 2 / 2 ≤ r := by
      simpa only [moreauEnvelope_eq_of_mem_proximalPoints (hp n), proximalObjective] using
        hbound (γ n) (hγ n)
    have hcost n : f (p n) ≤ r := by
      have hquad : 0 ≤ (γ n)⁻¹ * ‖p n - x‖ ^ 2 / 2 := by positivity
      linarith [hval n]
    let q := fun n ↦ 4 * γ n * (r - ℓ x - d + γ n * ‖ℓ‖ ^ 2)
    have hnorm n : ‖p n - x‖ ^ 2 ≤ q n := by
      have hlin : -(‖ℓ‖ * ‖p n - x‖) ≤ ℓ (p n - x) := by
        have h := ℓ.le_opNorm (p n - x)
        rw [Real.norm_eq_abs] at h
        exact neg_le_of_abs_le h
      rw [map_sub] at hlin
      have hquad : ‖ℓ‖ * ‖p n - x‖ - γ n * ‖ℓ‖ ^ 2 ≤
          ‖p n - x‖ ^ 2 / (4 * γ n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖p n - x‖ - 2 * γ n * ‖ℓ‖)]
      have hscale : (γ n)⁻¹ * ‖p n - x‖ ^ 2 / 2 =
          2 * (‖p n - x‖ ^ 2 / (4 * γ n)) := by
        field_simp [(hγ n).ne']
        norm_num
      have hv := hval n
      rw [hscale] at hv
      have hb : ‖p n - x‖ ^ 2 / (4 * γ n) ≤ r - ℓ x - d + γ n * ‖ℓ‖ ^ 2 := by
        linarith [hlow (p n) (hp n).1]
      have h := (div_le_iff₀ (by positivity : 0 < 4 * γ n)).mp hb
      dsimp [q]
      nlinarith
    have hqlim : Tendsto q atTop (𝓝 0) := by
      have h := (hγlim.const_mul 4).mul
        ((hγlim.mul_const (‖ℓ‖ ^ 2)).const_add (r - ℓ x - d))
      simpa only [q, mul_zero, zero_mul, add_zero] using h
    have hplim : Tendsto p atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hevent : ∀ᶠ n in atTop, q n < ε ^ 2 :=
        hqlim.eventually (gt_mem_nhds (pow_pos hε 2))
      filter_upwards [hevent] with n hn
      rw [dist_eq_norm]
      nlinarith [hnorm n, norm_nonneg (p n - x)]
    have hpairs : Tendsto (fun n ↦ (p n, r)) atTop (𝓝 (x, r)) :=
      hplim.prodMk_nhds tendsto_const_nhds
    exact hepi.mem_of_tendsto hpairs (Eventually.of_forall fun n ↦ ⟨(hp n).1, hcost n⟩)

end OptimizationDynamics.Prox
