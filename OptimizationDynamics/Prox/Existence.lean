/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
import Mathlib.Analysis.Convex.Mul
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# Proximal existence and maximal monotonicity of convex subdifferentials

A proper closed convex function is represented by its real values on a nonempty effective
domain. Closedness is imposed on the epigraph in `H × ℝ`. An affine minorant makes the proximal
objective coercive. Its weakly closed convex sublevel sets then attain the infimum by weak
compactness of a bounded sublevel set.

## References

* [moreau1965], proximity operators of proper lower semicontinuous convex functions.
* [rockafellar1970], maximal monotonicity of subdifferentials.
-/

public section

open Filter Set Topology Bornology

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {s : Set H} {γ : ℝ} {z : H}

/-- A proper closed convex function has a continuous affine minorant on its effective domain. -/
theorem exists_affineMinorant_of_isClosed_epigraph (hf : ConvexOn ℝ s f) (hne : s.Nonempty)
    (hclosed : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}) :
    ∃ ℓ : StrongDual ℝ H, ∃ d : ℝ, ∀ x ∈ s, ℓ x + d ≤ f x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have ho : (x₀, f x₀ - 1) ∉ {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
    rintro ⟨_, h⟩
    change f x₀ ≤ f x₀ - 1 at h
    linarith
  obtain ⟨g, c, hbelow, habove⟩ := geometric_hahn_banach_point_closed hf.convex_epigraph hclosed ho
  let b := g (0, 1)
  have hg (x : H) (r : ℝ) : g (x, r) = g (x, 0) + r * b := by
    have he : (x, r) = (x, 0) + r • ((0 : H), (1 : ℝ)) := by ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]
  have hpos : 0 < b := by
    have h := hbelow.trans (habove (x₀, f x₀) ⟨hx₀, le_rfl⟩)
    rw [hg x₀ (f x₀ - 1), hg x₀ (f x₀)] at h
    linarith
  let ℓ : StrongDual ℝ H := (-b⁻¹) • (g.comp (ContinuousLinearMap.inl ℝ H ℝ))
  refine ⟨ℓ, c / b, fun x hx ↦ ?_⟩
  have h := habove (x, f x) ⟨hx, le_rfl⟩
  rw [hg] at h
  have he : ℓ x + c / b = (c - g (x, 0)) / b := by
    simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he, div_le_iff₀ hpos]
  linarith

variable [CompleteSpace H]

/-- **Proximal existence.** For a proper closed convex function on a real Hilbert space, the
scaled proximal objective attains a minimum at every center and every positive parameter.
See [moreau1965] for existence of the proximity operator. -/
@[main_result, cite moreau1965 "Existence of the proximity operator" (relation := exact)]
theorem proximalPoints_nonempty (hf : ConvexOn ℝ s f) (hne : s.Nonempty)
    (hepi : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}) (hγ : 0 < γ) :
    (proximalPoints γ f s z).Nonempty := by
  obtain ⟨ℓ, d, hlow⟩ := exists_affineMinorant_of_isClosed_epigraph hf hne hepi
  let F := proximalObjective γ f z
  let m := ℓ z + d - γ * ‖ℓ‖ ^ 2
  have hcoer (x : H) (hx : x ∈ s) : m + ‖x - z‖ ^ 2 / (4 * γ) ≤ F x := by
    have habs : |ℓ (x - z)| ≤ ‖ℓ‖ * ‖x - z‖ := by
      simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (x - z)
    have hlin := (neg_le_neg habs).trans (neg_le.mpr (neg_le_abs (ℓ (x - z))))
    have hquad : ‖ℓ‖ * ‖x - z‖ - γ * ‖ℓ‖ ^ 2 ≤ ‖x - z‖ ^ 2 / (4 * γ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖x - z‖ - 2 * γ * ‖ℓ‖)]
    have hcost : γ⁻¹ * ‖x - z‖ ^ 2 / 2 = 2 * (‖x - z‖ ^ 2 / (4 * γ)) := by
      field_simp [hγ.ne']
      norm_num
    have h := hlow x hx
    rw [map_sub] at hlin
    change m + _ ≤ f x + γ⁻¹ * ‖x - z‖ ^ 2 / 2
    rw [hcost]
    dsimp [m]
    linarith
  have hconv : ConvexOn ℝ s F := by
    have hdist := (convexOn_dist z hf.1).pow (fun x _ ↦ dist_nonneg (x := x)) 2
    have hs := ConvexOn.smul (c := γ⁻¹ / 2) (by positivity) hdist
    convert hf.add hs using 2
    ext x
    simp only [F, proximalObjective, Pi.add_apply, Pi.pow_apply, dist_eq_norm, smul_eq_mul]
    ring
  let D := fun c ↦ {x ∈ s | F x ≤ c}
  have hc (c : ℝ) : IsClosed (D c) := by
    let e := fun x : H ↦ (x, c - γ⁻¹ * ‖x - z‖ ^ 2 / 2)
    have hcont : Continuous e := by dsimp [e]; fun_prop
    convert hepi.preimage hcont using 1
    ext x
    change (x ∈ s ∧ F x ≤ c) ↔ x ∈ s ∧ f x ≤ c - γ⁻¹ * ‖x - z‖ ^ 2 / 2
    exact and_congr_right fun _ ↦ le_sub_iff_add_le.symm
  have hb (c : ℝ) : IsBounded (D c) := by
    refine (Metric.isBounded_closedBall (x := z) (r := (c - m) * (4 * γ) + 1)).subset ?_
    intro x hx
    have h := (hcoer x hx.1).trans hx.2
    have hd : ‖x - z‖ ^ 2 / (4 * γ) ≤ c - m := by linarith
    rw [div_le_iff₀ (by positivity)] at hd
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [sq_nonneg (‖x - z‖ - 1)]
  have himg := hne.image F
  obtain ⟨x₀, hx₀⟩ := hne
  let K := F x₀ + 1
  let L := sInf (F '' s)
  have hbd : BddBelow (F '' s) := ⟨m, by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_add_of_nonneg_right (by positivity)).trans (hcoer x hx)⟩
  have hL : L ≤ F x₀ := csInf_le hbd (mem_image_of_mem F hx₀)
  let C := fun n : ℕ ↦ L + 1 / ((n : ℝ) + 1)
  have C_le n : C n ≤ K := add_le_add hL ((div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hCmono (i j : ℕ) (hij : i ≤ j) : C j ≤ C i := add_le_add (le_refl L)
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  let W := fun c ↦ toWeakSpace ℝ H '' D c
  have hcompact : IsCompact (W K) := NormedSpace.IsReflexive.isCompact_toWeakSpace_image
    (hb K) (hc K) (hconv.convex_le K)
  have hWclosed n : IsClosed (W (C n)) :=
    (hconv.convex_le (C n)).isClosed_toWeakSpace_image (hc _)
  have hfinite (u : Finset ℕ) : (W K ∩ ⋂ i ∈ u, W (C i)).Nonempty := by
    let N := u.sup id
    have hCN : L < C N := lt_add_of_pos_right L (by positivity)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt himg hCN
    refine ⟨_, ⟨y, ⟨hy, hlt.le.trans (C_le N)⟩, rfl⟩, ?_⟩
    simp only [mem_iInter]
    exact fun i hi ↦ ⟨y, ⟨hy, hlt.le.trans (hCmono i N (Finset.le_sup (f := id) hi))⟩, rfl⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hmem⟩ := hcompact.inter_iInter_nonempty _ hWclosed hfinite
  have hpC (n : ℕ) : F p ≤ C n := by
    obtain ⟨y, hy, he⟩ := mem_iInter.mp hmem n
    have he' : y = p := (toWeakSpace ℝ H).injective he
    simpa only [he'] using hy.2
  have hlim : Tendsto C atTop (𝓝 L) := by
    simpa only [C, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add L
  exact ⟨p, hp.1, fun y hy ↦ (ge_of_tendsto' hlim hpC).trans
    (csInf_le hbd (mem_image_of_mem F hy))⟩

/-- The subdifferential of a proper closed convex function on a Hilbert space
is maximal monotone.
This is the Hilbert-space case of [rockafellar1970], Theorem 1. -/
@[main_result, cite rockafellar1970 "Theorem 1" (relation := specializes)]
theorem isMaximallyMonotone_subdifferentialOn (hf : ConvexOn ℝ s f) (hne : s.Nonempty)
    (hepi : IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}) :
    (subdifferentialOn f s).IsMaximallyMonotone := by
  classical
  have h (z : H) : ∃ p, p ∈ (subdifferentialOn f s).resolvent 1 z := by
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hf one_pos]
    exact proximalPoints_nonempty hf hne hepi one_pos
  choose J hJ using h
  exact (isMonotone_subdifferentialOn f s).isMaximallyMonotone_of_isResolvent one_pos hJ

end OptimizationDynamics.Prox

namespace OptimizationDynamics

export Prox (exists_affineMinorant_of_isClosed_epigraph proximalPoints_nonempty
  isMaximallyMonotone_subdifferentialOn)

end OptimizationDynamics
