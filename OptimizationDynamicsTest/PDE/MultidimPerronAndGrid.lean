/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.MultidimPerron
import OptimizationDynamics.PDE.Viscosity.MultidimGridStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Smoke tests for multidimensional Perron's method (lattice closure, envelopes, existence)
and multidimensional Barles–Souganidis half-relaxed-limit convergence.
-/

open OptimizationDynamics.PDE.Viscosity.Multidim Set Filter Topology
open scoped InnerProductSpace

section PerronSmoke

/-- Perron's existence theorem instantiated on `[0, 1] × [-1, 1]` for the trivial PDE `u_t = 0`
with constant ordered sub- and supersolutions `0 ≤ 1`. -/
example :
    ∃ u : ℝ → ℝ → ℝ,
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 ≤ u q.1 q.2 ∧ u q.1 q.2 ≤ 1) ∧
      IsSubsolutionOn (fun _ _ _ ↦ (0 : ℝ)) (Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) (Ioo 0 1) (Ioo (-1) 1)
        (uscEnv (Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) u) ∧
      IsSupersolutionOn (fun _ _ _ ↦ (0 : ℝ)) (Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) (Ioo 0 1) (Ioo (-1) 1)
        (lscEnv (Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) u) := by
  refine perron_exists_solution (fun _ _ _ ↦ (0 : ℝ))
    (Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) (Ioo 0 1) (Ioo (-1) 1) 0 1
    (isCompact_Icc.prod isCompact_Icc)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (isOpen_Ioo.prod isOpen_Ioo)
    (fun _ _ _ _ ↦ continuousAt_const)
    (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    continuousOn_const.upperSemicontinuousOn
    continuousOn_const.lowerSemicontinuousOn
    ?_ ?_ (fun _ _ ↦ zero_le_one)
  · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    have hloc : IsLocalMax (fun s ↦ (0 : ℝ) - φ s x) t := by
      have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      filter_upwards [hopen] with s hs
      exact hmax (show (s, x) ∈ Icc 0 1 ×ˢ Icc (-1) 1 from
        ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hx⟩)
    have hderiv : (0 : ℝ) - φt t x = 0 :=
      (hloc.hasDerivAt_eq_zero ((hasDerivAt_const t (0 : ℝ)).sub (hφt t x)))
    dsimp only; linarith
  · intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    have hloc : IsLocalMin (fun s ↦ (1 : ℝ) - φ s x) t := by
      have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      filter_upwards [hopen] with s hs
      exact hmin (show (s, x) ∈ Icc 0 1 ×ˢ Icc (-1) 1 from
        ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hx⟩)
    have hderiv : (0 : ℝ) - φt t x = 0 :=
      (hloc.hasDerivAt_eq_zero ((hasDerivAt_const t (1 : ℝ)).sub (hφt t x)))
    dsimp only; linarith

end PerronSmoke

section GridSmoke

/-- Multidimensional Barles–Souganidis convergence on `[0, 1] × {0} ⊆ ℝ × ℝ²` for the identity
scheme `V j (n + 1) y = V j n y` solving `u_t = 0` with constant initial data `c`. -/
example (c : ℝ) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    let nodes : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
    let h : ℕ → ℝ := fun j ↦ 1 / (j + 1 : ℝ)
    let V : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ _ ↦ c
    IsSolutionOn (fun _ _ _ ↦ (0 : ℝ)) (Icc 0 1 ×ˢ K) (Ioc 0 1) K (relaxedUpper 1 nodes h V) ∧
    ContinuousOn (Function.uncurry (relaxedUpper 1 nodes h V)) (Icc 0 1 ×ˢ K) ∧
    ∀ ε > 0, ∃ J₀ : ℕ, ∀ j ≥ J₀, ∀ n : ℕ, (n : ℝ) * h j ≤ 1 → ∀ y ∈ nodes j,
      |V j n y - relaxedUpper 1 nodes h V ((n : ℝ) * h j) y| < ε := by
  intro K nodes h V
  have hg : IsRefiningMultidimGrid K nodes h :=
    ⟨fun _ ↦ subset_rfl, fun _ ↦ finite_singleton 0,
      fun j ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ x hx ↦ ⟨0, rfl, by
        simp [mem_singleton_iff.mp hx]⟩⟩⟩
  refine barlesSouganidis_uniform_grid_convergence_multidim
    (F := fun _ _ _ ↦ (0 : ℝ)) (step := fun _ u _ ↦ u 0)
    hg isCompact_singleton subset_rfl subset_rfl
    ⟨|c|, fun _ _ _ _ _ ↦ le_rfl⟩
    (fun _ u v huv _ _ ↦ huv 0 rfl)
    ?_ (fun _ _ _ _ ↦ rfl) ?_
  · intro φ φt φx hφt hφx hφtc hφxc t ht x hx d j n y shift hj hn htl hxl _
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst hx0
    have hy0 : ∀ᶠ i in atTop, y i = 0 := by
      filter_upwards [hn] with i hi using mem_singleton_iff.mp hi.2
    have hstep_tend : Tendsto (fun i ↦ h (j i)) atTop (𝓝 0) :=
      hg.step_tendsto.comp hj
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hφt_cont := hφtc.continuousAt (x := (t, (0 : EuclideanSpace ℝ (Fin 2))))
    obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousAt_iff.mp hφt_cont ε hε
    have h1 := htl.eventually (Metric.ball_mem_nhds t (show 0 < δ / 2 by linarith))
    have h2 := hstep_tend.eventually (Iio_mem_nhds (show 0 < δ / 2 by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.and (hy0.and (h1.and h2)))
    refine ⟨N, fun i hi ↦ ?_⟩
    obtain ⟨⟨hni, _⟩, hyi, hti, hhi⟩ := hN i hi
    have hpos : 0 < h (j i) := hg.step_pos (j i)
    set a : ℝ := ((n i - 1 : ℕ) : ℝ) * h (j i)
    set b : ℝ := (n i : ℝ) * h (j i)
    have hba : b - a = h (j i) := by
      dsimp [a, b]
      have : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hni
      rw [← this]
      ring
    have hlt_ab : a < b := by linarith
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (fun s ↦ φ s 0) hlt_ab
      (fun s _ ↦ (hφt s 0).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφt s 0).differentiableAt.differentiableWithinAt)
    have hderiv_eq : deriv (fun s ↦ φ s 0) ξ = φt ξ 0 := (hφt ξ 0).deriv
    have hres_eq : testResidual h (fun _ u _ ↦ u 0) φ (shift i) (j i) (n i) (y i) = φt ξ 0 := by
      unfold testResidual
      rw [hyi]
      have hnum : φ (↑(n i) * h (j i)) 0 + shift i - (φ (↑(n i - 1) * h (j i)) 0 + shift i) =
          φ b 0 - φ a 0 := by dsimp [a, b]; ring
      rw [hnum, ← hba, ← hξ_eq, hderiv_eq]
    rw [hres_eq, add_zero, Real.dist_eq]
    have hξ_dist : dist (ξ, (0 : EuclideanSpace ℝ (Fin 2)))
        (t, (0 : EuclideanSpace ℝ (Fin 2))) < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simpa using hδ)
      rw [Real.dist_eq]
      have htb : |b - t| < δ / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hti
      rw [abs_lt] at htb ⊢
      exact ⟨by linarith [hξ.1, hba, hhi], by linarith [hξ.2, htb.2]⟩
    simpa [Real.dist_eq] using hδspec hξ_dist
  · intro _ _ z hz
    have hconst_u : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ K, relaxedUpper 1 nodes h V w.1 w.2 = c := by
      intro w hw
      have hbd : ∀ m : ℕ, sSup { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
          m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
          ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = c } = c := by
        intro m
        have hne : ({ r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
            m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
            ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = c }).Nonempty := by
          obtain ⟨j, hj, hhj⟩ := ((eventually_ge_atTop m).and
            (hg.step_tendsto.eventually
              (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))))).exists
          refine ⟨c, j, Nat.floor (w.1 / h j), 0, rfl, hj, ?_, ?_, by
            rw [mem_singleton_iff.mp hw.2, sub_self, norm_zero]; positivity, rfl⟩
          · exact ((le_div_iff₀ (hg.step_pos j)).mp
              (Nat.floor_le (div_nonneg hw.1.1 (hg.step_pos j).le))).trans hw.1.2
          · rw [abs_lt]
            have h1 := (le_div_iff₀ (hg.step_pos j)).mp
              (Nat.floor_le (div_nonneg hw.1.1 (hg.step_pos j).le))
            have h2 := (div_lt_iff₀ (hg.step_pos j)).mp
              (Nat.lt_floor_add_one (w.1 / h j))
            constructor <;> linarith
        refine le_antisymm (csSup_le hne fun _ ⟨_, _, _, _, _, _, _, _, hrc⟩ ↦ hrc.le) ?_
        obtain ⟨r, hr⟩ := hne
        have hrc : r = c := by
          obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hr
          exact heq
        have hbdd : BddAbove { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
            m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
            ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = c } :=
          ⟨c, fun _ ⟨_, _, _, _, _, _, _, _, heq⟩ ↦ heq.le⟩
        have hle := le_csSup hbdd hr
        rwa [hrc] at hle
      change ⨅ m : ℕ, sSup { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
          m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
          ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = c } = c
      simp_rw [hbd, ciInf_const]
    have hconst_l : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ K, relaxedLower 1 nodes h V w.1 w.2 = c := by
      intro w hw
      have hbd : ∀ m : ℕ, sSup { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
          m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
          ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = -c } = -c := by
        intro m
        have hne : ({ r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
            m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
            ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = -c }).Nonempty := by
          obtain ⟨j, hj, hhj⟩ := ((eventually_ge_atTop m).and
            (hg.step_tendsto.eventually
              (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))))).exists
          refine ⟨-c, j, Nat.floor (w.1 / h j), 0, rfl, hj, ?_, ?_, by
            rw [mem_singleton_iff.mp hw.2, sub_self, norm_zero]; positivity, rfl⟩
          · exact ((le_div_iff₀ (hg.step_pos j)).mp
              (Nat.floor_le (div_nonneg hw.1.1 (hg.step_pos j).le))).trans hw.1.2
          · rw [abs_lt]
            have h1 := (le_div_iff₀ (hg.step_pos j)).mp
              (Nat.floor_le (div_nonneg hw.1.1 (hg.step_pos j).le))
            have h2 := (div_lt_iff₀ (hg.step_pos j)).mp
              (Nat.lt_floor_add_one (w.1 / h j))
            constructor <;> linarith
        refine le_antisymm (csSup_le hne fun _ ⟨_, _, _, _, _, _, _, _, hrc⟩ ↦ hrc.le) ?_
        obtain ⟨r, hr⟩ := hne
        have hrc : r = -c := by
          obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hr
          exact heq
        have hbdd : BddAbove { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
            m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
            ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = -c } :=
          ⟨-c, fun _ ⟨_, _, _, _, _, _, _, _, heq⟩ ↦ heq.le⟩
        have hle := le_csSup hbdd hr
        rwa [hrc] at hle
      change -(⨅ m : ℕ, sSup { r : ℝ | ∃ j n : ℕ, ∃ y ∈ nodes j,
          m ≤ j ∧ (n : ℝ) * h j ≤ 1 ∧ |(n : ℝ) * h j - w.1| < 1 / (m + 1 : ℝ) ∧
          ‖y - w.2‖ < 1 / (m + 1 : ℝ) ∧ r = -c }) = c
      simp_rw [hbd, ciInf_const, neg_neg]
    rw [hconst_u z hz, hconst_l z hz]

end GridSmoke
