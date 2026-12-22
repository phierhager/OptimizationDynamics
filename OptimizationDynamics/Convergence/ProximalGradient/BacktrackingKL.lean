/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
public import OptimizationDynamics.Dynamics.Splitting.Backtracking
import OptimizationDynamics.Convergence.ProximalGradient.Backtracking
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Critical convergence of constructed nonconvex backtracking paths

A compact initial composite sublevel set bounds the constructed path. Proximal
minimality and a uniform positive stepsize give energy convergence along convergent
subsequences, using lower semicontinuity of the nonsmooth term. The existing compact KL
theory then constructs a critical limit and finite length. No energy-continuity
hypothesis, path, accepted trial, common cluster level, or limit is supplied.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- **Constructed nonconvex proximal-gradient KL convergence.** A finite initial point,
compact initial composite sublevel, and pointwise KL at critical points construct an
actual Armijo backtracking path of finite length and its critical limit. The nonsmooth
term is only lower semicontinuous: proximal comparison proves finite matching energies
along convergent subsequences before the KL theorem is applied.
This differs from [attouch2013] by constructing the actual trial minimizers, accepted
indices, path, and relative-error subgradients in the existing effective-domain
representation, and deriving subsequence energy continuity instead of assuming it. -/
@[main_result, cite attouch2013 "Theorem 2.9, constructed proximal-gradient specialization"
    (relation := adapted),
  convergence (problem := general) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Constructed finite-length path and critical limit under local KL")]
theorem proximalGradient_backtracking_trajectory_tendsto_of_compact_sublevel
    {h : H → ℝ} {F : H → H} {g : H → EReal} {δ ρ initial : ℝ} {L : NNReal} (x₀ : H)
    (hδ : δ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) (hi : 0 < initial)
    (hbot : ∀ z, g z ≠ ⊥) (hx₀ : g x₀ ≠ ⊤) (hlsc : LowerSemicontinuous g)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z)
    (hF : ∀ z, HasFDerivAt h (innerSL ℝ (F z)) z) (hLip : LipschitzWith L F)
    (hK : IsCompact {z | g z + (h z : EReal) ≤ g x₀ + (h x₀ : EReal)})
    (hkl : ∀ z, (0 : H →L[ℝ] ℝ) ∈ limitingSubdiff (fun w ↦ g w + (h w : EReal)) z →
      HasLocalSubdiffKLAt (fun w ↦ g w + (h w : EReal)) z) :
    ∃ x : ℕ → H, ∃ j : ℕ → ℕ, x 0 = x₀ ∧
      (∀ n, Splitting.IsProximalGradientBacktrackingUpdate h F g δ ρ initial
        (x n) (j n) (x (n + 1))) ∧
      Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ {z | g z + (h z : EReal) ≤ g x₀ + (h x₀ : EReal)},
        Tendsto x atTop (𝓝 z) ∧
        (0 : H →L[ℝ] ℝ) ∈ limitingSubdiff (fun w ↦ g w + (h w : EReal)) z ∧
        Tendsto (fun n ↦ (g (x n) + (h (x n) : EReal)).toReal) atTop
          (𝓝 (g z + (h z : EReal)).toReal) := by
  obtain ⟨x, hx, j, ξ, hdata⟩ := proximalGradient_backtracking_trajectory_residual_le x₀
    hδ hρ hi hbot ⟨x₀, hx₀⟩ hlsc hbdd hF hLip
  let φ : H → EReal := fun z ↦ g z + (h z : EReal)
  let K := {z | φ z ≤ φ x₀}
  let e : ℕ → ℝ := fun n ↦ (φ (x n)).toReal
  let a := δ / (2 * initial)
  let κ := initial⁻¹ + (L : ℝ) / (ρ * (1 - δ))
  let b := κ + L
  have ha : 0 < a := div_pos hδ.1 (by positivity)
  have hκ : 0 < κ := add_pos_of_pos_of_nonneg (inv_pos.mpr hi)
    (div_nonneg L.coe_nonneg (mul_pos hρ.1 (sub_pos.mpr hδ.2)).le)
  have hb : 0 < b := add_pos_of_pos_of_nonneg hκ L.coe_nonneg
  have hgfinite : ∀ n, g (x n) ≠ ⊤ := by
    intro n
    cases n with
    | zero => rwa [hx]
    | succ n => exact (hdata n).1.1.1
  have hφbot : ∀ z, φ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
  have hφfinite : ∀ n, φ (x n) ≠ ⊤ := fun n ↦
    EReal.add_ne_top (hgfinite n) (EReal.coe_ne_top _)
  have hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ e n - e (n + 1) := by
    intro n
    have hh := (hdata n).2.2.2.2
    rw [add_comm (h (x (n + 1)) : EReal) (g (x (n + 1))),
      add_comm (h (x n) : EReal) (g (x n))] at hh
    change φ (x (n + 1)) + ((a * ‖x (n + 1) - x n‖ ^ 2 : ℝ) : EReal) ≤ φ (x n) at hh
    rw [← EReal.coe_toReal (hφfinite (n + 1)) (hφbot _),
      ← EReal.coe_toReal (hφfinite n) (hφbot _), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hh
    dsimp only [e]
    rw [dist_eq_norm, norm_sub_rev]
    linarith only [hh]
  have hanti : Antitone e := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hxinK : ∀ n, x n ∈ K := by
    intro n
    change φ (x n) ≤ φ x₀
    rw [← hx, ← EReal.coe_toReal (hφfinite n) (hφbot _),
      ← EReal.coe_toReal (hφfinite 0) (hφbot _), EReal.coe_le_coe_iff]
    exact hanti (Nat.zero_le n)
  have hKfinite : ∀ z ∈ K, φ z ≠ ⊤ := by
    intro z hz htop
    change φ z ≤ φ x₀ at hz
    have hh : φ z ≤ φ (x 0) := by simpa only [hx] using hz
    exact hφfinite 0 (top_le_iff.mp (htop ▸ hh))
  have hgKfinite : ∀ z ∈ K, g z ≠ ⊤ := by
    intro z hz htop
    exact hKfinite z hz (by dsimp only [φ]; rw [htop, EReal.top_add_coe])
  have hhcont : Continuous h := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hφlsc : LowerSemicontinuous φ := hlsc.add'
    (continuous_coe_real_ereal.comp hhcont).lowerSemicontinuous fun z ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hKne : K.Nonempty := ⟨x₀, (show φ x₀ ≤ φ x₀ from le_rfl)⟩
  obtain ⟨zmin, hzmin, hmin⟩ := (hφlsc.lowerSemicontinuousOn K).exists_isMinOn hKne hK
  have hle : ∀ n, (φ zmin).toReal ≤ e n := by
    intro n
    have hh := hmin (hxinK n)
    change φ zmin ≤ φ (x n) at hh
    rw [← EReal.coe_toReal (hKfinite zmin hzmin) (hφbot _),
      ← EReal.coe_toReal (hφfinite n) (hφbot _), EReal.coe_le_coe_iff] at hh
    exact hh
  have hsq : Tendsto (fun n ↦ dist (x n) (x (n + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_le_sub_mul (V := fun n ↦ e n - (φ zmin).toReal) ha
      (fun n ↦ sub_nonneg.mpr (hle n)) (fun _ ↦ sq_nonneg _)
      (fun n ↦ by linarith only [hdec n])
  have hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq dist_nonneg
  have heval : ∀ z, g z ≠ ⊤ → (φ z).toReal = (g z).toReal + h z := by
    intro z hz
    dsimp only [φ]
    rw [← EReal.coe_toReal hz (hbot z), ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  let u : ℕ → H := fun n ↦ x (n + 1)
  have hseq : ∀ (z : H) (σ : ℕ → ℕ), StrictMono σ → Tendsto (u ∘ σ) atTop (𝓝 z) →
      φ z ≠ ⊥ ∧ φ z ≠ ⊤ ∧
        Tendsto (fun k ↦ (φ (u (σ k))).toReal) atTop (𝓝 (φ z).toReal) := by
    intro z σ hσ hlim
    have hy : Tendsto (fun k ↦ x (σ k + 1)) atTop (𝓝 z) := hlim
    have hp : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 z) :=
      hy.congr_dist (by
        have hd := hstep.comp hσ.tendsto_atTop
        change Tendsto (fun k ↦ dist (x (σ k)) (x (σ k + 1))) atTop (𝓝 0) at hd
        simpa only [dist_comm] using hd)
    have hzK : z ∈ K := hK.isClosed.mem_of_tendsto hy
      (Eventually.of_forall fun k ↦ hxinK (σ k + 1))
    have hgz := hgKfinite z hzK
    let M : ℕ → ℝ := fun k ↦ (g z).toReal + ⟪F (x (σ k)), z - x (σ k + 1)⟫_ℝ +
      κ / 2 * ‖z - x (σ k)‖ ^ 2
    have hM : Tendsto M atTop (𝓝 (g z).toReal) := by
      have hinner := (hLip.continuous.continuousAt.tendsto.comp hp).inner (𝕜 := ℝ)
        ((tendsto_const_nhds (x := z)).sub hy)
      change Tendsto (fun k ↦ ⟪F (x (σ k)), z - x (σ k + 1)⟫_ℝ) atTop
        (𝓝 ⟪F z, z - z⟫_ℝ) at hinner
      have hquad := (((tendsto_const_nhds (x := z)).sub hp).norm.pow 2).const_mul (κ / 2)
      simpa only [M, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero] using (tendsto_const_nhds.add hinner).add hquad
    have hME : Tendsto (fun k ↦ (M k : EReal)) atTop (𝓝 (g z)) := by
      have hh := continuous_coe_real_ereal.continuousAt.tendsto.comp hM
      change Tendsto (fun k ↦ (M k : EReal)) atTop (𝓝 ((g z).toReal : EReal)) at hh
      rwa [EReal.coe_toReal hgz (hbot z)] at hh
    have hupper : ∀ k, g (x (σ k + 1)) ≤ (M k : EReal) := by
      intro k
      have hγ : 0 < ρ ^ j (σ k) * initial := mul_pos (pow_pos hρ.1 _) hi
      have hinv : (ρ ^ j (σ k) * initial)⁻¹ ≤ κ := by
        simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hκ) (hdata (σ k)).2.1.1
      rw [← EReal.coe_toReal (hgfinite _) (hbot _), EReal.coe_le_coe_iff]
      exact Prox.apply_le_model_of_mem_proximalPoints hγ hinv (hdata (σ k)).1.1 hgz
    have hgE : Tendsto (fun k ↦ g (x (σ k + 1))) atTop (𝓝 (g z)) := by
      refine tendsto_order.2 ⟨fun A hA ↦ hy.eventually (hlsc z A hA), fun B hB ↦ ?_⟩
      exact (hME.eventually (eventually_lt_nhds hB)).mono fun k hk ↦ (hupper k).trans_lt hk
    refine ⟨hφbot z, hKfinite z hzK, ?_⟩
    have hgv := (EReal.tendsto_toReal hgz (hbot z)).comp hgE
    have hhv := hhcont.continuousAt.tendsto.comp hy
    have heq : (fun k ↦ (φ (u (σ k))).toReal) =
        (fun k ↦ (g (x (σ k + 1))).toReal + h (x (σ k + 1))) :=
      funext fun k ↦ heval _ (hgfinite _)
    rw [heq, heval z hgz]
    exact hgv.add hhv
  obtain ⟨henergy, _, hsum, z, hz, hlim, hzero⟩ :=
    subdiffKL_critical_convergence_of_compact_descent (x := u) (ξ := ξ) hK
      (Eventually.of_forall fun n ↦ hxinK (n + 1)) ha hb
      (fun n ↦ (hdata n).2.2.1)
      (fun n ↦ hdec (n + 1))
      (fun n ↦ by
        simpa only [u, dist_eq_norm, norm_sub_rev] using (hdata (n + 1)).2.2.2.1)
      hseq hkl
  obtain ⟨c, hc, hconst⟩ := henergy
  have hcz : c = (φ z).toReal := by
    change c = (g z + (h z : EReal)).toReal
    rw [hconst z hz, EReal.toReal_coe]
  have hsumx : Summable (fun n ↦ dist (x n) (x (n + 1))) :=
    (summable_nat_add_iff 1).mp hsum
  have hlimx : Tendsto x atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mp hlim
  have hzK : z ∈ K := hK.isClosed.mem_of_tendsto hlimx (Eventually.of_forall hxinK)
  refine ⟨x, j, hx, fun n ↦ (hdata n).1, hsumx, z, hzK, hlimx, hzero, ?_⟩
  change Tendsto e atTop (𝓝 (φ z).toReal)
  rw [← hcz]
  exact (tendsto_add_atTop_iff_nat 1).mp hc

end OptimizationDynamics
