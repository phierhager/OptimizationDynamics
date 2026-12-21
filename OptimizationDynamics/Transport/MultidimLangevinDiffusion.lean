/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.MultidimLangevinSDE
import OptimizationDynamics.Transport.ContinuousPropagationOfChaos
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Transport.MultidimWiener
import OptimizationDynamics.Probability.BrownianMotion

/-!
# Multidimensional overdamped Langevin diffusion and `W₂` semigroup contraction (`23.18`)

For arbitrary dimension `d : ℕ` and any `C¹` `m`-strongly convex, `L`-smooth potential
`U : EuclideanSpace ℝ (Fin d) → ℝ` with gradient `gradU` (`IsStronglyConvexSmooth U gradU m L`):

* `multidimLangevin_sde_and_unique` (`[brownian2026]`): pathwise continuity, almost-sure SDE
  satisfaction, and pathwise uniqueness over `WienerPath d`.
* `multidimLangevin_synchronous_contraction`: pathwise Bakry–Émery contraction
  `‖X_t^{x₀}(ω) - X_t^{y₀}(ω)‖ ≤ exp(-m t) ‖x₀ - y₀‖`.
* `multidimLangevinKernel_comp` (`[brownian2026]`): exact Chapman–Kolmogorov semigroup
  `P_{t₂} ∘ₖ P_{t₁} = P_{t₁ + t₂}`.
* `multidimLangevin_wasserstein_two_contraction` (`[durmusmoulines2019]`): exponential `W₂`
  contraction `W₂(P_t μ, P_t ν) ≤ exp(-m t) W₂(μ, ν)` on `P₂(ℝ^d)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

variable {d : ℕ}

/-! ### 3. Constructed multidimensional Langevin diffusion and synchronous contraction -/

/-- Constructed multidimensional overdamped Langevin diffusion driven by `ω : WienerPath d`. -/
def multidimLangevinPath (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : WienerPath d) :
    EuclideanSpace ℝ (Fin d) :=
  globalLangevinSol gradU L x₀ (langevinDriving d ω) t

lemma multidimWienerMeasure_ae_zero (d : ℕ) :
    ∀ᵐ ω ∂multidimWienerMeasure d, ∀ i : Fin d, ω i 0 = 0 := by
  have hi (i : Fin d) : ∀ᵐ ω ∂multidimWienerMeasure d, ω i 0 = 0 := by
    have h1 := isBrownianReal_wienerMeasure.eval_zero_ae_eq_zero
    have hmp : MeasurePreserving (fun ω : WienerPath d ↦ ω i) (multidimWienerMeasure d)
        wienerMeasure := MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
    exact hmp.quasiMeasurePreserving.ae h1
  exact ae_all_iff.mpr hi

lemma continuous_multidimLangevinPath
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : WienerPath d) :
    Continuous (fun t : ℝ≥0 ↦ multidimLangevinPath gradU L x₀ t ω) :=
  globalLangevinSol_continuous hU.hL_pos.le hU.lip x₀ (langevinDriving d ω)

/-- Piecewise-linear hat-basis interpolation on the uniform grid `j * δ / (n + 1)` of `[0, δ]`. -/
private def pwlHat (n : ℕ) (τ : ℝ) (j : Fin (n + 2)) : ℝ :=
  max 0 (1 - |τ - (j : ℝ)|)

private lemma pwlHat_nonneg (n : ℕ) (τ : ℝ) (j : Fin (n + 2)) : 0 ≤ pwlHat n τ j :=
  le_max_left _ _

private lemma pwlHat_eq_zero_of_abs_ge (n : ℕ) (τ : ℝ) (j : Fin (n + 2))
    (h : 1 ≤ |τ - (j : ℝ)|) : pwlHat n τ j = 0 :=
  max_eq_left (sub_nonpos.mpr h)

private lemma pwlHat_sum_eq_one (n : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ (n + 1 : ℝ)) :
    ∑ j : Fin (n + 2), pwlHat n τ j = 1 := by
  by_cases htop : τ = (n + 1 : ℝ)
  · subst htop
    have : ∀ j : Fin (n + 2), pwlHat n (n + 1 : ℝ) j =
        if j = Fin.last (n + 1) then 1 else 0 := by
      intro j
      by_cases hj : j = Fin.last (n + 1)
      · subst hj; simp [pwlHat, Fin.last]
      · simp only [hj, ↓reduceIte]
        have hjlt : j.1 ≤ n := by
          have : j.1 < n + 2 := j.2
          have : j.1 ≠ n + 1 := fun h ↦ hj (Fin.ext h)
          omega
        refine pwlHat_eq_zero_of_abs_ge n _ j ?_
        have hcast : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjlt
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp [this]
  · have hlt : τ < (n + 1 : ℝ) := lt_of_le_of_ne hτ1 htop
    let k : ℕ := ⌊τ⌋₊
    have hk_le : k ≤ n := by
      have : k < n + 1 := (Nat.floor_lt hτ0).mpr (by push_cast; exact hlt)
      omega
    have hk0 : (k : ℝ) ≤ τ := Nat.floor_le hτ0
    have hk1 : τ < (k : ℝ) + 1 := Nat.lt_floor_add_one τ
    let j0 : Fin (n + 2) := ⟨k, by omega⟩
    let j1 : Fin (n + 2) := ⟨k + 1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    have hzero : ∀ j : Fin (n + 2), j ≠ j0 → j ≠ j1 → pwlHat n τ j = 0 := by
      intro j h0 h1
      have hne0 : j.1 ≠ k := fun h ↦ h0 (Fin.ext h)
      have hne1 : j.1 ≠ k + 1 := fun h ↦ h1 (Fin.ext h)
      refine pwlHat_eq_zero_of_abs_ge n τ j ?_
      by_cases hlt_j : j.1 < k
      · have hle : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt_j
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hge : k + 2 ≤ j.1 := by omega
        have hgeR : (k : ℝ) + 2 ≤ (j.1 : ℝ) := by exact_mod_cast hge
        rw [abs_of_neg (by linarith)]; linarith
    have hsum : ∑ j : Fin (n + 2), pwlHat n τ j = pwlHat n τ j0 + pwlHat n τ j1 := by
      have := Finset.add_sum_erase Finset.univ (pwlHat n τ) (Finset.mem_univ j0)
      rw [← this]
      have hmem1 : j1 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ _⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase j0) (pwlHat n τ) hmem1
      rw [← h2]
      have hrest : ∑ x ∈ (Finset.univ.erase j0).erase j1, pwlHat n τ x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          hzero x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
      rw [hrest, add_zero]
    rw [hsum]
    have hval0 : pwlHat n τ j0 = 1 - (τ - (k : ℝ)) := by
      dsimp [pwlHat, j0]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have hval1 : pwlHat n τ j1 = τ - (k : ℝ) := by
      dsimp [pwlHat, j1]
      push_cast
      rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
      ring
    linarith

private def pwlInterp (δ : ℝ) (_hδ : 0 < δ) (n : ℕ)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    C(Set.Icc (0 : ℝ) δ, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s ↦ ∑ j : Fin (n + 2), pwlHat n ((n + 1 : ℝ) * s.1 / δ) j • v j, by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hc : Continuous (fun s : Set.Icc (0 : ℝ) δ ↦ pwlHat n ((n + 1 : ℝ) * s.1 / δ) j) :=
      continuous_const.max (continuous_const.sub
        (((continuous_const.mul continuous_subtype_val).div_const δ).sub continuous_const).abs)
    exact hc.smul continuous_const⟩

private lemma continuous_pwlInterp (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Continuous (pwlInterp (d := d) δ hδ n) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : (Fin (n + 2) → EuclideanSpace ℝ (Fin d)) × Set.Icc (0 : ℝ) δ ↦
    ∑ j : Fin (n + 2), pwlHat n ((n + 1 : ℝ) * p.2.1 / δ) j • p.1 j)
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hc : Continuous (fun p : (Fin (n + 2) → EuclideanSpace ℝ (Fin d)) × Set.Icc (0 : ℝ) δ ↦
      pwlHat n ((n + 1 : ℝ) * p.2.1 / δ) j) :=
    continuous_const.max (continuous_const.sub
      (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).div_const δ).sub
        continuous_const).abs)
  exact hc.smul ((continuous_apply j).comp continuous_fst)

private lemma pwlInterp_dist_le (δ : ℝ) (hδ : 0 < δ) (w : C(Set.Icc (0 : ℝ) δ,
    EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (huc : ∀ s₁ s₂ : Set.Icc (0 : ℝ) δ, |s₁.1 - s₂.1| ≤ δ / (n + 1 : ℝ) → ‖w s₁ - w s₂‖ ≤ ε) :
    dist (pwlInterp δ hδ n fun j ↦
      w ⟨(j.1 : ℝ) * δ / (n + 1 : ℝ),
        ⟨by positivity, by
          have hj : (j.1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          nlinarith⟩⟩) w ≤ ε := by
  refine ContinuousMap.dist_le hε |>.mpr fun s ↦ ?_
  rw [dist_eq_norm]
  set τ : ℝ := (n + 1 : ℝ) * s.1 / δ
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg (by positivity) s.2.1) hδ.le
  have hτ1 : τ ≤ (n + 1 : ℝ) := by
    rw [div_le_iff₀ hδ]
    nlinarith [s.2.2]
  have hsum1 : ∑ j : Fin (n + 2), pwlHat n τ j = 1 := pwlHat_sum_eq_one n hτ0 hτ1
  let pt (j : Fin (n + 2)) : Set.Icc (0 : ℝ) δ :=
    ⟨(j.1 : ℝ) * δ / (n + 1 : ℝ),
      ⟨by positivity, by
        have hj : (j.1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        nlinarith⟩⟩
  have hdiff : (pwlInterp δ hδ n (fun j ↦ w (pt j))) s - w s =
      ∑ j : Fin (n + 2), pwlHat n τ j • (w (pt j) - w s) := by
    have hws : w s = ∑ j : Fin (n + 2), pwlHat n τ j • w s := by
      rw [← Finset.sum_smul, hsum1, one_smul]
    change (∑ j : Fin (n + 2), pwlHat n τ j • w (pt j)) - w s = _
    conv_lhs => rw [hws]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  calc ‖∑ j : Fin (n + 2), pwlHat n τ j • (w (pt j) - w s)‖
      ≤ ∑ j : Fin (n + 2), ‖pwlHat n τ j • (w (pt j) - w s)‖ := norm_sum_le _ _
    _ = ∑ j : Fin (n + 2), pwlHat n τ j * ‖w (pt j) - w s‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (pwlHat_nonneg n τ j)]
    _ ≤ ∑ j : Fin (n + 2), pwlHat n τ j * ε := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hfar : 1 ≤ |τ - (j.1 : ℝ)|
        · rw [pwlHat_eq_zero_of_abs_ge n τ j hfar, zero_mul, zero_mul]
        · push Not at hfar
          refine mul_le_mul_of_nonneg_left (huc (pt j) s ?_) (pwlHat_nonneg n τ j)
          have heq : (pt j).1 - s.1 = (δ / (n + 1 : ℝ)) * ((j.1 : ℝ) - τ) := by
            dsimp [pt, τ]; field_simp
          rw [heq, abs_mul, abs_of_pos (div_pos hδ (by positivity)), abs_sub_comm]
          calc δ / (n + 1 : ℝ) * |τ - (j.1 : ℝ)| ≤ δ / (n + 1 : ℝ) * 1 := by
                exact mul_le_mul_of_nonneg_left hfar.le (div_pos hδ (by positivity)).le
            _ = δ / (n + 1 : ℝ) := mul_one _
    _ = (∑ j : Fin (n + 2), pwlHat n τ j) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [hsum1, one_mul]

private lemma tendsto_pwlInterp (δ : ℝ) (hδ : 0 < δ)
    (w : C(Set.Icc (0 : ℝ) δ, EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n : ℕ ↦ pwlInterp δ hδ n fun j ↦
      w ⟨(j.1 : ℝ) * δ / (n + 1 : ℝ),
        ⟨by positivity, by
          have hj : (j.1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          nlinarith⟩⟩) atTop (𝓝 w) := by
  have : CompactSpace (Set.Icc (0 : ℝ) δ) := isCompact_iff_compactSpace.mp isCompact_Icc
  have huc := CompactSpace.uniformContinuous_of_continuous w.continuous
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_le : δ / ((n : ℝ) + 1) < η := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h1 : δ < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (le_trans hn (Nat.le_succ n))
    nlinarith
  have hd := pwlInterp_dist_le δ hδ w (half_pos hε).le n fun s₁ s₂ h12 ↦ by
    have : dist s₁ s₂ < η := lt_of_le_of_lt h12 hn_le
    exact (hmod this).le
  linarith

private lemma blockDrive_langevin_apply (L : ℝ) (k : ℕ)
    (s : Set.Icc (0 : ℝ) (picardStep L : ℝ)) (ω : WienerPath d) :
    blockDrive L k (langevinDriving d ω) s =
      Real.sqrt 2 • stdBrownian d (k • picardStep L + s.1.toNNReal) ω -
        Real.sqrt 2 • stdBrownian d (k • picardStep L) ω := rfl

private lemma measurable_picardLocalSol_blockDrive
    {α : Type*} [MeasurableSpace α]
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (f : α → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (g : α → WienerPath d) (hg : Measurable g)
    (k : ℕ) (s : Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    Measurable (fun a ↦ picardLocalSol gradU L (f a)
      (blockDrive L k (langevinDriving d (g a))) s) := by
  have hδ : 0 < (picardStep L : ℝ) := picardStep_pos L
  let grid (n : ℕ) (j : Fin (n + 2)) : Set.Icc (0 : ℝ) (picardStep L : ℝ) :=
    ⟨(j.1 : ℝ) * (picardStep L : ℝ) / (n + 1 : ℝ),
      ⟨by positivity, by
        have hj : (j.1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        nlinarith⟩⟩
  let φ (n : ℕ) :
      EuclideanSpace ℝ (Fin d) × (Fin (n + 2) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
    fun q ↦ picardLocalSol gradU L q.1 (pwlInterp (picardStep L : ℝ) hδ n q.2) s
  have hφ_cont (n : ℕ) : Continuous (φ n) := by
    refine Metric.continuous_iff.mpr fun q ε hε ↦ ?_
    have hpc := continuous_pwlInterp (d := d) (picardStep L : ℝ) hδ n
    obtain ⟨η, hη, hmod⟩ := Metric.continuous_iff.mp hpc q.2 (ε / 3) (by positivity)
    refine ⟨min (ε / 3) η, lt_min (by positivity) hη, fun r hrq ↦ ?_⟩
    have h1 : dist r.1 q.1 < ε / 3 := ((le_max_left _ _).trans_lt hrq).trans_le (min_le_left _ _)
    have h2 : dist r.2 q.2 < η := ((le_max_right _ _).trans_lt hrq).trans_le (min_le_right _ _)
    have h3 : dist (pwlInterp (picardStep L : ℝ) hδ n r.2)
        (pwlInterp (picardStep L : ℝ) hδ n q.2) < ε / 3 := hmod r.2 h2
    have hd := picardLocalSol_dist_le hL hlip r.1 q.1
      (pwlInterp (picardStep L : ℝ) hδ n r.2) (pwlInterp (picardStep L : ℝ) hδ n q.2)
    have hev : dist (φ n r) (φ n q) ≤
        dist (picardLocalSol gradU L r.1 (pwlInterp (picardStep L : ℝ) hδ n r.2))
          (picardLocalSol gradU L q.1 (pwlInterp (picardStep L : ℝ) hδ n q.2)) :=
      ContinuousMap.dist_apply_le_dist s
    linarith
  let vec (n : ℕ) (a : α) : Fin (n + 2) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ blockDrive L k (langevinDriving d (g a)) (grid n j)
  have hvec_meas (n : ℕ) : Measurable (vec n) := by
    refine Measurable.of_eval fun j ↦ ?_
    have heq : (fun a : α ↦ vec n a j) = fun a : α ↦
        Real.sqrt 2 • stdBrownian d (k • picardStep L + (grid n j).1.toNNReal) (g a) -
          Real.sqrt 2 • stdBrownian d (k • picardStep L) (g a) := by
      funext a; exact blockDrive_langevin_apply L k (grid n j) (g a)
    rw [heq]
    exact (((measurable_stdBrownian d (k • picardStep L + (grid n j).1.toNNReal)).comp hg
      ).const_smul (Real.sqrt 2)).sub
      (((measurable_stdBrownian d (k • picardStep L)).comp hg).const_smul (Real.sqrt 2))
  have happrox_meas (n : ℕ) : Measurable (fun a : α ↦ φ n (f a, vec n a)) :=
    (hφ_cont n).measurable.comp (hf.prodMk (hvec_meas n))
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun a ↦ ?_)
  have ht := tendsto_pwlInterp (picardStep L : ℝ) hδ (blockDrive L k (langevinDriving d (g a)))
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hwn := hN n hn
  have hd := picardLocalSol_dist_le hL hlip (f a) (f a)
    (pwlInterp (picardStep L : ℝ) hδ n (vec n a))
    (blockDrive L k (langevinDriving d (g a)))
  have hev : dist (φ n (f a, vec n a))
      (picardLocalSol gradU L (f a) (blockDrive L k (langevinDriving d (g a))) s) ≤
      dist (picardLocalSol gradU L (f a) (pwlInterp (picardStep L : ℝ) hδ n (vec n a)))
        (picardLocalSol gradU L (f a) (blockDrive L k (langevinDriving d (g a)))) :=
    ContinuousMap.dist_apply_le_dist s
  simp only [dist_self, mul_zero, zero_add] at hd
  linarith

private lemma measurable_blockDrive_eval {α : Type*} [MeasurableSpace α]
    (L : ℝ) (g : α → WienerPath d) (hg : Measurable g)
    (k : ℕ) (s : Set.Icc (0 : ℝ) (picardStep L : ℝ)) :
    Measurable (fun a ↦ blockDrive L k (langevinDriving d (g a)) s) := by
  have heq : (fun a : α ↦ blockDrive L k (langevinDriving d (g a)) s) = fun a : α ↦
      Real.sqrt 2 • stdBrownian d (k • picardStep L + s.1.toNNReal) (g a) -
        Real.sqrt 2 • stdBrownian d (k • picardStep L) (g a) := by
    funext a; exact blockDrive_langevin_apply L k s (g a)
  rw [heq]
  exact (((measurable_stdBrownian d (k • picardStep L + s.1.toNNReal)).comp hg
    ).const_smul (Real.sqrt 2)).sub
    (((measurable_stdBrownian d (k • picardStep L)).comp hg).const_smul (Real.sqrt 2))

lemma measurable_multidimLangevinPath_pair
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (t : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      multidimLangevinPath gradU L p.1 t p.2) := by
  have hL : 0 ≤ L := hU.hL_pos.le
  have hblock_meas (k : ℕ) : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      globalLangevinBlock gradU L p.1 (langevinDriving d p.2) k) := by
    induction k with
    | zero => exact measurable_fst
    | succ k ih =>
      let tδ : Set.Icc (0 : ℝ) (picardStep L : ℝ) :=
        ⟨(picardStep L : ℝ), ⟨NNReal.coe_nonneg _, le_rfl⟩⟩
      exact (measurable_picardLocalSol_blockDrive hL hU.lip _ ih Prod.snd measurable_snd k tδ).add
        (measurable_blockDrive_eval L Prod.snd measurable_snd k tδ)
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  let sI : Set.Icc (0 : ℝ) (picardStep L : ℝ) := ⟨s, offset_mem_Icc L t⟩
  exact (measurable_picardLocalSol_blockDrive hL hU.lip _ (hblock_meas k) Prod.snd measurable_snd
    k sI).add (measurable_blockDrive_eval L Prod.snd measurable_snd k sI)

lemma measurable_multidimLangevinPath_right
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (t : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω : WienerPath d ↦ multidimLangevinPath gradU L x₀ t ω) := by
  have hL : 0 ≤ L := hU.hL_pos.le
  have hblock_meas (k : ℕ) : Measurable (fun ω : WienerPath d ↦
      globalLangevinBlock gradU L x₀ (langevinDriving d ω) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      let tδ : Set.Icc (0 : ℝ) (picardStep L : ℝ) :=
        ⟨(picardStep L : ℝ), ⟨NNReal.coe_nonneg _, le_rfl⟩⟩
      exact (measurable_picardLocalSol_blockDrive hL hU.lip _ ih id measurable_id k tδ).add
        (measurable_blockDrive_eval L id measurable_id k tδ)
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  let sI : Set.Icc (0 : ℝ) (picardStep L : ℝ) := ⟨s, offset_mem_Icc L t⟩
  exact (measurable_picardLocalSol_blockDrive hL hU.lip _ (hblock_meas k) id measurable_id
    k sI).add (measurable_blockDrive_eval L id measurable_id k sI)

lemma measurable_multidimLangevinPath_comp {α : Type*} [MeasurableSpace α]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (t : ℝ≥0) (f : α → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (g : α → WienerPath d) (hg : Measurable g) :
    Measurable (fun a ↦ multidimLangevinPath gradU L (f a) t (g a)) := by
  have hL : 0 ≤ L := hU.hL_pos.le
  have hblock_meas (k : ℕ) : Measurable (fun a ↦
      globalLangevinBlock gradU L (f a) (langevinDriving d (g a)) k) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      let tδ : Set.Icc (0 : ℝ) (picardStep L : ℝ) :=
        ⟨(picardStep L : ℝ), ⟨NNReal.coe_nonneg _, le_rfl⟩⟩
      exact (measurable_picardLocalSol_blockDrive hL hU.lip _ ih g hg k tδ).add
        (measurable_blockDrive_eval L g hg k tδ)
  let k : ℕ := ⌊(t : ℝ) / (picardStep L : ℝ)⌋₊
  let s : ℝ := (t : ℝ) - (k : ℝ) * (picardStep L : ℝ)
  let sI : Set.Icc (0 : ℝ) (picardStep L : ℝ) := ⟨s, offset_mem_Icc L t⟩
  exact (measurable_picardLocalSol_blockDrive hL hU.lip _ (hblock_meas k) g hg k sI).add
    (measurable_blockDrive_eval L g hg k sI)

/-- **Constructed multidimensional nonquadratic overdamped Langevin SDE and pathwise uniqueness
(23.18).** For any `C¹` `m`-strongly convex, `L`-smooth potential `U` on `ℝ^d`,
`multidimLangevinPath gradU L x₀` has continuous sample paths, satisfies the overdamped Langevin
integral equation `X_t(ω) = x₀ - ∫₀ᵗ ∇U(X_u(ω)) du + √2 B_t(ω)` `multidimWienerMeasure d`-almost
surely at every `t ≥ 0`, and is pathwise unique among all continuous solutions [brownian2026].

Adaptation: differs from [brownian2026] by constructing the multidimensional nonquadratic SDE
solution via step-by-step Picard–Banach contraction and Gronwall uniqueness over the product
canonical Wiener space. -/
@[main_result, cite brownian2026 "Constructed Brownian motion and Wiener measure"
  (relation := adapted)]
theorem multidimLangevin_sde_and_unique
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ ω : WienerPath d, Continuous (fun t : ℝ≥0 ↦ multidimLangevinPath gradU L x₀ t ω)) ∧
    (∀ᵐ ω ∂multidimWienerMeasure d, ∀ t : ℝ≥0,
      multidimLangevinPath gradU L x₀ t ω =
        x₀ - (∫ u in (0 : ℝ)..(t : ℝ), gradU (multidimLangevinPath gradU L x₀ u.toNNReal ω)) +
          Real.sqrt 2 • stdBrownian d t ω) ∧
    (∀ᵐ ω ∂multidimWienerMeasure d,
      ∀ Y : ℝ≥0 → EuclideanSpace ℝ (Fin d), Continuous Y →
        (∀ t : ℝ≥0, Y t =
          x₀ - (∫ u in (0 : ℝ)..(t : ℝ), gradU (Y u.toNNReal)) +
            Real.sqrt 2 • stdBrownian d t ω) →
        ∀ t : ℝ≥0, Y t = multidimLangevinPath gradU L x₀ t ω) := by
  refine ⟨fun ω ↦ continuous_multidimLangevinPath hU x₀ ω, ?_, ?_⟩
  · filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω t
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    exact globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω) hw0 t
  · filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω Y hY heq t
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    exact globalLangevinSol_unique hU.hL_pos.le hU.lip hY
      (continuous_multidimLangevinPath hU x₀ ω)
      heq (fun s ↦ globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω)
        hw0 s) t

/-- **Pathwise Bakry–Émery synchronous coupling contraction.** For any two initial points `x₀, y₀`
driven by the same continuous path `w` (with `w 0 = 0`), the difference satisfies
`‖X_t^{x₀}(w) - X_t^{y₀}(w)‖ ≤ exp(-m t) ‖x₀ - y₀‖` for all `t ≥ 0`. -/
lemma globalLangevinSol_synchronous_contraction
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hw0 : w 0 = 0) (t : ℝ≥0) :
    ‖globalLangevinSol gradU L x₀ w t - globalLangevinSol gradU L y₀ w t‖ ≤
      Real.exp (-m * (t : ℝ)) * ‖x₀ - y₀‖ := by
  let Z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    globalLangevinSol gradU L x₀ w s.toNNReal - globalLangevinSol gradU L y₀ w s.toNNReal
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    gradU (globalLangevinSol gradU L x₀ w s.toNNReal) -
      gradU (globalLangevinSol gradU L y₀ w s.toNNReal)
  have hf_cont : Continuous f := by
    have hlip : Continuous gradU :=
      (continuous_of_lip hU.lip)
    exact (hlip.comp ((globalLangevinSol_continuous hU.hL_pos.le hU.lip x₀ w).comp
      continuous_real_toNNReal)).sub
      (hlip.comp ((globalLangevinSol_continuous hU.hL_pos.le hU.lip y₀ w).comp
        continuous_real_toNNReal))
  have hZ_eq (s : ℝ) (hs : 0 ≤ s) : Z s = (x₀ - y₀) - ∫ u in (0 : ℝ)..s, f u := by
    dsimp [Z, f]
    rw [globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ w hw0 s.toNNReal,
      globalLangevinSol_integral_eq hU.hL_pos.le hU.lip y₀ w hw0 s.toNNReal,
      Real.coe_toNNReal _ hs]
    have h1 : Continuous (fun u : ℝ ↦ gradU (globalLangevinSol gradU L x₀ w u.toNNReal)) :=
      (continuous_of_lip hU.lip).comp
        ((globalLangevinSol_continuous hU.hL_pos.le hU.lip x₀ w).comp continuous_real_toNNReal)
    have h2 : Continuous (fun u : ℝ ↦ gradU (globalLangevinSol gradU L y₀ w u.toNNReal)) :=
      (continuous_of_lip hU.lip).comp
        ((globalLangevinSol_continuous hU.hL_pos.le hU.lip y₀ w).comp continuous_real_toNNReal)
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    abel
  let Zc : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (x₀ - y₀) - ∫ u in (0 : ℝ)..s, f u
  let G : ℝ → ℝ := fun s ↦ Real.exp (2 * m * s) * ‖Zc s‖ ^ 2
  have hZc_deriv (s : ℝ) : HasDerivAt Zc (-f s) s := by
    have hint : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, f u) (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
        hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    convert (hasDerivAt_const s (x₀ - y₀)).sub hint using 1
    simp
  have hG_deriv (s : ℝ) :
      HasDerivAt G (Real.exp (2 * m * s) * (2 * m * ‖Zc s‖ ^ 2 - 2 * ⟪f s, Zc s⟫)) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * m * r)) (Real.exp (2 * m * s) * (2 * m)) s := by
      simpa using HasDerivAt.exp ((hasDerivAt_id s).const_mul (2 * m))
    have hnormsq : HasDerivAt (fun r ↦ ‖Zc r‖ ^ 2) (2 * ⟪Zc s, -f s⟫) s := by
      have h := (hZc_deriv s).inner ℝ (hZc_deriv s)
      convert h using 1
      · funext r; exact (real_inner_self_eq_norm_sq _).symm
      · rw [real_inner_comm (-f s) (Zc s)]; ring
    have hmul := hexp.mul hnormsq
    convert hmul using 1
    rw [inner_neg_right, real_inner_comm (Zc s) (f s)]
    ring
  have hG_anti : AntitoneOn G (Set.Icc 0 (t : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (t : ℝ))
      (fun s _ ↦ (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hG_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (interior_subset hs).1
    have hZeq : Zc s = Z s := (hZ_eq s hs0).symm
    rw [hZeq]
    have hmono := hU.strong_mono (globalLangevinSol gradU L x₀ w s.toNNReal)
      (globalLangevinSol gradU L y₀ w s.toNNReal)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : G (t : ℝ) ≤ G 0 := hG_anti ⟨le_rfl, t.2⟩ ⟨t.2, le_rfl⟩ t.2
  have hG0 : G 0 = ‖x₀ - y₀‖ ^ 2 := by simp [G, Zc]
  have hGt : G (t : ℝ) = Real.exp (2 * m * (t : ℝ)) *
      ‖globalLangevinSol gradU L x₀ w t - globalLangevinSol gradU L y₀ w t‖ ^ 2 := by
    change Real.exp (2 * m * (t : ℝ)) * ‖Zc (t : ℝ)‖ ^ 2 = _
    have hZeq : Zc (t : ℝ) = Z (t : ℝ) := (hZ_eq (t : ℝ) t.2).symm
    rw [hZeq]
    simp [Z]
  rw [hG0, hGt] at hle
  have hsq : ‖globalLangevinSol gradU L x₀ w t - globalLangevinSol gradU L y₀ w t‖ ^ 2 ≤
      (Real.exp (-m * (t : ℝ)) * ‖x₀ - y₀‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc ‖globalLangevinSol gradU L x₀ w t - globalLangevinSol gradU L y₀ w t‖ ^ 2
        = Real.exp (-(2 * m * (t : ℝ))) *
            (Real.exp (2 * m * (t : ℝ)) *
              ‖globalLangevinSol gradU L x₀ w t - globalLangevinSol gradU L y₀ w t‖ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-(2 * m * (t : ℝ))) * ‖x₀ - y₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp ((2 : ℕ) * (-m * (t : ℝ))) * ‖x₀ - y₀‖ ^ 2 := by congr 2; push_cast; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Pathwise synchronous coupling contraction for `multidimLangevinPath`. -/
theorem multidimLangevin_synchronous_contraction
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    ∀ᵐ ω ∂multidimWienerMeasure d,
      ‖multidimLangevinPath gradU L x₀ t ω - multidimLangevinPath gradU L y₀ t ω‖ ≤
        Real.exp (-m * (t : ℝ)) * ‖x₀ - y₀‖ := by
  filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω
  have hw0 : langevinDriving d ω 0 = 0 := by
    ext i; simp [langevinDriving, stdBrownian, hω i]
  exact globalLangevinSol_synchronous_contraction hU x₀ y₀ hw0 t

/-! ### 4. Markov transition semigroup and exponential `W₂` contraction -/

/-- Markov transition kernel `P_t(x₀, ·) = Law(X_t^{x₀})` of the multidimensional Langevin
diffusion. -/
def multidimLangevinKernel (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (t : ℝ≥0) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.randomMap (multidimWienerMeasure d).toProbabilityMeasure
    (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      multidimLangevinPath gradU L p.1 t p.2)

lemma isMarkovKernel_multidimLangevinKernel
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (t : ℝ≥0) :
    IsMarkovKernel (multidimLangevinKernel gradU L t) :=
  Kernel.isMarkovKernel_randomMap _ (measurable_multidimLangevinPath_pair hU t)

lemma multidimLangevinKernel_apply
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (t : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    multidimLangevinKernel gradU L t x₀ =
      (multidimWienerMeasure d).map (fun ω ↦ multidimLangevinPath gradU L x₀ t ω) := by
  rw [multidimLangevinKernel,
    Kernel.randomMap_apply _ (measurable_multidimLangevinPath_pair hU t),
    Measure.coe_toProbabilityMeasure]

/-- `P_0 = Kernel.id`. -/
theorem multidimLangevinKernel_zero
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) :
    multidimLangevinKernel gradU L 0 = Kernel.id := by
  have := isMarkovKernel_multidimLangevinKernel hU 0
  refine Kernel.ext fun x₀ ↦ Measure.ext fun A hA ↦ ?_
  have hmx := measurable_multidimLangevinPath_right hU 0 x₀
  rw [multidimLangevinKernel_apply hU 0 x₀, Measure.map_apply hmx hA, Kernel.id_apply]
  have heq : (fun ω : WienerPath d ↦ multidimLangevinPath gradU L x₀ 0 ω) =ᵐ[
      multidimWienerMeasure d] fun _ ↦ x₀ := by
    filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    have := globalLangevinSol_integral_eq hU.hL_pos.le hU.lip x₀ (langevinDriving d ω) hw0 0
    simpa [multidimLangevinPath, hw0] using this
  have hpre : (fun ω : WienerPath d ↦ multidimLangevinPath gradU L x₀ 0 ω) ⁻¹' A =ᵐ[
      multidimWienerMeasure d] (fun _ : WienerPath d ↦ x₀) ⁻¹' A :=
    Filter.EventuallyEq.preimage heq A
  rw [measure_congr hpre]
  by_cases hx : x₀ ∈ A <;> simp [hx]

/-- **Exact Chapman–Kolmogorov semigroup property of the multidimensional Langevin transition
kernel.** For every `t₁, t₂ : ℝ≥0`, `P_{t₂} ∘ₖ P_{t₁} = P_{t₁ + t₂}` [brownian2026].

Adaptation: differs from [brownian2026] by lifting the 1D weak Markov shift to `WienerPath d`
and applying pathwise uniqueness of `globalLangevinSol`. -/
@[main_result, cite brownian2026 "Constructed Brownian motion and Wiener measure"
  (relation := adapted)]
theorem multidimLangevinKernel_comp
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (t₁ t₂ : ℝ≥0) :
    multidimLangevinKernel gradU L t₂ ∘ₖ multidimLangevinKernel gradU L t₁ =
      multidimLangevinKernel gradU L (t₁ + t₂) := by
  have := isMarkovKernel_multidimLangevinKernel hU t₁
  have := isMarkovKernel_multidimLangevinKernel hU t₂
  have := isMarkovKernel_multidimLangevinKernel hU (t₁ + t₂)
  refine Kernel.ext fun x₀ ↦ Measure.ext fun A hA ↦ ?_
  rw [Kernel.comp_apply, Measure.bind_apply hA (multidimLangevinKernel gradU L t₂).aemeasurable,
    multidimLangevinKernel_apply hU t₁ x₀, multidimLangevinKernel_apply hU (t₁ + t₂) x₀]
  let F : WienerPath d → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ multidimLangevinPath gradU L x₀ t₁ ω
  have hF : Measurable F := measurable_multidimLangevinPath_right hU t₁ x₀
  have hF_ae : (fun ω ↦ F (mdimPathClamp d t₁ ω)) =ᵐ[multidimWienerMeasure d] F := by
    filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    have hwc0 : langevinDriving d (mdimPathClamp d t₁ ω) 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, mdimPathClamp, pathClamp1D, hω i]
    refine globalLangevinSol_eq_of_eq_on_Iic hU.hL_pos.le hU.lip x₀ hwc0 hw0 fun u hu ↦ ?_
    ext i
    simp [langevinDriving, stdBrownian, mdimPathClamp, pathClamp1D, min_eq_left hu]
  have hlaw_pair :
      (multidimWienerMeasure d).map (fun ω ↦ (F ω, mdimPathShift d t₁ ω)) =
        ((multidimWienerMeasure d).map F).prod (multidimWienerMeasure d) := by
    have h1 := multidimWienerMeasure_map_past_shift d t₁ hF
    have hcongr_pair : (fun ω ↦ (F (mdimPathClamp d t₁ ω), mdimPathShift d t₁ ω)) =ᵐ[
        multidimWienerMeasure d] (fun ω ↦ (F ω, mdimPathShift d t₁ ω)) := by
      filter_upwards [hF_ae] with ω hω; simp [hω]
    rw [← Measure.map_congr hcongr_pair, h1, Measure.map_congr hF_ae]
  have hflow_ae :
      (fun ω ↦ multidimLangevinPath gradU L x₀ (t₁ + t₂) ω) =ᵐ[multidimWienerMeasure d]
        (fun ω ↦ multidimLangevinPath gradU L (F ω) t₂ (mdimPathShift d t₁ ω)) := by
    filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    have h := globalLangevinSol_add hU.hL_pos.le hU.lip x₀ (langevinDriving d ω) hw0 t₁ t₂
    refine h.trans ?_
    congr 1
    ext u i
    simp [langevinDriving, stdBrownian, mdimPathShift, pathShift1D]
    ring
  have hcomp_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
      multidimLangevinPath gradU L p.1 t₂ p.2) := measurable_multidimLangevinPath_pair hU t₂
  calc ∫⁻ y, multidimLangevinKernel gradU L t₂ y A ∂((multidimWienerMeasure d).map F)
      = ∫⁻ y, (∫⁻ ω', Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
            (multidimLangevinPath gradU L y t₂ ω') ∂multidimWienerMeasure d)
          ∂((multidimWienerMeasure d).map F) := by
          refine lintegral_congr fun y ↦ ?_
          rw [multidimLangevinKernel_apply hU t₂ y,
            Measure.map_apply (measurable_multidimLangevinPath_right hU t₂ y) hA,
            ← lintegral_indicator_one (measurable_multidimLangevinPath_right hU t₂ y hA)]
          rfl
    _ = ∫⁻ p, Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
            (multidimLangevinPath gradU L p.1 t₂ p.2)
          ∂(((multidimWienerMeasure d).map F).prod (multidimWienerMeasure d)) := by
          symm
          exact MeasureTheory.lintegral_prod _ (by
            exact (measurable_const.indicator hA).comp hcomp_meas |>.aemeasurable)
    _ = ∫⁻ ω, Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
            (multidimLangevinPath gradU L (F ω) t₂ (mdimPathShift d t₁ ω))
          ∂multidimWienerMeasure d := by
          rw [← hlaw_pair,
            MeasureTheory.lintegral_map
              (f := fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
                Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
                  (multidimLangevinPath gradU L p.1 t₂ p.2))
              ((measurable_const.indicator hA).comp hcomp_meas)
              (hF.prodMk (measurable_mdimPathShift d t₁))]
    _ = ∫⁻ ω, Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
            (multidimLangevinPath gradU L x₀ (t₁ + t₂) ω)
          ∂multidimWienerMeasure d := by
          refine lintegral_congr_ae ?_
          filter_upwards [hflow_ae] with ω hω
          rw [hω]
    _ = ((multidimWienerMeasure d).map
          (fun ω ↦ multidimLangevinPath gradU L x₀ (t₁ + t₂) ω)) A := by
          rw [Measure.map_apply (measurable_multidimLangevinPath_right hU (t₁ + t₂) x₀) hA,
            ← lintegral_indicator_one (measurable_multidimLangevinPath_right hU (t₁ + t₂) x₀ hA)]
          rfl

/-- Standalone Gronwall pointwise bound for any continuous solution of the Langevin integral
equation, avoiding unfolding `multidimLangevinPath` inside `intervalIntegral`. -/
private lemma sq_norm_le_of_langevin_integral
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hlip : ∀ x y, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (X B : ℝ → EuclideanSpace ℝ (Fin d))
    (hX_cont : Continuous X) (hB_cont : Continuous B)
    (hsol : ∀ s ∈ Set.Icc (0 : ℝ) T,
      X s = x₀ - (∫ u in (0 : ℝ)..s, gradU (X u)) + Real.sqrt 2 • B s) :
    ‖X T‖ ^ 2 ≤
      (4 * ‖x₀‖ ^ 2 + 4 * ((1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T))) ^ 2) +
        16 * ‖B T‖ ^ 2 +
        (16 * L ^ 2 * Real.exp (2 * L * T) * T) * ∫ u in (0 : ℝ)..T, ‖B u‖ ^ 2 := by
  have hgrad_cont : Continuous gradU := continuous_of_lip hlip
  have hcont_g : Continuous (fun u : ℝ ↦ gradU (X u)) := hgrad_cont.comp hX_cont
  let φ : ℝ → ℝ := fun s ↦ ‖X s - x₀‖
  let g : ℝ → ℝ := fun s ↦ s * ‖gradU x₀‖ + Real.sqrt 2 * ‖B s‖
  have hφ_c : Continuous φ := (hX_cont.sub continuous_const).norm
  have hBn_c : Continuous (fun u : ℝ ↦ ‖B u‖) := hB_cont.norm
  have hgr : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s ≤ g s + L * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have hsub : X s - x₀ = -(∫ u in (0 : ℝ)..s, gradU (X u)) + Real.sqrt 2 • B s := by
      rw [hsol s hs]; abel
    have hint_bd : ‖∫ u in (0 : ℝ)..s, gradU (X u)‖ ≤
        s * ‖gradU x₀‖ + L * ∫ u in (0 : ℝ)..s, φ u := by
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ ‖gradU (X u)‖) volume 0 s :=
        hcont_g.norm.intervalIntegrable (μ := volume) 0 s
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ ‖gradU x₀‖ + L * φ u) volume 0 s :=
        (continuous_const.add (continuous_const.mul hφ_c)).intervalIntegrable (μ := volume) 0 s
      have hpw : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖gradU (X u)‖ ≤ ‖gradU x₀‖ + L * φ u := fun u _ ↦ by
        have htri : ‖gradU (X u)‖ ≤ ‖gradU x₀‖ + ‖gradU (X u) - gradU x₀‖ := by
          have := norm_add_le (gradU x₀) (gradU (X u) - gradU x₀)
          simpa [add_sub_cancel] using this
        have hlipu : ‖gradU (X u) - gradU x₀‖ ≤ L * φ u := hlip (X u) x₀
        linarith
      calc ‖∫ u in (0 : ℝ)..s, gradU (X u)‖
          ≤ ∫ u in (0 : ℝ)..s, ‖gradU (X u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ u in (0 : ℝ)..s, (‖gradU x₀‖ + L * φ u) :=
            intervalIntegral.integral_mono_on hs.1 hi1 hi2 hpw
        _ = s * ‖gradU x₀‖ + L * ∫ u in (0 : ℝ)..s, φ u := by
            rw [intervalIntegral.integral_add
                (f := fun _ : ℝ ↦ ‖gradU x₀‖) (g := fun u : ℝ ↦ L * φ u)
                (continuous_const.intervalIntegrable (μ := volume) 0 s)
                ((continuous_const.mul hφ_c).intervalIntegrable (μ := volume) 0 s),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero,
              intervalIntegral.integral_const_mul]
    calc φ s = ‖-(∫ u in (0 : ℝ)..s, gradU (X u)) + Real.sqrt 2 • B s‖ := by
            dsimp [φ]; rw [hsub]
      _ ≤ ‖-(∫ u in (0 : ℝ)..s, gradU (X u))‖ + ‖Real.sqrt 2 • B s‖ := norm_add_le _ _
      _ = ‖∫ u in (0 : ℝ)..s, gradU (X u)‖ + Real.sqrt 2 * ‖B s‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (s * ‖gradU x₀‖ + L * ∫ u in (0 : ℝ)..s, φ u) + Real.sqrt 2 * ‖B s‖ := by linarith
      _ = g s + L * ∫ u in (0 : ℝ)..s, φ u := by dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    ((continuous_id.mul continuous_const).add (continuous_const.mul hBn_c)).continuousOn
  have hgr_bd := continuous_gronwall_le_exp hT hL hφ_c.continuousOn hg_cont hgr T ⟨hT, le_rfl⟩
  have hI1 : ∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (u * ‖gradU x₀‖) ≤
      T * (Real.exp (L * T) * (T * ‖gradU x₀‖)) := by
    calc ∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (u * ‖gradU x₀‖)
        ≤ ∫ _u in (0 : ℝ)..T, Real.exp (L * T) * (T * ‖gradU x₀‖) := by
          refine intervalIntegral.integral_mono_on hT
            ((by fun_prop : Continuous fun u : ℝ ↦
              Real.exp (L * (T - u)) * (u * ‖gradU x₀‖)).intervalIntegrable (μ := volume) _ _)
            (continuous_const.intervalIntegrable (μ := volume) _ _) fun u hu ↦ ?_
          exact mul_le_mul
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hL))
            (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _))
            (mul_nonneg hu.1 (norm_nonneg _))
            (Real.exp_pos _).le
      _ = T * (Real.exp (L * T) * (T * ‖gradU x₀‖)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hI2 : L * ∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (Real.sqrt 2 * ‖B u‖) ≤
      L * Real.exp (L * T) * Real.sqrt 2 * ∫ u in (0 : ℝ)..T, ‖B u‖ := by
    have hmono : ∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (Real.sqrt 2 * ‖B u‖) ≤
        ∫ u in (0 : ℝ)..T, (Real.exp (L * T) * Real.sqrt 2) * ‖B u‖ := by
      refine intervalIntegral.integral_mono_on hT
        (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (L * (T - u))).mul
          (continuous_const.mul hBn_c)).intervalIntegrable (μ := volume) _ _)
        ((continuous_const.mul hBn_c).intervalIntegrable (μ := volume) _ _) fun u hu ↦ ?_
      rw [mul_assoc]
      gcongr
      linarith [hu.1]
    rw [intervalIntegral.integral_const_mul] at hmono
    calc L * _ ≤ L * ((Real.exp (L * T) * Real.sqrt 2) * ∫ u in (0 : ℝ)..T, ‖B u‖) :=
          mul_le_mul_of_nonneg_left hmono hL
      _ = _ := by ring
  have hcs : (∫ u in (0 : ℝ)..T, ‖B u‖) ^ 2 ≤ T * ∫ u in (0 : ℝ)..T, ‖B u‖ ^ 2 := by
    by_cases hT0 : T = 0
    · simp [hT0]
    · have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      set avg := (∫ u in (0 : ℝ)..T, ‖B u‖) / T
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..T, (‖B u‖ - avg) ^ 2 :=
        intervalIntegral.integral_nonneg hT fun u _ ↦ sq_nonneg _
      have hexp : ∫ u in (0 : ℝ)..T, (‖B u‖ - avg) ^ 2 =
          (∫ u in (0 : ℝ)..T, ‖B u‖ ^ 2) - 2 * avg * (∫ u in (0 : ℝ)..T, ‖B u‖) +
            T * avg ^ 2 := by
        have : (fun u : ℝ ↦ (‖B u‖ - avg) ^ 2) =
            fun u ↦ (‖B u‖ ^ 2 - (2 * avg) * ‖B u‖) + avg ^ 2 := by funext u; ring
        rw [this,
          intervalIntegral.integral_add
            (f := fun u : ℝ ↦ ‖B u‖ ^ 2 - (2 * avg) * ‖B u‖)
            (g := fun _ : ℝ ↦ avg ^ 2)
            (((hBn_c.pow 2).sub (continuous_const.mul hBn_c)).intervalIntegrable (μ := volume) _ _)
            (continuous_const.intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_sub
            (f := fun u : ℝ ↦ ‖B u‖ ^ 2)
            (g := fun u : ℝ ↦ (2 * avg) * ‖B u‖)
            ((hBn_c.pow 2).intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul hBn_c).intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hexp] at hnn
      have : T * avg = ∫ u in (0 : ℝ)..T, ‖B u‖ := mul_div_cancel₀ _ hTp.ne'
      nlinarith [mul_nonneg hTp.le hnn]
  have hg_split : ∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * g u =
      (∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (u * ‖gradU x₀‖)) +
      (∫ u in (0 : ℝ)..T, Real.exp (L * (T - u)) * (Real.sqrt 2 * ‖B u‖)) := by
    have h1 : Continuous (fun u : ℝ ↦ Real.exp (L * (T - u)) * (u * ‖gradU x₀‖)) := by fun_prop
    have h2 : Continuous (fun u : ℝ ↦ Real.exp (L * (T - u)) * (Real.sqrt 2 * ‖B u‖)) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (L * (T - u))).mul
        (continuous_const.mul hBn_c)
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable (μ := volume) _ _)
      (h2.intervalIntegrable (μ := volume) _ _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g]; ring
  have hdrift : T * ‖gradU x₀‖ + L * (T * (Real.exp (L * T) * (T * ‖gradU x₀‖))) ≤
      (1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T)) := by
    have hexp1 : 1 ≤ Real.exp (L * T) := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg hT (norm_nonneg (gradU x₀))]
  have hφ_le : φ T ≤ (1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T)) +
      Real.sqrt 2 * ‖B T‖ + L * Real.exp (L * T) * Real.sqrt 2 * ∫ u in (0 : ℝ)..T, ‖B u‖ := by
    rw [hg_split, mul_add] at hgr_bd
    have h1 := mul_le_mul_of_nonneg_left hI1 hL
    have hgt : g T = T * ‖gradU x₀‖ + Real.sqrt 2 * ‖B T‖ := rfl
    linarith
  have hφ_sq : (φ T) ^ 2 ≤
      2 * ((1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T))) ^ 2 +
      8 * ‖B T‖ ^ 2 +
      8 * L ^ 2 * Real.exp (2 * L * T) * T * ∫ u in (0 : ℝ)..T, ‖B u‖ ^ 2 := by
    set a := (1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T))
    set b := Real.sqrt 2 * ‖B T‖
    set c := L * Real.exp (L * T) * Real.sqrt 2 * ∫ u in (0 : ℝ)..T, ‖B u‖
    have hb_sq : b ^ 2 = 2 * ‖B T‖ ^ 2 := by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hc_sq : c ^ 2 ≤ 2 * L ^ 2 * Real.exp (2 * L * T) * T * ∫ u in (0 : ℝ)..T, ‖B u‖ ^ 2 := by
      dsimp [c]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      have he : (2 : ℕ) * (L * T) = 2 * L * T := by push_cast; ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hcs (show 0 ≤ L ^ 2 * Real.exp (2 * L * T) * 2 by
        positivity)
      linarith
    have h1 : (φ T) ^ 2 ≤ (a + (b + c)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    nlinarith [sq_nonneg (a - (b + c)), sq_nonneg (b - c)]
  have hsq_le : ‖X T‖ ^ 2 ≤ 2 * ‖x₀‖ ^ 2 + 2 * (φ T) ^ 2 := by
    have htri : ‖X T‖ ≤ ‖x₀‖ + φ T := by simpa [φ] using norm_le_insert' (X T) x₀
    nlinarith [sq_nonneg (‖x₀‖ - φ T), norm_nonneg x₀, norm_nonneg (X T)]
  nlinarith [sq_nonneg ‖x₀‖]

/-- Finite second moment of `multidimLangevinPath` at any time `t : ℝ≥0` via Gronwall and
Tonelli. -/
lemma lintegral_edist_sq_langevinPath_lt_top
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    ∫⁻ ω, edist (multidimLangevinPath gradU L x₀ t ω) (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ)
      ∂multidimWienerMeasure d < ∞ := by
  have hL : 0 ≤ L := hU.hL_pos.le
  let T : ℝ := t
  have hT : 0 ≤ T := t.2
  let C0 : ℝ := 4 * ‖x₀‖ ^ 2 + 4 * ((1 + L * T) * (T * ‖gradU x₀‖ * Real.exp (L * T))) ^ 2
  let C1 : ℝ := 16
  let C2 : ℝ := 16 * L ^ 2 * Real.exp (2 * L * T) * T
  have hpt : ∀ᵐ ω ∂multidimWienerMeasure d,
      ‖multidimLangevinPath gradU L x₀ t ω‖ ^ 2 ≤
        C0 + C1 * ‖stdBrownian d t ω‖ ^ 2 +
          C2 * ∫ u in (0 : ℝ)..T, ‖stdBrownian d u.toNNReal ω‖ ^ 2 := by
    filter_upwards [multidimWienerMeasure_ae_zero d] with ω hω
    have hw0 : langevinDriving d ω 0 = 0 := by
      ext i; simp [langevinDriving, stdBrownian, hω i]
    have hbd := sq_norm_le_of_langevin_integral hL hT hU.lip x₀
      (fun u ↦ multidimLangevinPath gradU L x₀ u.toNNReal ω)
      (fun u ↦ stdBrownian d u.toNNReal ω)
      ((continuous_multidimLangevinPath hU x₀ ω).comp continuous_real_toNNReal)
      ((continuous_stdBrownian d ω).comp continuous_real_toNNReal)
      (fun s hs ↦ by
        have hsol := globalLangevinSol_integral_eq hL hU.lip x₀ (langevinDriving d ω) hw0
          s.toNNReal
        dsimp [multidimLangevinPath]
        rw [hsol, Real.coe_toNNReal _ hs.1]
        rfl)
    simpa [C0, C1, C2, T] using hbd
  have hB_swap :
      ∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2)
          ∂volume ∂multidimWienerMeasure d < ∞ := by
    have hmeas : Measurable (fun p : WienerPath d × ℝ ↦
        ENNReal.ofReal (‖stdBrownian d p.2.toNNReal p.1‖ ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp
        (((continuous_norm.pow 2 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2
          ).measurable).comp ?_)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
      refine Measurable.of_eval fun i ↦ ?_
      have hev : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2) :=
        (continuous_eval (X := ℝ≥0) (Y := ℝ)).measurable
      let evalMap : WienerPath d × ℝ → C(ℝ≥0, ℝ) × ℝ≥0 := fun p ↦ (p.1 i, p.2.toNNReal)
      have hmap : Measurable evalMap :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          (continuous_real_toNNReal.measurable.comp measurable_snd)
      exact hev.comp hmap
    rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    have hval (u : ℝ) : ∫⁻ ω, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2)
        ∂multidimWienerMeasure d = ENNReal.ofReal ((d : ℝ) * (u.toNNReal : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_stdBrownian d u.toNNReal)
        (ae_of_all _ fun _ ↦ sq_nonneg _), integral_norm_sq_stdBrownian]
    simp_rw [hval]
    calc ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((d : ℝ) * (u.toNNReal : ℝ)) ∂volume
        ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((d : ℝ) * T) ∂volume := by
          refine setLIntegral_mono (by fun_prop) fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_toNNReal _ hu.1.le]
          gcongr; exact hu.2
      _ = ENNReal.ofReal ((d : ℝ) * T) * ENNReal.ofReal T := by
          rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hBt_lt : ∫⁻ ω, ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2) ∂multidimWienerMeasure d < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_stdBrownian d t)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hpt_enn : ∀ᵐ ω ∂multidimWienerMeasure d,
      edist (multidimLangevinPath gradU L x₀ t ω) (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C0 +
          ENNReal.ofReal C1 * ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2) +
          ENNReal.ofReal C2 *
            ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2)
              ∂volume := by
    filter_upwards [hpt] with ω hω
    have hB_cont : Continuous (fun u : ℝ ↦ ‖stdBrownian d u.toNNReal ω‖ ^ 2) :=
      ((continuous_stdBrownian d ω).comp continuous_real_toNNReal).norm.pow 2
    have hI_eq : ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖stdBrownian d u.toNNReal ω‖ ^ 2) =
        ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2) ∂volume := by
      rw [intervalIntegral.integral_of_le hT,
        ofReal_integral_eq_lintegral_ofReal
          (hB_cont.intervalIntegrable (μ := volume) 0 T).1
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp only [edist_dist, dist_eq_norm, sub_zero, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc ENNReal.ofReal (‖multidimLangevinPath gradU L x₀ t ω‖ ^ 2)
        ≤ ENNReal.ofReal (C0 + C1 * ‖stdBrownian d t ω‖ ^ 2 +
            C2 * ∫ u in (0 : ℝ)..T, ‖stdBrownian d u.toNNReal ω‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal hω
      _ = ENNReal.ofReal C0 +
            ENNReal.ofReal C1 * ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2) +
            ENNReal.ofReal C2 *
              ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖stdBrownian d u.toNNReal ω‖ ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
                (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = _ := by rw [hI_eq]
  have hmeas_int : Measurable (fun ω : WienerPath d ↦
      ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2) ∂volume) := by
    have hmeas : Measurable (fun p : WienerPath d × ℝ ↦
        ENNReal.ofReal (‖stdBrownian d p.2.toNNReal p.1‖ ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp
        (((continuous_norm.pow 2 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2
          ).measurable).comp ?_)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
      refine Measurable.of_eval fun i ↦ ?_
      have hev : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2) :=
        (continuous_eval (X := ℝ≥0) (Y := ℝ)).measurable
      let evalMap : WienerPath d × ℝ → C(ℝ≥0, ℝ) × ℝ≥0 := fun p ↦ (p.1 i, p.2.toNNReal)
      have hmap : Measurable evalMap :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          (continuous_real_toNNReal.measurable.comp measurable_snd)
      exact hev.comp hmap
    exact hmeas.lintegral_prod_right'
  have hm_Bt : Measurable (fun ω : WienerPath d ↦ ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow 2 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2
        ).measurable).comp (measurable_stdBrownian d t))
  calc ∫⁻ ω, edist (multidimLangevinPath gradU L x₀ t ω) (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ)
          ∂multidimWienerMeasure d
      ≤ ∫⁻ ω, (ENNReal.ofReal C0 +
          ENNReal.ofReal C1 * ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2) +
          ENNReal.ofReal C2 *
            ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2)
              ∂volume) ∂multidimWienerMeasure d := lintegral_mono_ae hpt_enn
    _ = ENNReal.ofReal C0 +
          ENNReal.ofReal C1 *
            (∫⁻ ω, ENNReal.ofReal (‖stdBrownian d t ω‖ ^ 2) ∂multidimWienerMeasure d) +
          ENNReal.ofReal C2 *
            (∫⁻ ω, ∫⁻ u in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖stdBrownian d u.toNNReal ω‖ ^ 2)
              ∂volume ∂multidimWienerMeasure d) := by
          rw [lintegral_add_right _ (hmeas_int.const_mul _),
            lintegral_add_left measurable_const,
            MeasureTheory.lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hm_Bt,
            lintegral_const_mul _ hmeas_int]
    _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBt_lt⟩,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_swap⟩

/-- Pushforward of `μ ∈ P₂(ℝ^d)` under `multidimLangevinKernel gradU L t`. -/
def multidimLangevinPush
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (t : ℝ≥0) (μ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) :=
  have := isMarkovKernel_multidimLangevinKernel hU t
  ⟨Kernel.probabilityPush (multidimLangevinKernel gradU L t) μ.toProbabilityMeasure, by
    change ∫⁻ y, edist y 0 ^ (2 : ℝ) ∂(multidimLangevinKernel gradU L t ∘ₘ (μ.toProbabilityMeasure :
      Measure _)) < ∞
    have hed2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0 ^ (2 : ℝ)) :=
      (continuous_id.edist continuous_const).measurable.pow_const _
    rw [Measure.lintegral_bind (multidimLangevinKernel gradU L t).aemeasurable hed2.aemeasurable]
    have hstep (x : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ y, edist y 0 ^ (2 : ℝ) ∂multidimLangevinKernel gradU L t x ≤
          2 * edist x 0 ^ (2 : ℝ) +
            2 * ∫⁻ ω, edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ)
              ∂multidimWienerMeasure d := by
      have hmx := measurable_multidimLangevinPath_right hU t x
      rw [multidimLangevinKernel_apply hU t x, MeasureTheory.lintegral_map hed2 hmx]
      calc ∫⁻ ω, edist (multidimLangevinPath gradU L x t ω) 0 ^ (2 : ℝ) ∂multidimWienerMeasure d
          ≤ ∫⁻ ω, (2 * edist x 0 ^ (2 : ℝ) +
              2 * edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ))
              ∂multidimWienerMeasure d := by
            refine lintegral_mono_ae ?_
            filter_upwards [multidimLangevin_synchronous_contraction hU x 0 t] with ω hω
            simp only [edist_dist, dist_eq_norm, sub_zero, ENNReal.rpow_two]
            have hexp1 : Real.exp (-m * (t : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hU.hm_pos, NNReal.coe_nonneg t])
            have hnorm : ‖multidimLangevinPath gradU L x t ω‖ ≤
                ‖x‖ + ‖multidimLangevinPath gradU L 0 t ω‖ := by
              have h1 := norm_le_insert' (multidimLangevinPath gradU L x t ω)
                (multidimLangevinPath gradU L 0 t ω)
              have h2 : ‖multidimLangevinPath gradU L x t ω -
                  multidimLangevinPath gradU L 0 t ω‖ ≤ ‖x‖ := by
                calc _ ≤ Real.exp (-m * (t : ℝ)) * ‖x - 0‖ := hω
                  _ = Real.exp (-m * (t : ℝ)) * ‖x‖ := by simp
                  _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
                  _ = ‖x‖ := one_mul _
              linarith
            have hsq : ‖multidimLangevinPath gradU L x t ω‖ ^ 2 ≤
                2 * ‖x‖ ^ 2 + 2 * ‖multidimLangevinPath gradU L 0 t ω‖ ^ 2 := by
              nlinarith [sq_nonneg (‖x‖ - ‖multidimLangevinPath gradU L 0 t ω‖),
                norm_nonneg (multidimLangevinPath gradU L x t ω)]
            calc ENNReal.ofReal ‖multidimLangevinPath gradU L x t ω‖ ^ (2 : ℕ)
                = ENNReal.ofReal (‖multidimLangevinPath gradU L x t ω‖ ^ 2) :=
                  (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
              _ ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖multidimLangevinPath gradU L 0 t ω‖ ^ 2) :=
                  ENNReal.ofReal_le_ofReal hsq
              _ = 2 * ENNReal.ofReal ‖x‖ ^ (2 : ℕ) +
                    2 * ENNReal.ofReal ‖multidimLangevinPath gradU L 0 t ω‖ ^ (2 : ℕ) := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity),
                    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                    ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.ofReal_pow (norm_nonneg _) 2]
                  norm_num
        _ = 2 * edist x 0 ^ (2 : ℝ) +
              2 * ∫⁻ ω, edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ)
                ∂multidimWienerMeasure d := by
            rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
              measure_univ, mul_one,
              lintegral_const_mul (μ := multidimWienerMeasure d) (2 : ℝ≥0∞)
                (f := fun ω ↦ edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ))
                (hed2.comp (measurable_multidimLangevinPath_right hU t 0))]
    have h0_lt := lintegral_edist_sq_langevinPath_lt_top hU 0 t
    have hμ_lt : ∫⁻ x : EuclideanSpace ℝ (Fin d),
        edist x 0 ^ (2 : ℝ) ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) < ∞ :=
      μ.2
    calc ∫⁻ x, ∫⁻ y, edist y 0 ^ (2 : ℝ) ∂multidimLangevinKernel gradU L t x
            ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫⁻ x, (2 * edist x 0 ^ (2 : ℝ) +
            2 * ∫⁻ ω, edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ)
              ∂multidimWienerMeasure d)
            ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) :=
            lintegral_mono hstep
      _ = 2 * (∫⁻ x, edist x 0 ^ (2 : ℝ)
            ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) +
            2 * ∫⁻ ω, edist (multidimLangevinPath gradU L 0 t ω) 0 ^ (2 : ℝ)
              ∂multidimWienerMeasure d := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul
                (μ := (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) (2 : ℝ≥0∞)
                (f := fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ (2 : ℝ)) hed2,
              MeasureTheory.lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) hμ_lt, ENNReal.mul_lt_top (by norm_num) h0_lt⟩⟩

/-- **Exponential `W₂` contraction of the multidimensional nonquadratic Langevin semigroup.**
For every `t ≥ 0` and all `μ, ν ∈ P₂(ℝ^d)`,
`W₂(P_t μ, P_t ν) ≤ exp(-m t) * W₂(μ, ν)` [durmusmoulines2019].

Adaptation: differs from [durmusmoulines2019] by deriving the continuous-time contraction
directly from the pathwise Bakry–Émery synchronous coupling on `WienerPath d`. -/
@[main_result, cite durmusmoulines2019 "Section 2" (relation := adapted)]
theorem multidimLangevin_wasserstein_two_contraction [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (t : ℝ≥0)
    (μ ν : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d))) :
    dist (multidimLangevinPush hU t μ) (multidimLangevinPush hU t ν) ≤
      Real.exp (-m * (t : ℝ)) * dist μ ν := by
  have h1 := WassersteinPProbability.dist_rpow_eq_cost (multidimLangevinPush hU t μ)
    (multidimLangevinPush hU t ν)
  have h2 := WassersteinPProbability.dist_rpow_eq_cost μ ν
  have hcost : wassersteinPCost 2
      ((multidimLangevinPush hU t μ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
      ((multidimLangevinPush hU t ν).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Real.exp (-m * (t : ℝ)) ^ 2) *
        wassersteinPCost 2 (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
    set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-m * (t : ℝ)) ^ 2)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hstep (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (hγ : IsCoupling γ (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))) :
        wassersteinPCost 2
          ((multidimLangevinPush hU t μ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          ((multidimLangevinPush hU t ν).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          ≤ c * ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γ := by
      let K := multidimLangevinKernel gradU L t
      let mapP : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × WienerPath d →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
        fun p ↦ (multidimLangevinPath gradU L p.1.1 t p.2,
                 multidimLangevinPath gradU L p.1.2 t p.2)
      let P := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × WienerPath d
      have hmap1 : Measurable (fun p : P ↦ multidimLangevinPath gradU L p.1.1 t p.2) :=
        measurable_multidimLangevinPath_comp hU t (fun p : P ↦ p.1.1)
          (measurable_fst.comp measurable_fst) (fun p : P ↦ p.2) measurable_snd
      have hmap2 : Measurable (fun p : P ↦ multidimLangevinPath gradU L p.1.2 t p.2) :=
        measurable_multidimLangevinPath_comp hU t (fun p : P ↦ p.1.2)
          (measurable_snd.comp measurable_fst) (fun p : P ↦ p.2) measurable_snd
      have hmapP : Measurable mapP := hmap1.prodMk hmap2
      have hpairM : Measurable (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
          multidimLangevinPath gradU L p.1 t p.2) := measurable_multidimLangevinPath_pair hU t
      have hed2_pair : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist z.1 z.2 ^ (2 : ℝ)) :=
        (continuous_fst.edist continuous_snd).measurable.pow_const _
      let : IsProbabilityMeasure γ := by
        constructor
        have := congrArg (fun ρ : Measure _ ↦ ρ Set.univ) hγ.1
        simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
      let coup := (γ.prod (multidimWienerMeasure d)).map mapP
      have hfst : coup.map Prod.fst =
          ((multidimLangevinPush hU t μ).toProbabilityMeasure : Measure _) := by
        change ((γ.prod (multidimWienerMeasure d)).map mapP).map Prod.fst =
          K ∘ₘ (μ.toProbabilityMeasure : Measure _)
        rw [Measure.map_map measurable_fst hmapP]
        have hcomp : Prod.fst ∘ mapP =
            (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
              multidimLangevinPath gradU L p.1 t p.2) ∘ Prod.map Prod.fst id := rfl
        rw [hcomp, ← Measure.map_map hpairM (measurable_fst.prodMap measurable_id),
          ← Measure.map_prod_map _ _ measurable_fst measurable_id, hγ.1, Measure.map_id]
        ext A hA
        rw [Measure.bind_apply hA K.aemeasurable,
          Measure.map_apply hpairM hA, Measure.prod_apply (hpairM hA)]
        refine lintegral_congr fun x ↦ ?_
        rw [multidimLangevinKernel_apply hU t x,
          Measure.map_apply (measurable_multidimLangevinPath_right hU t x) hA]
        rfl
      have hsnd : coup.map Prod.snd =
          ((multidimLangevinPush hU t ν).toProbabilityMeasure : Measure _) := by
        change ((γ.prod (multidimWienerMeasure d)).map mapP).map Prod.snd =
          K ∘ₘ (ν.toProbabilityMeasure : Measure _)
        rw [Measure.map_map measurable_snd hmapP]
        have hcomp : Prod.snd ∘ mapP =
            (fun p : EuclideanSpace ℝ (Fin d) × WienerPath d ↦
              multidimLangevinPath gradU L p.1 t p.2) ∘ Prod.map Prod.snd id := rfl
        rw [hcomp, ← Measure.map_map hpairM (measurable_snd.prodMap measurable_id),
          ← Measure.map_prod_map _ _ measurable_snd measurable_id, hγ.2, Measure.map_id]
        ext A hA
        rw [Measure.bind_apply hA K.aemeasurable,
          Measure.map_apply hpairM hA, Measure.prod_apply (hpairM hA)]
        refine lintegral_congr fun x ↦ ?_
        rw [multidimLangevinKernel_apply hU t x,
          Measure.map_apply (measurable_multidimLangevinPath_right hU t x) hA]
        rfl
      calc wassersteinPCost 2 _ _
          ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂coup := wassersteinPCost_le_lintegral ⟨hfst, hsnd⟩
        _ = ∫⁻ p, edist (mapP p).1 (mapP p).2 ^ (2 : ℝ) ∂(γ.prod (multidimWienerMeasure d)) :=
            MeasureTheory.lintegral_map hed2_pair hmapP
        _ = ∫⁻ q, (∫⁻ ω, edist (multidimLangevinPath gradU L q.1 t ω)
                (multidimLangevinPath gradU L q.2 t ω) ^ (2 : ℝ) ∂multidimWienerMeasure d) ∂γ :=
            MeasureTheory.lintegral_prod _ (hed2_pair.comp hmapP).aemeasurable
        _ ≤ ∫⁻ q, c * edist q.1 q.2 ^ (2 : ℝ) ∂γ := by
            refine lintegral_mono fun q ↦ ?_
            calc ∫⁻ ω, edist (multidimLangevinPath gradU L q.1 t ω)
                    (multidimLangevinPath gradU L q.2 t ω) ^ (2 : ℝ) ∂multidimWienerMeasure d
                ≤ ∫⁻ _ω, c * edist q.1 q.2 ^ (2 : ℝ) ∂multidimWienerMeasure d := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [multidimLangevin_synchronous_contraction hU q.1 q.2 t] with ω hω
                  simp only [edist_dist, dist_eq_norm, ENNReal.rpow_two, c,
                    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
                    ← mul_pow]
                  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hω 2)
              _ = c * edist q.1 q.2 ^ (2 : ℝ) := by
                  simp [MeasureTheory.lintegral_const, measure_univ]
        _ = c * ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γ :=
            lintegral_const_mul _ hed2_pair
    have hinv : c⁻¹ * wassersteinPCost 2
        ((multidimLangevinPush hU t μ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        ((multidimLangevinPush hU t ν).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ wassersteinPCost 2 (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
            (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      calc c⁻¹ * wassersteinPCost 2 _ _
          ≤ c⁻¹ * (c * ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γ) :=
            mul_le_mul_of_nonneg_left (hstep γ hγ) (zero_le)
        _ = ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    calc wassersteinPCost 2 _ _
        = c * (c⁻¹ * wassersteinPCost 2 _ _) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
      _ ≤ c * wassersteinPCost 2 _ _ := mul_le_mul_of_nonneg_left hinv (zero_le)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (WassersteinPProbability.wassersteinPCost_lt_top (by norm_num) μ.2 ν.2).ne) hcost
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← h1, ← h2] at hreal
  simp only [Real.rpow_two] at hreal
  rw [← mul_pow] at hreal
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hreal

end OptimizationDynamics.Transport
