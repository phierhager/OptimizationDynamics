/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimPerronAux
import OptimizationDynamics.Meta.Provenance

/-! # Perron Method Existence and Uniqueness of Viscosity Solutions (`16.12`)

Completes roadmap entry `16.12` on `MultiState d = EuclideanSpace ℝ (Fin d)`:

* Upper and lower semicontinuous envelopes (`uscEnv`, `lscEnv`), their ordering and
  semicontinuity lemmas, and boundary pinning via continuous barriers (in `MultidimPerronAux`).
* Perron admissible family (`perronFamily`) and candidate (`perronCandidate`).
* **`multi_perron_existence_unique` (`[crandallishii1992]`, Theorem 4.1):** Perron existence and
  uniqueness of a continuous viscosity solution `W` trapped between continuous subsolution and
  supersolution barriers `u_sub ≤ W ≤ u_sup` agreeing on the parabolic boundary `∂_p Q`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

variable {d : ℕ}

section PerronExistence
private lemma perron_usc_subsolution
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {T R : ℝ} {u_sub u_sup : ℝ → MultiState d → ℝ}
    (h𝒮_ne : (perronFamily F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
      (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup).Nonempty)
    {m M : ℝ}
    (hW_bd : ∀ t x, (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R →
      m ≤ perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ∧
      perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ≤ M)
    (hWu_usc : UpperSemicontinuousOn
      (Function.uncurry (uscEnv (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
          (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup)))
      (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)) :
    let Q := Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R
    let Q_int := Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R
    let W := perronCandidate F Q Q_int u_sub u_sup
    IsMultiSecondOrderSubsolution F Q_int (uscEnv Q W) := by
  intro Q Q_int W
  let 𝒮 := perronFamily F Q Q_int u_sub u_sup
  let W_u := uscEnv Q W
  have hQ_int_sub : Q_int ⊆ Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    ⟨⟨ht.1.le, ht.2.le⟩, ball_subset_closedBall hx⟩
  intro t₀ x₀ a p X hmem hjet
  have hQ0 : (t₀, x₀) ∈ Q := hQ_int_sub hmem
  -- Show `-a - F t₀ x₀ (W_u t₀ x₀) p (X + γ I) ≤ γ / 2` for every `γ > 0`, then send `γ → 0⁺`.
  have hγ_le : ∀ γ : ℝ, 0 < γ →
      -a - F t₀ x₀ (W_u t₀ x₀) p (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ γ / 2 := fun γ hγ ↦ by
      obtain ⟨δ₁, hδ₁, hjet_bd⟩ := hjet.2 (γ / 4) (by positivity)
      let r_t : ℝ := min (min t₀ (T - t₀)) (R - ‖x₀‖) / 2
      have hrt : 0 < r_t := by
        have h1 : 0 < t₀ := hmem.1.1
        have h2 : 0 < T - t₀ := sub_pos.mpr hmem.1.2
        have h3 : 0 < R - ‖x₀‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hmem.2)
        dsimp [r_t]; positivity
      let r : ℝ := min (δ₁ / 2) r_t
      have hr : 0 < r := lt_min (half_pos hδ₁) hrt
      let K : Set (ℝ × MultiState d) := closedBall (t₀, x₀) r
      have hKc : IsCompact K := isCompact_closedBall (t₀, x₀) r
      have hK_int : K ⊆ Q_int := fun ⟨s, y⟩ hsy ↦ by
        have hd : dist (s, y) (t₀, x₀) ≤ r := by simpa [K, mem_closedBall] using hsy
        have hdt : |s - t₀| ≤ r_t := (le_max_left _ _).trans (hd.trans (min_le_right _ _))
        have hdx : ‖y - x₀‖ ≤ r_t := by
          have : dist y x₀ ≤ r_t := (le_max_right |s - t₀| _).trans (hd.trans (min_le_right _ _))
          simpa [dist_eq_norm] using this
        have h1 : r_t ≤ t₀ / 2 := by
          dsimp [r_t]
          linarith [min_le_left (min t₀ (T - t₀)) (R - ‖x₀‖), min_le_left t₀ (T - t₀)]
        have h2 : r_t ≤ (T - t₀) / 2 := by
          dsimp [r_t]
          linarith [min_le_left (min t₀ (T - t₀)) (R - ‖x₀‖), min_le_right t₀ (T - t₀)]
        have h3 : r_t ≤ (R - ‖x₀‖) / 2 := by
          dsimp [r_t]; linarith [min_le_right (min t₀ (T - t₀)) (R - ‖x₀‖)]
        rw [abs_le] at hdt
        refine ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩, ?_⟩
        rw [mem_ball, dist_zero_right]
        have := norm_add_le x₀ (y - x₀); rw [add_sub_cancel] at this; linarith
      -- Pick `(w_k, s_k, y_k)` with `w_k ∈ 𝒮`, `(s_k, y_k) → (t₀, x₀)`,
      -- and `w_k s_k y_k → W_u t₀ x₀`.
      have hseq : ∀ k : ℕ, ∃ w ∈ 𝒮, ∃ s y, (s, y) ∈ Q ∧
          dist (s, y) (t₀, x₀) < 1 / ((k : ℝ) + 1) ∧
          W_u t₀ x₀ - 1 / ((k : ℝ) + 1) < w s y := fun k ↦ by
        have hlt : W_u t₀ x₀ - 1 / ((k : ℝ) + 1) < W_u t₀ x₀ := by
          linarith [show 0 < (1 : ℝ) / ((k : ℝ) + 1) by positivity]
        have hnot_mem : ¬ (∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t₀, x₀) < δ →
            W s y ≤ W_u t₀ x₀ - 1 / ((k : ℝ) + 1)) := fun h ↦ by
          have hle : W_u t₀ x₀ ≤ W_u t₀ x₀ - 1 / ((k : ℝ) + 1) := csInf_le ⟨m, fun c ⟨δ', hδ', hc⟩ ↦
              (hW_bd t₀ x₀ hQ0).1.trans (hc t₀ x₀ hQ0 (by simp [hδ']))⟩ h
          linarith
        push Not at hnot_mem
        obtain ⟨s, y, hq, hd, hW_gt⟩ := hnot_mem (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup (h𝒮_ne.image _) hW_gt
        exact ⟨w, hw, s, y, hq, hd, hw_gt⟩
      choose ws hws ss ys hq_s hd_s hw_gt using hseq
      -- Smooth `C^∞` test function `ψ_k` using `√((s - t₀)² + η_k²)` with `η_k = 1 / (k + 1)`.
      let η_k : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hη_pos : ∀ k, 0 < η_k k := fun k ↦ by dsimp [η_k]; positivity
      let ψ : ℕ → ℝ → MultiState d → ℝ := fun k s y ↦
        W_u t₀ x₀ + a * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad X (y - x₀) +
          (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + (η_k k) ^ 2) + ‖y - x₀‖ ^ 2)
      have hψ_cont : ∀ k, Continuous (Function.uncurry (ψ k)) := fun k ↦ by
        refine ((((continuous_const.add (continuous_const.mul
          (continuous_fst.sub continuous_const))).add
          (continuous_const.inner (continuous_snd.sub continuous_const))).add ?_).add
          (continuous_const.mul ((Real.continuous_sqrt.comp
            (((continuous_fst.sub continuous_const).pow 2).add continuous_const)).add
            ((continuous_snd.sub continuous_const).norm.pow 2))))
        refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ ?_)
        exact (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
          (continuous_snd.sub continuous_const))).mul
          ((EuclideanSpace.proj i).continuous.comp (continuous_snd.sub continuous_const))
      let ψ₀ : ℝ → MultiState d → ℝ := fun s y ↦
        W_u t₀ x₀ + a * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad X (y - x₀) +
          (γ / 2 : ℝ) * (|s - t₀| + ‖y - x₀‖ ^ 2)
      have hψ_ge : ∀ k s y, ψ₀ s y ≤ ψ k s y := fun k s y ↦ by
        have h1 : |s - t₀| ≤ Real.sqrt ((s - t₀) ^ 2 + (η_k k) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (η_k k)])
        dsimp only [ψ, ψ₀]; nlinarith
      have hψ_le : ∀ k s y, ψ k s y ≤ ψ₀ s y + (γ / 2 : ℝ) * η_k k := fun k s y ↦ by
        have h1 : Real.sqrt ((s - t₀) ^ 2 + (η_k k) ^ 2) ≤ |s - t₀| + η_k k := by
          have hsq : (s - t₀) ^ 2 + (η_k k) ^ 2 ≤ (|s - t₀| + η_k k) ^ 2 := by
            rw [add_sq, sq_abs]; nlinarith [abs_nonneg (s - t₀), hη_pos k]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        dsimp only [ψ, ψ₀]; nlinarith
      have hmax_k : ∀ k : ℕ, ∃ t_k x_k, (t_k, x_k) ∈ K ∧
          IsMaxOn (fun q : ℝ × MultiState d ↦ ws k q.1 q.2 - ψ k q.1 q.2) K (t_k, x_k) := fun k ↦ by
          have husc : UpperSemicontinuousOn
              (fun q : ℝ × MultiState d ↦ ws k q.1 q.2 - ψ k q.1 q.2) K := UpperSemicontinuousOn.add
              ((hws k).2.1.mono (fun _ h ↦ hQ_int_sub (hK_int h)))
              (hψ_cont k).neg.continuousOn.upperSemicontinuousOn
          obtain ⟨⟨t_k, x_k⟩, ht_k, hmx_k⟩ :=
            husc.exists_isMaxOn ⟨(t₀, x₀), mem_closedBall_self hr.le⟩ hKc
          exact ⟨t_k, x_k, ht_k, hmx_k⟩
      choose ts_m xs_m hm_K hm_max using hmax_k
      have hψ₀_cont : Continuous (Function.uncurry ψ₀) := by
        refine ((((continuous_const.add (continuous_const.mul
          (continuous_fst.sub continuous_const))).add
          (continuous_const.inner (continuous_snd.sub continuous_const))).add ?_).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).abs.add
            ((continuous_snd.sub continuous_const).norm.pow 2))))
        refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ ?_)
        exact (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
          (continuous_snd.sub continuous_const))).mul
          ((EuclideanSpace.proj i).continuous.comp (continuous_snd.sub continuous_const))
      have hη_lim : Tendsto η_k atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hs_l : Tendsto ss atTop (𝓝 t₀) :=
        tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ (le_max_left _ _).trans (hd_s k).le) hη_lim
      have hy_l : Tendsto ys atTop (𝓝 x₀) :=
        tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ (le_max_right |ss k - t₀| _).trans (hd_s k).le) hη_lim
      have hψ₀_l : Tendsto (fun k ↦ ψ₀ (ss k) (ys k)) atTop (𝓝 (W_u t₀ x₀)) := by
        have h1 := (hψ₀_cont.tendsto (t₀, x₀)).comp (hs_l.prodMk_nhds hy_l)
        have h0 : Function.uncurry ψ₀ (t₀, x₀) = W_u t₀ x₀ := by
          simp [Function.uncurry, ψ₀, matQuad]
        rw [h0] at h1
        exact h1
      have hdiff_ev : ∀ᶠ k in atTop,
          -η_k k - (ψ₀ (ss k) (ys k) - W_u t₀ x₀) - (γ / 2 : ℝ) * η_k k ≤
          W_u (ts_m k) (xs_m k) - ψ₀ (ts_m k) (xs_m k) := by
        filter_upwards [eventually_gt_atTop (Nat.ceil (1 / r))] with k hk
        have hlt_r : η_k k < r := by
          have h1 : 1 / r < (k : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
          dsimp only [η_k]; rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hr).mp (by linarith : 1 / r < (k : ℝ) + 1)]
        have hmemK : (ss k, ys k) ∈ K := by
          rw [mem_closedBall]; exact (hd_s k).le.trans hlt_r.le
        have h1 : ws k (ss k) (ys k) - ψ k (ss k) (ys k) ≤
            ws k (ts_m k) (xs_m k) - ψ k (ts_m k) (xs_m k) :=
          isMaxOn_iff.mp (hm_max k) (ss k, ys k) hmemK
        have h2 : ws k (ts_m k) (xs_m k) ≤ W_u (ts_m k) (xs_m k) := by
          have hq_m : (ts_m k, xs_m k) ∈ Q := hQ_int_sub (hK_int (hm_K k))
          have hbdd : BddAbove ((fun w : ℝ → MultiState d → ℝ ↦ w (ts_m k) (xs_m k)) '' 𝒮) :=
            ⟨u_sup (ts_m k) (xs_m k), by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 _ _ hq_m).2⟩
          exact (le_csSup hbdd ⟨ws k, hws k, rfl⟩).trans (lscEnv_le_self_le_uscEnv hW_bd hq_m).2
        have h3 : W_u t₀ x₀ - η_k k < ws k (ss k) (ys k) := hw_gt k
        linarith [h1, h2, h3, hψ_ge k (ts_m k) (xs_m k), hψ_le k (ss k) (ys k)]
      have hlim_zero : Tendsto
          (fun k ↦ -η_k k - (ψ₀ (ss k) (ys k) - W_u t₀ x₀) - (γ / 2 : ℝ) * η_k k)
          atTop (𝓝 0) := by
        simpa using (hη_lim.neg.sub (hψ₀_l.sub (tendsto_const_nhds (x := W_u t₀ x₀)))).sub
          (hη_lim.const_mul (γ / 2))
      obtain ⟨⟨tstar, xstar⟩, hstar_K, φ, hφ_mono, hstar_l⟩ := hKc.tendsto_subseq hm_K
      have ht_sl : Tendsto (fun k ↦ ts_m (φ k)) atTop (𝓝 tstar) :=
        continuous_fst.continuousAt.tendsto.comp hstar_l
      have hx_sl : Tendsto (fun k ↦ xs_m (φ k)) atTop (𝓝 xstar) :=
        continuous_snd.continuousAt.tendsto.comp hstar_l
      have hgap_nn : 0 ≤ W_u tstar xstar - ψ₀ tstar xstar := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hev_1 : ∀ᶠ k in atTop, W_u (ts_m (φ k)) (xs_m (φ k)) < W_u tstar xstar + ε / 2 :=
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstar_l
            (Eventually.of_forall fun k ↦ hQ_int_sub (hK_int (hm_K (φ k))))).eventually
            (hWu_usc (tstar, xstar) (hQ_int_sub (hK_int hstar_K)) (W_u tstar xstar + ε / 2)
              (show W_u tstar xstar < W_u tstar xstar + ε / 2 by linarith))
        have hev_2 : ∀ᶠ k in atTop, ψ₀ tstar xstar - ε / 4 < ψ₀ (ts_m (φ k)) (xs_m (φ k)) :=
          ((hψ₀_cont.tendsto (tstar, xstar)).comp hstar_l).eventually
            (lt_mem_nhds
              (show ψ₀ tstar xstar - ε / 4 < ψ₀ tstar xstar by linarith))
        have hev_3 := (hlim_zero.comp hφ_mono.tendsto_atTop).eventually
          (lt_mem_nhds (by linarith : -(ε / 4) < 0))
        have hev_4 := hφ_mono.tendsto_atTop.eventually hdiff_ev
        obtain ⟨k, h1, h2, h3, h4⟩ := (hev_1.and (hev_2.and (hev_3.and hev_4))).exists
        change -(ε / 4) <
          -η_k (φ k) - (ψ₀ (ss (φ k)) (ys (φ k)) - W_u t₀ x₀) - (γ / 2 : ℝ) * η_k (φ k) at h3
        linarith [h1, h2, h3, h4]
      have hstar_eq : tstar = t₀ ∧ xstar = x₀ := by
        have hd_lt : dist (tstar, xstar) (t₀, x₀) < δ₁ :=
          (by simpa [K, mem_closedBall] using hstar_K : dist (tstar, xstar) (t₀, x₀) ≤ r).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
        have h := hjet_bd tstar xstar (hK_int hstar_K) hd_lt
        dsimp only [ψ₀] at hgap_nn
        have ht0 : |tstar - t₀| = 0 :=
          le_antisymm (by nlinarith [sq_nonneg ‖xstar - x₀‖]) (abs_nonneg _)
        have hx0 : ‖xstar - x₀‖ ^ 2 = 0 :=
          le_antisymm (by nlinarith [abs_nonneg (tstar - t₀)]) (sq_nonneg _)
        exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ht0),
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))⟩
      rcases hstar_eq with ⟨htstar_eq, hxstar_eq⟩
      subst tstar; subst xstar
      have hball_ev := hstar_l.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
      let a_k : ℕ → ℝ := fun k ↦ a + (γ / 2 : ℝ) *
        ((ts_m (φ k) - t₀) / Real.sqrt ((ts_m (φ k) - t₀) ^ 2 + (η_k (φ k)) ^ 2))
      let pk : ℕ → MultiState d := fun k ↦ p +
        (EuclideanSpace.equiv (Fin d) ℝ).symm (X.mulVec (WithLp.ofLp (xs_m (φ k) - x₀))) +
        γ • (xs_m (φ k) - x₀)
      have hsub_ev : ∀ᶠ k in atTop,
          -(a + γ / 2) - F (ts_m (φ k)) (xs_m (φ k))
            (ws (φ k) (ts_m (φ k)) (xs_m (φ k))) (pk k)
            (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ 0 := by
        filter_upwards [hball_ev] with k hbk
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (ts_m (φ k), xs_m (φ k)) hbk
        obtain ⟨hgp_le, _⟩ := perron_smooth_abs_tay t₀ (ts_m (φ k)) (η_k (φ k)) (hη_pos (φ k))
        have hjet_k : IsMultiParabolicSuperjet Q_int (ws (φ k)) (ts_m (φ k)) (xs_m (φ k))
            (a_k k) (pk k) (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          refine ⟨hjet.1.add (Matrix.isSymm_one.smul γ), fun ε hε ↦ ?_⟩
          -- Differentiability of `s ↦ √((s - t₀)² + η_k²)` at `ts_m (φ k)` yields `o(|s - t_k|)`.
          let g : ℝ → ℝ := fun s ↦ Real.sqrt ((s - t₀) ^ 2 + (η_k (φ k)) ^ 2)
          let g' : ℝ := (ts_m (φ k) - t₀) / g (ts_m (φ k))
          have hg_pos : 0 < (ts_m (φ k) - t₀) ^ 2 + (η_k (φ k)) ^ 2 := by
            have := hη_pos (φ k); positivity
          have hg_hd : HasDerivAt g g' (ts_m (φ k)) := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 + (η_k (φ k)) ^ 2)
                (2 * (ts_m (φ k) - t₀)) (ts_m (φ k)) := by
              have := ((hasDerivAt_id (ts_m (φ k))).sub_const t₀).pow 2
              simpa [pow_one] using this.add_const ((η_k (φ k)) ^ 2)
            have h2 := h1.sqrt hg_pos.ne'
            convert h2 using 1; dsimp only [g', g]; ring
          have hg_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hg_hd).bound
            (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) (by linarith : 0 < γ))
          obtain ⟨δ_g, hδ_g, hbd_g⟩ := Metric.eventually_nhds_iff.mp hg_o
          refine ⟨min ρ δ_g, lt_min hρ hδ_g, fun s y _ hd ↦ ?_⟩
          have hmemK : (s, y) ∈ K := ball_subset_closedBall (hρ_sub (hd.trans_le (min_le_left _ _)))
          have hmx : ws (φ k) s y - ψ (φ k) s y ≤
              ws (φ k) (ts_m (φ k)) (xs_m (φ k)) - ψ (φ k) (ts_m (φ k)) (xs_m (φ k)) :=
            isMaxOn_iff.mp (hm_max (φ k)) (s, y) hmemK
          have hst_d : dist (s - ts_m (φ k)) 0 < δ_g := by
            rw [dist_zero_right, Real.norm_eq_abs]
            exact (le_max_left _ _).trans_lt (hd.trans_le (min_le_right _ _))
          have hg_err : g s - g (ts_m (φ k)) - g' * (s - ts_m (φ k)) ≤
              (2 * ε / γ) * |s - ts_m (φ k)| := by
            have h := hbd_g hst_d
            simp only [add_sub_cancel, smul_eq_mul, Real.norm_eq_abs] at h
            have := (le_abs_self _).trans h
            linarith
          have hq_exp : matQuad X (y - x₀) =
              matQuad X (xs_m (φ k) - x₀) +
                2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
                  (X.mulVec (WithLp.ofLp (xs_m (φ k) - x₀))), y - xs_m (φ k)⟫_ℝ +
                matQuad X (y - xs_m (φ k)) := by
            rw [show y - x₀ = (xs_m (φ k) - x₀) + (y - xs_m (φ k)) by abel]
            exact matQuad_add_symm hjet.1 _ _
          have hn_exp : ‖y - x₀‖ ^ 2 = ‖xs_m (φ k) - x₀‖ ^ 2 +
              2 * ⟪xs_m (φ k) - x₀, y - xs_m (φ k)⟫_ℝ + ‖y - xs_m (φ k)‖ ^ 2 := by
            rw [show y - x₀ = (xs_m (φ k) - x₀) + (y - xs_m (φ k)) by abel, norm_add_sq_real]
          have hI_quad : matQuad (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ)) (y - xs_m (φ k)) =
              matQuad X (y - xs_m (φ k)) + γ * ‖y - xs_m (φ k)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp only [matQuad, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hp_ip : ⟪pk k, y - xs_m (φ k)⟫_ℝ = ⟪p, y - xs_m (φ k)⟫_ℝ +
              ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
                (X.mulVec (WithLp.ofLp (xs_m (φ k) - x₀))), y - xs_m (φ k)⟫_ℝ +
              γ * ⟪xs_m (φ k) - x₀, y - xs_m (φ k)⟫_ℝ := by
            simp only [pk, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          have hpy : ⟪p, y - x₀⟫_ℝ - ⟪p, xs_m (φ k) - x₀⟫_ℝ = ⟪p, y - xs_m (φ k)⟫_ℝ := by
            rw [← inner_sub_right]; congr 1; abel
          have hγ_err : (γ / 2 : ℝ) * ((2 * ε / γ) * |s - ts_m (φ k)|) =
              ε * |s - ts_m (φ k)| := by field_simp [hγ.ne']
          dsimp only [ψ] at hmx
          rw [hq_exp, hn_exp] at hmx
          dsimp only [g, g', a_k] at hg_err ⊢
          have hεy : 0 ≤ ε * ‖y - xs_m (φ k)‖ ^ 2 := by positivity
          have hg_mul : (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + (η_k (φ k)) ^ 2) -
              Real.sqrt ((ts_m (φ k) - t₀) ^ 2 + (η_k (φ k)) ^ 2)) ≤
              (γ / 2 : ℝ) * ((ts_m (φ k) - t₀) /
                Real.sqrt ((ts_m (φ k) - t₀) ^ 2 + (η_k (φ k)) ^ 2) * (s - ts_m (φ k))) +
              ε * |s - ts_m (φ k)| := by
            have h1 := mul_le_mul_of_nonneg_left hg_err (by linarith : (0 : ℝ) ≤ γ / 2)
            linarith [h1, hγ_err]
          rw [hI_quad, hp_ip]
          linarith [hmx, hpy, hg_mul, hεy]
        have hsub_k := (hws (φ k)).1 (ts_m (φ k)) (xs_m (φ k)) (a_k k) (pk k)
          (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ)) (hK_int (hm_K (φ k))) hjet_k
        have ha_hi : a_k k ≤ a + γ / 2 := by
          have := (abs_le.mp hgp_le).2; dsimp only [a_k]; nlinarith
        linarith
      have hw_lim : Tendsto (fun k ↦ ws (φ k) (ts_m (φ k)) (xs_m (φ k)))
          atTop (𝓝 (W_u t₀ x₀)) := by
        have hlo : ∀ᶠ k in atTop,
            W_u t₀ x₀ - η_k (φ k) - (ψ₀ (ss (φ k)) (ys (φ k)) - W_u t₀ x₀) -
              (γ / 2 : ℝ) * η_k (φ k) + (ψ₀ (ts_m (φ k)) (xs_m (φ k)) - W_u t₀ x₀) ≤
            ws (φ k) (ts_m (φ k)) (xs_m (φ k)) := by
          filter_upwards [hφ_mono.tendsto_atTop.eventually
            (eventually_gt_atTop (Nat.ceil (1 / r)))] with k hk
          have hlt_r : η_k (φ k) < r := by
            have h1 : 1 / r < ((φ k : ℕ) : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
            dsimp only [η_k]; rw [div_lt_iff₀ (by positivity)]
            linarith [(div_lt_iff₀ hr).mp (by linarith : 1 / r < ((φ k : ℕ) : ℝ) + 1)]
          have hmemK : (ss (φ k), ys (φ k)) ∈ K := by
            rw [mem_closedBall]; exact (hd_s (φ k)).le.trans hlt_r.le
          have hmx : ws (φ k) (ss (φ k)) (ys (φ k)) - ψ (φ k) (ss (φ k)) (ys (φ k)) ≤
              ws (φ k) (ts_m (φ k)) (xs_m (φ k)) - ψ (φ k) (ts_m (φ k)) (xs_m (φ k)) :=
            isMaxOn_iff.mp (hm_max (φ k)) (ss (φ k), ys (φ k)) hmemK
          have hgt : W_u t₀ x₀ - η_k (φ k) < ws (φ k) (ss (φ k)) (ys (φ k)) := hw_gt (φ k)
          linarith [hmx, hgt,
            hψ_ge (φ k) (ts_m (φ k)) (xs_m (φ k)), hψ_le (φ k) (ss (φ k)) (ys (φ k))]
        have hhi : ∀ k, ws (φ k) (ts_m (φ k)) (xs_m (φ k)) ≤ W_u (ts_m (φ k)) (xs_m (φ k)) :=
          fun k ↦ by
            have hq_m : (ts_m (φ k), xs_m (φ k)) ∈ Q := hQ_int_sub (hK_int (hm_K (φ k)))
            have hbdd : BddAbove ((fun w : ℝ → MultiState d → ℝ ↦
                w (ts_m (φ k)) (xs_m (φ k))) '' 𝒮) := ⟨u_sup (ts_m (φ k)) (xs_m (φ k)),
                by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 _ _ hq_m).2⟩
            exact (le_csSup hbdd ⟨ws (φ k), hws (φ k), rfl⟩).trans
              (lscEnv_le_self_le_uscEnv hW_bd hq_m).2
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hψ0_star : Tendsto (fun k ↦ ψ₀ (ts_m (φ k)) (xs_m (φ k))) atTop (𝓝 (W_u t₀ x₀)) := by
          have h := (hψ₀_cont.tendsto (t₀, x₀)).comp hstar_l
          have h0 : Function.uncurry ψ₀ (t₀, x₀) = W_u t₀ x₀ := by
            simp [Function.uncurry, ψ₀, matQuad]
          rw [h0] at h; exact h
        have h1 : ∀ᶠ k in atTop, -(ε / 2) <
            (-η_k (φ k) - (ψ₀ (ss (φ k)) (ys (φ k)) - W_u t₀ x₀) - (γ / 2 : ℝ) * η_k (φ k)) +
            (ψ₀ (ts_m (φ k)) (xs_m (φ k)) - W_u t₀ x₀) := by
          have ht := (hlim_zero.comp hφ_mono.tendsto_atTop).add
            (hψ0_star.sub (tendsto_const_nhds (x := W_u t₀ x₀)))
          rw [show (0 : ℝ) + (W_u t₀ x₀ - W_u t₀ x₀) = 0 by ring] at ht
          exact ht.eventually (lt_mem_nhds (by linarith : -(ε / 2) < 0))
        have h2 : ∀ᶠ k in atTop, W_u (ts_m (φ k)) (xs_m (φ k)) < W_u t₀ x₀ + ε / 2 :=
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstar_l
            (Eventually.of_forall fun k ↦ hQ_int_sub (hK_int (hm_K (φ k))))).eventually
            (hWu_usc (t₀, x₀) hQ0 (W_u t₀ x₀ + ε / 2)
              (show W_u t₀ x₀ < W_u t₀ x₀ + ε / 2 by linarith))
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and (h1.and h2))
        refine ⟨N, fun k hk ↦ ?_⟩
        obtain ⟨hlo_k, h1_k, h2_k⟩ := hN k hk
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hhi k]⟩
      have hpk_lim : Tendsto pk atTop (𝓝 p) := by
        have hmul_c : Continuous (fun v : MultiState d ↦
            (EuclideanSpace.equiv (Fin d) ℝ).symm (X.mulVec (WithLp.ofLp v))) :=
          (LinearMap.toContinuousLinearMap {
            toFun := fun v ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (X.mulVec (WithLp.ofLp v))
            map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
            map_smul' := fun c v ↦ by
              ext i; change (X.mulVec (c • v.ofLp)) i = c * (X.mulVec v.ofLp) i
              simp [Matrix.mulVec_smul] }).continuous
        have hx0_lim : Tendsto (fun k ↦ xs_m (φ k) - x₀) atTop (𝓝 0) := by
          simpa using hx_sl.sub (tendsto_const_nhds (x := x₀))
        have hmul_lim : Tendsto (fun k ↦
            (EuclideanSpace.equiv (Fin d) ℝ).symm (X.mulVec (WithLp.ofLp (xs_m (φ k) - x₀))))
            atTop (𝓝 0) := by
          have h0 : (EuclideanSpace.equiv (Fin d) ℝ).symm
              (X.mulVec (WithLp.ofLp (0 : MultiState d))) = 0 := by
            ext i; change (X.mulVec 0) i = 0; simp
          have h := (hmul_c.tendsto 0).comp hx0_lim
          rw [h0] at h
          exact h
        have hsm_lim : Tendsto (fun k ↦ γ • (xs_m (φ k) - x₀)) atTop (𝓝 0) := by
          simpa using hx0_lim.const_smul γ
        have hsum := ((tendsto_const_nhds (x := p)).add hmul_lim).add hsm_lim
        simpa [pk] using hsum
      have hF_l := hF_cont (fun k ↦ ts_m (φ k)) (fun k ↦ xs_m (φ k))
        (fun k ↦ ws (φ k) (ts_m (φ k)) (xs_m (φ k))) pk
        (fun _ ↦ X + γ • (1 : Matrix (Fin d) (Fin d) ℝ))
        t₀ x₀ (W_u t₀ x₀) p (X + γ • (1 : Matrix (Fin d) (Fin d) ℝ))
        ht_sl hx_sl hw_lim hpk_lim (fun _ _ ↦ tendsto_const_nhds)
      have hlim_le := le_of_tendsto (tendsto_const_nhds.sub hF_l) hsub_ev
      linarith
  have hF_γ : Tendsto (fun k : ℕ ↦ -a - F t₀ x₀ (W_u t₀ x₀) p
      (X + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      atTop (𝓝 (-a - F t₀ x₀ (W_u t₀ x₀) p X)) :=
    tendsto_const_nhds.sub (hF_cont (fun _ ↦ t₀) (fun _ ↦ x₀) (fun _ ↦ W_u t₀ x₀) (fun _ ↦ p)
      (fun k ↦ X + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      t₀ x₀ (W_u t₀ x₀) p X tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds (fun i j ↦ by
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add
          (h0.mul_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))))
  have hrhs_γ : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) / 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.div_const 2
  exact le_of_tendsto_of_tendsto hF_γ hrhs_γ
    (Eventually.of_forall fun k ↦ hγ_le (1 / ((k : ℝ) + 1)) (by positivity))
private lemma perron_lsc_bump_contra
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q Q_int : Set (ℝ × MultiState d)} {u_sub u_sup : ℝ → MultiState d → ℝ}
    {t₀ : ℝ} {x₀ : MultiState d} {c₀ η γ ρ_s r b M : ℝ}
    {p : MultiState d} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hQ0 : (t₀, x₀) ∈ Q) (hη : 0 < η) (hγ : 0 < γ) (hρ_s : 0 < ρ_s) (hr : 0 < r)
    (hρ_def : ρ_s = η / (2 * γ))
    (hW_bd : ∀ t x, (t, x) ∈ Q → perronCandidate F Q Q_int u_sub u_sup t x ≤ M)
    (hc₀_eq : c₀ = lscEnv Q (perronCandidate F Q Q_int u_sub u_sup) t₀ x₀)
    {φ : ℝ → MultiState d → ℝ}
    (hφ_def : φ = fun s y ↦ c₀ + η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ +
      (1 / 2 : ℝ) * matQuad Y (y - x₀) -
      (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) + ‖y - x₀‖ ^ 2))
    (hφ_cont : Continuous (Function.uncurry φ))
    (hW_new_mem : (fun s y ↦ @ite ℝ ((s, y) ∈ closedBall (t₀, x₀) r)
      (Classical.propDecidable _)
      (max (uscEnv Q (perronCandidate F Q Q_int u_sub u_sup) s y) (φ s y))
      (uscEnv Q (perronCandidate F Q Q_int u_sub u_sup) s y)) ∈
      perronFamily F Q Q_int u_sub u_sup) : False := by
  let W := perronCandidate F Q Q_int u_sub u_sup
  let K := closedBall (t₀, x₀) r
  let W_new : ℝ → MultiState d → ℝ := fun s y ↦
    @ite ℝ ((s, y) ∈ K) (Classical.propDecidable _)
      (max (uscEnv Q W s y) (φ s y)) (uscEnv Q W s y)
  have hφ0_gt : c₀ + η / 2 < φ t₀ x₀ := by
    have hsqrt0 : Real.sqrt ((t₀ - t₀) ^ 2 + ρ_s ^ 2) = ρ_s := by
      simp [Real.sqrt_sq hρ_s.le]
    have hρ_eq : (γ / 2 : ℝ) * ρ_s = η / 4 := by rw [hρ_def]; field_simp [hγ.ne']; ring
    have hz : matQuad Y (0 : MultiState d) = 0 := by simp [matQuad]
    have hnsq : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hφ_def]; dsimp only
    rw [hsqrt0, sub_self, sub_self, mul_zero, inner_zero_right, hz, norm_zero, hnsq, add_zero]
    linarith only [hρ_eq, hη]
  obtain ⟨δ_c, hδ_c, hφ_gt⟩ := Metric.eventually_nhds_iff.mp
    ((hφ_cont.tendsto (t₀, x₀)).eventually (lt_mem_nhds hφ0_gt))
  have hW_ge_lsc : c₀ + η / 2 ≤ c₀ := by
    rw [hc₀_eq]
    have hbdd_M : BddAbove {c : ℝ | ∃ δ > 0, ∀ s y, (s, y) ∈ Q →
        dist (s, y) (t₀, x₀) < δ → c ≤ W s y} :=
      ⟨M, by
        rintro c ⟨δ', hδ', hc⟩; exact (hc t₀ x₀ hQ0 (by simp [hδ'])).trans (hW_bd t₀ x₀ hQ0)⟩
    refine le_csSup hbdd_M ⟨min δ_c r, lt_min hδ_c hr, fun s y hq hd ↦ ?_⟩
    have hmemK : (s, y) ∈ K := ball_subset_closedBall
      (by simpa [mem_ball] using hd.trans_le (min_le_right _ _))
    have h1 : c₀ + η / 2 ≤ φ s y := (hφ_gt (hd.trans_le (min_le_left _ _))).le
    have h2 : φ s y ≤ W_new s y := by
      dsimp only [W_new]; rw [ite_eq_left hmemK]; exact le_max_right _ _
    have h3 : W_new s y ≤ W s y :=
      le_csSup ⟨u_sup s y, by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 s y hq).2⟩
        ⟨W_new, hW_new_mem, rfl⟩
    rw [← hc₀_eq]; exact h1.trans (h2.trans h3)
  linarith only [hW_ge_lsc, hη]

private lemma perron_lsc_supersolution
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hDeg : IsMultiDegenerateElliptic F)
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {T R : ℝ} {u_sub u_sup : ℝ → MultiState d → ℝ}
    (hsup_c : ContinuousOn (Function.uncurry u_sup) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hsup_v : IsMultiSecondOrderSupersolution F (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) u_sup)
    {m M : ℝ}
    (hW_bar : ∀ t x, (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R →
      u_sub t x ≤ perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ∧
      perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ≤ u_sup t x)
    (hW_bd : ∀ t x, (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R →
      m ≤ perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ∧
      perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x ≤ M)
    (hWu_mem : uscEnv (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
      (perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup) ∈
      perronFamily F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup)
    (_hWu_eq_W : ∀ t x, (t, x) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R →
      uscEnv (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
          (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup) t x =
      perronCandidate F (Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R)
        (Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R) u_sub u_sup t x) :
    let Q := Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R
    let Q_int := Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R
    let W := perronCandidate F Q Q_int u_sub u_sup
    IsMultiSecondOrderSupersolution F Q_int (lscEnv Q W) := by
  intro Q Q_int W
  let 𝒮 := perronFamily F Q Q_int u_sub u_sup
  let W_u := uscEnv Q W
  let W_l := lscEnv Q W
  have hQ_int_sub : Q_int ⊆ Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    ⟨⟨ht.1.le, ht.2.le⟩, ball_subset_closedBall hx⟩
  intro t₀ x₀ b p Y hmem hjet
  have hQ0 : (t₀, x₀) ∈ Q := hQ_int_sub hmem
  by_contra hneg; push Not at hneg
  by_cases heq_sup : W_l t₀ x₀ = u_sup t₀ x₀
  · have husup_jet : IsMultiParabolicSubjet Q u_sup t₀ x₀ b p Y := by
      refine ⟨hjet.1, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hbd⟩ := hjet.2 ε hε
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod isOpen_ball) (t₀, x₀) hmem
      refine ⟨min δ ρ, lt_min hδ hρ, fun s y _ hd ↦ ?_⟩
      have h1 := hbd s y (hρ_sub (hd.trans_le (min_le_right _ _))) (hd.trans_le (min_le_left _ _))
      have h2 : W_l s y ≤ u_sup s y := (lscEnv_le_self_le_uscEnv hW_bd
          (hQ_int_sub (hρ_sub (hd.trans_le (min_le_right _ _))))).1.trans
          (hW_bar s y (hQ_int_sub (hρ_sub (hd.trans_le (min_le_right _ _))))).2
      change W_l t₀ x₀ + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x₀) -
          ε * (|s - t₀| + ‖y - x₀‖ ^ 2) ≤ W_l s y at h1
      rw [heq_sup] at h1; linarith
    have hs_in := hsup_v t₀ x₀ b p Y hQ0 husup_jet
    rw [← heq_sup] at hs_in
    linarith
  · have hlt_sup : W_l t₀ x₀ < u_sup t₀ x₀ := lt_of_le_of_ne
      ((lscEnv_le_self_le_uscEnv hW_bd hQ0).1.trans (hW_bar t₀ x₀ hQ0).2) heq_sup
    -- Choose `γ > 0` small enough so `-b - F(t₀, x₀, W_l t₀ x₀, p, Y - γ I) + γ/2 < 0`.
    have hF_γ : Tendsto (fun k : ℕ ↦
        -(b - (1 / ((k : ℝ) + 1)) / 2) - F t₀ x₀ (W_l t₀ x₀) p
          (Y - (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        atTop (𝓝 (-b - F t₀ x₀ (W_l t₀ x₀) p Y)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := hF_cont (fun _ ↦ t₀) (fun _ ↦ x₀) (fun _ ↦ W_l t₀ x₀) (fun _ ↦ p)
        (fun k ↦ Y - (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
        t₀ x₀ (W_l t₀ x₀) p Y tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds (fun i j ↦ by
          simpa using tendsto_const_nhds.sub
            (h0.mul_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)))
      simpa using (tendsto_const_nhds.sub (h0.div_const 2)).neg.sub h1
    obtain ⟨k₀, hk₀⟩ := (hF_γ.eventually (gt_mem_nhds hneg)).exists
    let γ : ℝ := 1 / ((k₀ : ℝ) + 1)
    have hγ : 0 < γ := by dsimp [γ]; positivity
    have hstrict : -(b - γ / 2) - F t₀ x₀ (W_l t₀ x₀) p
        (Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) < 0 := hk₀
    -- Continuity of `F` yields a neighborhood `ball (t₀, x₀) r_F` of strict inequality.
    have hnbhd : ∃ r_F > 0, ∀ s y val (q : MultiState d),
        dist (s, y) (t₀, x₀) < r_F → |val - W_l t₀ x₀| < r_F → ‖q - p‖ < r_F →
        -(b - γ / 2) - F s y val q (Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) < 0 := by
      by_contra hno; push Not at hno
      choose sf yf vf qf hds hdv hdq hge using fun k : ℕ ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hst : Tendsto sf atTop (𝓝 t₀) := tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (le_max_left _ _).trans (hds k).le) h0
      have hyt : Tendsto yf atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ (le_max_right |sf k - t₀| _).trans (hds k).le) h0
      have hvt : Tendsto vf atTop (𝓝 (W_l t₀ x₀)) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using (hdv k).le) h0
      have hqt : Tendsto qf atTop (𝓝 p) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hdq k).le) h0
      have hFl := hF_cont sf yf vf qf (fun _ ↦ Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ))
        t₀ x₀ (W_l t₀ x₀) p (Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ))
        hst hyt hvt hqt (fun _ _ ↦ tendsto_const_nhds)
      have hlim := ge_of_tendsto (tendsto_const_nhds.sub hFl) (Eventually.of_forall hge)
      linarith
    obtain ⟨r_F, hr_F, hF_strict⟩ := hnbhd
    obtain ⟨δ₁, hδ₁, hjet_bd⟩ := hjet.2 (γ / 4) (by positivity)
    have hsup_mem_nhds : Q ∈ 𝓝 (t₀, x₀) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hmem) hQ_int_sub
    obtain ⟨ρ_sup, hρ_sup, hsup_gt⟩ := Metric.eventually_nhds_iff.mp
      ((hsup_c.continuousAt hsup_mem_nhds).eventually
        (lt_mem_nhds (by
          change W_l t₀ x₀ + (u_sup t₀ x₀ - W_l t₀ x₀) / 2 < u_sup t₀ x₀; linarith :
          W_l t₀ x₀ + (u_sup t₀ x₀ - W_l t₀ x₀) / 2 < Function.uncurry u_sup (t₀, x₀))))
    -- Choose small radius `r > 0` inside `Q_int`, `ball (t₀, x₀) δ₁`, and `ball (t₀, x₀) r_F`.
    let r_int : ℝ := min (min t₀ (T - t₀)) (R - ‖x₀‖) / 2
    have hr_int : 0 < r_int := by
      have h1 : 0 < t₀ := hmem.1.1; have h2 : 0 < T - t₀ := sub_pos.mpr hmem.1.2
      have h3 : 0 < R - ‖x₀‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hmem.2)
      dsimp [r_int]; positivity
    let M_Y : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Y i j|) + γ + 1
    let r_val : ℝ := min r_F (u_sup t₀ x₀ - W_l t₀ x₀) / (4 * (|b| + ‖p‖ + M_Y + γ + 1))
    let r_grad : ℝ := r_F / (2 * (M_Y + 1))
    let r : ℝ := min (min (min δ₁ r_int) (min r_F ρ_sup)) (min (min r_val r_grad) 1) / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hr_half : r ≤ min (min (min δ₁ r_int) (min r_F ρ_sup)) (min (min r_val r_grad) 1) :=
      div_le_self (by positivity) (by norm_num)
    have hr_half_lt : r < min (min (min δ₁ r_int) (min r_F ρ_sup)) (min (min r_val r_grad) 1) :=
      half_lt_self (by positivity)
    have hr_δ₁ : r < δ₁ := hr_half_lt.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hr_int_le : r ≤ r_int := hr_half.trans
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hr_F : r < r_F := hr_half_lt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_sup : r < ρ_sup := hr_half_lt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hr_val : r ≤ r_val := hr_half.trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hr_grad : r ≤ r_grad := hr_half.trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hr_one : r ≤ 1 := hr_half.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    let K : Set (ℝ × MultiState d) := closedBall (t₀, x₀) r
    have hK_int : K ⊆ Q_int := fun ⟨s, y⟩ hsy ↦ by
      have hd : dist (s, y) (t₀, x₀) ≤ r := by simpa [K, mem_closedBall] using hsy
      have hdt : |s - t₀| ≤ r_int := (le_max_left _ _).trans (hd.trans hr_int_le)
      have hdx : ‖y - x₀‖ ≤ r_int := by
        have : dist y x₀ ≤ r_int := (le_max_right |s - t₀| _).trans (hd.trans hr_int_le)
        simpa [dist_eq_norm] using this
      have h1 : r_int ≤ t₀ / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      have h2 : r_int ≤ (T - t₀) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      have h3 : r_int ≤ (R - ‖x₀‖) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      rw [abs_le] at hdt
      refine ⟨⟨by linarith only [hdt.1, h1, hmem.1.1], by linarith only [hdt.2, h2, hmem.1.2]⟩, ?_⟩
      rw [mem_ball, dist_zero_right]
      have htr := norm_add_le x₀ (y - x₀); rw [add_sub_cancel] at htr
      have h3' : R - ‖x₀‖ > 0 := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hmem.2)
      linarith only [htr, hdx, h3, h3']
    -- Construct the smooth bump `φ` strictly below `W_l` on `K \ ball (t₀, x₀) (r / 2)`
    -- and strictly above `W_l t₀ x₀` near `(t₀, x₀)`.
    let η : ℝ := min ((γ / 16 : ℝ) * min (r / 2) ((r / 2) ^ 2))
      (min (r_F / 4) ((u_sup t₀ x₀ - W_l t₀ x₀) / 4))
    have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    let ρ_s : ℝ := η / (2 * γ)
    have hρ_s : 0 < ρ_s := by dsimp [ρ_s]; positivity
    let φ : ℝ → MultiState d → ℝ := fun s y ↦
      W_l t₀ x₀ + η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x₀) -
        (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) + ‖y - x₀‖ ^ 2)
    -- 1. `φ ≤ W_l` on `K \ ball (t₀, x₀) (r / 2)` (hence on `sphere (t₀, x₀) r`).
    have hφ_bdy : ∀ s y, (s, y) ∈ K → r / 2 ≤ dist (s, y) (t₀, x₀) → φ s y < W_l s y :=
      fun s y hsy hdist_lo ↦ by
        have hd_lt : dist (s, y) (t₀, x₀) < δ₁ :=
          (by simpa [K, mem_closedBall] using hsy : dist (s, y) (t₀, x₀) ≤ r).trans_lt hr_δ₁
        have hlo := hjet_bd s y (hK_int hsy) hd_lt
        have hsq_ge : |s - t₀| ≤ Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg ρ_s])
        have hsum_ge : min (r / 2) ((r / 2) ^ 2) ≤ |s - t₀| + ‖y - x₀‖ ^ 2 := by
          have hmax : r / 2 ≤ max |s - t₀| (dist y x₀) := hdist_lo
          rcases max_choice |s - t₀| (dist y x₀) with h1 | h2
          · rw [h1] at hmax
            exact (min_le_left _ _).trans (by linarith only [hmax, sq_nonneg ‖y - x₀‖])
          · rw [h2, dist_eq_norm] at hmax
            calc min (r / 2) ((r / 2) ^ 2)
                ≤ (r / 2) ^ 2 := min_le_right _ _
              _ ≤ ‖y - x₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hmax 2
              _ ≤ |s - t₀| + ‖y - x₀‖ ^ 2 := le_add_of_nonneg_left (abs_nonneg _)
        have hη_le : η ≤ (γ / 16 : ℝ) * min (r / 2) ((r / 2) ^ 2) := min_le_left _ _
        have hη_lt : η < (γ / 4 : ℝ) * (|s - t₀| + ‖y - x₀‖ ^ 2) := by
          have hmin_pos : 0 < min (r / 2) ((r / 2) ^ 2) := by positivity
          have h1 : (γ / 16 : ℝ) * min (r / 2) ((r / 2) ^ 2) <
              (γ / 4 : ℝ) * min (r / 2) ((r / 2) ^ 2) :=
            mul_lt_mul_of_pos_right (by linarith only [hγ]) hmin_pos
          have h2 : (γ / 4 : ℝ) * min (r / 2) ((r / 2) ^ 2) ≤
              (γ / 4 : ℝ) * (|s - t₀| + ‖y - x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_ge (by linarith only [hγ])
          linarith only [hη_le, h1, h2]
        have hterm_le : (γ / 2 : ℝ) * |s - t₀| ≤
            (γ / 2 : ℝ) * Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge (by linarith only [hγ])
        dsimp only [φ]
        linarith only [hlo, hη_lt, hterm_le]
    -- 2. `φ` is continuous and `≤ u_sup` on `K`.
    have hφ_cont : Continuous (Function.uncurry φ) := by
      refine ((((continuous_const.add (continuous_const.mul
        (continuous_fst.sub continuous_const))).add
        (continuous_const.inner (continuous_snd.sub continuous_const))).add ?_).sub
        (continuous_const.mul ((Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_const).pow 2).add continuous_const)).add
          ((continuous_snd.sub continuous_const).norm.pow 2))))
      refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦ ?_)
      exact (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
        (continuous_snd.sub continuous_const))).mul
        ((EuclideanSpace.proj i).continuous.comp (continuous_snd.sub continuous_const))
    have hφ_le_sup : ∀ s y, (s, y) ∈ K → φ s y ≤ u_sup s y := fun s y hsy ↦ by
      have hd_r : dist (s, y) (t₀, x₀) ≤ r := by simpa [K, mem_closedBall] using hsy
      have hd_sup : dist (s, y) (t₀, x₀) < ρ_sup := hd_r.trans_lt hr_sup
      have hsup := hsup_gt hd_sup
      have hdt : |s - t₀| ≤ r := (le_max_left _ _).trans hd_r
      have hdx : ‖y - x₀‖ ≤ r := by
        simpa [dist_eq_norm] using (le_max_right |s - t₀| _).trans hd_r
      have hr1 : r ≤ 1 := hr_one
      have hY_bd : |matQuad Y (y - x₀)| ≤ M_Y * ‖y - x₀‖ ^ 2 :=
        perron_matQuad_abs_le Y (y - x₀) (by dsimp [M_Y]; linarith only [hγ])
      have hval_diff : φ s y - W_l t₀ x₀ ≤
          η + (|b| + ‖p‖ + M_Y) * r := by
        have hb_bd : b * (s - t₀) ≤ |b| * r := by
          have := (le_abs_self (b * (s - t₀))).trans_eq (abs_mul _ _)
          exact this.trans (mul_le_mul_of_nonneg_left hdt (abs_nonneg _))
        have hp_bd : ⟪p, y - x₀⟫_ℝ ≤ ‖p‖ * r :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg _))
        have hq_bd : (1 / 2 : ℝ) * matQuad Y (y - x₀) ≤ M_Y * r := by
          have h1 := (le_abs_self _).trans hY_bd
          have h2 : ‖y - x₀‖ ^ 2 ≤ r := by nlinarith [norm_nonneg (y - x₀)]
          have hMY_nn : 0 ≤ M_Y := by dsimp [M_Y]; positivity
          nlinarith
        have hnn : 0 ≤ (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) + ‖y - x₀‖ ^ 2) := by
          positivity
        dsimp only [φ]; linarith
      have hsup' : W_l t₀ x₀ + (u_sup t₀ x₀ - W_l t₀ x₀) / 2 < u_sup s y := hsup
      have hη_sup : η ≤ (u_sup t₀ x₀ - W_l t₀ x₀) / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hr_v : r ≤ r_val := hr_val
      have hlin_bd : (|b| + ‖p‖ + M_Y) * r ≤ (u_sup t₀ x₀ - W_l t₀ x₀) / 4 := by
        have hden : 0 < |b| + ‖p‖ + M_Y + γ + 1 := by dsimp [M_Y]; positivity
        calc (|b| + ‖p‖ + M_Y) * r
            ≤ (|b| + ‖p‖ + M_Y + γ + 1) * r_val :=
              mul_le_mul (by linarith only [hγ]) hr_v hr.le hden.le
          _ = min r_F (u_sup t₀ x₀ - W_l t₀ x₀) / 4 := by dsimp [r_val]; field_simp [hden.ne']
          _ ≤ (u_sup t₀ x₀ - W_l t₀ x₀) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith only [hval_diff, hη_sup, hlin_bd, hsup']
    have hφ_sub : IsMultiSecondOrderSubsolution F (ball (t₀, x₀) r) φ :=
      perron_bump_subsolution hDeg hjet.1 hγ hη hρ_s hr hr_F hr_one
        ((min_le_right _ _).trans (min_le_left _ _)) rfl le_rfl
        (by
          have hden : 0 < |b| + ‖p‖ + M_Y + γ + 1 := by dsimp [M_Y]; positivity
          calc (|b| + ‖p‖ + M_Y + γ) * r
              ≤ (|b| + ‖p‖ + M_Y + γ + 1) * r_val :=
                mul_le_mul (by linarith only []) hr_val hr.le hden.le
            _ = min r_F (u_sup t₀ x₀ - W_l t₀ x₀) / 4 := by dsimp [r_val]; field_simp [hden.ne']
            _ ≤ r_F / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        hr_grad (by
          dsimp [r_grad]
          have hMp : 0 < M_Y := by dsimp [M_Y]; positivity
          rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hMp])]
          nlinarith only [hMp, hr_F, hr])
        hF_strict
    let W_new : ℝ → MultiState d → ℝ := fun s y ↦
      @ite ℝ ((s, y) ∈ K) (Classical.propDecidable _) (max (W_u s y) (φ s y)) (W_u s y)
    have hW_new_mem : W_new ∈ 𝒮 :=
      perron_glue_mem hr hK_int hWu_mem
        (fun s y hK hd ↦ (hφ_bdy s y hK hd).le.trans
          ((lscEnv_le_self_le_uscEnv hW_bd (hQ_int_sub (hK_int hK))).1.trans
            (lscEnv_le_self_le_uscEnv hW_bd (hQ_int_sub (hK_int hK))).2))
        hφ_cont hφ_le_sup hφ_sub
    -- On a neighborhood of `(t₀, x₀)`, `W ≥ W_new ≥ φ > W_l t₀ x₀ + η / 2`, contradicting `W_l`!
    exact perron_lsc_bump_contra hQ0 hη hγ hρ_s hr rfl (fun t x hq ↦ (hW_bd t x hq).2) rfl
      rfl hφ_cont hW_new_mem

/-- **16.12 Perron's method existence and uniqueness of continuous viscosity solutions**
(`[crandallishii1992]`, Theorem 4.1).
Given a continuous Hamiltonian `F` on `Q = [0, T] × closedBall 0 R`, continuous barriers
`u_sub` (viscosity subsolution) and `u_sup` (viscosity supersolution) satisfying
`u_sub ≤ u_sup` on `Q` and `u_sub = u_sup` on the parabolic boundary `∂_p Q`, and a comparison
principle for USC subsolutions versus LSC supersolutions on `Q`, the Perron candidate
`W := perronCandidate F Q u_sub u_sup` satisfies:
1. `u_sub ≤ W ≤ u_sup` on `Q`,
2. `W` is continuous on `Q`,
3. `IsMultiSecondOrderSolution F (Ioo 0 T ×ˢ ball 0 R) W`,
4. `W` agrees with `u_sub` (`= u_sup`) on `∂_p Q`,
5. Uniqueness: any continuous viscosity solution matching the boundary equals `W` on `Q`.

Proved via the genuine USC envelope subsolution lemma (compactness + quadratic perturbation) and
the LSC envelope supersolution quadratic bump lemma (`multi_viscosity_subsolution_sup`).
This differs from [crandallishii1992] (Theorem 4.1) by stating comparison explicitly as the
hypothesis `hcomp` so it works seamlessly with both `multi_viscosity_comparison_semiconvex` and
`multi_viscosity_comparison_of_ishii`. -/
@[main_result, cite crandallishii1992 "Theorem 4.1, Perron's method existence"
  (relation := adapted)]
theorem multi_perron_existence_unique
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hDeg : IsMultiDegenerateElliptic F)
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {u_sub u_sup : ℝ → MultiState d → ℝ}
    (hsub_c : ContinuousOn (Function.uncurry u_sub) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hsup_c : ContinuousOn (Function.uncurry u_sup) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hsub_v : IsMultiSecondOrderSubsolution F (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) u_sub)
    (hsup_v : IsMultiSecondOrderSupersolution F (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) u_sup)
    (hbar : ∀ t x, (t, x) ∈ Icc 0 T ×ˢ closedBall (0 : MultiState d) R → u_sub t x ≤ u_sup t x)
    (hbdy_T : ∀ x ∈ closedBall (0 : MultiState d) R, u_sub T x = u_sup T x)
    (hbdy_S : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, u_sub t x = u_sup t x)
    (hcomp : ∀ u v : ℝ → MultiState d → ℝ,
      UpperSemicontinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) →
      LowerSemicontinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) →
      IsMultiSecondOrderSubsolution F (Ioo 0 T ×ˢ ball (0 : MultiState d) R) u →
      IsMultiSecondOrderSupersolution F (Ioo 0 T ×ˢ ball (0 : MultiState d) R) v →
      (∀ x ∈ closedBall (0 : MultiState d) R, u T x ≤ v T x) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, u t x ≤ v t x) →
      ∀ t x, (t, x) ∈ Icc 0 T ×ˢ closedBall (0 : MultiState d) R → u t x ≤ v t x) :
    let Q := Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R
    let Q_int := Ioo (0 : ℝ) T ×ˢ ball (0 : MultiState d) R
    let W := perronCandidate F Q Q_int u_sub u_sup
    (∀ t x, (t, x) ∈ Q → u_sub t x ≤ W t x ∧ W t x ≤ u_sup t x) ∧
    ContinuousOn (Function.uncurry W) Q ∧
    IsMultiSecondOrderSolution F Q_int W ∧
    (∀ x ∈ closedBall (0 : MultiState d) R, W T x = u_sub T x) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, W t x = u_sub t x) ∧
    (∀ W' : ℝ → MultiState d → ℝ,
      ContinuousOn (Function.uncurry W') Q →
      IsMultiSecondOrderSolution F Q_int W' →
      (∀ x ∈ closedBall (0 : MultiState d) R, W' T x = u_sub T x) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, W' t x = u_sub t x) →
      ∀ t x, (t, x) ∈ Q → W' t x = W t x) := by
  intro Q Q_int W
  let _ := hR
  let 𝒮 := perronFamily F Q Q_int u_sub u_sup
  have hQ_int_sub : Q_int ⊆ Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    ⟨⟨ht.1.le, ht.2.le⟩, ball_subset_closedBall hx⟩
  have hsub_int : IsMultiSecondOrderSubsolution F Q_int u_sub := by
    intro t x a p X hmem hjet
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod isOpen_ball) (t, x) hmem
    refine hsub_v t x a p X (hQ_int_sub hmem) ⟨hjet.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbd⟩ := hjet.2 ε hε
    exact ⟨min δ ρ, lt_min hδ hρ, fun s y _ hd ↦
      hbd s y (hρ_sub (hd.trans_le (min_le_right _ _))) (hd.trans_le (min_le_left _ _))⟩
  have hsub_mem : u_sub ∈ 𝒮 :=
    ⟨hsub_int, hsub_c.upperSemicontinuousOn, fun t x hq ↦ ⟨le_rfl, hbar t x hq⟩⟩
  have h𝒮_ne : 𝒮.Nonempty := ⟨u_sub, hsub_mem⟩
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hW_bar : ∀ t x, (t, x) ∈ Q → u_sub t x ≤ W t x ∧ W t x ≤ u_sup t x := fun t x hq ↦ by
    have hbdd : BddAbove ((fun w : ℝ → MultiState d → ℝ ↦ w t x) '' 𝒮) :=
      ⟨u_sup t x, by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 t x hq).2⟩
    exact ⟨le_csSup hbdd ⟨u_sub, hsub_mem, rfl⟩,
      csSup_le (h𝒮_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 t x hq).2)⟩
  -- Global constant bounds `m ≤ W ≤ M` on compact `Q`.
  obtain ⟨m_b, hm_b⟩ := (hQc.image_of_continuousOn hsub_c).isBounded.subset_closedBall 0
  obtain ⟨M_b, hM_b⟩ := (hQc.image_of_continuousOn hsup_c).isBounded.subset_closedBall 0
  let m : ℝ := -max m_b 0
  let M : ℝ := max M_b 0
  have hW_bd : ∀ t x, (t, x) ∈ Q → m ≤ W t x ∧ W t x ≤ M := fun t x hq ↦ by
    have h1 := hm_b ⟨(t, x), hq, rfl⟩
    have h2 := hM_b ⟨(t, x), hq, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1 h2
    have hm1 : m ≤ u_sub t x := by
      have h1' : -m_b ≤ u_sub t x := (abs_le.mp h1).1
      dsimp only [m]; linarith [le_max_left m_b 0]
    have hM1 : u_sup t x ≤ M := by
      have h2' : u_sup t x ≤ M_b := (abs_le.mp h2).2
      dsimp only [M]; linarith [le_max_left M_b 0]
    exact ⟨hm1.trans (hW_bar t x hq).1, (hW_bar t x hq).2.trans hM1⟩
  let W_u := uscEnv Q W
  let W_l := lscEnv Q W
  have hWu_usc : UpperSemicontinuousOn (Function.uncurry W_u) Q :=
    uscEnv_upperSemicontinuousOn hW_bd
  have hWl_lsc : LowerSemicontinuousOn (Function.uncurry W_l) Q :=
    lscEnv_lowerSemicontinuousOn hW_bd
  have hWu_sub : IsMultiSecondOrderSubsolution F Q_int W_u :=
    perron_usc_subsolution hF_cont h𝒮_ne hW_bd hWu_usc
  -- Step 1b: Therefore `W_u ∈ 𝒮`, so `W_u = W` on `Q`!
  have hWu_mem : W_u ∈ 𝒮 := ⟨hWu_sub, hWu_usc, fun t x hq ↦
      ⟨(hW_bar t x hq).1.trans (lscEnv_le_self_le_uscEnv hW_bd hq).2,
        (env_eq_of_continuous_sandwich hsub_c hsup_c
          (fun s y h ↦ (hW_bar s y h).1) (fun s y h ↦ (hW_bar s y h).2) hq).2⟩⟩
  have hWu_eq_W : ∀ t x, (t, x) ∈ Q → W_u t x = W t x := fun t x hq ↦
    le_antisymm (le_csSup ⟨u_sup t x, by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2 t x hq).2⟩
      ⟨W_u, hWu_mem, rfl⟩) (lscEnv_le_self_le_uscEnv hW_bd hq).2
  have hWl_sup : IsMultiSecondOrderSupersolution F Q_int W_l :=
    perron_lsc_supersolution hDeg hF_cont hsup_c hsup_v hW_bar hW_bd hWu_mem hWu_eq_W
  -- Step 3: Boundary pinning + comparison yields `W_l = W = W_u` on `Q`!
  have hbdy_T_env : ∀ x ∈ closedBall (0 : MultiState d) R, W_u T x ≤ W_l T x := fun x hx ↦ by
    have h := env_eq_of_continuous_sandwich hsub_c hsup_c
      (fun s y hq ↦ (hW_bar s y hq).1) (fun s y hq ↦ (hW_bar s y hq).2) ⟨⟨hT.le, le_rfl⟩, hx⟩
    linarith [hbdy_T x hx]
  have hbdy_S_env : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R,
      W_u t x ≤ W_l t x := fun t ht x hx ↦ by
    have h := env_eq_of_continuous_sandwich hsub_c hsup_c
      (fun s y hq ↦ (hW_bar s y hq).1) (fun s y hq ↦ (hW_bar s y hq).2)
      ⟨ht, sphere_subset_closedBall hx⟩
    linarith [hbdy_S t ht x hx]
  have hWu_le_Wl : ∀ t x, (t, x) ∈ Q → W_u t x ≤ W_l t x :=
    hcomp W_u W_l hWu_usc hWl_lsc hWu_sub hWl_sup hbdy_T_env hbdy_S_env
  have hWeq_u : ∀ t x, (t, x) ∈ Q → W_u t x = W t x := fun t x hq ↦
    le_antisymm ((hWu_le_Wl t x hq).trans (lscEnv_le_self_le_uscEnv hW_bd hq).1)
      (lscEnv_le_self_le_uscEnv hW_bd hq).2
  have hWeq_l : ∀ t x, (t, x) ∈ Q → W_l t x = W t x := fun t x hq ↦
    le_antisymm (lscEnv_le_self_le_uscEnv hW_bd hq).1
      ((lscEnv_le_self_le_uscEnv hW_bd hq).2.trans (hWu_le_Wl t x hq))
  have hW_cont : ContinuousOn (Function.uncurry W) Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_lower_upperSemicontinuous.mpr ⟨?_, ?_⟩
    · refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ ?_
      refine isOpen_iff_mem_nhds.mpr fun ⟨⟨t, x⟩, hq⟩ ha ↦ ?_
      have ha' : W_l t x > a := by rwa [hWeq_l t x hq]
      have hnh := hWl_lsc (t, x) hq a ha'
      rw [eventually_nhdsWithin_iff] at hnh
      filter_upwards [continuous_subtype_val.continuousAt.eventually hnh] with ⟨⟨s, y⟩, hsy⟩ h
      change a < W s y; rw [← hWeq_l s y hsy]; exact h hsy
    · refine upperSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ ?_
      refine isOpen_iff_mem_nhds.mpr fun ⟨⟨t, x⟩, hq⟩ ha ↦ ?_
      have ha' : W_u t x < a := by rwa [hWeq_u t x hq]
      have hnh := hWu_usc (t, x) hq a ha'
      rw [eventually_nhdsWithin_iff] at hnh
      filter_upwards [continuous_subtype_val.continuousAt.eventually hnh] with ⟨⟨s, y⟩, hsy⟩ h
      change W s y < a; rw [← hWeq_u s y hsy]; exact h hsy
  have hW_sol : IsMultiSecondOrderSolution F Q_int W := by
    constructor
    · intro t x a p X hmem hjet
      have heq_j : IsMultiParabolicSuperjet Q_int W_u t x a p X := by
        refine ⟨hjet.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hbd⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        rw [hWeq_u s y (hQ_int_sub hq), hWeq_u t x (hQ_int_sub hmem)]
        exact hbd s y hq hd
      rw [← hWeq_u t x (hQ_int_sub hmem)]
      exact hWu_sub t x a p X hmem heq_j
    · intro t x b p Y hmem hjet
      have heq_j : IsMultiParabolicSubjet Q_int W_l t x b p Y := by
        refine ⟨hjet.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hbd⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        rw [hWeq_l s y (hQ_int_sub hq), hWeq_l t x (hQ_int_sub hmem)]
        exact hbd s y hq hd
      rw [← hWeq_l t x (hQ_int_sub hmem)]
      exact hWl_sup t x b p Y hmem heq_j
  have hW_bdy_T : ∀ x ∈ closedBall (0 : MultiState d) R, W T x = u_sub T x := fun x hx ↦
    le_antisymm ((hW_bar T x ⟨⟨hT.le, le_rfl⟩, hx⟩).2.trans_eq (hbdy_T x hx).symm)
      (hW_bar T x ⟨⟨hT.le, le_rfl⟩, hx⟩).1
  have hW_bdy_S : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, W t x = u_sub t x :=
    fun t ht x hx ↦ le_antisymm
      ((hW_bar t x ⟨ht, sphere_subset_closedBall hx⟩).2.trans_eq (hbdy_S t ht x hx).symm)
      (hW_bar t x ⟨ht, sphere_subset_closedBall hx⟩).1
  refine ⟨hW_bar, hW_cont, hW_sol, hW_bdy_T, hW_bdy_S, fun W' hW'c hW's hT' hS' t x hq ↦ ?_⟩
  exact le_antisymm
    (hcomp W' W hW'c.upperSemicontinuousOn hW_cont.lowerSemicontinuousOn hW's.1 hW_sol.2
      (fun y hy ↦ by rw [hT' y hy, hW_bdy_T y hy])
      (fun s hs y hy ↦ by rw [hS' s hs y hy, hW_bdy_S s hs y hy]) t x hq)
    (hcomp W W' hW_cont.upperSemicontinuousOn hW'c.lowerSemicontinuousOn hW_sol.1 hW's.2
      (fun y hy ↦ by rw [hW_bdy_T y hy, hT' y hy])
      (fun s hs y hy ↦ by rw [hW_bdy_S s hs y hy, hS' s hs y hy]) t x hq)
end PerronExistence
end OptimizationDynamics.OptimalControl.Stochastic
