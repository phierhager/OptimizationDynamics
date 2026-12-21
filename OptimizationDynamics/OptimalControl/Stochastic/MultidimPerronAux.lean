/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosity

/-! # Helper Lemmas for Perron's Method (`16.12`)

Supporting envelopes (`uscEnv`, `lscEnv`), Perron admissible family and candidate, matrix norm
bounds, smooth bump subsolution, and local gluing helper used by `MultidimPerron`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim
section PerronExistence

variable {d : ℕ}
/-- Upper semicontinuous envelope of `w : ℝ → MultiState d → ℝ` relative to `Q`. -/
def uscEnv (Q : Set (ℝ × MultiState d)) (w : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) : ℝ :=
  sInf {M : ℝ | ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ → w s y ≤ M}

/-- Lower semicontinuous envelope of `w : ℝ → MultiState d → ℝ` relative to `Q`. -/
def lscEnv (Q : Set (ℝ × MultiState d)) (w : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) : ℝ :=
  sSup {m : ℝ | ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ → m ≤ w s y}

/-- Ordering `lscEnv Q w ≤ w ≤ uscEnv Q w` on `Q` for bounded functions. -/
lemma lscEnv_le_self_le_uscEnv {Q : Set (ℝ × MultiState d)} {w : ℝ → MultiState d → ℝ}
    {m M : ℝ} (hbd : ∀ t x, (t, x) ∈ Q → m ≤ w t x ∧ w t x ≤ M)
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q) :
    lscEnv Q w t x ≤ w t x ∧ w t x ≤ uscEnv Q w t x := by
  constructor
  · refine csSup_le ⟨m, 1, one_pos, fun s y h _ ↦ (hbd s y h).1⟩ ?_
    rintro c ⟨δ, hδ, hc⟩
    exact hc t x hmem (by simp [hδ])
  · refine le_csInf ⟨M, 1, one_pos, fun s y h _ ↦ (hbd s y h).2⟩ ?_
    rintro c ⟨δ, hδ, hc⟩
    exact hc t x hmem (by simp [hδ])

/-- `uscEnv Q w` is upper semicontinuous on `Q` (for bounded `w`). -/
lemma uscEnv_upperSemicontinuousOn {Q : Set (ℝ × MultiState d)} {w : ℝ → MultiState d → ℝ}
    {m M : ℝ} (hbd : ∀ t x, (t, x) ∈ Q → m ≤ w t x ∧ w t x ≤ M) :
    UpperSemicontinuousOn (Function.uncurry (uscEnv Q w)) Q := by
  intro ⟨t, x⟩ hmem c hc
  have hne : {c : ℝ | ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ → w s y ≤ c}.Nonempty :=
    ⟨M, 1, one_pos, fun s y h _ ↦ (hbd s y h).2⟩
  obtain ⟨M', ⟨δ, hδ, hM'⟩, hM'_lt⟩ := exists_lt_of_csInf_lt hne hc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (t, x) hδ] with ⟨s, y⟩ hd hq
  have hρ : 0 < δ - dist (s, y) (t, x) := sub_pos.mpr (by simpa [mem_ball] using hd)
  have hle : uscEnv Q w s y ≤ M' := csInf_le
    ⟨m, by rintro a ⟨δ', hδ', ha⟩; exact (hbd s y hq).1.trans (ha s y hq (by simp [hδ']))⟩
    ⟨δ - dist (s, y) (t, x), hρ, fun s' y' hq' hd' ↦
      hM' s' y' hq' (lt_of_le_of_lt (dist_triangle (s', y') (s, y) (t, x)) (by linarith))⟩
  exact hle.trans_lt hM'_lt

/-- `lscEnv Q w` is lower semicontinuous on `Q` (for bounded `w`). -/
lemma lscEnv_lowerSemicontinuousOn {Q : Set (ℝ × MultiState d)} {w : ℝ → MultiState d → ℝ}
    {m M : ℝ} (hbd : ∀ t x, (t, x) ∈ Q → m ≤ w t x ∧ w t x ≤ M) :
    LowerSemicontinuousOn (Function.uncurry (lscEnv Q w)) Q := by
  intro ⟨t, x⟩ hmem c hc
  have hne : {c : ℝ | ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ → c ≤ w s y}.Nonempty :=
    ⟨m, 1, one_pos, fun s y h _ ↦ (hbd s y h).1⟩
  obtain ⟨m', ⟨δ, hδ, hm'⟩, hm'_gt⟩ := exists_lt_of_lt_csSup hne hc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (t, x) hδ] with ⟨s, y⟩ hd hq
  have hρ : 0 < δ - dist (s, y) (t, x) := sub_pos.mpr (by simpa [mem_ball] using hd)
  have hge : m' ≤ lscEnv Q w s y := le_csSup
    ⟨M, by rintro a ⟨δ', hδ', ha⟩; exact (ha s y hq (by simp [hδ'])).trans (hbd s y hq).2⟩
    ⟨δ - dist (s, y) (t, x), hρ, fun s' y' hq' hd' ↦
      hm' s' y' hq' (lt_of_le_of_lt (dist_triangle (s', y') (s, y) (t, x)) (by linarith))⟩
  exact hm'_gt.trans_le hge

/-- Continuous barrier sandwiching pins `lscEnv Q w = uscEnv Q w` at boundary points. -/
lemma env_eq_of_continuous_sandwich {Q : Set (ℝ × MultiState d)}
    {u_sub w u_sup : ℝ → MultiState d → ℝ}
    (hsub_c : ContinuousOn (Function.uncurry u_sub) Q)
    (hsup_c : ContinuousOn (Function.uncurry u_sup) Q)
    (hlo : ∀ t x, (t, x) ∈ Q → u_sub t x ≤ w t x)
    (hhi : ∀ t x, (t, x) ∈ Q → w t x ≤ u_sup t x)
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q) :
    u_sub t x ≤ lscEnv Q w t x ∧ uscEnv Q w t x ≤ u_sup t x := by
  constructor
  · by_contra hlt; push Not at hlt
    let ε := (u_sub t x - lscEnv Q w t x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev := (hsub_c (t, x) hmem).tendsto.eventually (lt_mem_nhds (by linarith :
      u_sub t x - ε < u_sub t x))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp hev
    have hge : u_sub t x - ε ≤ lscEnv Q w t x := by
      refine le_csSup ?_ ⟨δ, hδ, fun s y hq hd ↦ (hbd hd hq).le.trans (hlo s y hq)⟩
      exact ⟨u_sup t x + 1, by
        rintro a ⟨δ', hδ', ha⟩
        exact (ha t x hmem (by simp [hδ'])).trans (by linarith [hhi t x hmem])⟩
    dsimp only [ε] at hge
    linarith [hge]
  · by_contra hlt; push Not at hlt
    let ε := (uscEnv Q w t x - u_sup t x) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev := (hsup_c (t, x) hmem).tendsto.eventually (gt_mem_nhds (by linarith :
      u_sup t x < u_sup t x + ε))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp hev
    have hle : uscEnv Q w t x ≤ u_sup t x + ε := by
      refine csInf_le ?_ ⟨δ, hδ, fun s y hq hd ↦ (hhi s y hq).trans (hbd hd hq).le⟩
      exact ⟨u_sub t x, by
        rintro a ⟨δ', hδ', ha⟩
        exact (hlo t x hmem).trans (ha t x hmem (by simp [hδ']))⟩
    dsimp only [ε] at hle
    linarith [hle]

/-- The Perron admissible family of USC viscosity subsolutions on `Q_int` trapped between
`u_sub` and `u_sup` on `Q`. -/
def perronFamily
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Q Q_int : Set (ℝ × MultiState d)) (u_sub u_sup : ℝ → MultiState d → ℝ) :
    Set (ℝ → MultiState d → ℝ) := {w | IsMultiSecondOrderSubsolution F Q_int w ∧
    UpperSemicontinuousOn (Function.uncurry w) Q ∧
    ∀ t x, (t, x) ∈ Q → u_sub t x ≤ w t x ∧ w t x ≤ u_sup t x}

/-- The Perron candidate `W(t, x) = sup { w(t, x) | w ∈ perronFamily F Q Q_int u_sub u_sup }`. -/
def perronCandidate
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Q Q_int : Set (ℝ × MultiState d)) (u_sub u_sup : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) : ℝ :=
  sSup ((fun w : ℝ → MultiState d → ℝ ↦ w t x) '' perronFamily F Q Q_int u_sub u_sup)
lemma perron_sqrt_add_sq_le (u v : ℝ) (hv : 0 ≤ v) :
    Real.sqrt (u ^ 2 + v ^ 2) ≤ |u| + v := Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg u) hv, by
    have h1 : 0 ≤ 2 * |u| * v := by positivity
    calc u ^ 2 + v ^ 2 = |u| ^ 2 + v ^ 2 := by rw [sq_abs]
      _ ≤ |u| ^ 2 + 2 * |u| * v + v ^ 2 := by linarith only [h1]
      _ = (|u| + v) ^ 2 := by ring⟩
lemma perron_matQuad_abs_le (Y : Matrix (Fin d) (Fin d) ℝ) (v : MultiState d)
    {M : ℝ} (hM : ∑ i : Fin d, ∑ j : Fin d, |Y i j| ≤ M) :
    |matQuad Y v| ≤ M * ‖v‖ ^ 2 := by
  calc |matQuad Y v|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |Y i j * v j * v i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |Y i j| * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hj (abs_nonneg _)) hi
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = (∑ i : Fin d, ∑ j : Fin d, |Y i j|) * ‖v‖ ^ 2 := by simp_rw [← Finset.sum_mul]
    _ ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
lemma perron_mulVec_norm_le (Y : Matrix (Fin d) (Fin d) ℝ) (v : MultiState d)
    {M : ℝ} (hM : ∑ i : Fin d, ∑ j : Fin d, |Y i j| ≤ M) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Y.mulVec (WithLp.ofLp v))‖ ≤ M * ‖v‖ := by
  have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hM
  have hsq : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Y.mulVec (WithLp.ofLp v))‖ ^ 2 ≤
      (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hc : ∀ i : Fin d, |∑ j : Fin d, Y i j * v j| ≤ (∑ j : Fin d, |Y i j|) * ‖v‖ := fun i ↦ by
      calc |∑ j, Y i j * v j| ≤ ∑ j, |Y i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |Y i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j, |Y i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
            have hnj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
            exact mul_le_mul_of_nonneg_left hnj (abs_nonneg _)
        _ = (∑ j, |Y i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    calc ∑ i : Fin d, (∑ j : Fin d, Y i j * v j) ^ 2
        = ∑ i, |∑ j, Y i j * v j| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ ∑ i, ((∑ j, |Y i j|) * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = (∑ i, (∑ j, |Y i j|) ^ 2) * ‖v‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ i, ∑ j, |Y i j|) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
          (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity) (sq_nonneg _)
      _ ≤ M ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hM 2) (sq_nonneg _)
      _ = (M * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin d) ℝ).symm (Y.mulVec (WithLp.ofLp v))),
    mul_nonneg hM_nn (norm_nonneg v)]
lemma matQuad_add_symm {X : Matrix (Fin d) (Fin d) ℝ} (hS : X.IsSymm)
    (u v : MultiState d) :
    matQuad X (u + v) = matQuad X u +
      2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (X.mulVec (WithLp.ofLp u)), v⟫_ℝ +
      matQuad X v := by
  have hsym : ∀ i j, X j i = X i j := fun i j ↦ congrFun (congrFun hS i) j
  have heucl_app : ∀ (w : Fin d → ℝ) (i : Fin d),
      ((EuclideanSpace.equiv (Fin d) ℝ).symm w) i = w i := fun _ _ ↦ rfl
  simp only [matQuad, PiLp.add_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, heucl_app, Matrix.mulVec,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hcross : ∑ i : Fin d, ∑ j : Fin d, X i j * u j * v i =
      ∑ i : Fin d, ∑ j : Fin d, X i j * v j * u i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym i j]; ring
  have hrhs : ∑ i : Fin d, ∑ j : Fin d, 2 * (v i * (X i j * u j)) =
      2 * ∑ i : Fin d, ∑ j : Fin d, X i j * u j * v i := by
    simp_rw [← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hcross, hrhs]
lemma perron_smooth_abs_tay (t₀ t₁ η : ℝ) (hη : 0 < η) :
    let g : ℝ → ℝ := fun s ↦ Real.sqrt ((s - t₀) ^ 2 + η ^ 2)
    let g' : ℝ := (t₁ - t₀) / Real.sqrt ((t₁ - t₀) ^ 2 + η ^ 2)
    |g'| ≤ 1 ∧ ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s - t₁| < δ →
      g s ≥ g t₁ + g' * (s - t₁) - ε * |s - t₁| := by
  intro g g'
  have hpos : ∀ s, 0 < (s - t₀) ^ 2 + η ^ 2 := fun s ↦ by positivity
  have hsqrt_pos : ∀ s, 0 < g s := fun s ↦ Real.sqrt_pos.mpr (hpos s)
  have hgp_le : |g'| ≤ 1 := by
    dsimp only [g']
    rw [abs_div, abs_of_pos (hsqrt_pos t₁), div_le_one (hsqrt_pos t₁)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have hconv : ∀ s : ℝ, g t₁ + g' * (s - t₁) ≤ g s := fun s ↦ by
    have hsq : (g t₁ + g' * (s - t₁)) ^ 2 ≤ (g s) ^ 2 := by
      have hg1 : g t₁ ^ 2 = (t₁ - t₀) ^ 2 + η ^ 2 := Real.sq_sqrt (hpos t₁).le
      have hgs : g s ^ 2 = (s - t₀) ^ 2 + η ^ 2 := Real.sq_sqrt (hpos s).le
      have hdiff : (g s) ^ 2 - (g t₁ + g' * (s - t₁)) ^ 2 =
          η ^ 2 * (s - t₁) ^ 2 / ((t₁ - t₀) ^ 2 + η ^ 2) := by
        have hsq1 : Real.sqrt ((t₁ - t₀) ^ 2 + η ^ 2) ^ 2 = (t₁ - t₀) ^ 2 + η ^ 2 :=
          Real.sq_sqrt (hpos t₁).le
        rw [hgs]
        dsimp only [g, g']
        have hden_ne : Real.sqrt ((t₁ - t₀) ^ 2 + η ^ 2) ≠ 0 := (hsqrt_pos t₁).ne'
        field_simp [hden_ne]
        rw [hsq1]; ring
      have hnn : 0 ≤ η ^ 2 * (s - t₁) ^ 2 / ((t₁ - t₀) ^ 2 + η ^ 2) := by positivity
      linarith
    nlinarith [hsqrt_pos s]
  refine ⟨hgp_le, fun ε hε ↦ ⟨1, one_pos, fun s _ ↦ ?_⟩⟩
  linarith [hconv s, mul_nonneg hε.le (abs_nonneg (s - t₁))]
lemma perron_bump_subsolution
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hDeg : IsMultiDegenerateElliptic F)
    {t₀ : ℝ} {x₀ : MultiState d} {c₀ b : ℝ} {p : MultiState d} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hYs : Y.IsSymm) {γ η ρ_s r r_F M_Y r_grad : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hρ_s : 0 < ρ_s) (hr : 0 < r) (hr_F : r < r_F)
    (hr1 : r ≤ 1) (hη_rF : η ≤ r_F / 4) (hρ_def : ρ_s = η / (2 * γ))
    (hMY_ge : (∑ i : Fin d, ∑ j : Fin d, |Y i j|) + γ + 1 ≤ M_Y)
    (hlin_rF : (|b| + ‖p‖ + M_Y + γ) * r ≤ r_F / 4)
    (hr_g : r ≤ r_grad) (hr_grad_bd : 2 * M_Y * r_grad < r_F)
    (hF_strict : ∀ s y val (q : MultiState d), dist (s, y) (t₀, x₀) < r_F →
      |val - c₀| < r_F → ‖q - p‖ < r_F →
      -(b - γ / 2) - F s y val q (Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) < 0) :
    IsMultiSecondOrderSubsolution F (ball (t₀, x₀) r) (fun s y ↦
      c₀ + η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x₀) -
        (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) + ‖y - x₀‖ ^ 2)) := by
  let φ : ℝ → MultiState d → ℝ := fun s y ↦
    c₀ + η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x₀) -
      (γ / 2 : ℝ) * (Real.sqrt ((s - t₀) ^ 2 + ρ_s ^ 2) + ‖y - x₀‖ ^ 2)
  have hYsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |Y i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMY_nn : 0 ≤ M_Y := by linarith only [hYsum_nn, hγ, hMY_ge]
  intro s y a' p' X' hsy hjet'
  have hd_lt : dist (s, y) (t₀, x₀) < r_F :=
    (by simpa [mem_ball] using hsy : dist (s, y) (t₀, x₀) < r).trans hr_F
  let g : ℝ → ℝ := fun τ ↦ Real.sqrt ((τ - t₀) ^ 2 + ρ_s ^ 2)
  let g' : ℝ := (s - t₀) / g s
  let φ_t : ℝ := b - (γ / 2 : ℝ) * g'
  let φ_p : MultiState d := p +
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Y.mulVec (WithLp.ofLp (y - x₀))) -
    γ • (y - x₀)
  let φ_H : Matrix (Fin d) (Fin d) ℝ := Y - γ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hφ_Hs : φ_H.IsSymm := hYs.sub (Matrix.isSymm_one.smul γ)
  have hφ_t_ge : b - γ / 2 ≤ φ_t := by
    obtain ⟨hgp, _⟩ := perron_smooth_abs_tay t₀ s ρ_s hρ_s
    have hgp2 : g' ≤ 1 := (abs_le.mp hgp).2
    have hmul : (γ / 2 : ℝ) * g' ≤ γ / 2 := by
      have := mul_le_mul_of_nonneg_left hgp2 (by linarith only [hγ] : (0 : ℝ) ≤ γ / 2)
      linarith only [this]
    dsimp only [φ_t]; linarith only [hmul]
  have hφ_val_bd : |φ s y - c₀| < r_F := by
    have hd_r : dist (s, y) (t₀, x₀) < r := by simpa [mem_ball] using hsy
    have hdt : |s - t₀| ≤ r := (le_max_left _ _).trans hd_r.le
    have hdx : ‖y - x₀‖ ≤ r := by
      simpa [dist_eq_norm] using (le_max_right |s - t₀| _).trans hd_r.le
    have hρ_le : (γ / 2 : ℝ) * ρ_s = η / 4 := by
      rw [hρ_def]; field_simp [hγ.ne']; ring
    have hg_le : g s ≤ |s - t₀| + ρ_s := perron_sqrt_add_sq_le (s - t₀) ρ_s hρ_s.le
    have hY_bd : |matQuad Y (y - x₀)| ≤ M_Y * ‖y - x₀‖ ^ 2 :=
      perron_matQuad_abs_le Y (y - x₀) (by linarith only [hMY_ge, hγ])
    have hlin : (|b| + ‖p‖ + M_Y + γ) * r ≤ r_F / 4 := hlin_rF
    have h1 : |b * (s - t₀)| ≤ |b| * r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
    have h2 : |⟪p, y - x₀⟫_ℝ| ≤ ‖p‖ * r :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg _))
    have h3 : |(1 / 2 : ℝ) * matQuad Y (y - x₀)| ≤ M_Y * r := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have : ‖y - x₀‖ ^ 2 ≤ r := by nlinarith [norm_nonneg (y - x₀)]
      nlinarith
    have h4 : |(γ / 2 : ℝ) * (g s + ‖y - x₀‖ ^ 2)| ≤ γ * r + η / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have : ‖y - x₀‖ ^ 2 ≤ r := by nlinarith [norm_nonneg (y - x₀)]
      nlinarith
    dsimp only [φ]
    have hsub : c₀ + η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ +
        (1 / 2 : ℝ) * matQuad Y (y - x₀) - (γ / 2 : ℝ) * (g s + ‖y - x₀‖ ^ 2) - c₀ =
        η + b * (s - t₀) + ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x₀) -
        (γ / 2 : ℝ) * (g s + ‖y - x₀‖ ^ 2) := by ring
    rw [hsub, abs_lt]
    have ha1 := abs_le.mp h1; have ha2 := abs_le.mp h2
    have ha3 := abs_le.mp h3; have ha4 := abs_le.mp h4
    exact ⟨by linarith, by linarith⟩
  have hφ_p_bd : ‖φ_p - p‖ < r_F := by
    have hmul_bd : ∀ v : MultiState d,
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Y.mulVec (WithLp.ofLp v))‖ ≤ M_Y * ‖v‖ :=
      fun v ↦ perron_mulVec_norm_le Y v (by linarith only [hMY_ge, hγ])
    have hd_r : dist (s, y) (t₀, x₀) < r := by simpa [mem_ball] using hsy
    have hdy : ‖y - x₀‖ < r := by
      simpa [dist_eq_norm] using (le_max_right |s - t₀| _).trans_lt hd_r
    rw [show φ_p - p = (EuclideanSpace.equiv (Fin d) ℝ).symm
      (Y.mulVec (WithLp.ofLp (y - x₀))) - γ • (y - x₀) by dsimp [φ_p]; abel]
    have h1 := norm_sub_le ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (Y.mulVec (WithLp.ofLp (y - x₀)))) (γ • (y - x₀))
    rw [norm_smul, Real.norm_of_nonneg hγ.le] at h1
    have h2 : 2 * M_Y * r_grad < r_F := hr_grad_bd
    have hγ_le : γ ≤ M_Y := by linarith only [hγ, hMY_ge, hYsum_nn]
    nlinarith [hmul_bd (y - x₀)]
  -- Compare `(a', p', X')` with the exact derivatives `(φ_t, φ_p, φ_H)` of `φ` at `(s, y)`!
  obtain ⟨ρ_loc, hρ_loc, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (s, y) hsy
  have hg_pos : 0 < (s - t₀) ^ 2 + ρ_s ^ 2 := by positivity
  have hg_hd : HasDerivAt g g' s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) ^ 2 + ρ_s ^ 2) (2 * (s - t₀)) s := by
      simpa [pow_one] using (((hasDerivAt_id s).sub_const t₀).pow 2).add_const (ρ_s ^ 2)
    convert h1.sqrt hg_pos.ne' using 1; dsimp only [g', g]; ring
  have hφ_sp : ∀ v : MultiState d,
      φ s (y + v) - φ s y = ⟪φ_p, v⟫_ℝ + (1 / 2 : ℝ) * matQuad φ_H v := fun v ↦ by
    have hsym : ∀ i j, Y j i = Y i j := fun i j ↦ congrFun (congrFun hYs i) j
    have hq_exp : matQuad Y (y + v - x₀) - matQuad Y (y - x₀) =
        2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
          (Y.mulVec (WithLp.ofLp (y - x₀))), v⟫_ℝ + matQuad Y v := by
      rw [show y + v - x₀ = (y - x₀) + v by abel, matQuad_add_symm hYs _ _]; ring
    have hn_exp : ‖y + v - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 = 2 * ⟪y - x₀, v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [show y + v - x₀ = (y - x₀) + v by abel, norm_add_sq_real]; ring
    have hI_q : matQuad φ_H v = matQuad Y v - γ * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [matQuad, φ_H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hp_ip : ⟪φ_p, v⟫_ℝ = ⟪p, v⟫_ℝ +
        ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
          (Y.mulVec (WithLp.ofLp (y - x₀))), v⟫_ℝ - γ * ⟪y - x₀, v⟫_ℝ := by
      simp only [φ_p, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hpy : ⟪p, y + v - x₀⟫_ℝ - ⟪p, y - x₀⟫_ℝ = ⟪p, v⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    dsimp only [φ]; rw [hI_q, hp_ip]
    have hγn : (γ / 2 : ℝ) * (‖y + v - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2) =
        γ * ⟪y - x₀, v⟫_ℝ + (γ / 2 : ℝ) * ‖v‖ ^ 2 := by rw [hn_exp]; ring
    linarith only [hq_exp, hγn, hpy]
  have ha_eq : a' = φ_t := by
    have hineq : ∀ ε > 0, |φ_t - a'| ≤ ε := fun ε hε ↦ by
      obtain ⟨δ_j, hδ_j, hbd_j⟩ := hjet'.2 (ε / 2) (half_pos hε)
      have hg_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hg_hd).bound
        (div_pos hε (by linarith : 0 < γ))
      obtain ⟨δ_g, hδ_g, hbd_g⟩ := Metric.eventually_nhds_iff.mp hg_o
      let t : ℝ := min (min δ_j δ_g) ρ_loc / 2
      have ht_p : 0 < t := by positivity
      have hplus : φ_t - a' ≤ ε := by
        have hmem_p : (s + t, y) ∈ ball (t₀, x₀) r := hρ_sub (by
          simp only [mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left,
            dist_self, abs_of_pos ht_p, max_eq_left ht_p.le]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le (min_le_right _ _))
        have h1 := hbd_j (s + t) y hmem_p (by
          simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left,
            dist_self, abs_of_pos ht_p, max_eq_left ht_p.le]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le
            ((min_le_left _ _).trans (min_le_left _ _)))
        have h2 := hbd_g (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_p]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le
            ((min_le_left _ _).trans (min_le_right _ _)))
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_p] at h2
        have h2' := (abs_le.mp h2).2
        have h1' : φ (s + t) y ≤ φ s y + a' * t + (ε / 2) * t := by
          have hz : matQuad X' 0 = 0 := by simp [matQuad]
          have hnsq : (0 : ℝ) ^ 2 = 0 := by norm_num
          change φ (s + t) y ≤ φ s y + a' * (s + t - s) + ⟪p', y - y⟫_ℝ +
            (1 / 2 : ℝ) * matQuad X' (y - y) + (ε / 2) * (|s + t - s| + ‖y - y‖ ^ 2) at h1
          rw [add_sub_cancel_left, sub_self, inner_zero_right, hz, norm_zero, hnsq,
            abs_of_pos ht_p] at h1
          linarith only [h1]
        have hdiff : φ (s + t) y - φ s y = b * t - (γ / 2 : ℝ) * (g (s + t) - g s) := by
          dsimp only [φ, g]; ring
        have hγe : (γ / 2 : ℝ) * ((ε / γ) * t) = (ε / 2) * t := by field_simp [hγ.ne']
        have h2m : (γ / 2 : ℝ) * (g (s + t) - g s) - (γ / 2 : ℝ) * (t * g') ≤ (ε / 2) * t := by
          have := mul_le_mul_of_nonneg_left h2' (by linarith only [hγ] : (0 : ℝ) ≤ γ / 2)
          rw [mul_sub] at this; linarith only [this, hγe]
        have hgt_mul : (φ_t - a') * t ≤ ε * t := by
          have hφt : φ_t * t = b * t - (γ / 2 : ℝ) * (t * g') := by dsimp only [φ_t]; ring
          rw [sub_mul]; linarith only [h1', hdiff, h2m, hφt]
        exact le_of_mul_le_mul_right hgt_mul ht_p
      have hminus : a' - φ_t ≤ ε := by
        have hmem_m : (s - t, y) ∈ ball (t₀, x₀) r := hρ_sub (by
          simp only [mem_ball, Prod.dist_eq, Real.dist_eq, show s - t - s = -t by ring,
            dist_self, abs_neg, abs_of_pos ht_p, max_eq_left ht_p.le]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le (min_le_right _ _))
        have h1 := hbd_j (s - t) y hmem_m (by
          simp only [Prod.dist_eq, Real.dist_eq, show s - t - s = -t by ring,
            dist_self, abs_neg, abs_of_pos ht_p, max_eq_left ht_p.le]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le
            ((min_le_left _ _).trans (min_le_left _ _)))
        have h2 := hbd_g (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht_p]
          exact (div_lt_self (by positivity) (by norm_num)).trans_le
            ((min_le_left _ _).trans (min_le_right _ _)))
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_p,
          show s + -t = s - t by ring] at h2
        have h2' := (abs_le.mp h2).2
        have h1' : φ (s - t) y ≤ φ s y - a' * t + (ε / 2) * t := by
          have hz : matQuad X' 0 = 0 := by simp [matQuad]
          have hnsq : (0 : ℝ) ^ 2 = 0 := by norm_num
          change φ (s - t) y ≤ φ s y + a' * (s - t - s) + ⟪p', y - y⟫_ℝ +
            (1 / 2 : ℝ) * matQuad X' (y - y) + (ε / 2) * (|s - t - s| + ‖y - y‖ ^ 2) at h1
          rw [show s - t - s = -t by ring, sub_self, inner_zero_right, hz, norm_zero, hnsq,
            abs_neg, abs_of_pos ht_p] at h1
          linarith only [h1]
        have hdiff : φ (s - t) y - φ s y = -(b * t) - (γ / 2 : ℝ) * (g (s - t) - g s) := by
          dsimp only [φ, g]; ring
        have hγe : (γ / 2 : ℝ) * ((ε / γ) * t) = (ε / 2) * t := by field_simp [hγ.ne']
        have h2m : (γ / 2 : ℝ) * (g (s - t) - g s) - (γ / 2 : ℝ) * (-t * g') ≤ (ε / 2) * t := by
          have := mul_le_mul_of_nonneg_left h2' (by linarith only [hγ] : (0 : ℝ) ≤ γ / 2)
          rw [mul_sub] at this; linarith only [this, hγe]
        have hgt_mul : (a' - φ_t) * t ≤ ε * t := by
          have hφt : φ_t * t = b * t + (γ / 2 : ℝ) * (-t * g') := by dsimp only [φ_t]; ring
          rw [sub_mul]; linarith only [h1', hdiff, h2m, hφt]
        exact le_of_mul_le_mul_right hgt_mul ht_p
      exact abs_le.mpr ⟨by linarith, hplus⟩
    have h0 : |φ_t - a'| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by simpa using hineq ε hε
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))).symm
  have hp_eq : p' = φ_p := by
    by_contra hne
    let v := φ_p - p'
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨δ_j, hδ_j, hbd_j⟩ := hjet'.2 1 one_pos
    let K_bd : ℝ := (1 / 2 : ℝ) * |matQuad X' v - matQuad φ_H v| + ‖v‖ ^ 2 + 1
    have hK_p : 0 < K_bd := by positivity
    let t : ℝ := min (min δ_j ρ_loc / (2 * ‖v‖)) (‖v‖ ^ 2 / (2 * K_bd))
    have ht_p : 0 < t := lt_min (by positivity) (by positivity)
    have hdt : t * ‖v‖ < min δ_j ρ_loc := by
      have hm := mul_le_mul_of_nonneg_right
        (min_le_left _ _ : t ≤ min δ_j ρ_loc / (2 * ‖v‖)) hv_pos.le
      have heq : min δ_j ρ_loc / (2 * ‖v‖) * ‖v‖ = min δ_j ρ_loc / 2 := by
        field_simp [hv_pos.ne']
      linarith [lt_min hδ_j hρ_loc]
    have hmem_v : (s, y + t • v) ∈ ball (t₀, x₀) r := hρ_sub (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hρ_loc],
        by simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_p.le] using
          hdt.trans_le (min_le_right _ _)⟩)
    have h1 := hbd_j s (y + t • v) hmem_v (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hδ_j], by
        simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_p.le] using
          hdt.trans_le (min_le_left _ _)⟩)
    have h2 := hφ_sp (t • v)
    have hqm : ∀ M : Matrix (Fin d) (Fin d) ℝ, matQuad M (t • v) = t ^ 2 * matQuad M v := fun M ↦ by
        simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [sub_self, mul_zero, abs_zero, zero_add, add_sub_cancel_left, inner_smul_right,
      hqm, norm_smul, Real.norm_of_nonneg ht_p.le, mul_pow] at h1 h2
    have hv_ip : ⟪φ_p, v⟫_ℝ - ⟪p', v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hle_K : t * ‖v‖ ^ 2 ≤ t ^ 2 * K_bd := by
      have hdiff_v : (1 / 2 : ℝ) * (matQuad X' v - matQuad φ_H v) + ‖v‖ ^ 2 ≤ K_bd := by
        have h1' : (1 / 2 : ℝ) * (matQuad X' v - matQuad φ_H v) ≤
            (1 / 2 : ℝ) * |matQuad X' v - matQuad φ_H v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        dsimp only [K_bd]; linarith only [h1', abs_nonneg (matQuad X' v - matQuad φ_H v)]
      have hmul : t ^ 2 * ((1 / 2 : ℝ) * (matQuad X' v - matQuad φ_H v) + ‖v‖ ^ 2) ≤
          t ^ 2 * K_bd := mul_le_mul_of_nonneg_left hdiff_v (sq_nonneg t)
      have h1' : t * (⟪φ_p, v⟫_ℝ - ⟪p', v⟫_ℝ) ≤
          (1 / 2 : ℝ) * (t ^ 2 * (matQuad X' v - matQuad φ_H v)) + t ^ 2 * ‖v‖ ^ 2 := by
        change φ s (y + t • v) ≤ φ s y + 0 + t * ⟪p', v⟫_ℝ +
          (1 / 2 : ℝ) * (t ^ 2 * matQuad X' v) + 1 * (t ^ 2 * ‖v‖ ^ 2) at h1
        linarith only [h1, h2]
      rw [hv_ip] at h1'; linarith only [h1', hmul]
    have ht_le : t * K_bd ≤ ‖v‖ ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (min_le_right _ _ : t ≤ ‖v‖ ^ 2 / (2 * K_bd)) hK_p.le
      have heq : ‖v‖ ^ 2 / (2 * K_bd) * K_bd = ‖v‖ ^ 2 / 2 := by field_simp [hK_p.ne']
      linarith only [hm, heq]
    have hlt_v : t * ‖v‖ ^ 2 ≤ t * (‖v‖ ^ 2 / 2) := by
      have hm := mul_le_mul_of_nonneg_left ht_le ht_p.le
      linarith only [hle_K, hm]
    have hv_pos2 : 0 < t * ‖v‖ ^ 2 := mul_pos ht_p (sq_pos_of_pos hv_pos)
    linarith only [hlt_v, hv_pos2]
  have hpsd : (X' - φ_H).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hjet'.1.sub hφ_Hs, fun v_pi ↦ ?_⟩
    let v : MultiState d := (EuclideanSpace.equiv (Fin d) ℝ).symm v_pi
    have hq_le : matQuad φ_H v ≤ matQuad X' v := by
      by_cases hv : v = 0
      · rw [hv]; simp [matQuad]
      · have hv_p : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have heps : ∀ ε > 0, matQuad φ_H v - matQuad X' v ≤ 2 * ε * ‖v‖ ^ 2 := fun ε hε ↦ by
          obtain ⟨δ_j, hδ_j, hbd_j⟩ := hjet'.2 ε hε
          let t : ℝ := min δ_j ρ_loc / (2 * ‖v‖)
          have ht_p : 0 < t := by positivity
          have hdt : t * ‖v‖ < min δ_j ρ_loc := by
            have heq : t * ‖v‖ = min δ_j ρ_loc / 2 := by dsimp [t]; field_simp [hv_p.ne']
            linarith only [heq, lt_min hδ_j hρ_loc]
          have hmem_v : (s, y + t • v) ∈ ball (t₀, x₀) r := hρ_sub (by
            rw [mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simp [hρ_loc], by
              simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_p.le] using
                hdt.trans_le (min_le_right _ _)⟩)
          have h1 := hbd_j s (y + t • v) hmem_v (by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simp [hδ_j], by
              simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_p.le] using
                hdt.trans_le (min_le_left _ _)⟩)
          have h2 := hφ_sp (t • v)
          have hqm : ∀ M : Matrix (Fin d) (Fin d) ℝ,
              matQuad M (t • v) = t ^ 2 * matQuad M v := fun M ↦ by
            simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hp_eq] at h1
          simp only [sub_self, mul_zero, abs_zero, zero_add, add_sub_cancel_left,
            inner_smul_right, hqm, norm_smul, Real.norm_of_nonneg ht_p.le, mul_pow] at h1 h2
          change φ s (y + t • v) ≤ φ s y + 0 + t * ⟪φ_p, v⟫_ℝ +
            (1 / 2 : ℝ) * (t ^ 2 * matQuad X' v) + ε * (t ^ 2 * ‖v‖ ^ 2) at h1
          have hm : t ^ 2 * (matQuad φ_H v - matQuad X' v) ≤ t ^ 2 * (2 * ε * ‖v‖ ^ 2) := by
            linarith only [h1, h2]
          exact le_of_mul_le_mul_left hm (sq_pos_of_pos ht_p)
        have h0 : matQuad φ_H v - matQuad X' v ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
            have h := heps (ε / (2 * ‖v‖ ^ 2)) (by positivity)
            have heq : 2 * (ε / (2 * ‖v‖ ^ 2)) * ‖v‖ ^ 2 = ε := by
              field_simp [(sq_pos_of_pos hv_p).ne']
            linarith only [h, heq]
        linarith only [h0]
    have hsub_q : star v_pi ⬝ᵥ (X' - φ_H).mulVec v_pi = matQuad X' v - matQuad φ_H v := by
      have hv_app : ∀ i : Fin d, v i = v_pi i := fun _ ↦ rfl
      rw [← matQuad_sub]
      simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, hv_app]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub_q]; linarith only [hq_le]
  have hdeg := hDeg s y (φ s y) φ_p φ_H X' hpsd
  have hst := hF_strict s y (φ s y) φ_p hd_lt hφ_val_bd hφ_p_bd
  rw [ha_eq, hp_eq]; linarith only [hφ_t_ge, hdeg, hst]
lemma perron_glue_mem
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q Q_int : Set (ℝ × MultiState d)} {u_sub u_sup : ℝ → MultiState d → ℝ}
    {W_u φ : ℝ → MultiState d → ℝ} {t₀ : ℝ} {x₀ : MultiState d} {r : ℝ} (hr : 0 < r)
    (hK_int : closedBall (t₀, x₀) r ⊆ Q_int)
    (hWu_mem : W_u ∈ perronFamily F Q Q_int u_sub u_sup)
    (hφ_bdy : ∀ s y, (s, y) ∈ closedBall (t₀, x₀) r →
      r / 2 ≤ dist (s, y) (t₀, x₀) → φ s y ≤ W_u s y)
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_le_sup : ∀ s y, (s, y) ∈ closedBall (t₀, x₀) r → φ s y ≤ u_sup s y)
    (hφ_sub : IsMultiSecondOrderSubsolution F (ball (t₀, x₀) r) φ) :
    let K := closedBall (t₀, x₀) r
    (fun s y ↦ @ite ℝ ((s, y) ∈ K) (Classical.propDecidable _)
      (max (W_u s y) (φ s y)) (W_u s y))
      ∈ perronFamily F Q Q_int u_sub u_sup := by
  intro K
  let W_new : ℝ → MultiState d → ℝ := fun s y ↦
    @ite ℝ ((s, y) ∈ K) (Classical.propDecidable _)
      (max (W_u s y) (φ s y)) (W_u s y)
  have hW_new_eq_out : ∀ s y, r / 2 ≤ dist (s, y) (t₀, x₀) → W_new s y = W_u s y :=
    fun s y hd ↦ by
      dsimp only [W_new]
      split_ifs with hK
      · exact max_eq_left (hφ_bdy s y hK hd)
      · rfl
  have hW_new_sub : IsMultiSecondOrderSubsolution F Q_int W_new := by
    intro s y a' p' X' hmem' hjet'
    by_cases hball : (s, y) ∈ ball (t₀, x₀) r
    · have hjet_loc : IsMultiParabolicSuperjet (ball (t₀, x₀) r)
          (fun τ z ↦ max (W_u τ z) (φ τ z)) s y a' p' X' := by
        refine ⟨hjet'.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hbd⟩ := hjet'.2 ε hε
        refine ⟨δ, hδ, fun τ z hτz hd ↦ ?_⟩
        have h1 := hbd τ z (hK_int (ball_subset_closedBall hτz)) hd
        have hτK : (τ, z) ∈ K := ball_subset_closedBall hτz
        have hbK : (s, y) ∈ K := ball_subset_closedBall hball
        simp only [W_new, hτK, hbK, ite_true] at h1
        exact h1
      have hWu_loc : IsMultiSecondOrderSubsolution F (ball (t₀, x₀) r) W_u := by
        intro τ z a'' p'' X'' hτz hj''
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (τ, z) hτz
        refine hWu_mem.1 τ z a'' p'' X'' (hK_int (ball_subset_closedBall hτz))
          ⟨hj''.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hbd⟩ := hj''.2 ε hε
        exact ⟨min δ ρ, lt_min hδ hρ, fun τ' z' _ hd ↦
          hbd τ' z' (hρ_sub (hd.trans_le (min_le_right _ _))) (hd.trans_le (min_le_left _ _))⟩
      have hmax_s := multi_viscosity_subsolution_sup hWu_loc hφ_sub s y a' p' X' hball hjet_loc
      have hbK : (s, y) ∈ K := ball_subset_closedBall hball
      simpa [W_new, hbK] using hmax_s
    · have hge_r : r ≤ dist (s, y) (t₀, x₀) := by simpa [mem_ball] using hball
      have hρ_pos : 0 < dist (s, y) (t₀, x₀) - r / 2 := by linarith only [hge_r, hr]
      have hjet_wu : IsMultiParabolicSuperjet Q_int W_u s y a' p' X' := by
        refine ⟨hjet'.1, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hbd⟩ := hjet'.2 ε hε
        let ρ₁ : ℝ := dist (s, y) (t₀, x₀) - r / 2
        refine ⟨min δ ρ₁, lt_min hδ hρ_pos, fun τ z hτz hd ↦ ?_⟩
        have hd_ge : r / 2 ≤ dist (τ, z) (t₀, x₀) := by
          have htri := dist_triangle (s, y) (τ, z) (t₀, x₀)
          have hsym : dist (s, y) (τ, z) = dist (τ, z) (s, y) := dist_comm _ _
          have hd1 : dist (τ, z) (s, y) ≤ dist (s, y) (t₀, x₀) - r / 2 :=
            (hd.trans_le (min_le_right _ _)).le
          linarith only [htri, hsym, hd1]
        have h1 := hbd τ z hτz (hd.trans_le (min_le_left _ _))
        rw [hW_new_eq_out τ z hd_ge, hW_new_eq_out s y (by linarith only [hge_r, hr])] at h1
        exact h1
      rw [hW_new_eq_out s y (by linarith only [hge_r, hr])]
      exact hWu_mem.1 s y a' p' X' hmem' hjet_wu
  have hW_new_usc : UpperSemicontinuousOn (Function.uncurry W_new) Q := by
    intro ⟨s, y⟩ hsy c hc
    by_cases hball : (s, y) ∈ ball (t₀, x₀) r
    · have hval : max (W_u s y) (φ s y) < c := by
        have hbK : (s, y) ∈ K := ball_subset_closedBall hball
        dsimp only [Function.uncurry, W_new] at hc
        rwa [ite_eq_left hbK] at hc
      have h1 := hWu_mem.2.1 (s, y) hsy c ((le_max_left _ _).trans_lt hval)
      have h2 := (hφ_cont.tendsto (s, y)).eventually
        (gt_mem_nhds ((le_max_right _ _).trans_lt hval))
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, h2, isOpen_ball.mem_nhds hball] with ⟨τ, z⟩ hτ1 hτ2 hτb hτq
      have := max_lt (hτ1 hτq) hτ2
      have hτK : (τ, z) ∈ K := ball_subset_closedBall hτb
      simpa [Function.uncurry, W_new, hτK] using this
    · have hge_r : r ≤ dist (s, y) (t₀, x₀) := by simpa [mem_ball] using hball
      have hval : W_u s y < c := by
        simpa [Function.uncurry, hW_new_eq_out s y (by linarith only [hge_r, hr])] using hc
      have h1 := hWu_mem.2.1 (s, y) hsy c hval
      have hρ_pos : 0 < dist (s, y) (t₀, x₀) - r / 2 := by linarith only [hge_r, hr]
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, Metric.ball_mem_nhds (s, y) hρ_pos] with ⟨τ, z⟩ hτ1 hτd hτq
      have hd_ge : r / 2 ≤ dist (τ, z) (t₀, x₀) := by
        have htri := dist_triangle (s, y) (τ, z) (t₀, x₀)
        rw [dist_comm (s, y) (τ, z)] at htri
        linarith only [htri, (by simpa [mem_ball] using hτd :
          dist (τ, z) (s, y) < dist (s, y) (t₀, x₀) - r / 2)]
      simpa [Function.uncurry, hW_new_eq_out τ z hd_ge] using hτ1 hτq
  exact  ⟨hW_new_sub, hW_new_usc, fun s y hq ↦ by
    dsimp only [W_new]; split_ifs with hK
    · exact ⟨(hWu_mem.2.2 s y hq).1.trans (le_max_left _ _),
        max_le (hWu_mem.2.2 s y hq).2 (hφ_le_sup s y hK)⟩
    · exact hWu_mem.2.2 s y hq⟩

end PerronExistence

end OptimizationDynamics.OptimalControl.Stochastic
