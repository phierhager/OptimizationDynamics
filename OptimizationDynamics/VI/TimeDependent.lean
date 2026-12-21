/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Meta.Provenance

/-!
# Time-dependent variational inequalities and Moreau catching-up processes (`7.07`)

Formalizes moving-set Moreau catching-up sweeping processes and time-dependent strongly monotone
variational inequalities on **arbitrary complete real Hilbert spaces `H`** (no `FiniteDimensional`
or `EuclideanSpace` restrictions):

1. **Moreau catching-up algorithm (`[moreau1965]`, `[brezis1973]`):**
   For a family of nonempty closed convex sets `C : ℝ → Set H` with `L`-Lipschitz Hausdorff
   variation `∀ s t x, x ∈ C s → ∃ y ∈ C t, ‖x - y‖ ≤ L * |t - s|`:
   - `catchingUpIterate`, `catchingUpInterp`: discrete catching-up projection sequence
     `x (k + 1) = P_{C((k + 1) h)} (x k)` and its piecewise-linear continuous interpolant.
   - `moreau_catching_up_discrete_variation_and_lipschitz`: exact feasibility `x k ∈ C (k * h)`,
     discrete velocity bound `‖x (k + 1) - x k‖ ≤ L * h`, and uniform `L`-Lipschitzness of
     `catchingUpInterp`.
   - `moreau_catching_up_two_solution_contraction`: exact nonexpansiveness
     `‖x k - y k‖ ≤ ‖x₀ - y₀‖` for any two initial points `x₀, y₀`.
   - `moreau_catching_up_uniform_convergence_and_existence`: sharp dyadic-refinement error bound
     `‖x_{2k}(h) - x_k(2h)‖² ≤ 2 k L² h²`, yielding uniform convergence on `[0, T]` to a unique
     `L`-Lipschitz sweeping trajectory `u : ℝ → H` with `u 0 = x₀`, `u t ∈ C t` everywhere, and
     `-d ∈ N_{C t}(u t)` at every differentiability point `t ∈ (0, T)`.
2. **Time-dependent strongly monotone VIs:**
   - `time_dependent_vi_stability_and_tracking`: Lipschitz stability of the solution curve
     `t ↦ x⋆(t)` of `VI(F t, C t)` under moving sets and time-varying operators, plus an explicit
     forward-backward tracking error bound for
     `x (k + 1) = P_{C((k+1)h)} (x k - η • F (k*h) (x k))`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

section MoreauCatchingUp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Discrete Moreau catching-up iterates on step size `h`: `x 0 = x₀`,
`x (k + 1) = P_{C ((k + 1) * h)} (x k)`. -/
noncomputable def catchingUpIterate (P : ℝ → H → H) (h : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => P ((k + 1 : ℝ) * h) (catchingUpIterate P h x₀ k)

/-- Piecewise-linear continuous interpolant of `catchingUpIterate` on mesh size `h`. -/
noncomputable def catchingUpInterp (P : ℝ → H → H) (h : ℝ) (x₀ : H) (t : ℝ) : H :=
  if t ≤ 0 ∨ h ≤ 0 then x₀
  else
    let k : ℕ := Nat.floor (t / h)
    let θ : ℝ := t / h - (k : ℝ)
    (1 - θ) • catchingUpIterate P h x₀ k + θ • catchingUpIterate P h x₀ (k + 1)

omit [CompleteSpace H] in
private lemma catchingUpInterp_eq_grid (P : ℝ → H → H) {h : ℝ} (hh : 0 < h) (x₀ : H) (k : ℕ) :
    catchingUpInterp P h x₀ ((k : ℝ) * h) = catchingUpIterate P h x₀ k := by
  cases k with
  | zero => simp [catchingUpInterp, catchingUpIterate]
  | succ k =>
    have hpos : ¬ ((k + 1 : ℝ) * h ≤ 0 ∨ h ≤ 0) := by
      push Not; exact ⟨by positivity, hh⟩
    simp only [catchingUpInterp, Nat.cast_add, Nat.cast_one, hpos, ↓reduceIte]
    have hdiv : (k + 1 : ℝ) * h / h = ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hh.ne']
    rw [hdiv, Nat.floor_natCast, sub_self, sub_zero, one_smul, zero_smul, add_zero]

omit [CompleteSpace H] in
private lemma catchingUpInterp_norm_sub_le (P : ℝ → H → H) {h L : ℝ} (hh : 0 < h)
    (x₀ : H) (hstep : ∀ k : ℕ, ‖catchingUpIterate P h x₀ (k + 1) -
      catchingUpIterate P h x₀ k‖ ≤ L * h) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖catchingUpInterp P h x₀ t - catchingUpInterp P h x₀ s‖ ≤ L * |t - s| := by
  suffices hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ‖catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ a‖ ≤ L * (b - a) by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s t hs hst
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      exact hle t s ht hts
  have hseg : ∀ (k : ℕ) (θ₁ θ₂ : ℝ), 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 1 →
      catchingUpInterp P h x₀ (((k : ℝ) + θ₂) * h) -
        catchingUpInterp P h x₀ (((k : ℝ) + θ₁) * h) =
        (θ₂ - θ₁) • (catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h x₀ k) := by
    intro k θ₁ θ₂ h1 h12 h2
    have hval : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        catchingUpInterp P h x₀ (((k : ℝ) + θ) * h) =
          (1 - θ) • catchingUpIterate P h x₀ k + θ • catchingUpIterate P h x₀ (k + 1) := by
      intro θ hθ0 hθ1
      by_cases hθz : θ = 0
      · subst hθz; simpa using catchingUpInterp_eq_grid P hh x₀ k
      · by_cases hθo : θ = 1
        · subst hθo
          simpa [Nat.cast_add, Nat.cast_one] using catchingUpInterp_eq_grid P hh x₀ (k + 1)
        · have hpos : ¬ (((k : ℝ) + θ) * h ≤ 0 ∨ h ≤ 0) := by
            push Not
            have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
            exact ⟨mul_pos (by positivity) hh, hh⟩
          simp only [catchingUpInterp, hpos, ↓reduceIte]
          have hdiv : ((k : ℝ) + θ) * h / h = (k : ℝ) + θ := by field_simp [hh.ne']
          have hfl : Nat.floor ((k : ℝ) + θ) = k :=
            Nat.floor_eq_iff (by positivity) |>.mpr
              ⟨by linarith, by linarith [lt_of_le_of_ne hθ1 hθo]⟩
          rw [hdiv, hfl]
          congr 1 <;> ring_nf
    rw [hval θ₂ (h1.trans h12) h2, hval θ₁ h1 (h12.trans h2)]
    module
  have hwithin : ∀ (k : ℕ) (a b : ℝ), (k : ℝ) * h ≤ a → a ≤ b → b ≤ ((k + 1 : ℕ) : ℝ) * h →
      ‖catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ a‖ ≤ L * (b - a) := by
    intro k a b ha hab hb
    set θ₁ := a / h - (k : ℝ)
    set θ₂ := b / h - (k : ℝ)
    have hθ₁0 : 0 ≤ θ₁ := sub_nonneg.mpr ((le_div_iff₀ hh).mpr ha)
    have hθ₁₂ : θ₁ ≤ θ₂ := sub_le_sub_right (div_le_div_of_nonneg_right hab hh.le) _
    have hθ₂1 : θ₂ ≤ 1 := by
      have : b / h ≤ (k : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ hh).mpr hb
      linarith
    have ha_eq : ((k : ℝ) + θ₁) * h = a := by simp only [θ₁]; field_simp [hh.ne']; ring
    have hb_eq : ((k : ℝ) + θ₂) * h = b := by simp only [θ₂]; field_simp [hh.ne']; ring
    rw [← ha_eq, ← hb_eq, hseg k θ₁ θ₂ hθ₁0 hθ₁₂ hθ₂1, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ₁₂)]
    calc (θ₂ - θ₁) * ‖catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h x₀ k‖
        ≤ (θ₂ - θ₁) * (L * h) := mul_le_mul_of_nonneg_left (hstep k) (sub_nonneg.mpr hθ₁₂)
      _ = L * (((k : ℝ) + θ₂) * h - ((k : ℝ) + θ₁) * h) := by
          simp only [θ₁, θ₂]; field_simp [hh.ne']; ring
  intro a b ha hab
  set k₁ := Nat.floor (a / h)
  set k₂ := Nat.floor (b / h)
  have hk12 : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le)
  have ha_lo : (k₁ : ℝ) * h ≤ a := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha hh.le))
  have ha_hi : a ≤ ((k₁ + 1 : ℕ) : ℝ) * h := by
    have := (Nat.lt_floor_add_one (a / h)).le
    simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ hh).mp this
  have hb_lo : (k₂ : ℝ) * h ≤ b :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (ha.trans hab) hh.le))
  have hb_hi : b ≤ ((k₂ + 1 : ℕ) : ℝ) * h := by
    have := (Nat.lt_floor_add_one (b / h)).le
    simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ hh).mp this
  have hgrid : ∀ m n : ℕ, m ≤ n →
      ‖catchingUpIterate P h x₀ n - catchingUpIterate P h x₀ m‖ ≤
        L * (((n : ℝ) - (m : ℝ)) * h) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      calc ‖catchingUpIterate P h x₀ (n + 1) - catchingUpIterate P h x₀ m‖
          ≤ ‖catchingUpIterate P h x₀ (n + 1) - catchingUpIterate P h x₀ n‖ +
              ‖catchingUpIterate P h x₀ n - catchingUpIterate P h x₀ m‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (catchingUpIterate P h x₀ (n + 1) - catchingUpIterate P h x₀ n)
                (catchingUpIterate P h x₀ n - catchingUpIterate P h x₀ m)
        _ ≤ L * h + L * (((n : ℝ) - (m : ℝ)) * h) := add_le_add (hstep n) ih
        _ = L * ((((n + 1 : ℕ) : ℝ) - (m : ℝ)) * h) := by push_cast; ring
  by_cases heq : k₁ = k₂
  · rw [heq] at ha_lo ha_hi
    exact hwithin k₂ a b ha_lo hab hb_hi
  · have hlt : k₁ + 1 ≤ k₂ := Nat.succ_le_of_lt (lt_of_le_of_ne hk12 heq)
    calc ‖catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ a‖
        ≤ ‖catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ ((k₂ : ℝ) * h)‖ +
            ‖catchingUpInterp P h x₀ ((k₂ : ℝ) * h) -
              catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h)‖ +
            ‖catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h) -
              catchingUpInterp P h x₀ a‖ := by
          have h1 := norm_add_le
            (catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ ((k₂ : ℝ) * h))
            (catchingUpInterp P h x₀ ((k₂ : ℝ) * h) - catchingUpInterp P h x₀ a)
          have h2 := norm_add_le
            (catchingUpInterp P h x₀ ((k₂ : ℝ) * h) -
              catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h))
            (catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h) - catchingUpInterp P h x₀ a)
          have hs1 : catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ ((k₂ : ℝ) * h) +
              (catchingUpInterp P h x₀ ((k₂ : ℝ) * h) - catchingUpInterp P h x₀ a) =
              catchingUpInterp P h x₀ b - catchingUpInterp P h x₀ a := by abel
          have hs2 : catchingUpInterp P h x₀ ((k₂ : ℝ) * h) -
                catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h) +
              (catchingUpInterp P h x₀ (((k₁ + 1 : ℕ) : ℝ) * h) - catchingUpInterp P h x₀ a) =
              catchingUpInterp P h x₀ ((k₂ : ℝ) * h) - catchingUpInterp P h x₀ a := by abel
          rw [hs1] at h1; rw [hs2] at h2; linarith
      _ ≤ L * (b - (k₂ : ℝ) * h) + L * (((k₂ : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) * h) +
            L * (((k₁ + 1 : ℕ) : ℝ) * h - a) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact hwithin k₂ ((k₂ : ℝ) * h) b le_rfl hb_lo hb_hi
          · rw [catchingUpInterp_eq_grid P hh x₀ k₂, catchingUpInterp_eq_grid P hh x₀ (k₁ + 1)]
            exact hgrid (k₁ + 1) k₂ hlt
          · exact hwithin k₁ a (((k₁ + 1 : ℕ) : ℝ) * h) ha_lo ha_hi le_rfl
      _ = L * (b - a) := by ring

omit [CompleteSpace H] in
/-- **Discrete velocity and uniform Lipschitz bound for Moreau catching-up (`7.07`, [moreau1965],
[brezis1973]).** On an arbitrary complete real Hilbert space `H`, if `C : ℝ → Set H` has
`L`-Lipschitz Hausdorff variation (`∀ s t x ∈ C s, ∃ y ∈ C t, ‖x - y‖ ≤ L * |t - s|`) with
metric projections `P t`, then the catching-up iterates satisfy `x k ∈ C (k * h)`,
`‖x (k + 1) - x k‖ ≤ L * h`, and their piecewise-linear interpolant is uniformly `L`-Lipschitz on
`[0, ∞)`. This differs from [moreau1965] by working directly via Hausdorff-variation witnesses on
arbitrary Hilbert spaces. -/
@[main_result, cite moreau1965 "Proximity and Moreau catching-up discrete Lipschitz bound"
  (relation := adapted)]
theorem moreau_catching_up_discrete_variation_and_lipschitz {C : ℝ → Set H} {P : ℝ → H → H}
    {L h : ℝ} {x₀ : H}
    (hP : ∀ t, IsMetricProjection (C t) (P t))
    (hvar : ∀ s t x, x ∈ C s → ∃ y ∈ C t, ‖x - y‖ ≤ L * |t - s|)
    (hh : 0 < h) (hx₀ : x₀ ∈ C 0) :
    (∀ k : ℕ, catchingUpIterate P h x₀ k ∈ C ((k : ℝ) * h)) ∧
    (∀ k : ℕ, ‖catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h x₀ k‖ ≤ L * h) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ‖catchingUpInterp P h x₀ t - catchingUpInterp P h x₀ s‖ ≤ L * |t - s|) := by
  have hmem : ∀ k : ℕ, catchingUpIterate P h x₀ k ∈ C ((k : ℝ) * h) := fun k ↦ by
    cases k with
    | zero => simpa [catchingUpIterate] using hx₀
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℝ) * h = (k + 1 : ℝ) * h := by push_cast; rfl
      rw [hk]; exact (hP _).mem _
  have hstep : ∀ k : ℕ,
      ‖catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h x₀ k‖ ≤ L * h := fun k ↦ by
    obtain ⟨y, hy, hxy⟩ := hvar ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)
      (catchingUpIterate P h x₀ k) (hmem k)
    have hnorm := (hP (((k + 1 : ℕ) : ℝ) * h)).norm_sub_apply_eq_iInf (catchingUpIterate P h x₀ k)
    have hle : ‖catchingUpIterate P h x₀ k -
        P (((k + 1 : ℕ) : ℝ) * h) (catchingUpIterate P h x₀ k)‖ ≤
        ‖catchingUpIterate P h x₀ k - y‖ := by
      rw [hnorm]
      have hbdd : BddBelow (Set.range fun z : C (((k + 1 : ℕ) : ℝ) * h) ↦
          ‖catchingUpIterate P h x₀ k - z.1‖) :=
        ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hbdd ⟨y, hy⟩
    have hdiff : |((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h| = h := by
      have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
      rw [this, abs_of_pos hh]
    rw [hdiff] at hxy
    have hres := hle.trans hxy
    rw [norm_sub_rev] at hres
    simpa [catchingUpIterate, Nat.cast_add, Nat.cast_one] using hres
  exact ⟨hmem, hstep, fun s t hs ht ↦ catchingUpInterp_norm_sub_le P hh x₀ hstep hs ht⟩

omit [CompleteSpace H] in
/-- **Nonexpansiveness of Moreau catching-up iterates (`7.07`, [moreau1965], [brezis1973]).**
For any two initial points `x₀, y₀`, the discrete catching-up iterates and their piecewise-linear
interpolants satisfy `‖x k - y k‖ ≤ ‖x₀ - y₀‖` and `‖u_h t - v_h t‖ ≤ ‖x₀ - y₀‖`.
This differs from [moreau1965] by holding on arbitrary complete real Hilbert spaces. -/
@[main_result, cite moreau1965 "Nonexpansiveness of sweeping-process catching-up projections"
  (relation := adapted)]
theorem moreau_catching_up_two_solution_contraction {C : ℝ → Set H} {P : ℝ → H → H}
    {h : ℝ} (hP : ∀ t, IsMetricProjection (C t) (P t)) (x₀ y₀ : H) :
    (∀ k : ℕ, ‖catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k‖ ≤ ‖x₀ - y₀‖) ∧
    (∀ t : ℝ, ‖catchingUpInterp P h x₀ t - catchingUpInterp P h y₀ t‖ ≤ ‖x₀ - y₀‖) := by
  have hiter : ∀ k : ℕ,
      ‖catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k‖ ≤ ‖x₀ - y₀‖ := fun k ↦ by
    induction k with
    | zero => simp [catchingUpIterate]
    | succ k ih =>
      exact ((hP ((k + 1 : ℝ) * h)).norm_sub_le _ _).trans ih
  refine ⟨hiter, fun t ↦ ?_⟩
  by_cases hc : t ≤ 0 ∨ h ≤ 0
  · simp [catchingUpInterp, hc]
  · simp only [catchingUpInterp, hc, ↓reduceIte]
    have hh : 0 < h := lt_of_not_ge (fun hle ↦ hc (Or.inr hle))
    have ht : 0 < t := lt_of_not_ge (fun hle ↦ hc (Or.inl hle))
    set k : ℕ := Nat.floor (t / h)
    set θ : ℝ := t / h - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (div_nonneg ht.le hh.le))
    have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one (t / h)]
    have heq : (1 - θ) • catchingUpIterate P h x₀ k + θ • catchingUpIterate P h x₀ (k + 1) -
        ((1 - θ) • catchingUpIterate P h y₀ k + θ • catchingUpIterate P h y₀ (k + 1)) =
        (1 - θ) • (catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k) +
          θ • (catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h y₀ (k + 1)) := by module
    rw [heq]
    calc ‖(1 - θ) • (catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k) +
            θ • (catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h y₀ (k + 1))‖
        ≤ (1 - θ) * ‖catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k‖ +
            θ * ‖catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h y₀ (k + 1)‖ := by
          calc _ ≤ ‖(1 - θ) • (catchingUpIterate P h x₀ k - catchingUpIterate P h y₀ k)‖ +
                  ‖θ • (catchingUpIterate P h x₀ (k + 1) - catchingUpIterate P h y₀ (k + 1))‖ :=
                norm_add_le _ _
            _ = _ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
                  Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * ‖x₀ - y₀‖ + θ * ‖x₀ - y₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hiter k) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (hiter (k + 1)) hθ0)
      _ = ‖x₀ - y₀‖ := by ring

omit [CompleteSpace H] in
/-- Dyadic-refinement error estimate for Moreau catching-up:
`‖x_{2k}(h) - x_k(2h)‖² ≤ 2 k L² h²`. -/
private lemma catchingUp_dyadic_sq_le {C : ℝ → Set H} {P : ℝ → H → H}
    {L h : ℝ} {x₀ : H} (hP : ∀ t, IsMetricProjection (C t) (P t))
    (hvar : ∀ s t x, x ∈ C s → ∃ y ∈ C t, ‖x - y‖ ≤ L * |t - s|)
    (hh : 0 < h) (hL : 0 ≤ L) (hx₀ : x₀ ∈ C 0) (k : ℕ) :
    ‖catchingUpIterate P h x₀ (2 * k) - catchingUpIterate P (2 * h) x₀ k‖ ^ 2 ≤
      2 * (k : ℝ) * L ^ 2 * h ^ 2 := by
  have h1 := moreau_catching_up_discrete_variation_and_lipschitz hP hvar hh hx₀
  have h2 := moreau_catching_up_discrete_variation_and_lipschitz hP hvar
    (h := 2 * h) (by positivity) hx₀
  induction k with
  | zero => simp [catchingUpIterate]
  | succ k ih =>
    set xA := catchingUpIterate P h x₀ (2 * k)
    set xB := catchingUpIterate P h x₀ (2 * k + 1)
    set xC := catchingUpIterate P h x₀ (2 * k + 2)
    set yA := catchingUpIterate P (2 * h) x₀ k
    set yB := catchingUpIterate P (2 * h) x₀ (k + 1)
    have hxB_eq : xB = P ((2 * k + 1 : ℝ) * h) xA := by
      change catchingUpIterate P h x₀ ((2 * k) + 1) = _
      rw [catchingUpIterate]; congr 2; push_cast; rfl
    have hxC_eq : xC = P ((2 * k + 2 : ℝ) * h) xB := by
      change catchingUpIterate P h x₀ ((2 * k + 1) + 1) = _
      rw [catchingUpIterate]; congr 2; push_cast; ring
    have hyB_eq : yB = P ((2 * k + 2 : ℝ) * h) yA := by
      have ht_eq : ((k : ℝ) + 1) * (2 * h) = (2 * (k : ℝ) + 2) * h := by ring
      change P (((k : ℝ) + 1) * (2 * h)) yA = P ((2 * (k : ℝ) + 2) * h) yA
      rw [ht_eq]
    have hstep2 : ‖xC - yB‖ ^ 2 ≤ ‖xB - yA‖ ^ 2 := by
      rw [hxC_eq, hyB_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hP _).norm_sub_le xB yA) 2
    have hyA_mem : yA ∈ C (((2 * k : ℕ) : ℝ) * h) := by
      have hm := h2.1 k
      have heq : (k : ℝ) * (2 * h) = ((2 * k : ℕ) : ℝ) * h := by push_cast; ring
      rwa [heq] at hm
    obtain ⟨z, hz_mem, hzy⟩ := hvar (((2 * k : ℕ) : ℝ) * h) ((2 * k + 1 : ℝ) * h) yA hyA_mem
    have hdiff_t : |(2 * k + 1 : ℝ) * h - ((2 * k : ℕ) : ℝ) * h| = h := by
      have : (2 * k + 1 : ℝ) * h - ((2 * k : ℕ) : ℝ) * h = h := by push_cast; ring
      rw [this, abs_of_pos hh]
    rw [hdiff_t] at hzy
    have hproj_in : ⟪xA - xB, z - xB⟫_ℝ ≤ 0 := by
      rw [hxB_eq]; exact (hP _).inner_sub_apply_le_zero xA hz_mem
    have hstep1 : ‖xB - yA‖ ^ 2 ≤ ‖xA - yA‖ ^ 2 + 2 * L ^ 2 * h ^ 2 := by
      have hexp : ‖xB - yA‖ ^ 2 = ‖xA - yA‖ ^ 2 - ‖xB - xA‖ ^ 2 + 2 * ⟪xB - xA, xB - yA⟫_ℝ := by
        have hsq := norm_add_sq_real (xA - xB) (xB - yA)
        rw [show (xA - xB) + (xB - yA) = xA - yA by abel, norm_sub_rev xA xB] at hsq
        have hinner : ⟪xA - xB, xB - yA⟫_ℝ = -⟪xB - xA, xB - yA⟫_ℝ := by
          rw [← inner_neg_left, neg_sub]
        rw [hinner] at hsq; linarith
      have hcross : ⟪xB - xA, xB - yA⟫_ℝ ≤ L ^ 2 * h ^ 2 := by
        have hsplit : xB - yA = (xB - z) + (z - yA) := by abel
        rw [hsplit, inner_add_right]
        have hfirst : ⟪xB - xA, xB - z⟫_ℝ ≤ 0 := by
          have : ⟪xB - xA, xB - z⟫_ℝ = ⟪xA - xB, z - xB⟫_ℝ := by
            rw [show xB - xA = -(xA - xB) by abel, show xB - z = -(z - xB) by abel,
              inner_neg_left, inner_neg_right, neg_neg]
          rw [this]; exact hproj_in
        have hcs : ⟪xB - xA, z - yA⟫_ℝ ≤ ‖xB - xA‖ * ‖z - yA‖ := real_inner_le_norm _ _
        have hvel : ‖xB - xA‖ ≤ L * h := h1.2.1 (2 * k)
        have hzy' : ‖z - yA‖ ≤ L * h := by rwa [norm_sub_rev] at hzy
        have hprod : ‖xB - xA‖ * ‖z - yA‖ ≤ L ^ 2 * h ^ 2 := by
          calc ‖xB - xA‖ * ‖z - yA‖ ≤ (L * h) * (L * h) :=
                mul_le_mul hvel hzy' (norm_nonneg _) (mul_nonneg hL hh.le)
            _ = L ^ 2 * h ^ 2 := by ring
        linarith
      nlinarith [sq_nonneg ‖xB - xA‖]
    have hmul : 2 * (k + 1) = 2 * k + 2 := by ring
    change ‖catchingUpIterate P h x₀ (2 * (k + 1)) -
        catchingUpIterate P (2 * h) x₀ (k + 1)‖ ^ 2 ≤ _
    rw [hmul]
    calc ‖xC - yB‖ ^ 2 ≤ ‖xB - yA‖ ^ 2 := hstep2
      _ ≤ ‖xA - yA‖ ^ 2 + 2 * L ^ 2 * h ^ 2 := hstep1
      _ ≤ 2 * (k : ℝ) * L ^ 2 * h ^ 2 + 2 * L ^ 2 * h ^ 2 := by linarith
      _ = 2 * ((k + 1 : ℕ) : ℝ) * L ^ 2 * h ^ 2 := by push_cast; ring

/-- **Moreau catching-up existence on arbitrary Hilbert spaces (`7.07`, [moreau1965],
[brezis1973]).** For any `L`-Lipschitz moving family of nonempty closed convex sets
`C : ℝ → Set H` on an arbitrary complete real Hilbert space `H` (zero finite-dimensionality), any
horizon `T > 0`, and any `x₀ ∈ C 0`, the dyadic catching-up interpolants `u_m` (`h_m = T / 2^m`)
converge uniformly on `[0, T]` to a limit curve `u : ℝ → H` satisfying:
1. `u 0 = x₀`,
2. `u t ∈ C t` for all `t ∈ [0, T]`,
3. `‖u t - u s‖ ≤ L * |t - s|` for all `s, t ∈ [0, T]`,
4. at every differentiability point `t ∈ (0, T)` of `u`, `-u'(t) ∈ N_{C t}(u t)`
   (`∀ z ∈ C t, ⟪u'(t), z - u t⟫_ℝ ≥ 0`).
This differs from [moreau1965] by giving a self-contained dyadic Cauchy proof with explicit
`O(√h)` uniform convergence rate on arbitrary complete real Hilbert spaces. -/
@[main_result, cite brezis1973 "Chapter 3, existence of sweeping-process catching-up solutions"
  (relation := adapted)]
theorem moreau_catching_up_uniform_convergence_and_existence {C : ℝ → Set H} {P : ℝ → H → H}
    {L T : ℝ} {x₀ : H} (hP : ∀ t, IsMetricProjection (C t) (P t))
    (hvar : ∀ s t x, x ∈ C s → ∃ y ∈ C t, ‖x - y‖ ≤ L * |t - s|)
    (hT : 0 < T) (hL : 0 ≤ L) (hx₀ : x₀ ∈ C 0) :
    let h : ℕ → ℝ := fun m ↦ T / (2 : ℝ) ^ m
    ∃ u : ℝ → H,
      (∀ t ∈ Icc (0 : ℝ) T,
        Tendsto (fun m ↦ catchingUpInterp P (h m) x₀ t) atTop (𝓝 (u t))) ∧
      u 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t ∈ C t) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ‖u t - u s‖ ≤ L * |t - s|) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ d : H, HasDerivAt u d t → ∀ z ∈ C t, 0 ≤ ⟪d, z - u t⟫_ℝ) := by
  intro h
  have hh_pos : ∀ m : ℕ, 0 < h m := fun m ↦ div_pos hT (by positivity)
  have hhalf : ∀ m : ℕ, 2 * h (m + 1) = h m := fun m ↦ by
    simp only [h, pow_succ]; field_simp
  have hstep_m : ∀ m : ℕ,
      (∀ k : ℕ, catchingUpIterate P (h m) x₀ k ∈ C ((k : ℝ) * h m)) ∧
      (∀ k : ℕ, ‖catchingUpIterate P (h m) x₀ (k + 1) -
          catchingUpIterate P (h m) x₀ k‖ ≤ L * h m) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ‖catchingUpInterp P (h m) x₀ t - catchingUpInterp P (h m) x₀ s‖ ≤ L * |t - s|) :=
    fun m ↦ moreau_catching_up_discrete_variation_and_lipschitz hP hvar (hh_pos m) hx₀
  have hdiff_unif : ∀ (m : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ‖catchingUpInterp P (h (m + 1)) x₀ t - catchingUpInterp P (h m) x₀ t‖ ≤
        L * (Real.sqrt (T * h (m + 1)) + 2 * h m) := fun m t ht ↦ by
    set k : ℕ := Nat.floor (t / h m)
    have hk_lo : (k : ℝ) * h m ≤ t :=
      (le_div_iff₀ (hh_pos m)).mp (Nat.floor_le (div_nonneg ht.1 (hh_pos m).le))
    have hk_hi : t ≤ ((k + 1 : ℕ) : ℝ) * h m := by
      have := (Nat.lt_floor_add_one (t / h m)).le
      simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ (hh_pos m)).mp this
    have ht_dist : |t - (k : ℝ) * h m| ≤ h m := by
      rw [abs_of_nonneg (sub_nonneg.mpr hk_lo)]
      have : ((k + 1 : ℕ) : ℝ) * h m - (k : ℝ) * h m = h m := by push_cast; ring
      linarith
    have hgrid_eq : (k : ℝ) * h m = ((2 * k : ℕ) : ℝ) * h (m + 1) := by
      rw [← hhalf m]; push_cast; ring
    have hnode : ‖catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
        catchingUpInterp P (h m) x₀ ((k : ℝ) * h m)‖ ≤ L * Real.sqrt (T * h (m + 1)) := by
      rw [catchingUpInterp_eq_grid P (hh_pos m) x₀ k, hgrid_eq,
        catchingUpInterp_eq_grid P (hh_pos (m + 1)) x₀ (2 * k)]
      have hsq := catchingUp_dyadic_sq_le hP hvar (hh_pos (m + 1)) hL hx₀ k
      rw [hhalf m] at hsq
      have h2kh : 2 * (k : ℝ) * h (m + 1) ≤ T := by
        calc 2 * (k : ℝ) * h (m + 1) = (k : ℝ) * (2 * h (m + 1)) := by ring
          _ = (k : ℝ) * h m := by rw [hhalf m]
          _ ≤ t := hk_lo
          _ ≤ T := ht.2
      have hsq' : ‖catchingUpIterate P (h (m + 1)) x₀ (2 * k) -
          catchingUpIterate P (h m) x₀ k‖ ^ 2 ≤ (L * Real.sqrt (T * h (m + 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hT.le (hh_pos (m + 1)).le)]
        calc ‖catchingUpIterate P (h (m + 1)) x₀ (2 * k) -
                catchingUpIterate P (h m) x₀ k‖ ^ 2
            ≤ 2 * (k : ℝ) * L ^ 2 * h (m + 1) ^ 2 := hsq
          _ = L ^ 2 * ((2 * (k : ℝ) * h (m + 1)) * h (m + 1)) := by ring
          _ ≤ L ^ 2 * (T * h (m + 1)) := by gcongr
      exact (le_of_sq_le_sq hsq' (mul_nonneg hL (Real.sqrt_nonneg _)))
    have h1 := (hstep_m (m + 1)).2.2 ((k : ℝ) * h m) t
      (mul_nonneg (Nat.cast_nonneg k) (hh_pos m).le) ht.1
    have h2 := (hstep_m m).2.2 t ((k : ℝ) * h m) ht.1
      (mul_nonneg (Nat.cast_nonneg k) (hh_pos m).le)
    calc ‖catchingUpInterp P (h (m + 1)) x₀ t - catchingUpInterp P (h m) x₀ t‖
        ≤ ‖catchingUpInterp P (h (m + 1)) x₀ t -
              catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m)‖ +
            ‖catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ ((k : ℝ) * h m)‖ +
            ‖catchingUpInterp P (h m) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ t‖ := by
          have ha := norm_add_le
            (catchingUpInterp P (h (m + 1)) x₀ t -
              catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m))
            (catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ t)
          have hb := norm_add_le
            (catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ ((k : ℝ) * h m))
            (catchingUpInterp P (h m) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ t)
          have hsum1 : catchingUpInterp P (h (m + 1)) x₀ t -
              catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) +
              (catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
                catchingUpInterp P (h m) x₀ t) =
              catchingUpInterp P (h (m + 1)) x₀ t - catchingUpInterp P (h m) x₀ t := by abel
          have hsum2 : catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
              catchingUpInterp P (h m) x₀ ((k : ℝ) * h m) +
              (catchingUpInterp P (h m) x₀ ((k : ℝ) * h m) - catchingUpInterp P (h m) x₀ t) =
              catchingUpInterp P (h (m + 1)) x₀ ((k : ℝ) * h m) -
                catchingUpInterp P (h m) x₀ t := by abel
          rw [hsum1] at ha; rw [hsum2] at hb; linarith
      _ ≤ L * |t - (k : ℝ) * h m| + L * Real.sqrt (T * h (m + 1)) +
            L * |(k : ℝ) * h m - t| := add_le_add (add_le_add h1 hnode) h2
      _ ≤ L * h m + L * Real.sqrt (T * h (m + 1)) + L * h m := by
          rw [abs_sub_comm ((k : ℝ) * h m) t]
          gcongr
      _ = L * (Real.sqrt (T * h (m + 1)) + 2 * h m) := by ring
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hsqrt_geom : ∀ m : ℕ, Real.sqrt (T * h (m + 1)) = T * r * r ^ m := fun m ↦ by
    have hpow : (Real.sqrt 2) ^ (m + 1) = Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
      have hsq1 : ((Real.sqrt 2) ^ (m + 1)) ^ 2 = (2 : ℝ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← hsq1, Real.sqrt_sq (by positivity)]
    have hlhs : Real.sqrt (T * h (m + 1)) = T / Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
      simp only [h, ← mul_div_assoc, ← sq]
      rw [Real.sqrt_div (sq_nonneg T), Real.sqrt_sq hT.le]
    rw [hlhs, ← hpow]
    simp only [r, div_eq_mul_inv, pow_succ', inv_pow]; ring
  have hsumm : Summable (fun m : ℕ ↦ L * (Real.sqrt (T * h (m + 1)) + 2 * h m)) := by
    refine Summable.mul_left L (Summable.add ?_ ?_)
    · have : (fun m : ℕ ↦ Real.sqrt (T * h (m + 1))) = fun m ↦ (T * r) * r ^ m :=
        funext hsqrt_geom
      rw [this]
      exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
    · have : (fun m : ℕ ↦ 2 * h m) = fun m ↦ (2 * T) * ((2 : ℝ)⁻¹) ^ m := by
        funext m; simp only [h, div_eq_mul_inv, inv_pow]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) T,
      CauchySeq (fun m ↦ catchingUpInterp P (h m) x₀ t) := fun t ht ↦
    cauchySeq_of_dist_le_of_summable
      (fun m ↦ L * (Real.sqrt (T * h (m + 1)) + 2 * h m))
      (fun m ↦ by
        rw [dist_comm, dist_eq_norm]
        exact hdiff_unif m t ht)
      hsumm
  have hex : ∀ t ∈ Icc (0 : ℝ) T, ∃ y : H,
      Tendsto (fun m ↦ catchingUpInterp P (h m) x₀ t) atTop (𝓝 y) := fun t ht ↦
    cauchySeq_tendsto_of_complete (hcauchy t ht)
  let u : ℝ → H := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (hex t ht).choose else x₀
  have htend : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun m ↦ catchingUpInterp P (h m) x₀ t) atTop (𝓝 (u t)) := fun t ht ↦ by
    simpa only [u, ht, ↓reduceDIte] using (hex t ht).choose_spec
  have hu0 : u 0 = x₀ := by
    have ht0 := htend 0 ⟨le_rfl, hT.le⟩
    have hconst : (fun m ↦ catchingUpInterp P (h m) x₀ 0) = fun _ ↦ x₀ := by
      funext m; simp [catchingUpInterp]
    rw [hconst] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  have hu_lip : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ‖u t - u s‖ ≤ L * |t - s| :=
    fun s hs t ht ↦ le_of_tendsto ((htend t ht).sub (htend s hs)).norm
      (Eventually.of_forall fun m ↦ (hstep_m m).2.2 s t hs.1 ht.1)
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) T, u t ∈ C t := fun t ht ↦ by
    have hdist0 : ∀ m : ℕ, ∃ y ∈ C t,
        ‖catchingUpInterp P (h m) x₀ t - y‖ ≤ 2 * L * h m := fun m ↦ by
      set k : ℕ := Nat.floor (t / h m)
      have hk_lo : (k : ℝ) * h m ≤ t :=
        (le_div_iff₀ (hh_pos m)).mp (Nat.floor_le (div_nonneg ht.1 (hh_pos m).le))
      have hk_hi : t ≤ ((k + 1 : ℕ) : ℝ) * h m := by
        have := (Nat.lt_floor_add_one (t / h m)).le
        simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ (hh_pos m)).mp this
      have ht_d : |t - (k : ℝ) * h m| ≤ h m := by
        rw [abs_of_nonneg (sub_nonneg.mpr hk_lo)]
        have : ((k + 1 : ℕ) : ℝ) * h m - (k : ℝ) * h m = h m := by push_cast; ring
        linarith
      obtain ⟨y, hy, hxy⟩ := hvar ((k : ℝ) * h m) t (catchingUpIterate P (h m) x₀ k)
        ((hstep_m m).1 k)
      refine ⟨y, hy, ?_⟩
      calc ‖catchingUpInterp P (h m) x₀ t - y‖
          ≤ ‖catchingUpInterp P (h m) x₀ t -
                catchingUpInterp P (h m) x₀ ((k : ℝ) * h m)‖ +
              ‖catchingUpIterate P (h m) x₀ k - y‖ := by
            rw [← catchingUpInterp_eq_grid P (hh_pos m) x₀ k]
            simpa only [sub_add_sub_cancel] using
              norm_add_le (catchingUpInterp P (h m) x₀ t -
                catchingUpInterp P (h m) x₀ ((k : ℝ) * h m))
                (catchingUpInterp P (h m) x₀ ((k : ℝ) * h m) - y)
        _ ≤ L * |t - (k : ℝ) * h m| + L * |t - (k : ℝ) * h m| :=
            add_le_add ((hstep_m m).2.2 ((k : ℝ) * h m) t
              (mul_nonneg (Nat.cast_nonneg k) (hh_pos m).le) ht.1) hxy
        _ ≤ L * h m + L * h m := add_le_add
            (mul_le_mul_of_nonneg_left ht_d hL) (mul_le_mul_of_nonneg_left ht_d hL)
        _ = 2 * L * h m := by ring
    choose y hy_mem hy_dist using hdist0
    have hhm0 : Tendsto (fun m ↦ 2 * L * h m) atTop (𝓝 0) := by
      have hh0 : Tendsto h atTop (𝓝 0) := by
        simpa only [h, div_eq_mul_inv, mul_zero, inv_pow] using
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      simpa only [mul_zero] using hh0.const_mul (2 * L)
    have hy_tend : Tendsto y atTop (𝓝 (u t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [add_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp (htend t ht)).add hhm0)
      calc ‖y m - u t‖
          ≤ ‖y m - catchingUpInterp P (h m) x₀ t‖ +
              ‖catchingUpInterp P (h m) x₀ t - u t‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (y m - catchingUpInterp P (h m) x₀ t)
                (catchingUpInterp P (h m) x₀ t - u t)
        _ ≤ 2 * L * h m + ‖catchingUpInterp P (h m) x₀ t - u t‖ := by
            rw [norm_sub_rev (y m)]; linarith [hy_dist m]
        _ = ‖catchingUpInterp P (h m) x₀ t - u t‖ + 2 * L * h m := add_comm _ _
    have hC_cl : IsClosed (C t) := by
      have := (hP t).range_eq
      rw [← this]
      have hfix : Set.range (P t) = {x | P t x = x} := by
        ext x; constructor
        · rintro ⟨a, rfl⟩; exact (hP t).apply_apply a
        · intro hx; exact ⟨x, hx⟩
      rw [hfix]
      exact isClosed_eq (hP t).lipschitzWith_one.continuous continuous_id
    exact hC_cl.mem_of_tendsto hy_tend (Eventually.of_forall hy_mem)
  have hvi : ∀ t ∈ Ioo (0 : ℝ) T, ∀ d : H, HasDerivAt u d t →
      ∀ z ∈ C t, 0 ≤ ⟪d, z - u t⟫_ℝ := fun t ht d hd z hz ↦ by
    have hsum_ineq : ∀ (m : ℕ) (r : ℝ), 0 < r → t + r ≤ T →
        ∃ (k₁ k₂ : ℕ), k₁ ≤ k₂ ∧
          ‖catchingUpInterp P (h m) x₀ (((k₁ : ℕ) : ℝ) * h m) -
            catchingUpInterp P (h m) x₀ t‖ ≤ L * h m ∧
          ‖catchingUpInterp P (h m) x₀ (((k₂ : ℕ) : ℝ) * h m) -
            catchingUpInterp P (h m) x₀ (t + r)‖ ≤ L * h m ∧
          0 ≤ ⟪catchingUpIterate P (h m) x₀ k₂ - catchingUpIterate P (h m) x₀ k₁,
              z - catchingUpIterate P (h m) x₀ k₁⟫_ℝ +
            2 * L ^ 2 * (r + 2 * h m) * (r + 2 * h m) := by
      intro m r hr htr
      set k₁ := Nat.floor (t / h m)
      set k₂ := Nat.floor ((t + r) / h m)
      have hk12 : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (hh_pos m).le)
      have ht1_lo : (k₁ : ℝ) * h m ≤ t :=
        (le_div_iff₀ (hh_pos m)).mp (Nat.floor_le (div_nonneg ht.1.le (hh_pos m).le))
      have ht1_hi : t ≤ ((k₁ + 1 : ℕ) : ℝ) * h m := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (div_le_iff₀ (hh_pos m)).mp (Nat.lt_floor_add_one (t / h m)).le
      have ht2_lo : (k₂ : ℝ) * h m ≤ t + r :=
        (le_div_iff₀ (hh_pos m)).mp (Nat.floor_le (div_nonneg (by linarith [ht.1]) (hh_pos m).le))
      have ht2_hi : t + r ≤ ((k₂ + 1 : ℕ) : ℝ) * h m := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (div_le_iff₀ (hh_pos m)).mp (Nat.lt_floor_add_one ((t + r) / h m)).le
      have htele : ∀ n : ℕ, k₁ ≤ n → n ≤ k₂ →
          0 ≤ ⟪catchingUpIterate P (h m) x₀ n - catchingUpIterate P (h m) x₀ k₁,
              z - catchingUpIterate P (h m) x₀ k₁⟫_ℝ +
            2 * L ^ 2 * ((n - k₁ : ℕ) : ℝ) * h m * (r + 2 * h m) := by
        intro n hkn hnk
        induction n, hkn using Nat.le_induction with
        | base => simp
        | succ n hkn ih =>
          have ih' := ih (Nat.le_of_succ_le hnk)
          obtain ⟨zn, hzn_mem, hzn_d⟩ := hvar t (((n + 1 : ℕ) : ℝ) * h m) z hz
          have hpin : 0 ≤ ⟪catchingUpIterate P (h m) x₀ (n + 1) -
              catchingUpIterate P (h m) x₀ n,
              zn - catchingUpIterate P (h m) x₀ (n + 1)⟫_ℝ := by
            have := (hP (((n + 1 : ℕ) : ℝ) * h m)).inner_sub_apply_le_zero
              (catchingUpIterate P (h m) x₀ n) hzn_mem
            rw [← neg_sub (P (((n + 1 : ℕ) : ℝ) * h m) (catchingUpIterate P (h m) x₀ n)),
              inner_neg_left, neg_nonpos] at this
            have heq : catchingUpIterate P (h m) x₀ (n + 1) =
                P (((n + 1 : ℕ) : ℝ) * h m) (catchingUpIterate P (h m) x₀ n) := by
              rw [catchingUpIterate]; push_cast; rfl
            rwa [heq]
          have htd : |((n + 1 : ℕ) : ℝ) * h m - t| ≤ r + 2 * h m := by
            have hlo : (k₁ : ℝ) * h m ≤ ((n + 1 : ℕ) : ℝ) * h m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ_of_le hkn)) (hh_pos m).le
            have hhi : ((n + 1 : ℕ) : ℝ) * h m ≤ ((k₂ + 1 : ℕ) : ℝ) * h m :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.le_succ_of_le hnk)) (hh_pos m).le
            have hk1d : t - (k₁ : ℝ) * h m ≤ h m := by
              have : ((k₁ + 1 : ℕ) : ℝ) * h m - (k₁ : ℝ) * h m = h m := by push_cast; ring
              linarith
            have hk2d : ((k₂ + 1 : ℕ) : ℝ) * h m - (t + r) ≤ h m := by
              have : ((k₂ + 1 : ℕ) : ℝ) * h m - (k₂ : ℝ) * h m = h m := by push_cast; ring
              linarith
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hzn_d' : ‖zn - z‖ ≤ L * (r + 2 * h m) := by
            rw [norm_sub_rev]
            exact hzn_d.trans (mul_le_mul_of_nonneg_left htd hL)
          have hxn_d : ‖catchingUpIterate P (h m) x₀ (n + 1) -
              catchingUpIterate P (h m) x₀ k₁‖ ≤ L * (r + 2 * h m) := by
            calc ‖catchingUpIterate P (h m) x₀ (n + 1) - catchingUpIterate P (h m) x₀ k₁‖
                = ‖catchingUpInterp P (h m) x₀ (((n + 1 : ℕ) : ℝ) * h m) -
                    catchingUpInterp P (h m) x₀ ((k₁ : ℝ) * h m)‖ := by
                  rw [catchingUpInterp_eq_grid P (hh_pos m), catchingUpInterp_eq_grid P (hh_pos m)]
              _ ≤ L * |((n + 1 : ℕ) : ℝ) * h m - (k₁ : ℝ) * h m| :=
                  (hstep_m m).2.2 _ _ (by positivity) (by positivity)
              _ ≤ L * (r + 2 * h m) := by
                  refine mul_le_mul_of_nonneg_left ?_ hL
                  have hlo : (k₁ : ℝ) * h m ≤ ((n + 1 : ℕ) : ℝ) * h m :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ_of_le hkn))
                      (hh_pos m).le
                  have hhi : ((n + 1 : ℕ) : ℝ) * h m ≤ ((k₂ + 1 : ℕ) : ℝ) * h m :=
                    mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr (Nat.le_succ_of_le hnk)) (hh_pos m).le
                  have hk2d : ((k₂ + 1 : ℕ) : ℝ) * h m - (t + r) ≤ h m := by
                    have : ((k₂ + 1 : ℕ) : ℝ) * h m - (k₂ : ℝ) * h m = h m := by push_cast; ring
                    linarith
                  have hk1_lo : t - h m ≤ (k₁ : ℝ) * h m := by
                    have : ((k₁ + 1 : ℕ) : ℝ) * h m - (k₁ : ℝ) * h m = h m := by push_cast; ring
                    linarith
                  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
          have hstep_in : 0 ≤ ⟪catchingUpIterate P (h m) x₀ (n + 1) -
              catchingUpIterate P (h m) x₀ n,
              z - catchingUpIterate P (h m) x₀ k₁⟫_ℝ +
              2 * L ^ 2 * h m * (r + 2 * h m) := by
            have hspl : z - catchingUpIterate P (h m) x₀ k₁ =
                (zn - catchingUpIterate P (h m) x₀ (n + 1)) +
                  ((z - zn) + (catchingUpIterate P (h m) x₀ (n + 1) -
                    catchingUpIterate P (h m) x₀ k₁)) := by abel
            rw [hspl, inner_add_right, inner_add_right]
            have hvel := (hstep_m m).2.1 n
            have hcs1 : |⟪catchingUpIterate P (h m) x₀ (n + 1) -
                catchingUpIterate P (h m) x₀ n, z - zn⟫_ℝ| ≤ L ^ 2 * h m * (r + 2 * h m) :=
              (abs_real_inner_le_norm _ _).trans (by
                calc _ ≤ (L * h m) * (L * (r + 2 * h m)) :=
                      mul_le_mul hvel (by rwa [norm_sub_rev]) (norm_nonneg _)
                        (mul_nonneg hL (hh_pos m).le)
                  _ = L ^ 2 * h m * (r + 2 * h m) := by ring)
            have hcs2 : |⟪catchingUpIterate P (h m) x₀ (n + 1) -
                catchingUpIterate P (h m) x₀ n,
                catchingUpIterate P (h m) x₀ (n + 1) -
                  catchingUpIterate P (h m) x₀ k₁⟫_ℝ| ≤ L ^ 2 * h m * (r + 2 * h m) :=
              (abs_real_inner_le_norm _ _).trans (by
                calc _ ≤ (L * h m) * (L * (r + 2 * h m)) :=
                      mul_le_mul hvel hxn_d (norm_nonneg _) (mul_nonneg hL (hh_pos m).le)
                  _ = L ^ 2 * h m * (r + 2 * h m) := by ring)
            linarith [neg_abs_le (⟪catchingUpIterate P (h m) x₀ (n + 1) -
              catchingUpIterate P (h m) x₀ n, z - zn⟫_ℝ),
              neg_abs_le (⟪catchingUpIterate P (h m) x₀ (n + 1) -
                catchingUpIterate P (h m) x₀ n,
                catchingUpIterate P (h m) x₀ (n + 1) -
                  catchingUpIterate P (h m) x₀ k₁⟫_ℝ)]
          have hadd_eq : catchingUpIterate P (h m) x₀ (n + 1) - catchingUpIterate P (h m) x₀ k₁ =
              (catchingUpIterate P (h m) x₀ (n + 1) - catchingUpIterate P (h m) x₀ n) +
                (catchingUpIterate P (h m) x₀ n - catchingUpIterate P (h m) x₀ k₁) := by abel
          have hnat : ((n + 1 - k₁ : ℕ) : ℝ) = ((n - k₁ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : n + 1 - k₁ = (n - k₁) + 1)
          rw [hadd_eq, inner_add_left, hnat]
          linarith
      refine ⟨k₁, k₂, hk12, ?_, ?_, ?_⟩
      · have h1 := (hstep_m m).2.2 t ((k₁ : ℝ) * h m) ht.1.le (by positivity)
        have : |(k₁ : ℝ) * h m - t| ≤ h m := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1_lo)]
          have : ((k₁ + 1 : ℕ) : ℝ) * h m - (k₁ : ℝ) * h m = h m := by push_cast; ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left this hL)
      · have h1 := (hstep_m m).2.2 (t + r) ((k₂ : ℝ) * h m) (by linarith [ht.1]) (by positivity)
        have : |(k₂ : ℝ) * h m - (t + r)| ≤ h m := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht2_lo)]
          have : ((k₂ + 1 : ℕ) : ℝ) * h m - (k₂ : ℝ) * h m = h m := by push_cast; ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left this hL)
      · have ht_fin := htele k₂ hk12 le_rfl
        have hk_bd : ((k₂ - k₁ : ℕ) : ℝ) * h m ≤ r + 2 * h m := by
          rw [Nat.cast_sub hk12, sub_mul]
          have : ((k₁ + 1 : ℕ) : ℝ) * h m - (k₁ : ℝ) * h m = h m := by push_cast; ring
          linarith
        have hrem : 2 * L ^ 2 * ((k₂ - k₁ : ℕ) : ℝ) * h m * (r + 2 * h m) ≤
            2 * L ^ 2 * (r + 2 * h m) * (r + 2 * h m) := by
          have hr_nn : 0 ≤ r + 2 * h m := by positivity
          calc 2 * L ^ 2 * ((k₂ - k₁ : ℕ) : ℝ) * h m * (r + 2 * h m)
              = 2 * L ^ 2 * (((k₂ - k₁ : ℕ) : ℝ) * h m) * (r + 2 * h m) := by ring
            _ ≤ 2 * L ^ 2 * (r + 2 * h m) * (r + 2 * h m) := by gcongr
        linarith
    have havg : ∀ r : ℝ, 0 < r → t + r ≤ T →
        0 ≤ ⟪u (t + r) - u t, z - u t⟫_ℝ + 2 * L ^ 2 * r ^ 2 := fun r hr htr ↦ by
      choose k₁ k₂ _ hd1 hd2 hmain using fun m ↦ hsum_ineq m r hr htr
      have hhm0 : Tendsto h atTop (𝓝 0) := by
        simpa only [h, div_eq_mul_inv, mul_zero, inv_pow] using
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      have ht1 : Tendsto (fun m ↦ catchingUpIterate P (h m) x₀ (k₁ m)) atTop (𝓝 (u t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim0 : Tendsto (fun m ↦ L * h m + ‖catchingUpInterp P (h m) x₀ t - u t‖)
            atTop (𝓝 0) := by
          have := (hhm0.const_mul L).add
            (tendsto_iff_norm_sub_tendsto_zero.mp (htend t ⟨ht.1.le, ht.2.le⟩))
          simpa only [mul_zero, add_zero] using this
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim0
        rw [← catchingUpInterp_eq_grid P (hh_pos m) x₀ (k₁ m)]
        calc ‖catchingUpInterp P (h m) x₀ ((k₁ m : ℝ) * h m) - u t‖
            ≤ ‖catchingUpInterp P (h m) x₀ ((k₁ m : ℝ) * h m) -
                catchingUpInterp P (h m) x₀ t‖ +
              ‖catchingUpInterp P (h m) x₀ t - u t‖ := by
              have := norm_add_le
                (catchingUpInterp P (h m) x₀ ((k₁ m : ℝ) * h m) -
                  catchingUpInterp P (h m) x₀ t)
                (catchingUpInterp P (h m) x₀ t - u t)
              simpa only [sub_add_sub_cancel] using this
          _ ≤ L * h m + ‖catchingUpInterp P (h m) x₀ t - u t‖ := by gcongr; exact hd1 m
      have ht2 : Tendsto (fun m ↦ catchingUpIterate P (h m) x₀ (k₂ m)) atTop (𝓝 (u (t + r))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlim0 : Tendsto (fun m ↦ L * h m + ‖catchingUpInterp P (h m) x₀ (t + r) - u (t + r)‖)
            atTop (𝓝 0) := by
          have := (hhm0.const_mul L).add
            (tendsto_iff_norm_sub_tendsto_zero.mp (htend (t + r) ⟨by linarith [ht.1], htr⟩))
          simpa only [mul_zero, add_zero] using this
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim0
        rw [← catchingUpInterp_eq_grid P (hh_pos m) x₀ (k₂ m)]
        calc ‖catchingUpInterp P (h m) x₀ ((k₂ m : ℝ) * h m) - u (t + r)‖
            ≤ ‖catchingUpInterp P (h m) x₀ ((k₂ m : ℝ) * h m) -
                catchingUpInterp P (h m) x₀ (t + r)‖ +
              ‖catchingUpInterp P (h m) x₀ (t + r) - u (t + r)‖ := by
              have := norm_add_le
                (catchingUpInterp P (h m) x₀ ((k₂ m : ℝ) * h m) -
                  catchingUpInterp P (h m) x₀ (t + r))
                (catchingUpInterp P (h m) x₀ (t + r) - u (t + r))
              simpa only [sub_add_sub_cancel] using this
          _ ≤ L * h m + ‖catchingUpInterp P (h m) x₀ (t + r) - u (t + r)‖ := by gcongr; exact hd2 m
      have hrhs_tend : Tendsto (fun m ↦ ⟪catchingUpIterate P (h m) x₀ (k₂ m) -
          catchingUpIterate P (h m) x₀ (k₁ m), z - catchingUpIterate P (h m) x₀ (k₁ m)⟫_ℝ +
          2 * L ^ 2 * (r + 2 * h m) * (r + 2 * h m)) atTop
          (𝓝 (⟪u (t + r) - u t, z - u t⟫_ℝ + 2 * L ^ 2 * r ^ 2)) := by
        have hin := Filter.Tendsto.inner (𝕜 := ℝ) (ht2.sub ht1)
          ((tendsto_const_nhds (x := z)).sub ht1)
        have hrem : Tendsto (fun m ↦ 2 * L ^ 2 * (r + 2 * h m) * (r + 2 * h m)) atTop
            (𝓝 (2 * L ^ 2 * r ^ 2)) := by
          have hr' : Tendsto (fun m ↦ r + 2 * h m) atTop (𝓝 r) := by
            simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhm0.const_mul 2)
          have hprod := (hr'.mul hr').const_mul (2 * L ^ 2)
          convert hprod using 1
          · funext m; ring
          · exact congrArg nhds (by ring)
        exact hin.add hrem
      exact ge_of_tendsto' hrhs_tend hmain
    have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * ⟪u (t + r) - u t, z - u t⟫_ℝ + 2 * L ^ 2 * r)
        (𝓝[>] 0) (𝓝 ⟪d, z - u t⟫_ℝ) := by
      have h1 := ((innerSL ℝ).flip (z - u t)).continuous.tendsto d |>.comp
        hd.tendsto_slope_zero_right
      have h2 : Tendsto (fun r : ℝ ↦ 2 * L ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero, id_eq] using
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ))
            tendsto_id).const_mul (2 * L ^ 2)
      refine (h1.add h2).congr' (Eventually.of_forall fun r ↦ ?_) |>.trans_eq
        (by rw [add_zero, ContinuousLinearMap.flip_apply, innerSL_apply_apply])
      simp only [Function.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
        inner_smul_left, RCLike.conj_to_real]
    have hev_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ t + r ≤ T := by
      have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
      have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < T - t :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually
          (Iio_mem_nhds (sub_pos.mpr ht.2))
      filter_upwards [h1, h2] with r hr1 hr2
      exact ⟨hr1, by linarith⟩
    exact ge_of_tendsto hslope (hev_pos.mono fun r ⟨hr, htr⟩ ↦ by
      have hm := mul_le_mul_of_nonneg_left (havg r hr htr) (inv_nonneg.mpr hr.le)
      rw [mul_zero, mul_add] at hm
      have hsimp : r⁻¹ * (2 * L ^ 2 * r ^ 2) = 2 * L ^ 2 * r := by field_simp [hr.ne']
      rwa [hsimp] at hm)
  exact ⟨u, htend, hu0, hu_mem, hu_lip, hvi⟩

end MoreauCatchingUp

section TimeDependentVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Lipschitz stability of time-dependent strongly monotone VIs (`7.07`, [facchinei2004]).**
On an arbitrary complete real Hilbert space `H`, if `C : ℝ → Set H` has metric projections `P t`
with `L_C`-Lipschitz variation, `F : ℝ → H → H` is `κ`-strongly monotone and `L_F`-Lipschitz in
state, and `‖F t x - F s x‖ ≤ M * |t - s|`, then any two solutions `x s ∈ VI(F s, C s)` and
`x t ∈ VI(F t, C t)` satisfy:
1. the parametric stability inequality for any `v_t ∈ C t` witnessing `‖x s - v_t‖ ≤ L_C |t - s|`,
   `κ * ‖x t - v_t‖² ≤ (M + L_F * L_C) * |t - s| * ‖x t - v_t‖ + 2 * B * L_C * |t - s|`
   whenever `‖F s (x s)‖ ≤ B` (hence `‖x t - x s‖ ≤ ‖x t - v_t‖ + L_C * |t - s|`);
2. the one-step projected forward-backward tracking contraction for
   `z (k + 1) = P ((k + 1) * h) (z k - η • F (k * h) (z k))`.
This differs from [facchinei2004] by working on arbitrary complete real Hilbert spaces with
time-varying closed convex sets. -/
@[main_result, cite facchinei2004 "Chapter 5, sensitivity of parametric strongly monotone VI"
  (relation := adapted)]
theorem time_dependent_vi_stability_and_tracking {C : ℝ → Set H} {P : ℝ → H → H}
    {F : ℝ → H → H} {κ L_F L_C M η : ℝ} {x : ℝ → H}
    (hP : ∀ t, IsMetricProjection (C t) (P t))
    (hLF : 0 ≤ L_F) (hη : 0 < η)
    (hq_nn : 0 ≤ 1 - 2 * κ * η + L_F ^ 2 * η ^ 2)
    (hvar : ∀ s t u, u ∈ C s → ∃ v ∈ C t, ‖u - v‖ ≤ L_C * |t - s|)
    (hmono : ∀ t u v, u ∈ C t → v ∈ C t →
      κ * ‖u - v‖ ^ 2 ≤ ⟪F t u - F t v, u - v⟫_ℝ)
    (hlip : ∀ t u v, ‖F t u - F t v‖ ≤ L_F * ‖u - v‖)
    (htime : ∀ s t u, ‖F t u - F s u‖ ≤ M * |t - s|)
    (hsol : ∀ t, IsVISolution (fun y ↦ innerSL ℝ (F t y)) (C t) (x t)) :
    (∀ s t B : ℝ, ‖F s (x s)‖ ≤ B →
      ∃ v_t ∈ C t, ‖x s - v_t‖ ≤ L_C * |t - s| ∧
        κ * ‖x t - v_t‖ ^ 2 ≤
          (M + L_F * L_C) * |t - s| * ‖x t - v_t‖ + 2 * B * L_C * |t - s|) ∧
    (∀ (h : ℝ) (z : ℕ → H), 0 < h → z 0 ∈ C 0 →
      (∀ k : ℕ, z (k + 1) = P ((k + 1 : ℝ) * h) (z k - η • F ((k : ℝ) * h) (z k))) →
      ∀ k : ℕ, ‖z (k + 1) - x ((k + 1 : ℝ) * h)‖ ≤
        Real.sqrt (1 - 2 * κ * η + L_F ^ 2 * η ^ 2) * ‖z k - x ((k : ℝ) * h)‖ +
          (1 + η * L_F) * ‖x ((k + 1 : ℝ) * h) - x ((k : ℝ) * h)‖ + η * M * h) := by
  constructor
  · intro s t B hB
    obtain ⟨v_t, hvt_mem, hvt_d⟩ := hvar s t (x s) (hsol s).1
    obtain ⟨v_s, hvs_mem, hvs_d⟩ := hvar t s (x t) (hsol t).1
    refine ⟨v_t, hvt_mem, hvt_d, ?_⟩
    have h1 : 0 ≤ ⟪F t (x t), v_t - x t⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (hsol t).2 hvt_mem
    have h2 : 0 ≤ ⟪F s (x s), v_s - x s⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (hsol s).2 hvs_mem
    have hm : κ * ‖x t - v_t‖ ^ 2 ≤ ⟪F t (x t) - F t v_t, x t - v_t⟫_ℝ :=
      hmono t (x t) v_t (hsol t).1 hvt_mem
    have hstep1 : κ * ‖x t - v_t‖ ^ 2 ≤ ⟪F t v_t, v_t - x t⟫_ℝ := by
      rw [inner_sub_left] at hm
      have hneg : ⟪F t (x t), x t - v_t⟫_ℝ = -⟪F t (x t), v_t - x t⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hneg2 : ⟪F t v_t, x t - v_t⟫_ℝ = -⟪F t v_t, v_t - x t⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hdecomp : ⟪F t v_t, v_t - x t⟫_ℝ ≤
        ⟪F t v_t - F s (x s), v_t - x t⟫_ℝ +
          ⟪F s (x s), (v_t - x s) + (v_s - x t)⟫_ℝ := by
      have hid : ⟪F t v_t, v_t - x t⟫_ℝ =
          ⟪F t v_t - F s (x s), v_t - x t⟫_ℝ + ⟪F s (x s), v_t - x t⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hvec : (v_t - x s) + (v_s - x t) = (v_t - x t) + (v_s - x s) := by abel
      rw [hid, hvec, inner_add_right]
      linarith
    have hdiff_F : ‖F t v_t - F s (x s)‖ ≤ (M + L_F * L_C) * |t - s| := by
      calc ‖F t v_t - F s (x s)‖
          ≤ ‖F t v_t - F t (x s)‖ + ‖F t (x s) - F s (x s)‖ := by
            have := norm_add_le (F t v_t - F t (x s)) (F t (x s) - F s (x s))
            simpa only [sub_add_sub_cancel] using this
        _ ≤ L_F * ‖v_t - x s‖ + M * |t - s| := add_le_add (hlip t v_t (x s)) (htime s t (x s))
        _ ≤ L_F * (L_C * |t - s|) + M * |t - s| := by
            have hvt' : ‖v_t - x s‖ ≤ L_C * |t - s| := by rwa [norm_sub_rev] at hvt_d
            have := mul_le_mul_of_nonneg_left hvt' hLF
            linarith
        _ = (M + L_F * L_C) * |t - s| := by ring
    have hterm1 : ⟪F t v_t - F s (x s), v_t - x t⟫_ℝ ≤
        (M + L_F * L_C) * |t - s| * ‖x t - v_t‖ := by
      calc ⟪F t v_t - F s (x s), v_t - x t⟫_ℝ
          ≤ ‖F t v_t - F s (x s)‖ * ‖v_t - x t‖ := real_inner_le_norm _ _
        _ = ‖F t v_t - F s (x s)‖ * ‖x t - v_t‖ := by rw [norm_sub_rev v_t (x t)]
        _ ≤ (M + L_F * L_C) * |t - s| * ‖x t - v_t‖ :=
            mul_le_mul_of_nonneg_right hdiff_F (norm_nonneg _)
    have hsum_v : ‖(v_t - x s) + (v_s - x t)‖ ≤ 2 * L_C * |t - s| := by
      calc ‖(v_t - x s) + (v_s - x t)‖
          ≤ ‖v_t - x s‖ + ‖v_s - x t‖ := norm_add_le _ _
        _ = ‖x s - v_t‖ + ‖x t - v_s‖ := by rw [norm_sub_rev (v_t), norm_sub_rev (v_s)]
        _ ≤ L_C * |t - s| + L_C * |s - t| := add_le_add hvt_d hvs_d
        _ = 2 * L_C * |t - s| := by rw [abs_sub_comm s t]; ring
    have hterm2 : ⟪F s (x s), (v_t - x s) + (v_s - x t)⟫_ℝ ≤ 2 * B * L_C * |t - s| := by
      have hB_nn : 0 ≤ B := (norm_nonneg _).trans hB
      calc ⟪F s (x s), (v_t - x s) + (v_s - x t)⟫_ℝ
          ≤ ‖F s (x s)‖ * ‖(v_t - x s) + (v_s - x t)‖ := real_inner_le_norm _ _
        _ ≤ B * (2 * L_C * |t - s|) :=
            mul_le_mul hB hsum_v (norm_nonneg _) hB_nn
        _ = 2 * B * L_C * |t - s| := by ring
    exact hstep1.trans (hdecomp.trans (add_le_add hterm1 hterm2))
  · intro h z hh hz0 hz k
    set tk : ℝ := (k : ℝ) * h
    set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hzk_mem : z k ∈ C tk := by
      cases k with
      | zero => simpa [tk] using hz0
      | succ k' =>
        have : tk = ((k' : ℝ) + 1) * h := by simp [tk, Nat.cast_add, Nat.cast_one]
        rw [this, hz k']; exact (hP _).mem _
    have hfix1 : P tk1 (x tk1 - η • F tk1 (x tk1)) = x tk1 := by
      have hmem_nc := (isVISolution_iff_neg_mem_normalCone.mp (hsol tk1)).2
      have hsm : innerSL ℝ (-(η • F tk1 (x tk1))) ∈
          OptimizationDynamics.normalCone (C tk1) (x tk1) := by
        have : innerSL ℝ (-(η • F tk1 (x tk1))) = η • (-innerSL ℝ (F tk1 (x tk1))) := by
          rw [map_neg, map_smul, smul_neg]
        rw [this]; exact smul_mem_normalCone hmem_nc hη.le
      have := (hP tk1).apply_add_of_innerSL_mem_normalCone (hsol tk1).1 hsm
      simpa only [sub_eq_add_neg] using this
    have hcontr : ‖(z k - η • F tk (z k)) - (x tk - η • F tk (x tk))‖ ^ 2 ≤
        (1 - 2 * κ * η + L_F ^ 2 * η ^ 2) * ‖z k - x tk‖ ^ 2 := by
      have hsub : (z k - η • F tk (z k)) - (x tk - η • F tk (x tk)) =
          (z k - x tk) - η • (F tk (z k) - F tk (x tk)) := by module
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        inner_smul_right, real_inner_comm (F tk (z k) - F tk (x tk)) (z k - x tk)]
      have hF_sq : ‖F tk (z k) - F tk (x tk)‖ ^ 2 ≤ L_F ^ 2 * ‖z k - x tk‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hlip tk (z k) (x tk)) 2
      have hm := hmono tk (z k) (x tk) hzk_mem (hsol tk).1
      nlinarith [sq_nonneg η]
    have hdrift : ‖(x tk - η • F tk (x tk)) - (x tk1 - η • F tk1 (x tk1))‖ ≤
        (1 + η * L_F) * ‖x tk1 - x tk‖ + η * M * h := by
      have hspl : (x tk - η • F tk (x tk)) - (x tk1 - η • F tk1 (x tk1)) =
          (x tk - x tk1) + η • ((F tk1 (x tk1) - F tk1 (x tk)) + (F tk1 (x tk) - F tk (x tk))) := by
        module
      rw [hspl]
      have htd : |tk1 - tk| = h := by
        have : tk1 - tk = h := by simp only [tk, tk1]; push_cast; ring
        rw [this, abs_of_pos hh]
      calc ‖(x tk - x tk1) +
              η • ((F tk1 (x tk1) - F tk1 (x tk)) + (F tk1 (x tk) - F tk (x tk)))‖
          ≤ ‖x tk - x tk1‖ +
              η * (‖F tk1 (x tk1) - F tk1 (x tk)‖ + ‖F tk1 (x tk) - F tk (x tk)‖) := by
            have h1 := norm_add_le (x tk - x tk1)
              (η • ((F tk1 (x tk1) - F tk1 (x tk)) + (F tk1 (x tk) - F tk (x tk))))
            rw [norm_smul, Real.norm_of_nonneg hη.le] at h1
            have h2 := mul_le_mul_of_nonneg_left
              (norm_add_le (F tk1 (x tk1) - F tk1 (x tk)) (F tk1 (x tk) - F tk (x tk))) hη.le
            linarith
        _ ≤ ‖x tk1 - x tk‖ + η * (L_F * ‖x tk1 - x tk‖ + M * |tk1 - tk|) := by
            rw [norm_sub_rev (x tk) (x tk1)]
            have h1 := hlip tk1 (x tk1) (x tk)
            have h2 := htime tk tk1 (x tk)
            have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hη.le
            linarith
        _ = (1 + η * L_F) * ‖x tk1 - x tk‖ + η * M * h := by rw [htd]; ring
    have htk1_eq : tk1 = ((k : ℝ) + 1) * h := by simp [tk1, Nat.cast_add, Nat.cast_one]
    rw [show ((k : ℝ) + 1) * h = tk1 from htk1_eq.symm]
    calc ‖z (k + 1) - x tk1‖
        = ‖P tk1 (z k - η • F tk (z k)) - P tk1 (x tk1 - η • F tk1 (x tk1))‖ := by
          have htk1 : tk1 = (k + 1 : ℝ) * h := by simp [tk1, Nat.cast_add, Nat.cast_one]
          rw [hz k, ← htk1, hfix1]
      _ ≤ ‖(z k - η • F tk (z k)) - (x tk1 - η • F tk1 (x tk1))‖ :=
          (hP tk1).norm_sub_le _ _
      _ ≤ ‖(z k - η • F tk (z k)) - (x tk - η • F tk (x tk))‖ +
            ‖(x tk - η • F tk (x tk)) - (x tk1 - η • F tk1 (x tk1))‖ := by
          have := norm_add_le
            ((z k - η • F tk (z k)) - (x tk - η • F tk (x tk)))
            ((x tk - η • F tk (x tk)) - (x tk1 - η • F tk1 (x tk1)))
          simpa only [sub_add_sub_cancel] using this
      _ ≤ Real.sqrt (1 - 2 * κ * η + L_F ^ 2 * η ^ 2) * ‖z k - x tk‖ +
            ((1 + η * L_F) * ‖x tk1 - x tk‖ + η * M * h) := by
          refine add_le_add ?_ hdrift
          rw [← Real.sqrt_sq (norm_nonneg _),
            ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
          exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hq_nn]; exact hcontr)
      _ = Real.sqrt (1 - 2 * κ * η + L_F ^ 2 * η ^ 2) * ‖z k - x tk‖ +
            (1 + η * L_F) * ‖x tk1 - x tk‖ + η * M * h := by ring

end TimeDependentVI

end OptimizationDynamics.VI
