/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.TransportDamping.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Slope-floor regularization of transport–damping

The floor on the spatial derivative is proportional to the damping
coefficient. The resulting Hamiltonian has a spatial modulus uniform in
the slope near points where the damping coefficient is positive.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

/-- **The floor-clamped Hamiltonian** of the class `β_t = A(c) − B(c)(β − μ(c))/β_c`:
the slope is floored at `ℓ·B(c)`, i.e. the slope in the coordinate `X` (with `X' = B`) is
floored at `ℓ`. Where `u ≥ ℓ B(c)` this is the Hamiltonian of the dynamics. -/
noncomputable def floorHamiltonian (ℓ : ℝ) (A B μ : ℝ → ℝ) (c z u : ℝ) : ℝ :=
  -A c + B c * (z - μ c) / max u (ℓ * B c)

variable {ℓ : ℝ} {A B μ : ℝ → ℝ} {c z u : ℝ}

/-- The clamped denominator is positive as soon as the floor is. -/
theorem floor_max_pos (hℓ : 0 < ℓ) (hB : 0 < B c) : 0 < max u (ℓ * B c) :=
  lt_of_lt_of_le (mul_pos hℓ hB) (le_max_right _ _)

/-- Monotonicity in the value. -/
theorem floorHamiltonian_mono {z' : ℝ} (hℓ : 0 < ℓ) (hB : 0 ≤ B c) (hz : z' ≤ z) :
    floorHamiltonian ℓ A B μ c z' u ≤ floorHamiltonian ℓ A B μ c z u := by
  have hden : 0 ≤ max u (ℓ * B c) := le_trans (mul_nonneg hℓ.le hB) (le_max_right _ _)
  have hnum : B c * (z' - μ c) ≤ B c * (z - μ c) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  unfold floorHamiltonian
  have := div_le_div_of_nonneg_right hnum hden
  linarith

/-- **Above the floor the clamp is inactive**: there `H_ℓ` is the Hamiltonian of the
dynamics. -/
theorem floorHamiltonian_of_floor_le (h : ℓ * B c ≤ u) :
    floorHamiltonian ℓ A B μ c z u = -A c + B c * (z - μ c) / u := by
  rw [floorHamiltonian, max_eq_left h]

/-- **At or below the floor** `H_ℓ` is affine in `z` with gain `1/ℓ`. -/
theorem floorHamiltonian_of_le_floor (hℓ : 0 < ℓ) (hB : 0 < B c) (h : u ≤ ℓ * B c) :
    floorHamiltonian ℓ A B μ c z u = -A c + (z - μ c) / ℓ := by
  rw [floorHamiltonian, max_eq_right h]
  congr 1
  field_simp

/-- **The value at the floor slope.** -/
theorem floorHamiltonian_at_floor (hℓ : 0 < ℓ) (hB : 0 < B c) :
    floorHamiltonian ℓ A B μ c z (ℓ * B c) = -A c + (z - μ c) / ℓ :=
  floorHamiltonian_of_le_floor hℓ hB le_rfl

/-- **The two-sided bounds, below the anchor**: `H_ℓ ≤ −A`. -/
theorem floorHamiltonian_le_of_le_anchor (hℓ : 0 < ℓ) (hB : 0 < B c) (hz : z ≤ μ c) :
    floorHamiltonian ℓ A B μ c z u ≤ -A c := by
  have hnum : B c * (z - μ c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)
  have := div_nonpos_of_nonpos_of_nonneg hnum (floor_max_pos (u := u) hℓ hB).le
  unfold floorHamiltonian
  linarith

/-- **The two-sided bounds, above the anchor, upper bound**: `H_ℓ ≤ −A + (z − μ)/ℓ`. -/
theorem floorHamiltonian_le (hℓ : 0 < ℓ) (hB : 0 < B c) (hz : μ c ≤ z) :
    floorHamiltonian ℓ A B μ c z u ≤ -A c + (z - μ c) / ℓ := by
  rw [← floorHamiltonian_at_floor (z := z) (A := A) (μ := μ) hℓ hB]
  unfold floorHamiltonian
  rw [max_self]
  have hnum : 0 ≤ B c * (z - μ c) := mul_nonneg hB.le (by linarith)
  have := div_le_div_of_nonneg_left hnum (mul_pos hℓ hB) (le_max_right u (ℓ * B c))
  linarith

/-- **The two-sided bounds, above the anchor, lower bound**: `−A ≤ H_ℓ`. -/
theorem floorHamiltonian_ge (hℓ : 0 < ℓ) (hB : 0 < B c) (hz : μ c ≤ z) :
    -A c ≤ floorHamiltonian ℓ A B μ c z u := by
  have hnum : 0 ≤ B c * (z - μ c) := mul_nonneg hB.le (by linarith)
  have := div_nonneg hnum (floor_max_pos (u := u) hℓ hB).le
  unfold floorHamiltonian
  linarith

/-- Antitonicity in the slope at values above the anchor. -/
theorem floorHamiltonian_antitone_slope {u' : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B c)
    (hz : μ c ≤ z) (hu : u ≤ u') :
    floorHamiltonian ℓ A B μ c z u' ≤ floorHamiltonian ℓ A B μ c z u := by
  have hnum : 0 ≤ B c * (z - μ c) := mul_nonneg hB.le (by linarith)
  have := div_le_div_of_nonneg_left hnum (floor_max_pos (u := u) hℓ hB)
    (max_le_max hu le_rfl)
  unfold floorHamiltonian
  linarith

/-- **Antitone in the floor** at values above the anchor: raising the floor can only lower
the Hamiltonian. -/
theorem floorHamiltonian_floor_anti {ℓ₁ ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) (hℓ : ℓ₂ ≤ ℓ₁) (hB : 0 < B c)
    (hz : μ c ≤ z) :
    floorHamiltonian ℓ₁ A B μ c z u ≤ floorHamiltonian ℓ₂ A B μ c z u := by
  have hnum : 0 ≤ B c * (z - μ c) := mul_nonneg hB.le (by linarith)
  have hmono : max u (ℓ₂ * B c) ≤ max u (ℓ₁ * B c) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_right hℓ hB.le)
  have := div_le_div_of_nonneg_left hnum (floor_max_pos (u := u) hℓ₂ hB) hmono
  unfold floorHamiltonian
  linarith

/-- Continuity at points with positive damping. -/
theorem floorHamiltonian_continuousAt (hA : ContinuousAt A c) (hB' : ContinuousAt B c)
    (hμ : ContinuousAt μ c) (hB : 0 < B c) (hℓ : 0 < ℓ) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ floorHamiltonian ℓ A B μ q.1 q.2.1 q.2.2) (c, z, u) := by
  have hfst : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (c, z, u) := continuousAt_fst
  have hAq : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ A q.1) (c, z, u) :=
    ContinuousAt.comp (x := ((c, z, u) : ℝ × ℝ × ℝ)) hA hfst
  have hBq : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ B q.1) (c, z, u) :=
    ContinuousAt.comp (x := ((c, z, u) : ℝ × ℝ × ℝ)) hB' hfst
  have hμq : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ μ q.1) (c, z, u) :=
    ContinuousAt.comp (x := ((c, z, u) : ℝ × ℝ × ℝ)) hμ hfst
  have hz : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (c, z, u) :=
    continuous_snd.fst.continuousAt
  have hu : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (c, z, u) :=
    continuous_snd.snd.continuousAt
  have hden : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ max q.2.2 (ℓ * B q.1)) (c, z, u) :=
    hu.sup (continuousAt_const.mul hBq)
  have hne : max u (ℓ * B c) ≠ 0 := (floor_max_pos hℓ hB).ne'
  have hnum : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ B q.1 * (q.2.1 - μ q.1)) (c, z, u) :=
    hBq.mul (hz.sub hμq)
  exact hAq.neg.add (hnum.div hden hne)

/-- The gain `b / max(p, ℓ b)` written as `min(b/p, 1/ℓ)` for a positive slope `p`. -/
private theorem floor_gain_eq_min {b p : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) (hp : 0 < p) :
    b / max p (ℓ * b) = min (b / p) (1 / ℓ) := by
  rcases le_total p (ℓ * b) with h | h
  · rw [max_eq_right h, min_eq_right]
    · field_simp
    · rw [div_le_div_iff₀ hℓ hp]; linarith
  · rw [max_eq_left h, min_eq_left]
    rw [div_le_div_iff₀ hp hℓ]; linarith

/-- The gain is at most `1/ℓ`. -/
private theorem floor_gain_le {b p : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) :
    b / max p (ℓ * b) ≤ 1 / ℓ := by
  calc b / max p (ℓ * b) ≤ b / (ℓ * b) :=
        div_le_div_of_nonneg_left hb.le (mul_pos hℓ hb) (le_max_right _ _)
    _ = 1 / ℓ := by field_simp

/-- The gain is nonnegative. -/
private theorem floor_gain_nonneg {b p : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) :
    0 ≤ b / max p (ℓ * b) :=
  div_nonneg hb.le (lt_of_lt_of_le (mul_pos hℓ hb) (le_max_right _ _)).le

/-- The gain is Lipschitz in `b` uniformly in the slope, on `b ≥ m > 0`. -/
private theorem abs_floor_gain_sub_le {b b' p m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m)
    (hb : m ≤ b) (hb' : m ≤ b') :
    |b / max p (ℓ * b) - b' / max p (ℓ * b')| ≤ |b - b'| / (ℓ * m) := by
  have hbpos : 0 < b := lt_of_lt_of_le hm hb
  have hb'pos : 0 < b' := lt_of_lt_of_le hm hb'
  have hℓm : 0 < ℓ * m := mul_pos hℓ hm
  rcases le_or_gt p (ℓ * m) with hp | hp
  · -- both slopes are at or below the floor: both gains are `1/ℓ`
    have h1 : p ≤ ℓ * b := le_trans hp (mul_le_mul_of_nonneg_left hb hℓ.le)
    have h2 : p ≤ ℓ * b' := le_trans hp (mul_le_mul_of_nonneg_left hb' hℓ.le)
    rw [max_eq_right h1, max_eq_right h2]
    have e1 : b / (ℓ * b) = 1 / ℓ := by field_simp
    have e2 : b' / (ℓ * b') = 1 / ℓ := by field_simp
    rw [e1, e2, sub_self, abs_zero]
    positivity
  · have hp0 : 0 < p := lt_trans hℓm hp
    rw [floor_gain_eq_min hℓ hbpos hp0, floor_gain_eq_min hℓ hb'pos hp0]
    refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    rw [← sub_div, abs_div, abs_of_pos hp0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hℓm hp.le

/-- Spatial modulus estimate. At points where the damping is at least
`m > 0`, uniformly in the slope `p` and for `|z| ≤ R`, `|μ(c)| ≤ M`:
`H_ℓ(c,z,p) − H_ℓ(x,z,p) ≤ |A c − A x| + (R + M)|B c − B x|/(ℓ m) + |μ c − μ x|/ℓ`. -/
theorem floorHamiltonian_sub_le {x p m R M : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) (hBc : m ≤ B c)
    (hBx : m ≤ B x) (hz : |z| ≤ R) (hμ : |μ c| ≤ M) :
    floorHamiltonian ℓ A B μ c z p - floorHamiltonian ℓ A B μ x z p
      ≤ |A c - A x| + (R + M) * (|B c - B x| / (ℓ * m)) + |μ c - μ x| / ℓ := by
  set gc := B c / max p (ℓ * B c) with hgc
  set gx := B x / max p (ℓ * B x) with hgx
  have hBcpos : 0 < B c := lt_of_lt_of_le hm hBc
  have hBxpos : 0 < B x := lt_of_lt_of_le hm hBx
  have hsplit : floorHamiltonian ℓ A B μ c z p - floorHamiltonian ℓ A B μ x z p
      = (A x - A c) + (z - μ c) * (gc - gx) + (μ x - μ c) * gx := by
    simp only [floorHamiltonian, hgc, hgx, mul_div_assoc]
    ring
  rw [hsplit]
  have h1 : A x - A c ≤ |A c - A x| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : (z - μ c) * (gc - gx) ≤ (R + M) * (|B c - B x| / (ℓ * m)) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    have hzμ : |z - μ c| ≤ R + M := le_trans (abs_sub _ _) (add_le_add hz hμ)
    exact mul_le_mul hzμ (abs_floor_gain_sub_le hℓ hm hBc hBx) (abs_nonneg _)
      (le_trans (abs_nonneg _) hzμ)
  have h3 : (μ x - μ c) * gx ≤ |μ c - μ x| / ℓ := by
    have hg0 : 0 ≤ gx := floor_gain_nonneg hℓ hBxpos
    have hg1 : gx ≤ 1 / ℓ := floor_gain_le hℓ hBxpos
    have hμ' : μ x - μ c ≤ |μ c - μ x| := by
      rw [abs_sub_comm]; exact le_abs_self _
    calc (μ x - μ c) * gx ≤ |μ c - μ x| * gx := mul_le_mul_of_nonneg_right hμ' hg0
      _ ≤ |μ c - μ x| * (1 / ℓ) := mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
      _ = |μ c - μ x| / ℓ := by ring
  linarith

/-- Above the floor, the clamped Hamiltonian agrees with the underlying Hamiltonian. -/
theorem floorHamiltonian_eq_hamiltonian (h : ℓ * B c ≤ u) :
    floorHamiltonian ℓ A B μ c z u = hamiltonian A B μ c z u := by
  rw [floorHamiltonian_of_floor_le h]
  unfold hamiltonian drift
  ring

end OptimizationDynamics.TransportDamping
