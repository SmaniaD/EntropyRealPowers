import EntropyRealPowers.DisplacementDefs

/-!
# The threshold and the coefficient of displacement

The inequality d₀ > α guarantees a finite logarithmic interval.
We also need d₀² − α² > 1 − d₀ to compare first displacements at
different terminal points. The identity for κ₀ below is the quadratic
equation used to complete a square.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

theorem d₀_pos (α : ℝ) : 0 < d₀ α := lt_min one_pos (by positivity)

theorem d₀_le (α : ℝ) : d₀ α ≤ 1 := min_le_left _ _

theorem d₀_gt (_hα : 0 < α) (ha : α < 1) : α < d₀ α := by
  apply lt_min ha
  nlinarith [sq_nonneg (α-9/8)]

theorem d₀_gap (hα : 0 < α) (ha : α < 1) : 1-d₀ α < (d₀ α)^2 - α^2 := by
  unfold d₀
  rcases le_total 1 (3/4 + 4*α^2/9) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (α^2)]

theorem d₀_sq (hα : 0 < α) (ha : α < 1) : 0 < (d₀ α)^2 - α^2 :=
  (sub_nonneg.mpr (d₀_le α)).trans_lt (d₀_gap hα ha)

theorem L₀_pos (hα : 0 < α) (ha : α < 1) : 0 < L₀ α := by
  apply div_pos _ hα
  apply Real.log_pos
  rw [lt_div_iff₀ (sub_pos.mpr (d₀_gt hα ha))]
  linarith

theorem L₀_exp (hα : 0 < α) (ha : α < 1) :
    exp (α * L₀ α) = (d₀ α + α)/(d₀ α - α) := by
  rw [L₀,mul_div_cancel₀ _ hα.ne',exp_log]
  exact div_pos (add_pos (d₀_pos _) hα) (sub_pos.mpr (d₀_gt hα ha))

theorem ρ₀_pos (α : ℝ) : 0 < ρ₀ α :=
  div_pos (add_pos_of_pos_of_nonneg (d₀_pos _) (sq_nonneg _)) (add_pos one_pos (d₀_pos _))

theorem ρ₀_lt (hα : 0 < α) (ha : α < 1) : ρ₀ α < 1 := by
  rw [ρ₀, div_lt_one (add_pos one_pos (d₀_pos _))]
  nlinarith

theorem ρ₀_sq_eq (α : ℝ) :
    (ρ₀ α)^2 - α^2 = (1-α^2)*((d₀ α)^2-α^2)/(1+d₀ α)^2 := by
  have hp := d₀_pos α
  rw [ρ₀]
  field_simp
  ring

theorem ρ₀_sq (hα : 0 < α) (ha : α < 1) : 0 < (ρ₀ α)^2 - α^2 := by
  rw [ρ₀_sq_eq]
  exact div_pos (mul_pos (by nlinarith) (d₀_sq hα ha))
    (sq_pos_of_pos (add_pos one_pos (d₀_pos α)))

theorem κ₀_pos (α : ℝ) : 0 < κ₀ α :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg (ρ₀_pos _) (sqrt_nonneg _))

theorem κ₀_identity (hα : 0 < α) (ha : α < 1) :
    κ₀ α * (2*ρ₀ α - κ₀ α * α^2) = 1 := by
  have hp := ρ₀_pos α
  rw [κ₀]
  field_simp
  linarith only [sq_sqrt (ρ₀_sq hα ha).le]

theorem Ω_pos (hα : 0 < α) (ha : α < 1) : 0 < Ω α := by
  have ht := d₀_pos α
  have hd := d₀_sq hα ha
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (L₀_pos hα ha))
  unfold Ω
  positivity

end Displacement

end RealPowers
