import EntropyRealPowers.DisplacementBasic
import EntropyRealPowers.LastCoefficients

/-!
# The coefficient in the order-dependent inequalities

In the lower range the reciprocal of the desired upper bound
is a linear function. Squaring the comparison with the radical
in κ₀ leaves a factored polynomial. In the upper range the
radical itself is a polynomial and the result is exact.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

/-- Rescaled square of the inverse order in the first range. -/
def lowArg (α : ℝ) := 16*α^2/27

theorem lowArg_mem (hw : α^2 ≤ 9/16) : lowArg α ∈ Icc 0 (1/3) := by
  unfold lowArg
  exact ⟨by positivity,by linarith⟩

theorem lowArg_eq (α : ℝ) : α^2 = 27/16*lowArg α := by
  unfold lowArg
  ring

theorem d₀_low (hw : α^2 ≤ 9/16) : d₀ α = 3/4*(1+lowArg α) := by
  rw [d₀,min_eq_right (by linarith)]
  unfold lowArg
  ring

theorem d₀_high (hw : 9/16 ≤ α^2) : d₀ α = 1 := by
  rw [d₀,min_eq_left (by linarith)]

theorem ρ₀_low (hw : α^2 ≤ 9/16) :
    ρ₀ α = (12+39*lowArg α)/(4*(7+3*lowArg α)) := by
  have hp := (lowArg_mem hw).1
  rw [ρ₀, d₀_low hw, lowArg_eq α]
  field_simp
  ring

theorem κ₀_high (ha : α < 1) (hα : 0 < α) (hw : 9/16 ≤ α^2) : κ₀ α = 1 := by
  have he : ρ₀ α = (1+α^2)/2 := by rw [ρ₀,d₀_high hw]; ring
  have hδ : 0 < (1-α^2)/2 := by nlinarith
  rw [κ₀, he, show ((1+α^2)/2)^2 - α^2 = ((1-α^2)/2)^2 by ring,
    Real.sqrt_sq hδ.le]
  ring

/-- Squaring is safe in this direction since the desired upper
bound for the difference is a nonnegative square root. -/
theorem κ₀_low (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    κ₀ α ≤ (7/6)/(1+8*α^2/27) := by
  let u := lowArg α
  let B := (6+3*u)/7
  have hu : 0 ≤ u := (lowArg_mem hw).1
  have hu' : 0 ≤ 1-3*u := by linarith [(lowArg_mem hw).2]
  have hb : 0 < B := by unfold B; positivity
  have hb' : (7/6)/(1+8*α^2/27) = 1/B := by
    rw [lowArg_eq α]
    change (7/6)/(1+8*(27/16*u)/27) = 1/B
    unfold B
    field_simp
    ring
  rw [κ₀, hb']
  apply one_div_le_one_div_of_le hb
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (ρ₀_sq hα ha).le, ρ₀_low hw, lowArg_eq α]
  change (B-(12+39*u)/(4*(7+3*u)))^2 ≤ ((12+39*u)/(4*(7+3*u)))^2 - 27/16*u
  unfold B
  field_simp
  linarith only [show 0 ≤ u*(1-3*u)*(16*u+11)*(7+3*u) by positivity]

theorem κ₀_le (hα : 0 < α) (ha : α < 1) : κ₀ α ≤ Last.κ (α^2) := by
  rw [Last.κ]
  split
  · exact κ₀_low hα ha ‹_›
  · exact (κ₀_high ha hα (le_of_not_ge ‹_›)).le

theorem ceiling_four (_hα : 0 < α) (_ha : α < 1) (hw : α^2 ≤ 1/6) :
    4 ≤ Last.ceiling (α^2) := by
  rw [Last.ceiling, ite_eq_left (by linarith)]
  apply le_trans _ (Real.exp_le_exp.mpr (show 1.5 ≤ 1.696-0.675*α^2 by linarith))
  exact le_of_lt (by apply exp_lower 2 <;> norm_num [upper,series])

end Displacement

end RealPowers
