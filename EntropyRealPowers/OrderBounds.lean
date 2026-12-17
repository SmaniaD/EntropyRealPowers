import EntropyRealPowers.OrderLow
import EntropyRealPowers.OrderHigh

/-!
# The bounds depending on the order

Combining the two estimates on Ω gives a single bound by the
piecewise exponential used throughout the last estimates. We also
record the logarithmic comparison with the exact coefficient κ₀.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

theorem Ω_le (hα : 0 < α) (ha : α < 1) : Ω α ≤ Last.ceiling (α^2) := by
  rcases le_or_gt (α^2) (9/16) with hw | hw
  · exact Ω_low hα ha hw
  · exact Ω_high hα ha hw

theorem κ₀_upper (hα : 0 < α) (ha : α < 1) : κ₀ α ≤ 7/6 :=
  (κ₀_le hα ha).trans (Last.κ_le (sq_nonneg α))

theorem κ₀_log (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    log (0.931*Last.ceiling (α^2)/(Last.ceiling (α^2)-κ₀ α)) ≤ 0.17+0.14*α^2 := by
  have hT := Last.ceiling_pos (α^2)
  have h₁ := Last.ceiling_lower (show α^2 ≤ 1 by linarith)
  have h₂ := Last.κ_le (sq_nonneg α)
  have hd : 0 < Last.ceiling (α^2)-Last.κ (α^2) := by linarith only [h₁,h₂]
  have hle := sub_le_sub_left (κ₀_le hα ha) (Last.ceiling (α^2))
  have hd' := hd.trans_le hle
  apply le_trans _ (Last.ceiling_log (sq_nonneg α) hw)
  exact log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hd hle)

/-- Lemma 16.3. Every constant is a bound for the exact functions
of the inverse order, including at the cut between the two ranges. -/
theorem order_bounds (hα : 0 < α) (ha : α < 1) :
    κ₀ α ≤ 7/6 ∧ 3 < Last.ceiling (α^2) ∧ Last.ceiling (α^2) < 5.48 ∧
    Ω α ≤ Last.ceiling (α^2) ∧
    (α^2 ≤ 9/16 →
      log (0.931*Last.ceiling (α^2)/(Last.ceiling (α^2)-κ₀ α)) ≤ 0.17+0.14*α^2) ∧
    (9/16 < α^2 → κ₀ α = 1 ∧ Last.ceiling (α^2) < 3.74) :=
  ⟨κ₀_upper hα ha, Last.ceiling_lower (by nlinarith), Last.ceiling_upper (sq_nonneg α),
    Ω_le hα ha, κ₀_log hα ha, fun hw ↦ ⟨κ₀_high ha hα hw.le,Last.ceiling_high hw⟩⟩

end Displacement

end RealPowers
