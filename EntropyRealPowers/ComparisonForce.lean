import EntropyRealPowers.SpaceGap

/-!
# Excluding a second visit for a large inverse multiplier

The two-turn displacement gives an upper bound on a power if the
landing point is nonnegative. The power estimate of Lemma 13.4 turns
it into the necessary first visit test. A second visit would add a
positive term to this test, contradicting the cut inequality.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p t w Y : ℝ}

theorem force_W (α : ℝ) (hp : P₀ ≤ p) : 3/2 ≤ A₀ α + 2*p := by
  unfold P₀ at hp
  linarith [A₀_lower α]

/-- Nonnegativity at the next signed argument bounds this argument. -/
theorem Displacement.argument_upper
    (h : Displacement α p (σ α*(1-h₀ α)) t w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (hY : Y ≤ 1) :
    nextArgument α p (σ α*(1-h₀ α)) t ≤
      (A₀ α + 2*p + α)/(A₀ α + 2*p - α) := by
  have hW := force_W α hp
  have hl := (div_le_iff₀ h.den).mp (h.shrink.trans hY)
  rw [le_div_iff₀ (by linarith)]
  generalize nextArgument α p (σ α*(1-h₀ α)) t = r at *
  unfold σ at hl
  field_simp at hl
  unfold A₀
  linarith only [hl]

/-- Write the power estimate in terms of the necessary inequality on
the inverse multiplier. -/
private theorem force_algebra (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (ht : 0 < t)
    (hpos : 0 < 1+(σ α*(1-h₀ α))*(1+t))
    (he : let W := A₀ α + 2*p
          nextPoint α p (σ α*(1-h₀ α)) t ≤
            (W^2 + correction α + W)/(W^2 + correction α - W)) :
    firstTest α p + α*(t-1)/(t+1) ≤ 0 := by
  let W := A₀ α + 2*p
  have hw : 3/2 ≤ W := force_W α hp
  have hw' : 0 < W := by linarith
  have hc := correction_nonneg hα hα'.le
  have hd : 0 < W^2 + correction α - W := by nlinarith
  have he' : (p/α)*(1+t)/(1+(σ α*(1-h₀ α))*(1+t)) ≤
      2*W/(W^2+correction α-W) := by
    rw [show 2*W/(W^2+correction α-W) =
      (W^2+correction α+W)/(W^2+correction α-W)-1 by field_simp; ring]
    exact le_sub_iff_add_le'.mpr he
  rw [div_le_div_iff₀ hpos hd] at he'
  unfold σ at he'
  field_simp at he'
  have hid : firstTest α p = p*(W-1)-A₀ α + correction α*p/W := by
    unfold firstTest W
    ring
  rw [hid]
  field_simp
  unfold A₀
  linarith only [he']

/-- The test before specializing the argument to the first or second
visit. The variable `Y` is the displacement measured from one. -/
theorem Displacement.necessary
    (h : Displacement α p (σ α*(1-h₀ α)) t w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (ht : 0 < t) (hY : Y ≤ 1) :
    firstTest α p + α*(t-1)/(t+1) ≤ 0 := by
  have ha := h.argument_upper hα hα' hp hY
  have hN := nextPoint_gt_one hα (P₀_pos.trans_le hp) ht h.pos
  apply force_algebra hα hα' hp ht h.pos
  apply le_trans _ (power_bound hα hα'.le (force_W α hp))
  have hl := Real.rpow_le_rpow (zero_lt_one.trans h.gt).le ha (inv_pos.mpr hα).le
  rw [nextArgument, Real.rpow_rpow_inv (zero_lt_one.trans hN).le hα.ne'] at hl
  exact hl

/-- Formula (13.10), the numerical restriction from the first visit. -/
theorem Displacement.first_exclusion
    (h : Displacement α p (σ α*(1-h₀ α)) 1 w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (hY : Y ≤ 1) :
    firstTest α p ≤ 0 := by
  simpa using h.necessary hα hα' hp zero_lt_one hY

/-- The lower bound on the argument supplied by the first visit, at the
uniform value of the nonlinearity. -/
theorem Displacement.first_growth
    (h : Displacement α p (σ α*(1-h₀ α)) 1 w Y) (hα : 0 < α) :
    (1+2*p/A₀ α)^α ≤ w^α := by
  have hg := h.grow
  rw [nextArgument, nextPoint, tangent_R hα, show R α (h₀ α) = A₀ α from rfl,
    show p/α*(1+1)/(A₀ α/α) = 2*p/A₀ α by field_simp; ring] at hg
  exact hg

/-- There cannot be a second visit at or above the multiplier cut. -/
theorem Displacement.second_exclusion
    (h : Displacement α p (σ α*(1-h₀ α)) t w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p)
    (ht : (1+2*p/A₀ α)^α ≤ t) : 1 < Y := by
  have hp' := P₀_pos.trans_le hp
  have hA := A₀_pos α
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  by_contra! hY
  have he := h.necessary hα hα' hp ht' hY
  have he' := mul_le_mul_of_nonneg_left
    (power_ratio_lower hα hα'.le hA hp' ht) hα.le
  have hq := Q_pos hα hα' hp
  unfold Q at hq
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← sq] at he'
  linarith only [he, he', hq]

end Comparison

end RealPowers
