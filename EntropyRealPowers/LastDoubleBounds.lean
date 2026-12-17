import EntropyRealPowers.ScalarDouble

/-!
# The two necessary inequalities for a double turn

The first estimate uses the tangent from one to the opposite sign,
followed by the chord up to the partner. The second uses the tangent
from the meeting back to one. The full derivative factor `scale w J`
is kept in this second estimate.
-/

noncomputable section

namespace RealPowers.Last.Double

open Real Set

variable {α U r J w p τ L t z Z c q : ℝ}

/-- Lower bound on the ordinary hyperbolic cotangent on this interval. -/
theorem coth_short (hu : 0 < U) (hu' : U ≤ 4/3) :
    2 / U + 5 * U / 32 ≤ d 1 U := by
  have hs := sinh_pos_iff.mpr (half_pos hu)
  rw [d,one_mul,one_mul,le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (half_pos hu)
  have ht := coth_lower_mul (half_pos hu).le
  have h₁ : (U / 2) * (2 / U + 5 * U / 32) ≤
      1 + (U / 2) ^ 2 / 3 - (U / 2) ^ 4 / 45 := by
    rw [mul_add,show U / 2 * (2 / U) = 1 by field_simp]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hu' 2) (sq_nonneg U),
      sq_nonneg U]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ hs.le).trans ht

theorem length_factor (hα : 0 < α) (hα' : α < 1) (hu : 0 < U) (hu' : U ≤ 4/3)
    (hJ : 0 < J) (hJ' : J ≤ 4/3) (he : J = tangent α U (α ^ 2)) :
    2 * J / (exp U - 1) ≥ 2 - J + 7/9*α^2*J + 3/32*J^2 := by
  have hjd : (d α U - α^2) * J = 2 := by
    have hd : d α U - α^2 ≠ 0 := by
      intro hz
      rw [tangent,hz,div_zero] at he
      exact hJ.ne' he
    rw [he,tangent,mul_div_cancel₀ _ hd]
  have h₁ : 2 + 7/9*α^2*J ≤ (2/U) * J := by
    linarith only [hjd, mul_le_mul_of_nonneg_right (d_upper hα hu) hJ.le,
      mul_le_mul_of_nonneg_right hu' (mul_nonneg (sq_nonneg α) hJ.le)]
  have h₂ : 3*J/5 ≤ U := by
    have hl := mul_le_mul_of_nonneg_right (d_lower hα hu) hJ.le
    have hd : (2/U) * J ≤ 2 + J := by
      linarith only [hl,hjd,mul_le_mul_of_nonneg_right
        (pow_lt_one₀ hα.le hα' (by decide : 2 ≠ 0)).le hJ.le]
    rw [div_mul_eq_mul_div,div_le_iff₀ hu] at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hJ' hu.le]
  have h₃ : d 1 U = 1 + 2 / (exp U - 1) := by
    rw [d_power one_pos hu,power,one_mul,one_mul]
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr hu)
    field_simp
    ring
  have hh := coth_short hu hu'
  rw [h₃] at hh
  rw [ge_iff_le,mul_comm 2 J,mul_div_assoc]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hJ.le,
    mul_le_mul_of_nonneg_right hh hJ.le]

/-- First displacement, expressed in terms of the multiplier of
the negative cycle. Here `c = 1 - δ H_C(1)`. -/
theorem one_over_p (ht : 1 < t) (hp : 0 < p) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hH : 1 - w - 1/18 ≤ (1-c) / p)
    (h₁ : (t-1)*r^2 ≤ t-Z) (h₂ : 2*p ≤ (Z-1)*c) :
    2/(t-1) + (1-r^2)*(1-w-1/18) ≤ (1-r^2)/p := by
  have hr₂ := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0))
  have h₃ : 2 / (t-1) ≤ (1-r^2)*c / p := by
    rw [div_le_div_iff₀ (sub_pos.mpr ht) hp]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hc.le]
  have h₄ := mul_le_mul_of_nonneg_left hH hr₂.le
  have he : (1-r^2)*c / p + (1-r^2)*((1-c)/p) = (1-r^2)/p := by ring
  exact (add_le_add h₃ h₄).trans_eq he

theorem lower_bound (hα : 0 < α) (hα' : α < 1) (ht : 1 < t) (ht' : log t ≤ 1.28)
    (hJ : 0 < J) (hJ' : J ≤ 1.28) (he : J = tangent α (log t) (α ^ 2))
    (hp : 0 < p) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hH : 1 - α^2 - 1/18 ≤ (1-c) / p)
    (h₁ : (t-1)*r^2 ≤ t-Z) (h₂ : 2*p ≤ (Z-1)*c) :
    lower (α^2) r J ≤ (1-r^2) * J / p := by
  have h₃ := length_factor hα hα' (log_pos ht) (by linarith only [ht']) hJ
    (by linarith only [hJ']) he
  rw [exp_log (zero_lt_one.trans ht)] at h₃
  have h₄ := one_over_p ht hp hr hr' hc hH h₁ h₂
  unfold lower
  have he' := mul_le_mul_of_nonneg_right h₄ hJ.le
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at he'
  linarith only [h₃,he']

theorem scale_lower (hw : 0 ≤ w) (hJ : 0 < J) (hJ' : J ≤ 1.28) :
    1 + 2*w*J/3 ≤ scale w J := by
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hJ' (mul_nonneg hw hJ.le),
    mul_nonneg hw hJ.le,sq_nonneg (w*J)]

/-- After multiplication by the weight the denominator of the
reverse tangent is at most the scaled derivative factor. -/
theorem weighted_denominator {d₀ : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (hJ : 0 < J) (hJ' : J ≤ 1.28) (he : (d₀ - w)*J = 2)
    (hc : c ≤ 1 - (1-w) * min r (1/2) / (1 + min r (1/2))) :
    (d₀+c) * J * weight r J ≤ 2 * scale w J := by
  let a := min r (1/2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_right _ _
  have hb : w + c ≤ 1/(1+a) + 4*w/3 := by
    change c ≤ 1 - (1-w) * a / (1+a) at hc
    have h₁ : w + (1 - (1-w)*a/(1+a)) ≤ 1/(1+a) + 4*w/3 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ha' hw]
    linarith only [h₁,hc]
  have hD : 1 ≤ scale w J :=
    (le_add_of_nonneg_right (by positivity)).trans (scale_lower hw hJ hJ')
  change (d₀+c)*J * (1/(1 + J/(2*(1+a)))) ≤ _
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have h₁ : (d₀+c)*J ≤ 2 + J/(1+a) + 4*w*J/3 := by
    have hh := mul_le_mul_of_nonneg_right hb hJ.le
    rw [add_mul,add_mul,div_mul_eq_mul_div,one_mul] at hh
    linarith only [he,hh]
  have h₂ : J/(1+a) ≤ 2*scale w J * (J/(2*(1+a))) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ J*(1+a) by positivity)]
  rw [mul_add,mul_one]
  linarith only [h₁,h₂,scale_lower hw hJ hJ']

/-- The factor `r` refers to one turn. All further turns can only
decrease the absolute multiplier. Here `q = t |g_C'(t)|`. -/
theorem needed {d₀ : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (hJ : 0 < J) (hJ' : J ≤ 1.28) (he : (d₀-w)*J = 2)
    (hc : c ≤ 1 - (1-w) * min r (1/2) / (1 + min r (1/2)))
    (hL : 0 < L) (hz : z < 1) (hg : L * scale w J ≤ q*r)
    (hd : 2*q ≤ (1-z)*(d₀+c)) (ha : 1 - τ*p*L + L*J ≤ z) :
    J * (r + weight r J) ≤ τ*p*r := by
  have hk := weight_pos hr hJ
  have hs := scale_lower hw hJ hJ'
  have hs' : 0 < scale w J := (by positivity : 0 < 1 + 2*w*J/3).trans_le hs
  have h₁ := weighted_denominator hw hr hJ hJ' he hc
  have h₂ : L * J * weight r J ≤ r * (1-z) := by
    apply le_of_mul_le_mul_right _ hs'
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos (sub_pos.mpr hz) hr).le,
      mul_le_mul_of_nonneg_right hg (mul_pos hJ hk).le,
      mul_le_mul_of_nonneg_right hd (mul_pos (mul_pos hJ hk) hr).le]
  apply le_of_mul_le_mul_right _ hL
  linarith only [h₂,mul_le_mul_of_nonneg_right ha hr.le]

end RealPowers.Last.Double
