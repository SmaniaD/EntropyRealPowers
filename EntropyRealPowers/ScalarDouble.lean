import EntropyRealPowers.LastIntegral

/-!
# Numerical part of the exclusion of two turns

In the two-turn alternative we know the inverse multiplier `r` of
the smaller word and the tangent displacement `J`. We prove that the
two bounds on `J / p` are incompatible. The proof splits at `r² = 2/9`.
All polynomial checks use exact rational arithmetic.
-/

noncomputable section

namespace RealPowers.Last.Double

open Real Set

variable {r J w p τ L t z : ℝ}

/-- The factor retained from the displacement at the meeting. -/
def weight (r J : ℝ) := 1 / (1 + J / (2 * (1 + min r (1/2))))

/-- The quadratic bound obtained from the opposite chord. -/
def lower (w r J : ℝ) :=
  2 - (1/18 + 17/18 * r^2 + w * (2/9-r^2)) * J + 3/32 * J^2

theorem weight_pos (hr : 0 < r) (hJ : 0 < J) : 0 < weight r J := by
  unfold weight
  positivity

theorem weight_ge {a b : ℝ} (hr : 0 < r) (hJ : 0 < J) (hJ' : J ≤ 1.28)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ min r (1/2))
    (he : a * 1.28 ≤ (1-a) * (2 * (1+b))) : a ≤ weight r J := by
  unfold weight
  rw [le_div_iff₀ (by positivity),mul_add,mul_one,← mul_div_assoc,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hJ' ha).trans
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hb _) two_pos.le) (sub_nonneg.mpr ha'))

theorem small_lower (hJ : 0 < J) (hw : w ≤ 1) (hr : r ^ 2 ≤ 2/9) :
    1.79 < lower w r J := by
  have hc : 1/18 + 17/18*r^2 + w*(2/9-r^2) ≤ 5/18 := by
    linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr),sq_nonneg r]
  unfold lower
  linarith only [mul_le_mul_of_nonneg_right hc hJ.le,sq_nonneg (J - 40/27)]

/-- A tangent to the cubic at `1/3` or `0.475` proves the required
bound in each of the two ranges. -/
theorem small_factor (hr : 0 < r) (hJ : 0 < J) (hJ' : J ≤ 1.28) :
    3.09 * r * (1-r^2) ≤ r + weight r J := by
  rcases le_or_gt r (1/3) with hs|hs
  · have hk : 0.6 ≤ weight r J :=
      weight_ge hr hJ hJ' (b := 0) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    linarith only [hs,hk,mul_nonneg (sq_nonneg (r-1/3)) (show 0 ≤ r + 2/3 by positivity)]
  · have hk : 2/3 ≤ weight r J :=
      weight_ge hr hJ hJ' (b := 1/3) (by norm_num) (by norm_num)
        (le_min hs.le (by norm_num)) (by norm_num)
    linarith only [hr,hk,mul_nonneg (sq_nonneg (r-0.475)) (show 0 ≤ r + 0.95 by positivity)]

theorem large_lower (hJ : 0 < J) (hJ' : J ≤ 1.28) (hw : 0 ≤ w) (hr : 2/9 ≤ r ^ 2) :
    2.08 - 1.21 * r ^ 2 ≤ lower w r J := by
  have h₁ : 0.24 ≤ 1/18 + 17/18*r^2 := by linarith only [hr]
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hr)
  unfold lower
  linarith only [mul_nonpos_of_nonpos_of_nonneg h₂ hJ.le,
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hJ'),sq_nonneg (J-1.28),sq_nonneg r]

theorem large_factor (hr : 0 < r) (hJ : 0 < J) (hJ' : J ≤ 1.28) (hs : 2/9 ≤ r^2) :
    0.69 ≤ weight r J := by
  have hr' : 0.47 ≤ r := by
    by_contra! hlt
    linarith only [hs,pow_le_pow_left₀ hr.le hlt.le 2]
  exact weight_ge hr hJ hJ' (b := 0.47) (by norm_num) (by norm_num)
    (le_min hr' (by norm_num)) (by norm_num)

/-- Expanding around the approximate minimum leaves a square and
a nonnegative cubic. This is the last check in the large range. -/
theorem large_polynomial (hr : 0 < r) :
    5.48 * r * (1-r^2) < (2.08 - 1.21*r^2) * (r + 0.69) := by
  linarith only [mul_nonneg (sq_nonneg (r-0.58)) hr.le,sq_nonneg (r-0.59),
    sq_nonneg (r-0.58)]

theorem incompatible (hr : 0 < r) (hr' : r < 1) (hJ : 0 < J) (hJ' : J ≤ 1.28)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    5.48 * r * (1-r^2) < lower w r J * (r + weight r J) := by
  have hr2 := pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0)
  rcases le_or_gt (r^2) (2/9) with hs|hs
  · have ht := mul_lt_mul_of_pos_right (small_lower hJ hw' hs) (add_pos hr (weight_pos hr hJ))
    linarith only [ht,small_factor hr hJ hJ',mul_pos hr (sub_pos.mpr hr2)]
  · exact (large_polynomial hr).trans_le
      (mul_le_mul (large_lower hJ hJ' hw hs.le)
        (add_le_add_right (large_factor hr hJ hJ' hs.le) _) (by positivity)
        (by linarith only [large_lower hJ hJ' hw hs.le,hr2]))

/-- The two bounds on the common displacement cannot hold together. -/
theorem impossible (hr : 0 < r) (hr' : r < 1) (hJ : 0 < J) (hJ' : J ≤ 1.28)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hp : 0 < p) (hτ : τ ≤ 5.48)
    (h₁ : J * (r + weight r J) ≤ τ * p * r)
    (h₂ : lower w r J ≤ (1-r^2) * J / p) : False := by
  have h₃ := (le_div_iff₀ hp).mp h₂
  have h₄ := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0))
  linarith only [mul_lt_mul_of_pos_right (incompatible hr hr' hJ hJ' hw hw') hp,
    mul_le_mul_of_nonneg_right h₃ (add_pos hr (weight_pos hr hJ)).le,
    mul_le_mul_of_nonneg_right h₁ h₄.le,
    mul_le_mul_of_nonneg_right hτ (mul_pos (mul_pos hp hr) h₄).le]

end RealPowers.Last.Double
