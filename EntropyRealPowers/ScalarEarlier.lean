import EntropyRealPowers.LastLandingNumerics

/-!
# Two estimates for a negative suffix of the increasing word

When the starts at the common endpoint differ, the gap alone rules
out a negative suffix. If the starts agree and the partner is below
the endpoint, the gap estimate for two turns supplies the factor
`1 - β/t`. We square only after both sides have been shown positive.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

variable {p L r t β s U b z : ℝ}

/-- The easier alternative does not even require the sharper
bound on the inverse multiplier from two turns. -/
theorem distinct_impossible (hp : 0 < p) (hp' : p ≤ 4/7) (hL : 0 < L)
    (hu : 2 * p ≤ U) (hs : s ≤ 5.48 * p * L)
    (hgap : z ≤ s - (p+L)*U) (hd : 2 * L ≤ z) : False := by
  linarith only [hgap,hd,hs,mul_le_mul_of_nonneg_left hu (add_pos hp hL).le,
    mul_le_mul_of_nonneg_right hp' hL.le,sq_nonneg p,hL]

/-- A chord bound for `1 - exp (-U)` on the full common interval. -/
theorem inverse_chord (hu : 0 < U) (hu' : U ≤ 1.28) :
    0.5625 * U ≤ 1 - exp (-U) := by
  have h₁ : 25/7 < exp 1.28 := by
    apply Numerics.exp_lower 1 <;> norm_num [Numerics.upper,Numerics.series]
  have h₂ : exp (-1.28) ≤ 7/25 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [h₁]
  have hx := Landing.exp_affine (a := -1.28) (b := 0) (c := 1) (d := 0.5625)
    (by norm_num) (by linarith only [h₂]) (by norm_num) (neg_le_neg hu') (neg_nonpos.mpr hu.le)
  linarith only [hx]

/-- The maximizer of `b² (U - b)` occurs at `2 U / 3`. -/
theorem cubic_max (hb : 0 ≤ b) (hu : 0 ≤ U) :
    27 * b ^ 2 * (U - b) ≤ 4 * U ^ 3 := by
  linarith only [mul_nonneg (sq_nonneg (2*U-3*b)) (show 0 ≤ U+3*b by positivity)]

/-- Scalar contradiction in the coincident-start case. The hypothesis
on `z` comes from the endpoint chord for the decreasing inverse. -/
theorem earlier_impossible (hp : 0 < p) (hL : 0 < L) (hr : 0 < r)
    (ht : 1 < t) (ht' : log t ≤ 1.28) (hb : 0 < β) (hb' : 2 * p ≤ log β)
    (hbt : β < t) (hs : s ≤ 5.48 * p * L)
    (hr' : 2 * r ^ 2 ≤ 1 - β/t)
    (hz : (1 - 1/t) * L ≤ r * (1-z)) (hdisp : 1-s + L * log t ≤ z) : False := by
  have htp := zero_lt_one.trans ht
  have hU := log_pos ht
  have hb0 := (mul_pos two_pos hp).trans_le hb'
  have hb1 := log_lt_log hb hbt
  have hc := inverse_chord hU ht'
  rw [exp_neg,exp_log htp,← one_div] at hc
  have h₁ : 0.5625 * log t ≤ 1.74 * log β * r := by
    apply le_of_mul_le_mul_right _ hL
    have hlow : 1-z ≤ 1.74 * log β * L := by
      linarith only [hs,hdisp,mul_le_mul_of_nonneg_right hb' hL.le,
        mul_le_mul_of_nonneg_right hb1.le hL.le]
    linarith only [hz,mul_le_mul_of_nonneg_left hlow hr.le,
      mul_le_mul_of_nonneg_right hc hL.le]
  have h₂ : 2 * r^2 ≤ log t - log β := by
    have he := log_le_sub_one_of_pos (div_pos hb htp)
    rw [log_div hb.ne' htp.ne'] at he
    linarith only [hr',he]
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 0.5625 * log t) h₁ 2
  linarith only [h₃,cubic_max hb0.le hU.le,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (log β)),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (log t)),sq_pos_of_pos hU]

end RealPowers.Last
