import EntropyRealPowers.ScalarFour

/-!
# Two scalar obstructions to extending the chain

The displacement bound and the upper bound on the quotient leave
less than twice the geometric mean of the two derivatives between
the starting points. At a common start, three or more copies of the
new cycle would require a logarithmic length larger than the whole
available interval. We square both estimates and work directly with
the products.
-/

noncomputable section

namespace RealPowers.Last

open Real

variable {p L s q r d t U : ℝ}

/-- In the application `d` is the distance between the two starts.
The part of the displacement already covered is at least `2 p L`. -/
theorem too_wide (hp : 0 < p) (hL : 0 < L) (hd : 0 ≤ d)
    (hs : p * L * q = s) (hq : q < 5.48) (hprod : s * q ≤ 6.5)
    (hgap : d + 2*p*L ≤ s) (h₁ : 2*r*L ≤ d) (h₂ : 2*p ≤ r*d) : False := by
  have hm := mul_pos hp hL
  have hs' : 0 ≤ s := by linarith only [hgap,hm,hd]
  have hsq : s^2 ≤ 6.5*(p*L) := by
    have h := mul_le_mul_of_nonneg_right hprod hm.le
    calc
      s^2 = s * q * (p * L) := by rw [← hs]; ring
      _ ≤ _ := h
  have hlead : d^2 ≥ 4*(p*L) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hL.le,mul_le_mul_of_nonneg_right h₁ hd]
  have hh : d ≤ 87/137*s := by
    linarith only [hs,hgap,mul_lt_mul_of_pos_left hq hm]
  have hu := pow_le_pow_left₀ hd hh 2
  linarith only [hu,hsq,hlead,hm]

/-- A simple linear majorant is enough on the common interval. -/
theorem square_length (ht : 1 < t) (hu : log t < 1.28) :
    (t-1)^2 ≤ 1.5 * log t * t := by
  have ht' := zero_lt_one.trans ht
  have h := log_pos ht
  have hc := cosh_quartic h.le (by linarith only [hu])
  have h₃ := pow_le_pow_left₀ h.le hu.le 3
  have h₄ := mul_le_mul_of_nonneg_right h₃ h.le
  have hb : 2*(cosh (log t)-1) ≤ 1.5 * log t := by
    linarith only [hc,h₄,mul_lt_mul_of_pos_right hu h,h]
  rw [cosh_eq,exp_neg,exp_log ht'] at hb
  field_simp at hb
  linarith only [hb]

/-- Monotonicity of `p / (1+p)^2` below one, written after clearing
the two positive denominators. -/
theorem short_length (hp : 0 < p) (hp' : p < 1) (hu : 0 < U)
    (hu' : U < 1.28) (hq : U ≤ 5.48*p) :
    (1+p)^2 * (1.5*U) < 16*p := by
  have hb : 0 < 5.48-p*U := by
    linarith only [hu',mul_lt_mul_of_pos_right hp' hu]
  have hs : U*(1+p)^2*5.48 ≤ p*(5.48+U)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hq) hb.le]
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 5.48 + U)
    (show 5.48+U ≤ 5.48+1.28 by linarith only [hu']) 2
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,hp,hs]

/-- A tail of length at least three contributes `p ≤ L*r^3`. The two
displacements at the new cycle would then force `d^2 ≥ 16*p*t`. -/
theorem no_three (hp : 0 < p) (hp' : p < 1) (ht : 1 < t) (hu : log t < 1.28)
    (hq : log t ≤ 5.48*p) (hL : 0 < L) (hr : 0 < r)
    (hprod : p ≤ L*r^3) (hmin : 2*r*L + 2*t*r^2 ≤ d) (hmax : d ≤ (1+p)*(t-1)) :
    False := by
  have ht' := zero_lt_one.trans ht
  have hd : 0 ≤ 2*r*L + 2*t*r^2 := by positivity
  have hlo : 16*p*t ≤ d^2 := by
    linarith only [pow_le_pow_left₀ hd hmin 2,sq_nonneg (2*r*L-2*t*r^2),
      mul_le_mul_of_nonneg_right hprod ht'.le]
  have hhi : d^2 ≤ (1+p)^2 * (1.5*log t) * t := by
    have h := pow_le_pow_left₀ (hd.trans hmin) hmax 2
    rw [mul_pow] at h
    exact h.trans (by rw [mul_assoc ((1+p)^2)]; exact
      mul_le_mul_of_nonneg_left (square_length ht hu) (sq_nonneg _))
  exact (mul_lt_mul_of_pos_right (short_length hp hp' (log_pos ht) hu hq) ht').not_ge
    (hlo.trans hhi)

end RealPowers.Last
