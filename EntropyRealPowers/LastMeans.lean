import EntropyRealPowers.LastData

/-!
# Weighted logarithmic inequalities for removing the inverse derivatives

There are three maximizations. The first two are the elementary
maximization of `x^a (1-x)^b` on the unit interval. In the last one the
distance to the maximizing point matters. We retain a quadratic term by
differentiating the logarithm after adding that quadratic term.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

/-- Apply the tangent inequality to `x * S / (a * M)`, where `S` is
the sum of the weights and `M` is the sum of the quantities being
compared. After addition the linear terms on the right cancel. -/
theorem log_tangent {a x S M : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hS : 0 < S) (hM : 0 < M) :
    a * M * (log x + log S - log a - log M) ≤ x * S - a * M := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx hS) (mul_pos ha hM))
  rw [Real.log_div (mul_pos hx hS).ne' (mul_pos ha hM).ne',
    Real.log_mul hx.ne' hS.ne', Real.log_mul ha.ne' hM.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h (mul_pos ha hM).le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ (mul_pos ha hM).ne', mul_one] at h'
  linarith only [h']

/-- The three positive summands of `Q / p` will be used with weights
`a, b, c` whose sum `S` is allowed to differ from one. -/
theorem mean_three {a b c x y z M S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hM : x + y + z = M) (hS : a + b + c = S) :
    S * log S + a * (log x - log a) + b * (log y - log b) + c * (log z - log c)
      ≤ S * log M := by
  subst M S
  have hS := add_pos (add_pos ha hb) hc
  have hM := add_pos (add_pos hx hy) hz
  apply (mul_le_mul_iff_right₀ hM).mp
  linarith only [log_tangent ha hx hS hM, log_tangent hb hy hS hM, log_tangent hc hz hS hM]

/-- The logarithm of the maximum of `x^a y^b` under the constraint `x+y=1`. -/
theorem mean_two {a b x y S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) (hS : a + b = S) :
    a * log x + b * log y ≤ a * log a + b * log b - S * log S := by
  subst S
  have h₁ := log_tangent ha hx (add_pos ha hb) zero_lt_one
  have h₂ := log_tangent hb hy (add_pos ha hb) zero_lt_one
  rw [Real.log_one] at h₁ h₂
  linarith only [h₁, h₂, congrArg (fun z => z * (a + b)) hxy]

/-- This removes `h` from the two lower bounds on `p Q`. -/
theorem remove_h {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx' : x < 1) :
    (1 + r) * log (1 + r) - r * log r ≤ -r * log x - log (1 - x) := by
  have hm := mean_two hr zero_lt_one hx (sub_pos.mpr hx') (by ring)
    (show r + 1 = 1 + r by ring)
  rw [Real.log_one] at hm
  linarith only [hm]

/-- Use the complementary quantities `(J-1)/J` and `1/J` to remove `J`. -/
theorem remove_J {r b η J : ℝ} (hb : 0 < b) (hr : b < r) (hη : 0 ≤ η) (hJ : 1 < J) :
    (r + η) * log (r + η) - (b + η) * log (b + η) - (r - b) * log (r - b)
      ≤ (r + η) * log J - (r - b) * log (J - 1) := by
  have hj := zero_lt_one.trans hJ
  have hsub := sub_pos.mpr hJ
  have hm := mean_two (sub_pos.mpr hr) (add_pos_of_pos_of_nonneg hb hη)
    (div_pos hsub hj) (div_pos zero_lt_one hj)
    (by rw [← add_div, sub_add_cancel, div_self hj.ne']) (show r - b + (b + η) = r + η by ring)
  rw [Real.log_div hsub.ne' hj.ne', Real.log_div one_ne_zero hj.ne', Real.log_one] at hm
  linarith only [hm]

/-- A quadratic improvement of the maximum in the two-variable case.
The derivative of the corrected logarithm has the sign of `p - x`
because the remaining factor in its numerator is a square. -/
theorem log_proportion {p t : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1) :
    p * log t + (1 - p) * log (1 - t) + 2 * (t - p) ^ 2 ≤
      p * log p + (1 - p) * log (1 - p) := by
  let f (u : ℝ) := p * log u + (1 - p) * log (1 - u) + 2 * (u - p) ^ 2
  let d (u : ℝ) := (p - u) * (1 - 2 * u) ^ 2 / (u * (1 - u))
  have hd : ∀ u : ℝ, 0 < u → u < 1 → HasDerivAt f (d u) u := by
    intro u hu hu'
    have hi := hasDerivAt_id' u
    have hv := sub_pos.mpr hu'
    apply ((((hi.log hu.ne').const_mul p).add
      (((hi.const_sub 1).log hv.ne').const_mul (1 - p))).add
      (((hi.sub_const p).pow 2).const_mul 2)).congr_deriv
    dsimp only [d]
    norm_num
    field_simp
    ring
  have h : f t ≤ f p := by
    rcases le_total t p with h | h
    · apply le_of_nonneg_deriv h (fun u hu => hd u (ht.trans_le hu.1) (hu.2.trans_lt hp'))
      intro u hu
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _))
        (mul_nonneg (ht.le.trans hu.1) (sub_nonneg.mpr (hu.2.trans hp'.le)))
    · apply neg_le_neg_iff.mp
      apply le_of_nonneg_deriv h
        (fun u hu => (hd u (hp.trans_le hu.1) (hu.2.trans_lt ht')).neg)
      intro u hu
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.1) (sq_nonneg _))
        (mul_nonneg (hp.le.trans hu.1) (sub_nonneg.mpr (hu.2.trans ht'.le))))
  simpa [f] using h

/-- Rescale the proportions so that the coefficients are `1-r` and `c`.
Their sum is `1+e`. -/
theorem log_proportion_weighted {q : Weights} (hq : Admissible q) {X : ℝ}
    (hx : 0 < X) (hx' : X < 1) :
    (1 - q.r) * log X + q.c * log (1 - X) + 2 * (1 + q.e) * (X - q.X₀) ^ 2 ≤
      (1 - q.r) * log (1 - q.r) + q.c * log q.c - (1 + q.e) * log (1 + q.e) := by
  have hp : (1 + q.e) * q.X₀ = 1 - q.r := mul_div_cancel₀ _ hq.one_add_e.ne'
  have hp' : (1 + q.e) * (1 - q.X₀) = q.c := by
    rw [mul_sub, mul_one, hp, Weights.e]
    ring
  have hlog : log q.X₀ = log (1 - q.r) - log (1 + q.e) :=
    Real.log_div hq.one_sub_r.ne' hq.one_add_e.ne'
  have hlog' : log (1 - q.X₀) = log q.c - log (1 + q.e) := by
    rw [show 1 - q.X₀ = q.c / (1 + q.e) from
      (eq_div_iff hq.one_add_e.ne').mpr (by rw [mul_comm, hp'])]
    exact Real.log_div hq.c_pos.ne' hq.one_add_e.ne'
  have h := mul_le_mul_of_nonneg_left (log_proportion hq.X₀_pos hq.X₀_lt hx hx')
    hq.one_add_e.le
  simp only [mul_add, ← mul_assoc, hp, hp', hlog, hlog'] at h
  unfold Weights.e at *
  linarith only [h]

/-- The logarithmic form of the displacement estimate. Positivity of
`E` makes `X < 1`, which is needed before taking the last logarithm. -/
theorem remove_areas {v : Data} (h : Bounds v) (ha : v.Areas) {q : Weights}
    (hq : Admissible q) :
    (1 - q.r) * log v.F + q.c * log v.E + 2 * (1 + q.e) * (v.X - q.X₀) ^ 2 ≤
      (1 + q.e) * log v.τ + q.c * log v.m + (1 - q.r) * log (1 - q.r)
        + q.c * log q.c - (1 + q.e) * log (1 + q.e) := by
  have he : v.E ≤ v.m * v.τ * (1 - v.X) := by
    rw [mul_sub, mul_one, Data.X, mul_assoc, mul_div_cancel₀ _ h.τ_pos.ne']
    have hm := mul_le_mul_of_nonneg_left (show v.F + v.E / v.m ≤ v.τ from ha) h.m_pos.le
    rw [mul_add, mul_div_cancel₀ _ h.m_pos.ne'] at hm
    linarith only [hm]
  have hz := Real.log_le_log h.E_pos he
  rw [Real.log_mul (mul_pos h.m_pos h.τ_pos).ne' (sub_pos.mpr (h.X_lt ha)).ne',
    Real.log_mul h.m_pos.ne' h.τ_pos.ne'] at hz
  have hx := log_proportion_weighted hq h.X_pos (h.X_lt ha)
  have hl : log v.X = log v.F - log v.τ := Real.log_div h.F_pos.ne' h.τ_pos.ne'
  rw [hl] at hx
  have hm := mul_le_mul_of_nonneg_left hz hq.c_pos.le
  unfold Weights.e at hx ⊢
  linarith only [hx, hm]

end RealPowers.Last
