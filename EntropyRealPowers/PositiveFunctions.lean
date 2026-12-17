import EntropyRealPowers.PositiveTransfer

/-!
# Scalar functions of a logarithmic length

We use `Last.d α L = α coth(α L / 2)` for the number denoted by
`a_L` in Section 14. In this notation the transferred lower bound is
`(1+α)/(1+a_L)`. We record its relation to the threshold, and the
derivative and monotonicity of `a_L` used in the short interval case.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

variable {α x t L U : ℝ}

theorem exp_neg_lt (ht : 0 < t) : exp (-t) < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos ht)

theorem exp_mul_half (u : ℝ) : exp (u/2) * exp (-(u/2)) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem exp_half_sq (u : ℝ) : exp (u/2) ^ 2 = exp u := by rw [sq, ← exp_add, add_halves]

theorem exp_neg_half_sq (u : ℝ) : exp (-(u/2)) ^ 2 = exp (-u) := by
  rw [sq, ← exp_add, ← neg_add, add_halves]

/-- Both the product of exponential differences and the logarithmic
derivative of the comparison function can be written using sinh. -/
theorem product_exp_eq (u : ℝ) : (exp u - 1) * (1 - exp (-u)) = 4 * sinh (u/2)^2 := by
  have h : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [sinh_eq]
  linarith only [h, exp_mul_half u, exp_half_sq u, exp_neg_half_sq u]

theorem tanh_half (u : ℝ) : tanh (u/2) = (1 - exp (-u)) / (1 + exp (-u)) := by
  rw [tanh_eq, ← mul_div_mul_right _ _ (exp_pos (-(u/2))).ne', sub_mul, add_mul,
    exp_mul_half, ← sq, exp_neg_half_sq]

theorem tanh_diff (u v : ℝ) :
    tanh (u+v) - tanh u = sinh v / (cosh u * cosh (u+v)) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ (cosh_pos _).ne'
    (cosh_pos _).ne', mul_comm (cosh u)]
  congr 1
  rw [sinh_add, cosh_add]
  linear_combination sinh v * cosh_sq_sub_sinh_sq u

theorem tanh_mono : Monotone tanh := by
  intro u v huv
  have h := tanh_diff u (v-u)
  rw [add_sub_cancel] at h
  rw [← sub_nonneg, h]
  exact div_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr huv)) (by positivity)

theorem tanh_nonneg (ht : 0 ≤ t) : 0 ≤ tanh t := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr ht) (cosh_pos _).le

/-- The same estimate will be used once with the reciprocal order,
and once with the proportion of the two logarithmic lengths. -/
theorem exp_sub_scale (hα : 0 ≤ α) (hα' : α ≤ 1) (ht : 0 ≤ t) :
    α * (1 - exp (-t)) ≤ 1 - exp (-(α*t)) := by
  let f := fun u : ℝ ↦ 1 - exp (-(α*u)) - α * (1-exp (-u))
  have hd (u : ℝ) : HasDerivAt f (α * (exp (-(α*u)) - exp (-u))) u := by
    have hi := hasDerivAt_id' u
    apply (((hi.const_mul α).neg.exp.const_sub 1).sub
      ((hi.neg.exp.const_sub 1).const_mul α)).congr_deriv
    simp only [Pi.neg_apply]
    ring
  have h := le_of_nonneg_deriv (f := f) (d := fun u ↦ α*(exp (-(α*u)) - exp (-u))) ht
    (fun u _ ↦ hd u) (fun u hu ↦ mul_nonneg hα (sub_nonneg.mpr
      (exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left hu.1 hα')))))
  simpa [f, sub_nonneg] using h

theorem d_exp (α L : ℝ) :
    d α L = α * (1 + exp (-(α*L))) / (1 - exp (-(α*L))) := by
  rw [d, cosh_eq, sinh_eq, ← mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    ← mul_div_mul_right _ _ (exp_pos (-(α*L/2))).ne',
    mul_assoc, add_mul, sub_mul, exp_mul_half, ← sq, exp_neg_half_sq]

theorem d_lower (hα : 0 < α) (hL : 0 < L) : 2/L ≤ d α L := by
  have hv : 0 < α*L/2 := by positivity
  rw [d, div_le_div_iff₀ hL (sinh_pos_iff.mpr hv)]
  linarith only [sinh_le_mul_cosh hv.le]

theorem d_antitone (hα : 0 < α) (hL : 0 < L) (hLU : L ≤ U) : d α U ≤ d α L := by
  have hU := hL.trans_le hLU
  have he := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hLU hα.le))
  rw [d_exp α L, d_exp α U, div_le_div_iff₀
    (sub_pos.mpr (exp_neg_lt (mul_pos hα hU))) (sub_pos.mpr (exp_neg_lt (mul_pos hα hL)))]
  linarith only [mul_le_mul_of_nonneg_left he hα.le]

theorem d_sq (hα : 0 < α) (hL : 0 < L) :
    d α L ^ 2 - α^2 = α^2 / sinh (α*L/2)^2 := by
  have hs : 0 < sinh (α*L/2) := by positivity
  rw [d, div_pow, mul_pow, cosh_sq]
  field_simp
  ring

theorem d_sq_pos (hα : 0 < α) (hL : 0 < L) : 0 < d α L ^ 2 - α^2 := by
  rw [d_sq hα hL]
  positivity

theorem d_deriv (hα : 0 < α) (hL : 0 < L) :
    HasDerivAt (d α) (-(d α L ^ 2 - α^2)/2) L := by
  have hs : 0 < sinh (α*L/2) := by positivity
  have hd := ((hasDerivAt_id' L).const_mul α).div_const 2
  apply ((hd.cosh.const_mul α).fun_div hd.sinh hs.ne').congr_deriv
  rw [d_sq hα hL]
  field_simp
  linarith only [cosh_sq_sub_sinh_sq (α*L/2)]

theorem root_exp (hx : 0 < x) (α : ℝ) : x^α = exp (-(α * (-log x))) := by
  rw [mul_neg, neg_neg, mul_comm, rpow_def_of_pos hx]

theorem h_in_length (hα : 0 < α) (hα' : α < 1) (hx : 0 < x) (hlt : x < 1) :
    h α x = (1+α) / (1 + d α (-log x)) := by
  have hL := neg_pos.mpr (log_neg hx hlt)
  have h₁ := Real.rpow_le_one hx.le hlt.le hα.le
  have h₂ := denom_pos hα hα' h₁
  have h₃ := sub_pos.mpr (Real.rpow_lt_one hx.le hlt hα)
  have h₄ := d_pos hα hL
  rw [h_eq hα hα' h₁, div_eq_div_iff h₂.ne' (by positivity), d_exp α (-log x), ← root_exp hx]
  field_simp
  ring

/-- At length `8/3` the upper bound on d gives the second term in
 the threshold. -/
theorem threshold_second_le (hα : 0 < α) :
    36*(1+α)/(63+16*α^2) ≤ (1+α)/(1+d α (8/3)) := by
  have hd := d_pos hα (by norm_num : (0:ℝ) < 8/3)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (d_upper hα (by norm_num : (0:ℝ) < 8/3))
    (show 0 ≤ 1+α by positivity)]

end Positive

end RealPowers
