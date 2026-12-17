import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic length and the reciprocal hyperbolic tangent

The argument at the partner uses both a lower and an upper bound for
`u / tanh u`. Differentiation twice gives the fourth order lower bound
without any interchange of a sum and a limit. Next we use that bound to
estimate the logarithm of `sinh u / u`, and hence the logarithm of `Q`.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Filter Topology

/-- We often subtract the proposed lower bound, differentiate the
difference and start at the left endpoint. -/
theorem le_of_nonneg_deriv {a b : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hs : ∀ x ∈ Icc a b, 0 ≤ d x) : f a ≤ f b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hs x (interior_subset hx)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- The first bound is also the tangent inequality for `tanh` at zero. -/
theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : sinh u ≤ u * cosh u := by
  have h := le_of_nonneg_deriv (f := fun x => x * cosh x - sinh x)
    (d := fun x => x * sinh x) hu
    (fun x _ => (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub
      (hasDerivAt_sinh x)).congr_deriv (by ring))
    (fun x hx => mul_nonneg hx.1 (sinh_nonneg_iff.mpr hx.1))
  simpa only [sinh_zero, zero_mul, sub_zero, sub_nonneg] using h

theorem tanh_le {u : ℝ} (hu : 0 ≤ u) : tanh u ≤ u := by
  rw [tanh_eq_sinh_div_cosh]
  exact (div_le_iff₀ (cosh_pos u)).mpr (sinh_le_mul_cosh hu)

/-- Multiply by `sinh u` first. The derivative of the difference is a
nonnegative multiple of the difference in the preceding inequality. -/
theorem coth_upper_mul {u : ℝ} (hu : 0 ≤ u) :
    u * cosh u ≤ (1 + u ^ 2 / 3) * sinh u := by
  have h := le_of_nonneg_deriv
    (f := fun x => (1 + x ^ 2 / 3) * sinh x - x * cosh x)
    (d := fun x => x / 3 * (x * cosh x - sinh x)) hu
    (fun x _ => (((((hasDerivAt_pow 2 x).div_const 3).const_add 1).mul
      (hasDerivAt_sinh x)).sub ((hasDerivAt_id' x).mul (hasDerivAt_cosh x))).congr_deriv
        (by norm_num; ring))
    (fun x hx => mul_nonneg (div_nonneg hx.1 (by norm_num))
      (sub_nonneg.mpr (sinh_le_mul_cosh hx.1)))
  simpa only [sinh_zero, zero_mul, mul_zero, sub_zero, sub_nonneg] using h

/-- The derivative needed in the proof of the lower bound has a factor
whose sign follows once more from `sinh u ≤ u * cosh u`. -/
theorem coth_lower_aux {u : ℝ} (hu : 0 ≤ u) :
    u * (1 - u ^ 2 / 15) * cosh u ≤ (1 + 4 * u ^ 2 / 15) * sinh u := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y => (1 + 4 * y ^ 2 / 15) * sinh y - y * (1 - y ^ 2 / 15) * cosh y)
      (x / 15 * (7 * (x * cosh x - sinh x) + x ^ 2 * sinh x)) x := by
    intro x
    have hi := hasDerivAt_id' x
    have hs := hasDerivAt_pow 2 x
    apply (((((hs.const_mul 4).div_const 15).const_add 1).mul (hasDerivAt_sinh x)).sub
      ((hi.mul ((hs.div_const 15).const_sub 1)).mul (hasDerivAt_cosh x))).congr_deriv
    norm_num
    ring
  have h := le_of_nonneg_deriv hu (fun x _ => hd x) (by
    intro x hx
    have h₁ := sub_nonneg.mpr (sinh_le_mul_cosh hx.1)
    have h₂ := hx.1
    positivity)
  simpa only [sinh_zero, mul_zero, zero_mul, sub_zero, sub_nonneg] using h

/-- The fourth order lower bound after clearing the positive denominator. -/
theorem coth_lower_mul {u : ℝ} (hu : 0 ≤ u) :
    (1 + u ^ 2 / 3 - u ^ 4 / 45) * sinh u ≤ u * cosh u := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y => y * cosh y - (1 + y ^ 2 / 3 - y ^ 4 / 45) * sinh y)
      (x / 3 * ((1 + 4 * x ^ 2 / 15) * sinh x - x * (1 - x ^ 2 / 15) * cosh x)) x := by
    intro x
    apply (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub
      (((((hasDerivAt_pow 2 x).div_const 3).const_add 1).sub
        ((hasDerivAt_pow 4 x).div_const 45)).mul (hasDerivAt_sinh x))).congr_deriv
    norm_num
    ring
  have h := le_of_nonneg_deriv hu (fun x _ => hd x)
    (fun x hx => mul_nonneg (div_nonneg hx.1 (by norm_num))
      (sub_nonneg.mpr (coth_lower_aux hx.1)))
  simpa only [sinh_zero, mul_zero, zero_mul, sub_zero, sub_nonneg] using h

/-- Near zero the quotient in the logarithm tends to one. This is the
right derivative of `sinh` at zero. -/
theorem tendsto_sinh_div : Tendsto (fun u : ℝ => sinh u / u) (𝓝[>] 0) (𝓝 1) := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right

/-- We apply the fourth order estimate to the derivative of the difference
and use the right limit at zero. No logarithm of zero is differentiated. -/
theorem log_sinh_div_lower {v : ℝ} (hv : 0 < v) :
    v ^ 2 / 6 - v ^ 4 / 180 ≤ log (sinh v / v) := by
  let f (u : ℝ) := log (sinh u / u) - (u ^ 2 / 6 - u ^ 4 / 180)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun u : ℝ => u ^ 2 / 6 - u ^ 4 / 180) := by
      exact (continuous_id.pow 2 |>.div_const 6).sub (continuous_id.pow 4 |>.div_const 180)
    simpa [f] using (tendsto_sinh_div.log one_ne_zero).sub
      (hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi 0)))
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt f
      ((u * cosh u - (1 + u ^ 2 / 3 - u ^ 4 / 45) * sinh u) / (u * sinh u)) u := by
    intro u hu
    have hs := sinh_pos_iff.mpr hu
    have h := ((hasDerivAt_sinh u).div (hasDerivAt_id' u) hu.ne').log
      (div_pos hs hu).ne'
    apply (h.sub (((hasDerivAt_pow 2 u).div_const 6).sub
      ((hasDerivAt_pow 4 u).div_const 180))).congr_deriv
    norm_num
    field_simp
    ring
  apply sub_nonneg.mp
  change 0 ≤ f v
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hv).filter_mono
    nhdsWithin_le_nhds] with u hu huv
  have hu' : 0 < u := hu
  apply le_of_nonneg_deriv huv.le (fun x hx => hd x (hu'.trans_le hx.1))
  intro x hx
  have hx' := hu'.trans_le hx.1
  exact div_nonneg (sub_nonneg.mpr (coth_lower_mul hx'.le))
    (mul_nonneg hx'.le (sinh_nonneg_iff.mpr hx'.le))

/-- The constant `d` in the tangent denominators. -/
def d (α U : ℝ) : ℝ := α * cosh (α * U / 2) / sinh (α * U / 2)

/-- The correction for splitting the interval into three pieces. -/
def R₀ (U : ℝ) : ℝ := U / (6 * tanh (U / 6))

/-- The normalized tangent denominator. -/
def Q (α U : ℝ) : ℝ := U * (d α U + α) / 2

variable {α U : ℝ}

theorem d_pos (hα : 0 < α) (hU : 0 < U) : 0 < d α U := by
  unfold d
  positivity

theorem Q_pos (hα : 0 < α) (hU : 0 < U) : 0 < Q α U := by
  have h := d_pos hα hU
  unfold Q
  positivity

/-- The upper bound on `d` used when comparing lengths. -/
theorem d_upper (hα : 0 < α) (hU : 0 < U) :
    d α U ≤ 2 / U + α ^ 2 * U / 6 := by
  have hv : 0 < α * U / 2 := by positivity
  have hs := sinh_pos_iff.mpr hv
  unfold d
  apply (div_le_iff₀ hs).mpr
  field_simp
  linarith only [coth_upper_mul hv.le]

theorem Q_upper_poly (hα : 0 < α) (hU : 0 < U) :
    Q α U ≤ 1 + α * U / 2 + α ^ 2 * U ^ 2 / 12 := by
  unfold Q
  have h := mul_le_mul_of_nonneg_left (d_upper hα hU) hU.le
  rw [mul_add, ← mul_div_assoc, mul_comm U 2, mul_div_cancel_right₀ _ hU.ne'] at h
  linarith

theorem R₀_eq (U : ℝ) : R₀ U = (U / 6) * cosh (U / 6) / sinh (U / 6) := by
  rw [R₀, tanh_eq_sinh_div_cosh]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem R₀_one (hU : 0 < U) : 1 ≤ R₀ U := by
  have hu : 0 < U / 6 := by positivity
  rw [R₀_eq]
  exact (one_le_div (sinh_pos_iff.mpr hu)).mpr (sinh_le_mul_cosh hu.le)

/-- The lower bound on `R₀` for the whole range of lengths. -/
theorem R₀_lower (hU : 0 < U) (hU' : U ≤ 1.28) : 1 + 0.009 * U ^ 2 ≤ R₀ U := by
  have hu : 0 < U / 6 := by positivity
  have hb := pow_le_pow_left₀ hU.le hU' 2
  have h : 1 + 0.009 * U ^ 2 ≤ 1 + (U / 6) ^ 2 / 3 - (U / 6) ^ 4 / 45 := by
    linarith only [sq_nonneg U, mul_le_mul_of_nonneg_right hb (sq_nonneg U)]
  rw [R₀_eq]
  exact h.trans ((le_div_iff₀ (sinh_pos_iff.mpr hu)).mpr (coth_lower_mul hu.le))

/-- The quadratic lower bound on the logarithm is useful here since the
quantity to which it is applied is of order `U²`. -/
theorem log_one_add_lower {s : ℝ} (hs : 0 ≤ s) :
    s - s ^ 2 / 2 ≤ log (1 + s) := by
  apply sub_nonneg.mp
  have h := le_of_nonneg_deriv (f := fun x => log (1 + x) - (x - x ^ 2 / 2))
    (d := fun x => x ^ 2 / (1 + x)) hs (by
      intro x hx
      have hx' : 0 < 1 + x := by linarith only [hx.1]
      have hi := hasDerivAt_id' x
      apply (((hi.const_add 1).log hx'.ne').sub
        (hi.sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
      norm_num
      field_simp
      ring) (fun x hx => div_nonneg (sq_nonneg x) (by linarith only [hx.1]))
  simpa using h

theorem log_R₀_lower (hU : 0 < U) (hU' : U ≤ 1.28) :
    0.0089 * U ^ 2 ≤ log (R₀ U) := by
  have hb := pow_le_pow_left₀ hU.le hU' 2
  apply le_trans _ (Real.log_le_log (by positivity) (R₀_lower hU hU'))
  apply le_trans _ (log_one_add_lower (by positivity))
  linarith only [sq_nonneg U, mul_le_mul_of_nonneg_right hb (sq_nonneg U)]

/-- This representation makes the upper bounds on `Q` transparent. -/
theorem Q_eq (hα : 0 < α) (hU : 0 < U) :
    Q α U = exp (α * U / 2) / (sinh (α * U / 2) / (α * U / 2)) := by
  have hv : 0 < α * U / 2 := by positivity
  have hs := sinh_pos_iff.mpr hv
  rw [Q, d, ← cosh_add_sinh]
  field_simp

theorem Q_upper_exp (hα : 0 < α) (hU : 0 < U) : Q α U ≤ exp (α * U / 2) := by
  have hv : 0 < α * U / 2 := by positivity
  rw [Q_eq hα hU]
  exact div_le_self (exp_pos _).le ((one_le_div hv).mpr (self_le_sinh_iff.mpr hv.le))

/-- The logarithmic upper bound on `Q`. Keeping the quartic error before
using `α U / 2 ≤ 0.64` suffices for the coefficient `0.041`. -/
theorem log_Q_upper (hα : 0 < α) (hα' : α ≤ 1) (hU : 0 < U) (hU' : U ≤ 1.28) :
    log (Q α U) ≤ α * U / 2 - 0.041 * α ^ 2 * U ^ 2 := by
  have hv : 0 < α * U / 2 := by positivity
  have hv' : α * U / 2 ≤ 0.64 := by
    linarith only [mul_le_mul_of_nonneg_right hα' hU.le, hU']
  have hb := pow_le_pow_left₀ hv.le hv' 2
  rw [Q_eq hα hU, Real.log_div (exp_pos _).ne' (div_pos (sinh_pos_iff.mpr hv) hv).ne',
    Real.log_exp]
  linarith only [log_sinh_div_lower hv, sq_nonneg (α * U / 2),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (α * U / 2))]

end RealPowers.Last
