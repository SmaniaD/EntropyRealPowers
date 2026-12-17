import EntropyRealPowers.OrderKappa
import Mathlib.Tactic.LinearCombination

/-!
# Monotonicity of the rate in the upper range

Write R for the inverse hyperbolic tangent of α. The sign of the
derivative needed in the upper range reduces to
`2R² ≤ sinh² R + R tanh R`. The cubic estimates for sinh and tanh
give this inequality directly. The terms of degree four cancel.
This avoids differentiating the integral representation of the rate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

/-- The quadratic lower bound follows by integrating `x ≤ sinh x`. -/
theorem cosh_quad (hx : 0 ≤ x) : 1+x^2/2 ≤ cosh x := by
  have h := Last.le_of_nonneg_deriv (f := fun u ↦ cosh u - u^2/2)
    (d := fun u ↦ sinh u - u) hx
    (fun u _ ↦ ((hasDerivAt_cosh u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv
      (by norm_num))
    (fun u hu ↦ sub_nonneg.mpr (self_le_sinh_iff.mpr hu.1))
  simpa using (le_sub_iff_add_le.mp (show 1 ≤ cosh x - x^2/2 by simpa using h))

theorem sinh_cubic (hx : 0 ≤ x) : x+x^3/6 ≤ sinh x := by
  have h := Last.le_of_nonneg_deriv (f := fun u ↦ sinh u - (u+u^3/6))
    (d := fun u ↦ cosh u - (1+u^2/2)) hx
    (fun u _ ↦ ((hasDerivAt_sinh u).sub ((hasDerivAt_id' u).add
      ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by norm_num; ring))
    (fun u hu ↦ sub_nonneg.mpr (cosh_quad hu.1))
  simpa using h

theorem tanh_cubic (hx : 0 ≤ x) : x-x^3/3 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x)]
  linarith only [Last.coth_upper_mul hx,
    mul_le_mul_of_nonneg_left (Last.sinh_le_mul_cosh hx) (sq_nonneg x)]

theorem hyperbolic_rate (hx : 0 ≤ x) :
    2*x^2 ≤ sinh x ^ 2 + x * tanh x := by
  have h₁ := pow_le_pow_left₀ (by positivity) (sinh_cubic hx) 2
  have h₂ := mul_le_mul_of_nonneg_left (tanh_cubic hx) hx
  linarith only [h₁,h₂,show 0 ≤ x^6 by positivity]

/-- R in the argument above. -/
def halfLog (α : ℝ) := (log (1+α)-log (1-α))/2

theorem halfLog_pos (hα : 0 < α) (ha : α < 1) : 0 < halfLog α :=
  div_pos (sub_pos.mpr (Real.log_lt_log (sub_pos.mpr ha) (by linarith))) two_pos

theorem halfLog_deriv (hα : 0 < α) (ha : α < 1) :
    HasDerivAt halfLog (1/(1-α^2)) α := by
  have hp : 0 < 1+α := by positivity
  have hm := sub_pos.mpr ha
  have hd : 0 < 1-α^2 := by nlinarith
  have hi := hasDerivAt_id' α
  apply ((((hi.const_add 1).log hp.ne').sub
    ((hi.const_sub 1).log hm.ne')).div_const 2).congr_deriv
  field_simp
  ring

theorem tanh_halfLog (hα : 0 < α) (ha : α < 1) : tanh (halfLog α) = α := by
  let x := halfLog α
  have he : exp x ^ 2 = (1+α)/(1-α) := by
    rw [← exp_natCast_mul, show (↑(2:ℕ):ℝ)*x = log (1+α)-log (1-α) by
      unfold x halfLog; push_cast; ring,exp_sub,exp_log (by positivity),exp_log (sub_pos.mpr ha)]
  have h₁ := (eq_div_iff (sub_pos.mpr ha).ne').mp he
  rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne']
  change sinh x = α * cosh x
  rw [sinh_eq,cosh_eq,exp_neg]
  have hx := exp_pos x
  field_simp
  linarith only [h₁]

/-- This is the inequality `B' ≥ B²` with the denominators removed
and the independent variable changed from w to α. -/
theorem rate_numerator (hα : 0 < α) (ha : α < 1) :
    0 ≤ α^2/(1-α^2) + α*halfLog α - 2*(halfLog α)^2 := by
  have he := tanh_halfLog hα ha
  have h₁ := hyperbolic_rate (halfLog_pos hα ha).le
  rw [he] at h₁
  rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne'] at he
  have h₂ : sinh (halfLog α)^2 = α^2/(1-α^2) := by
    rw [eq_div_iff (by nlinarith : 1-α^2 ≠ 0)]
    have h₃ := congrArg (fun u ↦ u^2) he
    linear_combination h₃ + α^2 * cosh_sq_sub_sinh_sq (halfLog α)
  rw [h₂] at h₁
  linarith only [h₁]

end Displacement

end RealPowers
