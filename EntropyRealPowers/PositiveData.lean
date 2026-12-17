import EntropyRealPowers.PositiveFunctions

/-!
# The two bounds on a positive suffix

The minimum is `x` and the point between the prefix and the suffix is
`v`. We denote the corresponding two values of H by `H₁` and `H₂`, and
the derivative of the suffix in logarithmic coordinates by `q`. Thus
the value for the cycle is `H₂ + q H₁`.

We gather precisely the consequences of a failure of the cycle estimate.
The two strict inequalities at the end use the two bounds for the
prefix from the signed arguments minus one and minus the root of x.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

/-- The comparison quantity in (14.5). The argument L is the
logarithmic distance from the original minimum to the meeting at one. -/
def W (α L H₂ : ℝ) := 4 * H₂ / ((1+α) * (d α L - 1 + (1-α)*H₂))

/-- Hypotheses for the two scalar contradictions. The last two bounds
are obtained from a single strict comparison with the multiplier. -/
structure Failure (α x v H₁ H₂ q : ℝ) : Prop where
  order_pos : 0 < α
  order_lt : α < 1
  x_pos : 0 < x
  mid : x < v
  mid_lt : v < 1
  q_pos : 0 < q
  first : h α v ≤ H₁
  first_linear : (1+α)/2 * (1-v) ≤ H₁
  second : h α x ≤ H₂
  q_le : q ≤ (1-v) / v / 2 * (d α (-log x) - 1 + (1-α)*H₂)
  threshold : H₂ + q*H₁ < max ((1+α)/2) (36*(1+α)/(63+16*α^2))
  far : H₂ + q*H₁ < (1+α)*q*((1-x)/x) *
    (α * v^α / (v^α+1) + (1-α)/2 * (1-H₁))
  near : H₂ + q*H₁ < (1+α)*q*((v-x)/x) *
    (α * v^α / (v^α+x^α) + (1-α)/2 * (1-H₁))

variable {α x v H₁ H₂ q L : ℝ}

/-- The ratio on the right of the estimate for q is a difference of
exponentials in the logarithmic coordinate. -/
theorem exp_log_ratio (hv : 0 < v) : exp (-log v) - 1 = (1-v)/v := by
  rw [exp_neg, exp_log hv, sub_div, one_div, div_self hv.ne']

theorem exp_ratio (hx : 0 < x) (hv : 0 < v) : exp (log v - log x) - 1 = (v-x)/x := by
  rw [exp_sub, exp_log hx, exp_log hv, sub_div, div_self hx.ne']

namespace Failure

variable (a : Failure α x v H₁ H₂ q)
include a

theorem x_lt : x < 1 := a.mid.trans a.mid_lt

theorem v_pos : 0 < v := a.x_pos.trans a.mid

theorem s_pos : 0 < log v - log x := sub_pos.mpr (log_lt_log a.x_pos a.mid)

theorem t_pos : 0 < -log v := neg_pos.mpr (log_neg a.v_pos a.mid_lt)

theorem L_pos : 0 < -log x := neg_pos.mpr (log_neg a.x_pos a.x_lt)

theorem V_pos : 0 < v^α := rpow_pos_of_pos a.v_pos _

theorem V_lt : v^α < 1 := rpow_lt_one a.v_pos.le a.mid_lt a.order_pos

theorem first_pos : 0 < H₁ :=
  (mul_pos (half_pos (add_pos one_pos a.order_pos)) (sub_pos.mpr a.mid_lt)).trans_le
    a.first_linear

theorem second_pos : 0 < H₂ := by
  have hb := a.second
  rw [h_in_length a.order_pos a.order_lt a.x_pos a.x_lt] at hb
  exact (div_pos (add_pos one_pos a.order_pos) (add_pos one_pos (d_pos a.order_pos a.L_pos))).trans_le hb

theorem second_lt : H₂ < H₂ + q*H₁ := lt_add_of_pos_right _ (mul_pos a.q_pos a.first_pos)

theorem denom : 0 < d α (-log x) - 1 + (1-α)*H₂ :=
  pos_of_mul_pos_right (a.q_pos.trans_le a.q_le)
    (half_pos (div_pos (sub_pos.mpr a.mid_lt) a.v_pos)).le

theorem W_pos : 0 < W α (-log x) H₂ :=
  div_pos (mul_pos (by norm_num) a.second_pos)
    (mul_pos (add_pos one_pos a.order_pos) a.denom)

/-- The chord bound on q, multiplied by the positive denominator in
W. We avoid dividing by q in both applications. -/
theorem W_upper :
    W α (-log x) H₂ * ((1+α)/2*q) ≤ H₂ * (exp (-log v)-1) := by
  have h₁ := a.order_pos
  have h₂ := a.denom
  rw [W, div_mul_eq_mul_div, div_le_iff₀ (by positivity), exp_log_ratio a.v_pos]
  linarith only [mul_le_mul_of_nonneg_left a.q_le
    (mul_pos a.second_pos (add_pos one_pos a.order_pos)).le]

/-- If the quantity a_L is at least one, division by the lower bound
for H₂ gives the first comparison function. -/
theorem W_lower_large_d (hd : 1 ≤ d α (-log x)) :
    4 / (d α (-log x)^2 - α^2) ≤ W α (-log x) H₂ := by
  have h₁ := a.order_pos
  have h₂ := a.denom
  have h₃ := d_pos a.order_pos a.L_pos
  have hh := a.second
  rw [h_in_length a.order_pos a.order_lt a.x_pos a.x_lt, div_le_iff₀ (by positivity)] at hh
  rw [W, div_le_div_iff₀ (d_sq_pos a.order_pos a.L_pos) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hd)]

/-- When a_L is less than one, the lower bound for H₂ exceeds the
first term in the threshold. The other term then gives an upper
bound for H₂. -/
theorem W_lower_small_d (hd : d α (-log x) < 1) :
    4 / (1-α^2 + (d α (-log x)-1)*(1+d α (8/3))) ≤ W α (-log x) H₂ := by
  have h₁ := a.order_pos
  have h₂ := a.denom
  have h₃ := d_pos a.order_pos a.L_pos
  have h₄ := d_pos a.order_pos (by norm_num : (0:ℝ) < 8/3)
  have hh := a.second
  rw [h_in_length a.order_pos a.order_lt a.x_pos a.x_lt] at hh
  have hlow : (1+α)/2 < H₂ :=
    (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans_le hh
  have hupper := a.second_lt.trans a.threshold
  rw [lt_max_iff] at hupper
  have hu := (hupper.resolve_left hlow.not_gt).le.trans (threshold_second_le a.order_pos)
  rw [le_div_iff₀ (by positivity)] at hu
  have hpos := mul_pos (add_pos one_pos h₁) h₂
  have hcomp : (1+α) * (d α (-log x) - 1 + (1-α)*H₂) ≤
      H₂*(1-α^2 + (d α (-log x)-1)*(1+d α (8/3))) := by
    linarith only [mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hd.le)]
  have hd' := pos_of_mul_pos_right (hpos.trans_le hcomp) a.second_pos.le
  rw [W, div_le_div_iff₀ hd' hpos]
  linarith only [hcomp]

end Failure

end Positive

end RealPowers
