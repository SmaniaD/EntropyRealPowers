import EntropyRealPowers.PositiveChord
import EntropyRealPowers.PositiveLong
import EntropyRealPowers.PositiveGrowth

/-!
# Positive last part

The long interval estimate leaves only the case in which the sum of
the two logarithmic lengths is below `8/3`. In this range the chord at
minus the root of the original minimum gives a sharper inequality. We
show that it is incompatible with the comparison at fixed proportions.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

variable {α x v H₁ H₂ q : ℝ}

/-- The quotient of the two roots gives the exponential of the first
logarithmic length. -/
theorem near_identity (α : ℝ) (hx : 0 < x) (hv : 0 < v) :
    2 * (α*v^α/(v^α+x^α)) + (1-α) = 1 + α*tanh (α*(log v-log x)/2) := by
  have he : exp (-(α*(log v-log x))) = x^α/v^α := by
    rw [show -(α*(log v-log x)) = log x*α-log v*α by ring, exp_sub,
      rpow_def_of_pos hx, rpow_def_of_pos hv]
  have h₁ := rpow_pos_of_pos hx α
  have h₂ := rpow_pos_of_pos hv α
  rw [tanh_half, he]
  field_simp
  ring

namespace Failure

variable (a : Failure α x v H₁ H₂ q)
include a

/-- Use the lower bound on H₁ twice. Its contribution to the chord
reduces the last factor on the right of the comparison. -/
theorem near_bound :
    H₂ + q*H₁ < ((1+α)/2*q) * (exp (log v-log x) - 1) * factor α (log v-log x) (-log v) := by
  have hα := a.order_pos
  have hq := a.q_pos
  have hs := a.x_pos
  have hz := sub_pos.mpr a.mid
  have hfac : α * v^α / (v^α+x^α) + (1-α)/2 * (1-H₁) ≤
      factor α (log v-log x) (-log v)/2 := by
    rw [factor, neg_neg, exp_log a.v_pos]
    linarith only [near_identity α a.x_pos a.v_pos,
      mul_le_mul_of_nonneg_left a.first_linear (sub_nonneg.mpr a.order_lt.le)]
  rw [exp_ratio a.x_pos a.v_pos]
  refine a.near.trans_le ?_
  apply (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (1+α)*q*((v-x)/x))).trans_eq
  ring

/-- The part of H₁ already present in the cycle contributes at least
the square of the second length. -/
theorem short_strict :
    W α (-log x) H₂ + (-log v)^2 < rhs α (log v-log x) (-log v) := by
  have ht := sub_pos.mpr (one_lt_exp_iff.mpr a.t_pos)
  have hq := mul_pos (half_pos (add_pos one_pos a.order_pos)) a.q_pos
  have h₁ := product_exp_lower a.t_pos.le
  rw [neg_neg, exp_log a.v_pos] at h₁
  have hsq : (-log v)^2 * ((1+α)/2*q) ≤ q*H₁ * (exp (-log v)-1) := by
    have h₂ := mul_le_mul_of_nonneg_right a.first_linear (mul_pos a.q_pos ht).le
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ hq.le]
  apply lt_of_mul_lt_mul_right _ hq.le
  rw [rhs]
  linarith only [hsq, a.W_upper, mul_lt_mul_of_pos_right a.near_bound ht]

/-- The two lengths sum to `-log x`. The scalar estimate, the two
possible lower bounds for W and the long interval exclusion now apply
to the very same pair of lengths. -/
theorem impossible : False := by
  have he : log v-log x + -log v = -log x := by ring
  have hbound := short_comparison a.order_pos a.order_lt a.s_pos a.t_pos
    (he.trans_le a.length_lt.le) (B := W α (-log x) H₂)
  rw [he] at hbound
  exact a.short_strict.not_ge (hbound a.W_lower_large_d a.W_lower_small_d)

end Failure

end Positive

namespace Model

/-- Proposition 14.4, the cycle estimate when the last part of the
first meeting is positive. -/
theorem positiveLastPart : PositiveLastPart := by
  intro D W A C j x h hp
  by_contra hbad
  exact (h.positive_failure hp hbad).impossible

end Model

end RealPowers
