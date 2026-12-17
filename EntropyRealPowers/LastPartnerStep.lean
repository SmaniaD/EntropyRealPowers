import EntropyRealPowers.LastBefore

/-!
# Removing the location of the junction above the partner

Assume the meeting takes place above the partner. We use the distance
from the partner to the junction of the prefix and the complete turns
to estimate the tangent integral. Two successive upper bounds on its
denominator give the three-term inequality of `LastBefore`.
-/

noncomputable section

namespace RealPowers.Last.Before

open Real Set

/-- The parameters for a meeting above the partner. Here `z` is the value
of the whole branch at the meeting and `y` is its value at the junction
of the prefix with the turns when the terminal point is one. -/
structure Values where
  α : ℝ
  U : ℝ
  p : ℝ
  L : ℝ
  τ : ℝ
  β : ℝ
  y : ℝ
  z : ℝ
  a : ℝ

namespace Values

variable (v : Values)

/-- Distance from the endpoint to `e t`. -/
def E : ℝ := M' v.U - v.z

/-- Ratio of the derivative at one to the remaining distance. -/
def R : ℝ := v.L / v.E

/-- Logarithmic distance between the partner and the junction. -/
def H : ℝ := log (v.y / v.β)

/-- The variable denoted by `z` in the three-term inequality. -/
def ratio : ℝ := v.U / v.p

/-- The coefficient of the derivative before removing the endpoint. -/
def slope : ℝ := 1 + (1 - exp (-v.U)) / v.U

/-- The coefficient after replacing the endpoint by the displacement bound. -/
def adjusted : ℝ := v.slope - v.U * ((5.48 - v.ratio) * (v.ratio - 2) / v.ratio ^ 2)

/-- Denominator before removal of the endpoint. -/
def room : ℝ := v.E * (1 - 2 / v.ratio) - v.slope * v.L

end Values

/-- The bounds on the two branches prior to removal of the junction. -/
structure Separation (v : Values) : Prop where
  α_pos : 0 < v.α
  U_pos : 0 < v.U
  U_le : v.U ≤ 1.28
  p_pos : 0 < v.p
  L_pos : 0 < v.L
  E_pos : 0 < v.E
  τ_le : v.τ ≤ 5.48
  β_pos : 0 < v.β
  β_ge : 2 * v.p ≤ log v.β
  y_gt : v.β < v.y
  junction : (1 - exp (-v.U)) * v.R ≤ log (exp v.U / v.y)
  a_lt : v.a < d v.α v.U
  a_ge : v.α ^ 2 * v.U / 6 + 2 * v.R / v.H ≤ v.a
  area : v.p * v.U + v.L * tangent v.α v.U v.a ≤ v.τ * v.p * v.L
  position : 1 - v.τ * v.p * v.L + v.L * v.U ≤ v.z
  start : v.L < 1 → 1 - v.τ * v.p * v.L < v.L - v.L * log v.L

namespace Separation

variable {v : Values} (h : Separation v)

include h

theorem H_pos : 0 < v.H := Real.log_pos ((one_lt_div h.β_pos).mpr h.y_gt)

theorem R_pos : 0 < v.R := div_pos h.L_pos h.E_pos

theorem ratio_pos : 0 < v.ratio := div_pos h.U_pos h.p_pos

theorem H_upper : v.H ≤ v.U - 2 * v.p - (1 - exp (-v.U)) * v.R := by
  have hy := h.β_pos.trans h.y_gt
  have h₁ := h.junction
  rw [Real.log_div (exp_pos _).ne' hy.ne', Real.log_exp] at h₁
  rw [Values.H, Real.log_div hy.ne' h.β_pos.ne']
  linarith only [h.β_ge, h₁]

theorem p_lt : 2 * v.p < v.U := by
  have h₁ := (exp_lt_one_iff.mpr (neg_neg_of_pos h.U_pos)).le
  linarith only [h.H_upper, h.H_pos, mul_nonneg (sub_nonneg.mpr h₁) h.R_pos.le]

theorem ratio_gt : 2 < v.ratio := (lt_div_iff₀ h.p_pos).mpr h.p_lt

/-- This estimate gives both positivity of the new denominator and
the quantitative lower bound on the tangent integral. -/
theorem gap_estimate :
    (d v.α v.U - v.a) * (v.U * v.H) ≤ 2 * (v.H - v.U * v.R) := by
  have h₁ : d v.α v.U - v.a ≤ 2 / v.U - 2 * v.R / v.H :=
    by linarith only [h.a_ge, d_upper h.α_pos h.U_pos]
  apply (mul_le_mul_of_nonneg_right h₁ (mul_pos h.U_pos h.H_pos).le).trans
  have hU := h.U_pos
  have hH := h.H_pos
  exact le_of_eq (by field_simp)

theorem gap_pos : 0 < v.H - v.U * v.R := by
  have h₁ := mul_pos (sub_pos.mpr h.a_lt) (mul_pos h.U_pos h.H_pos)
  linarith only [h₁, h.gap_estimate]

theorem tangent_bound :
    v.U + v.U ^ 2 * v.R / (v.H - v.U * v.R) ≤ tangent v.α v.U v.a := by
  have h₁ := h.gap_pos
  have h₂ := sub_pos.mpr h.a_lt
  rw [tangent]
  field_simp
  linarith only [h.gap_estimate]

/-- Multiplying the upper bound on the denominator by `E` removes the
ratio `R = L / E`. -/
theorem gap_upper : (v.H - v.U * v.R) * v.E ≤ v.U * v.room := by
  have h₁ := mul_le_mul_of_nonneg_right h.H_upper h.E_pos.le
  have h₂ : v.E * v.R = v.L := mul_div_cancel₀ _ h.E_pos.ne'
  have h₃ : v.U * (2 / v.ratio) = 2 * v.p := by
    have hU := h.U_pos
    have hp := h.p_pos
    unfold Values.ratio
    field_simp
  have h₄ : v.U * v.slope = v.U + (1 - exp (-v.U)) := by
    rw [Values.slope, mul_add, mul_one, mul_div_cancel₀ _ h.U_pos.ne']
  unfold Values.room
  linarith only [h₁, congrArg (fun x => x * (v.U + (1 - exp (-v.U)))) h₂,
    congrArg (fun x => x * v.E) h₃, congrArg (fun x => x * v.L) h₄]

theorem room_pos : 0 < v.room := pos_of_mul_pos_right
  ((mul_pos h.gap_pos h.E_pos).trans_le h.gap_upper) h.U_pos.le

theorem first_three : v.U / v.L + v.ratio + v.ratio * v.L / v.room ≤ 5.48 := by
  have hU := h.U_pos
  have hp := h.p_pos
  have hL := h.L_pos
  have he : v.E * v.R = v.L := mul_div_cancel₀ _ h.E_pos.ne'
  have hs : v.U * v.L / v.room ≤ v.U ^ 2 * v.R / (v.H - v.U * v.R) := by
    rw [div_le_div_iff₀ h.room_pos h.gap_pos]
    linarith only [mul_le_mul_of_nonneg_left h.gap_upper (mul_pos hU h.R_pos).le,
      congrArg (fun x => x * v.U * (v.H - v.U * v.R)) he]
  have ht : v.U + v.U * v.L / v.room ≤ tangent v.α v.U v.a := by
    linarith only [hs, h.tangent_bound]
  have h₁ : (v.U / v.L + v.ratio + v.ratio * v.L / v.room) * (v.p * v.L) =
      v.p * v.U + v.L * (v.U + v.U * v.L / v.room) := by
    have hr := h.room_pos
    unfold Values.ratio
    field_simp
    ring
  apply le_trans _ h.τ_le
  apply (mul_le_mul_iff_left₀ (mul_pos hp hL)).mp
  linarith only [h₁, h.area, mul_le_mul_of_nonneg_left ht hL.le]

end Separation

/-- The maximum needed when replacing the position of the prefix.
After clearing the denominator a square controls the quadratic. -/
theorem ratio_correction {x : ℝ} (hx : 0 < x) :
    (5.48 - x) * (x - 2) / x ^ 2 ≤ 0.277 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (2 * 1.277 * x - 7.48)]

namespace Separation

variable {v : Values} (h : Separation v)

include h

theorem adjusted_ge : depth v.U ≤ v.adjusted := by
  unfold depth Values.adjusted Values.slope
  linarith only [mul_le_mul_of_nonneg_left (ratio_correction h.ratio_pos) h.U_pos.le]

theorem replace_endpoint :
    v.E ≤ M' v.U - 1 + v.L * v.U * (5.48 / v.ratio - 1) := by
  have he : v.U * (5.48 / v.ratio) = 5.48 * v.p := by
    have hU := h.U_pos
    have hp := h.p_pos
    unfold Values.ratio
    field_simp
  unfold Values.E
  linarith only [h.position, congrArg (fun x => v.L * x) he,
    mul_le_mul_of_nonneg_right h.τ_le (mul_pos h.p_pos h.L_pos).le]

theorem denominator_ge : v.room ≤ denominator v.U v.ratio v.L v.adjusted := by
  have hr := h.ratio_pos
  have ht := sub_pos.mpr ((div_lt_one hr).mpr h.ratio_gt)
  have he : (5.48 / v.ratio - 1) * (1 - 2 / v.ratio) =
      (5.48 - v.ratio) * (v.ratio - 2) / v.ratio ^ 2 := by
    field_simp
  unfold Values.room denominator Values.adjusted
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right h.replace_endpoint ht.le]

theorem three : Three v.U v.ratio v.L v.adjusted := by
  apply le_trans _ h.first_three
  exact add_le_add_right (div_le_div_of_nonneg_left (mul_pos h.ratio_pos h.L_pos).le
    h.room_pos h.denominator_ge) _

/-- The assumption that the meeting takes place strictly above the
partner leads to a contradiction with the starting position. -/
theorem impossible : False :=
  exclude_three h.U_pos h.U_le h.ratio_gt h.L_pos h.p_pos h.p_lt h.τ_le
    (h.room_pos.trans_le h.denominator_ge) h.three h.adjusted_ge h.start

end Separation

end RealPowers.Last.Before
