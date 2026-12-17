import EntropyRealPowers.LastData
import EntropyRealPowers.ScalarConcavity

/-!
# The three lengths

The signed inverse gives three tangent inequalities. We express each of
them as a lower bound on the hyperbolic tangent of half a logarithmic
length. Their sum gives the estimate denoted by `Widths`. The two outside
pieces also give bounds used for the short interval argument.
-/

noncomputable section

namespace RealPowers.Last

open Set Real

theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h : tanh = fun y => sinh y / cosh y := funext tanh_eq_sinh_div_cosh
  rw [h]
  apply ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

/-- Concavity on the positive half-line is the only estimate used to add
the three lengths. -/
theorem tanh_concave : ConcaveOn ℝ (Ici 0) tanh := by
  refine concave_of_derivatives (convex_Ici 0)
    (f' := fun x => 1 / cosh x ^ 2)
    (f'' := fun x => -(2 * cosh x * sinh x) / (cosh x ^ 2) ^ 2)
    (fun x _ => hasDerivAt_tanh x) ?_ ?_
  · intro x hx
    apply ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_cosh x).pow 2)
      (pow_ne_zero _ (cosh_pos x).ne')).congr_deriv
    norm_num
  · intro x hx
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hx))

/-- Jensen's inequality with three equal weights, obtained by grouping
the first two terms. -/
theorem tanh_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    tanh x + tanh y + tanh z ≤ 3 * tanh ((x + y + z) / 3) := by
  have h₁ := tanh_concave.2 (mem_Ici.mpr hx) (mem_Ici.mpr hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h₂ := tanh_concave.2 (mem_Ici.mpr (show 0 ≤ 1 / 2 * x + 1 / 2 * y by positivity))
    (mem_Ici.mpr hz) (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (2 : ℝ) / 3 * (1 / 2 * x + 1 / 2 * y) + 1 / 3 * z =
    (x + y + z) / 3 by ring] at h₂
  linarith

theorem tanh_half_log {x : ℝ} (hx : 0 < x) :
    tanh (log x / 2) = (x - 1) / (x + 1) := by
  rw [tanh_eq, Real.exp_neg]
  have he : exp (log x / 2) ^ 2 = x := by
    rw [sq, ← exp_add, add_halves, exp_log hx]
  have h₁ := exp_pos (log x / 2)
  have h₂ : 0 < exp (log x / 2) + (exp (log x / 2))⁻¹ := by positivity
  apply (div_eq_div_iff h₂.ne' (by positivity : x + 1 ≠ 0)).mpr
  field_simp
  linarith only [he]

/-- The first and third tangents have the same orientation. -/
theorem tanh_half_log_lower {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 1 + 2 * b / a ≤ x) :
    b / (a + b) ≤ tanh (log x / 2) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h
  rw [tanh_half_log hx, div_le_div_iff₀ (add_pos ha hb) (by positivity)]
  linarith only [(div_le_iff₀ ha).mp (le_sub_iff_add_le'.mpr h)]

/-- The middle tangent is expressed using the inverse ratio. -/
theorem tanh_half_log_middle {a b x : ℝ} (ha : 2 * b < a) (hb : 0 < b)
    (hx : 0 < x) (h : 1 / x ≤ 1 - 2 * b / a) :
    b / (a - b) ≤ tanh (log x / 2) := by
  have ha' : 0 < a := by linarith
  rw [tanh_half_log hx, div_le_div_iff₀ (by linarith) (by positivity)]
  field_simp at h
  linarith only [h]

/-- The three chord estimates at the endpoints of the signed inverse.
Here `Y = G_C(0)`, `Z = G_C(-1)` and `exp U = t`. -/
structure ThreeTangents (v : Data) (Y Z : ℝ) : Prop where
  Z_pos : 0 < Z
  left : 1 + 2 * v.p / (v.c + v.α) ≤ Y
  middle : Y / Z ≤ 1 - 2 * v.barΛ / (v.cNeg + v.α)
  right : 1 + 2 * v.barΛ / (d v.α v.U - v.cNeg) ≤ exp v.U / Z

variable {v : Data} {Y Z : ℝ}

theorem Bounds.c_add_pos (h : Bounds v) : 0 < v.c + v.α :=
  add_pos_of_nonneg_of_pos ((sq_nonneg _).trans h.c_ge) h.α_pos

namespace ThreeTangents

variable (t : ThreeTangents v Y Z) (h : Bounds v)

include t h

theorem Y_gt : 1 < Y :=
  (lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) h.p_pos)
    h.c_add_pos)).trans_le t.left

theorem Y_pos : 0 < Y := zero_lt_one.trans (t.Y_gt h)

theorem YZ : Y < Z := by
  have hn : 0 < v.cNeg + v.α := by linarith only [h.neg_ge, h.bar_pos, h.α_pos]
  exact (div_lt_one t.Z_pos).mp (t.middle.trans_lt
    (sub_lt_self 1 (div_pos (mul_pos (by norm_num) h.bar_pos) hn)))

theorem Z_lt : Z < exp v.U :=
  (one_lt_div t.Z_pos).mp ((lt_add_of_pos_right _ (div_pos
    (mul_pos (by norm_num) h.bar_pos) (sub_pos.mpr h.neg_lt))).trans_le t.right)

theorem first_length : v.p / v.C ≤ tanh (log Y / 2) := by
  rw [Data.C, add_right_comm v.c v.p v.α]
  exact tanh_half_log_lower h.c_add_pos h.p_pos t.left

theorem middle_length :
    v.barΛ / (v.cNeg + v.α - v.barΛ) ≤ tanh (log (Z / Y) / 2) := by
  have hm : 2 * v.barΛ < v.cNeg + v.α := by linarith only [h.neg_ge, h.α_pos]
  apply tanh_half_log_middle hm h.bar_pos (div_pos t.Z_pos (t.Y_pos h))
  rw [one_div, inv_div]
  exact t.middle

theorem last_length :
    v.barΛ / (d v.α v.U - v.cNeg + v.barΛ) ≤ tanh (log (exp v.U / Z) / 2) :=
  tanh_half_log_lower (sub_pos.mpr h.neg_lt) h.bar_pos t.right

/-- The three logarithmic lengths add to `U` before division by two. -/
theorem sum_tanh :
    v.p / v.C + v.barΛ / (v.cNeg + v.α - v.barΛ)
      + v.barΛ / (d v.α v.U - v.cNeg + v.barΛ) ≤ 3 * tanh (v.U / 6) := by
  have h₁ := Real.log_nonneg (t.Y_gt h).le
  have h₂ := Real.log_nonneg ((one_le_div (t.Y_pos h)).mpr (t.YZ h).le)
  have h₃ := Real.log_nonneg ((one_le_div t.Z_pos).mpr (t.Z_lt h).le)
  have hsum : (log Y / 2 + log (Z / Y) / 2 + log (exp v.U / Z) / 2) / 3 = v.U / 6 := by
    rw [Real.log_div t.Z_pos.ne' (t.Y_pos h).ne',
      Real.log_div (exp_pos _).ne' t.Z_pos.ne', Real.log_exp]
    ring
  apply (add_le_add (add_le_add (t.first_length h) (t.middle_length h))
    (t.last_length h)).trans
  rw [← hsum]
  exact tanh_three (div_nonneg h₁ (by norm_num)) (div_nonneg h₂ (by norm_num))
    (div_nonneg h₃ (by norm_num))

theorem log_first : 2 * v.p / (v.U * v.C) * v.U ≤ log Y := by
  have h₁ := (t.first_length h).trans (tanh_le (div_nonneg
    (Real.log_nonneg (t.Y_gt h).le) (by norm_num)))
  rw [div_mul_eq_mul_div, mul_comm _ v.U, mul_div_mul_left _ _ h.U_pos.ne']
  rw [mul_div_assoc]
  linarith only [h₁]

end ThreeTangents

namespace Bounds

variable (h : Bounds v)

include h

/-- The two denominators are complementary parts of `d + α`. -/
theorem denom_middle : (d v.α v.U + v.α) * v.h = v.cNeg + v.α - v.barΛ :=
  mul_div_cancel₀ _ (add_pos (d_pos h.α_pos h.U_pos) h.α_pos).ne'

theorem denom_last :
    (d v.α v.U + v.α) * (1 - v.h) = d v.α v.U - v.cNeg + v.barΛ := by
  linarith only [h.denom_middle]

theorem denom_last_pos : 0 < d v.α v.U - v.cNeg + v.barΛ :=
  add_pos (sub_pos.mpr h.neg_lt) h.bar_pos

theorem Q_eq_last :
    Q v.α v.U * (1 - v.h) = v.U * (d v.α v.U - v.cNeg + v.barΛ) / 2 := by
  rw [← h.denom_last, Q]
  ring

/-- The tangent integral identity in the second part of the three lengths lemma. -/
theorem tangent_eq :
    tangent v.α v.U v.a₁ = v.U / (Q v.α v.U * (1 - v.h) - v.ν * v.barΛ * v.U / 2) := by
  have he : Q v.α v.U * (1 - v.h) - v.ν * v.barΛ * v.U / 2 =
      v.U * (d v.α v.U - v.a₁) / 2 := by
    rw [h.Q_eq_last, Data.a₁]
    ring
  rw [he, tangent]
  have hU := h.U_pos
  have hA := sub_pos.mpr h.a_lt
  field_simp

/-- The logarithmic length of the last piece in the three intervals. -/
theorem third_ratio :
    v.barΛ * v.U / (Q v.α v.U * (1 - v.h)) =
      2 * (v.barΛ / (d v.α v.U - v.cNeg + v.barΛ)) := by
  rw [h.Q_eq_last]
  have hU := h.U_pos
  have hA := h.denom_last_pos
  field_simp

theorem sum_ratios :
    2 * v.p / (v.U * v.C) + v.barΛ / (Q v.α v.U * v.h * (1 - v.h)) =
      (2 / v.U) * (v.p / v.C + v.barΛ / (v.cNeg + v.α - v.barΛ)
        + v.barΛ / (d v.α v.U - v.cNeg + v.barΛ)) := by
  rw [← h.denom_middle, ← h.denom_last, Q]
  have hU := h.U_pos
  have hC := h.C_pos
  have hd := add_pos (d_pos h.α_pos h.U_pos) h.α_pos
  have h₁ := h.h_pos
  have h₂ := h.h_sub_pos
  field_simp
  ring

end Bounds

namespace ThreeTangents

variable (t : ThreeTangents v Y Z) (h : Bounds v)

include t h

/-- **The three lengths** (Lemma 20.2), first inequality. -/
theorem widths : v.Widths := by
  unfold Data.Widths
  rw [h.sum_ratios]
  apply (mul_le_mul_of_nonneg_left (t.sum_tanh h) (div_nonneg (by norm_num) h.U_pos.le)).trans
  rw [R₀]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  exact le_of_eq (by ring)

theorem log_last :
    v.barΛ * v.U / (Q v.α v.U * (1 - v.h)) ≤ log (exp v.U / Z) := by
  have h₁ := Real.log_nonneg ((one_le_div t.Z_pos).mpr (t.Z_lt h).le)
  rw [h.third_ratio]
  linarith only [(t.last_length h).trans (tanh_le (div_nonneg h₁ (by norm_num)))]

theorem log_last_simple : v.barΛ * v.U ≤ log (exp v.U / Z) := by
  have h₁ : v.α ^ 2 ≤ v.cNeg := by
    apply h.a_ge.trans
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h.ν_le) h.bar_pos.le)
  have h₂ : v.α ^ 2 * v.U / 6 ≤ v.α ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_left h.U_le (sq_nonneg v.α), sq_nonneg v.α]
  have h₃ : d v.α v.U - v.cNeg + v.barΛ ≤ 2 / v.U := by
    linarith only [h₁, h₂, h.neg_ge, d_upper h.α_pos h.U_pos]
  have h₄ : Q v.α v.U * (1 - v.h) ≤ 1 := by
    rw [h.Q_eq_last]
    linarith only [(le_div_iff₀ h.U_pos).mp h₃]
  apply le_trans _ (t.log_last h)
  rw [le_div_iff₀ (mul_pos h.Q_pos h.h_sub_pos)]
  exact mul_le_of_le_one_right (mul_pos h.bar_pos h.U_pos).le h₄

end ThreeTangents

/-- Multiplying the two length contributions recovers the product
of the two inverse derivatives. Each of the factors `1 / 4` comes
from the inequality between a product and the square of a sum. -/
theorem width_product (h : Bounds v) (hw : v.Widths) :
    v.m ≤ v.L * v.C * v.U * Q v.α v.U / (32 * R₀ v.U ^ 2) := by
  let A := 2 * v.p / (v.U * v.C)
  let B := v.barΛ / (Q v.α v.U * v.h * (1 - v.h))
  have hL := h.L_pos
  have hC := h.C_pos
  have hU := h.U_pos
  have hQ := h.Q_pos
  have hR := h.R_pos
  have hp := h.p_pos
  have hb := h.bar_pos
  have hh := h.h_pos
  have hh' := h.h_sub_pos
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hAB : A * B ≤ (1 / R₀ v.U) ^ 2 / 4 := by
    linarith only [sq_nonneg (A - B),
      pow_le_pow_left₀ (add_pos hA hB).le (show A + B ≤ 1 / R₀ v.U from hw) 2]
  have hh₂ : v.h * (1 - v.h) ≤ 1 / 4 := by linarith only [sq_nonneg (v.h - 1 / 2)]
  calc
    v.m = A * B * (v.h * (1 - v.h)) * (v.L * v.C * v.U * Q v.α v.U / 2) := by
      unfold A B Data.m Data.Λ
      field_simp
    _ ≤ ((1 / R₀ v.U) ^ 2 / 4) * (1 / 4) * (v.L * v.C * v.U * Q v.α v.U / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hAB hh₂ (mul_pos hh hh').le
        (by positivity)) (by positivity)
    _ = _ := by ring

/-- Addition of the two displacement inequalities. Here `z` is the
value of the increasing branch at the meeting and `y` is that of the
decreasing branch. -/
theorem areas (h : Bounds v) {y z : ℝ}
    (he : v.E ≤ 1 - y) (hf : v.m * v.F ≤ z - (1 - v.s)) (hz : z ≤ y) : v.Areas := by
  apply (mul_le_mul_iff_right₀ h.m_pos).mp
  rw [mul_add, mul_div_cancel₀ _ h.m_pos.ne']
  change v.m * v.F + v.E ≤ v.s
  linarith only [he, hf, hz]

/-- The lower bound on the position of the increasing branch. -/
theorem z_lower (h : Bounds v) {z : ℝ} (hf : v.m * v.F ≤ z - (1 - v.s)) :
    1 - v.s + 2 * v.m ≤ z := by
  linarith only [hf, mul_le_mul_of_nonneg_left h.F_two h.m_pos.le]

end RealPowers.Last
