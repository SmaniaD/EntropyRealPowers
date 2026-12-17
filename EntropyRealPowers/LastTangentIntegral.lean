import EntropyRealPowers.LastSigned
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Estimates for a tangent integral

The smallest displacement relevant to a landing has coefficient `w = α²`.
We write it both as a rational function of the signed argument and as
a function of the logarithmic length. The former gives a chord estimate
in the ordinary coordinate. The latter gives a useful lower bound up to
logarithmic length two.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

variable {α U b : ℝ}

theorem d_lower (hα : 0 < α) (hu : 0 < U) : 2 / U ≤ d α U := by
  have hv : 0 < α * U / 2 := by positivity
  have hs := sinh_pos_iff.mpr hv
  rw [d, div_le_div_iff₀ hu hs]
  linarith only [sinh_le_mul_cosh hv.le]

theorem tangent_den_pos (hα : 0 < α) (hu : 0 < U) (hu' : U < 2) (hb : b ≤ 1) :
    b < d α U := by
  apply lt_of_lt_of_le _ (d_lower hα hu)
  exact hb.trans_lt ((one_lt_div hu).mpr hu')

theorem tangent_mono {c : ℝ} (hb : b ≤ c) (hc : c < d α U) :
    tangent α U b ≤ tangent α U c :=
  div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hc) (sub_le_sub_left hb _)

/-- Lower bound in terms of logarithmic length, before expanding the denominator. -/
theorem tangent_fraction (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) (hu' : U < 2) :
    U / (1 - α ^ 2 * U * (1 - U / 6) / 2) ≤ tangent α U (α ^ 2) := by
  have hsq : α ^ 2 ≤ 1 := by nlinarith
  have hd := sub_pos.mpr (tangent_den_pos hα hu hu' hsq)
  have hp : 0 < 1 - α ^ 2 * U * (1 - U / 6) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hsq hu.le, sq_nonneg (α * U), hu']
  rw [tangent, div_le_div_iff₀ hp hd]
  have ht := mul_le_mul_of_nonneg_right (d_upper hα hu) hu.le
  rw [add_mul, div_mul_cancel₀ _ hu.ne'] at ht
  linarith only [ht]

theorem tangent_extra (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) (hu' : U < 2) :
    U + α ^ 2 * U ^ 2 * (1 - U / 6) / 2 ≤ tangent α U (α ^ 2) := by
  have hsq : α ^ 2 ≤ 1 := by nlinarith
  have hp : 0 < 1 - α ^ 2 * U * (1 - U / 6) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hsq hu.le, sq_nonneg (α * U), hu']
  apply le_trans _ (tangent_fraction hα hα' hu hu')
  rw [le_div_iff₀ hp]
  linarith only [mul_nonneg hu.le (sq_nonneg (α ^ 2 * U * (1 - U / 6) / 2))]

/-- The ordinary expression for `I(exp U)`. -/
theorem tangent_power (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) :
    tangent α U (α ^ 2) =
      (power α U - 1) / (α * (1 + (1 - α) * (power α U - 1) / 2)) := by
  have hp := sub_pos.mpr (power_gt hα hu)
  have hb : 0 < 1 + (1 - α) * (power α U - 1) / 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (sub_nonneg.mpr hα') hp.le)
      (by norm_num))
  have hd : d α U - α ^ 2 = 2 * α * (1 + (1 - α) * (power α U - 1) / 2) /
      (power α U - 1) := by
    rw [d_power hα hu]
    field_simp
    ring
  rw [tangent, hd]
  field_simp

theorem power_rpow (α U : ℝ) : power α U = exp U ^ α := by
  rw [power, mul_comm, Real.exp_mul]

theorem tangent_upper_self (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) :
    tangent α U (α ^ 2) ≤ exp U - 1 := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hp := sub_pos.mpr (power_gt hα hu)
  have hb : 1 ≤ 1 + (1 - α) * (power α U - 1) / 2 :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hα') hp.le) (by norm_num))
  have h₁ := rpow_one_add_le_one_add_mul_self (show -1 ≤ exp U - 1 by linarith)
    hα.le hα'
  rw [add_sub_cancel, ← power_rpow] at h₁
  rw [tangent_power hα hα' hu, div_le_iff₀ (mul_pos hα (zero_lt_one.trans_le hb))]
  linarith only [h₁, mul_le_mul_of_nonneg_left hb (mul_pos hα he).le]

/-- The concavity of the power and the increase of the denominator give
a lower bound by the chord from `1` to `e` in the ordinary coordinate. -/
theorem tangent_chord (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) (hu' : U ≤ 1) :
    (exp U - 1) / (exp 1 - 1) * tangent α 1 (α ^ 2) ≤ tangent α U (α ^ 2) := by
  let t := (exp U - 1) / (exp 1 - 1)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 1 by norm_num))
  have ht : 0 < t := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) he
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one he).mpr
    (by linarith only [Real.exp_le_exp.mpr hu']))
  have h := (Real.concaveOn_rpow hα.le hα').2 (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr (Real.exp_pos 1).le) ht' ht.le (sub_add_cancel _ _)
  have heq : (1 - t) * 1 + t * exp 1 = exp U := by
    have hm : t * (exp 1 - 1) = exp U - 1 := div_mul_cancel₀ _ he.ne'
    linarith only [hm]
  simp only [smul_eq_mul, heq, Real.one_rpow, ← power_rpow] at h
  have h₁ : t * (power α 1 - 1) ≤ power α U - 1 := by linarith only [h]
  have h₂ : power α U ≤ power α 1 :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu' hα.le)
  have h₃ := sub_nonneg.mpr hα'
  have h₄ := sub_pos.mpr (power_gt hα hu)
  have h₅ := sub_pos.mpr (power_gt hα zero_lt_one)
  rw [tangent_power hα hα' hu, tangent_power hα hα' zero_lt_one, ← mul_div_assoc]
  exact div_le_div₀ h₄.le h₁ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left h₂ h₃]) hα.le)

end RealPowers.Last
