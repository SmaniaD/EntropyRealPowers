import EntropyRealPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The power estimate of Section 13

There is a direct proof of Lemma 13.4 using logarithms. Put `x = 1/W`
and `c = 5(1-α²)/16`. We compare the two inverse hyperbolic tangents
at `αx` and at `x/(1+c x²)`. After clearing the positive denominators,
the sign of the derivative reduces to the sign of a quadratic in `x`.
The argument works for all `W ≥ 3/2`.

We give both the power bound needed in the application and the
hyperbolic formulation of the article.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α x W : ℝ}

/-- Extra room in the power estimate when the exponent is below one. -/
def correction (α : ℝ) := 5 / 16 * (1 - α ^ 2)

theorem correction_nonneg (hα : 0 < α) (hα' : α ≤ 1) : 0 ≤ correction α := by
  unfold correction
  nlinarith

private theorem remainder_pos (α : ℝ) (hx : x ∈ Icc (0 : ℝ) (2/3)) :
    0 < 1/16 + 5/16 * (α^2 - correction α) * x^2 := by
  have hxs : x^2 ≤ 4/9 := by
    have h := pow_le_pow_left₀ hx.1 hx.2 2
    norm_num at h
    exact h
  unfold correction
  nlinarith [sq_nonneg (α*x)]

private def logDifference (α x : ℝ) : ℝ :=
  α * (Real.log (1 + correction α * x^2 + x) - Real.log (1 + correction α * x^2 - x)) -
  (Real.log (1 + α*x) - Real.log (1 - α*x))

private theorem arguments_pos (hα : 0 < α) (hα' : α ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) (2/3)) :
    0 < 1 + correction α * x^2 + x ∧ 0 < 1 + correction α * x^2 - x ∧
    0 < 1 + α*x ∧ 0 < 1 - α*x := by
  have hc := mul_nonneg (correction_nonneg hα hα') (sq_nonneg x)
  have hml := mul_le_of_le_one_left hx.1 hα'
  have hmp := mul_nonneg hα.le hx.1
  obtain ⟨hx, hx'⟩ := hx
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem logDifference_hasDerivAt (hα : 0 < α) (hα' : α ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) (2/3)) :
    HasDerivAt (logDifference α)
      (α * ((2 * correction α * x + 1) / (1 + correction α * x^2 + x) -
        (2 * correction α * x - 1) / (1 + correction α * x^2 - x)) -
        (α / (1 + α*x) - (-α) / (1 - α*x))) x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := arguments_pos hα hα' hx
  have ht := (hasDerivAt_id' x)
  have hd := (((ht.pow 2).const_mul (correction α)).const_add 1)
  have ha := ht.const_mul α
  convert! ((((hd.add ht).log h₁.ne').sub ((hd.sub ht).log h₂.ne')).const_mul α).sub
    (((ha.const_add 1).log h₃.ne').sub ((ha.const_sub 1).log h₄.ne')) using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  ring

private theorem logDifference_increasing (hα : 0 < α) (hα' : α ≤ 1) :
    MonotoneOn (logDifference α) (Icc 0 (2/3)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun _ hx ↦ (logDifference_hasDerivAt hα hα' hx).continuousAt.continuousWithinAt
  · exact fun _ hx ↦
      (logDifference_hasDerivAt hα hα' (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hx' := interior_subset hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := arguments_pos hα hα' hx'
  rw [(logDifference_hasDerivAt hα hα' hx').deriv]
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos h₁ h₂) (mul_pos h₃ h₄))).mp
  rw [zero_mul]
  have hδ : 0 ≤ 1 - α^2 := by nlinarith
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (mul_pos two_pos hα).le hδ)
    (sq_nonneg x)) (remainder_pos α hx').le
  refine hp.trans_eq ?_
  field_simp [h₁.ne', h₂.ne', h₃.ne', h₄.ne']
  rw [mul_comm (correction α)] at h₁ h₂
  field_simp [h₁.ne', h₂.ne']
  unfold correction
  ring

private theorem power_bound_normalized (hα : 0 < α) (hα' : α ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) (2/3)) :
    ((1 + α*x)/(1 - α*x)) ^ α⁻¹ ≤
      (1 + correction α * x^2 + x) / (1 + correction α * x^2 - x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := arguments_pos hα hα' hx
  have h := logDifference_increasing hα hα' ⟨le_rfl, by norm_num⟩ hx hx.1
  have h₀ : logDifference α 0 = 0 := by simp [logDifference]
  rw [h₀, logDifference, sub_nonneg] at h
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos h₃ h₄) _) (div_pos h₁ h₂),
    Real.log_rpow (div_pos h₃ h₄), Real.log_div h₃.ne' h₄.ne',
    Real.log_div h₁.ne' h₂.ne', inv_mul_le_iff₀ hα]
  exact h

/-- The form of the power estimate which we will substitute in the
two-turn displacement bound. -/
theorem power_bound (hα : 0 < α) (hα' : α ≤ 1) (hW : 3/2 ≤ W) :
    ((W + α)/(W - α)) ^ α⁻¹ ≤
      (W^2 + correction α + W) / (W^2 + correction α - W) := by
  have hp : 0 < W := by linarith
  have hx : 1/W ∈ Icc (0 : ℝ) (2/3) := by
    exact ⟨(one_div_pos.mpr hp).le, (div_le_iff₀ hp).mpr (by linarith)⟩
  have he₁ : (W + α)/(W - α) = (1 + α*(1/W))/(1 - α*(1/W)) := by
    rw [show 1 + α*(1/W) = (W+α)/W by field_simp,
        show 1 - α*(1/W) = (W-α)/W by field_simp, div_div_div_cancel_right₀ hp.ne']
  have he₂ : (W^2 + correction α + W) / (W^2 + correction α - W) =
      (1 + correction α * (1/W)^2 + 1/W) / (1 + correction α * (1/W)^2 - 1/W) := by
    rw [show 1 + correction α * (1/W)^2 + 1/W =
      (W^2 + correction α + W) / W^2 by field_simp,
      show 1 + correction α * (1/W)^2 - 1/W =
      (W^2 + correction α - W) / W^2 by field_simp,
      div_div_div_cancel_right₀ (sq_pos_of_pos hp).ne']
  rw [he₁, he₂]
  exact power_bound_normalized hα hα' hx

/-- Lemma 13.4, with the inverse hyperbolic tangent written as a
logarithm and the hyperbolic cotangent as a quotient. -/
theorem coth_bound (hα : 0 < α) (hα' : α < 1) (hW : 3/2 ≤ W) :
    let z := (Real.log ((1 + α/W) / (1 - α/W)) / 2) / α
    W^2 + 5/16 * (1 - α^2) ≤ W * (Real.cosh z / Real.sinh z) := by
  intro z
  have hp : 0 < W := by linarith
  have hdiv : 1 < (W+α)/(W-α) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hexp : Real.exp (2*z) = ((W+α)/(W-α)) ^ α⁻¹ := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hdiv)]
    have he : (1 + α/W)/(1 - α/W) = (W+α)/(W-α) := by
      rw [show 1 + α/W = (W+α)/W by field_simp,
        show 1 - α/W = (W-α)/W by field_simp, div_div_div_cancel_right₀ hp.ne']
    dsimp [z]
    rw [he]
    congr 1
    ring
  have hexp' : 1 < Real.exp (2*z) := by
    rw [hexp]
    exact Real.one_lt_rpow hdiv (inv_pos.mpr hα)
  have hr : Real.cosh z / Real.sinh z = (Real.exp (2*z)+1)/(Real.exp (2*z)-1) := by
    rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
      ← mul_div_mul_right _ _ (Real.exp_pos z).ne', add_mul, sub_mul,
      ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, two_mul]
  have hc := correction_nonneg hα hα'.le
  have h := power_bound hα hα'.le hW
  rw [← hexp, le_div_iff₀ (by nlinarith : 0 < W^2 + correction α - W)] at h
  change W^2 + correction α ≤ _
  rw [hr, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hexp')]
  linarith only [h]

end Comparison

end RealPowers
