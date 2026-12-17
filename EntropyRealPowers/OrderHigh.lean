import EntropyRealPowers.OrderRate

/-!
# Bounding Ω in the upper range

The nonconstant part of Ω is a sum of half the square of α and the
reciprocal of the quantity called M₀ in Section 16. We show that the
latter decreases fast enough. Its negative derivative with respect to
α² is the product estimated here. It is enough to estimate the product
at α = 3/4 because it increases with α.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

/-- The reciprocal of M₀ in the upper range. -/
def highTerm (α : ℝ) := exp (2*halfLog α / α) * (1-α^2)/2

/-- B in the calculation of the derivative, written as a function of α. -/
def highRate (α : ℝ) := (halfLog α - α)/α^3

theorem highTerm_pos (hα : 0 < α) (ha : α < 1) : 0 < highTerm α :=
  div_pos (mul_pos (exp_pos _) (by nlinarith)) two_pos

theorem highTerm_deriv (hα : 0 < α) (ha : α < 1) :
    HasDerivAt highTerm (-(2*α)*highRate α*highTerm α) α := by
  have hδ : 0 < 1-α^2 := by nlinarith
  have hd := ((halfLog_deriv hα ha).const_mul 2).div (hasDerivAt_id' α) hα.ne'
  apply ((hd.exp.mul ((hasDerivAt_pow 2 α).const_sub 1)).div_const 2).congr_deriv
  norm_num [highTerm, highRate]
  field_simp
  ring

theorem highRate_deriv (hα : 0 < α) (ha : α < 1) :
    HasDerivAt highRate ((α^3/(1-α^2)-3*(halfLog α-α))/α^4) α := by
  have hδ : 0 < 1-α^2 := by nlinarith
  apply (((halfLog_deriv hα ha).sub (hasDerivAt_id' α)).div
    (hasDerivAt_pow 3 α) (by positivity)).congr_deriv
  norm_num
  field_simp
  ring

theorem highProduct_deriv (hα : 0 < α) (ha : α < 1) :
    HasDerivAt (fun t ↦ highRate t * highTerm t)
      ((α^2/(1-α^2)+α*halfLog α - 2*(halfLog α)^2)*highTerm α / α^5) α := by
  have hδ : 0 < 1-α^2 := by nlinarith
  apply ((highRate_deriv hα ha).mul (highTerm_deriv hα ha)).congr_deriv
  unfold highRate
  field_simp
  ring

theorem highProduct_mono (hα : 3/4 ≤ α) (ha : α < 1) :
    highRate (3/4)*highTerm (3/4) ≤ highRate α*highTerm α := by
  apply Last.le_of_nonneg_deriv hα
    (fun t ht ↦ highProduct_deriv (by linarith [ht.1]) (ht.2.trans_lt ha))
  intro t ht
  have ht' : 0 < t := by linarith [ht.1]
  have ht'' := ht.2.trans_lt ha
  exact div_nonneg (mul_nonneg (rate_numerator ht' ht'') (highTerm_pos ht' ht'').le)
    (by positivity)

/-- At the point of transition the exponential is a cube root.
Cubing makes the two endpoint tests exact rational comparisons. -/
theorem highTerm_cube : highTerm (3/4)^3 = (7/32)^3 * (7:ℝ)^4 := by
  have hlog : halfLog (3/4) = log 7/2 := by
    rw [halfLog, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have he : exp (2*halfLog (3/4)/(3/4))^3 = (7:ℝ)^4 := by
    rw [← Real.exp_natCast_mul, hlog, show (↑(3:ℕ):ℝ)*(2*(log 7/2)/(3/4)) =
        ↑(4:ℕ)*log 7 by push_cast; ring, Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  rw [highTerm,div_pow,mul_pow,he]
  norm_num

theorem highTerm_mem : highTerm (3/4) ∈ Icc (1/0.342) 2.94175 := by
  have hp := highTerm_pos (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  constructor
  · by_contra! h
    have h' := pow_lt_pow_left₀ h hp.le (by norm_num : (3:ℕ) ≠ 0)
    rw [highTerm_cube] at h'
    norm_num at h'
  · by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
    rw [highTerm_cube] at h'
    norm_num at h'

theorem highRate_lower : 0.528 ≤ highRate (3/4) := by
  have hlog : (1.9455:ℝ) < log 7 := by
    apply log_lower 2 <;> norm_num [lower,series]
  rw [highRate,halfLog,← Real.log_div (by norm_num) (by norm_num),
    show ((1:ℝ)+3/4)/(1-3/4) = 7 by norm_num,le_div_iff₀ (by norm_num)]
  linarith

theorem highProduct_lower (hα : 3/4 ≤ α) (ha : α < 1) :
    0.528*(1/0.342) ≤ highRate α*highTerm α :=
  (mul_le_mul highRate_lower highTerm_mem.1 (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.528).trans highRate_lower)).trans (highProduct_mono hα ha)

/-- With the lower bound on the derivative product, compare first
with a linear function of the square. A tangent estimate for the
exponential will then give the desired upper bound. -/
theorem high_linear (hα : 3/4 ≤ α) (ha : α < 1) :
    1+highTerm α-(1-α^2)/2 ≤ 3.723*(1-0.28*(α^2-9/16)) := by
  let c : ℝ := 0.528*(1/0.342)
  have h := Last.le_of_nonneg_deriv (f := fun t ↦ -(highTerm t)-c*t^2)
    (d := fun t ↦ 2*t*(highRate t*highTerm t-c)) hα (by
      intro t ht
      have hd := highTerm_deriv (show 0 < t by linarith [ht.1]) (ht.2.trans_lt ha)
      apply (hd.neg.sub ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv
      norm_num
      ring) (by
      intro t ht
      apply mul_nonneg (by linarith [ht.1])
      exact sub_nonneg.mpr (highProduct_lower ht.1 (ht.2.trans_lt ha)))
  unfold c at h
  have he : 9/16 ≤ α^2 := by nlinarith
  linarith only [h,he,highTerm_mem.2]

theorem Ω_high (hα : 0 < α) (ha : α < 1) (hw : 9/16 < α^2) :
    Ω α ≤ Last.ceiling (α^2) := by
  have h₀ : 3/4 ≤ α := by nlinarith
  have hd := d₀_high hw.le
  have he : L₀ α = 2*halfLog α/α := by
    rw [L₀,hd,Real.log_div (by positivity) (sub_pos.mpr ha).ne',halfLog]
    ring
  have hΩ : Ω α = 1+highTerm α-(1-α^2)/2 := by
    rw [Ω,hd,he,highTerm]
    ring
  have hnum : 3.723 < exp (1.475-0.28*(9/16)) := by
    apply exp_lower 1 <;> norm_num [upper,series]
  rw [hΩ,Last.ceiling,ite_eq_right hw.not_ge]
  apply (high_linear h₀ ha).trans
  let z := -(0.28*(α^2-9/16))
  have h₁ : 1-0.28*(α^2-9/16) ≤ exp z := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp z
  apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3.723)).trans
  apply (mul_le_mul_of_nonneg_right hnum.le (exp_pos z).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  unfold z
  ring

end Displacement

end RealPowers
