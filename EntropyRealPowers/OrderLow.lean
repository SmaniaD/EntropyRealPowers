import EntropyRealPowers.OrderLength

/-!
# Bounding Ω in the lower range

We use the improved length estimate before estimating the exponential.
The comparison then needs two polynomials, one of degree six and one
of degree five. We write each as a sum of products of the two distances
to the ends of the interval. All constants in these identities are
rational numbers.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

/-- The factor gained in estimating the first term of Ω. -/
def gain (u : ℝ) := 1 - 0.57*u^2 - 0.25*u^3

theorem gain_bound (hu : u ∈ Icc 0 (1/3)) :
    9/28*(14.395*(1-improvement u+(improvement u)^2/2)-1) ≤ 4.306*gain u := by
  have hl := hu.1
  have hr : 0 ≤ 1-3*u := by linarith [hu.2]
  have he : 34300000*(4.306*gain u-9/28*(14.395*(1-improvement u+(improvement u)^2/2)-1)) =
      15925*(1-3*u)^6 + 286650*u*(1-3*u)^5 + 2605869*u^2*(1-3*u)^4 +
      25514678*u^3*(1-3*u)^3 + 124390441*u^4*(1-3*u)^2 +
      220209752*u^5*(1-3*u) + 69612589*u^6 := by
    unfold gain improvement
    ring
  rw [← sub_nonneg]
  apply (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 34300000)).mp
  rw [he]
  positivity

theorem exp_improvement (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    9/28*(exp (L₀ α)-1) ≤ 4.306*gain (lowArg α) := by
  have h := lowArg_mem hw
  apply le_trans _ (gain_bound h)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sub_le_sub ?_ le_rfl
  apply (exp_le_exp.mpr (L₀_improvement hα ha hw)).trans
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul exp_eight_thirds.le
    (Last.exp_neg_quad (improvement_nonneg h.1)) (exp_pos _).le (by norm_num)

/-- Compare the resulting numerator with the cubic lower estimate
for the exponential. -/
theorem gain_cubic (hu : u ∈ Icc 0 (1/3)) :
    4.306*gain u*(1-u+u^2)+8/7 ≤
      5.45*exp (-(0.675*(27/16*u)))*(1+3*u/7) := by
  let v := 0.675*(27/16*u)
  have hl := hu.1
  have hr : 0 ≤ 1-3*u := by linarith [hu.2]
  have he : 367001600000*(5.45*(1-v+v^2/2-v^3/6)*(1+3*u/7)-
      (4.306*gain u*(1-u+u^2)+8/7)) =
      419430400*(1-3*u)^5 + 165505433600*u*(1-3*u)^4 + 1589933222272*u^2*(1-3*u)^3 +
      5043083089931*u^3*(1-3*u)^2 + 5329573733209*u^4*(1-3*u) +
      620229079592*u^5 := by
    unfold v gain
    ring
  have hv : 0 ≤ v := by unfold v; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Last.exp_neg_cubic hv) (by norm_num : (0:ℝ) ≤ 5.45))
    (by positivity : 0 ≤ 1+3*u/7))
  rw [← sub_nonneg]
  apply (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 367001600000)).mp
  rw [he]
  positivity

theorem Ω_low (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    Ω α ≤ Last.ceiling (α^2) := by
  have hu := lowArg_mem hw
  have hp := hu.1
  rw [Last.ceiling,ite_eq_left hw,sub_eq_add_neg,exp_add]
  have hnum : 5.45 < exp 1.696 := by
    apply exp_lower 2 <;> norm_num [upper,series]
  apply le_trans _ (mul_le_mul_of_nonneg_right hnum.le (exp_pos _).le)
  have he : Ω α =
      (9/28*(exp (L₀ α)-1)*(1-lowArg α+(lowArg α)^2)+8/7)/(1+3*lowArg α/7) := by
    rw [Ω,d₀_low hw,lowArg_eq α]
    field_simp
    ring
  rw [he, lowArg_eq α, div_le_iff₀ (by positivity)]
  apply le_trans _ (gain_cubic hu)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (exp_improvement hα ha hw)
    (low_denom _).le) _

end Displacement

end RealPowers
