import EntropyRealPowers.OrderKappa

/-!
# The length in the lower range of orders

We compare the logarithm defining αL₀ with a polynomial of degree
seven in α. The derivative of their difference has a simple sign
on the whole interval. This gives the bound that one would obtain
by integrating the rational expression in Section 16.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real Numerics

variable {α u v x : ℝ}

/-- The improvement on 8/3 in the lower range. -/
def improvement (u : ℝ) := 8/15*u^2 + 32/105*u^3

/-- We work with a difference of logarithms in order to include
the endpoint α = 0. -/
def lengthError (x : ℝ) :=
  x*(8/3-improvement (lowArg x)) -
    (log (3/4+4*x^2/9+x) - log (3/4+4*x^2/9-x))

theorem low_denom (u : ℝ) : 0 < 1-u+u^2 := by nlinarith [sq_nonneg (u-1/2)]

theorem lengthError_deriv (x : ℝ) :
    HasDerivAt lengthError
      (8/15*(lowArg x)^3*(1-lowArg x-4*(lowArg x)^2)/(1-lowArg x+(lowArg x)^2)) x := by
  have hp : 0 < 3/4+4*x^2/9+x := by nlinarith [sq_nonneg (x+9/8)]
  have hm : 0 < 3/4+4*x^2/9-x := by nlinarith [sq_nonneg (x-9/8)]
  have hu := low_denom (lowArg x)
  have hi := hasDerivAt_id' x
  have hd := (((hasDerivAt_pow 2 x).const_mul 4).div_const 9).const_add (3/4)
  have hr := ((hasDerivAt_pow 2 x).const_mul 16).div_const 27
  have hb := ((hr.pow 2).const_mul (8/15)).add ((hr.pow 3).const_mul (32/105))
  apply ((hi.mul (hb.const_sub (8/3))).sub
    (((hd.add hi).log hp.ne').sub ((hd.sub hi).log hm.ne'))).congr_deriv
  norm_num
  field_simp [hu.ne',hp.ne',hm.ne']
  unfold lowArg
  have hp' : 0 < 3*9+x^2*4^2+x*4*9 := by linarith only [hp]
  have hm' : 0 < 3*9+x^2*4^2-x*4*9 := by linarith only [hm]
  field_simp
  ring

theorem lengthError_nonneg (hα : 0 < α) (hw : α^2 ≤ 9/16) : 0 ≤ lengthError α := by
  have he : lengthError 0 = 0 := by simp [lengthError]
  rw [← he]
  apply Last.le_of_nonneg_deriv hα.le (fun x _ ↦ lengthError_deriv x)
  intro x hx
  have hx' : x^2 ≤ 9/16 := (pow_le_pow_left₀ hx.1 hx.2 2).trans hw
  obtain ⟨hu,hu'⟩ := lowArg_mem hx'
  have h₁ : 0 ≤ 1-lowArg x-4*(lowArg x)^2 := by nlinarith
  have hd := low_denom (lowArg x)
  positivity

theorem improvement_nonneg (hu : 0 ≤ u) : 0 ≤ improvement u := by
  unfold improvement
  positivity

theorem L₀_improvement (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    L₀ α ≤ 8/3 - improvement (lowArg α) := by
  have hd := d₀_pos α
  have he := sub_pos.mpr (d₀_gt hα ha)
  rw [L₀,div_le_iff₀' hα,Real.log_div (by positivity) he.ne',
    d₀,min_eq_right (by linarith)]
  exact sub_nonneg.mp (lengthError_nonneg hα hw)

theorem L₀_le (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) : L₀ α ≤ 8/3 :=
  (L₀_improvement hα ha hw).trans (sub_le_self _ (improvement_nonneg (lowArg_mem hw).1))

theorem exp_eight_thirds : exp (8/3) < 14.395 := by
  apply exp_upper 3 <;> norm_num [lower, series]

theorem exp_floor (hα : 0 < α) (ha : α < 1) (hw : α^2 ≤ 9/16) :
    1-Real.exp (-(L₀ α)) ≤ 0.931 := by
  rw [Real.exp_neg, ← one_div, sub_le_comm, le_div_iff₀ (exp_pos _)]
  linarith only [(Real.exp_le_exp.mpr (L₀_le hα ha hw)).trans exp_eight_thirds.le]

end Displacement

end RealPowers
