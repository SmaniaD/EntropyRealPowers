import EntropyRealPowers.Schwarzian
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A stationary point calculation for logarithmic expansion

Let `R = F / F'`. We need to exclude an interior minimum of
`x - |R(x)|` for an iterate F with negative Schwarzian derivative.
Choose `ε = ±1` so that `ε R(x) = |R(x)|`. We can work with the smooth
upper bound `x - ε R(x)`, since it agrees with our function at x.

At a stationary point `R' = ε`. In both orientations the second
derivative of the upper bound is `|R| SF`. This gives a single
calculation for the two stationary values of H in Proposition 6.1.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {F : ℝ → ℝ} {x ε : ℝ}

/-- A local minimum cannot have strictly negative second derivative.
The second derivative test gives a local maximum, so that simultaneous
minimality would force local constancy. -/
theorem no_min_of_negative_second (hc : ContinuousAt F x)
    (hd : deriv (deriv F) x < 0) : ¬ IsLocalMin F x := by
  intro hmin
  have hmax := isLocalMax_of_deriv_deriv_neg hd hmin.deriv_eq_zero hc
  have he : F =ᶠ[𝓝 x] fun _ ↦ F x := by
    filter_upwards [hmin, hmax] with y hy hy'
    exact le_antisymm hy' hy
  rw [he.deriv.deriv_eq, deriv_const', deriv_const'] at hd
  exact lt_irrefl _ hd

/-- Reciprocal logarithmic derivative, with the sign retained. -/
def recipLogDeriv (F : ℝ → ℝ) (x : ℝ) := F x / deriv F x

theorem recipLogDeriv_hasDerivAt (hf : ContDiffAt ℝ 3 F x) (hd : deriv F x ≠ 0) :
    HasDerivAt (recipLogDeriv F) (1 - recipLogDeriv F x * nonlinearity F x) x := by
  have h₁ : ContDiffAt ℝ 2 (deriv F) x := hf.derivWithin (by norm_num)
  apply ((hf.differentiableAt (by norm_num)).hasDerivAt.fun_div
    (h₁.differentiableAt (by norm_num)).hasDerivAt hd).congr_deriv
  unfold recipLogDeriv nonlinearity
  field_simp

/-- Write `R' = 1 - R N`, where N is the nonlinearity. Differentiating
again uses the Schwarzian identity for the derivative of N. -/
theorem recipLogDeriv_second (hf : ContDiffAt ℝ 3 F x) (hd : deriv F x ≠ 0) :
    HasDerivAt (deriv (recipLogDeriv F))
      (-(deriv (recipLogDeriv F) x * nonlinearity F x +
        recipLogDeriv F x * (schwarzian F x + (nonlinearity F x)^2 / 2))) x := by
  have h₁ : ContDiffAt ℝ 2 (deriv F) x := hf.derivWithin (by norm_num)
  have he : deriv (recipLogDeriv F) =ᶠ[𝓝 x]
      fun y ↦ 1 - recipLogDeriv F y * nonlinearity F y := by
    filter_upwards [hf.eventually (by norm_num), h₁.continuousAt.eventually_ne hd] with y hy hy'
    exact (recipLogDeriv_hasDerivAt hy hy').deriv
  have hr := (recipLogDeriv_hasDerivAt hf hd).differentiableAt.hasDerivAt
  exact ((hr.fun_mul (nonlinearity_hasDerivAt hf hd)).const_sub 1).congr_of_eventuallyEq he

/-- The two orientations cancel in the same way. Multiply by `2R`
before simplifying to avoid dividing by `1+ε` or `1-ε`. -/
private theorem stationary_identity {r N S : ℝ} (hr : r ≠ 0)
    (he : ε^2 = 1) (hs : ε = 1 - r * N) :
    -(ε * N + r * (S + N^2 / 2)) = -r * S := by
  apply mul_left_cancel₀ (show 2*r ≠ 0 from mul_ne_zero two_ne_zero hr)
  rw [hs] at he ⊢
  linear_combination he

theorem signed_no_min (hf : ContDiffAt ℝ 3 F x) (hd : deriv F x ≠ 0)
    (hS : schwarzian F x < 0) (he : ε^2 = 1) (hp : 0 < ε * recipLogDeriv F x) :
    ¬ IsLocalMin (fun y ↦ y - ε * recipLogDeriv F y) x := by
  intro hm
  let G := fun y ↦ y - ε * recipLogDeriv F y
  have hr := recipLogDeriv_hasDerivAt hf hd
  have hg := (hasDerivAt_id' x).fun_sub (hr.differentiableAt.hasDerivAt.const_mul ε)
  have hs := hm.hasDerivAt_eq_zero hg
  have hε : ε = deriv (recipLogDeriv F) x := by
    linear_combination ε * hs + deriv (recipLogDeriv F) x * he
  have hr₀ : recipLogDeriv F x ≠ 0 := right_ne_zero_of_mul hp.ne'
  have h₂ := (recipLogDeriv_second hf hd).deriv
  rw [← hε, stationary_identity hr₀ he (hε.trans hr.deriv)] at h₂
  have h₁ : ContDiffAt ℝ 2 (deriv F) x := hf.derivWithin (by norm_num)
  have heq : deriv G =ᶠ[𝓝 x] fun y ↦ 1 - ε * deriv (recipLogDeriv F) y := by
    filter_upwards [hf.eventually (by norm_num), h₁.continuousAt.eventually_ne hd] with y hy hy'
    exact ((hasDerivAt_id' y).fun_sub
      ((recipLogDeriv_hasDerivAt hy hy').differentiableAt.hasDerivAt.const_mul ε)).deriv
  have hsecond := (((recipLogDeriv_second hf hd).differentiableAt.hasDerivAt.const_mul
    ε).const_sub 1).congr_of_eventuallyEq heq
  apply no_min_of_negative_second (F := G) hg.continuousAt _ hm
  rw [hsecond.deriv, h₂, neg_mul, mul_neg, neg_neg, ← mul_assoc]
  exact mul_neg_of_pos_of_neg hp hS

theorem schwarzian_no_min (hf : ContDiffAt ℝ 3 F x) (hd : deriv F x ≠ 0)
    (hS : schwarzian F x < 0) (h₀ : F x ≠ 0) :
    ¬ IsLocalMin (fun y ↦ y - |recipLogDeriv F y|) x := by
  intro hm
  have hr : recipLogDeriv F x ≠ 0 := div_ne_zero h₀ hd
  rcases hr.lt_or_gt with hn | hp
  · apply signed_no_min hf hd hS (ε := -1) (by norm_num) (by simpa using hn)
    refine EventuallyLE.isLocalMin ?_ ?_ hm
    · exact Eventually.of_forall fun u ↦ by
        simpa only [neg_one_mul] using sub_le_sub_left (neg_le_abs (recipLogDeriv F u)) u
    · simp [abs_of_neg hn]
  · apply signed_no_min hf hd hS (ε := 1) (by norm_num) (by simpa using hp)
    refine EventuallyLE.isLocalMin ?_ ?_ hm
    · exact Eventually.of_forall fun u ↦ by
        simpa only [one_mul] using sub_le_sub_left (le_abs_self (recipLogDeriv F u)) u
    · simp [abs_of_pos hp]

end RealPowers
