import EntropyRealPowers.PositiveLong
import EntropyRealPowers.DisplacementEndpoint

/-!
# Compensation of the two displacements

In the first displacement we kept the factor E(v)². Changing the
terminal point replaces one of these factors by E(v−u). We prove
that the two factors together compensate for the quotient sinh(u)/B(u).

For small inverse orders we estimate E separately on each side of
zero. We differentiate a product with an exponential. This gives the
quadratic bounds even on the negative half-line where W may vanish.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v t : ℝ}

/-- The derivative used on both sides of zero. The sign depends only
on the comparison of the trial derivative g' with B/W where W > 0. -/
theorem weighted_deriv {g : ℝ → ℝ} {d : ℝ} (hα : 0 < α) (hg : HasDerivAt g d t) :
    HasDerivAt (fun x ↦ exp ((1-α^2)*g x) * E α x)
      (exp ((1-α^2)*g t) * (1-α^2) * exp (-t) * (d * W α t - B α t)) t := by
  apply (((hg.const_mul (1-α^2)).exp).fun_mul (E_deriv hα t)).congr_deriv
  simp only [E]
  ring

/-- For negative arguments B(t) ≤ t and W(t) ≤ exp(αt) ≤ 1.
This gives the bound with coefficient 1/2 even at the zero of W. -/
theorem E_negative (hα : 0 < α) (ha : α < 1) (ht : t ≤ 0) :
    exp ((1-α^2)*(t^2/2)) * E α t ≤ 1 := by
  have hδ : 0 ≤ 1-α^2 := by nlinarith
  have hd (x : ℝ) : HasDerivAt (fun y ↦ y^2/2) x x :=
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
  have h := Last.le_of_nonneg_deriv ht (fun x _ ↦ weighted_deriv hα (hd x)) (by
    intro x hx
    have hax := mul_nonpos_of_nonneg_of_nonpos hα.le hx.2
    have hb : B α x ≤ x := by
      rw [B,div_le_iff₀ hα,mul_comm x]
      exact sinh_le_self_iff.mpr hax
    have hw : W α x ≤ 1 := by
      refine le_trans ?_ (exp_le_one_iff.mpr hax)
      rw [exp_eq hα, W]
      linarith only [mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr ha.le) (hb.trans hx.2)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (hb.trans (by linarith only [mul_nonpos_of_nonpos_of_nonneg hx.2 (sub_nonneg.mpr hw)]))))
  simpa using h

/-- Upper bound for W/B obtained from the upper bound on coth.
Multiplying through makes the estimate valid at zero as well. -/
theorem B_coth (hα : 0 < α) (ht : 0 ≤ t) :
    t * A α t ≤ (1 + α^2*t^2/3) * B α t := by
  rw [A, B, ← mul_div_assoc, le_div_iff₀ hα]
  linarith only [Last.coth_upper_mul (mul_nonneg hα.le ht)]

/-- For d = 1+t+α²t²/3 we use 1/d ≥ 1−d/4. The square (d−2)²
proves the inequality without dividing by B at zero. -/
theorem B_lower (hα : 0 < α) (ht : 0 ≤ t) :
    t*(1-(1+t+α^2*t^2/3)/4) * W α t ≤ B α t := by
  let d := 1+t+α^2*t^2/3
  have hd : 0 < d := by dsimp [d]; positivity
  have hw : t*W α t ≤ d*B α t := by
    dsimp [d, W]
    linarith only [B_coth hα ht]
  have he : d*(1-d/4) ≤ 1 := by linarith only [sq_nonneg (d-2)]
  change t*(1-d/4) * W α t ≤ B α t
  apply le_of_mul_le_mul_left _ hd
  linarith only [hw, mul_le_mul_of_nonneg_right he (mul_nonneg ht (W_pos hα ht).le)]

/-- On the positive side we take a polynomial primitive of the
lower bound for B/W. Up to 4/3 its value is at least t²/4. -/
theorem E_positive (hα : 0 < α) (ha : α ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 4/3) :
    exp ((1-α^2)*(t^2/4)) * E α t ≤ 1 := by
  have hδ : 0 ≤ 1-α^2 := by nlinarith
  let g := fun x : ℝ ↦ 3*x^2/8 - x^3/12 - α^2*x^4/48
  have hd (x : ℝ) :
      HasDerivAt g (x*(1-(1+x+α^2*x^2/3)/4)) x := by
    apply (((((hasDerivAt_pow 2 x).const_mul 3).div_const 8).sub
      ((hasDerivAt_pow 3 x).div_const 12)).sub
      (((hasDerivAt_pow 4 x).const_mul (α^2)).div_const 48)).congr_deriv
    norm_num
    ring
  have h := Last.le_of_nonneg_deriv ht (fun x _ ↦ (weighted_deriv hα (hd x)).neg) (by
    intro x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (B_lower hα hx.1))))
  have hg : t^2/4 ≤ g t := by
    have hb : α^2*t^2 ≤ (1/2)^2*(4/3)^2 :=
      mul_le_mul (pow_le_pow_left₀ hα.le ha 2) (pow_le_pow_left₀ ht ht' 2)
        (sq_nonneg _) (sq_nonneg _)
    have hc : 0 ≤ 6 - 4*t - α^2*t^2 := by linarith
    dsimp [g]
    linarith only [mul_nonneg hc (sq_nonneg t)]
  have hi : exp ((1-α^2)*g t) * E α t ≤ 1 := by
    simpa [g] using h
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hδ))
    (E_pos hα ht).le).trans hi

/-- A single quadratic bound covers both signs of v−u. For v ≤ u
the difference of the two quadratic expressions is a square. -/
theorem E_pair (hα : 0 < α) (ha : α ≤ 1/2) (hu : 0 < u)
    (hv : 0 ≤ v) (hv' : v ≤ 4/3) (hw : 0 < W α (v-u)) :
    exp ((1-α^2)*(u^2/6)) * (E α v * E α (v-u)) ≤ 1 := by
  have hδ : 0 ≤ 1-α^2 := by nlinarith
  have h₁ := E_positive hα ha hv hv'
  have h₂ : 0 < E α (v-u) := mul_pos (exp_pos _) hw
  have h₃ := E_pos hα hv
  rcases le_total u v with h | h
  · have hc : u^2/6 ≤ v^2/4 := by
      linarith only [pow_le_pow_left₀ hu.le h 2, sq_nonneg v]
    refine (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hδ))
      (mul_le_of_le_one_right h₃.le (E_le hα (by linarith) _))
      (mul_pos h₃ h₂).le (exp_pos _).le).trans h₁
  · have hc : u^2/6 ≤ v^2/4 + (v-u)^2/2 := by
      linarith only [sq_nonneg (3*v-2*u)]
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hδ))
      (mul_pos h₃ h₂).le).trans ?_
    rw [mul_add, exp_add, mul_mul_mul_comm]
    exact (mul_le_of_le_one_right (by positivity) (E_negative hα (by linarith)
      (sub_nonpos.mpr h))).trans h₁

/-- For inverse orders at least 1/2, monotonicity of cosh proves
sinh(2αu) ≥ 2α sinh(u). -/
theorem sinh_scaling (hα : 1/2 ≤ α) (hu : 0 ≤ u) :
    sinh u ≤ B α u * A α u := by
  have ha : 0 < α := by linarith
  have hd (x : ℝ) : HasDerivAt (fun y ↦ sinh (2*α*y) - 2*α*sinh y)
      (2*α * (cosh (2*α*x) - cosh x)) x := by
    apply ((((hasDerivAt_id' x).const_mul (2*α)).sinh).sub
      ((hasDerivAt_sinh x).const_mul (2*α))).congr_deriv
    ring
  have h := Last.le_of_nonneg_deriv hu (fun x _ ↦ hd x) (by
    intro x hx
    have hle : x ≤ 2*α*x := by
      linarith only [mul_le_mul_of_nonneg_right hα hx.1]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (cosh_strictMonoOn.monotoneOn hx.1 (hx.1.trans hle) hle)))
  rw [mul_zero, sinh_zero, mul_zero, sub_zero, mul_assoc 2, sinh_two_mul] at h
  rw [A, B, div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [h]

/-- The quotient in the compensation estimate is the same as the
one used for long intervals in Lemma 14.3 with length 2u. -/
theorem sinh_ratio (hα : 0 < α) (ha : α < 1) (hu : 0 < u) :
    sinh u / B α u ≤ exp ((1-α^2)*(u^2/6)) := by
  have h := Positive.log_ratio hα ha (mul_pos two_pos hu)
  rw [show α*(2*u)/2 = α*u by ring, mul_div_cancel_left₀ _ two_ne_zero] at h
  have hr : 0 < sinh u / B α u := div_pos (sinh_pos_iff.mpr hu) (B_pos hα hu)
  apply (Real.log_le_log_iff hr (exp_pos _)).mp
  rw [log_exp, B, div_div_eq_mul_div, mul_comm (sinh u)]
  linarith only [h]

/-- Lemma 17.4. The two factors retained from the first displacement
absorb the entire change in the hyperbolic sine. In the range α ≥ 1/2
there is no restriction on the length v. -/
theorem compensation (hα : 0 < α) (ha : α < 1) (hu : 0 < u)
    (hv : 0 ≤ v) (hw : 0 < W α (v-u)) (hv' : α < 1/2 → v ≤ 4/3) :
    sinh u / (B α u * A α u * (A α u + α^2 * B α u)) * E α v * E α (v-u) ≤ 1 := by
  have hA := A_pos α u
  have hB := B_pos hα hu
  have hs := sinh_pos_iff.mpr hu
  have h₁ := E_pos hα hv
  have h₂ : 0 < E α (v-u) := mul_pos (exp_pos _) hw
  have h₃ : 1 ≤ A α u + α^2 * B α u := (A_ge α u).trans (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) hB.le))
  rw [mul_assoc, div_mul_eq_mul_div, div_le_one (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_pos hB hA).le h₃)
  rcases lt_or_ge α (1/2) with hl | hl
  · have h := (mul_le_mul_of_nonneg_right (sinh_ratio hα ha hu)
      (mul_pos h₁ h₂).le).trans (E_pair hα hl.le hu hv (hv' hl) hw)
    rw [div_mul_eq_mul_div, div_le_one hB] at h
    exact h.trans (le_mul_of_one_le_right hB.le (A_ge α u))
  · exact (mul_le_of_le_one_right hs.le
      ((mul_le_of_le_one_right h₁.le (E_le hα ha _)).trans (E_le hα ha _))).trans
      (sinh_scaling hl hu.le)

end Displacement

end RealPowers
