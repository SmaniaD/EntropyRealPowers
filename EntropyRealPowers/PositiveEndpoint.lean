import EntropyRealPowers.PositiveFunctions
import EntropyRealPowers.NumericsLog

/-!
# The numerical estimate at total length 8/3

We keep the two logarithmic lengths separate. At fixed total length
their difference enters the product of exponentials through a hyperbolic
cosine. A quadratic bound for that product and an affine bound for the
remaining factor reduce the estimate to two quadratic polynomials.
All the decimals used in the calculation denote exact rational numbers.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

/-- The last factor on the right of the short interval comparison. -/
def factor (α s t : ℝ) :=
  1 + α*tanh (α*s/2) - (1-α^2)/2 * (1-exp (-t))

/-- The entire right side, in terms of the two lengths. -/
def rhs (α s t : ℝ) := (exp s - 1) * (exp t - 1) * factor α s t

/-- The constant coefficient of the affine estimate. The variable
`w` will be the square of the reciprocal critical order. -/
def A (w : ℝ) := 11/16 + 47/48*w - 2/27*w^2

variable {α u v ξ s t w : ℝ}

theorem factor_pos (hα : 0 < α) (hα' : α < 1) (hs : 0 < s) (ht : 0 < t) :
    0 < factor α s t := by
  have ha := sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le (n := 2))
  have ht' := sub_pos.mpr (exp_neg_lt ht)
  unfold factor
  linarith only [mul_nonneg hα.le (tanh_nonneg (half_pos (mul_pos hα hs)).le),
    mul_nonneg (sq_nonneg α) ht'.le, exp_pos (-t)]

/-- A convenient cubic estimate for tanh. The lower estimate on the
reciprocal tangent was proved by differentiation in LastHyperbolic. -/
theorem tanh_cubic (hu : 0 < u) (hu' : u ≤ 2/3) :
    tanh u ≤ u-u^3/4 := by
  have hsq := pow_le_pow_left₀ hu.le hu' 2
  have h₁ : 0 ≤ u-u^3/4 := by
    linarith only [mul_le_mul_of_nonneg_left hsq hu.le, hu]
  have h₂ : u ≤ (u-u^3/4)*(1+u^2/3-u^4/45) := by
    have hp : 0 ≤ 1/12 - 19/180*u^2 + u^4/180 := by
      linarith only [hsq, pow_nonneg hu.le 4]
    linarith only [mul_nonneg (pow_nonneg hu.le 3) hp]
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos u)]
  apply le_of_mul_le_mul_left _ hu
  refine (mul_le_mul_of_nonneg_right h₂ (sinh_nonneg_iff.mpr hu.le)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coth_lower_mul hu.le) h₁).trans_eq ?_
  ring

/-- The addition formula bounds the increment by the tangent slope
at the left endpoint. -/
theorem tanh_increment (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tanh (u+v) - tanh u ≤ v/(1+u^2) := by
  have hs := sinh_nonneg_iff.mpr hu
  have ht := sinh_nonneg_iff.mpr hv
  have hc : 1+u^2 ≤ cosh u ^ 2 := by
    rw [cosh_sq']
    exact add_le_add le_rfl (pow_le_pow_left₀ hu (self_le_sinh_iff.mpr hu) 2)
  have hden : (1+u^2) * cosh v ≤ cosh u * cosh (u+v) := by
    rw [cosh_add]
    linarith only [mul_le_mul_of_nonneg_right hc (cosh_pos v).le,
      mul_nonneg (mul_nonneg (cosh_pos u).le hs) ht]
  rw [tanh_diff, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hv)
    (by positivity : 0 ≤ 1+u^2), mul_le_mul_of_nonneg_left hden hv]

theorem endpoint_tanh (hα : 0 < α) (hα' : α < 1) (hξ : 0 ≤ ξ) :
    α * tanh (α * (4/3*(1+ξ)) / 2) ≤
      2*α^2/3 - 2*(α^2)^2/27 + 2*α^2/3*(1-4*α^2/13)*ξ := by
  let u := 2*α/3
  have hu : 0 < u := by dsimp [u]; positivity
  have h₁ := tanh_cubic hu (by dsimp [u]; linarith)
  have h₂ := tanh_increment hu.le (mul_nonneg hu.le hξ)
  have h₃ : 1/(1+u^2) ≤ 1-4*α^2/13 := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [u]
    linarith only [mul_nonneg (sq_nonneg α)
      (sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le (n := 2)))]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hu.le hξ)
  rw [← mul_div_assoc, mul_one] at h₄
  have h₅ : tanh (u+u*ξ) ≤ u-u^3/4 + u*ξ*(1-4*α^2/13) := by
    linarith only [h₁, h₂, h₄]
  rw [show α*(4/3*(1+ξ))/2 = u+u*ξ by dsimp [u]; ring]
  apply (mul_le_mul_of_nonneg_left h₅ hα.le).trans_eq
  dsimp [u]
  ring

theorem endpoint_factor (hα : 0 < α) (hα' : α < 1) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    factor α (4/3*(1+ξ)) (4/3*(1-ξ)) ≤ A (α^2) + 0.47*ξ := by
  have hexp : 5/8 ≤ 1-exp (-1) := by
    rw [exp_neg, ← one_div]
    have he := (div_le_iff₀ (exp_pos 1)).mpr
      (show 1 ≤ 3/8 * exp 1 by linarith only [exp_one_gt_d9])
    linarith only [he]
  have ht := sub_nonneg.mpr hξ'
  have hscaled := exp_sub_scale ht (sub_le_self _ hξ) (zero_le_one : (0:ℝ) ≤ 1)
  rw [mul_one] at hscaled
  have h₁ : 5/8*(1-ξ) ≤ 1-exp (-(4/3*(1-ξ))) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left hexp ht).trans (hscaled.trans ?_)
    exact sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
  have h₂ : 5/16 + 17*α^2/48 - 8*(α^2)^2/39 ≤ 0.47 := by
    linarith only [sq_nonneg (α^2-221/256)]
  have hδ := sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le (n := 2))
  unfold factor A
  linarith only [endpoint_tanh hα hα' hξ, mul_le_mul_of_nonneg_right h₂ hξ,
    mul_le_mul_of_nonneg_left h₁ hδ]

theorem cosh_second (hu : 0 ≤ u) : 1+u^2/2 ≤ cosh u := by
  have h := pow_le_pow_left₀ (show 0 ≤ u/2 by positivity)
    (self_le_sinh_iff.mpr (by positivity : 0 ≤ u/2)) 2
  have he := cosh_two_mul (u/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cosh_sq] at he
  linarith only [he, h]

/-- The reciprocal tangent bound at the endpoint will need the fourth
order term. We get it by integrating three polynomial lower bounds. -/
theorem sinh_third (hu : 0 ≤ u) : u+u^3/6 ≤ sinh u := by
  have h := le_of_nonneg_deriv (f := fun x ↦ sinh x - (x+x^3/6))
    (d := fun x ↦ cosh x - (1+x^2/2)) hu
    (fun x _ ↦ ((hasDerivAt_sinh x).sub
      ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
        (by norm_num; ring))
    (fun _ hx ↦ sub_nonneg.mpr (cosh_second hx.1))
  simpa [sub_nonneg] using h

theorem cosh_fourth (hu : 0 ≤ u) : 1+u^2/2+u^4/24 ≤ cosh u := by
  have h := le_of_nonneg_deriv (f := fun x ↦ cosh x - (1+x^2/2+x^4/24))
    (d := fun x ↦ sinh x - (x+x^3/6)) hu
    (fun x _ ↦ ((hasDerivAt_cosh x).sub
      ((((hasDerivAt_pow 2 x).div_const 2).const_add 1).add
        ((hasDerivAt_pow 4 x).div_const 24))).congr_deriv (by norm_num; ring))
    (fun _ hx ↦ sub_nonneg.mpr (sinh_third hx.1))
  simpa [sub_nonneg] using h

theorem sinh_fifth (hu : 0 ≤ u) : u+u^3/6+u^5/120 ≤ sinh u := by
  have h := le_of_nonneg_deriv (f := fun x ↦ sinh x - (x+x^3/6+x^5/120))
    (d := fun x ↦ cosh x - (1+x^2/2+x^4/24)) hu
    (fun x _ ↦ ((hasDerivAt_sinh x).sub
      (((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120))).congr_deriv (by norm_num; ring))
    (fun _ hx ↦ sub_nonneg.mpr (cosh_fourth hx.1))
  simpa [sub_nonneg] using h

/-- At length `8/3` both comparison functions agree. -/
theorem endpoint_denominator (hα : 0 < α) :
    (8/3)^2 * (1 + 16/27*α^2 + 0.14*(α^2)^2) ≤ 4 / (d α (8/3)^2 - α^2) := by
  have hu : 0 < α*(8/3)/2 := by positivity
  have h := pow_le_pow_left₀ (by positivity) (sinh_fifth hu.le) 2
  rw [d_sq hα (by norm_num), div_div_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h, pow_nonneg hα.le 6, pow_nonneg hα.le 8, pow_nonneg hα.le 10]

/-- The difference of the two lengths accounts for the loss quadratic
in ξ in the product of exponential differences. -/
theorem endpoint_product (hξ : 0 ≤ ξ) :
    (exp (4/3*(1+ξ))-1)*(exp (4/3*(1-ξ))-1) ≤ (8/3)^2 * (1.1-0.94*ξ^2) := by
  have h₁ : 3.76 < exp (4/3) := by
    apply Numerics.exp_lower 1 <;> norm_num [Numerics.upper, Numerics.series]
  have h₂ : exp (4/3) < 3.795 := by
    apply Numerics.exp_upper 1 <;> norm_num [Numerics.lower, Numerics.series]
  have he : exp (4/3*(1+ξ)) * exp (4/3*(1-ξ)) = exp (4/3)^2 := by
    rw [← exp_add, sq, ← exp_add]
    congr 1
    ring
  have he' : exp (4/3*(1+ξ)) + exp (4/3*(1-ξ)) =
      2 * exp (4/3) * cosh (4/3*ξ) := by
    rw [mul_add, mul_sub, mul_one, exp_add, sub_eq_add_neg, exp_add, cosh_eq]
    ring
  have h₃ := mul_le_mul_of_nonneg_left (cosh_second (by positivity : 0 ≤ 4/3*ξ)) (exp_pos (4/3)).le
  have h₄ := pow_le_pow_left₀ (by linarith only [h₁] : 0 ≤ exp (4/3)-1)
    (sub_le_sub h₂.le (le_refl 1)) 2
  linarith only [he, he', h₃, h₄, mul_le_mul_of_nonneg_right h₁.le (sq_nonneg ξ)]

/-- Completing the square leaves two ranges of the coefficient w.
The constant term decreases and the quadratic coefficient increases.
The lower quadratic on each half is strictly positive. -/
theorem endpoint_quadratic (hw : 0 ≤ w) (hw' : w ≤ 1) (hξ : 0 ≤ ξ) :
    (1.1-0.94*ξ^2)*(A w+0.47*ξ) < 1 + 16/27*w + 0.14*w^2 + (1-ξ)^2/4 := by
  have haux : 0 < (1.25 + 16/27*w + 0.14*w^2 - 1.1*A w)
      - 1.017*ξ + (0.25+0.94*A w)*ξ^2 := by
    rcases le_total w (1/2) with h | h
    · have hc : 0.30 ≤ 1.25 + 16/27*w + 0.14*w^2 - 1.1*A w := by
        unfold A
        linarith only [h, sq_nonneg (w-1/2)]
      have ha : 0.89 ≤ 0.25+0.94*A w := by
        unfold A
        linarith only [hw, mul_le_mul_of_nonneg_left hw' hw]
      linarith only [hc, mul_le_mul_of_nonneg_right ha (sq_nonneg ξ),
        sq_nonneg (1.78*ξ-1.017)]
    · have hc : 0.23 ≤ 1.25 + 16/27*w + 0.14*w^2 - 1.1*A w := by
        unfold A
        linarith only [hw', sq_nonneg (w-1)]
      have ha : 1.30 ≤ 0.25+0.94*A w := by
        unfold A
        linarith only [h, mul_le_mul_of_nonneg_left hw' hw]
      linarith only [hc, mul_le_mul_of_nonneg_right ha (sq_nonneg ξ),
        sq_nonneg (2.60*ξ-1.017)]
  linarith only [haux, pow_nonneg hξ 3]

/-- The endpoint inequality in terms of the proportions of the two
lengths. Its proof is the only step using numerical estimates of the
exponential function. -/
theorem endpoint (hα : 0 < α) (hα' : α < 1) {k l : ℝ} (hl : 0 < l)
    (hlk : l ≤ k) (htotal : k+l=1) :
    rhs α (k*(8/3)) (l*(8/3)) ≤ 4/(d α (8/3)^2-α^2) + (l*(8/3))^2 := by
  let ξ := k-l
  have hξ : 0 ≤ ξ := sub_nonneg.mpr hlk
  have hξ' : ξ < 1 := by dsimp [ξ]; linarith
  have he₁ : k*(8/3) = 4/3*(1+ξ) := by dsimp [ξ]; linarith
  have he₂ : l*(8/3) = 4/3*(1-ξ) := by dsimp [ξ]; linarith
  have hfac := endpoint_factor hα hα' hξ hξ'.le
  have hprod := endpoint_product hξ
  have hs : 0 < 4/3*(1+ξ) := by positivity
  have ht : 0 < 4/3*(1-ξ) := mul_pos (by norm_num) (sub_pos.mpr hξ')
  have h₁ := factor_pos hα hα' hs ht
  have h₂ := mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr hs)) (sub_pos.mpr (one_lt_exp_iff.mpr ht))
  have hmul := mul_le_mul hprod hfac h₁.le (h₂.le.trans hprod)
  have hquad := mul_le_mul_of_nonneg_left (endpoint_quadratic (sq_nonneg α)
    (pow_le_one₀ hα.le hα'.le) hξ).le (by norm_num : (0:ℝ) ≤ (8/3)^2)
  rw [rhs, he₁, he₂]
  linarith only [hmul, hquad, endpoint_denominator hα]

end Positive

end RealPowers
