import EntropyRealPowers.LastHyperbolic
import EntropyRealPowers.LastLandingNumerics

/-!
# Numerical exclusion of a positive suffix on the decreasing word

The estimate on the two opposite chords would require
`4 p ≤ (t - 1) (1 - β/t)`. We first prove bounds for the hyperbolic
functions on the common interval, then retain both the linear and
the quadratic estimates on its logarithmic length.

For the upper estimate on the hyperbolic cosine we use a polynomial
whose second derivative dominates the polynomial. This avoids any
interchange of sums and derivatives.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

variable {p t β U : ℝ}

/-- If `f'' ≥ f` and both initial data vanish, first integrate
`(exp x (f' - f))'` and then `(exp (-x) f)'`. -/
theorem ode_nonneg {f g k : ℝ → ℝ} (hu : 0 ≤ U)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hk : ∀ x ∈ Icc 0 U, f x ≤ k x) : 0 ≤ f U := by
  have h₁ (x : ℝ) (hx : x ∈ Icc 0 U) : 0 ≤ g x - f x := by
    have hh := le_of_nonneg_deriv (f := fun v => exp v * (g v - f v))
      (d := fun v => exp v * (k v - f v)) hx.1 (by
        intro v _
        apply ((hasDerivAt_exp v).mul ((hg v).sub (hf v))).congr_deriv
        simp only [Pi.sub_apply]
        ring) (fun v hv => mul_nonneg (exp_pos v).le
          (sub_nonneg.mpr (hk v ⟨hv.1,hv.2.trans hx.2⟩)))
    simp only [hf₀,hg₀,sub_self,mul_zero] at hh
    exact nonneg_of_mul_nonneg_right hh (exp_pos x)
  have hh := le_of_nonneg_deriv (f := fun v => exp (-v) * f v)
    (d := fun v => exp (-v) * (g v - f v)) hu (by
      intro v _
      apply ((((hasDerivAt_id' v).neg).exp).mul (hf v)).congr_deriv
      simp only [Pi.neg_apply]
      ring) (fun v hv => mul_nonneg (exp_pos _).le (h₁ v hv))
  simp only [hf₀,mul_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (exp_pos _)

theorem cosh_quartic (hu : 0 ≤ U) (hu' : U ≤ 4/3) :
    2 * (cosh U - 1) ≤ U ^ 2 + 0.09 * U ^ 4 := by
  have hh := ode_nonneg (f := fun x => 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 640 - cosh x)
    (g := fun x => x + x ^ 3 / 6 + 3 * x ^ 5 / 320 - sinh x)
    (k := fun x => 1 + x ^ 2 / 2 + 3 * x ^ 4 / 64 - cosh x) hu (by
      intro x
      apply ((((((hasDerivAt_pow 2 x).div_const 2).const_add 1).add
        ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 6 x).div_const 640)).sub
          (hasDerivAt_cosh x)).congr_deriv
      norm_num
      ring) (by
      intro x
      apply ((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6)).add
        (((hasDerivAt_pow 5 x).const_mul 3).div_const 320)).sub
          (hasDerivAt_sinh x)).congr_deriv
      norm_num
      ring) (by norm_num) (by norm_num) (by
      intro x hx
      have h₂ := pow_le_pow_left₀ hx.1 (hx.2.trans hu') 2
      linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx.1 4),pow_nonneg hx.1 4])
  linarith only [hh,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu hu' 2) (pow_nonneg hu 4),pow_nonneg hu 4]

theorem sinh_cubic_lower (hu : 0 ≤ U) : U + U ^ 3 / 6 ≤ sinh U := by
  have hc (x : ℝ) (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ cosh x := by
    have hh := le_of_nonneg_deriv (f := fun u => cosh u - u ^ 2 / 2)
      (d := fun u => sinh u - u) hx (by
        intro y _
        apply ((hasDerivAt_cosh y).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv
        norm_num) (fun u hu => sub_nonneg.mpr (self_le_sinh_iff.mpr hu.1))
    norm_num at hh
    linarith only [hh]
  have hh := le_of_nonneg_deriv (f := fun u => sinh u - (u + u ^ 3 / 6))
    (d := fun u => cosh u - (1 + u ^ 2 / 2)) hu (by
      intro y _
      apply ((hasDerivAt_sinh y).sub ((hasDerivAt_id' y).add
        ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv
      norm_num
      ring) (fun u hu => sub_nonneg.mpr (hc u hu.1))
  norm_num at hh
  exact hh

theorem cosh_four (hp : 0 < p) (hu : 0 < U) (hu' : U ≤ 4/3) (hp' : U ≤ 5.48*p) :
    2 * (cosh U - 1) - 2 * p * sinh U ≤ 1.06 * U ^ 2 - 2 * p * U := by
  have h₁ := mul_le_mul_of_nonneg_left (sinh_cubic_lower hu.le) hp.le
  have h₂ := mul_le_mul_of_nonneg_right hp' (pow_pos hu 3).le
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hu' 2) (sq_nonneg U)
  linarith only [cosh_quartic hu.le hu',h₁,h₂,h₃,sq_nonneg U]

/-- The quartic lower estimate is obtained by keeping half of the
positive fourth-order term and taking tangents at `1/4`. -/
theorem four_polynomial (hp : 0 < p) (hp' : p ≤ 1/2) :
    0 < 4 * (1 - p) * (p ^ 2 + 0.23) ^ 2 +
      2 * 1.27 * p * (p ^ 2 + 0.23) - 1.06 * 1.27 ^ 2 * p := by
  have h₁ := mul_nonneg (pow_pos hp 4).le (sub_nonneg.mpr hp')
  have h₂ := mul_nonneg (sq_nonneg (p - 1/4)) (show 0 ≤ p + 1/2 by positivity)
  have h₃ := mul_nonneg (sq_nonneg (p - 1/4)) (show 0 ≤ p^2 + p/2 + 3/16 by positivity)
  linarith only [h₁,h₂,h₃,hp,hp',sq_nonneg (p - 0.294)]

theorem four_quadratic (hp : 0 < p) (hp' : p ≤ 1/2) (hu : 0 < U)
    (hU : U ≤ 1.27*p / (p ^ 2 + 0.23)) :
    1.06 * U ^ 2 - 2 * p * U < 4 * p * (1-p) := by
  by_contra! he
  have h₁ : 0 < 1.06 * U - 2*p := by
    apply pos_of_mul_pos_left _ hu.le
    linarith only [he,mul_pos hp (show 0 < 1 - p by linarith only [hp'])]
  have hd : 0 < p ^ 2 + 0.23 := by positivity
  have h₂ := mul_le_mul hU
    (show 1.06 * U - 2*p ≤ 1.06 * (1.27*p / (p ^ 2 + 0.23)) - 2*p by linarith only [hU])
    h₁.le (by positivity)
  have h₃ : 4 * p * (1-p) ≤ (1.27*p / (p ^ 2 + 0.23)) *
      (1.06 * (1.27*p / (p ^ 2 + 0.23)) - 2*p) :=
    le_trans (by linarith only [he]) h₂
  field_simp at h₃
  linarith only [h₃,four_polynomial hp hp']

/-- The inequality forced by a positive suffix on the decreasing
word is incompatible with the bounds for the common interval. -/
theorem four_impossible (hp : 0 < p) (ht : 1 < t) (hu : log t < 1.28)
    (hu' : log t ≤ 5.48 * p) (hu'' : log t ≤ 1.27 * p / (p^2 + 0.23))
    (hb : (1 + min p (1/2)) / (1 - min p (1/2)) ≤ β)
    (he : 4 * p ≤ (t-1) * (1 - β/t)) : False := by
  have ht' := zero_lt_one.trans ht
  have hU : log t ≤ 4/3 := by linarith only [hu]
  rcases le_or_gt p (1/2) with hp'|hp'
  · rw [min_eq_left hp',div_le_iff₀ (by linarith only [hp'] : 0 < 1-p)] at hb
    have hq : 4 * p * (1-p) ≤ 2 * (cosh (log t) - 1) - 2*p*sinh (log t) := by
      have h₁ := mul_le_mul_of_nonneg_right he (by linarith only [hp'] : 0 ≤ 1-p)
      have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.le)
      rw [cosh_eq,sinh_eq,exp_neg,exp_log ht']
      field_simp at h₁ ⊢
      linarith only [h₁,h₂]
    exact (four_quadratic hp hp' (log_pos ht) hu'').not_ge
      (hq.trans (cosh_four hp (log_pos ht) hU hu'))
  · rw [min_eq_right hp'.le] at hb
    have hb' : 3 ≤ β := by norm_num at hb; linarith only [hb]
    have ht4 : t < 4 := by
      have ht₁ := (log_le_iff_le_exp ht').mp hU
      exact ht₁.trans_lt (by
        apply Numerics.exp_upper 1 <;> norm_num [Numerics.lower,Numerics.series])
    have hr : 3/4 ≤ β/t := (le_div_iff₀ ht').mpr (by linarith only [ht4,hb'])
    linarith only [he,hp',ht4,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht.le)]

end RealPowers.Last
