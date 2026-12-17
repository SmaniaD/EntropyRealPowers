import EntropyRealPowers.CutInequalities

/-!
# The numerical inequality for one visit

We prove Lemma 13.6. We first freeze the two denominators at the
threshold. Comparing the remaining affine functions of `1/h` gives
the required monotonicity without differentiation. At the threshold
we apply the two rational bounds proved in `CutInequalities`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

/-- The positive denominator in the first tangent estimate. -/
def R (α h : ℝ) := 1 - (1-α)*h

/-- The ratio used in the two numerators. -/
def e (h : ℝ) := (1-h)/h

/-- The expression on the left of the inequality in Lemma 13.6. -/
def target (α p h : ℝ) :=
  1/p + α^2/2 * ((1+α*e h)/R α h + (1-α*e h)/(R α h + 2*p)) - (1+α)/h

variable {α p h : ℝ}

theorem R_ge (hα' : α ≤ 1) (hh : h ≤ 1) : α ≤ R α h := by
  unfold R
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hα') hh]

theorem R_pos (hα : 0 < α) (hα' : α ≤ 1) (hh : h ≤ 1) : 0 < R α h :=
  hα.trans_le (R_ge hα' hh)

theorem R_mono (hα' : α ≤ 1) (hh : h₀ α ≤ h) : R α h ≤ A₀ α :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hα')) _

theorem e_eq (hh : 0 < h) : e h = 1/h - 1 := by
  rw [e, sub_div, div_self hh.ne']

theorem e_nonneg (hh : 0 < h) (hh' : h ≤ 1) : 0 ≤ e h :=
  div_nonneg (sub_nonneg.mpr hh') hh.le

theorem second_numerator_nonneg (hα : 0 < α) (hh : h₀ α ≤ h) :
    0 ≤ 1 - α*e h := by
  have hp := (h₀_pos hα).trans_le hh
  rw [sub_nonneg, e, ← mul_div_assoc, div_le_iff₀ hp]
  have hhalf := (half_one_add_le_h₀ hα).trans hh
  nlinarith [sq_nonneg α]

/-- The sum of two fractions will occur both here and in the
comparison with `h/p`. -/
theorem two_fractions {r x : ℝ} (hr : 0 < r) (hp : 0 < p) :
    1/2 * ((1+x)/r + (1-x)/(r+2*p)) = 1/r * (1 - p/(r+2*p)*(1-x)) := by
  field_simp
  ring

/-- Increasing the multiplier increases the last fraction in the
threshold test. We need its monotonicity only on the positive axis. -/
theorem sq_fraction_mono {A s t : ℝ} (hA : 0 < A) (hs : 0 < s) (hst : s ≤ t) :
    s^2 / (A + 2*s) ≤ t^2 / (A + 2*t) := by
  rw [sq, sq, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul hst (fraction_mono hA (by norm_num) hs.le hst)
    (by positivity) (hs.trans_le hst).le

theorem threshold_estimate (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (htest : firstTest α p ≤ 0) :
    (M₀ α-1)*p + α^2*(1-α*e (h₀ α))*p^2/(A₀ α+2*p) ≤ A₀ α := by
  have hρ := (lt_ρ_of_firstTest hα hα' htest).le
  have hM : 0 ≤ M₀ α-1 := by linarith [M₀_lower α]
  have hN : 0 ≤ 1-α*e (h₀ α) := second_numerator_nonneg hα le_rfl
  have hN' : 1-α*e (h₀ α) ≤ 1-α^2*(1-α^2)/4 :=
    sub_le_sub_left (correction_at_threshold hα hα') _
  apply le_trans _ (bound_at_ρ hα hα')
  apply add_le_add (mul_le_mul_of_nonneg_left hρ hM)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hN' (sq_nonneg α))
    (sq_fraction_mono (A₀_pos α) hp hρ) (div_nonneg (sq_nonneg _) (by have := A₀_pos α; positivity))
    (mul_nonneg (sq_nonneg _) (hN.trans hN'))

theorem target_at_threshold (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (htest : firstTest α p ≤ 0) : 0 ≤ target α p (h₀ α) := by
  have hA := A₀_pos α
  have hD := h₀_pos hα
  have hM : (1+α)/h₀ α = M₀ α := (div_eq_iff hD.ne').mpr
    ((h₀_mul α).symm.trans (mul_comm _ _))
  have he : target α p (h₀ α) * (p*A₀ α) =
      A₀ α - ((M₀ α-1)*p + α^2*(1-α*e (h₀ α))*p^2/(A₀ α+2*p)) := by
    unfold target
    rw [hM, show R α (h₀ α) = A₀ α from rfl]
    field_simp
    linear_combination -(A₀ α + 2*p)*p*2 * (A₀_mul α)
  apply (mul_le_mul_iff_left₀ (mul_pos hp hA)).mp
  rw [zero_mul, he, sub_nonneg]
  exact threshold_estimate hα hα' hp htest

/-- We only need monotonicity from the threshold to `h`. First replace
the positive denominators by their values at the threshold. The
resulting expression is affine in `1/h`. -/
theorem target_threshold_le (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hh : h₀ α ≤ h) (hh' : h ≤ 1) : target α p (h₀ α) ≤ target α p h := by
  have hA := A₀_pos α
  have hD := h₀_pos hα
  have hhpos := hD.trans_le hh
  have hr := R_pos hα hα'.le hh'
  have hR := R_mono hα'.le hh
  have h₁ := second_numerator_nonneg hα hh
  have h₂ : 0 ≤ 1 + α*e h := add_nonneg zero_le_one
    (mul_nonneg hα.le (e_nonneg hhpos hh'))
  have hΔ := sub_nonneg.mpr (one_div_le_one_div_of_le hD hh)
  have h₃ : 0 ≤ (1+α) - α^3/(2*A₀ α) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have ha := α_le_A₀ hα'.le
    nlinarith [mul_le_mul_of_nonneg_left ha hα.le, pow_le_pow_of_le_one hα.le hα'.le
      (by decide : 1 ≤ 3)]
  calc
    target α p (h₀ α) ≤ 1/p + α^2/2 *
        ((1+α*e h)/A₀ α + (1-α*e h)/(A₀ α + 2*p)) - (1+α)/h := by
      have h₄ := mul_nonneg hΔ h₃
      have h₅ := mul_nonneg hΔ (div_pos (pow_pos hα 3)
        (show 0 < 2 * (A₀ α + 2*p) by positivity)).le
      unfold target
      rw [show R α (h₀ α) = A₀ α from rfl, e_eq hhpos, e_eq hD]
      simp only [div_eq_mul_inv, mul_inv_rev] at h₄ h₅ ⊢
      linarith only [h₄, h₅]
    _ ≤ target α p h := by
      unfold target
      apply sub_le_sub_right
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left h₂ hr hR)
          (div_le_div_of_nonneg_left h₁ (by positivity) (add_le_add_left hR _)))
        (by positivity)) _

/-- Lemma 13.6. The first visit test is the only extra information
about the multiplier used in this estimate. -/
theorem one_visit (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (htest : firstTest α p ≤ 0) (hh : h₀ α ≤ h) (hh' : h ≤ 1) :
    0 ≤ target α p h :=
  (target_at_threshold hα hα' hp htest).trans (target_threshold_le hα hα' hp hh hh')

end Comparison

end RealPowers
