import EntropyRealPowers.ComparisonFinal
import EntropyRealPowers.EntryStep

/-!
# The comparison estimates in the three multiplier ranges

These statements separate the calculus of a signed branch from the
decomposition of the orbit. At an intermediate multiplier we use the
last point of the backwards list. At a large multiplier we know the
prefix exactly and the calculation uses the original branch twice.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {G : ℝ → ℝ} {α p C r u H : ℝ}

theorem small_iff (hα : 0 < α) : p ≤ 1/M₀ α ↔ (1+α)*p ≤ h₀ α := by
  rw [h₀, div_eq_mul_one_div (1+α), mul_le_mul_iff_right₀ (by positivity)]

theorem small_result (hp : 0 < p) (hC : (1+α)*p ≤ C) (hH : H ≤ 1+α) :
    H ≤ 1+α ∧ p*H ≤ C := by
  refine ⟨hH, ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hH hp.le).trans hC

theorem medium_result (hα : 0 < α) (hm : 1/M₀ α < p) (hp' : p ≤ P₀)
    (hC : h₀ α ≤ C) (hH : H ≤ h₀ α/P₀) :
    H < 1+α ∧ p*H ≤ C := by
  have hc := h₀_pos hα
  have hP := P₀_pos
  have hp := (one_div_pos.mpr (M₀_pos α)).trans hm
  constructor
  · apply lt_of_le_of_lt hH
    rw [div_lt_iff₀ hP, ← h₀_mul α, mul_assoc]
    exact lt_mul_of_one_lt_right hc ((div_lt_iff₀' (M₀_pos α)).mp (hm.trans_le hp'))
  · apply le_trans _ hC
    calc
      _ ≤ p*(h₀ α/P₀) := mul_le_mul_of_nonneg_left hH hp.le
      _ ≤ P₀*(h₀ α/P₀) := mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = _ := by field_simp

/-- If the nonlinearity at one is positive, a nonnegative value on
the decreasing branch bounds the distance of the argument from one. -/
theorem CycleData.argument_le (h : CycleData G α p C)
    (hα : 0 < α) (hα' : α < 1) (hp : 1/M₀ α < p)
    (hC : C < 1) (hr : 1 ≤ r) (hG : G r ∈ Icc 0 1) (htan : TangentBounds G 1 r) :
    r ≤ 1+2*α := by
  have hhalf : 1/2 < p := (one_div_le_one_div_of_le (M₀_pos α) (M₀_le_two α)).trans_lt hp
  have h' := (div_le_iff₀ htan.pos).mp htan.chord_lower
  rw [h.derivative, h.fixed, abs_sub_comm (G r) 1,
    abs_of_nonneg (sub_nonneg.mpr hG.2), abs_of_nonneg (sub_nonneg.mpr hr)] at h'
  have h₁ : (p/α)*(r-1) ≤ 1 := by
    apply h'.trans
    apply (mul_le_of_le_one_left htan.pos.le (sub_le_self _ hG.1)).trans
    rw [tangentFactor, h.nonlinearity]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr)
      (mul_nonneg (σ_pos hα hα').le (sub_nonneg.mpr hC.le)))
  rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right hhalf.le (sub_nonneg.mpr hr)]

/-- All the hypotheses in the last calculation are now estimates
for the same branch at the three arguments `-1`, `1`, and `u`. -/
theorem StepData.one_visit_result (h : StepData G α p C 1)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (hp' : p < 1)
    (hC : h₀ α ≤ C) (hu : u = G (-1)^α) (hG : G u ∈ Icc 0 1)
    (hleft : TangentBounds G 1 (-1))
    (hright : TangentBounds G 1 u) (hboth : TangentBounds G (-1) u)
    (he : H = 1+γ α*1*halfN G (-1) + α*1*(|deriv G (-1)| / G (-1))*
      (1-γ α*u*halfN G u)) (hlt : G u < 1) :
    H ≤ 1+α ∧ p*H ≤ C := by
  subst u
  let u := G (-1)^α
  have h₁ : 1 < u := Real.one_lt_rpow h.wgt hα
  have h₂ := zero_lt_one.trans h₁
  have hp₀ := P₀_pos.trans_le hp
  have hC₀ := (h₀_pos hα).trans_le hC
  have hs := σ_pos hα hα'
  have hg := γ_pos hα hα'
  have hw := zero_lt_one.trans h.wgt
  have hd := displacement hα hα' hp₀ hp'.le zero_lt_one
    h.nonlinearity.le h.fixed h.derivative h.wgt hlt hleft hright
  rcases le_or_gt 1 C with hc | hc
  · have ha := h.halfN_upper.trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hc)) h.denom_pos.le)
    have hgap := hd.gap hα hα' hp₀ hp' hC₀
    apply one_visit_nonpositive hα hα' hp₀ hp'
      (hd.first_grow_simple hα hα' hp₀ (hp'.le.trans hc))
      (hgap.1.trans (hgap.2.trans (sub_le_self _ hG.1))) hc
    rw [he, mul_one, mul_one]
    apply last_step_nonpositive hα hα' h₂ ha (by positivity)
      (h.ratio_from_right h₂ hG hboth)
    have hk := hboth.halfN_le (show -1 < u by linarith)
    rw [tangentFactor, sub_neg_eq_add, add_comm u] at hk
    rw [mul_div_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hk (by positivity)) _
  · have hk := h.nonlinearity.le.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hC 1) hs.le)
    have htest := (displacement hα hα' hp₀ hp'.le zero_lt_one
      hk h.fixed h.derivative h.wgt hlt hleft hright).first_exclusion hα hα' hp
      (sub_le_self _ hG.1)
    have hh := hright.halfN_le h₁
    have hd' := hright.pos
    rw [tangentFactor, h.nonlinearity] at hh hd'
    have hx := prefix_positive hα hα' (hd.one_add_le hα hα' hp hC) hc hd' hh
    have hf : 0 ≤ C-α*(1-C) := by
      have hf' := second_numerator_nonneg hα hC
      rw [sub_nonneg, e, ← mul_div_assoc, div_le_iff₀ hC₀] at hf'
      linarith
    apply one_visit_positive hα hα' hp₀ hC hc htest (h.lower hα hα' le_rfl)
    rw [he]
    exact h.step_le hα hp₀ hf hx

end Comparison

end RealPowers
