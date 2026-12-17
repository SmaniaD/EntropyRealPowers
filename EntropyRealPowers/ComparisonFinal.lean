import EntropyRealPowers.ComparisonMedium
import EntropyRealPowers.ComparisonForce

/-!
# The last step in the one-visit case

When the cycle quantity is at least one, the nonlinearity is nonpositive.
We use the tangent at `-1` for both derivative estimates in the last step.
When the cycle quantity is less than one, the argument of the prefix
has already increased by at least α. Its nonlinearity can be estimated
from the tangent at one. Subtracting the resulting upper bound from
the desired bound gives exactly the test from Lemma 13.6.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p a d u C H H' L w Y : ℝ}

/-- Use the same tangent in the two terms involving the derivative.
The coefficient left in front of the nonlinearity is nonnegative. -/
theorem last_step_nonpositive (hα : 0 < α) (hα' : α < 1) (hu : 0 < u)
    (ha : a ≤ 0) (hd : 0 ≤ d) (hd' : d ≤ 1/(1+u)-a)
    (hH' : H' ≤ 1-γ α*u*a/(1-(1+u)*a)) :
    1 + γ α*a + α*d*H' ≤ 1 + α/(1+u) := by
  have hg := γ_pos hα hα'
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+u by positivity) ha
  have ht : 0 < 1-(1+u)*a := by linarith
  have h₁ : 0 ≤ 1-γ α*u*a/(1-(1+u)*a) := by
    have h := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ γ α*u by positivity) ha) ht.le
    linarith
  have h₂ : 0 ≤ γ α*(1-α*u/(1+u))-α := by
    have h : α*u/(1+u) ≤ α := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h' := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hg.le
    rw [mul_comm (γ α) (1-α), δ_mul_γ hα hα'] at h'
    linarith
  calc
    _ ≤ 1 + γ α*a + α*d*(1-γ α*u*a/(1-(1+u)*a)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hH' (by positivity)) _
    _ ≤ 1 + γ α*a + α*(1/(1+u)-a)*(1-γ α*u*a/(1-(1+u)*a)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' hα.le) h₁) _
    _ = 1 + α/(1+u) + a*(γ α*(1-α*u/(1+u))-α) := by
      have he := (div_mul_cancel₀ (γ α*u*a) ht.ne')
      generalize γ α*u*a/(1-(1+u)*a) = r at *
      field_simp
      linear_combination -α * he
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ha h₂)

/-- The displacement obtained in Section 12 controls both the
denominator `1+u` and the multiplier. -/
theorem one_visit_nonpositive (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hp' : p < 1)
    (hu : 1+2*α*p ≤ u) (hgap : 2*p^2 ≤ 1) (hC : 1 ≤ C) (hH : H ≤ 1+α/(1+u)) :
    H ≤ 1+α ∧ p*H ≤ C := by
  have hu' : 0 < u := by linarith [mul_pos hα hp]
  constructor
  · apply hH.trans
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_pos hα hu']
  apply le_trans _ hC
  calc
    _ ≤ p*(1+α/(1+u)) := mul_le_mul_of_nonneg_left hH hp.le
    _ = p+p*α/(1+u) := by ring
    _ ≤ p+p/(2+2*p) := by
      apply add_le_add_right
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hu hp.le,
        mul_lt_mul_of_pos_left hα' hp]
    _ ≤ 1 := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith

/-- If the nonlinearity is positive, we can use the uniform lower
bound on the cycle quantity to estimate the first argument. -/
theorem Displacement.one_add_le
    (h : Displacement α p (σ α*(1-C)) 1 w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) (hC : h₀ α ≤ C) :
    1+α ≤ w^α := by
  have hp' := P₀_pos.trans_le hp
  have hr := h.R_pos hα
  have hδ := sub_pos.mpr hα'
  apply le_trans _ ((h.first_grow hα hα' hp').trans h.grow)
  apply add_le_add_right
  have h₁ : R α C ≤ (1+α^2)/2 := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left ((half_one_add_le_h₀ hα).trans hC) hδ.le]
  have h₂ : R α C ≤ (1+α)*p := by
    have h := mul_le_mul_of_nonneg_left (half_lt_P₀.le.trans hp)
      (show 0 ≤ 1+α by positivity)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hα.le]

/-- The positive nonlinearity at one reduces the upper bound for the
prefix when its argument increases. -/
theorem prefix_positive {k : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hu : 1+α ≤ u) (hC : C < 1)
    (hpos : 0 < 1-(u-1)*(σ α*(1-C)))
    (hk : σ α*(1-C)/(1-(u-1)*(σ α*(1-C))) ≤ k) :
    1-γ α*u*k ≤ C-α*(1-C) := by
  have hu' : 1 < u := by linarith
  have hg := γ_pos hα hα'
  have hk' := mul_pos (σ_pos hα hα') (sub_pos.mpr hC)
  have hk'' : σ α*(1-C) ≤ k := by
    apply le_trans _ hk
    rw [le_div_iff₀ hpos]
    exact mul_le_of_le_one_right hk'.le
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu'.le) hk'.le))
  have h := mul_le_mul_of_nonneg_left hk'' (show 0 ≤ γ α*u by positivity)
  rw [show γ α*u*(σ α*(1-C)) = u*(1-C) by
    rw [mul_mul_mul_comm, γ_mul_σ hα hα', one_mul]] at h
  linarith only [h, mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hC.le)]

/-- Convert the comparison target back to the last step evaluated at
the actual cycle quantity. -/
theorem target_eq (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hC : 0 < C) (hC' : C ≤ 1) :
    C * target α p C = C/p - atOne α p C (C-α*(1-C)) := by
  have hr := R_pos hα hα'.le hC'
  unfold target atOne e
  field_simp
  unfold R
  ring

theorem one_visit_positive (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hC : h₀ α ≤ C) (hC' : C < 1) (htest : firstTest α p ≤ 0)
    (hL : 1/U α C 1 ≤ L) (hH : H ≤ step α p 1 L (C-α*(1-C))) :
    H ≤ 1+α ∧ p*H ≤ C := by
  have hc := (h₀_pos hα).trans_le hC
  have hr := R_pos hα hα'.le hC'.le
  have hf : 0 ≤ C-α*(1-C) := by
    have hf' := second_numerator_nonneg hα hC
    rw [sub_nonneg, e, ← mul_div_assoc, div_le_iff₀ hc] at hf'
    linarith
  have hf' : C-α*(1-C) ≤ C := sub_le_self _ (mul_nonneg hα.le (sub_nonneg.mpr hC'.le))
  have hδ : (1-α)*(C-α*(1-C)) ≤ 2 := by
    apply le_trans (mul_le_of_le_one_right (sub_nonneg.mpr hα'.le) (hf'.trans hC'.le))
    linarith
  have h := hH.trans (step_one_le hα hα' hp hC'.le hf hδ hL)
  constructor
  · apply h.trans
    have h₁ : 1 + α*(1-C)/R α C = 1 + α - α^2*C/R α C := by
      field_simp
      unfold R
      ring
    rw [atOne, h₁, sub_add, sub_le_self_iff]
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hr]
    linarith only [mul_le_mul_of_nonneg_left hf'
      (show 0 ≤ α^2*p*R α C by positivity),
      mul_pos (mul_pos (sq_pos_of_pos hα) hc) (mul_pos hr (add_pos hr hp))]
  · rw [← le_div_iff₀' hp]
    apply h.trans
    rw [← sub_nonneg, ← target_eq hα hα' hp hc hC'.le]
    exact mul_nonneg hc.le (one_visit hα hα' hp htest hC hC'.le)

end Comparison

end RealPowers
