import EntropyRealPowers.ComparisonMedium

/-!
# Estimates at entry and at a visit

The entry estimate needs just the sign of the quantity calculated at
the opposite endpoint of a signed branch. At a later visit we eliminate
the unknown derivative at the new point in two stages. The upper chord
bound first bounds the next point. The lower chord bound gives a ratio
increasing with that point, so both the ratio and the induction bound
can then be evaluated at the same upper bound.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α b t p C r H H' : ℝ} {G : ℝ → ℝ}

/-- The information at the opposite end of a signed branch transfers
to the point where we want to estimate its nonlinearity. -/
theorem entry_halfN (hα : 0 < α) (hα' : α < 1) (hb : 0 < b) (ht : 0 < t)
    (h : 0 ≤ 1+γ α*b*halfN G (-b)) (htan : TangentBounds G (-b) t) :
    -σ α / ((1+σ α)*b + σ α*t) ≤ halfN G t := by
  have hs := σ_pos hα hα'
  have h' := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_add, mul_zero, mul_one, ← mul_assoc, ← mul_assoc, mul_comm (σ α) (γ α),
    γ_mul_σ hα hα', one_mul] at h'
  apply le_trans _ (htan.halfN_le (by linarith))
  rw [div_le_div_iff₀ (by positivity) htan.pos, tangentFactor]
  linarith only [h']

theorem entry (hα : 0 < α) (hα' : α < 1) (hb : 0 < b) (ht : 0 < t)
    (h : 0 ≤ 1+γ α*b*halfN G (-b)) (htan : TangentBounds G (-b) t) :
    1-γ α*t*halfN G t ≤ 1+t/((1+σ α)*b + σ α*t) := by
  have hg := γ_pos hα hα'
  have h' := mul_le_mul_of_nonneg_left (entry_halfN hα hα' hb ht h htan)
    (show 0 ≤ γ α*t by positivity)
  rw [← mul_div_assoc, mul_neg, mul_right_comm, γ_mul_σ hα hα', one_mul, neg_div] at h'
  linarith only [h']

/-- The lower bound at one is strict when the partner point exceeds one. -/
theorem cycle_halfN_lower (hα : 0 < α) (hα' : α < 1) (hb : 1 < b)
    (h : 0 ≤ 1+γ α*b*halfN G (-b)) (htan : TangentBounds G (-b) 1) :
    -(1-α)/2 < halfN G 1 := by
  have hs := σ_pos hα hα'
  have hδ := sub_pos.mpr hα'
  apply lt_of_lt_of_le _ (entry_halfN hα hα' (zero_lt_one.trans hb) zero_lt_one h htan)
  rw [div_lt_div_iff₀ two_pos (by positivity)]
  have he : (1-α)*(1+2*σ α) = 2*σ α := by unfold σ; field_simp; ring
  linarith only [he, mul_lt_mul_of_pos_left hb (mul_pos hδ (show 0 < 1+σ α by positivity))]

/-- A branch at a periodic minimum. The variables p and C are the
absolute inverse multiplier and the cycle quantity at one. -/
structure CycleData (G : ℝ → ℝ) (α p C : ℝ) : Prop where
  fixed : G 1 = 1
  derivative : |deriv G 1| = p/α
  nonlinearity : halfN G 1 = σ α*(1-C)

/-- Data for the increasing inverse leading from one visit to the
next, measured backwards from the terminal value. -/
structure StepData (G : ℝ → ℝ) (α p C t : ℝ) : Prop extends CycleData G α p C where
  tpos : 0 < t
  wgt : 1 < G (-t)
  tangent : TangentBounds G (-t) 1

namespace StepData

theorem L_eq (G : ℝ → ℝ) (t : ℝ) :
    tangentFactor G (-t) 1 = 1-(1+t)*halfN G (-t) := by
  rw [tangentFactor, sub_neg_eq_add]

variable (h : StepData G α p C t)
include h

theorem L_pos : 0 < tangentFactor G (-t) 1 := h.tangent.pos

/-- The product of the two tangent factors is at least one. -/
theorem factors : 1 ≤ tangentFactor G (-t) 1 * (1+(1+t)*(σ α*(1-C))) := by
  have h' := (div_le_iff₀ h.L_pos).mp (h.tangent.halfN_le (by linarith [h.tpos]))
  rw [h.nonlinearity, L_eq] at h'
  rw [L_eq]
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+t by linarith [h.tpos])]

theorem lower {B : ℝ} (hα : 0 < α) (hα' : α < 1) (hB : B ≤ C) :
    1/U α B t ≤ tangentFactor G (-t) 1 :=
  lower_reciprocal_U hα hα' h.tpos h.L_pos hB h.factors

theorem denom_pos : 0 < 1+(1+t)*(σ α*(1-C)) :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.factors) h.L_pos.le

theorem halfN_upper : halfN G (-t) ≤ σ α*(1-C)/(1+(1+t)*(σ α*(1-C))) := by
  apply halfN_le_fraction h.denom_pos _ h.tpos
  rw [← L_eq]
  exact h.factors

theorem derivative_le : |deriv G (-t)| ≤ p/α * tangentFactor G (-t) 1 ^ 2 := by
  rw [← h.derivative]
  exact (div_le_iff₀ (sq_pos_of_pos h.L_pos)).mp h.tangent.deriv_le

theorem point_le (hα : 0 < α) (hp : 0 < p) :
    G (-t) ≤ Z α p t (tangentFactor G (-t) 1) := by
  have h₁ := h.tangent.chord_upper
  have ht := h.tpos
  have hl := h.L_pos
  rw [h.fixed, abs_sub_comm 1 (G (-t)), abs_of_pos (sub_pos.mpr h.wgt), sub_neg_eq_add,
    abs_of_pos (by positivity : 0 < 1+t), abs_mul, h.derivative] at h₁
  have h₂ : Real.sqrt (|deriv G (-t)| * (p/α)) ≤ p/α * tangentFactor G (-t) 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right h.derivative_le
      (show 0 ≤ p/α by positivity)]
  unfold Z
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+t by positivity)]

/-- In the derivative ratio one must retain the next point in the
denominator. Using only the bound on the numerator would lose the
factor `1/Z`. -/
theorem ratio_le (hα : 0 < α) (hp : 0 < p) :
    α*(|deriv G (-t)| / G (-t)) ≤
      p*tangentFactor G (-t) 1^2 / Z α p t (tangentFactor G (-t) 1) := by
  let L := tangentFactor G (-t) 1
  let z := Z α p t L
  have ht := h.tpos
  have hw : 0 < G (-t) := zero_lt_one.trans h.wgt
  have hl : 0 < L := h.L_pos
  have hz : 0 < z := Z_pos hα hp ht hl
  have hd := (div_le_iff₀ hl).mp h.tangent.chord_lower
  rw [h.fixed, abs_sub_comm 1 (G (-t)), abs_of_pos (sub_pos.mpr h.wgt), sub_neg_eq_add,
    abs_of_pos (by positivity : 0 < 1+t)] at hd
  have h₁ : |deriv G (-t)| *(1+t)*z ≤ (z-1)*L*G (-t) := by
    linarith only [mul_le_mul_of_nonneg_right hd hz.le,
      mul_le_mul_of_nonneg_right (show G (-t) ≤ z from h.point_le hα hp) hl.le]
  have he : (z-1)*α = p*(1+t)*L := by
    unfold z Z
    rw [add_sub_cancel_left]
    field_simp
  change α*(|deriv G (-t)| / G (-t)) ≤ p*L^2 / z
  rw [← mul_div_assoc, div_le_div_iff₀ hw hz]
  apply (mul_le_mul_iff_right₀ (show 0 < 1+t by positivity)).mp
  linear_combination α * h₁ + L * G (-t) * he

/-- The step inequality, with a nonnegative upper bound for the
prefix. For a variable bound we shall use this with `H = J (Z^α)`. -/
theorem step_le (hα : 0 < α) (hp : 0 < p) (hH : 0 ≤ H) (hH' : H' ≤ H) :
    1 + γ α*t*halfN G (-t) + α*t*(|deriv G (-t)| / G (-t))*H' ≤
      step α p t (tangentFactor G (-t) 1) H := by
  have ht := h.tpos
  have hw := zero_lt_one.trans h.wgt
  unfold step
  rw [show γ α*t*(1-tangentFactor G (-t) 1)/(1+t) = γ α*t*halfN G (-t) by
    rw [L_eq, sub_sub_cancel]
    field_simp]
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left hH' (by positivity))
  apply mul_le_mul_of_nonneg_right _ hH
  rw [mul_comm α t, mul_assoc t α, mul_comm p t, mul_assoc t p, mul_div_assoc t]
  exact mul_le_mul_of_nonneg_left (h.ratio_le hα hp) ht.le

/-- Small multipliers give the stronger variable induction bound. -/
theorem small (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hp' : (1+α)*p ≤ 1) (hC : (1+α)*p ≤ C) (hH' : H' ≤ J α (G (-t)^α)) :
    1 + γ α*t*halfN G (-t) + α*t*(|deriv G (-t)| / G (-t))*H' ≤ J α t := by
  have hw := zero_lt_one.trans h.wgt
  have hz := Z_pos hα hp h.tpos h.L_pos
  apply le_trans _ (small_step hα hα' hp hp' h.tpos (h.lower hα hα' hC))
  apply h.step_le hα hp (J_pos hα hα' (Real.rpow_pos_of_pos hz _)).le
  exact hH'.trans (J_mono hα hα' (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hz _)
    (Real.rpow_le_rpow hw.le (h.point_le hα hp) hα.le))

/-- If the image of a point to the right of one is between zero
and one, the chord ending there controls the derivative ratio. -/
theorem ratio_from_right (hr : 0 < r) (hr' : G r ∈ Icc 0 1)
    (htan : TangentBounds G (-t) r) :
    |deriv G (-t)| / G (-t) ≤ 1/(t+r) - halfN G (-t) := by
  have ht := h.tpos
  have hw := zero_lt_one.trans h.wgt
  have hd := (div_le_iff₀ htan.pos).mp htan.chord_lower
  rw [abs_sub_comm (G r) (G (-t)), abs_of_pos (sub_pos.mpr (hr'.2.trans_lt h.wgt)), sub_neg_eq_add,
    abs_of_pos (by positivity : 0 < r+t)] at hd
  have h₁ := hd.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hr'.1) htan.pos.le)
  rw [tangentFactor, sub_neg_eq_add] at h₁
  field_simp
  linarith only [h₁]

/-- The induction bound for the intermediate range of multipliers. -/
theorem medium (hα : 0 < α) (hα' : α < 1) (hC : h₀ α ≤ C)
    (ht' : C < 1 → t ≤ 1+2*α) (hr : t ≤ r) (hr' : G r ∈ Icc 0 1)
    (htan : TangentBounds G (-t) r) (hH' : H' ≤ J₀ α) :
    1 + γ α*t*halfN G (-t) + α*t*(|deriv G (-t)| / G (-t))*H' ≤ J₀ α := by
  have hw := zero_lt_one.trans h.wgt
  exact medium_step hα hα' h.tpos hr (by positivity)
    (h.ratio_from_right (h.tpos.trans_le hr) hr' htan)
    (nonlinearity_le_V hα hα' h.tpos hC ht' h.denom_pos h.halfN_upper) hH'

/-- At the last step use the cut inequality instead of the induction bound. -/
theorem medium_last (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hp' : p ≤ P₀)
    (hC : h₀ α ≤ C) (hH' : H' ≤ J₀ α) (ht : t = 1) :
    1 + γ α*t*halfN G (-t) + α*t*(|deriv G (-t)| / G (-t))*H' ≤ h₀ α/P₀ := by
  subst t
  exact (h.step_le hα hp (J₀_pos hα).le hH').trans
    (medium_last_step hα hα' hp hp' (h.lower hα hα' hC))

end StepData

end Comparison

end RealPowers
