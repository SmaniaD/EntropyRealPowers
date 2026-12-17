import EntropyRealPowers.LastLandingTransfer

/-!
# The diagonal estimate at a positive landing

The lower bound on the logarithmic derivative at one gives a lower
bound on the scaled derivative up to logarithmic length four. If the
first meeting occurs before `e`, the chord of the tangent integral lets
us finish the estimate without continuing the ordinary inverse to `e`.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

variable {α U : ℝ} {G : ℝ → ℝ}

/-- This is `tanh α ≤ α`, expressed as a comparison of exponentials. -/
theorem power_four (hα : 0 < α) (hα' : α < 1) (hu : U ≤ 4) :
    (1 - α) ^ 2 * power α U ≤ (1 + α) ^ 2 := by
  have h := tanh_le hα.le
  rw [tanh_eq, div_le_iff₀ (by positivity)] at h
  have he : (1 - α) * exp α ≤ (1 + α) * exp (-α) := by linarith only [h]
  have he' := mul_le_mul_of_nonneg_right he (exp_pos α).le
  rw [mul_assoc (1 + α), Real.exp_neg, inv_mul_cancel₀ (exp_pos _).ne', mul_one] at he'
  have hδ := sub_pos.mpr hα'
  have hx : power α U ≤ (exp α * exp α) ^ 2 := by
    rw [power, sq, ← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hu hα.le])
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg (1 - α))).trans
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) he' 2

/-- The denominator in the derivative estimate is at most the square
root of the signed argument. This holds up to logarithmic length four. -/
theorem scaled_factor (hα : 0 < α) (hα' : α < 1) (hu : 0 < U) (hu' : U ≤ 4)
    (hb : α ^ 2 ≤ coefficient α G 1)
    (ht : TangentBounds G 1 (power α U)) :
    tangentFactor G 1 (power α U) ^ 2 ≤ power α U := by
  have h₁ : -(1 - α) / 2 ≤ halfN G 1 := by
    unfold coefficient at hb
    apply (mul_le_mul_iff_right₀ hα).mp
    linarith only [hb]
  have hx := sub_pos.mpr (power_gt hα hu)
  have h₂ : tangentFactor G 1 (power α U) ≤ 1 + (1 - α) * (power α U - 1) / 2 := by
    unfold tangentFactor
    linarith only [mul_le_mul_of_nonneg_right h₁ hx.le]
  apply (pow_le_pow_left₀ ht.pos.le h₂ 2).trans
  linarith only [mul_le_mul_of_nonneg_right (power_four hα hα' hu') hx.le]

/-- Scaled derivative estimate in the signed coordinate, valid for
either orientation of the ordinary branch. -/
theorem scaled_derivative (hα : 0 < α) (hα' : α < 1) (hu : 0 < U) (hu' : U ≤ 4)
    (hb : α ^ 2 ≤ coefficient α G 1) (ht : TangentBounds G 1 (power α U)) :
    speed α G 1 ≤ α * power α U * |deriv G (power α U)| := by
  have h₁ := (div_le_iff₀ (sq_pos_of_pos ht.pos)).mp ht.deriv_le
  have h₂ := mul_le_mul_of_nonneg_left (scaled_factor hα hα' hu hu' hb ht)
    (abs_nonneg (deriv G (power α U)))
  rw [speed, mul_assoc, mul_comm (power α U)]
  exact mul_le_mul_of_nonneg_left (h₁.trans h₂) hα.le

namespace Landing

variable {μ z b v : ℝ}

/-- The chord estimate needed when a meeting occurs before `e`. -/
theorem chord_diagonal (hα : 0 < α) (hα' : α ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hz : 0 < z) (hz' : z < 1) (hμ : 0 < μ)
    (h : 2 * μ / exp 1 ≤ exp v - z - μ * tangent α v (α ^ 2)) :
    μ * tangent α 1 (α ^ 2) ≤ exp 1 - z := by
  by_contra! he
  let t := (exp v - 1) / (exp 1 - 1)
  have hp := Real.exp_one_gt_two
  have ht : 0 < t := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)) (by linarith)
  have heq : t * (exp 1 - 1) = exp v - 1 := div_mul_cancel₀ _ (by linarith)
  have h₁ : t * (exp 1 - z) ≤ μ * tangent α v (α ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (tangent_chord hα hα' hv hv') hμ.le)
    change t * (exp 1 - z) ≤ μ * (t * tangent α 1 (α ^ 2))
    linarith only [mul_le_mul_of_nonneg_left he.le ht.le]
  have h₂ : 2 * μ / exp 1 ≤ 1 - z := by
    linarith only [h, heq, h₁, mul_pos ht (sub_pos.mpr hz')]
  have h₃ : μ ≤ exp 1 * (1 - z) / 2 := by
    linarith only [(div_le_iff₀ (exp_pos _)).mp h₂]
  have h₄ : exp 1 * (1 - z) / 2 * (exp 1 - 1) ≤ exp 1 * (1 - z) := by
    linarith only [mul_nonneg (mul_pos (exp_pos 1) (sub_pos.mpr hz')).le
      (sub_nonneg.mpr Real.exp_one_lt_three.le)]
  have h₅ := mul_le_mul_of_nonneg_left (tangent_upper_self hα hα' zero_lt_one) hμ.le
  linarith only [h₅, h₄, he, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ exp 1 - 1 by linarith),
    mul_le_mul_of_nonneg_right (show 1 ≤ exp 1 by linarith) hz.le]

/-- An ordinary chord reaching `e`, or an earlier meeting satisfying
the derivative estimate, suffices for the desired diagonal inequality. -/
theorem diagonal (hα : 0 < α) (hα' : α < 1) (hz : 0 < z) (hz' : z < 1) (hμ : 0 < μ)
    (hb : b < 1) (ha : b = α ^ 2 ∨ 1.85 ≤ μ)
    (h : μ * tangent α 1 b ≤ exp 1 - z ∨
      ∃ v g : ℝ, 0 < v ∧ v ≤ 1 ∧ z + μ * tangent α v (α ^ 2) ≤ g ∧
        μ ≤ exp 1 * (exp v - g) / 2) :
    μ ≤ (exp 1 - z) * (d α 1 - b) / 2 := by
  have hd := sub_pos.mpr (tangent_den_pos hα zero_lt_one (by norm_num) hb.le)
  suffices h₁ : μ * tangent α 1 b ≤ exp 1 - z by
    rw [tangent, ← mul_div_assoc, div_le_iff₀ hd] at h₁
    linarith only [h₁]
  rcases h with h | ⟨v, g, hv, hv', hg, hm⟩
  · exact h
  rcases ha with he | he
  · rw [he]
    apply chord_diagonal hα hα'.le hv hv' hz hz' hμ
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [hm, mul_le_mul_of_nonneg_left hg (exp_pos 1).le]
  · exact (delay hα hα'.le he hv (by linarith only [hv', cut_lower (sq_nonneg α)])
      (by linarith only [hz, hg] : μ * tangent α v (α ^ 2) < g) hm).elim

end Landing

end RealPowers.Last
