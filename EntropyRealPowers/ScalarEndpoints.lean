import EntropyRealPowers.ScalarDefinitions

/-!
# Endpoint estimates for the last scalar inequality

We first bound the logarithm of the constant for each row. Then we estimate
the two nonpolynomial expressions at the five endpoints. The remaining
comparisons reduce to fourteen quadratic polynomials in the reciprocal
critical order. No evaluation of a real logarithm or exponential by a
floating point routine enters the proofs.
-/

noncomputable section

namespace RealPowers.Last

open Real Numerics

section Constants

/-- The constant in the first row, using a lower bound on each positive
logarithm term and an upper bound on each logarithm being subtracted. -/
theorem logC₁ : 2.8968 ≤ row₁.logC := by
  have h₂ := Real.log_two_gt_d9
  have h₁ : -0.430784 < log 0.65 := by
    apply log_lower (-1) <;> norm_num [lower, series]
  have h₃ : 0.357674 < log 1.43 := by
    apply log_lower 0 <;> norm_num [lower, series]
  have h₄ : log 0.11 < -2.207274 := by
    apply log_upper (-4) <;> norm_num [upper, series]
  have h₅ : log 0.43 < -0.843969 := by
    apply log_upper (-2) <;> norm_num [upper, series]
  have h₆ : log 0.57 < -0.562118 := by
    apply log_upper (-1) <;> norm_num [upper, series]
  have h₇ : -0.248462 < log 0.78 := by
    apply log_lower (-1) <;> norm_num [lower, series]
  have h₈ : log 0.46 < -0.776528 := by
    apply log_upper (-2) <;> norm_num [upper, series]
  have h₉ : log 0.32 < -1.139434 := by
    apply log_upper (-2) <;> norm_num [upper, series]
  norm_num [Weights.logC, Weights.e, row₁] at *
  linarith

/-- The logarithms of `r` cancel in the second row since `η = 0`. -/
theorem logC₂ : 2.8676 ≤ row₂.logC := by
  have h₁ : 0.322083 < log 1.38 := by
    apply log_lower 0 <;> norm_num [lower, series]
  have h₂ : 0.182321 < log 1.2 := by
    apply log_lower 0 <;> norm_num [lower, series]
  have h₃ : log 0.19 < -1.660731 := by
    apply log_upper (-3) <;> norm_num [upper, series]
  have h₄ : log 0.23 < -1.469675 := by
    apply log_upper (-3) <;> norm_num [upper, series]
  have h₅ : log 0.58 < -0.544727 := by
    apply log_upper (-1) <;> norm_num [upper, series]
  have h₆ : log 0.62 < -0.478035 := by
    apply log_upper (-1) <;> norm_num [upper, series]
  have h₇ : log 0.15 < -1.897119 := by
    apply log_upper (-3) <;> norm_num [upper, series]
  norm_num [Weights.logC, Weights.e, row₂] at *
  linarith

end Constants

section TranscendentalTerms

theorem B₁_048 : 1.7552 ≤ B row₁ 2.8968 0.48 := by
  have h : -0.733970 < log 0.48 := by
    apply log_lower (-2) <;> norm_num [lower, series]
  have k : -0.271713 < log (poly 0.48) := by
    apply log_lower (-1) <;> norm_num [lower, series, poly]
  norm_num [B, Weights.e, row₁] at *
  linarith

theorem B₁_089 : 1.9512 ≤ B row₁ 2.8968 0.89 := by
  have h : -0.116534 < log 0.89 := by
    apply log_lower (-1) <;> norm_num [lower, series]
  have k : -0.576025 < log (poly 0.89) := by
    apply log_lower (-1) <;> norm_num [lower, series, poly]
  norm_num [B, Weights.e, row₁] at *
  linarith

/-- The endpoint `0.93` occurs in both rows. -/
theorem B_093 : 1.9593 ≤ B row₁ 2.8968 0.93 ∧ 1.9357 ≤ B row₂ 2.8676 0.93 := by
  have h : -0.072571 < log 0.93 := by
    apply log_lower (-1) <;> norm_num [lower, series]
  have k : -0.611044 < log (poly 0.93) := by
    apply log_lower (-1) <;> norm_num [lower, series, poly]
  norm_num [B, Weights.e, row₁, row₂] at *
  constructor <;> linarith

theorem B₂_128 : 2.1198 ≤ B row₂ 2.8676 1.28 := by
  have h : 0.246860 < log 1.28 := by
    apply log_lower 0 <;> norm_num [lower, series]
  have k : -0.981508 < log (poly 1.28) := by
    apply log_lower (-2) <;> norm_num [lower, series, poly]
  norm_num [B, Weights.e, row₂] at *
  linarith

theorem exp_048 : 0.2276 < exp (-1 - 0.48) := by
  apply exp_lower (-3) <;> norm_num [upper, series]

theorem exp_089 : 0.1510 < exp (-1 - 0.89) := by
  apply exp_lower (-3) <;> norm_num [upper, series]

theorem exp_093 : 0.1451 < exp (-1 - 0.93) := by
  apply exp_lower (-3) <;> norm_num [upper, series]

theorem exp_128 : 0.1022 < exp (-1 - 1.28) := by
  apply exp_lower (-4) <;> norm_num [upper, series]

end TranscendentalTerms

/-- The comparison of each quadratic with zero uses the same square. The
assumptions are stated with the signs of the coefficients in the tables. -/
theorem quadratic_pos (a b c α : ℝ) (hb : 0 < b) (h : c ^ 2 < 4 * a * b) :
    0 < a - c * α + b * α ^ 2 := by
  apply pos_of_mul_pos_left _ (show 0 ≤ 4 * b by positivity)
  linarith only [sq_nonneg (2 * b * α - c), h]

/-- For fixed `U`, the signed term involving the maximum leads to two
quadratic polynomials. The constant bound provides a third one. -/
theorem G₀_low_choices (q : Weights) (w U : ℝ) :
    G₀ q w U .low = 0.384 ∨
    G₀ q w U .low = 0.61 * w + exp (-1 - U) - 0.012 * U ^ 2
      - 0.26 * U * (1 - (1 + 2.4 * w) * q.X₀) ∨
    G₀ q w U .low = 0.61 * w + exp (-1 - U) - 0.012 * U ^ 2 := by
  unfold G₀ P₀
  rcases min_choice (0.384 : ℝ) (0.61 * w + (exp (-1 - U) -
    0.26 * U * max 0 (1 - (1 + 2.4 * w) * q.X₀) - 0.012 * U ^ 2)) with h | h
  · exact Or.inl h
  right
  rw [h]
  rcases max_choice 0 (1 - (1 + 2.4 * w) * q.X₀) with k | k
  · right
    rw [k]
    ring
  · left
    rw [k]
    ring

/-- First row, lower endpoint. In this and the next three proofs the
three cases follow the order of the columns in the table. -/
theorem scalar₁_048 (α : ℝ) : 0 < scalar row₁ 2.8968 .low α 0.48 := by
  have hB := B₁_048
  have hZ := exp_048
  have hk := sq_nonneg α
  unfold scalar
  rcases G₀_low_choices row₁ (α ^ 2) 0.48 with h | h | h <;> rw [h] <;>
    norm_num [D₀, D₁, ε, Weights.X₀, Weights.e, row₁] at *
  · linarith [quadratic_pos 0.224 0.734 0.746 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.132 1.070 0.746 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.155 0.996 0.746 α (by norm_num) (by norm_num)]

/-- First row, upper endpoint for low `w`. -/
theorem scalar₁_093 (α : ℝ) : 0 < scalar row₁ 2.8968 .low α 0.93 := by
  have hB := B_093.1
  have hZ := exp_093
  have hk := sq_nonneg α
  unfold scalar
  rcases G₀_low_choices row₁ (α ^ 2) 0.93 with h | h | h <;> rw [h] <;>
    norm_num [D₀, D₁, ε, Weights.X₀, Weights.e, row₁] at *
  · linarith [quadratic_pos 0.428 0.745 1.11725 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.276 1.150 1.11725 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.321 1.008 1.11725 α (by norm_num) (by norm_num)]

/-- Second row, lower endpoint. -/
theorem scalar₂_093 (α : ℝ) : 0 < scalar row₂ 2.8676 .low α 0.93 := by
  have hB := B_093.2
  have hZ := exp_093
  have hk := sq_nonneg α
  unfold scalar
  rcases G₀_low_choices row₂ (α ^ 2) 0.93 with h | h | h <;> rw [h] <;>
    norm_num [D₀, D₁, ε, Weights.X₀, Weights.e, row₂] at *
  · linarith [quadratic_pos 0.351 0.717 0.93 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.212 1.063 0.93 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.256 0.949 0.93 α (by norm_num) (by norm_num)]

/-- Second row, upper endpoint. -/
theorem scalar₂_128 (α : ℝ) : 0 < scalar row₂ 2.8676 .low α 1.28 := by
  have hB := B₂_128
  have hZ := exp_128
  have hk := sq_nonneg α
  unfold scalar
  rcases G₀_low_choices row₂ (α ^ 2) 1.28 with h | h | h <;> rw [h] <;>
    norm_num [D₀, D₁, ε, Weights.X₀, Weights.e, row₂] at *
  · linarith [quadratic_pos 0.535 0.781 1.28 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.360 1.169 1.28 α (by norm_num) (by norm_num)]
  · linarith [quadratic_pos 0.421 1.013 1.28 α (by norm_num) (by norm_num)]

/-- First row, lower endpoint for high `w`. There is a single quadratic. -/
theorem scalar₁_high_048 (α : ℝ) : 0 < scalar row₁ 2.8968 .high α 0.48 := by
  have hB := B₁_048
  have hZ := exp_048
  have hk := sq_nonneg α
  norm_num [scalar, G₀, D₀, D₁, ε, Weights.e, row₁] at *
  linarith [quadratic_pos 0.378 0.537 0.746 α (by norm_num) (by norm_num)]

/-- First row, upper endpoint for high `w`. -/
theorem scalar₁_high_089 (α : ℝ) : 0 < scalar row₁ 2.8968 .high α 0.89 := by
  have hB := B₁_089
  have hZ := exp_089
  have hk := sq_nonneg α
  norm_num [scalar, G₀, D₀, D₁, ε, Weights.e, row₁] at *
  linarith [quadratic_pos 0.541 0.550 1.08425 α (by norm_num) (by norm_num)]

end RealPowers.Last
