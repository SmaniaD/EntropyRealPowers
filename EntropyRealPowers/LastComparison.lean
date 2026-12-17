import EntropyRealPowers.LastGain
import EntropyRealPowers.LastElimination

/-!
# Exclusion of the last meeting for a long interval

We compare the logarithms of the two sides of the weighted estimate.
The contribution of the landing and of the displacements is exactly
the gain from the preceding lemma, up to the two affine terms.
After the bounds on the logarithms of `Q`, `R₀` and `C`, the remaining
expression is the positive scalar function of Lemma 21.3.
-/

noncomputable section

namespace RealPowers.Last

open Real

variable {v : Data} {p : Prefix} {q : Weights} {C : ℝ} {i : Range}

theorem Choice.affine {α U : ℝ} (hq : Choice α U q C i) :
    log (ceiling (α ^ 2)) + q.e * (0.17 + 0.14 * α ^ 2) = D₀ q i + D₁ q i * α ^ 2 := by
  cases hq with
  | first hw _ | second hw _ =>
    rw [ceiling, ite_eq_left hw, Real.log_exp, D₀, D₁]
    ring
  | high hw _ =>
    rw [ceiling, ite_eq_right (not_le.mpr hw), Real.log_exp, D₀, D₁, row₁_e]
    ring

/-- Collect exactly the terms depending on the orbit. -/
theorem gain_identity (h : Bounds v) (hq : Choice v.α v.U q C i) :
    -q.r * log (v.L₁ q.r) + 2 * (1 + q.e) * (v.X - q.X₀) ^ 2 - log v.τ - q.e * log v.s =
      -q.r * (1 + v.U) - D₀ q i - D₁ q i * v.α ^ 2 + q.r * gain v q := by
  have hr := hq.admissible.r_pos
  unfold gain
  rw [Real.log_div (M'_pos _).ne' (h.L₁_pos _).ne', log_M',
    Real.log_div (ceiling_pos _).ne' h.τ_pos.ne',
    mul_add q.r, mul_add q.r, ← mul_assoc q.r (2 * (1 + q.e) / q.r),
    mul_div_cancel₀ _ hr.ne', ← mul_assoc q.r (1 / q.r), mul_div_cancel₀ _ hr.ne']
  linarith only [hq.affine]

theorem R_comparison (h : Bounds v) (hq : Choice v.α v.U q C i) :
    q.a * log (poly v.U) + 0.0089 * (q.b + q.r + q.η) * v.U ^ 2 ≤
      q.a * log (R₀ v.U - v.U / 2) + (q.b + q.r + q.η) * log (R₀ v.U) := by
  have hr : poly v.U ≤ R₀ v.U - v.U / 2 := by
    unfold poly
    linarith only [R₀_lower h.U_pos h.U_le]
  have h₁ := Real.log_le_log (poly_pos hq.mem_domain) hr
  have h₂ := log_R₀_lower h.U_pos h.U_le
  have h₃ := add_nonneg (add_nonneg hq.admissible.b_pos.le hq.admissible.r_pos.le)
    hq.admissible.η_nonneg
  linarith only [mul_le_mul_of_nonneg_left h₁ hq.admissible.a_pos.le,
    mul_le_mul_of_nonneg_left h₂ h₃]

/-- The term involving `log C` vanishes in the second row. This is
why the stronger cycle estimate is needed only when `U ≤ 0.93`. -/
theorem C_comparison (h : Bounds v) (hc : Cycle v) (hq : Choice v.α v.U q C i) :
    q.η * log v.C ≤ q.η * (v.α - ε q v.U * v.α ^ 2) := by
  cases hq with
  | first _ hu =>
    exact mul_le_mul_of_nonneg_left (log_C_first h hc hu.2) admissible₁.η_nonneg
  | second _ _ => norm_num [row₂]
  | high _ hu =>
    exact mul_le_mul_of_nonneg_left (log_C_first h hc (hu.2.trans (by norm_num)))
      admissible₁.η_nonneg

theorem QC_comparison (h : Bounds v) (hc : Cycle v) (hq : Choice v.α v.U q C i) :
    -(q.η + (1 - q.η / 2) * v.U) * v.α
      + (0.041 * (2 - q.η) * v.U ^ 2 + ε q v.U * q.η) * v.α ^ 2
      ≤ -(2 - q.η) * log (Q v.α v.U) - q.η * log v.C := by
  have he : 0 ≤ 2 - q.η := by linarith only [hq.admissible.one_sub_η]
  have hQ := log_Q_upper h.α_pos h.α_lt.le h.U_pos h.U_le
  linarith only [mul_le_mul_of_nonneg_left hQ he, C_comparison h hc hq]

/-- The scalar lower bound for the difference of the two logarithms. -/
theorem scalar_comparison (h : Bounds v) (c : Chain v) (hc : Cycle v)
    (k : PrefixBounds v p) (hq : Choice v.α v.U q C i) :
    scalar q C i v.α v.U ≤ logLower v q - logUpper v q := by
  have hg := mul_le_mul_of_nonneg_left (gain_estimate h c hc k hq) hq.admissible.r_pos.le
  unfold scalar B logLower logUpper
  linarith only [hq.constant, R_comparison h hq, QC_comparison h hc hq, gain_identity h hq, hg]

/-- A meeting with `0.48 ≤ log t` is impossible. The endpoint `0.48`
can be included because all the scalar comparisons there are strict. -/
theorem exclude_long (h : Bounds v) (c : Chain v) (hc : Cycle v) (k : PrefixBounds v p)
    (hu : 0.48 ≤ v.U) : False := by
  obtain ⟨q, C, i, hq⟩ := choice_exists h c (k.areas h) hu
  have h₁ := eliminate_log h (k.widths h) (k.areas h) hq.admissible
  have h₂ := scalar_comparison h c hc k hq
  exact (not_lt_of_ge (sub_nonpos.mpr h₁)) ((scalar_pos h.α_pos h.α_lt hq).trans_le h₂)

end RealPowers.Last
