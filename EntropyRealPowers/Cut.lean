import EntropyRealPowers.ComparisonCoth

/-!
# The constants in the comparison with a negative cycle

We use the formulas of Section 13. In particular `M₀` is the smaller
of two simple expressions. The switch occurs at `α = 3/4`. This makes
the subsequent checks polynomial on each of two closed intervals.

The same definitions are used for all choices of spatial unit. The
hypotheses in this file concern just the real number `α`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

/-- The fixed cut between the intermediate and large multiplier ranges. -/
def P₀ : ℝ := 13/23

def M₀ (α : ℝ) := min (7/4 + 4*α^2/9) 2

/-- This agrees with the threshold in the induction statement. -/
def h₀ (α : ℝ) := (1+α) / M₀ α

def A₀ (α : ℝ) := 1 - (1-α) * h₀ α

/-- The induction bound for the intermediate range. -/
def J₀ (α : ℝ) := 1 + 4*α/3

/-- The necessary inequality at the first visit has the form
`firstTest α p ≤ 0`. -/
def firstTest (α p : ℝ) :=
  2*p^2 - 1 + (1-A₀ α)*(1-p) + correction α * p / (A₀ α + 2*p)

/-- The corresponding test at the second visit. -/
def Q (α p : ℝ) := firstTest α p + α^2 * p / (A₀ α + p)

/-- The rational upper bound for the multiplier in the one-visit case. -/
def ρ (α : ℝ) := (8+9*α^2)/(14+10*α^2)

variable {α p : ℝ}

theorem P₀_pos : 0 < P₀ := by norm_num [P₀]
theorem half_lt_P₀ : 1/2 < P₀ := by norm_num [P₀]

theorem M₀_lower (α : ℝ) : 7/4 ≤ M₀ α := by
  unfold M₀
  exact le_min (by nlinarith [sq_nonneg α]) (by norm_num)

theorem M₀_pos (α : ℝ) : 0 < M₀ α := lt_of_lt_of_le (by norm_num) (M₀_lower α)
theorem M₀_le_two (α : ℝ) : M₀ α ≤ 2 := min_le_right _ _

theorem M₀_left (hα : 0 ≤ α) (hα' : α ≤ 3/4) : M₀ α = 7/4 + 4*α^2/9 :=
  min_eq_left (by nlinarith)

theorem M₀_right (hα : 3/4 ≤ α) : M₀ α = 2 := min_eq_right (by nlinarith)

theorem h₀_pos (hα : 0 < α) : 0 < h₀ α := div_pos (by linarith) (M₀_pos α)

theorem h₀_mul (α : ℝ) : h₀ α * M₀ α = 1+α := div_mul_cancel₀ _ (M₀_pos α).ne'

theorem h₀_eq (hα : 0 < α) :
    h₀ α = max ((1+α)/2) (36*(1+α)/(63+16*α^2)) := by
  have h : 0 < 7/4 + 4*α^2/9 := by positivity
  have he : (1+α)/(7/4 + 4*α^2/9) = 36*(1+α)/(63+16*α^2) := by
    rw [div_eq_div_iff h.ne' (by positivity)]
    ring
  unfold h₀ M₀
  rw [← he]
  rcases le_total (7/4 + 4*α^2/9) 2 with hle | hle
  · rw [min_eq_left hle, max_eq_right (div_le_div_of_nonneg_left (by linarith) h hle)]
  · rw [min_eq_right hle, max_eq_left (div_le_div_of_nonneg_left (by linarith) two_pos hle)]

theorem half_one_add_le_h₀ (hα : 0 < α) : (1+α)/2 ≤ h₀ α := by
  rw [h₀_eq hα]
  exact le_max_left _ _

theorem four_sevenths_le_h₀ (hα : 0 < α) (hα' : α ≤ 1) : 4/7 ≤ h₀ α := by
  rw [h₀, le_div_iff₀ (M₀_pos α)]
  have hm : M₀ α ≤ 7/4 + 4*α^2/9 := min_le_left _ _
  nlinarith

theorem P₀_lt_h₀ (hα : 0 < α) (hα' : α ≤ 1) : P₀ < h₀ α :=
  lt_of_lt_of_le (by norm_num [P₀]) (four_sevenths_le_h₀ hα hα')

theorem h₀_le_one (hα' : α ≤ 1) : h₀ α ≤ 1 := by
  rw [h₀, div_le_iff₀ (M₀_pos α), one_mul, M₀]
  exact le_min (by nlinarith [sq_nonneg (α-1)]) (by linarith)

theorem A₀_mul (α : ℝ) : A₀ α * M₀ α = M₀ α - 1 + α^2 := by
  unfold A₀
  rw [sub_mul, mul_assoc, h₀_mul]
  ring

theorem A₀_eq (α : ℝ) : A₀ α = (M₀ α - 1 + α^2) / M₀ α :=
  (eq_div_iff (M₀_pos α).ne').mpr (A₀_mul α)

theorem A₀_lower (α : ℝ) : 3/7 ≤ A₀ α := by
  rw [A₀_eq, le_div_iff₀ (M₀_pos α)]
  nlinarith [M₀_lower α, sq_nonneg α]

theorem A₀_pos (α : ℝ) : 0 < A₀ α := lt_of_lt_of_le (by norm_num) (A₀_lower α)

theorem α_le_A₀ (hα' : α ≤ 1) : α ≤ A₀ α := by
  unfold A₀
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hα') (h₀_le_one hα')]

theorem A₀_le_one (hα : 0 < α) (hα' : α ≤ 1) : A₀ α ≤ 1 :=
  sub_le_self _ (mul_nonneg (sub_nonneg.mpr hα') (h₀_pos hα).le)

theorem J₀_pos (hα : 0 < α) : 0 < J₀ α := by unfold J₀; positivity

theorem J₀_bound (hα' : α ≤ 1) : (1-α) * J₀ α < 2 := by
  unfold J₀
  nlinarith [sq_nonneg α]

theorem ρ_gt_half (α : ℝ) : 1/2 < ρ α := by
  rw [ρ, lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg α]

theorem ρ_pos (α : ℝ) : 0 < ρ α := lt_of_lt_of_le (by norm_num) (ρ_gt_half α).le

/-- The constants for converting the logarithmic quantity `H` to
half the nonlinearity of the signed inverse. -/
def σ (α : ℝ) := (1-α)/(2*α)
def γ (α : ℝ) := (σ α)⁻¹

theorem σ_pos (hα : 0 < α) (hα' : α < 1) : 0 < σ α :=
  div_pos (sub_pos.mpr hα') (mul_pos two_pos hα)

theorem γ_pos (hα : 0 < α) (hα' : α < 1) : 0 < γ α :=
  inv_pos.mpr (σ_pos hα hα')

theorem γ_mul_σ (hα : 0 < α) (hα' : α < 1) : γ α * σ α = 1 :=
  inv_mul_cancel₀ (σ_pos hα hα').ne'

theorem two_mul_σ (hα : 0 < α) : 2 * α * σ α = 1-α :=
  mul_div_cancel₀ _ (mul_pos two_pos hα).ne'

theorem δ_mul_γ (hα : 0 < α) (hα' : α < 1) : (1-α) * γ α = 2 * α := by
  rw [← two_mul_σ hα, mul_assoc, mul_comm (σ α), γ_mul_σ hα hα', mul_one]

end Comparison

end RealPowers
