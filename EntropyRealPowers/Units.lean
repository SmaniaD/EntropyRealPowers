import EntropyRealPowers.Model
import EntropyRealPowers.LogExpansion

/-!
# The dynamics in an arbitrary unit of length

Changing units conjugates the map by multiplication by a positive
number. The derivative of each iterate and the logarithmic quantity H
are invariant. The sum K acquires one factor of the unit. We verify
these facts both relative to the original coordinate and when passing
from one unit to another.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem α_pos (D : Model) : 0 < D.α := alpha_pos D.order
theorem α_lt (D : Model) : D.α < 1 := alpha_lt_one D.order
theorem δ_pos (D : Model) : 0 < D.δ := delta_pos D.order
theorem δ_lt (D : Model) : D.δ < 1 := delta_lt_one D.order

theorem a_pos (D : Model) : 0 < D.a := div_pos D.param.pos D.unit_pos

theorem rootFactor_pos (D : Model) : 0 < D.rootFactor :=
  div_pos (Real.rpow_pos_of_pos D.unit_pos _) D.unit_pos

theorem σ_pos (D : Model) : 0 < D.σ := div_pos D.δ_pos (mul_pos two_pos D.α_pos)
theorem γ_pos (D : Model) : 0 < D.γ := inv_pos.mpr D.σ_pos

theorem unit_ne (D : Model) : D.r ≠ 0 := D.unit_pos.ne'

theorem mul_a (D : Model) : D.r * D.a = -D.c := by
  rw [a, mul_div_cancel₀ _ D.unit_ne]

theorem mul_f (D : Model) (x : ℝ) : D.r * D.f x = T D.ℓ D.c (D.r*x) := by
  rw [f, mul_div_cancel₀ _ D.unit_ne]

/-- Multiplication by the unit carries the entire orbit to the
original coordinate. We use this identity at each time when changing the
units in an inequality along an orbit. -/
theorem mul_iterate (D : Model) (x : ℝ) (n : ℕ) :
    D.r * D.f^[n] x = (T D.ℓ D.c)^[n] (D.r*x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', mul_f, ih, iterate_succ_apply']

theorem iterate_eq (D : Model) (x : ℝ) (n : ℕ) :
    D.f^[n] x = (T D.ℓ D.c)^[n] (D.r*x) / D.r := by
  rw [← D.mul_iterate, mul_div_cancel_left₀ _ D.unit_ne]

theorem f_nonneg (D : Model) (x : ℝ) : 0 ≤ D.f x :=
  div_nonneg (T_nonneg _ _ _) D.unit_pos.le

theorem iterate_nonneg (D : Model) (x : ℝ) (hn : 0 < n) : 0 ≤ D.f^[n] x := by
  rw [D.iterate_eq]
  exact div_nonneg (T_iterate_nonneg _ _ _ hn) D.unit_pos.le

theorem f_eq_zero (D : Model) : D.f x = 0 ↔ x = D.a := by
  rw [← mul_right_inj' D.unit_ne (b := x), mul_a, ← add_eq_zero_iff_eq_neg,
    ← T_eq_zero_iff D.order, ← mul_f, mul_eq_zero, or_iff_right D.unit_ne]

theorem f_pos (D : Model) : 0 < D.f x ↔ x ≠ D.a :=
  (D.f_nonneg x).lt_iff_ne.trans (ne_comm.trans (not_congr D.f_eq_zero))

theorem continuous (D : Model) : Continuous D.f :=
  ((continuous_T D.order D.c).comp (continuous_const.mul continuous_id)).div_const _

theorem diff (D : Model) : Differentiable ℝ D.f :=
  ((T_differentiable D.order D.c).comp (differentiable_const _ |>.mul differentiable_id)).div_const _

/-- In the derivative of Tⁿ(r x)/r, the factor r from the argument
cancels the denominator. In particular a change of unit preserves every
periodic multiplier. -/
theorem deriv_iterate (D : Model) (x : ℝ) (n : ℕ) :
    deriv (D.f^[n]) x = deriv ((T D.ℓ D.c)^[n]) (D.r*x) := by
  have hd := ((T_differentiable D.order D.c).iterate n (D.r*x)).hasDerivAt
  have h := (hd.comp_of_eq x ((hasDerivAt_id' x).const_mul D.r) rfl).div_const D.r
  have he : D.f^[n] = fun u ↦ (T D.ℓ D.c)^[n] (D.r*u) / D.r :=
    funext fun u ↦ D.iterate_eq u n
  rw [he]
  simpa only [Function.comp_def, mul_one, mul_div_cancel_right₀ _ D.unit_ne] using h.deriv

theorem deriv_f (D : Model) (x : ℝ) :
    deriv D.f x = deriv (T D.ℓ D.c) (D.r*x) := by
  simpa only [iterate_one] using D.deriv_iterate x 1

theorem deriv_ne (D : Model) : deriv D.f x ≠ 0 ↔ x ≠ D.a := by
  rw [D.deriv_f, T_deriv_ne_iff D.order, ← D.mul_f, mul_pos_iff_of_pos_left D.unit_pos, D.f_pos]

/-- Since the unit is positive, a cycle stays strictly above zero in
one coordinate exactly when it does so in the other. This is the part of
the repulsion hypothesis needed in the induction. -/
theorem repelling (D : Model) : RepelsPositive D.f := by
  intro x n hn he hp
  rw [deriv_iterate]
  apply D.repel _ n hn
  · rw [← mul_iterate, he]
  · intro i hi
    rw [← mul_iterate]
    exact mul_pos D.unit_pos (hp i hi)

theorem P_eq (D : Model) (x : ℝ) (n : ℕ) :
    P D.f x n = P (T D.ℓ D.c) (D.r*x) n := by
  rw [P, D.deriv_iterate, P]

theorem Py_eq (D : Model) (x : ℝ) (n : ℕ) :
    D.r * Py D.f x n = Py (T D.ℓ D.c) (D.r*x) n := by
  rw [Py, Py, D.P_eq, mul_left_comm, D.mul_iterate]

/-- Each summand of K has the same inverse derivative in either
coordinate. Dividing by an orbit point expressed in the new unit gives
one factor of r in every summand. -/
theorem curv_eq (D : Model) (x : ℝ) (n : ℕ) :
    curv D.f x n = D.r * curv (T D.ℓ D.c) (D.r*x) n := by
  unfold curv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [D.P_eq, ← D.mul_iterate, ← mul_div_assoc, mul_div_mul_left _ _ D.unit_ne]

/-- The factor in K cancels the change in the terminal length. We
use the recursive formula for H so the equality covers a final image
equal to zero as well. -/
theorem H_eq_original (D : Model) (x : ℝ) (n : ℕ) :
    H D.f x n = H (T D.ℓ D.c) (D.r*x) n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [H, H, D.curv_eq, mul_comm D.r, mul_assoc, D.Py_eq, D.mul_iterate]

/-- The absolute distance to the critical point is exactly the
normalized root of the image. -/
theorem root_f (D : Model) (x : ℝ) :
    D.rootFactor * (D.f x) ^ D.α = |x - D.a| := by
  rw [rootFactor, div_mul_eq_mul_div, ← Real.mul_rpow D.unit_pos.le (D.f_nonneg _),
    D.mul_f, T_root D.order]
  have he : D.r*x + D.c = D.r * (x - D.a) := by rw [mul_sub, D.mul_a, sub_neg_eq_add]
  rw [he, abs_mul, abs_of_pos D.unit_pos, mul_div_cancel_left₀ _ D.unit_ne]

theorem f_from_root (D : Model) (hy : 0 ≤ y)
    (he : |x-D.a| = D.rootFactor * y ^ D.α) : D.f x = y := by
  rw [← D.root_f] at he
  have eq := mul_left_cancel₀ D.rootFactor_pos.ne' he
  have hh := congrArg (fun v : ℝ ↦ v ^ D.ℓ) eq
  simpa only [α, root_pow D.order (D.f_nonneg x), root_pow D.order hy] using hh

theorem f_step (D : Model) (b : Bool) (hy : 0 ≤ y) :
    D.f (D.a + signed b (D.rootFactor * y ^ D.α)) = y := by
  apply D.f_from_root hy
  rw [add_sub_cancel_left, signed_abs _ (mul_nonneg D.rootFactor_pos.le (Real.rpow_nonneg hy _))]

/-- For the signed argument u the final inverse step is affine.
Applying the forward map removes its sign, giving the image |u|^ℓ. -/
theorem f_seed (D : Model) (W : Word) (u : ℝ) :
    D.f (D.seed W u) = |u| ^ D.ℓ := by
  apply D.f_from_root (Real.rpow_nonneg (abs_nonneg _) _)
  rw [seed, add_sub_cancel_left, pow_root D.order (abs_nonneg _)]
  cases lastSign W <;> simp [signed, abs_mul, abs_of_pos D.rootFactor_pos]

theorem f_undo (D : Model) (x : ℝ) :
    D.a + signed (decide (x < D.a)) (D.rootFactor * D.f x ^ D.α) = x := by
  rw [D.root_f]
  by_cases hx : x < D.a
  · simp [signed, hx, abs_of_neg (sub_neg.mpr hx)]
  · simp [signed, hx, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hx))]

/-- Both sides of the estimate for the inverse derivative times the
terminal length scale by r. Multiply first, then apply Proposition 6.1 in
the original coordinate. -/
theorem log_expanding (D : Model) (hn : 0 < n)
    (hy : 0 < D.f^[n] x) (hle : D.f^[n] x ≤ x) (h : D.High x n (D.f^[n] x)) :
    |Py D.f x n| < x := by
  rw [← mul_lt_mul_iff_right₀ D.unit_pos, ← abs_of_pos D.unit_pos, ← abs_mul, D.Py_eq,
    abs_of_pos D.unit_pos]
  apply log_expansion D.order D.param D.repel hn
  · rw [← D.mul_iterate]; exact mul_pos D.unit_pos hy
  · rw [← D.mul_iterate]; exact mul_le_mul_of_nonneg_left hle D.unit_pos.le
  · intro i hi hin
    rw [← D.mul_iterate, ← D.mul_iterate]
    exact mul_lt_mul_of_pos_left (h i hi hin) D.unit_pos

/-- For large positive `x`, we have `f x > x`. This bounds the possible
terminal points before a meeting, in any unit of length. -/
theorem eventual_growth (D : Model) : ∀ᶠ x in atTop, x < D.f x := by
  have hu : Tendsto (fun x ↦ D.r*x + D.c) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ (tendsto_id.const_mul_atTop D.unit_pos)
  filter_upwards [hu.eventually (eventually_ge_atTop (aStar D.ℓ)),
    hu.eventually (eventually_gt_atTop (-D.c))] with x h₁ h₂
  rw [f, lt_div_iff₀ D.unit_pos, mul_comm, T, abs_of_pos (D.param.pos.trans h₂)]
  have hpow : 2 * (D.r*x+D.c) ≤ (D.r*x+D.c) ^ D.ℓ := by
    have he := Real.rpow_le_rpow (aStar_pos D.order).le h₁ (sub_pos.mpr D.order).le
    rw [aStar_pow_sub D.order, Real.rpow_sub_one (D.param.pos.trans h₂).ne'] at he
    exact (le_div_iff₀ (D.param.pos.trans h₂)).mp he
  linarith

section Rescaling

variable (D : Model) (t : ℝ) (ht : 0 < t)

/-- If the new unit is t times the current one, both descriptions
give the same original point after multiplication by the old unit. -/
theorem rescale_f (x : ℝ) : t * (D.rescale t ht).f x = D.f (t*x) := by
  apply mul_left_cancel₀ D.unit_ne
  rw [← mul_assoc, D.mul_f, ← mul_assoc]
  exact (D.rescale t ht).mul_f x

theorem rescale_iterate (x : ℝ) (n : ℕ) :
    t * (D.rescale t ht).f^[n] x = D.f^[n] (t*x) := by
  apply mul_left_cancel₀ D.unit_ne
  rw [← mul_assoc, D.mul_iterate, ← mul_assoc]
  exact (D.rescale t ht).mul_iterate x n

theorem rescale_P (x : ℝ) (n : ℕ) :
    P (D.rescale t ht).f x n = P D.f (t*x) n := by
  rw [P_eq, P_eq, ← mul_assoc]
  rfl

theorem rescale_H (x : ℝ) (n : ℕ) :
    H (D.rescale t ht).f x n = H D.f (t*x) n := by
  rw [H_eq_original, H_eq_original, ← mul_assoc]
  rfl

theorem rescale_a : t * (D.rescale t ht).a = D.a := by
  apply mul_left_cancel₀ D.unit_ne
  rw [← mul_assoc, D.mul_a]
  exact (D.rescale t ht).mul_a

theorem rescale_rootFactor :
    t * (D.rescale t ht).rootFactor = D.rootFactor * t ^ D.α := by
  change t * ((D.r*t)^D.α / (D.r*t)) = D.r^D.α / D.r * t^D.α
  rw [Real.mul_rpow D.unit_pos.le ht.le]
  have h := D.unit_ne
  field_simp

end Rescaling

end Model

end RealPowers
