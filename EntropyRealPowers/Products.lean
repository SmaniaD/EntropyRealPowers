import EntropyRealPowers.Sums
import EntropyRealPowers.Core

/-!
# The last step of an inverse product

For a regular step the identity
`(T'(z))⁻¹ T(z) = α (z+c)` follows from homogeneity. Its right hand
side still makes sense at the critical point. Factoring out the last
step gives a single formula on both sides of a critical landing. The
formula will be used to differentiate the product at such a landing.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The extended product in (5.3). At a critical landing the last
factor makes this zero. -/
def Py (f : ℝ → ℝ) (x : ℝ) (n : ℕ) := P f x n * f^[n] x

/-- Denominator of the quotient in Section 8, for a prescribed length. -/
def L (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (t : ℝ) := x - t ^ n * Py f x n

variable {f : ℝ → ℝ} {ℓ c x : ℝ} {n m : ℕ}

theorem Py_add (hf : Differentiable ℝ f) (x : ℝ) (n m : ℕ) :
    Py f x (n+m) = P f x n * Py f (f^[n] x) m := by
  unfold Py
  rw [P_add hf, mul_assoc, ← iterate_add_apply, Nat.add_comm m]

theorem Py_zero_of_hit (h : f^[n] x = 0) : Py f x n = 0 := by
  rw [Py, h, mul_zero]

theorem T_deriv (hℓ : 1 < ℓ) (c x : ℝ) :
    deriv (T ℓ c) x = ℓ * |x+c| ^ (ℓ-2) * (x+c) := by
  have he := T_deriv_iterate hℓ c x 1
  rwa [iterate_one, iterate_one, family_deriv hℓ] at he

theorem T_deriv_zero (hℓ : 1 < ℓ) (c : ℝ) : deriv (T ℓ c) (-c) = 0 := by
  rw [T_deriv hℓ, neg_add_cancel, mul_zero]

theorem T_deriv_ne_iff (hℓ : 1 < ℓ) : deriv (T ℓ c) x ≠ 0 ↔ 0 < T ℓ c x := by
  refine ⟨fun he ↦ (T_nonneg _ _ _).lt_of_ne ?_, T_deriv_ne hℓ⟩
  intro hx
  rw [T_deriv hℓ, (T_eq_zero_iff hℓ).mp hx.symm, mul_zero] at he
  exact he rfl

theorem T_root (hℓ : 1 < ℓ) (c x : ℝ) : T ℓ c x ^ alpha ℓ = |x+c| :=
  pow_root hℓ (abs_nonneg _)

/-- Euler's identity for the homogeneous function before translation. -/
theorem T_deriv_mul (hℓ : 1 < ℓ) (c x : ℝ) :
    deriv (T ℓ c) x * (x+c) = ℓ * T ℓ c x := by
  rw [T_deriv hℓ, mul_assoc, ← sq, ← sq_abs, mul_assoc]
  by_cases h : x+c = 0
  · rw [h, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      (T_eq_zero_iff hℓ).mpr h, mul_zero]
  · rw [Real.rpow_sub (abs_pos.mpr h), Real.rpow_two,
      div_mul_cancel₀ _ (pow_ne_zero _ (abs_pos.mpr h).ne')]
    rfl

/-- The value at the critical point follows separately, without taking a
reciprocal of a vanishing derivative in the regular calculation. -/
theorem T_inv_mul (hℓ : 1 < ℓ) (c x : ℝ) :
    (deriv (T ℓ c) x)⁻¹ * T ℓ c x = alpha ℓ * (x+c) := by
  rcases (T_nonneg ℓ c x).eq_or_lt with he | hp
  · rw [← he, (T_eq_zero_iff hℓ).mp he.symm, mul_zero, mul_zero]
  · rw [alpha, ← mul_right_inj' (T_deriv_ne hℓ hp),
      mul_inv_cancel_left₀ (T_deriv_ne hℓ hp), mul_left_comm,
      T_deriv_mul hℓ, inv_mul_cancel_left₀ (order_pos hℓ).ne']

theorem T_inv_formula (hℓ : 1 < ℓ) (c x : ℝ) :
    (deriv (T ℓ c) x)⁻¹ = alpha ℓ * (x+c) / T ℓ c x := by
  rcases (T_nonneg ℓ c x).eq_or_lt with he | hp
  · rw [← he, div_zero, T_deriv hℓ, (T_eq_zero_iff hℓ).mp he.symm, mul_zero, inv_zero]
  · exact (eq_div_iff hp.ne').mpr (T_inv_mul hℓ c x)

theorem T_inv_abs (hℓ : 1 < ℓ) (c x : ℝ) :
    |(deriv (T ℓ c) x)⁻¹| = alpha ℓ * T ℓ c x ^ (-delta ℓ) := by
  rw [T_inv_formula hℓ, abs_div, abs_mul, abs_of_pos (alpha_pos hℓ),
    abs_of_nonneg (T_nonneg ℓ c x), ← T_root hℓ, delta, neg_sub]
  rcases (T_nonneg ℓ c x).eq_or_lt with he | hp
  · rw [← he, div_zero, Real.zero_rpow (sub_ne_zero.mpr (alpha_lt_one hℓ).ne), mul_zero]
  · rw [Real.rpow_sub_one hp.ne', mul_div_assoc]

theorem Py_succ (hℓ : 1 < ℓ) (c x : ℝ) (n : ℕ) :
    Py (T ℓ c) x (n+1) = alpha ℓ * P (T ℓ c) x n * ((T ℓ c)^[n] x + c) := by
  rw [Py, P_succ (T_differentiable hℓ c), iterate_succ_apply', mul_assoc,
    T_inv_mul hℓ]
  ring

/-- Differentiate the step before composing it with any earlier iterate. -/
theorem T_inv_hasDerivAt (hℓ : 1 < ℓ) (hp : 0 < T ℓ c x) :
    HasDerivAt (fun z ↦ (deriv (T ℓ c) z)⁻¹) (-delta ℓ / T ℓ c x) x := by
  simp only [T_inv_formula hℓ]
  apply ((((hasDerivAt_id' x).add_const c).const_mul (alpha ℓ)).fun_div
    (T_differentiable hℓ c x).hasDerivAt hp.ne').congr_deriv
  rw [mul_assoc (alpha ℓ) (x+c), mul_comm (x+c), T_deriv_mul hℓ, delta, alpha,
    inv_mul_cancel_left₀ (order_pos hℓ).ne']
  field_simp
  ring

end RealPowers
