import EntropyRealPowers.Sums
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Elimination in the linearized pullback

If the critical point has period `m + 1`, the moving coordinates are the
`m` points starting with the critical value. We number them from zero, so
the first variation is `h 0` and the terminal variation is zero.

The matrix with rows `wᵢ (hᵢ₊₁ - h₀)` is a weighted shift minus one column.
We factor `I - t J` as the product of a unit upper triangular matrix and
the matrix left after elimination. The only changed column of the latter
is the first one. The recursion for its entries is precisely `C_tail`.
Consequently its first diagonal entry is the sum along the whole segment.
-/

open Function Matrix
noncomputable section

namespace RealPowers.Pullback

variable {m k : ℕ} {f : ℝ → ℝ}

/-- Coordinates after the last moving one are fixed at zero. Using linear
projections makes this convention apply also to the tangent vectors. -/
def coordinate (m k : ℕ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  if h : k < m then ContinuousLinearMap.proj ⟨k, h⟩ else 0

theorem coordinate_lt (h : k < m) (y : Fin m → ℝ) :
    coordinate m k y = y ⟨k, h⟩ := by
  simp [coordinate, h]

theorem coordinate_ge (h : m ≤ k) (y : Fin m → ℝ) :
    coordinate m k y = 0 := by
  simp [coordinate, h.not_gt]

/-- The last row is zero since there is no moving coordinate after it. -/
def shift (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then w i else 0

/-- The matrix sending `h` to its first coordinate times `v`. -/
def firstColumn (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if 0 = j.val then v i else 0

/-- A variation of the critical value enters every row with a minus sign. -/
def jacobian (w : Fin m → ℝ) := shift w - firstColumn w

private theorem sum_at_coordinate (k : ℕ) (a : ℝ) (h : Fin m → ℝ) :
    (∑ j : Fin m, (if k = j.val then a else 0) * h j) = a * coordinate m k h := by
  by_cases hk : k < m
  · rw [coordinate_lt hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp
    · intro j _ hj
      have hne : k ≠ j.val := fun he ↦ hj (Fin.ext he.symm)
      simp [hne]
    · simp
  · rw [coordinate_ge (not_lt.mp hk), mul_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : k ≠ j.val := fun he ↦ hk (he.symm ▸ j.isLt)
      simp [hne]

theorem shift_apply (w h : Fin m → ℝ) (i : Fin m) :
    (shift w *ᵥ h) i = w i * coordinate m (i.val + 1) h :=
  sum_at_coordinate _ _ _

theorem firstColumn_apply (v h : Fin m → ℝ) (i : Fin m) :
    (firstColumn v *ᵥ h) i = v i * coordinate m 0 h :=
  sum_at_coordinate _ _ _

theorem jacobian_apply (w h : Fin m → ℝ) (i : Fin m) :
    (jacobian w *ᵥ h) i = w i * (coordinate m (i.val + 1) h - coordinate m 0 h) := by
  rw [jacobian, Matrix.sub_mulVec, Pi.sub_apply, shift_apply, firstColumn_apply, mul_sub]

private theorem shift_firstColumn (w v : Fin m → ℝ) :
    shift w * firstColumn v = firstColumn (shift w *ᵥ v) := by
  ext i j
  by_cases hj : 0 = j.val
  · simp [Matrix.mul_apply, firstColumn, hj, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, firstColumn, hj]

/-- Factoring out the upper triangular matrix amounts to adding row
`i+1` times `t * w i` to row `i` in decreasing order. The stated recursion
records the effect of each addition on the first column. -/
theorem elimination (w v : Fin m → ℝ) (t : ℝ)
    (hv : ∀ i : Fin m, v i = t * w i * (1 + coordinate m (i.val + 1) v)) :
    1 - t • jacobian w = (1 - t • shift w) * (1 + firstColumn v) := by
  rw [jacobian, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, shift_firstColumn]
  ext i j
  by_cases hj : 0 = j.val
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, firstColumn,
      Matrix.of_apply, hj.symm, ite_true, smul_eq_mul, shift_apply]
    linear_combination -(hv i)
  · simp [firstColumn, hj]

/-- The row operations preserve the determinant. -/
theorem det_shift (w : Fin m → ℝ) (t : ℝ) : (1 - t • shift w).det = 1 := by
  have ht : (1 - t • shift w).BlockTriangular id := by
    intro i j hji
    change j < i at hji
    have hne : i.val + 1 ≠ j.val := by omega
    simp [shift, hji.ne', hne]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [shift]

/-- After elimination all the diagonal entries except the first are one. -/
theorem det_firstColumn (hm : 0 < m) (v : Fin m → ℝ) :
    (1 + firstColumn v).det = 1 + coordinate m 0 v := by
  have ht : (1 + firstColumn v).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hne : 0 ≠ j.val := by omega
    simp [firstColumn, hij.ne, hne]
  rw [Matrix.det_of_isLowerTriangular _ ht, coordinate_lt hm,
    Finset.prod_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [firstColumn]
  · intro j _ hj
    have hne : 0 ≠ j.val := fun he ↦ hj (Fin.ext he.symm)
    simp [firstColumn, hne]
  · simp

/-- The weights are evaluated at the points of the forward segment. -/
def weights (f : ℝ → ℝ) (x : ℝ) (m : ℕ) (i : Fin m) :=
  (deriv f (f^[i.val] x))⁻¹

/-- The correction to the first column in row `i`. It uses all products
of positive length starting at time `i` and ending at or before time `m`. -/
def correction (f : ℝ → ℝ) (x : ℝ) (m : ℕ) (t : ℝ) (i : Fin m) :=
  C f (f^[i.val] x) (m - i.val + 1) t - 1

theorem correction_next (f : ℝ → ℝ) (x t : ℝ) (hk : k ≤ m) :
    1 + coordinate m k (correction f x m t) = C f (f^[k] x) (m - k + 1) t := by
  rcases hk.eq_or_lt with rfl | h
  · simp [coordinate_ge le_rfl]
  · rw [coordinate_lt h, correction]
    exact add_sub_cancel _ _

theorem correction_rec (hf : Differentiable ℝ f) (x t : ℝ) (i : Fin m) :
    correction f x m t i =
      t * weights f x m i * (1 + coordinate m (i.val + 1) (correction f x m t)) := by
  rw [correction_next f x t (Nat.succ_le_of_lt i.isLt), iterate_succ_apply',
    show m - (i.val + 1) + 1 = m - i.val by omega, correction, C_tail hf, weights]
  ring

/-- The first row after elimination, applied to an arbitrary variation.
Only the first coordinate is left, and its coefficient is `Q(t)`. -/
theorem first_row (hm : 0 < m) (f : ℝ → ℝ) (x t : ℝ) (h : Fin m → ℝ) :
    ((1 + firstColumn (correction f x m t)) *ᵥ h) ⟨0, hm⟩ =
      C f x (m + 1) t * coordinate m 0 h := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, firstColumn_apply,
    coordinate_lt hm, correction]
  simp only [Nat.sub_zero, iterate_zero_apply]
  ring

/-- A product expansion of the same first coefficient, in the indexing
where the summand with index `j` contains `j+1` derivatives. -/
theorem first_coefficient (hf : Differentiable ℝ f) (x : ℝ) (m : ℕ) (t : ℝ) :
    C f x (m + 1) t =
      1 + ∑ j ∈ Finset.range m, t ^ (j + 1) /
        ∏ i ∈ Finset.range (j + 1), deriv f (f^[i] x) := by
  rw [C, Finset.sum_range_succ', add_comm]
  simp [P_prod hf, div_eq_mul_inv, Finset.prod_inv_distrib]

/-- The pullback determinant is the polynomial of inverse derivatives.
No periodicity is needed for this identity of matrices. -/
theorem determinant (hf : Differentiable ℝ f) (hm : 0 < m) (x t : ℝ) :
    (1 - t • jacobian (weights f x m)).det = C f x (m + 1) t := by
  rw [elimination _ (correction f x m t) t (correction_rec hf x t), Matrix.det_mul,
    det_shift, one_mul, det_firstColumn hm, correction_next f x t (Nat.zero_le m)]
  simp

end RealPowers.Pullback
