import EntropyRealPowers.Products

/-!
# The sums K and H of Section 5

The letter `K` is already used for the bounded-orbit set. Here `curv f x n`
is the sum denoted by K on the segment from `x` to `f^[n] x`. A summand
at time `i` uses the inverse derivative of the *remaining* segment.
The version `H` in logarithmic coordinates has a continuous extension to
a zero endpoint. We build the extension into the definition, by splitting
off the last step, so that the value one follows also in the critical case.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The sum of the logarithmic derivatives of the points along the
inverse segment, with respect to its endpoint. -/
def curv (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc 0 n, P f (f^[i] x) (n-i) / f^[i] x

/-- The logarithmic-coordinate version, with its value at a critical
last step specified by the extended product `Py`. -/
def H (f : ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + curv f x n * Py f (f^[n] x) 1

variable {f : ℝ → ℝ} {ℓ c x : ℝ} {n m : ℕ}

@[simp] theorem curv_zero (f : ℝ → ℝ) (x : ℝ) : curv f x 0 = 0 := by
  simp [curv]

@[simp] theorem H_zero (f : ℝ → ℝ) (x : ℝ) : H f x 0 = 0 := rfl

@[simp] theorem H_one (f : ℝ → ℝ) (x : ℝ) : H f x 1 = 1 := by
  simp [H]

theorem curv_succ (hf : Differentiable ℝ f) (x : ℝ) (n : ℕ) :
    curv f x (n+1) = curv f x n * P f (f^[n] x) 1 + 1 / f^[n+1] x := by
  unfold curv
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), Nat.sub_self, P_zero, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle := (Finset.mem_Ioc.mp hi).2
  rw [show n+1-i = (n-i)+1 by omega, P_add hf, ← iterate_add_apply,
    Nat.sub_add_cancel hle, div_mul_eq_mul_div]

theorem curv_one (hf : Differentiable ℝ f) (x : ℝ) :
    curv f x 1 = 1 / f x := by
  simpa using curv_succ hf x 0

/-- Split the logarithmic derivative when a segment is followed by a
second segment. The earlier contribution acquires the signed inverse
derivative of the second segment. -/
theorem curv_add (hf : Differentiable ℝ f) (x : ℝ) (n m : ℕ) :
    curv f x (n+m) = curv f (f^[n] x) m + P f (f^[n] x) m * curv f x n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, curv_succ hf, ih, curv_succ hf (f^[n] x),
      P_add hf (f^[n] x) m 1, ← iterate_add_apply, Nat.add_comm m n,
      ← iterate_add_apply, Nat.add_comm (m+1) n, ← Nat.add_assoc]
    ring

theorem H_eq (hf : Differentiable ℝ f) (hy : f^[n] x ≠ 0) :
    H f x n = f^[n] x * curv f x n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [H, curv_succ hf, Py, iterate_one, ← iterate_succ_apply' f, mul_add,
      mul_one_div, div_self hy]
    ring

theorem H_of_hit (hn : 0 < n) (hy : f^[n] x = 0) : H f x n = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [H, Py, iterate_one, ← iterate_succ_apply' f, hy, mul_zero, mul_zero, add_zero]

/-- The second identity of (5.8). It remains valid if the final point
is zero. Only the intermediate point at the cut must be nonzero. -/
theorem H_add (hf : Differentiable ℝ f) (hx : f^[n] x ≠ 0) (hm : 0 < m) :
    H f x (n+m) = H f (f^[n] x) m + Py f (f^[n] x) m / f^[n] x * H f x n := by
  have he : f^[m] (f^[n] x) = f^[n+m] x := by
    rw [← iterate_add_apply, Nat.add_comm]
  by_cases hy : f^[n+m] x = 0
  · have ht := he.trans hy
    rw [H_of_hit (by omega) hy, H_of_hit hm ht, Py_zero_of_hit ht]
    simp
  · have ht : f^[m] (f^[n] x) ≠ 0 := he ▸ hy
    rw [H_eq hf hy, H_eq hf ht, H_eq hf hx, curv_add hf, Py, he]
    field_simp

/-- Earlier steps have nonzero derivatives precisely when their images
avoid zero. This equivalence lets us pass from geometry to calculus. -/
theorem Regular.image_pos (h : Regular (T ℓ c) x n) (hℓ : 1 < ℓ)
    {i : ℕ} (hi : 0 < i) (hle : i ≤ n) : 0 < (T ℓ c)^[i] x := by
  cases i with
  | zero => omega
  | succ i => rw [iterate_succ_apply']; exact (T_deriv_ne_iff hℓ).mp (h i hle)

theorem Regular.end_pos (h : Regular (T ℓ c) x n) (hℓ : 1 < ℓ) (hn : 0 < n) :
    0 < (T ℓ c)^[n] x := h.image_pos hℓ hn le_rfl

/-- Formula (5.7) for a regular segment. In the second contribution to
the product rule the initial product cancels its forward derivative.
The remaining expression is exactly the recursion for K. -/
theorem P_hasDerivAt (hℓ : 1 < ℓ) (h : Regular (T ℓ c) x n) :
    HasDerivAt (fun s ↦ P (T ℓ c) s n) (-delta ℓ * curv (T ℓ c) x n) x := by
  induction n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hf := T_differentiable hℓ c
    have h' := h.mono (Nat.le_succ n)
    have he := T_inv_hasDerivAt hℓ ((T_deriv_ne_iff hℓ).mp (h n (Nat.lt_succ_self _)))
    have hd := he.comp x (hf.iterate n x).hasDerivAt
    simp only [P_succ hf]
    apply ((ih h').fun_mul hd).congr_deriv
    simp only [comp_apply, curv_succ hf, P_one, iterate_succ_apply']
    rw [mul_left_comm (P (T ℓ c) x n), h'.P_mul hf]
    ring

/-- For the product with the endpoint we may stop one step earlier.
Thus the proof covers a critical landing as well. -/
theorem Py_hasDerivAt (hℓ : 1 < ℓ) (h : Regular (T ℓ c) x n) :
    HasDerivAt (fun s ↦ Py (T ℓ c) s (n+1)) (1 - delta ℓ * H (T ℓ c) x (n+1)) x := by
  have hf := T_differentiable hℓ c
  simp only [Py_succ hℓ]
  apply (((P_hasDerivAt hℓ h).const_mul (alpha ℓ)).fun_mul
    ((hf.iterate n x).hasDerivAt.add_const c)).congr_deriv
  rw [H, Py_succ hℓ, P_zero, iterate_zero_apply, mul_assoc (alpha ℓ) (P _ _ _),
    h.P_mul hf, delta]
  ring

theorem L_hasDerivAt (hℓ : 1 < ℓ) (h : Regular (T ℓ c) x n) (t : ℝ) :
    HasDerivAt (fun s ↦ L (T ℓ c) s (n+1) t)
      (1 - t^(n+1) + delta ℓ * t^(n+1) * H (T ℓ c) x (n+1)) x := by
  apply ((hasDerivAt_id' x).sub ((Py_hasDerivAt hℓ h).const_mul (t^(n+1)))).congr_deriv
  ring

/-- The derivative of the finite sum before grouping by its minima. -/
theorem C_hasDerivAt (hℓ : 1 < ℓ) (h : ∀ j < n, Regular (T ℓ c) x j) (t : ℝ) :
    HasDerivAt (fun s ↦ C (T ℓ c) s n t)
      (-delta ℓ * ∑ j ∈ Finset.range n, t^j * curv (T ℓ c) x j) x := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun j s ↦ t^j * P (T ℓ c) s j)
    (A' := fun j ↦ t^j * (-delta ℓ * curv (T ℓ c) x j))
    (fun j hj ↦ (P_hasDerivAt hℓ (h j (Finset.mem_range.mp hj))).const_mul _)
  apply hsum.congr_deriv
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end RealPowers
