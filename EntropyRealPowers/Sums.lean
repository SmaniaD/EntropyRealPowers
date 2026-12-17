import EntropyRealPowers.Orbit

/-!
# Products and sums along finite segments

A segment is specified by its starting point and its length. For instance,
at time `i` we start at `f^[i] x` and use length `j-i`. This allows us to
split a segment without introducing a second orbit or proving a separate
change-of-indices lemma each time.

The inverse derivative has its geometric meaning only on regular segments.
Lean assigns zero to the inverse of zero. We will only use this convention
inside the product with the terminal point, for which we prove the continuous
extension in the calculus of first returns.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The signed inverse derivative of the segment of length `j` from `x`. -/
def P (f : ℝ → ℝ) (x : ℝ) (j : ℕ) : ℝ := (deriv (f^[j]) x)⁻¹

/-- The last term uses time `d-1`. No inverse derivative at time `d` occurs. -/
def C (f : ℝ → ℝ) (x : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, t ^ j * P f x j

variable {f : ℝ → ℝ} {x ℓ c : ℝ} {m n : ℕ}

@[simp] theorem P_zero (f : ℝ → ℝ) (x : ℝ) : P f x 0 = 1 := by
  simp [P]

theorem P_one (f : ℝ → ℝ) (x : ℝ) : P f x 1 = (deriv f x)⁻¹ := by
  rw [P, iterate_one]

theorem P_add (hf : Differentiable ℝ f) (x : ℝ) (n m : ℕ) :
    P f x (n+m) = P f x n * P f (f^[n] x) m := by
  rw [P, deriv_iterate_add hf, mul_inv, P, P]

theorem P_succ (hf : Differentiable ℝ f) (x : ℝ) (n : ℕ) :
    P f x (n+1) = P f x n * (deriv f (f^[n] x))⁻¹ := by
  rw [P_add hf, P_one]

theorem P_prod (hf : Differentiable ℝ f) (x : ℝ) (n : ℕ) :
    P f x n = ∏ i ∈ Finset.range n, (deriv f (f^[i] x))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [P_succ hf, ih, Finset.prod_range_succ]

theorem Regular.P_ne (h : Regular f x n) (hf : Differentiable ℝ f) : P f x n ≠ 0 :=
  inv_ne_zero (h.deriv_ne hf)

theorem Regular.P_mul (h : Regular f x n) (hf : Differentiable ℝ f) :
    P f x n * deriv (f^[n]) x = 1 :=
  inv_mul_cancel₀ (h.deriv_ne hf)

theorem Regular.mul_P (h : Regular f x n) (hf : Differentiable ℝ f) :
    deriv (f^[n]) x * P f x n = 1 :=
  mul_inv_cancel₀ (h.deriv_ne hf)

theorem Regular.tail (h : Regular f x (n+m)) : Regular f (f^[n] x) m := by
  intro i hi
  rw [← iterate_add_apply]
  exact h _ (by omega)

@[simp] theorem C_zero (f : ℝ → ℝ) (x t : ℝ) : C f x 0 t = 0 := by
  simp [C]

@[simp] theorem C_one (f : ℝ → ℝ) (x t : ℝ) : C f x 1 t = 1 := by
  simp [C]

theorem C_succ (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (t : ℝ) :
    C f x (n+1) t = C f x n t + t^n * P f x n :=
  Finset.sum_range_succ _ _

theorem C_add (hf : Differentiable ℝ f) (x : ℝ) (n m : ℕ) (t : ℝ) :
    C f x (n+m) t = C f x n t + t^n * P f x n * C f (f^[n] x) m t := by
  unfold C
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, P_add hf]
  ring

theorem C_tail (hf : Differentiable ℝ f) (x : ℝ) (n : ℕ) (t : ℝ) :
    C f x (n+1) t = 1 + t * (deriv f x)⁻¹ * C f (f x) n t := by
  rw [Nat.add_comm, C_add hf, C_one, pow_one, P_one, iterate_one]

theorem C_translate (hℓ : 1 < ℓ) (c z : ℝ) (n : ℕ) (t : ℝ) :
    C (T ℓ c) z n t = C (family ℓ c) (z+c) n t := by
  simp only [C, P, T_deriv_iterate hℓ]

theorem C_at_zero (hℓ : 1 < ℓ) (c : ℝ) (n : ℕ) (t : ℝ) :
    C (T ℓ c) 0 n t = C (family ℓ c) c n t := by
  rw [C_translate hℓ, zero_add]

theorem C_continuous_weight (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    Continuous (C f x n) := by
  unfold C
  exact continuous_finsetSum _ fun i _ ↦ (continuous_id.pow _).mul continuous_const

end RealPowers
