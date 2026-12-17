import EntropyRealPowers.Sums

/-!
# Differentiation in the parameter

We compute the derivative along any moving initial point. There are two
uses of this calculation in Section 1. At the critical value, the speed of
the initial point is one. Along the continuation of a preimage, the final
point is constant and its speed is zero. Comparing the two formulas gives
the derivative at a collision without differentiating an inverse iterate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The polynomial inequality of Theorem 1.3 at all critical returns. -/
def PositiveTransversality (ℓ : ℝ) : Prop :=
  ∀ (c : ℝ) (n : ℕ), FirstHit (family ℓ c) c n →
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < C (family ℓ c) c (n+1) t

variable {ℓ c a : ℝ} {n : ℕ} {y : ℝ → ℝ}

/-- At each step the addition of the parameter contributes one to the
derivative. After factoring out the spatial derivative, this contribution
is exactly the next inverse derivative in the sum. -/
theorem param_deriv (hℓ : 1 < ℓ) (hy : HasDerivAt y a c)
    (h : Regular (family ℓ c) (y c) n) :
    HasDerivAt (fun u ↦ (family ℓ u)^[n] (y u))
      (deriv ((family ℓ c)^[n]) (y c) * (a - 1 + C (family ℓ c) (y c) (n+1) 1)) c := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    have hf := family_differentiable hℓ c
    have hu := ih (h.mono (Nat.le_succ n))
    have step := (hasDerivAt_abs_rpow ((family ℓ c)^[n] (y c)) hℓ).comp_of_eq c hu rfl
    simp only [iterate_succ_apply' (family ℓ _) n]
    apply (step.add (hasDerivAt_id' c)).congr_deriv
    rw [C_succ _ _ (n+1), one_pow, one_mul, ← family_deriv hℓ c, ← add_assoc,
      mul_add _ _ (P _ _ (n+1)),
      h.mul_P hf, deriv_iterate_succ hf]
    ring

/-- Equation (1.3), before proving its sign. The change of time from
`n+1` to `n` comes from starting the spatial derivative at the critical
value. -/
theorem critical_ratio (hℓ : 1 < ℓ) (h : FirstHit (family ℓ c) c n) :
    deriv (fun u ↦ (family ℓ u)^[n+1] 0) c / deriv ((family ℓ c)^[n]) c =
      C (family ℓ c) c (n+1) 1 := by
  have hreg := h.regular hℓ
  have hu := param_deriv hℓ (hasDerivAt_id' c) hreg
  simp only [iterate_succ_apply, family_zero hℓ]
  rw [hu.deriv, sub_self, zero_add, mul_div_cancel_left₀ _ (hreg.deriv_ne
    (family_differentiable hℓ c))]

theorem PositiveTransversality.ratio (h : PositiveTransversality ℓ) (hℓ : 1 < ℓ) :
    Transversality ℓ := by
  intro c n hn
  rw [critical_ratio hℓ hn]
  exact h c n hn 1 (right_mem_Icc.mpr zero_le_one)

/-- The orbit of the moving initial point ends at a fixed point of the
real line, here the number zero. Its parameter derivative therefore vanishes. -/
theorem branch_velocity (hℓ : 1 < ℓ) (hy : HasDerivAt y a c)
    (h : FirstHit (family ℓ c) (y c) n)
    (he : ∀ᶠ u in 𝓝 c, (family ℓ u)^[n] (y u) = 0) :
    1 - a = C (family ℓ c) (y c) (n+1) 1 := by
  have reg := h.regular hℓ
  have hz := (param_deriv hℓ hy reg).unique
    ((hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq he)
  have := (mul_eq_zero.mp hz).resolve_left (reg.deriv_ne (family_differentiable hℓ c))
  linarith

/-- Equation (1.1). Here `y c = c` specifies the collision. -/
theorem collision (hℓ : 1 < ℓ) (hy : HasDerivAt y a c)
    (h : FirstHit (family ℓ c) (y c) n)
    (he : ∀ᶠ u in 𝓝 c, (family ℓ u)^[n] (y u) = 0) (hc : y c = c) :
    1 - a = deriv (fun u ↦ (family ℓ u)^[n+1] 0) c / deriv ((family ℓ c)^[n]) c := by
  rw [branch_velocity hℓ hy h he, hc]
  rw [hc] at h
  exact (critical_ratio hℓ h).symm

/-- Equation (1.8). In the translated coordinate we differentiate the
distance to the moving critical value. -/
theorem distance_derivative (hℓ : 1 < ℓ) (hy : DifferentiableAt ℝ y c)
    (h : FirstHit (family ℓ c) (y c) n)
    (he : ∀ᶠ u in 𝓝 c, (family ℓ u)^[n] (y u) = 0) :
    HasDerivAt (fun u ↦ y u - u) (-C (T ℓ c) (y c - c) (n+1) 1) c := by
  apply (hy.hasDerivAt.sub (hasDerivAt_id' c)).congr_deriv
  rw [C_translate hℓ, sub_add_cancel, ← branch_velocity hℓ hy.hasDerivAt h he, neg_sub]

end RealPowers
