import EntropyRealPowers.LogTangent

/-!
# The logarithmic tangent estimates in terms of ordinary derivatives

Let the minimum be one and write the other endpoint as `Y = exp (2*u)`.
In the proof of Lemma 16.1 we use `LogBounds` with positive denominators
cleared. Here we recover the ordinary derivatives of the inverse and
the two equivalent expressions for the lower bound on its coefficient.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

open Real Displacement

variable {D : Model} {V : Word} {x u Y : ℝ}

/-- The logarithmic derivative of the speed with respect to log x.
The derivative in this formula is taken in the ordinary coordinate. -/
theorem Domain.log_coefficient (hx : D.Domain V x) (hw : V ≠ []) :
    1 + x * (deriv (deriv (D.g V)) x / deriv (D.g V) x) = 1 - D.δ * D.Hval V x := by
  rw [← nonlinearity, hx.N_eq, hx.H_eq hw]
  ring

/-- Lemma 16.1 for a branch on [1,Y]. The interval property of the
domain of an inverse word allows us to check just the two endpoints. -/
theorem Domain.tangent_estimates (hx : D.Domain V 1) (hy : D.Domain V Y)
    (hw : V ≠ []) (hu : 0 < u) (he : Y = exp (2*u)) :
    let f := D.g V
    let c := 1 + deriv (deriv f) 1 / deriv f 1
    let T := A D.α u - c * B D.α u
    0 < T ∧ |deriv f 1| / T^2 ≤ Y * |deriv f Y| ∧
    2 * B D.α u * |deriv f 1| / T ≤ |f Y - f 1| ∧
    |f Y - f 1| ≤ 2 * B D.α u * sqrt (|deriv f 1| * (Y * |deriv f Y|)) ∧
    (c * A D.α u - D.α^2 * B D.α u) / T ≤
      1 + Y * (deriv (deriv f) Y / deriv f Y) := by
  have h := two_tangents hx hy hw hu (by rwa [one_mul])
  rw [one_mul] at h
  have hc := hx.log_coefficient hw
  rw [one_mul] at hc
  dsimp only
  rw [hc, hy.log_coefficient hw, hx.deriv_g, hy.deriv_g]
  exact ⟨h.pos, (div_le_iff₀ (sq_pos_of_pos h.pos)).mpr h.deriv,
    (div_le_iff₀ h.pos).mpr h.lower,
    h.upper D.α_pos hu (abs_nonneg _) (mul_nonneg (hy.pos hw).le (abs_nonneg _)),
    (div_le_iff₀ h.pos).mpr h.coefficient⟩

/-- The last estimate in Lemma 16.1. The domain condition at the negative
signed argument is equivalent to admissibility of the word with its last
letter reversed. The first equality explains why the same factor occurs
both in the bound for c and in the bound for the tangent denominator. -/
theorem Domain.opposite_estimates (hx : D.Domain V 1) (hw : V ≠ [])
    (hu : 0 < u) (he : Y = exp (2*u))
    (hd : D.SignedDomain V (-(Y^D.α))) (hh : 0 ≤ D.Hval (flipLast V) Y) :
    let c := 1 + deriv (deriv (D.g V)) 1 / deriv (D.g V) 1
    let Z := A D.α u + D.α^2 * B D.α u
    D.α * ((1+D.α)*Y^D.α - D.δ) / ((1+D.α)*Y^D.α + D.δ) =
      D.α^2 * (A D.α u + B D.α u) / Z ∧
    D.α^2 * (A D.α u + B D.α u) / Z ≤ c ∧
    A D.α u - c * B D.α u ≤ 1 / Z := by
  have he' : Y = 1 * exp (2*u) := by rwa [one_mul]
  have hy := (D.signedDomain_neg_root hw (he.symm ▸ exp_pos _)).mp hd
  have hr := (log_interval hx hw hu he').opposite_ratio
  rw [one_rpow, mul_one] at hr
  have hc := hx.log_coefficient hw
  rw [one_mul] at hc
  dsimp only
  rw [hc]
  exact ⟨hr, opposite_tangent hx hy hw hu he' hh⟩

end Model

end RealPowers
