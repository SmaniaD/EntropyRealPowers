import EntropyRealPowers.HistoricalPullbackDerivative
import EntropyRealPowers.CriticalPeriod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Tsujii's pullback and the sign of the transversality polynomial

Here `m + 1` is the least period of zero, with `m > 0`. The preceding
files give the fixed point and the Fréchet derivative of the pullback,
and compute the determinant by eliminating the superdiagonal.

We prove that positivity of the polynomial on `[0,1]` is equivalent to
the absence of real eigenvalues at least one. In one direction we need
the intermediate value theorem and the normalization `Q(0) = 1`. In the
other we simply evaluate the polynomial at the reciprocal eigenvalue.
The analytic transversality theorem thus gives the spectral conclusion
for every real order greater than one.
-/

open Function Matrix Set
noncomputable section

namespace RealPowers.Pullback

variable {ℓ c t : ℝ} {m : ℕ}

/-- The transversality polynomial, with the term at time `m` included. -/
def Q (ℓ c : ℝ) (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (m + 1), t ^ j / deriv ((family ℓ c)^[j]) c

/-- The derivative is taken at the vector of critical images. -/
def DΦ (ℓ c : ℝ) (m : ℕ) : Module.End ℝ (Fin m → ℝ) :=
  (fderiv ℝ (Φ ℓ c m) (point ℓ c m)).toLinearMap

theorem Q_eq_C (ℓ c : ℝ) (m : ℕ) : Q ℓ c m = C (family ℓ c) c (m + 1) := by
  funext t
  simp only [Q, C, P, div_eq_mul_inv]

theorem Q_zero (hℓ : 1 < ℓ) (c : ℝ) (m : ℕ) : Q ℓ c m 0 = 1 := by
  rw [Q_eq_C, C_tail (family_differentiable hℓ c)]
  simp

/-- Expansion of the first coefficient after elimination. An index
`j` in the sum corresponds to the product of the first `j+1` derivatives. -/
theorem Q_products (hℓ : 1 < ℓ) (c : ℝ) (m : ℕ) (t : ℝ) :
    Q ℓ c m t = 1 + ∑ j ∈ Finset.range m, t ^ (j + 1) /
      ∏ i ∈ Finset.range (j + 1), deriv (family ℓ c) ((family ℓ c)^[i + 1] 0) := by
  rw [Q_eq_C, first_coefficient (family_differentiable hℓ c)]
  simp only [iterate_succ_apply, family_zero hℓ]

/-- The first row of the matrix after the row operations. Its value
on a variation `h` is `Q(t) h₁`, where `h₁` is the first moving coordinate. -/
theorem first_row_Q (hm : 0 < m) (ℓ c t : ℝ) (h : Fin m → ℝ) :
    ((1 + firstColumn (correction (family ℓ c) c m t)) *ᵥ h) ⟨0, hm⟩ =
      Q ℓ c m t * coordinate m 0 h := by
  rw [first_row hm, Q_eq_C]

/-- Deleting the first row and column leaves the identity. In fact every
column after the first is the corresponding column of the identity. -/
theorem remaining_columns (v : Fin m → ℝ) (i j : Fin m) (hj : 0 < j.val) :
    (1 + firstColumn v) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  rw [Matrix.add_apply, firstColumn, Matrix.of_apply, ite_eq_right hj.ne, add_zero]

/-- The determinant identity for the Fréchet derivative of the pullback. -/
theorem det_DΦ (hℓ : 1 < ℓ) (hm : 0 < m) (hp : minimalPeriod (family ℓ c) 0 = m + 1)
    (t : ℝ) : LinearMap.det (1 - t • DΦ ℓ c m) = Q ℓ c m t := by
  have hh := (firstHit_iff_minimalPeriod hℓ).mpr hp
  rw [← LinearMap.det_toMatrix', map_sub, LinearMap.toMatrix'_one, map_smul,
    DΦ, matrix_fderiv hℓ hh, determinant (family_differentiable hℓ c) hm, Q_eq_C]

/-- For nonzero `t` the kernel is the eigenspace for `1/t`. This gives
both implications without any assumption about the signs of the weights. -/
theorem zero_iff_eigenvalue (hℓ : 1 < ℓ) (hm : 0 < m)
    (hp : minimalPeriod (family ℓ c) 0 = m + 1) (ht : t ≠ 0) :
    Q ℓ c m t = 0 ↔ (DΦ ℓ c m).HasEigenvalue t⁻¹ := by
  have he : LinearMap.ker (1 - t • DΦ ℓ c m) = (DΦ ℓ c m).eigenspace t⁻¹ := by
    ext h
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, LinearMap.sub_apply,
      one_apply_eq_self, LinearMap.smul_apply, sub_eq_zero, eq_inv_smul_iff₀ ht, eq_comm]
  rw [← det_DΦ hℓ hm hp, LinearMap.det_eq_zero_iff_ker_ne_bot, he, Module.End.hasEigenvalue_iff]

/-- A zero in `(0,1]` would produce a real eigenvalue at least one. -/
theorem eigenvalue_of_zero (hℓ : 1 < ℓ) (hm : 0 < m)
    (hp : minimalPeriod (family ℓ c) 0 = m + 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hz : Q ℓ c m t = 0) : 1 ≤ t⁻¹ ∧ (DΦ ℓ c m).HasEigenvalue t⁻¹ :=
  ⟨(one_le_inv₀ ht.1).mpr ht.2, (zero_iff_eigenvalue hℓ hm hp ht.1.ne').mp hz⟩

/-- The spectral criterion for positive transversality. The reverse
direction uses the sign at zero to rule out a change of sign. -/
theorem positive_iff_no_eigenvalue (hℓ : 1 < ℓ) (hm : 0 < m)
    (hp : minimalPeriod (family ℓ c) 0 = m + 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < Q ℓ c m t) ↔
      ∀ r : ℝ, 1 ≤ r → ¬ (DΦ ℓ c m).HasEigenvalue r := by
  constructor
  · intro h r hr he
    have hi := inv_pos.mpr (zero_lt_one.trans_le hr)
    have hz := (zero_iff_eigenvalue hℓ hm hp hi.ne').mpr (by rwa [inv_inv])
    exact (h r⁻¹ ⟨hi.le, inv_le_one_of_one_le₀ hr⟩).ne' hz
  · intro h t ht
    by_contra! hn
    have hc : Continuous (Q ℓ c m) := by
      rw [Q_eq_C]
      exact C_continuous_weight _ _ _
    have hzero := Q_zero hℓ c m
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' ht.1 hc.continuousOn
      (show (0 : ℝ) ∈ Icc (Q ℓ c m t) (Q ℓ c m 0) from ⟨hn, by rw [hzero]; exact zero_le_one⟩)
    have hu' : 0 < u := hu.1.lt_of_ne (by
      intro he
      rw [← he, hzero] at hz
      exact one_ne_zero hz)
    obtain ⟨hr, he⟩ := eigenvalue_of_zero hℓ hm hp ⟨hu', hu.2.trans ht.2⟩ hz
    exact h _ hr he

/-- The analytic theorem rules out all real eigenvalues at least one,
for every real critical order greater than one. -/
theorem no_real_eigenvalue_ge_one (hℓ : 1 < ℓ) (hm : 0 < m)
    (hp : minimalPeriod (family ℓ c) 0 = m + 1) (r : ℝ) (hr : 1 ≤ r) :
    ¬ (DΦ ℓ c m).HasEigenvalue r :=
  (positive_iff_no_eigenvalue hℓ hm hp).mp
    (transversality_at_period hℓ (Nat.succ_pos m) hp).2.1 r hr

end RealPowers.Pullback
