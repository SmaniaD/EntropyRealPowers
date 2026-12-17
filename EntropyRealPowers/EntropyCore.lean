import EntropyRealPowers.Entropy
import EntropyRealPowers.LapCore

/-!
# Entropy on the interval between the first two critical images

For parameters between `-aStar ℓ` and zero, the bounded set and the
invariant interval joining the first two critical images have the same
entropy. We use the finite estimate proved in `LapCore`. Since the
lap counts of the smaller interval are nondecreasing with time, their
partial sums contribute at most a linear factor.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c : ℝ}

/-- An upper bound by twice a partial sum suffices to compare the
growth rates of positive nondecreasing counts. -/
theorem countGrowth_le_of_partial_sum {u v : ℕ → ℕ} (hv : Monotone v) (h₀ : 0 < v 0)
    (h : ∀ n, u n ≤ 2 * (1 + ∑ j ∈ Finset.range n, v j)) :
    countGrowth u ≤ countGrowth v := by
  apply countGrowth_le_of_linear (C := 3) (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsum := (Finset.range n).sum_le_card_nsmul v (v n)
    fun j hj ↦ hv (Finset.mem_range.mp hj).le
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hp : 1 ≤ v n := h₀.trans_le (hv (Nat.zero_le _))
  have h₁ : 1 ≤ n * v n := Nat.mul_pos hn hp
  have hle : u n ≤ v n * (1 + n * 3) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (v n)]
    have h' := (h n).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum 1))
    omega
  exact_mod_cast hle

/-- The final observation of Section 2. For `c ≥ -1` the entropy on
the bounded set is already zero. In the other case we can compare the
lap counts on the two nondegenerate intervals. -/
theorem entropy_eq_critical_interval (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c)
    (h₂ : c ≤ 0) : entropy ℓ c =
      topEntropy (family ℓ c) (Icc c (family ℓ c c)) := by
  have hs := critical_interval_subset_K hℓ h₁ h₂
  refine le_antisymm ?_ (topEntropy_mono _ hs)
  rcases lt_or_ge c (-1) with hc | hc
  · have hp := second_critical_pos hℓ hc
    have hz := hs (show (0 : ℝ) ∈ Icc c (family ℓ c c) from ⟨h₂, hp.le⟩)
    have hf := critical_interval_invariant hℓ h₁ h₂
    let p := familyCuts hℓ c (h₂.trans_lt hp)
    rw [entropy_eq_lapGrowth hℓ hz, p.topEntropy_eq_lapGrowth hf]
    apply countGrowth_le_of_partial_sum (p.lapCount_mono hf)
    · rw [lapCount_zero hℓ (h₂.trans_lt hp) hf]
      exact Nat.one_pos
    · exact fun n ↦ (lapCount_compare_critical_interval hℓ h₁ hc n).2
  · rw [entropy_eq_zero hℓ hc]
    exact topEntropy_nonneg _ _

end RealPowers
