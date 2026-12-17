import EntropyRealPowers.EntropyEscape
import EntropyRealPowers.LapConstants

/-!
# Monotonicity of entropy for real powers

This is the deduction of Theorem 1.1 from positive transversality.
We first identify the entropy with the growth of the lap counts on
the connectedness interval. The numbers of laps at its left endpoint
give entropy `log 2`. To the left of this endpoint the gap argument
gives the same value. On the right, the lap counts grow at most
linearly, until the bounded set disappears altogether.

Only the comparison inside the connectedness interval needs the
transversality hypothesis. It enters through persistence of the lists
of signs of first visits.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c : ℝ}

/-- Entropy of the real power map on its bounded orbits. This is
Mathlib's cover entropy with value zero for an empty bounded set. -/
def entropy (ℓ c : ℝ) : EReal := topEntropy (family ℓ c) (K ℓ c)

theorem entropy_nonneg (ℓ c : ℝ) : 0 ≤ entropy ℓ c := topEntropy_nonneg _ _

theorem entropy_le_log_two (hℓ : 1 < ℓ) (c : ℝ) :
    entropy ℓ c ≤ ↑(Real.log 2) := topEntropy_K_le_log_two hℓ c

/-- The formula applies also at both boundary parameters. -/
theorem entropy_eq_lapGrowth (hℓ : 1 < ℓ) (hz : 0 ∈ K ℓ c) :
    entropy ℓ c = countGrowth (lapCount (family ℓ c) (K ℓ c)) := by
  obtain ⟨hc, hc'⟩ := (zero_mem_K_iff hℓ c).mp hz
  obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc'
  have bp := (cusp_pos hℓ).trans_le hb
  have hf := K_invariant ℓ c
  unfold entropy
  rw [K_eq_interval hℓ hc hb he] at hf ⊢
  exact (familyCuts hℓ c ((neg_neg_of_pos bp).trans bp)).topEntropy_eq_lapGrowth hf

/-- The constant part at the left. At the boundary itself the
separation gap closes, so we use the exact lap counts there. -/
theorem entropy_eq_log_two (hℓ : 1 < ℓ) (hc : c ≤ -aStar ℓ) :
    entropy ℓ c = ↑(Real.log 2) := by
  rcases hc.eq_or_lt with rfl | h
  · have hz := (zero_mem_K_iff hℓ (-aStar ℓ)).mpr
      ⟨le_rfl, (neg_neg_of_pos (aStar_pos hℓ)).le.trans (cPlus_pos hℓ).le⟩
    rw [entropy_eq_lapGrowth hℓ hz, funext (lapCount_boundary hℓ)]
    exact countGrowth_two_pow
  · exact topEntropy_K_of_lt_boundary hℓ h

/-- The constant part at the right. The parameter `-1` is included,
even though one inverse branch reaches the critical value there. -/
theorem entropy_eq_zero (hℓ : 1 < ℓ) (hc : -1 ≤ c) : entropy ℓ c = 0 := by
  rcases le_or_gt c (cPlus ℓ) with hc' | hc'
  · have hz := (zero_mem_K_iff hℓ c).mpr
      ⟨(neg_le_neg (aStar_gt_one hℓ).le).trans hc, hc'⟩
    refine le_antisymm ?_ (entropy_nonneg _ _)
    rw [entropy_eq_lapGrowth hℓ hz, ← countGrowth_const (k := 2) (by decide)]
    apply countGrowth_le_of_linear (C := 1) zero_le_one
    filter_upwards [eventually_gt_atTop 0] with n hn
    rcases lt_or_ge c 0 with h | h
    · rw [lapCount_eq_two_mul hℓ hc h hn, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · rw [lapCount_eq_two_of_nonneg hℓ h hc' hn, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [entropy, K_empty_of_gt_cPlus hℓ hc', topEntropy_empty]

theorem entropy_antitoneOn_of_transversality (hℓ : 1 < ℓ) (ht : Transversality ℓ) :
    AntitoneOn (entropy ℓ) (Icc (-aStar ℓ) (cPlus ℓ)) := by
  intro c₁ h₁ c₂ h₂ hle
  rw [entropy_eq_lapGrowth hℓ ((zero_mem_K_iff hℓ c₁).mpr h₁),
    entropy_eq_lapGrowth hℓ ((zero_mem_K_iff hℓ c₂).mpr h₂)]
  exact countGrowth_mono fun n ↦ lapCount_antitone_of_transversality hℓ ht n h₁ h₂ hle

/-- Monotonicity on the whole parameter line. The comparison with the
constant ranges uses the universal bounds on entropy. -/
theorem entropy_antitone_of_transversality (hℓ : 1 < ℓ) (ht : Transversality ℓ) :
    Antitone (entropy ℓ) := by
  intro c₁ c₂ hle
  rcases le_or_gt c₁ (-aStar ℓ) with h₁ | h₁
  · rw [entropy_eq_log_two hℓ h₁]
    exact entropy_le_log_two hℓ _
  rcases le_or_gt (-1 : ℝ) c₂ with h₂ | h₂
  · rw [entropy_eq_zero hℓ h₂]
    exact entropy_nonneg _ _
  have h₂' : c₂ ≤ cPlus ℓ := (h₂.trans (by linarith [cPlus_pos hℓ])).le
  exact entropy_antitoneOn_of_transversality hℓ ht
    ⟨h₁.le, hle.trans h₂'⟩ ⟨h₁.le.trans hle, h₂'⟩ hle

/-- All conclusions of Theorem 1.1 under the transversality inequality
at every first return of the critical point. -/
theorem monotonicity_of_entropy_of_transversality (hℓ : 1 < ℓ) (ht : Transversality ℓ) :
    Antitone (entropy ℓ) ∧
    (∀ c ≤ -aStar ℓ, entropy ℓ c = ↑(Real.log 2)) ∧
    (∀ c ≥ (-1 : ℝ), entropy ℓ c = 0) ∧
    (∀ n : ℕ, 0 < n → AntitoneOn (fun c ↦ lapCount (family ℓ c) (K ℓ c) n)
      (Icc (-aStar ℓ) (cPlus ℓ))) :=
  ⟨entropy_antitone_of_transversality hℓ ht, fun _ ↦ entropy_eq_log_two hℓ,
    fun _ ↦ entropy_eq_zero hℓ, fun n _ ↦ lapCount_antitone_of_transversality hℓ ht n⟩

end RealPowers
