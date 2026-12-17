import EntropyRealPowers.EntropyUpper
import EntropyRealPowers.EntropyLower
import EntropyRealPowers.EntropyGrowth

/-!
# The entropy formula for interval maps

This proves Proposition 2.2. We work on a nondegenerate closed interval
with a finite partition into laps. Continuity is required only on that
interval. We use Mathlib's topological entropy, and the counting
function refers to the maximal intervals of strict monotonicity of the
actual iterate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f : ℝ → ℝ} {s : Set ℝ} {a b ε : ℝ}

theorem separatedCount_mono (hs : IsCompact s) (hf : MapsTo f s s)
    (he : 0 < ε) : Monotone fun n ↦ separatedCount f s n ε := by
  intro m n hmn
  obtain ⟨t, ht, hcard⟩ := exists_max_separated hs hf m he
  have ht' : Separated f s n ε t := by
    refine ⟨ht.1, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, hd⟩ := ht.2 hx hy hxy
    exact ⟨i, hi.trans_le hmn, hd⟩
  exact hcard.symm.le.trans (ht'.card_le hs hf he)

/-- A finite comparison with a single counting function independent of
the scale. The linear factor can depend on the scale. -/
theorem topEntropy_le_countGrowth (hs : IsCompact s) (hs' : s.Nonempty)
    (hf : MapsTo f s s) (u : ℕ → ℕ)
    (h : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ n : ℕ,
      (separatedCount f s n ε : ℝ) ≤ (u n : ℝ) * (1 + n * C)) :
    topEntropy f s ≤ countGrowth u := by
  rw [topEntropy_eq_separated hs hs' hf]
  refine iSup₂_le fun ε he ↦ ?_
  obtain ⟨C, hC, hle⟩ := h ε he
  exact countGrowth_le_of_linear (u := fun n ↦ separatedCount f s n ε) hC
    (Eventually.of_forall hle)

namespace LapCuts

variable (p : LapCuts f a b)

include p

/-- An existing cut persists at all later iterates. -/
theorem lapCount_mono (hf : MapsTo f (Icc a b) (Icc a b)) :
    Monotone (lapCount f (Icc a b)) := by
  intro m n hmn
  rw [p.lapCount_eq hf, p.lapCount_eq hf]
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro x hx
  rw [p.mem_iterate_cuts hf] at hx ⊢
  obtain ⟨hx, j, hj, h⟩ := hx
  exact ⟨hx, j, hj.trans_le hmn, h⟩

theorem topEntropy_le_lapGrowth (hf : MapsTo f (Icc a b) (Icc a b)) :
    topEntropy f (Icc a b) ≤ countGrowth (lapCount f (Icc a b)) := by
  apply topEntropy_le_countGrowth isCompact_Icc (nonempty_Icc.mpr p.nondegenerate.le) hf
  intro ε he
  refine ⟨(b - a) / ε, div_nonneg (sub_nonneg.mpr p.nondegenerate.le) he.le, ?_⟩
  intro n
  rw [← mul_div_assoc]
  exact p.separatedCount_le hf n he

theorem lapGrowth_le_topEntropy (hf : MapsTo f (Icc a b) (Icc a b)) :
    countGrowth (lapCount f (Icc a b)) ≤ topEntropy f (Icc a b) := by
  apply countGrowth_le_of_block_comparisons (p.lapCount_mono hf) (topEntropy_nonneg _ _)
  intro q hq
  obtain ⟨ε, he, hbound⟩ := p.lapCount_le hf hq
  refine ⟨fun n ↦ separatedCount f (Icc a b) n ε, separatedCount_mono isCompact_Icc hf he,
    ?_, ?_⟩
  · rw [topEntropy_eq_separated isCompact_Icc (nonempty_Icc.mpr p.nondegenerate.le) hf]
    exact le_iSup₂ (f := fun ε _ ↦ separatedGrowth f (Icc a b) ε) ε he
  · intro n
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h := hbound (q*n)
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hq', Nat.ceil_natCast] at h
    exact h

/-- Proposition 2.2, the entropy formula. The right-hand side is the
upper limit of the normalized logarithms of the lap counts. -/
theorem topEntropy_eq_lapGrowth (hf : MapsTo f (Icc a b) (Icc a b)) :
    topEntropy f (Icc a b) = countGrowth (lapCount f (Icc a b)) :=
  le_antisymm (p.topEntropy_le_lapGrowth hf) (p.lapGrowth_le_topEntropy hf)

/-- The same statement in terms of Mathlib's unmodified entropy. -/
theorem coverEntropy_eq_lapGrowth (hf : MapsTo f (Icc a b) (Icc a b)) :
    Dynamics.coverEntropy f (Icc a b) = countGrowth (lapCount f (Icc a b)) :=
  (topEntropy_eq f (nonempty_Icc.mpr p.nondegenerate.le)).symm.trans
    (p.topEntropy_eq_lapGrowth hf)

end LapCuts

end RealPowers
