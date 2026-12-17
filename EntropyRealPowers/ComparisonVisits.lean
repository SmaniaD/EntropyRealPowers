import EntropyRealPowers.SpaceLanding
import EntropyRealPowers.Entry

/-!
# The backward list of visits for the comparison

For each prefix we keep its word and its exact point on the backward
list. The H of that word is evaluated at the corresponding point.
At index zero this is the H of A at one. At index j the prefix is
the entry word. Consecutive indices are linked by the split formula.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

/-- Record the two realizations obtained by removing j copies of
the increasing inverse from the right of A. -/
structure VisitList (D : Model) (m : ℕ) (C A B : Word) (v : ℝ) (j : ℕ) : Prop
    extends D.Comparison m C A v where
  entry : EntryWord C B
  word : A = B ++ turns (flipLast C) j

/-- Signed argument at each stage in the list. -/
def visitArg (D : Model) (C : Word) (i : ℕ) := (D.turnPoint C 1 i)^D.α

/-- Prefix and value of H at index i on the backward list. -/
def visitPrefix (C B : Word) (j i : ℕ) := B ++ turns (flipLast C) (j-i)

def visitH (D : Model) (C B : Word) (j i : ℕ) :=
  D.Hval (visitPrefix C B j i) (D.turnPoint C 1 i)

@[simp] theorem visitArg_zero (D : Model) (C : Word) : D.visitArg C 0 = 1 := by
  simp [visitArg]

theorem Comparison.decompose (h : D.Comparison m C A v) :
    ∃ B : Word, ∃ j : ℕ, D.VisitList m C A B v j := by
  have ha : A ≠ [] := by
    rintro rfl
    exact (lt_irrefl _ h.start)
  obtain ⟨B,j,hb,he⟩ := exists_entry_word h.cycle.nonempty ha
  exact ⟨B,j,h,hb,he⟩

namespace VisitList

variable (h : D.VisitList m C A B v j)
include h

theorem entry_length : B.length ≤ m := by
  have hl := h.length
  rw [h.word, List.length_append] at hl
  omega

theorem first :
    D.Segment B (D.g A 1) (D.turnPoint C 1 j) ∧
      D.High (D.g A 1) B.length (D.partner C 1) := by
  refine h.negCycle.entry_prefix h.entry ?_ ⟨le_rfl,h.negCycle.lt_partner⟩ ?_
  · rw [← h.word]
    exact h.domain.toSegment
  · rw [← h.word]
    exact h.high

theorem other_first :
    D.Segment B (D.g A v) (D.turnPoint C v j) ∧
      D.High (D.g A v) B.length (D.partner C 1) := by
  refine h.negCycle.entry_prefix h.entry ?_ h.v_mem ?_
  · rw [← h.word]
    exact h.other.toSegment
  · rw [← h.word]
    exact h.other_high

theorem other_point :
    D.turnPoint C 1 j < D.turnPoint C v j ∧ D.turnPoint C v j < D.turnPoint C 1 (j+1) :=
  h.negCycle.turns_between h.terminal
    (by rw [← D.G_neg_root h.cycle.nonempty, Real.one_rpow]; exact h.terminal_lt) j

theorem prefix_segment (hi : i ≤ j) :
    D.Segment (visitPrefix C B j i) (D.g A 1) (D.turnPoint C 1 i) :=
  h.negCycle.prefix_segment h.first.1 hi

theorem entry_bound (hs : D.SignThrough m) :
    D.visitH C B j j ≤ 1+D.visitArg C j/
      ((1+D.σ)*(D.partner C 1)^D.α + D.σ*D.visitArg C j) := by
  have he := h.negCycle.entry_bound h.first.1 h.entry.1 h.start (h.negCycle.stage_lt j)
    h.first.2 h.other_first.1 ⟨h.other_nonneg,h.other_lt⟩
    (h.other_point.2.trans (h.negCycle.stage_lt _)) h.other_first.2 h.entry_length hs
  simpa [visitH,visitPrefix,visitArg] using he

theorem visitH_zero : D.visitH C B j 0 = D.Hval A 1 := by
  rw [visitH, visitPrefix, Nat.sub_zero, ← h.word, turnPoint_zero]

theorem arg_mem (i : ℕ) : D.visitArg C i ∈ Ico 1 ((D.partner C 1)^D.α) :=
  ⟨Real.one_le_rpow (h.negCycle.stages i).1 D.α_pos.le,
    Real.rpow_lt_rpow (h.negCycle.turnPoint_pos i).le (h.negCycle.stage_lt i) D.α_pos⟩

theorem arg_le (hi : i ≤ j) : D.visitArg C i ≤ D.visitArg C j :=
  h.negCycle.arguments_increase.monotone hi

theorem arg_signed (i : ℕ) : D.SignedDomain C (D.visitArg C i) :=
  (h.negCycle.signed_pair (Ico_subset_Icc_self (h.arg_mem i))).1

theorem neg_signed (i : ℕ) : D.SignedDomain C (-(D.visitArg C i)) :=
  (h.negCycle.signed_pair (Ico_subset_Icc_self (h.arg_mem i))).2

theorem step_data (i : ℕ) :
    StepData (D.G C) D.α |D.Pval C 1| (D.Hval C 1) (D.visitArg C i) :=
  h.negCycle.step_data (Ico_subset_Icc_self (h.arg_mem i))

theorem point_succ (i : ℕ) :
    D.turnPoint C 1 (i+1) = D.G C (-(D.visitArg C i)) := by
  rw [turnPoint_succ, visitArg, D.G_neg_root h.cycle.nonempty]

theorem arg_succ (i : ℕ) :
    D.visitArg C (i+1) = D.G C (-(D.visitArg C i)) ^ D.α := by
  rw [visitArg, h.point_succ]

/-- If the cycle's return interval reaches zero, the corresponding
prefix starts in that interval. It must be the entire first turn. -/
theorem entry_eq (hS : D.G C ((D.partner C 1)^D.α) ≤ 0) : B = C :=
  h.negCycle.one_turn h.other_first.1 ⟨hS.trans h.other_nonneg,h.other_lt⟩
    (h.negCycle.turns_pair h.v_mem j).2 h.other_first.2

/-- The argument at the last visit still gives a positive point on
the decreasing branch. When the left endpoint is negative, this uses
the nonnegative initial point of the second realization. -/
theorem G_pos : 0 < D.G C (D.visitArg C j) := by
  rcases le_total 0 (D.G C ((D.partner C 1)^D.α)) with hS | hS
  · exact hS.trans_lt (h.negCycle.G_decreases (h.arg_signed j) h.signed_C (h.arg_mem j).2)
  · have hs := h.other_first.1
    have ht := h.first.1
    rw [h.entry_eq hS] at hs ht
    rw [visitArg,D.G_root h.cycle.nonempty]
    exact (h.other_nonneg.trans_eq hs.start.symm).trans_lt
      (h.negCycle.g_decreases ht.domain hs.domain h.other_point.1)

theorem G_mem : D.G C (D.visitArg C j) ∈ Icc 0 1 :=
  ⟨h.G_pos.le, (h.negCycle.G_decreases.antitoneOn
    (h.cycle.domain.signed_one h.cycle.nonempty) (h.arg_signed j) (h.arg_mem j).1).trans_eq
      h.cycle.data.fixed⟩

/-- Split off the increasing inverse at the next point. The absolute
derivative occurs because the original signed inverse is decreasing. -/
theorem step_eq (hi : i < j) :
    D.visitH C B j i =
      1 + D.γ*D.visitArg C i*halfN (D.G C) (-(D.visitArg C i)) +
      D.α*D.visitArg C i*(|deriv (D.G C) (-(D.visitArg C i))| /
        D.G C (-(D.visitArg C i))) * D.visitH C B j (i+1) := by
  let W := visitPrefix C B j (i+1)
  let y := D.turnPoint C 1 i
  let t := D.visitArg C i
  have hy : 0 < y := h.negCycle.turnPoint_pos i
  have hw : W ≠ [] := by simp [W,visitPrefix,h.entry.1]
  have hword : visitPrefix C B j i = W ++ flipLast C := by
    unfold W visitPrefix
    rw [show j-i=j-(i+1)+1 by omega, turns_succ',List.append_assoc]
  have hd := (h.prefix_segment hi.le).domain
  rw [hword] at hd
  have hd' := h.negCycle.stage_flip i
  have hn := (h.neg_signed i).orientation_neg.mpr h.negCycle.oriented
  have hP :
      D.Pval (flipLast C) y * y = D.α*t*|deriv (D.G C) (-t)| := by
    rw [hd'.P_jet_neg h.cycle.nonempty, abs_of_neg hn]
    change D.α * (-t) / y * deriv (D.G C) (-t) * y = _
    field_simp
    ring
  rw [visitH,hword,hd.H_append hw (flipLast_ne_nil.mpr h.cycle.nonempty),
    hd'.H_jet_neg h.cycle.nonempty,hP,visitH,turnPoint_succ]
  rw [visitArg,D.G_neg_root h.cycle.nonempty]
  rw [mul_div_assoc]
  rfl

end VisitList

end Model

end RealPowers
