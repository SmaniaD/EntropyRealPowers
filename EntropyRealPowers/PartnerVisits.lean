import EntropyRealPowers.PartnerBranches

/-!
# Decomposing a word into the prefix and the visits

We use a decomposition depending only on the signs. Remove a final
copy of the increasing branch whenever this leaves a nonempty prefix.
An intermediate visit in the remaining word would allow us to remove
one more copy. This proves the assertion about the intermediate
points of both realizations at once, without a continuation argument.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The prefix left when no further copy can be removed. -/
def EntryWord (C B : Word) : Prop :=
  B ≠ [] ∧ ∀ P : Word, P ≠ [] → B ≠ P ++ flipLast C

/-- This choice of the prefix works simultaneously at all terminal
points. The visits will correspond exactly to the copies removed. -/
theorem exists_entry_word {C A : Word} (hc : C ≠ []) (ha : A ≠ []) :
    ∃ B : Word, ∃ j : ℕ, EntryWord C B ∧ A = B ++ turns (flipLast C) j := by
  by_cases hs : ∃ P : Word, P ≠ [] ∧ A = P ++ flipLast C
  · obtain ⟨P,hp,he⟩ := hs
    obtain ⟨B,j,hb,he'⟩ := exists_entry_word hc hp
    exact ⟨B,j+1,hb,by rw [he,he',turns_succ',List.append_assoc]⟩
  · exact ⟨A,0,⟨ha,fun P hp he ↦ hs ⟨P,hp,he⟩⟩,by simp⟩
termination_by A.length
decreasing_by
  rw [he, List.length_append, flipLast_length]
  exact Nat.lt_add_of_pos_right ((word_ne_iff _).mp hc)

namespace Model

variable {D : Model} {C A B : Word} {y t u v x : ℝ} {i j : ℕ}

/-- Undo the copies at a terminal value t, which need not be the
minimum y from which the partner was constructed. -/
theorem g_turns_flip (D : Model) (C : Word) (t : ℝ) (j : ℕ) :
    D.g (turns (flipLast C) j) t = D.turnPoint C t j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [turns_succ, g_append, ih, turnPoint_succ]

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

theorem turns_pair (ht : t ∈ Ico y (D.partner C y)) (j : ℕ) :
    D.Domain (turns (flipLast C) j) t ∧ D.turnPoint C t j ∈ Ico y (D.partner C y) := by
  induction j with
  | zero => exact ⟨D.domain_nil t,ht⟩
  | succ j ih =>
    have hp := h.pos.trans_le ih.2.1
    rw [turns_succ, domain_append, g_turns_flip, turnPoint_succ]
    exact ⟨⟨ih.1,(h.domain_pair hp ih.2.2.le).2⟩,
      ⟨(ih.2.1.trans_lt (h.flip_larger ih.2.1 ih.2.2)).le,h.flip_lt_partner hp ih.2.2⟩⟩

/-- The terminal point of the corresponding prefix lies strictly
between the two consecutive stages. -/
theorem turns_between (ht : y < t) (ht' : t < D.g (flipLast C) y) (j : ℕ) :
    D.turnPoint C y j < D.turnPoint C t j ∧
      D.turnPoint C t j < D.turnPoint C y (j+1) := by
  have hmem : t ∈ Ico y (D.partner C y) :=
    ⟨ht.le,ht'.trans (h.flip_lt_partner h.pos h.lt_partner)⟩
  induction j with
  | zero => exact ⟨ht,ht'⟩
  | succ j ih =>
    have hu := (h.turns_pair hmem j).2
    have hd := (h.domain_pair (h.pos.trans_le hu.1) hu.2.le).2
    constructor
    · exact (D.turnPoint_succ C y j).trans_lt
        ((h.flip_increases (h.stage_flip j) hd ih.1).trans_eq (D.turnPoint_succ C t j).symm)
    · exact (D.turnPoint_succ C t j).trans_lt
        ((h.flip_increases hd (h.stage_flip (j+1)) ih.2).trans_eq
          (D.turnPoint_succ C y (j+1)).symm)

theorem entry_high (hb : EntryWord C B) (hs : D.Segment B x t)
    (ht : t ∈ Ico y (D.partner C y)) (hh : D.High x B.length y) :
    D.High x B.length (D.partner C y) := by
  intro i hi hi'
  by_contra! hv
  obtain ⟨P,hp,he⟩ := h.suffix_of_visit hs ht hh hi hi' hv
  exact hb.2 P hp he

theorem entry_prefix (hb : EntryWord C B) (hs : D.Segment (B ++ turns (flipLast C) j) x t)
    (ht : t ∈ Ico y (D.partner C y)) (hh : D.High x (B ++ turns (flipLast C) j).length y) :
    D.Segment B x (D.turnPoint C t j) ∧ D.High x B.length (D.partner C y) := by
  have hp := hs.split.1
  rw [g_turns_flip] at hp
  exact ⟨hp,h.entry_high hb hp (h.turns_pair ht j).2
    (hh.left (by rw [List.length_append]; omega))⟩

/-- A prefix ending at a visit is a valid inverse branch at all
earlier steps of the backwards list. -/
theorem prefix_segment (hs : D.Segment B x (D.turnPoint C y j)) (hi : i ≤ j) :
    D.Segment (B ++ turns (flipLast C) (j-i)) x (D.turnPoint C y i) := by
  have ht := (h.turns_pair (show D.turnPoint C y i ∈ Ico y (D.partner C y)
    from ⟨(h.stages i).1,h.stage_lt i⟩) (j-i)).1
  apply hs.append
  refine ⟨ht, ?_⟩
  rw [g_turns_flip]
  unfold turnPoint
  rw [← iterate_add_apply, Nat.sub_add_cancel hi]

end NegativeCycle

end Model

end RealPowers
