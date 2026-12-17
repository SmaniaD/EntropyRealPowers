import EntropyRealPowers.Partner

/-!
# The two possible periods of the partner

At the positive argument, an early encounter with the partner would
give identical last signs on the two branches. This proves strictness
at that endpoint independently of the least period. We then use the
last one or two turns around the partner to bound the number of turns.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {C N W : Word} {y t x : ℝ} {i j : ℕ}

/-- The last letter records the side of the critical point at the
penultimate iterate. -/
theorem Segment.lastSign_eq (h : D.Segment W x t) (hw : W ≠ []) :
    lastSign W = decide (D.f^[W.length-1] x < D.a) := by
  have hlen := (word_ne_iff W).mp hw
  have hr := h.read_eq
  rw [show W.length = W.length-1+1 by omega, read_add, read, read] at hr
  exact (congrArg lastSign hr.symm).trans (lastSign_concat _ _)

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

/-- Equality at an intermediate time on the decreasing branch would
force both endpoints to have the same penultimate point, contrary to
the change in their last signs. -/
theorem left_high : D.High (D.G C ((D.partner C y)^D.α)) C.length (D.partner C y) := by
  let β := D.partner C y
  let x := D.G C (β^D.α)
  intro i hi hic
  apply ((h.signed_closed (u := β^D.α) (abs_of_pos h.argument_pos).le).2 i hi hic).lt_of_ne
  intro he
  have h₁ : D.f^[C.length-i] β = β :=
    image_of_intermediate h.left_segment.iterate hic.le he.symm
  have h₂ : D.f^[i] β = β := by
    have hp : D.f^[C.length] β = β := h.partner_periodic
    rw [show C.length = i+(C.length-i) by omega, iterate_add_apply, h₁] at hp
    exact hp
  have h₃ : D.f^[C.length-1] x = D.f^[C.length-1] β := by
    rw [show C.length-1 = (C.length-1-i)+i by omega, iterate_add_apply, iterate_add_apply, h₂]
    exact congrArg (D.f^[C.length-1-i]) he.symm
  have hl := h.left_segment.lastSign_eq h.nonempty
  have hr := h.partner_segment.lastSign_eq (flipLast_ne_nil.mpr h.nonempty)
  rw [flipLast_length, lastSign_flipLast h.nonempty] at hr
  rw [h₃] at hl
  exact (Bool.not_eq_self _).mp (hr.trans hl.symm)

theorem g_high (ht : 0 < t) (ht' : t ≤ D.partner C y) :
    D.High (D.g C t) C.length (D.partner C y) := by
  rcases ht'.eq_or_lt with rfl | hl
  · rw [← D.G_root h.nonempty]
    exact h.left_high
  · exact (h.high_pair ht hl).1

/-- If there are at least two turns around N, the penultimate
preimage of the minimum under N is strictly above that minimum. -/
theorem flipped_above (hn : D.Cycle N (D.partner C y))
    (he : flipLast C = turns N (j+2)) :
    D.partner C y < D.g (flipLast N) (D.partner C y) ∧
      D.Domain (flipLast N) (D.partner C y) := by
  have hc := congrArg flipLast he
  rw [flipLast_flipLast, turns_succ', flipLast_append _ hn.nonempty] at hc
  have hs := h.left_segment
  have hh := h.left_high
  conv at hs => arg 2; rw [hc]
  rw [congrArg List.length hc] at hh
  refine ⟨?_, hs.split.2.domain⟩
  rw [← hs.at_cut]
  apply hh
  · exact (word_ne_iff _).mp (turns_ne_nil hn.nonempty (Nat.succ_pos j))
  · rw [List.length_append, flipLast_length]
    exact Nat.lt_add_of_pos_right hn.length_pos

/-- The sign of N must be negative in the preceding situation. -/
theorem partner_negative (hn : D.Cycle N (D.partner C y))
    (he : flipLast C = turns N (j+2)) : D.Pval N (D.partner C y) < 0 := by
  obtain ⟨hx,hd⟩ := h.flipped_above hn he
  rw [hn.domain.orientation_neg]
  rcases orientation_cases N with ho | ho
  · have hl := D.G_strictMono ho ((D.signedDomain_neg_root hn.nonempty hn.pos).mpr hd)
      (hn.domain.signed hn.nonempty) (neg_lt_self (Real.rpow_pos_of_pos hn.pos _))
    rw [D.G_neg_root hn.nonempty, D.G_root hn.nonempty, hn.start] at hl
    exact (hx.not_ge hl.le).elim
  · exact ho

/-- If three turns were possible, the next preimage under the
decreasing branch of N would fall below the minimum. -/
theorem not_three_turns (hn : D.Cycle N (D.partner C y))
    (he : flipLast C = turns N (j+3)) : False := by
  have hx := (h.flipped_above hn he).1
  have ho := hn.domain.orientation_neg.mp (h.partner_negative hn he)
  have hc := congrArg flipLast he
  rw [flipLast_flipLast, turns_succ', flipLast_append _ hn.nonempty,
    turns_succ' N (j+1), List.append_assoc] at hc
  have hs := h.left_segment
  have hh := h.left_high
  conv at hs => arg 2; rw [hc]
  rw [congrArg List.length hc] at hh
  have hhi := hh (turns N (j+1)).length
    ((word_ne_iff _).mp (turns_ne_nil hn.nonempty (Nat.succ_pos j)))
    (by simp only [List.length_append, flipLast_length]; have := hn.length_pos; omega)
  rw [hs.at_cut, g_append] at hhi
  have hlt := D.g_strictAnti ho hn.domain hs.split.2.split.1.domain hx
  rw [hn.start] at hlt
  exact hlt.not_ge hhi.le

/-- Lemma 11.2. The word of the increasing branch is the positive
cycle of the partner or two turns around its negative cycle. -/
theorem partner_period :
    ∃ N : Word, D.Cycle N (D.partner C y) ∧
      ((0 < D.Pval N (D.partner C y) ∧ flipLast C = N) ∨
        (D.Pval N (D.partner C y) < 0 ∧ flipLast C = N ++ N)) := by
  obtain ⟨N,j,hn,hj,he⟩ := h.partner_cycle
  refine ⟨N,hn,?_⟩
  match j with
  | 0 => omega
  | 1 =>
    rw [turns_one] at he
    exact Or.inl ⟨hn.domain.orientation_pos.mpr (he ▸ h.flipped),he⟩
  | 2 =>
    right
    refine ⟨h.partner_negative hn he,?_⟩
    rwa [turns_succ, turns_one] at he
  | j+3 => exact (h.not_three_turns hn he).elim

end NegativeCycle

end Model

end RealPowers
