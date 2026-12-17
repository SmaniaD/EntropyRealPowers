import EntropyRealPowers.Period

/-!
# The two realizations of the prefix

Write W = A Cʲ in units of the meeting. At terminal value one the suffix
fixes one. At the original minimum x its inverse takes x to the point
v reached just after A. The orbit of x and the orbit at the meeting have
the same signs. In particular P has the same sign at the two arguments
on each of the three words.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

namespace PeriodData

variable (h : D.PeriodData W A C j x)
include h

theorem x_pos : 0 < x := h.cycle.pos

theorem x_lt : x < 1 := h.meeting.lt

theorem root_pos : 0 < x ^ D.α := Real.rpow_pos_of_pos h.x_pos _

theorem root_lt : x ^ D.α < 1 :=
  Real.rpow_lt_one h.x_pos.le h.x_lt D.α_pos

theorem root_abs : |x ^ D.α| < 1 := by rw [abs_of_pos h.root_pos]; exact h.root_lt

theorem signed : D.SignedDomain W (x ^ D.α) := h.cycle.domain.signed h.cycle.nonempty

/-- The signed coordinate of the old terminal point is its positive
root. At that argument the signed inverse agrees with the ordinary one,
and the original cycle closes at x. -/
theorem signed_start : D.G W (x ^ D.α) = x := by
  rw [G_root D h.cycle.nonempty, h.cycle.start]

theorem signed_mem : D.G W (x ^ D.α) ∈ Ico 0 1 := by
  rw [h.signed_start]
  exact ⟨h.x_pos.le,h.x_lt⟩

/-- Use the splitting found at the meeting also on the original cycle.
Undoing the j turns from x locates the common endpoint of the two pieces. -/
theorem as_append : D.Segment (A ++ turns C j) x x := by
  rw [← h.parts.word]
  exact h.cycle.toSegment

theorem prefix_segment : D.Segment A x (D.g (turns C j) x) := h.as_append.split.1

theorem suffix_segment : D.Segment (turns C j) (D.g (turns C j) x) x :=
  h.as_append.split.2

theorem mid_gt : x < D.g (turns C j) x := by
  rw [← h.as_append.at_cut]
  exact h.cycle.high _ ((word_ne_iff _).mp h.parts.nonempty) h.parts.prefix_shorter

theorem mid_pos : 0 < D.g (turns C j) x := h.x_pos.trans h.mid_gt

/-- Every intermediate point of the prefix is above the meeting value
one. We need this stronger bound to use the original segment as a witness. -/
theorem prefix_high : D.High x A.length 1 := by
  have hh := h.parts.high_signed h.signed h.root_abs
  rwa [h.signed_start] at hh

theorem P_at_x :
    D.Pval W x = D.Pval A (D.g (turns C j) x) * D.Pval (turns C j) x := by
  rw [h.parts.word, h.as_append.domain.P_append]

/-- The term from the suffix is evaluated at x. The term from the
prefix is evaluated at the point reached after A and transported by the
signed logarithmic derivative of the suffix. -/
theorem H_at_x :
    D.Hval W x = D.Hval (turns C j) x +
      D.Pval (turns C j) x * x / D.g (turns C j) x * D.Hval A (D.g (turns C j) x) := by
  rw [h.parts.word, h.as_append.domain.H_append h.parts.nonempty h.parts.tail_nonempty]

/-- The same splitting at terminal value one is simpler. Each copy of
C then starts and ends at one, so all j factors are equal. -/
theorem P_at_meeting : D.Pval W 1 = D.Pval A 1 * D.Pval C 1 ^ j := by
  have hd := h.meeting.domain
  rw [h.parts.word] at hd ⊢
  rw [hd.P_append, (h.parts.cycle.turns_segment j).start,h.parts.cycle.P_turns]

theorem P_meeting_neg : D.Pval W 1 < 0 :=
  h.meeting.domain.orientation_neg.mpr (h.cycle.domain.orientation_neg.mp h.negative)

theorem H_pos : 0 < D.Hval W x := h.cycle.H_pos h.sign le_rfl

theorem shorter_period : C.length ≤ W.length - 1 := by
  have := h.parts.cycle_shorter
  omega

/-- The negative suffix and the cycle estimates for shorter words
provide the hypotheses of Proposition 10.2. Here the second endpoint of
the prefix is the one obtained from the original cycle. -/
theorem comparison (hc : D.CyclesThrough (W.length - 1)) (hp : D.Pval C 1 ^ j < 0) :
    D.Comparison (W.length-1) C A (D.g (turns C j) x) := by
  have hw : W.length ≤ W.length-1+1 := by omega
  have he := h.parts.negative_suffix_data hc hw h.signed h.root_abs h.signed_mem hp
  rwa [G_root D h.parts.tail_nonempty] at he

theorem meeting_nonneg (hc : D.CyclesThrough (W.length - 1)) (he : AllComparisons) : 0 ≤ D.Hval W 1 := by
  have hs := h.sign.mono (Nat.sub_le W.length 1)
  exact h.parts.nonnegative hs hc (he D _ hs) (by omega) h.signed h.root_abs h.signed_mem

theorem suffix_pos (hp : 0 < D.Pval C 1 ^ j) : 0 < D.Pval (turns C j) x := by
  rw [← h.parts.cycle.P_turns] at hp
  exact h.suffix_segment.domain.orientation_pos.mpr
    ((h.parts.cycle.turns_segment j).domain.orientation_pos.mp hp)

/-- An increasing suffix inverse fixes one. Applying it at x < 1
places the other endpoint of the prefix below one as well. -/
theorem mid_lt_one (hp : 0 < D.Pval C 1 ^ j) : D.g (turns C j) x < 1 := by
  have hturn := h.parts.cycle.turns_segment j
  have ho := h.suffix_segment.domain.orientation_pos.mp (h.suffix_pos hp)
  exact (D.g_strictMono ho h.suffix_segment.domain hturn.domain h.x_lt).trans_eq hturn.start

theorem prefix_neg (hp : 0 < D.Pval C 1 ^ j) : D.Pval A 1 < 0 := by
  have hn := h.P_meeting_neg
  rw [h.P_at_meeting] at hn
  exact neg_of_mul_neg_left hn hp.le

theorem prefix_neg_at_mid (hp : 0 < D.Pval C 1 ^ j) : D.Pval A (D.g (turns C j) x) < 0 :=
  h.prefix_segment.domain.orientation_neg.mpr (h.parts.domain.orientation_neg.mp (h.prefix_neg hp))

/-- Use the segment starting at x as a witness. Its endpoint is below
one by the preceding comparison and its intermediate points are above one. -/
theorem prefix_H_pos (hp : 0 < D.Pval C 1 ^ j) : 0 < D.Hval A 1 := by
  have hw : D.Witness A x 1 := ⟨h.x_pos.le,h.x_lt.le,
    h.prefix_segment.iterate.le.trans (h.mid_lt_one hp).le,h.prefix_high,h.prefix_segment.signs⟩
  exact h.sign A 1 h.parts.nonempty h.parts.prefix_shorter.le h.parts.domain one_pos
    h.parts.start_lt.le h.parts.high ⟨_,hw⟩

end PeriodData

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem H_lt_one : D.Hval W x < 1 := h.below_threshold.trans D.threshold_lt_one

theorem comp : D.Comparison (W.length - 1) C A (D.g (turns C j) x) :=
  h.toPeriodData.comparison h.shorter h.suffix_neg

theorem cycle_neg : D.Pval C 1 < 0 := h.comp.negative

/-- In the remaining case the full inverse and the suffix both reverse
orientation. Their product formula makes the prefix increasing. -/
theorem prefix_pos : 0 < D.Pval A 1 := by
  have hp := h.toPeriodData.P_meeting_neg
  rw [h.toPeriodData.P_at_meeting] at hp
  exact pos_of_mul_neg_left hp h.suffix_neg.le

theorem increasing : orientation A = 1 := h.parts.domain.orientation_pos.mp h.prefix_pos

theorem below_x : D.g A 1 < x :=
  (D.g_strictMono h.increasing h.parts.domain h.comp.other h.comp.terminal).trans_eq
    h.toPeriodData.prefix_segment.start

/-- An even number of turns would give a nonnegative product. The
strictly negative suffix therefore contains an odd number of copies. -/
theorem odd : Odd j := by
  rcases Nat.even_or_odd j with he | ho
  · exact False.elim (h.suffix_neg.not_ge (he.pow_nonneg _))
  · exact ho

theorem abs_at_meeting : |D.Pval W 1| = |D.Pval C 1| ^ j * D.Pval A 1 := by
  rw [h.toPeriodData.P_at_meeting,abs_mul,abs_pow,abs_of_pos h.prefix_pos,mul_comm]

theorem power_le : |D.Pval C 1| ^ j ≤ |D.Pval C 1| :=
  pow_le_of_le_one (abs_nonneg _) h.parts.cycle.P_lt.le h.parts.copies.ne'

theorem p_pos : 0 < |D.Pval C 1| := abs_pos.mpr h.parts.cycle.P_ne

theorem p_lt : |D.Pval C 1| < 1 := h.parts.cycle.P_lt

/-- These are the two bounds on the prefix from Proposition 10.2.
The second compares it with a single turn of the shorter cycle. -/
theorem prefix_bounds (he : AllComparisons) :
    D.Hval A 1 ≤ 1 + D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 :=
  he _ _ (h.sign.mono (Nat.sub_le _ 1)) _ _ _ h.comp

end BadCycle

end Model

end RealPowers
