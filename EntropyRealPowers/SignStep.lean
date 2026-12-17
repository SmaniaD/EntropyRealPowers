import EntropyRealPowers.MeetingScale

/-!
# From the cycle comparison to the next length

At a meeting write the word as A followed by j turns of C. We work in
units of the meeting, so the witness has terminal value strictly below one.
For an increasing suffix the prefix of the witness is again a witness.
For a decreasing suffix its terminal value lies strictly between one and
the opposite image of C. This is precisely the second realization used
in Proposition 10.2.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

/-- Conclusion of Proposition 10.2 at a fixed induction stage. -/
def ComparisonEstimate (D : Model) (m : ℕ) : Prop :=
  ∀ (C A : Word) (v : ℝ), D.Comparison m C A v →
    D.Hval A 1 ≤ 1 + D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1

/-- The comparison is invariant under the choice of unit, since we
quantify over all models. -/
def AllComparisons : Prop :=
  ∀ (D : Model) (m : ℕ), D.SignThrough m → D.ComparisonEstimate m

/-- The signed inverse of the repeated part at one fixes one. -/
theorem Cycle.turns_one (h : D.Cycle C 1) (hj : 0 < j) :
    D.G (turns C j) 1 = 1 := by
  rw [G_one D (turns_ne_nil h.nonempty hj), (h.turns_segment j).start]

/-- Only the first turn needs to be inspected if the suffix has more
than one turn. The argument of its ordinary inverse is positive. -/
theorem Cycle.signed_turns_lt (h : D.Cycle C 1) (hj : 0 < j) (hn : D.Pval C 1 < 0)
    (hu : D.SignedDomain (turns C j) u) (hlt : -1 < u) :
    D.G (turns C j) u < D.G C (-1) := by
  have hG := D.G_strictAnti (h.domain.orientation_neg.mp hn)
  have hneg := (h.signed_interval (u := -1) (by simp)).1
  by_cases he : j = 1
  · rw [he,RealPowers.turns_one] at hu ⊢
    exact hG hneg hu hlt
  have hj' : 0 < j-1 := by omega
  have hne := turns_ne_nil h.nonempty hj'
  have hsplit : turns C j = C ++ turns C (j-1) := by
    rw [← turns_succ, Nat.sub_add_cancel hj]
  rw [hsplit, signedDomain_append D C hne] at hu
  rw [hsplit, G_append D C hne, ← G_root D h.nonempty]
  exact hG hneg (hu.2.signed h.nonempty)
    (neg_one_lt_zero.trans (Real.rpow_pos_of_pos (hu.2.pos h.nonempty) _))

/-- If the suffix is increasing the witness provides a return from
the prefix, giving the sign of the prefix by induction. -/
theorem Pieces.positive_suffix (h : D.Pieces W A C j 1)
    (hs : D.SignThrough m) (hw : W.length ≤ m+1)
    (hu : D.SignedDomain W u) (hu' : |u| < 1) (hx : D.G W u ∈ Ico 0 1)
    (hp : 0 < D.Pval C 1 ^ j) : 0 < D.Hval W 1 := by
  have hhi := h.high_signed hu hu'
  have hne := h.tail_nonempty
  rw [h.word, signedDomain_append D A hne] at hu
  have hseg : D.Segment A (D.G W u) (D.G (turns C j) u) := by
    refine ⟨hu.2, ?_⟩
    rw [h.word, D.G_append A hne]
  have hturn := h.cycle.turns_segment j
  have orient := hturn.domain.orientation_pos.mp ((h.cycle.P_turns j).symm ▸ hp)
  have hg := D.G_strictMono orient hu.1 (hturn.domain.signed_one hne) (abs_lt.mp hu').2
  rw [h.cycle.turns_one h.copies] at hg
  have hwa : D.Witness A (D.G W u) 1 :=
    ⟨hx.1,hx.2.le,hseg.iterate.le.trans hg.le,hhi,hseg.signs⟩
  have hpa := hs A 1 h.nonempty (by have := h.prefix_shorter; omega)
    h.domain one_pos h.start_lt.le h.high ⟨_,hwa⟩
  rw [h.H_eq]
  exact add_pos (h.cycle.H_turns_pos hs (by have := h.cycle_shorter; omega) h.copies)
    (mul_pos hp hpa)

/-- For a decreasing suffix its signed inverse gives the second
realization of A required in the comparison. -/
theorem Pieces.negative_suffix_data (h : D.Pieces W A C j 1)
    (hc : D.CyclesThrough m) (hw : W.length ≤ m+1)
    (hu : D.SignedDomain W u) (hu' : |u| < 1) (hx : D.G W u ∈ Ico 0 1)
    (hp : D.Pval C 1 ^ j < 0) :
    D.Comparison m C A (D.G (turns C j) u) := by
  have hhi := h.high_signed hu hu'
  have hne := h.tail_nonempty
  rw [h.word, signedDomain_append D A hne] at hu
  have he : D.g A (D.G (turns C j) u) = D.G W u := by
    rw [h.word, D.G_append A hne]
  have hturn := h.cycle.turns_segment j
  have orient := hturn.domain.orientation_neg.mp ((h.cycle.P_turns j).symm ▸ hp)
  have hg := D.G_strictAnti orient hu.1 (hturn.domain.signed_one hne) (abs_lt.mp hu').2
  rw [h.cycle.turns_one h.copies] at hg
  have hn : D.Pval C 1 < 0 := lt_of_not_ge fun hnn ↦ hp.not_ge (pow_nonneg hnn _)
  have hle : C.length ≤ m := by have := h.cycle_shorter; omega
  refine ⟨h.cycle,hn,hc C 1 hle h.cycle hn,hle,(by have := h.prefix_shorter; omega),
    h.domain,h.start_lt,h.high,hu.2,hg,
    h.cycle.signed_turns_lt h.copies hn hu.1 (abs_lt.mp hu').1,?_,?_,?_⟩
  · rw [he]; exact hx.1
  · rw [he]; exact hx.2
  · rwa [he]

/-- A scalar version of the estimate for repeated negative turns. Here
p is the absolute value of the one-turn multiplier of the inverse, and
q is the signed multiplier after all the turns. The coefficient p+q
is nonnegative. -/
theorem repeated_negative_bound {p q a b : ℝ} (hp : 0 < p) (hq : q < 0)
    (hle : -p ≤ q) (hb : 0 < b) (hcomp : p * a ≤ b) :
    0 ≤ (q-1) / (-p-1) * b + q*a := by
  have hp' : 0 < 1+p := by linarith
  have hr : p * ((q-1) / (-p-1) * b + q*a) =
      (p+q)*b/(1+p) + (-q)*(b-p*a) := by
    rw [show -p-1 = -(1+p) by ring, div_neg]
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ hp
  rw [hr]
  exact add_nonneg (div_nonneg (mul_nonneg (by linarith) hb.le) hp'.le)
    (mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr hcomp))

theorem Pieces.nonnegative (h : D.Pieces W A C j 1)
    (hs : D.SignThrough m) (hc : D.CyclesThrough m) (hcomp : D.ComparisonEstimate m)
    (hw : W.length ≤ m+1) (hu : D.SignedDomain W u) (hu' : |u| < 1)
    (hx : D.G W u ∈ Ico 0 1) : 0 ≤ D.Hval W 1 := by
  rcases (pow_ne_zero j h.cycle.P_ne).lt_or_gt with hn | hp
  · have hdata := h.negative_suffix_data hc hw hu hu' hx hn
    have hle := (hcomp _ _ _ hdata).2
    have hpos := h.cycle.H_pos hs hdata.cycle_length
    have hp := abs_pos.mpr h.cycle.P_ne
    have hq : -|D.Pval C 1| ≤ D.Pval C 1 ^ j := by
      have he := pow_le_of_le_one (abs_nonneg _) h.cycle.P_lt.le h.copies.ne'
      rw [← abs_pow] at he
      exact (abs_le.mp he).1
    have hne := ((le_abs_self _).trans_lt h.cycle.P_lt).ne
    rw [h.H_eq, h.cycle.H_turns, geom_sum_eq hne]
    have key := repeated_negative_bound hp hn hq hpos hle
    rwa [abs_of_neg hdata.negative, neg_neg] at key
  · exact (h.positive_suffix hs hw hu hu' hx hp).le

/-- The estimate at the meeting is sufficient. K strictly decreases,
so it is enough to obtain a weak inequality at the larger endpoint. -/
theorem Meeting.sign (h : D.Meeting W y t) (hs : D.SignThrough m)
    (hc : D.CyclesThrough m) (hcomp : AllComparisons)
    (hw : W.length ≤ m+1) (hx : D.Witness W x y) : 0 < D.Hval W y := by
  obtain ⟨A,C,j,parts⟩ := h.split
  have ht := h.pos
  have hs' := hs.rescale t ht
  have hnorm := hx.normalize ht
  obtain ⟨u,hu,he,hu'⟩ := hnorm.signed_lt_one h.nonempty
    (div_pos h.initial.pos ht) h.normalize.lt
  have hx' := parts.normalize.nonnegative hs' (hc.rescale t ht) (hcomp _ _ hs') hw hu hu'
    (by rw [he]; exact ⟨hnorm.nonneg,hnorm.le.trans_lt h.normalize.lt⟩)
  apply h.positive_of_meeting
  rwa [h.normalize.domain.rescale_Hval, mul_one] at hx'

theorem sign_one (D : Model) : D.SignThrough 1 := by
  intro W y hw hle _ _ _ _ _
  have hp := (word_ne_iff _).mp hw
  rw [Hval, show W.length = 1 by omega, H_one]
  exact one_pos

theorem SignThrough.mono (hs : D.SignThrough m) (hn : n ≤ m) : D.SignThrough n :=
  fun W y hw hle ↦ hs W y hw (hle.trans hn)

theorem CyclesThrough.mono (hs : D.CyclesThrough m) (hn : n ≤ m) : D.CyclesThrough n :=
  fun W y hle ↦ hs W y (hle.trans hn)

/-- Lemma 10.3. The comparison and the cycle estimate up to length m
give the witness sign through length m+1. -/
theorem sign_step (hs : D.SignThrough m) (hc : D.CyclesThrough m) (hcomp : AllComparisons) :
    D.SignThrough (m+1) := by
  rintro W y hw hle hd hp hstart hh ⟨x,hx⟩
  by_cases hshort : W.length ≤ 1
  · exact D.sign_one W y hw hshort hd hp hstart hh ⟨x,hx⟩
  obtain ⟨t,hm⟩ := first_meeting (by omega : 2 ≤ W.length) ⟨hd,hp,hh⟩ hstart
  exact hm.sign hs hc hcomp hle hx

end Model

end RealPowers
