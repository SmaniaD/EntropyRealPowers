import EntropyRealPowers.SignStep

/-!
# The period step in the joint induction

Fix the period m. The witness sign is available up to m, while the cycle
bound can be used only up to m−1. We first formalize the change of unit at
the first meeting. This lets us separate the two possible signs of the
suffix, without making an induction hypothesis about cycles of period m.

The theorem at the end of the file gives the induction argument with the
comparison and the two estimates at a meeting as explicit inputs.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

theorem half_le_threshold (D : Model) : (1 + D.α) / 2 ≤ D.threshold := le_max_left _ _

theorem threshold_lt_one (D : Model) : D.threshold < 1 := by
  apply max_lt
  · linarith [D.α_lt]
  · rw [div_lt_iff₀ (by positivity : 0 < 63 + 16 * D.α ^ 2)]
    have h : 0 < (1 - D.α) * (20 - 16 * D.α) :=
      mul_pos (sub_pos.mpr D.α_lt) (by linarith [D.α_lt])
    linarith

theorem threshold_pos (D : Model) : 0 < D.threshold :=
  lt_of_lt_of_le (by linarith [D.α_pos]) D.half_le_threshold

theorem threshold_eq (D : Model) :
    D.threshold = (1 + D.α) / (1 + min 1 (3 / 4 + 4 * D.α^2 / 9)) := by
  have ha := D.α_pos
  have he : (1 + D.α) / (1 + (3/4 + 4 * D.α^2/9)) =
      36 * (1 + D.α) / (63 + 16 * D.α^2) := by
    field_simp
    ring
  unfold threshold
  rw [← he, show (2 : ℝ) = 1+1 by norm_num]
  rcases le_total 1 (3 / 4 + 4 * D.α^2 / 9) with h | h
  · rw [min_eq_left h,max_eq_left]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  · rw [min_eq_right h,max_eq_right]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- At the first meeting of the negative cycle W, written in the new
unit, the suffix consists of j turns of C. The original minimum x is
strictly between zero and one. The positive suffix argument needs
only the sign hypothesis. We add the bound for shorter periods when
we study a negative suffix. -/
structure PeriodData (D : Model) (W A C : Word) (j : ℕ) (x : ℝ) : Prop where
  sign : D.SignThrough W.length
  cycle : D.Cycle W x
  negative : D.Pval W x < 0
  meeting : D.Meeting W x 1
  parts : D.Pieces W A C j 1

/-- A failure of the bound in the decreasing suffix case. We keep the
strict inequalities separate since they serve different purposes. -/
structure BadCycle (D : Model) (W A C : Word) (j : ℕ) (x : ℝ) : Prop
    extends D.PeriodData W A C j x where
  shorter : D.CyclesThrough (W.length - 1)
  suffix_neg : D.Pval C 1 ^ j < 0
  below_threshold : D.Hval W x < D.threshold
  below_multiplier : D.Hval W x < (1 + D.α) * |D.Pval W x|

/-- Proposition 14.4 in units of the meeting. -/
def PositiveLastPart : Prop :=
  ∀ {D : Model} {W A C : Word} {j : ℕ} {x : ℝ}, D.PeriodData W A C j x →
    0 < D.Pval C 1 ^ j → D.CycleBound W x

/-- The conclusion of Parts IV and V for decreasing suffixes. -/
def ExcludeBadCycles : Prop :=
  ∀ {D : Model} {W A C : Word} {j : ℕ} {x : ℝ}, D.BadCycle W A C j x → False

theorem PeriodData.bound (h : D.PeriodData W A C j x)
    (hc : D.CyclesThrough (W.length - 1))
    (hp : PositiveLastPart) (hn : ExcludeBadCycles) : D.CycleBound W x := by
  rcases (pow_ne_zero j h.parts.cycle.P_ne).lt_or_gt with hneg | hpos
  · by_contra hbad
    obtain ⟨ht,hm⟩ := lt_min_iff.mp (lt_of_not_ge hbad)
    exact hn ⟨h,hc,hneg,ht,hm⟩
  · exact hp h hpos

/-- Proposition 10.4 with the two cases separated. Period one is
handled here, before passing to a first meeting. -/
theorem period_step (hp : PositiveLastPart) (hn : ExcludeBadCycles)
    (hs : D.SignThrough W.length) (hc : D.CyclesThrough (W.length - 1))
    (hw : D.Cycle W x) (hneg : D.Pval W x < 0) : D.CycleBound W x := by
  by_cases h : W.length = 1
  · apply (min_le_left _ _).trans
    rw [Hval,h,H_one]
    exact D.threshold_lt_one.le
  have hw' := (word_ne_iff W).mp hw.nonempty
  have hcl : D.Clear W x := ⟨hw.domain,hw.pos,by rw [hw.start]; exact hw.high⟩
  obtain ⟨t,hm⟩ := first_meeting (by omega : 2 ≤ W.length) hcl hw.start.le
  obtain ⟨A,C,j,hparts⟩ := hm.normalize.split
  have ht := hm.pos
  have hdata : (D.rescale t ht).PeriodData W A C j (x/t) :=
    ⟨hs.rescale _ ht,hw.rescale_div ht,
      by rwa [hw.domain.P_div ht],hm.normalize,hparts⟩
  exact (hw.domain.bound_div ht).mp (hdata.bound (hc.rescale _ ht) hp hn)

/-- We start at m=0 with the sign at length one. One induction step
first includes period m+1 in the cycle estimate, then uses that estimate
to obtain the sign at length m+2. -/
theorem joint_induction (D : Model) (hcomp : AllComparisons) (hp : PositiveLastPart)
    (hn : ExcludeBadCycles) (m : ℕ) : D.SignThrough (m+1) ∧ D.CyclesThrough m := by
  induction m with
  | zero =>
    refine ⟨D.sign_one, ?_⟩
    intro W t hle hw _
    exact ((word_ne_iff W).mp hw.nonempty).not_ge hle |>.elim
  | succ m ih =>
    obtain ⟨hs,hc⟩ := ih
    have hc' : D.CyclesThrough (m+1) := by
      intro W y hle hw hneg
      rcases hle.eq_or_lt with he | hlt
      · apply period_step hp hn _ _ hw hneg
        · rwa [he]
        · rwa [he, Nat.add_sub_cancel]
      · exact hc _ _ (Nat.le_of_lt_succ hlt) hw hneg
    exact ⟨sign_step hs hc' hcomp,hc'⟩

end Model

end RealPowers
