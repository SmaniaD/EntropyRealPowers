import EntropyRealPowers.LastDouble
import EntropyRealPowers.LastWindowEstimates
import EntropyRealPowers.LastNextVisit
import EntropyRealPowers.ScalarExtend
import EntropyRealPowers.LastCase

/-!
# Extending the chain at the first meeting

Combine Sections 18–21. If the increasing word meets first, its
suffix has positive orientation. The estimates for the last meeting
exclude precisely this case. Thus the decreasing word meets first.

For this order, the two estimates in `next_room` force the prefix
to be the whole increasing word, and the suffix to be one negative
turn. This is the splitting needed to contradict maximality.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

variable {D : Model} {W C B N : Word} {m j : ℕ} {v t : ℝ}

namespace LastCase

variable (h : LastCase D m C W B N v t j)
include h

/-- Proposition 19.4. The partner is reached before any meeting of
the cycle. There is at least one copy of its opposite branch. -/
theorem partner_meeting :
    D.partner C 1 = t ∧ (∀ q, D.Meeting C 1 q → t < q) ∧
    LandingAt D m B t ∧ ∃ i, 0 < i ∧ W = B ++ turns (flipLast C) i := by
  obtain ⟨he,_,hb,n,hn⟩ := h.at_partner
  exact ⟨he,fun _ => h.cycle_later,hb,n+1,Nat.succ_pos _,by
    rw [turns_succ',← List.append_assoc,← hn]⟩

/-- Both estimates of Lemma 20.1. The bound is valid with any number
of preceding copies, and in particular with the last copy removed. -/
theorem prefix_estimates (n : ℕ) :
    let V := B ++ turns (flipLast C) n
    (∀ y ∈ Icc 1 t, 0 < A D V y ∧ A D V y < 1) ∧
    (measured D C W V t).L ≤ t * D.Pval B t * D.Pval (flipLast C) t ^ n ∧
    t * D.Pval B t * D.Pval (flipLast C) t ^ n < exp 1 * t :=
  ⟨(h.prefix_on n).coeff,h.prefix_derivative n h.Z_mem⟩

/-- Lemma 20.2 expressed with the quantities read on the three words.
The proof uses only the preceding bounds and the three tangents. -/
theorem three_lengths {n : ℕ} (he : W = (B ++ turns (flipLast C) n) ++ flipLast C) :
    let a := measured D C W (B ++ turns (flipLast C) n) t
    0 < a.h ∧ a.h < 1 ∧ a.Widths ∧
    tangent a.α a.U a.a₁ = a.U / (Q a.α a.U * (1-a.h) - a.ν * a.barΛ * a.U / 2) ∧
    a.m ≤ a.L * a.C * a.U * Q a.α a.U / (32 * R₀ a.U ^ 2) := by
  have ha := h.measured_bounds he
  have hw := (h.measured_prefix he).widths ha
  exact ⟨ha.h_pos,ha.h_lt,hw,ha.tangent_eq,width_product ha hw⟩

end LastCase

namespace LastWindow

variable (h : LastWindow D m C W v t)
include h

/-- Every meeting of the decreasing word occurs at or after the
common endpoint. This formulation also covers the case of length
one, when there is no such meeting. -/
theorem decreasing_order {q : ℝ} (r : D.Meeting C 1 q) : t ≤ q :=
  le_of_not_gt fun hq => no_hit r (h.decreasing.before q ⟨r.lt.le,hq⟩)

/-- The full negative alternative of Lemma 18.4, including the strict
order of the two meetings. -/
theorem negative_description (r : D.Pieces W B N j t)
    (hn : orientation (turns N j) = -1) :
    D.partner C 1 = t ∧ D.NegativeCycle N t ∧ Odd j ∧ C = N ++ flipLast N ∧
      W = C ++ turns N j ∧ ∀ q, D.Meeting C 1 q → t < q := by
  obtain ⟨hb,hd,ht,hs,hj,hC⟩ := h.negative_alternative r hn
  refine ⟨ht,⟨r.cycle,hs⟩,hj,hC,by rw [r.word,hb],?_⟩
  intro q hq
  apply (h.decreasing_order hq).lt_of_ne
  rintro rfl
  exact no_hit hq hd

/-- Pass from the increasing meeting to the precise hypotheses of
Section 19. In particular this works if both meetings coincide. -/
theorem increasing_case (hc : D.CyclesThrough m) (hr : D.Pieces W B N j t) :
    LastCase D m C W B N v t j :=
  ⟨h.toLastPair,hr,h.increasing_tail hc hr,h.pos,h.decreasing.domain,h.ordered,h.partner_le⟩

/-- Sections 19–21 exclude the positive suffix. Section 18 has already
excluded negative suffixes on this branch, including the double turn. -/
theorem no_increasing_meeting (hc : D.CyclesThrough m) (r : D.Meeting W v t) : False := by
  obtain ⟨B,N,j,hr⟩ := r.split
  exact (h.increasing_case hc hr).impossible

theorem next_negative (r : D.Pieces C B N j t) : D.NegativeCycle N t :=
  ⟨r.cycle,(negative_turns r.cycle (h.decreasing_tail r)).1⟩

theorem next_landing (r : D.Pieces C B N j t) (hw : D.Clear W t) :
    LandingAt D m W t :=
  ⟨⟨hw.domain.toSegment,h.nonempty,h.pos.le,h.W_lt.trans h.t_gt,hw.high⟩,
    h.pos,h.orient,⟨N,r.cycle⟩,h.sign,h.comp.length⟩

/-- Keeping `k` copies in the derivative bound suffices for either
application. We take `k=1` to identify the prefix and `k=3` to
exclude the longer odd suffixes. -/
theorem copies_bound (r : D.Pieces C B N j t) {k : ℕ} (hk : k ≤ j) :
    |D.Pval C 1| ≤ t * D.Pval B t * |D.Pval N t|^k := by
  have hb := r.domain.orientation_pos.mpr
    (positive_prefix h.negativeCycle.oriented r (h.decreasing_tail r))
  have hs := h.endpoints.scaled_C
  rw [Last.Landing.product r,abs_mul,abs_of_pos hb,r.cycle.P_turns,abs_pow,← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _)
    r.cycle.P_lt.le hk) (mul_pos h.t_pos hb).le)

/-- Identification of the prefix. If the starts differ, the separation
is at least both `2*r*L` and `2*p/r`, contrary to the product bound on
the initial displacement. -/
theorem identify (hc : D.CyclesThrough m) (he : AllComparisons)
    (r : D.Pieces C B N j t) (hw : D.Clear W t) : W = B := by
  have c := h.next_negative r
  have a := h.next_landing r hw
  have b := h.prefix_C r
  have hz := h.ordered.trans_eq r.segment.start
  rcases hz.eq_or_lt with heq|hlt
  · have ha := a.word.high
    rw [heq] at ha
    exact same_word (show D.Segment W (D.g B t) t from ⟨hw.domain,heq⟩)
      b.toSegment a.word.nonempty b.nonempty ha b.high
  have hr := abs_pos.mpr r.cycle.P_ne
  have hl := r.cycle_shorter.le.trans h.comp.cycle_length
  have h₁ : 2 * |D.Pval N t| * D.Pval W 1 ≤ D.g B t - D.g W t := by
    have hd := (next_room a c hc hl he).2.1
    have hv := next_visit a.word b c hlt
    exact (mul_le_mul_of_nonneg_left h.endpoints.scaled_W
      (mul_pos (by norm_num) hr).le).trans (hd.trans (sub_le_sub_right hv _))
  have h₂ : 2 * |D.Pval C 1| ≤ |D.Pval N t| * (D.g B t - D.g W t) := by
    have hch := positive_chord b r.cycle
      (positive_prefix h.negativeCycle.oriented r (h.decreasing_tail r))
      h.sign (r.prefix_shorter.le.trans h.comp.cycle_length)
    have hle := hch.trans (sub_le_sub_left (positive_end b r.cycle a.word hlt) _)
    have hco := h.copies_bound r r.copies
    rw [pow_one] at hco
    linarith only [hco,mul_le_mul_of_nonneg_left hle hr.le]
  have hg := h.endpoints.gap
  rw [r.segment.start] at hg
  have hgap : D.g B t - D.g W t + 2 * |D.Pval C 1| * D.Pval W 1 ≤ 1 - D.g W 1 := by
    linarith only [hg,mul_le_mul_of_nonneg_left h.U_ge h.positive.le,
      mul_pos h.p_pos h.U_pos]
  exact (too_wide h.p_pos h.positive (sub_nonneg.mpr hz) h.displacement
    h.tau_lt h.product_le hgap h₁ h₂).elim

/-- Lemma 18.6 in a stronger form. Visiting the interval before the
first opposite preimage is impossible, so no opposite turns are
needed between the prefix and the final negative turns. -/
theorem identification_of_prefix (hc : D.CyclesThrough m) (he : AllComparisons)
    (r : D.Meeting C 1 t) (hw : D.Clear W t) :
    ∃ N d, D.NegativeCycle N t ∧ 0 < d ∧ Odd d ∧ C = W ++ turns N d ∧
      W.length < C.length := by
  obtain ⟨B,N,j,k⟩ := r.split
  have hb := h.identify hc he k hw
  subst B
  exact ⟨N,j,h.next_negative k,k.copies,(negative_turns k.cycle (h.decreasing_tail k)).2,
    k.word,k.prefix_shorter⟩

/-- Once the prefix is known, three or more turns would force too
large a gap between the common start and the terminal value. -/
theorem one_copy (hc : D.CyclesThrough m) (he : AllComparisons)
    (r : D.Pieces C W N j t) (hw : D.Clear W t) : j = 1 := by
  have c := h.next_negative r
  have a := h.next_landing r hw
  have hl := r.cycle_shorter.le.trans h.comp.cycle_length
  obtain ⟨_,h₁,h₂⟩ := next_room a c hc hl he
  by_contra hj
  obtain ⟨k,hk⟩ := (negative_turns r.cycle (h.decreasing_tail r)).2
  have h₃ := h.copies_bound r (show 3 ≤ j by omega)
  have hu := h.C_chord
  rw [r.segment.start] at hu
  exact no_three h.p_pos (h.p_lt.trans (by norm_num)) h.t_gt h.endpoints.U_le h.endpoints.U_p
    (mul_pos h.t_pos (a.P_pos h.t_pos le_rfl)) (abs_pos.mpr c.P_ne) h₃
    (by linarith only [h₁,h₂]) hu

/-- A meeting on the decreasing branch alone extends the sequence. -/
theorem extension_at (hc : D.CyclesThrough m) (he : AllComparisons)
    (hr : D.Meeting C 1 t) (hw : D.Clear W t) :
    ∃ N, D.Pieces C W N 1 t ∧ D.partner C 1 < t ∧ 0 < D.g W t ∧ D.Pval N t < 0 := by
  obtain ⟨B,N,j,r⟩ := hr.split
  have hb := h.identify hc he r hw
  subst B
  have hj := h.one_copy hc he r hw
  subst j
  exact ⟨N,r,h.C_meeting_gt hr,h.pos,(h.next_negative r).negative⟩

end LastWindow

/-- Proposition 18.7. Maximality is used only through the absence of
a further splitting. We prove the order and the orientation before
invoking Sections 19–21. The universal quantifier over meetings of
the decreasing word includes the infinite case. -/
theorem LastPair.order (h : LastPair D m C W v) (hc : D.CyclesThrough m)
    (he : AllComparisons)
    (hmax : ¬ ∃ N t, D.Meeting C 1 t ∧ D.Pieces C W N 1 t ∧ D.partner C 1 < t ∧
      0 < D.g W t ∧ D.Pval N t < 0) :
    ∃ t, LastWindow D m C W v t ∧ D.Meeting W v t ∧
      (∀ q, D.Meeting C 1 q → t ≤ q) ∧
      (∀ B N j, D.Pieces W B N j t → orientation (turns N j) = 1) := by
  obtain ⟨t,k,hm⟩ := h.first
  refine ⟨t,k,?_,fun _ => k.decreasing_order,fun _ _ _ => k.increasing_tail hc⟩
  by_contra hx
  have hr := hm.resolve_left hx
  have hw := k.increasing.end_case.resolve_right hx
  obtain ⟨N,hN⟩ := k.extension_at hc he hr hw
  exact hmax ⟨N,t,hr,hN⟩

/-- The extension step after Proposition 21.4. The new meeting is beyond
the partner, starts strictly above zero and has exactly one negative
turn after the old prefix. -/
theorem LastPair.extend (h : LastPair D m C W v) (hc : D.CyclesThrough m)
    (he : AllComparisons) :
    ∃ N t, D.Meeting C 1 t ∧ D.Pieces C W N 1 t ∧ D.partner C 1 < t ∧
      0 < D.g W t ∧ D.Pval N t < 0 := by
  by_contra hmax
  obtain ⟨t,k,hr,_,_⟩ := h.order hc he hmax
  exact k.no_increasing_meeting hc hr

end RealPowers
