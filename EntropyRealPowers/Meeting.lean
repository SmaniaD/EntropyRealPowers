import EntropyRealPowers.Cycles
import EntropyRealPowers.Orientation

/-!
# The first meeting (Lemma 9.2)

An inverse branch starts at a terminal value y with all intermediate
points above y. Increase the terminal value until this strict condition
first fails. The inverse stays regular up to the first failure, since
its inputs remain at least y. We prove separately that the initial
point is strictly below the moving terminal value. This last fact uses
repulsion and applies also to a word with just one letter.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The complementary version of the crossing argument used for sign
lists. At a zero with positive derivative the function is negative just
to the left. -/
theorem positive_of_upcrossings {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (ha : 0 ≤ f a)
    (hd : ∀ u ∈ Icc a b, f u = 0 → 0 < deriv f u) : 0 < f b := by
  by_contra! hle
  rcases hle.eq_or_lt with he | hlt
  · have hp := hd b (right_mem_Icc.mpr hab.le) he
    have hder := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
    have hs := (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)).eventually
      (eventually_gt_nhds hp)
    obtain ⟨u,hu,hv⟩ := (hs.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hab))).exists
    rw [slope_def_field, he, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hv.2), zero_mul] at hu
    exact ha.not_gt (negative_of_upcrossings hv.1.le hf hu
      (fun _ hz ↦ hd _ (Icc_subset_Icc_right hv.2.le hz)))
  · exact ha.not_gt (negative_of_upcrossings hab.le hf hlt hd)

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

/-- Before the meeting the terminal point lies strictly below every
intermediate point. The start is allowed to be negative. -/
structure Clear (D : Model) (W : Word) (y : ℝ) : Prop where
  domain : D.Domain W y
  pos : 0 < y
  high : D.High (D.g W y) W.length y

/-- At a meeting we still have a regular branch, but a new equality
has appeared at an intermediate time. -/
structure Meeting (D : Model) (W : Word) (y t : ℝ) : Prop where
  lt : y < t
  before : ∀ v ∈ Ico y t, D.Clear W v
  domain : D.Domain W t
  minimum : ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] (D.g W t)
  hit : ∃ i, 0 < i ∧ i < W.length ∧ D.f^[i] (D.g W t) = t
  below : ∀ v ∈ Ioc y t, D.g W v < v

theorem clear_open (D : Model) (W : Word) : IsOpen {y | D.Clear W y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change D.Clear W y at hy
  have hi : ∀ᶠ u in 𝓝 y, ∀ j ∈ Ioo 0 W.length, u < D.f^[j] (D.g W u) := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro j hj
    exact continuousAt_id.eventually_lt
      ((D.continuous.iterate j).comp (D.g_continuous W)).continuousAt
      (hy.high j hj.1 hj.2)
  filter_upwards [hy.domain.eventually, eventually_gt_nhds hy.pos, hi] with u hu hp hh
  exact ⟨hu,hp,fun i a b ↦ hh i ⟨a,b⟩⟩

/-- If the endpoint of the interval increases without bound, its last
preimage cannot remain above it. Indeed f grows faster than the identity. -/
theorem not_clear_atTop (D : Model) (hw : 2 ≤ W.length) :
    ∀ᶠ v in atTop, ¬ D.Clear W v := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp D.eventual_growth
  filter_upwards [eventually_ge_atTop B] with v hv
  intro h
  have hh := h.high (W.length-1) (by omega) (by omega)
  have hlast := hB _ (hv.trans hh.le)
  rw [← iterate_succ_apply' D.f, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), h.domain.iterate] at hlast
  exact hh.not_gt hlast

/-- At a return to the minimum, even if equality occurs at an earlier
time, the inverse multiplier has absolute value below one. -/
theorem Domain.repelling_at_fixed (h : D.Domain W y) (hw : W ≠ [])
    (he : D.g W y = y) (hh : ∀ i, 0 < i → i < W.length → y ≤ D.f^[i] (D.g W y)) :
    |D.Pval W y| < 1 := by
  rw [Pval, P, abs_inv]
  apply inv_lt_one_of_one_lt₀
  apply D.repelling _ _ ((word_ne_iff W).mp hw) (h.iterate.trans he.symm)
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [iterate_zero_apply, he]; exact h.pos hw
  · exact (h.pos hw).trans_le (hh i hpos hi)

/-- Every zero of `v - g(v)` on the interval is an upward crossing. -/
theorem below_diagonal (hw : W ≠ []) (hlt : y < t) (hstart : D.g W y ≤ y)
    (h : ∀ v ∈ Icc y t, D.Domain W v ∧
      ∀ i, 0 < i → i < W.length → v ≤ D.f^[i] (D.g W v)) :
    D.g W t < t := by
  apply sub_pos.mp
  apply positive_of_upcrossings (f := fun v ↦ v - D.g W v) hlt
    (continuous_id.sub (D.g_continuous W)) (sub_nonneg.mpr hstart)
  intro v hv he
  obtain ⟨hd,hh⟩ := h v hv
  have hp := hd.repelling_at_fixed hw (sub_eq_zero.mp he).symm hh
  rw [((hasDerivAt_id' v).fun_sub hd.hasDerivAt).deriv]
  exact sub_pos.mpr ((le_abs_self _).trans_lt hp)

theorem one_letter_below (hw : W.length = 1) (h : D.Clear W y)
    (hstart : D.g W y ≤ y) (hlt : y < t) : D.g W t < t := by
  have hw' : W ≠ [] := (word_ne_iff _).mpr (by omega)
  apply below_diagonal hw' hlt hstart
  intro v hv
  have he : W.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp [hw])
  refine ⟨?_,fun i hi hiw ↦ by omega⟩
  rw [← word_decompose hw',he,List.nil_append]
  exact ⟨trivial,h.pos.trans_le hv.1⟩

/-- At the right endpoint all intermediate values are at least t.
This proves regularity there before using the inverse equation at t. -/
theorem clear_limit (hy : 0 < y) (hlt : y < t) (hh : ∀ v ∈ Ico y t, D.Clear W v) :
    D.Domain W t ∧ ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] (D.g W t) := by
  have hnear : ∀ᶠ v in 𝓝[<] t, v ∈ Ico y t := Ico_mem_nhdsLT hlt
  have ht : Tendsto id (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · apply domain_limit hy ht
    apply Eventually.frequently
    filter_upwards [hnear] with u hu
    have h := hh u hu
    refine ⟨h.domain,fun j hj hjw ↦ hu.1.trans ?_⟩
    rcases hjw.eq_or_lt with he | hlt'
    · rw [he,id_eq,h.domain.iterate]
    exact (h.high j hj hlt').le
  · intro i hi hiw
    have hf := ((D.continuous.iterate i).comp (D.g_continuous W)).continuousAt (x := t)
    exact le_of_tendsto_of_tendsto ht (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hnear.mono fun v hv ↦ ((hh v hv).high i hi hiw).le)

/-- First part of Lemma 9.2. We minimize the first failure in a compact
interval. The preceding lemma rules out a loss of regularity, leaving
only equality with an intermediate point. -/
theorem end_of_clear (hw : 2 ≤ W.length) (h : D.Clear W y) :
    ∃ t, y < t ∧ (∀ v ∈ Ico y t, D.Clear W v) ∧ D.Domain W t ∧
      (∀ i, 0 < i → i < W.length → t ≤ D.f^[i] (D.g W t)) ∧
      ∃ i, 0 < i ∧ i < W.length ∧ D.f^[i] (D.g W t) = t := by
  obtain ⟨B,hB,hb⟩ := ((D.not_clear_atTop hw).and (eventually_gt_atTop y)).exists
  let E := {v | D.Clear W v}ᶜ
  have hk : IsCompact (Icc y B ∩ E) :=
    isCompact_Icc.inter_right (D.clear_open W).isClosed_compl
  obtain ⟨t, ⟨ht, htE⟩, hleast⟩ := hk.exists_isLeast ⟨B,right_mem_Icc.mpr hb.le,hB⟩
  have hlt := ht.1.lt_of_ne (by intro he; exact htE (he ▸ h))
  have hbfr : ∀ v ∈ Ico y t, D.Clear W v := by
    intro v hv
    by_contra he
    exact hv.2.not_ge (hleast ⟨⟨hv.1, hv.2.le.trans ht.2⟩,he⟩)
  obtain ⟨hd,hm⟩ := clear_limit h.pos hlt hbfr
  refine ⟨t,hlt,hbfr,hd,hm,?_⟩
  by_contra! hne
  exact htE ⟨hd,h.pos.trans hlt,fun i hi hiw ↦
    (hm _ hi hiw).lt_of_ne (hne i hi hiw).symm⟩

/-- With the start initially below or on the diagonal, the inverse
stays strictly below the diagonal until and including the meeting. -/
theorem first_meeting (hw : 2 ≤ W.length) (h : D.Clear W y) (hstart : D.g W y ≤ y) :
    ∃ t, D.Meeting W y t := by
  obtain ⟨t,hlt,hbfr,hd,hm,hh⟩ := end_of_clear hw h
  refine ⟨t,hlt,hbfr,hd,hm,hh,?_⟩
  intro v hv
  apply below_diagonal ((word_ne_iff W).mpr (by omega)) hv.1 hstart
  intro u hu
  rcases (hu.2.trans hv.2).eq_or_lt with he | hu'
  · subst u; exact ⟨hd,hm⟩
  have hl := hbfr u ⟨hu.1,hu'⟩
  exact ⟨hl.domain,fun i hi hiw ↦ (hl.high i hi hiw).le⟩

theorem Meeting.initial (h : D.Meeting W y t) : D.Clear W y :=
  h.before y (left_mem_Ico.mpr h.lt)

theorem Meeting.pos (h : D.Meeting W y t) : 0 < t := h.initial.pos.trans h.lt

theorem Meeting.start_lt (h : D.Meeting W y t) : D.g W t < t :=
  h.below t (right_mem_Ioc.mpr h.lt)

theorem Meeting.nonempty (h : D.Meeting W y t) : W ≠ [] := by
  obtain ⟨i,hi,hiw,_⟩ := h.hit
  exact (word_ne_iff _).mpr (hi.trans hiw)

theorem Meeting.unique {r : ℝ} (h : D.Meeting W y t) (h' : D.Meeting W y r) : t = r := by
  rcases lt_trichotomy t r with hlt | he | hgt
  · obtain ⟨i,hi,hiw,he⟩ := h.hit
    exact ((h'.before t ⟨h.lt.le,hlt⟩).high i hi hiw).ne' he |>.elim
  · exact he
  · obtain ⟨i,hi,hiw,he⟩ := h'.hit
    exact ((h.before r ⟨h'.lt.le,hgt⟩).high i hi hiw).ne' he |>.elim

/-- The prefix and the repeated part obtained at the meeting. The
prefix ends at the *first* intermediate occurrence of the minimum. -/
structure Pieces (D : Model) (W A C : Word) (j : ℕ) (t : ℝ) : Prop where
  word : W = A ++ turns C j
  copies : 0 < j
  cycle : D.Cycle C t
  nonempty : A ≠ []
  domain : D.Domain A t
  start_lt : D.g A t < t
  high : D.High (D.g A t) A.length t

/-- Second part of Lemma 9.2. The first meeting time in the orbit
determines the cut. The suffix can consist of more than one turn. -/
theorem Meeting.split (h : D.Meeting W y t) :
    ∃ (A C : Word) (j : ℕ), D.Pieces W A C j t := by
  classical
  let i := Nat.find h.hit
  obtain ⟨hi,hiw,he⟩ := Nat.find_spec h.hit
  change 0 < i at hi
  change i < W.length at hiw
  change D.f^[i] (D.g W t) = t at he
  let A := W.take i
  let B := W.drop i
  have hw : W = A ++ B := (List.take_append_drop i W).symm
  have hl : A.length = i := by simp [A, Nat.min_eq_left hiw.le]
  have hr : B.length = W.length-i := by simp [B]
  have hs := h.domain.toSegment
  have hab : D.Segment (A ++ B) (D.g W t) t := hw ▸ hs
  obtain ⟨ha,hb⟩ := hab.split
  have hb' : D.g B t = t := by rw [← hab.at_cut, hl, he]
  rw [hb'] at ha hb
  have hmin : ∀ k, 0 < k → k < B.length → t ≤ D.f^[k] t := by
    intro k hk hkb
    have hle := h.minimum (k+i) (by omega) (by omega)
    rwa [iterate_add_apply, he] at hle
  have hB : B ≠ [] := (word_ne_iff _).mpr (by omega)
  obtain ⟨C,j,hc,hj,hword⟩ := hb.turns_of_minimum hB hmin
  refine ⟨A,C,j,by rw [← hword, ← hw],hj,hc,(word_ne_iff _).mpr (by omega),
    ha.domain,ha.start.trans_lt h.start_lt,?_⟩
  rw [ha.start, hl]
  intro k hk hki
  apply (h.minimum k hk (hki.trans hiw)).lt_of_ne
  intro heq
  exact Nat.find_min h.hit hki ⟨hk,hki.trans hiw,heq.symm⟩

variable {C : Word} {j : ℕ}

theorem Pieces.length (h : D.Pieces W A C j t) : W.length = A.length + j * C.length := by
  rw [h.word, List.length_append, turns_length]

theorem Pieces.prefix_shorter (h : D.Pieces W A C j t) : A.length < W.length := by
  rw [h.length]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos h.copies h.cycle.length_pos)

theorem Pieces.cycle_shorter (h : D.Pieces W A C j t) : C.length < W.length := by
  have hi := (word_ne_iff _).mp h.nonempty
  have hj := Nat.le_mul_of_pos_left C.length h.copies
  rw [h.length]
  omega

theorem Pieces.tail_nonempty (h : D.Pieces W A C j t) : turns C j ≠ [] :=
  turns_ne_nil h.cycle.nonempty h.copies

theorem Pieces.segment (h : D.Pieces W A C j t) : D.Segment W (D.g A t) t := by
  rw [h.word]
  exact h.domain.toSegment.append (h.cycle.turns_segment j)

theorem Pieces.H_eq (h : D.Pieces W A C j t) :
    D.Hval W t = D.Hval (turns C j) t + D.Pval C t ^ j * D.Hval A t := by
  have he := h.domain.toSegment.append (h.cycle.turns_segment j)
  rw [h.word, he.domain.H_append h.nonempty h.tail_nonempty,
    (h.cycle.turns_segment j).start, mul_div_cancel_right₀ _ h.cycle.pos.ne', h.cycle.P_turns]

end Model

end RealPowers
