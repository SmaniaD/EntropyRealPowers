import EntropyRealPowers.LastTurns

/-!
# Derivative at the meeting of a positive landing

The gap at a meeting always controls one factor of the derivative.
If the prefix is negative we use the gap for that prefix and repulsion
on the tail. If the prefix is positive, the gap controls the tail and
the prefix is a shorter positive landing. This is the only recursive
step in Lemma 19.1.
-/

noncomputable section

namespace RealPowers.Last.Landing

open Real Set Model

variable {D : Model} {W C B : Word} {m j : ℕ} {q U b : ℝ}

/-- A prefix ending at the minimum of a complete return. -/
theorem prefix_landing (r : D.Pieces W B C j q) (hz : 0 < D.g W q) :
    D.Landing B (D.g B q) q :=
  ⟨r.domain.toSegment,r.nonempty,(hz.trans_eq r.segment.start).le,r.start_lt,r.high⟩

theorem product (r : D.Pieces W B C j q) :
    D.Pval W q = D.Pval B q * D.Pval (turns C j) q := by
  have hd := r.domain.toSegment.append (r.cycle.turns_segment j)
  rw [r.word, hd.domain.P_append, (r.cycle.turns_segment j).start]

/-- In units of the new minimum exactly one of the two factors needs
a bound by `e`. The other is controlled by the available space. -/
theorem meeting_unit (r : D.Pieces W B C j 1) (hz : 0 < D.g W 1)
    (ho : orientation W = 1) (hs : D.SignThrough m) (hl : W.length ≤ m)
    (ih : Positive D m B → D.Pval B 1 < exp 1) :
    D.Pval W 1 ≤ exp 1 * (1 - D.g W 1) / 2 := by
  have hb := prefix_landing r hz
  have h₁ := r.prefix_shorter.le.trans hl
  have h₂ := r.cycle_shorter.le.trans hl
  apply (le_abs_self _).trans
  rw [product r, abs_mul, r.segment.start]
  rcases orientation_cases B with hp|hn
  · have he : orientation (turns C j) = 1 := by
      rwa [r.word,orientation_append,hp,one_mul] at ho
    have ht := turns_gap r.cycle hs h₂ r.copies he hb
    have hd := ih ⟨hb,hz.trans_eq r.segment.start,hp,⟨C,r.cycle⟩,hs,h₁⟩
    rw [abs_of_pos (r.domain.orientation_pos.mpr hp)]
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos 1).le,
      mul_le_mul_of_nonneg_right hd.le (abs_nonneg (D.Pval (turns C j) 1))]
  · have ht := negative_gap hb r.cycle hs h₁ hn
    have he : |D.Pval (turns C j) 1| ≤ exp 1 := by
      rw [r.cycle.P_turns, abs_pow]
      exact (pow_le_one₀ (abs_nonneg _) r.cycle.P_lt.le).trans
        (Real.one_le_exp (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos 1).le,
      mul_le_mul_of_nonneg_left he (abs_nonneg (D.Pval B 1))]

namespace Positive

variable (h : Positive D m W)
include h

theorem clear : D.Clear W 1 := ⟨h.landing.domain,one_pos,h.landing.high⟩

theorem meeting_pos (r : D.Meeting W 1 q) : 0 < D.g W q :=
  h.pos.trans (D.g_strictMono h.orient h.landing.domain r.domain r.lt)

theorem meeting_inductive (r : D.Meeting W 1 q)
    (ih : ∀ (D' : Model) (B : Word), B.length < W.length →
      Positive D' m B → D'.Pval B 1 < exp 1) :
    q * D.Pval W q ≤ exp 1 * (q - D.g W q) / 2 := by
  obtain ⟨B,C,j,p⟩ := r.split
  have hd := p.normalize.segment.domain
  have hg := hd.rescale_g
  have hp := hd.rescale_Pval
  rw [mul_one] at hg hp
  have hz := pos_of_mul_pos_right ((h.meeting_pos r).trans_eq hg.symm) r.pos.le
  have hm := meeting_unit p.normalize hz h.orient (h.sign.rescale q r.pos) h.length
    (ih _ B p.prefix_shorter)
  rw [hp] at hm
  rw [← hg]
  linarith only [mul_le_mul_of_nonneg_left hm r.pos.le]

/-- Either the branch reaches the prescribed value before meeting,
or we have a finite meeting at a smaller or equal value. -/
theorem reach (hq : 1 < q) : (D.Clear W q ∧ D.g W q < q) ∨
    ∃ t, D.Meeting W 1 t ∧ t ≤ q := by
  by_cases hl : 2 ≤ W.length
  · obtain ⟨t,ht⟩ := first_meeting hl h.clear h.landing.lt.le
    rcases le_or_gt t q with hle|hlt
    · exact Or.inr ⟨t,ht,hle⟩
    · exact Or.inl ⟨ht.before q ⟨hq.le,hlt⟩,ht.below q ⟨hq,hlt.le⟩⟩
  have hn := (word_ne_iff _).mp h.landing.nonempty
  have hw : W.length = 1 := by omega
  refine Or.inl ⟨⟨?_,zero_lt_one.trans hq,fun i a b => by omega⟩,
    one_letter_below hw h.clear h.landing.lt.le hq⟩
  have he : W.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp [hw])
  rw [← word_decompose h.landing.nonempty,he,List.nil_append]
  exact ⟨trivial,zero_lt_one.trans hq⟩

theorem displacement (hu : 0 < U) (hd : D.Domain W (exp U)) (hb : b ≤ A D W 1) :
    D.g W 1 + D.Pval W 1 * tangent D.α U b ≤ D.g W (exp U) := by
  obtain ⟨ha,ht⟩ := ordinary_area h.landing.domain hd h.landing.nonempty hu
  have hg := D.g_strictMono h.orient h.landing.domain hd (one_lt_exp_iff.mpr hu)
  have hp := h.P_pos one_pos le_rfl
  rw [abs_of_pos (sub_pos.mpr hg),abs_of_pos hp] at ht
  exact (le_sub_iff_add_le'.mp
    ((mul_le_mul_of_nonneg_left (tangent_mono hb ha) hp.le).trans ht))

theorem scaled (hu : 0 < U) (hu' : U ≤ 4) (hd : D.Domain W (exp U)) :
    D.Pval W 1 ≤ exp U * D.Pval W (exp U) := by
  have ht := ordinary_scaled h.landing.domain hd h.landing.nonempty hu hu'
    (h.coeff_lower one_pos le_rfl)
  rwa [abs_of_pos (h.P_pos one_pos le_rfl),abs_of_pos (hd.orientation_pos.mpr h.orient)] at ht

/-- The estimate at every finite meeting implies the diagonal estimate.
If the meeting occurs before `e`, use the chord in the logarithmic
variable proved in `LastLandingDiagonal`. -/
theorem diagonal_of_meeting
    (hm : ∀ t, D.Meeting W 1 t → t * D.Pval W t ≤ exp 1 * (t - D.g W t) / 2)
    (hb : b < 1) (hb' : b ≤ A D W 1) (ha : b = D.α ^ 2 ∨ 1.85 ≤ D.Pval W 1) :
    D.Pval W 1 ≤ (exp 1 - D.g W 1) * (d D.α 1 - b) / 2 := by
  apply diagonal D.α_pos D.α_lt h.pos h.landing.lt (h.P_pos one_pos le_rfl) hb ha
  rcases h.reach (one_lt_exp_iff.mpr one_pos) with ⟨hd,hg⟩|⟨t,r,ht⟩
  · exact Or.inl (by linarith only [h.displacement one_pos hd.domain hb',hg])
  · have hu := log_pos r.lt
    have hu' := (log_le_iff_le_exp r.pos).mpr ht
    have hd : D.Domain W (exp (log t)) := by rw [exp_log r.pos]; exact r.domain
    have hd' := h.displacement hu hd (h.coeff_lower one_pos le_rfl)
    have hs := h.scaled hu (by linarith only [hu']) hd
    rw [exp_log r.pos] at hs
    exact Or.inr ⟨log t,_,hu,hu',hd',by rw [exp_log r.pos]; exact hs.trans (hm t r)⟩

theorem bound_of_meeting
    (hm : ∀ t, D.Meeting W 1 t → t * D.Pval W t ≤ exp 1 * (t - D.g W t) / 2) :
    D.Pval W 1 ≤ (1 - 5 * D.α ^ 2 / 12) * (exp 1 - D.g W 1) := by
  have hw := pow_lt_one₀ D.α_pos.le D.α_lt (by decide : 2 ≠ 0)
  have hd := h.diagonal_of_meeting hm hw (h.coeff_lower one_pos le_rfl) (Or.inl rfl)
  have hg := h.landing.lt.trans (one_lt_exp_iff.mpr one_pos)
  linarith only [hd,mul_le_mul_of_nonneg_left (d_upper D.α_pos one_pos) (sub_pos.mpr hg).le]

/-- The induction in Lemma 19.1 only changes the model by rescaling.
The number of permitted letters `m` in the sign hypothesis stays fixed. -/
theorem P_lt_exp : D.Pval W 1 < exp 1 := by
  induction W using WellFounded.induction (measure (fun w : Word => w.length)).wf
      generalizing D with
  | h W ih =>
    have hm := h.bound_of_meeting (fun _ r =>
      h.meeting_inductive r (fun D' B hl hb => ih B hl hb))
    have hg := h.landing.lt.trans (one_lt_exp_iff.mpr one_pos)
    linarith only [hm,h.pos,mul_nonneg (sq_nonneg D.α) (sub_pos.mpr hg).le]

theorem meeting (r : D.Meeting W 1 q) :
    q * D.Pval W q ≤ exp 1 * (q - D.g W q) / 2 :=
  h.meeting_inductive r (fun _ _ _ hb => hb.P_lt_exp)

theorem bound :
    D.Pval W 1 ≤ (1 - 5 * D.α ^ 2 / 12) * (exp 1 - D.g W 1) :=
  h.bound_of_meeting (fun _ r => h.meeting r)

end Positive

end RealPowers.Last.Landing
