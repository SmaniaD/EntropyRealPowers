import EntropyRealPowers.LastCommon
import EntropyRealPowers.Space

/-!
# A first common endpoint

To avoid a separate symbol for an infinite meeting time, first stop
both words at the finite value `exp 2` if they have not met by then.
The common interval estimate already rules out that possibility.

For each word we remember all intermediate inequalities strictly
before the endpoint. If the increasing and decreasing words met each
other there, they would describe the very same orbit segment. Thus
their initial order persists up to the common endpoint.
-/

noncomputable section

namespace RealPowers

open Real Set Model

namespace Last

variable {D : Model} {W V : Word} {x y z t u : ℝ}

/-- Two high segments from the same starting point to the same terminal
point have the same length, hence the same signs. -/
theorem same_word (h : D.Segment W x t) (k : D.Segment V x t) (hw : W ≠ []) (hv : V ≠ [])
    (h₁ : D.High x W.length t) (h₂ : D.High x V.length t) : W = V := by
  apply h.unique k
  rcases lt_trichotomy W.length V.length with hl|he|hl
  · exact ((h₂ _ ((word_ne_iff _).mp hw) hl).ne h.iterate.symm).elim
  · exact he
  · exact ((h₁ _ ((word_ne_iff _).mp hv) hl).ne k.iterate.symm).elim

theorem no_hit (r : D.Meeting W x t) (h : D.Clear W t) : False := by
  obtain ⟨i,hi,hw,he⟩ := r.hit
  exact (h.high i hi hw).ne he.symm

/-- The prefix of the parameter interval ending at or before a meeting. -/
structure Run (D : Model) (W : Word) (x t : ℝ) : Prop where
  lt : x < t
  before : ∀ y ∈ Ico x t, D.Clear W y
  end_case : D.Clear W t ∨ D.Meeting W x t

theorem Run.domain (r : Run D W x t) : D.Domain W t :=
  r.end_case.elim (fun k => k.domain) (fun k => k.domain)

theorem Run.restrict (r : Run D W x t) (hu : x < u) (hu' : u ≤ t) : Run D W x u := by
  rcases hu'.eq_or_lt with he|hl
  · rwa [he]
  exact ⟨hu,fun _ hy => r.before _ ⟨hy.1,hy.2.trans hl⟩,Or.inl (r.before _ ⟨hu.le,hl⟩)⟩

theorem capped (hw : W ≠ []) (hd : D.Clear W x) (hx : D.g W x ≤ x) (ht : x < t) :
    ∃ u, Run D W x u ∧ u ≤ t ∧ (u = t ∨ D.Meeting W x u) := by
  by_cases hl : 2 ≤ W.length
  · obtain ⟨u,r⟩ := first_meeting hl hd hx
    rcases le_or_gt u t with he|he
    · exact ⟨u,⟨r.lt,r.before,Or.inr r⟩,he,Or.inr r⟩
    · have h : Run D W x u := ⟨r.lt,r.before,Or.inr r⟩
      exact ⟨t,h.restrict ht he.le,le_rfl,Or.inl rfl⟩
  have hn := (word_ne_iff _).mp hw
  have hw' : W.length = 1 := by omega
  have clear (y : ℝ) (hy : x ≤ y) : D.Clear W y := by
    refine ⟨?_,hd.pos.trans_le hy,fun i hi hi' => by omega⟩
    have he : W.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp [hw'])
    rw [← word_decompose hw,he,List.nil_append]
    exact ⟨trivial,hd.pos.trans_le hy⟩
  exact ⟨t,⟨ht,fun _ hy => clear _ hy.1,Or.inl (clear _ ht.le)⟩,le_rfl,Or.inl rfl⟩

end Last

open Last

/-- The common interval. At least one meeting will occur at its right
endpoint. We keep that choice outside the structure. -/
structure LastWindow (D : Model) (m : ℕ) (C W : Word) (v t : ℝ) : Prop
    extends LastPair D m C W v where
  increasing : Run D W v t
  decreasing : Run D C 1 t
  partner_le : D.partner C 1 ≤ t
  ordered : D.g W t ≤ D.g C t

variable {D : Model} {C W : Word} {m : ℕ} {v t y : ℝ}

namespace LastPair

variable (h : LastPair D m C W v)
include h

theorem clear_C : D.Clear C 1 := by
  refine ⟨h.comp.cycle.domain,one_pos,?_⟩
  rw [h.comp.cycle.start]
  exact h.comp.cycle.high

theorem clear_W : D.Clear W v :=
  ⟨h.comp.other,zero_lt_one.trans h.comp.terminal,h.comp.high_v⟩

theorem before_partner_C (ht : 1 ≤ t) (hb : t ≤ D.partner C 1) : D.Clear C t := by
  have hp := zero_lt_one.trans_le ht
  exact ⟨(h.negativeCycle.domain_pair hp hb).1,hp,(h.negativeCycle.g_high hp hb).weaken hb⟩

theorem before_partner_W (ht : v < t) (hb : t < D.partner C 1) : D.Clear W t := by
  have hn := h.negativeCycle
  have hp := zero_lt_one.trans h.comp.terminal
  have ht' := hp.trans ht
  have hs := hn.continue_prefix h.comp.other.toSegment h.comp.other_lt h.comp.v_mem
    h.comp.other_high (u := t^D.α)
    ⟨rpow_lt_rpow hp.le ht D.α_pos,rpow_lt_rpow ht'.le hb D.α_pos⟩
  rw [D.G_root h.nonempty,D.signedDomain_root h.nonempty ht'] at hs
  exact ⟨hs.1,ht',hn.high_terminal ⟨(h.comp.terminal.trans ht).le,hb⟩ hs.2.1 hs.1.iterate⟩

theorem partner_interval : Interval D C W (D.partner C 1) := by
  have hn := h.negativeCycle
  have hw := (D.signedDomain_root h.nonempty hn.partner_pos).mp (h.comp.signed_A h.orient)
  apply h.interval hn.lt_partner hw hn.partner_domain
  rw [← D.G_root h.nonempty,← D.G_root hn.nonempty]
  exact h.comp.G_le h.orient

theorem initial_order : D.g W v < D.g C v := by
  have hn := h.negativeCycle
  have hv := h.comp.v_mem
  have hd := (hn.domain_pair (zero_lt_one.trans_le hv.1) hv.2.le).1
  have hg := hn.g_decreases hd hn.partner_domain hv.2
  rw [← D.G_root hn.nonempty (D.partner C 1)] at hg
  exact (h.comp.x_lt h.orient).trans hg

/-- The words cannot cross while both segments satisfy the strict
intermediate inequalities. -/
theorem end_order (rw' : Run D W v t) (rc : Run D C 1 t) : D.g W t ≤ D.g C t := by
  by_contra! he
  have hg := (D.g_continuous W).sub (D.g_continuous C)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo rw'.lt.le hg.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨sub_neg.mpr h.initial_order,sub_pos.mpr he⟩)
  have hw := rw'.before y ⟨hy.1.le,hy.2⟩
  have hc := rc.before y ⟨(h.comp.terminal.trans hy.1).le,hy.2⟩
  have hx : D.g W y = D.g C y := sub_eq_zero.mp hy'
  have hh := hw.high
  rw [hx] at hh
  have heq := same_word (show D.Segment W (D.g C y) y from ⟨hw.domain,hx⟩)
    hc.domain.toSegment h.nonempty h.comp.cycle.nonempty hh hc.high
  have ho := h.orient
  rw [heq,h.negativeCycle.oriented] at ho
  norm_num at ho

/-- The cap is beyond the partner. The estimate for a common
interval forces a meeting before that cap. -/
theorem first :
    ∃ t, LastWindow D m C W v t ∧ (D.Meeting W v t ∨ D.Meeting C 1 t) := by
  have hn := h.negativeCycle
  have hb : D.partner C 1 < exp 2 := by
    rw [← log_lt_iff_lt_exp hn.partner_pos]
    linarith only [h.partner_interval.U_le]
  obtain ⟨x,hx,_,hx'⟩ := capped h.nonempty h.clear_W
    (h.comp.other_lt.trans h.comp.terminal).le (h.comp.v_mem.2.trans hb)
  obtain ⟨y,hy,_,hy'⟩ := capped hn.nonempty h.clear_C hn.start.le (hn.lt_partner.trans hb)
  have hxβ : D.partner C 1 ≤ x := by
    rcases hx' with he|r
    · exact hb.le.trans_eq he.symm
    exact le_of_not_gt fun hlt => no_hit r (h.before_partner_W r.lt hlt)
  have hyβ : D.partner C 1 < y := by
    rcases hy' with he|r
    · exact hb.trans_eq he.symm
    exact lt_of_not_ge fun hle => no_hit r (h.before_partner_C r.lt.le hle)
  let t := min x y
  have ht : D.partner C 1 ≤ t := le_min hxβ hyβ.le
  have hw := hx.restrict (h.comp.v_mem.2.trans_le ht) (min_le_left _ _)
  have hc := hy.restrict (hn.lt_partner.trans_le ht) (min_le_right _ _)
  have hord := h.end_order hw hc
  refine ⟨t,⟨h,hw,hc,ht,hord⟩,?_⟩
  have hU := (h.interval hc.lt hw.domain hc.domain hord).U_le
  have hlt : t < exp 2 := by
    rw [← log_lt_iff_lt_exp (zero_lt_one.trans hc.lt)]
    linarith only [hU]
  rcases le_total x y with hle|hle
  · have ht' : t = x := min_eq_left hle
    rw [ht'] at hlt ⊢
    exact Or.inl (hx'.resolve_left hlt.ne)
  · have ht' : t = y := min_eq_right hle
    rw [ht'] at hlt ⊢
    exact Or.inr (hy'.resolve_left hlt.ne)

end LastPair

namespace LastWindow

variable (h : LastWindow D m C W v t)
include h

theorem t_gt : 1 < t := h.decreasing.lt

theorem t_pos : 0 < t := zero_lt_one.trans h.t_gt

theorem endpoints : Interval D C W t :=
  h.interval h.t_gt h.increasing.domain h.decreasing.domain h.ordered

theorem pos : 0 < D.g W t := h.other_pos.trans
  (D.g_strictMono h.orient h.comp.other h.increasing.domain h.increasing.lt)

theorem C_lt : D.g C t < 1 :=
  (h.negativeCycle.g_decreases h.comp.cycle.domain h.decreasing.domain h.t_gt).trans_eq
    h.comp.cycle.start

theorem W_lt : D.g W t < 1 := h.ordered.trans_lt h.C_lt

theorem U_pos : 0 < log t := log_pos h.t_gt

theorem C_meeting_gt (r : D.Meeting C 1 t) : D.partner C 1 < t :=
  lt_of_not_ge fun hle => no_hit r (h.before_partner_C h.t_gt.le hle)

end LastWindow

end RealPowers
