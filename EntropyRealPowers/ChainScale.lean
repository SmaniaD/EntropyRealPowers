import EntropyRealPowers.ChainDefs
import EntropyRealPowers.MeetingScale

/-!
# Returning to the original unit of a chain

We temporarily divide by the last minimum t to compare two meetings.
If the comparison gives a new splitting, the meeting, landing and
partner must all be written in the same unit as the previous chain.
In particular we prove that the partner scales by t by passing to
the limit in its defining sequence of visits.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

variable {N : Word}

/-- The negative cycle remains negative when the minimum is made one. -/
theorem NegativeCycle.normalize_unit (h : D.NegativeCycle C t) :
    (D.rescale t h.pos).NegativeCycle C 1 := by
  have hc := h.toCycle.normalize
  refine ⟨hc,?_⟩
  rw [hc.domain.rescale_Pval,mul_one]
  exact h.negative

theorem NegativeCycle.turn_scale (h : D.NegativeCycle C t) (i : ℕ) :
    t * (D.rescale t h.pos).turnPoint C 1 i = D.turnPoint C t i := by
  induction i with
  | zero => rw [turnPoint_zero,turnPoint_zero,mul_one]
  | succ i ih =>
    rw [turnPoint_succ,turnPoint_succ,(h.normalize_unit.stage_flip i).rescale_g,ih]

theorem NegativeCycle.partner_scale (h : D.NegativeCycle C t) :
    t * (D.rescale t h.pos).partner C 1 = D.partner C t := by
  have ht := (tendsto_const_nhds (x := t)).mul h.normalize_unit.stages_tendsto
  have he : (fun i ↦ t * (D.rescale t h.pos).turnPoint C 1 i) = D.turnPoint C t :=
    funext h.turn_scale
  apply tendsto_nhds_unique _ h.stages_tendsto
  rwa [← he]

/-- The new suffix and the old prefix form the same words after the
change of unit. -/
theorem Pieces.restore {ht : 0 < t} (h : (D.rescale t ht).Pieces W A C j y) :
    D.Pieces W A C j (t*y) := by
  refine ⟨h.word,h.copies,(D.rescale_cycle _ ht _ _).mp h.cycle,h.nonempty,
    (D.rescale_domain _ ht _ _).mp h.domain,?_,?_⟩
  · rw [← h.domain.rescale_g]
    exact mul_lt_mul_of_pos_left h.start_lt ht
  · rw [← h.domain.rescale_g,← D.rescale_high t ht]
    exact h.high

/-- Restore the entire interval of a meeting. The lower endpoint is
one in the normalized coordinates. -/
theorem Meeting.restore {ht : 0 < t} (h : (D.rescale t ht).Meeting W 1 y) :
    D.Meeting W t (t*y) := by
  let M := D.rescale t ht
  have he (i : ℕ) : t * M.f^[i] (M.g W y) = D.f^[i] (D.g W (t*y)) := by
    rw [D.rescale_iterate t ht,h.domain.rescale_g]
  refine ⟨lt_mul_of_one_lt_right ht h.lt,?_,(D.rescale_domain t ht _ _).mp h.domain,?_,?_,?_⟩
  · intro z hz
    have hv : z/t ∈ Ico 1 y := ⟨(one_le_div ht).mpr hz.1,
      (div_lt_iff₀ ht).mpr (hz.2.trans_eq (mul_comm _ _))⟩
    have hc := (Clear.rescale_iff D t ht W (z/t)).mp (h.before _ hv)
    rwa [mul_div_cancel₀ _ ht.ne'] at hc
  · intro i hi hiw
    rw [← he]
    exact mul_le_mul_of_nonneg_left (h.minimum _ hi hiw) ht.le
  · obtain ⟨i,hi,hiw,hv⟩ := h.hit
    refine ⟨i,hi,hiw,?_⟩
    rw [← he]
    exact congrArg (fun z ↦ t*z) hv
  · intro z hz
    have hv : z/t ∈ Ioc 1 y := ⟨(one_lt_div ht).mpr hz.1,
      (div_le_iff₀ ht).mpr (hz.2.trans_eq (mul_comm _ _))⟩
    have hd := h.initial.domain.interval h.domain (Icc_subset_uIcc (Ioc_subset_Icc_self hv))
    have hm := mul_lt_mul_of_pos_left (h.below _ hv) ht
    rwa [hd.rescale_g,mul_div_cancel₀ _ ht.ne'] at hm

/-- A further splitting of the last cycle in its own units gives a
strictly shorter cycle at the end of a longer chain. -/
theorem Chain.extend_normalized (h : D.Chain A C W t)
    (hm : (D.rescale t h.cycle.pos).Meeting W 1 y)
    (hp : (D.rescale t h.cycle.pos).Pieces W A N 1 y)
    (hb : (D.rescale t h.cycle.pos).partner W 1 < y)
    (hx : 0 < (D.rescale t h.cycle.pos).g A y)
    (hn : (D.rescale t h.cycle.pos).Pval N y < 0) : D.Chain A C N (t*y) := by
  apply Chain.next h hm.restore hp.restore
  · rw [← h.cycle.partner_scale]
    exact mul_lt_mul_of_pos_left hb h.cycle.pos
  · rw [← hp.domain.rescale_g]
    exact mul_pos h.cycle.pos hx
  · rwa [← hp.cycle.domain.rescale_Pval]

/-- A maximal chain can be chosen by minimizing the period of its last
cycle. The period decreases at each genuine extension. This avoids
having to enumerate all inverse words of bounded length. -/
theorem NegativeCycle.exists_terminal_chain (h : D.NegativeCycle C 1) (A : Word) :
    ∃ (N : Word) (t : ℝ), D.Chain A C N t ∧
      ∀ (R : Word) (s : ℝ), D.Chain A C R s → N.length ≤ R.length := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (N : Word) (t : ℝ), D.Chain A C N t ∧ N.length = k
  have he : ∃ k, P k := ⟨C.length,C,1,Chain.initial h,rfl⟩
  obtain ⟨N,t,hc,hN⟩ := Nat.find_spec he
  refine ⟨N,t,hc,?_⟩
  intro R s hR
  rw [hN]
  exact Nat.find_min' he ⟨R,s,hR,rfl⟩

/-- Consequence of choosing a minimal period. In the final argument
we produce such an extension in the unit of that minimum. -/
theorem NegativeCycle.no_infinite_extension (h : D.NegativeCycle C 1) (A : Word)
    (he : ∀ (N : Word) (t : ℝ) (hc : D.Chain A C N t),
      ∃ (R : Word) (s : ℝ), (D.rescale t hc.cycle.pos).Meeting N 1 s ∧
        (D.rescale t hc.cycle.pos).Pieces N A R 1 s ∧
        (D.rescale t hc.cycle.pos).partner N 1 < s ∧
        0 < (D.rescale t hc.cycle.pos).g A s ∧ (D.rescale t hc.cycle.pos).Pval R s < 0) :
    False := by
  obtain ⟨N,t,hc,hmin⟩ := h.exists_terminal_chain A
  obtain ⟨R,s,hm,hp,hb,hx,hn⟩ := he N t hc
  exact hp.cycle_shorter.not_ge (hmin R _ (hc.extend_normalized hm hp hb hx hn))

end Model

end RealPowers
