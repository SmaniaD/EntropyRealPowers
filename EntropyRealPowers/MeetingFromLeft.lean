import EntropyRealPowers.Meeting
import EntropyRealPowers.BranchContinuation

/-!
# Obtaining a first meeting from a negative cycle

In the five-step example of Section 9 we know the two pieces at the
meeting, and we want an initial value just to its left. We give the
argument for any prefix followed by one negative turn. Near the terminal
value t the only intermediate point which can approach t is the joining
point of the two pieces. Decreasing the endpoint moves this point up.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {A C : Word} {t : ℝ}

/-- The joining point is the only intermediate equality at t. -/
theorem Pieces.single_minimum (h : D.Pieces (A ++ C) A C 1 t) {i : ℕ}
    (hi : 0 < i) (hi' : i < (A ++ C).length) :
    t ≤ D.f^[i] (D.g (A ++ C) t) ∧
      (D.f^[i] (D.g (A ++ C) t) = t ↔ i = A.length) := by
  have he := h.domain.iterate
  rw [h.segment.start]
  rcases lt_trichotomy i A.length with hlt | rfl | hgt
  · exact ⟨(h.high i hi hlt).le, iff_of_false (h.high i hi hlt).ne' hlt.ne⟩
  · exact ⟨he.ge, iff_of_true he rfl⟩
  · have e : D.f^[i] (D.g A t) = D.f^[i-A.length] t := by
      exact (congrArg (fun k ↦ D.f^[k] (D.g A t)) (Nat.sub_add_cancel hgt.le).symm).trans
        (by rw [iterate_add_apply, he])
    rw [List.length_append] at hi'
    have hlt := h.cycle.high (i-A.length) (by omega) (by omega)
    rw [e]
    exact ⟨hlt.le, iff_of_false hlt.ne' hgt.ne'⟩

/-- Suppose the prefix starts strictly between zero and t. For every
nearby terminal point below t the first meeting occurs exactly at t. -/
theorem Pieces.meeting_from_left (h : D.Pieces (A ++ C) A C 1 t)
    (hn : D.Pval C t < 0) (hx : 0 < D.g A t) :
    ∃ l < t, ∀ y ∈ Ioo l t, D.Meeting (A ++ C) y t ∧ 0 < D.g (A ++ C) y := by
  have hc := D.g_continuous (A ++ C)
  have ha : ∀ᶠ y in 𝓝 t, D.High (D.g (A ++ C) y) A.length t :=
    (high_open D hc A.length t).mem_nhds (by
      change D.High (D.g (A ++ C) t) A.length t
      rw [h.segment.start]
      exact h.high)
  have hb : ∀ᶠ y in 𝓝 t, D.High (D.g C y) C.length t :=
    (high_open D (D.g_continuous C) C.length t).mem_nhds (by
      change D.High (D.g C t) C.length t
      rw [h.cycle.start]
      exact h.cycle.high)
  have he : ∀ᶠ y in 𝓝 t, y < t →
      D.Clear (A ++ C) y ∧ 0 < D.g (A ++ C) y ∧ D.g (A ++ C) y < y := by
    have hp := hc.continuousAt.eventually (lt_mem_nhds (h.segment.start.symm ▸ hx))
    have hl := hc.continuousAt.eventually_lt continuousAt_id (h.segment.start.trans_lt h.start_lt)
    filter_upwards [h.segment.domain.eventually, ha, hb, hp, hl] with y hd h₁ h₂ hp' hl' hy
    refine ⟨⟨hd, hp'.trans hl', ?_⟩, hp', hl'⟩
    obtain ⟨hdc, hda⟩ := (D.domain_append A C y).mp hd
    have hmid := D.g_strictAnti (h.cycle.domain.orientation_neg.mp hn) hdc h.cycle.domain hy
    rw [h.cycle.start] at hmid
    rw [g_append] at h₁ ⊢
    exact hda.toSegment.high_join (h₁.weaken hy.le) (hy.trans hmid) (h₂.weaken hy.le)
  obtain ⟨l,u,hu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have hbefore := fun y (hy : y ∈ Ioo l t) ↦ hsub ⟨hy.1, hy.2.trans hu.2⟩ hy.2
  refine ⟨l,hu.1,fun y hy ↦ ⟨⟨hy.2,?_, h.segment.domain, ?_, ?_, ?_⟩, (hbefore y hy).2.1⟩⟩
  · exact fun v hv ↦ (hbefore v ⟨hy.1.trans_le hv.1,hv.2⟩).1
  · exact fun i hi hi' ↦ (h.single_minimum hi hi').1
  · refine ⟨A.length,(word_ne_iff _).mp h.nonempty, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.lt_add_of_pos_right h.cycle.length_pos
    · rw [h.segment.start, h.domain.iterate]
  · intro v hv
    rcases hv.2.eq_or_lt with rfl | hlt
    · exact h.segment.start.trans_lt h.start_lt
    · exact (hbefore v ⟨hy.1.trans hv.1,hlt⟩).2.2

end Model

end RealPowers
