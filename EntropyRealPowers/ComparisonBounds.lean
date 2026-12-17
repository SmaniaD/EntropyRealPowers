import EntropyRealPowers.ComparisonVisits

/-!
# Comparison with a negative cycle

We finish Proposition 10.2. In the first two ranges we argue by
decreasing induction on the visits, starting at entry and ending
at the terminal value one. For a large inverse multiplier the
displacement over two turns identifies the entire word. There the
remaining estimate is the one-visit calculation.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

namespace VisitList

variable (h : D.VisitList m C A B v j)
include h

/-- Small multiplier. The induction bound depends on the position of
the visit. At the terminal value it is exactly 1+α. -/
theorem small_visit (hs : D.SignThrough m)
    (hp : (1+D.α)*|D.Pval C 1| ≤ 1)
    (hC : (1+D.α)*|D.Pval C 1| ≤ D.Hval C 1) (hi : i ≤ j) :
    D.visitH C B j i ≤ J D.α (D.visitArg C i) := by
  refine Nat.decreasingInduction' (motive := fun n ↦ D.visitH C B j n ≤ J D.α (D.visitArg C n))
    ?_ hi ?_
  · intro n hn _ ih
    rw [h.step_eq hn]
    rw [h.arg_succ] at ih
    exact (h.step_data n).small D.α_pos D.α_lt h.negCycle.p_pos hp hC ih
  · exact (h.entry_bound hs).trans
      (entry_le_J D.α_pos D.α_lt (h.step_data j).tpos h.b_gt.le)

theorem small (hs : D.SignThrough m) (hp : |D.Pval C 1| ≤ 1/M₀ D.α) :
    D.Hval A 1 ≤ 1+D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  have hb := h.bound
  have hle := (small_iff D.α_pos).mp hp
  rw [CycleBound,D.threshold_eq_h₀,min_eq_right hle] at hb
  apply small_result h.negCycle.p_pos hb
  have h₀ := h.small_visit hs (hle.trans (h₀_le_one D.α_lt.le)) hb (Nat.zero_le j)
  rwa [h.visitH_zero,visitArg_zero,J_one D.α_pos] at h₀

/-- Intermediate multiplier. The last visit in the backwards list
controls all the preceding ones. -/
theorem medium_visit (hs : D.SignThrough m) (hp : 1/M₀ D.α < |D.Pval C 1|)
    (hC : h₀ D.α ≤ D.Hval C 1) (hi : i ≤ j) :
    D.visitH C B j i ≤ J₀ D.α := by
  have hr : D.Hval C 1 < 1 → D.visitArg C j ≤ 1+2*D.α := fun hc ↦
    h.cycle.data.argument_le D.α_pos D.α_lt hp hc (h.arg_mem j).1 h.G_mem
      ((h.cycle.domain.signed_one h.cycle.nonempty).tangent (h.arg_signed j))
  refine Nat.decreasingInduction' (motive := fun n ↦ D.visitH C B j n ≤ J₀ D.α) ?_ hi ?_
  · intro n hn _ ih
    rw [h.step_eq hn]
    exact (h.step_data n).medium D.α_pos D.α_lt hC
      (fun hc ↦ (h.arg_le hn.le).trans (hr hc)) (h.arg_le hn.le) h.G_mem
      ((h.neg_signed n).tangent (h.arg_signed j)) ih
  · apply (h.entry_bound hs).trans
    apply (entry_le_one_add D.α_pos D.α_lt (h.step_data j).tpos (h.arg_mem j).2.le).trans
    unfold J₀
    linarith only [D.α_pos]

/-- At zero visits the entry estimate is already sufficient. If there
is a visit use the final improvement of the induction estimate. -/
theorem medium_upper (hs : D.SignThrough m) (hp : 1/M₀ D.α < |D.Pval C 1|)
    (hp' : |D.Pval C 1| ≤ P₀) (hC : h₀ D.α ≤ D.Hval C 1) :
    D.Hval A 1 ≤ h₀ D.α/P₀ := by
  rw [← h.visitH_zero]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst j
    have he := h.entry_bound hs
    rw [visitArg_zero] at he
    have hpC := hp'.trans ((P₀_lt_h₀ D.α_pos D.α_lt.le).le.trans hC)
    have hg := h.negCycle.first_displacement.first_grow_simple
      D.α_pos D.α_lt h.negCycle.p_pos hpC
    have hr := (h.negCycle.next_argument_mem (t := 1) ⟨le_rfl,h.b_gt.le⟩).2
    exact he.trans (medium_entry D.α_pos D.α_lt hp (hg.trans hr))
  · rw [h.step_eq hj]
    exact (h.step_data 0).medium_last D.α_pos D.α_lt h.negCycle.p_pos hp' hC
      (h.medium_visit hs hp hC hj) (D.visitArg_zero C)

theorem medium (hs : D.SignThrough m) (hp : 1/M₀ D.α < |D.Pval C 1|)
    (hp' : |D.Pval C 1| ≤ P₀) (hC : h₀ D.α ≤ D.Hval C 1) :
    D.Hval A 1 ≤ 1+D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  have hh := medium_result D.α_pos hp hp' hC (h.medium_upper hs hp hp' hC)
  exact ⟨hh.1.le,hh.2⟩

/-- Large multiplier. The return interval reaches zero, forcing the
entry prefix to be C. It cannot end at index zero since C starts
at one there. An index of at least two would contradict positivity
at entry. -/
theorem forced (hp : P₀ ≤ |D.Pval C 1|) (hC : h₀ D.α ≤ D.Hval C 1) :
    B = C ∧ j = 1 ∧ A = C ++ flipLast C ∧ 0 < D.G C (D.G C (-1)^D.α) := by
  have hb := h.entry_eq (h.negCycle.forced_negative hp hC).le
  have hj : j = 1 := by
    have hj₁ : j ≠ 0 := by
      intro he
      have hw := h.word
      rw [he,hb,turns_zero,List.append_nil] at hw
      have hl := h.start
      rw [hw,h.cycle.start] at hl
      exact lt_irrefl _ hl
    have hj₂ : j < 2 := by
      by_contra! he
      have hle := h.negCycle.G_decreases.antitoneOn (h.arg_signed 2) (h.arg_signed j)
        (h.arg_le he)
      exact (h.G_pos.trans_le hle).not_ge (h.negCycle.second_negative hp hC).le
    omega
  refine ⟨hb,hj,?_,?_⟩
  · rw [h.word,hb,hj,turns_one]
  · have hg := h.G_pos
    rwa [hj,visitArg,h.negCycle.first_point] at hg

/-- Once there is exactly one visit the prefix is evaluated on the
original decreasing branch. The sign of its nonlinearity determines
which of the last two scalar estimates applies. -/
theorem large (hp : P₀ ≤ |D.Pval C 1|) (hC : h₀ D.α ≤ D.Hval C 1) :
    D.Hval A 1 ≤ 1+D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  obtain ⟨hb,hj,_,_⟩ := h.forced hp hC
  subst B j
  have h₁ := h.step_data 0
  rw [visitArg_zero] at h₁
  have hd := h.arg_signed 1
  have hm := h.G_mem
  have hl := h.neg_signed 0
  rw [visitArg_zero] at hl
  have ho := h.cycle.domain.signed_one h.cycle.nonempty
  have ht : D.visitArg C 1 = D.G C (-1)^D.α := by
    rw [visitArg,h.negCycle.first_point]
  have hgt : 1 < D.visitArg C 1 := ht.symm ▸ Real.one_lt_rpow h.negCycle.Z_gt D.α_pos
  have he := h.step_eq (Nat.zero_lt_one)
  rw [h.visitH_zero,visitArg_zero,visitH,visitPrefix,Nat.sub_self,turns_zero,
    List.append_nil,h.first.1.domain.H_jet h.cycle.nonempty] at he
  exact h₁.one_visit_result D.α_pos D.α_lt hp h.cycle.P_lt hC ht hm
    (ho.tangent hl) (ho.tangent hd) (hl.tangent hd) he
    ((h.negCycle.G_decreases ho hd hgt).trans_eq h.cycle.data.fixed)

end VisitList

/-- Comparison with a negative cycle, using the sign hypothesis only
up to m. The bound on C selects the appropriate induction inequality. -/
theorem Comparison.bounds (h : D.Comparison m C A v) (hs : D.SignThrough m) :
    D.Hval A 1 ≤ 1+D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  obtain ⟨B,j,hj⟩ := h.decompose
  rcases le_or_gt |D.Pval C 1| (1/M₀ D.α) with hp | hp
  · exact hj.small hs hp
  have hC := h.bound
  have hle := le_of_not_ge (mt (small_iff D.α_pos).mpr hp.not_ge)
  rw [CycleBound,D.threshold_eq_h₀,min_eq_left hle] at hC
  rcases le_or_gt |D.Pval C 1| P₀ with hp' | hp'
  · exact hj.medium hs hp hp' hC
  · exact hj.large hp'.le hC

end Model

end RealPowers
