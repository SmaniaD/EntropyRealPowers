import EntropyRealPowers.BranchContinuation

/-!
# Cycles at their minimum and repeated turns

The inverse multiplier is strictly smaller than one in absolute value.
For any number of turns the value of H is multiplied by the corresponding
finite geometric sum, which stays positive even when the multiplier is
negative. We use the least positive period only to choose the shortest
word. All subsequent calculations apply to repeated turns as well.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem read_take (D : Model) (x : ℝ) (hi : i ≤ n) :
    (D.read x n).take i = D.read x i := by
  have he := D.read_add x i (n-i)
  rw [Nat.add_sub_of_le hi] at he
  rw [he, List.take_append_of_le_length (by rw [read_length])]
  exact List.take_of_length_le (by rw [read_length])

theorem Segment.signs (h : D.Segment W x y) :
    D.read x (W.length - 1) = W.dropLast := by
  rw [List.dropLast_eq_take, ← D.read_take x (Nat.sub_le W.length 1), h.read_eq]

theorem Segment.witness (h : D.Segment W x y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hh : D.High x W.length y) : D.Witness W x y :=
  ⟨hx,hxy,h.iterate.le,hh,h.signs⟩

/-- The segment itself is a witness when it starts in the stated interval. -/
theorem SignThrough.self (hs : D.SignThrough m) (h : D.Segment W x y)
    (hw : W ≠ []) (hle : W.length ≤ m) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hh : D.High x W.length y) : 0 < D.Hval W y := by
  exact hs W y hw hle h.domain (h.domain.pos hw) (h.start.le.trans hxy)
    (h.start.symm ▸ hh) ⟨_,h.witness hx hxy hh⟩

theorem Cycle.length_pos (h : D.Cycle W t) : 0 < W.length :=
  (word_ne_iff _).mp h.nonempty

theorem Cycle.periodic (h : D.Cycle W t) : IsPeriodicPt D.f W.length t :=
  h.toSegment.iterate

theorem Cycle.minimum (h : D.Cycle W t) (j : ℕ) : t ≤ D.f^[j] t := by
  rw [← h.periodic.iterate_mod_apply j]
  rcases Nat.eq_zero_or_pos (j % W.length) with he | hp
  · rw [he]; exact le_rfl
  · exact (h.high _ hp (Nat.mod_lt _ h.length_pos)).le

theorem Cycle.least (h : D.Cycle W t) : minimalPeriod D.f t = W.length := by
  have hn := h.periodic.minimalPeriod_pos h.length_pos
  apply (h.periodic.minimalPeriod_le h.length_pos).eq_of_not_lt
  intro hlt
  exact (h.high _ hn hlt).ne (isPeriodicPt_minimalPeriod D.f t).symm

theorem Cycle.P_ne (h : D.Cycle W t) : D.Pval W t ≠ 0 := h.domain.P_ne

theorem Cycle.P_lt (h : D.Cycle W t) : |D.Pval W t| < 1 := by
  rw [h.toSegment.P_eq, P, abs_inv]
  exact inv_lt_one_of_one_lt₀ (D.repelling _ _ h.length_pos h.toSegment.iterate
    (fun i _ ↦ h.pos.trans_le (h.minimum i)))

theorem Cycle.H_pos (h : D.Cycle W t) (hs : D.SignThrough m) (hle : W.length ≤ m) :
    0 < D.Hval W t :=
  hs.self h.toSegment h.nonempty hle h.pos.le le_rfl h.high

theorem Cycle.turns_segment (h : D.Cycle W t) (j : ℕ) : D.Segment (turns W j) t t := by
  induction j with
  | zero => exact ⟨trivial,rfl⟩
  | succ j ih => rw [turns_succ']; exact ih.append h.toSegment

theorem Cycle.P_turns (h : D.Cycle W t) (j : ℕ) : D.Pval (turns W j) t = D.Pval W t ^ j := by
  induction j with
  | zero => simp [Pval]
  | succ j ih =>
    have hh := (h.turns_segment j).append h.toSegment
    rw [turns_succ', hh.domain.P_append, h.start, ih, pow_succ]

/-- Each additional turn contributes its own H and multiplies the earlier
sum by the signed reciprocal of the multiplier. -/
theorem Cycle.H_turns (h : D.Cycle W t) (j : ℕ) :
    D.Hval (turns W j) t =
      (∑ i ∈ Finset.range j, D.Pval W t ^ i) * D.Hval W t := by
  induction j with
  | zero => simp [Hval]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simp
    have hh := h.toSegment.append (h.turns_segment j)
    rw [turns_succ, hh.domain.H_append h.nonempty (turns_ne_nil h.nonempty
      (Nat.pos_of_ne_zero hj)), (h.turns_segment j).start, h.P_turns,
      mul_div_cancel_right₀ _ h.pos.ne', ih, Finset.sum_range_succ, add_mul]

theorem Cycle.H_turns_pos (h : D.Cycle W t) (hs : D.SignThrough m) (hle : W.length ≤ m)
    (hj : 0 < n) : 0 < D.Hval (turns W n) t := by
  rw [h.H_turns, geom_sum_eq (lt_of_le_of_lt (le_abs_self _) h.P_lt).ne]
  have hp := pow_lt_one₀ (abs_nonneg _) h.P_lt hj.ne'
  rw [← abs_pow] at hp
  exact mul_pos (div_pos_of_neg_of_neg
    (sub_neg.mpr ((le_abs_self _).trans_lt hp))
    (sub_neg.mpr ((le_abs_self _).trans_lt h.P_lt))) (h.H_pos hs hle)

/-- A return to a positive minimum, with weak inequalities, is a whole
number of turns around the cycle of the minimum. -/
theorem Segment.turns_of_minimum (h : D.Segment W t t) (hw : W ≠ [])
    (hmin : ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] t) :
    ∃ C : Word, ∃ j : ℕ, D.Cycle C t ∧ 0 < j ∧ W = turns C j := by
  have hp : IsPeriodicPt D.f W.length t := h.iterate
  have hn := (word_ne_iff W).mp hw
  let q := minimalPeriod D.f t
  have hq : 0 < q := hp.minimalPeriod_pos hn
  have hle : q ≤ W.length := hp.minimalPeriod_le hn
  have he : D.f^[q] t = t := isPeriodicPt_minimalPeriod D.f t
  have hs := segment_read (h.regular.mono hle)
  rw [he] at hs
  have hc : D.Cycle (D.read t q) t := by
    refine ⟨hs, ?_, h.domain.pos hw, ?_⟩
    · rw [word_ne_iff, read_length]; exact hq
    · rw [read_length]
      intro i hi hiq
      exact (hmin i hi (hiq.trans_le hle)).lt_of_ne fun e ↦
        not_isPeriodicPt_of_pos_of_lt_minimalPeriod hi.ne' hiq e.symm
  obtain ⟨j,hj⟩ := hp.minimalPeriod_dvd
  have hjp : 0 < j := by
    by_contra! hj'
    rw [Nat.eq_zero_of_le_zero hj',mul_zero] at hj
    exact hn.ne' hj
  refine ⟨_, j, hc, hjp, h.unique (hc.turns_segment j) ?_⟩
  rw [turns_length, read_length, mul_comm]
  exact hj

theorem Segment.H_pos_of_minimum (h : D.Segment W t t) (hw : W ≠ [])
    (hmin : ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] t)
    (hs : D.SignThrough m) (hle : W.length ≤ m) : 0 < D.Hval W t := by
  obtain ⟨C,j,hc,hj,rfl⟩ := h.turns_of_minimum hw hmin
  rw [turns_length] at hle
  exact hc.H_turns_pos hs ((Nat.le_mul_of_pos_left _ hj).trans hle) hj

/-- A signed inverse based at a periodic minimum is defined up to the
opposite argument. An equality with the minimum at an intermediate time
would return the cycle earlier than its least period. -/
theorem Cycle.signed_interval (h : D.Cycle W t) (hu : |u| ≤ t^D.α) :
    D.SignedDomain W u ∧ D.High (D.G W u) W.length t := by
  have hp := Real.rpow_pos_of_pos h.pos D.α
  have hh : D.High (D.G W (t^D.α)) W.length t := by
    rw [D.G_root h.nonempty, h.start]
    exact h.high
  apply signed_continue (h.domain.signed h.nonempty) hh h.pos
  intro v hv j hj hjw
  have hle : |v| ≤ t ^ D.α :=
    abs_le.mpr (uIcc_subset_Icc (show t ^ D.α ∈ Icc (-(t ^ D.α)) (t ^ D.α) from
      ⟨neg_le_self hp.le, le_rfl⟩) (abs_le.mp hu) hv)
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hle (order_pos D.order).le
  rw [root_pow D.order h.pos.le] at hpow
  exact (hpow.trans_lt (h.high j hj hjw)).ne'

end Model

end RealPowers
