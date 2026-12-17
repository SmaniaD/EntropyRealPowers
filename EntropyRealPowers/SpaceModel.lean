import EntropyRealPowers.PartnerPeriod
import EntropyRealPowers.ComparisonCases

/-!
# From displacement estimates to distances between orbit points

We apply the tangent estimates at the minimum of a negative cycle,
using that minimum as the unit. The preceding construction supplies
the whole interval on which both tangent comparisons are made.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

theorem threshold_eq_h₀ (D : Model) : D.threshold = h₀ D.α :=
  (h₀_eq D.α_pos).symm

theorem threshold_div (D : Model) : D.threshold / (1+D.α) = 1/M₀ D.α := by
  have ha := D.α_pos
  rw [D.threshold_eq_h₀, h₀, div_right_comm, div_self (by positivity)]

/-- The three pieces of branch data at the minimum. -/
theorem Cycle.data (h : D.Cycle C 1) :
    CycleData (D.G C) D.α |D.Pval C 1| (D.Hval C 1) := by
  refine ⟨(D.G_one h.nonempty).trans h.start, ?_, h.domain.k_at_one h.nonempty⟩
  rw [h.domain.P_at_one h.nonempty, abs_mul, abs_of_pos D.α_pos,
    mul_div_cancel_left₀ _ D.α_pos.ne']

namespace NegativeCycle

variable (h : D.NegativeCycle C 1)
include h

theorem b_gt : 1 < (D.partner C 1)^D.α := Real.one_lt_rpow h.lt_partner D.α_pos

theorem p_pos : 0 < |D.Pval C 1| := abs_pos.mpr h.P_ne

theorem first_point : D.turnPoint C 1 1 = D.G C (-1) := by
  simpa only [Real.one_rpow] using! (D.G_neg_root h.nonempty 1).symm

theorem Z_gt : 1 < D.G C (-1) :=
  (h.stages_increase (Nat.zero_lt_one)).trans_eq h.first_point

theorem Z_lt : D.G C (-1) < D.partner C 1 :=
  h.first_point.symm.trans_lt (h.stage_lt 1)

theorem signed_pair (ht : t ∈ Icc 1 ((D.partner C 1)^D.α)) :
    D.SignedDomain C t ∧ D.SignedDomain C (-t) := by
  have hp := zero_lt_one.trans_le ht.1
  exact ⟨(h.signed_closed (by rw [abs_of_pos hp]; exact ht.2)).1,
    (h.signed_closed (by rw [abs_neg,abs_of_pos hp]; exact ht.2)).1⟩

theorem next_mem (ht : t ∈ Icc 1 ((D.partner C 1)^D.α)) :
    D.G C (-t) ∈ Ioc 1 (D.partner C 1) := by
  have hd := (h.signed_pair ht).2
  have ho := h.domain.signed_one h.nonempty
  exact ⟨h.data.fixed.symm.trans_lt (h.G_decreases hd ho (by linarith [ht.1])),
    (h.G_decreases.antitoneOn h.signed_opposite hd (neg_le_neg ht.2)).trans_eq h.partner_left⟩

/-- The positive argument used for the second half of the displacement
lies in the same interval. -/
theorem next_argument_mem (ht : t ∈ Icc 1 ((D.partner C 1)^D.α)) :
    D.G C (-t)^D.α ∈ Ioc 1 ((D.partner C 1)^D.α) := by
  have hv := h.next_mem ht
  exact ⟨Real.one_lt_rpow hv.1 D.α_pos, Real.rpow_le_rpow
    (zero_lt_one.trans hv.1).le hv.2 D.α_pos.le⟩

theorem step_data (ht : t ∈ Icc 1 ((D.partner C 1)^D.α)) :
    StepData (D.G C) D.α |D.Pval C 1| (D.Hval C 1) t :=
  ⟨h.data,zero_lt_one.trans_le ht.1,(h.next_mem ht).1,
    (h.signed_pair ht).2.tangent (h.domain.signed_one h.nonempty)⟩

/-- An upper bound for the nonlinearity can replace the true value
in both estimates at once. -/
theorem displacement_at {k : ℝ} (ht : t ∈ Icc 1 ((D.partner C 1)^D.α))
    (hk : D.σ * (1-D.Hval C 1) ≤ k) :
    Displacement D.α |D.Pval C 1| k t (D.G C (-t)) (1-D.G C (D.G C (-t)^D.α)) := by
  have hu := h.next_argument_mem ht
  have hd := (h.signed_pair (show D.G C (-t)^D.α ∈ Icc 1 ((D.partner C 1)^D.α)
    from ⟨hu.1.le,hu.2⟩)).1
  have ho := h.domain.signed_one h.nonempty
  exact displacement D.α_pos D.α_lt h.p_pos h.P_lt.le (zero_lt_one.trans_le ht.1)
    (h.data.nonlinearity.trans_le hk) h.data.fixed h.data.derivative (h.next_mem ht).1
    ((h.G_decreases ho hd hu.1).trans_eq h.data.fixed)
    (ho.tangent (h.signed_pair ht).2) (ho.tangent hd)

theorem first_displacement :
    Displacement D.α |D.Pval C 1| (RealPowers.Comparison.σ D.α*(1-D.Hval C 1)) 1 (D.G C (-1))
      (1-D.G C (D.G C (-1)^D.α)) :=
  h.displacement_at ⟨le_rfl,h.b_gt.le⟩ le_rfl

theorem gap_pos (hH : 0 < D.Hval C 1) :
    0 < 1-D.δ*D.Hval C 1*(1-|D.Pval C 1|) := by
  have hR := h.first_displacement.R_pos D.α_pos
  change 0 < 1-D.δ*D.Hval C 1 at hR
  linarith only [hR, mul_pos (mul_pos D.δ_pos hH) h.p_pos]

theorem gap (hH : 0 < D.Hval C 1) :
    2*|D.Pval C 1|^2/(1-D.δ*D.Hval C 1*(1-|D.Pval C 1|)) ≤
      1-D.G C ((D.partner C 1)^D.α) := by
  apply (h.first_displacement.gap D.α_pos D.α_lt h.p_pos h.P_lt hH).2.trans
  have hn := h.next_argument_mem (t := 1) ⟨le_rfl,h.b_gt.le⟩
  exact sub_le_sub_left (h.G_decreases.antitoneOn
    (h.signed_pair ⟨hn.1.le,hn.2⟩).1 h.signed_at_partner hn.2) _

theorem grow_pos :
    0 < 1+D.σ*(1-D.Hval C 1+|D.Pval C 1|)*(1+(D.partner C 1)^D.α) := by
  have h₁ := (h.displacement_at ⟨h.b_gt.le,le_rfl⟩ le_rfl).pos
  linarith only [h₁, mul_pos (mul_pos D.σ_pos h.p_pos)
    (add_pos zero_lt_one h.argument_pos)]

theorem grow :
    1+|D.Pval C 1| *(1+(D.partner C 1)^D.α)/
      (1+D.σ*(1-D.Hval C 1+|D.Pval C 1|)*(1+(D.partner C 1)^D.α)) ≤
        (D.partner C 1)^D.α := by
  have hd : Displacement D.α |D.Pval C 1|
      (RealPowers.Comparison.σ D.α*(1-D.Hval C 1)) ((D.partner C 1)^D.α)
      (D.G C (-((D.partner C 1)^D.α))) (1-D.G C (D.G C (-((D.partner C 1)^D.α))^D.α)) :=
    h.displacement_at ⟨h.b_gt.le,le_rfl⟩ le_rfl
  have hg := (hd.grow_linear D.α_pos D.α_lt h.p_pos h.argument_pos).trans hd.grow
  rwa [h.partner_left] at hg

theorem cut_displacement (ht : t ∈ Icc 1 ((D.partner C 1)^D.α))
    (hH : h₀ D.α ≤ D.Hval C 1) :
    Displacement D.α |D.Pval C 1| (RealPowers.Comparison.σ D.α*(1-h₀ D.α)) t
      (D.G C (-t)) (1-D.G C (D.G C (-t)^D.α)) :=
  h.displacement_at ht (mul_le_mul_of_nonneg_left (sub_le_sub_left hH 1) D.σ_pos.le)

theorem first_test (hp : P₀ ≤ |D.Pval C 1|) (hH : h₀ D.α ≤ D.Hval C 1)
    (hG : 0 ≤ D.G C (D.G C (-1)^D.α)) : firstTest D.α |D.Pval C 1| ≤ 0 :=
  (h.cut_displacement ⟨le_rfl,h.b_gt.le⟩ hH).first_exclusion
    D.α_pos D.α_lt hp (sub_le_self _ hG)

/-- At and above the large multiplier cut, the second visit would
require a negative entry point on the decreasing branch. -/
theorem second_negative (hp : P₀ ≤ |D.Pval C 1|) (hH : h₀ D.α ≤ D.Hval C 1) :
    D.G C ((D.turnPoint C 1 2)^D.α) < 0 := by
  have h₁ := h.cut_displacement (t := 1) ⟨le_rfl,h.b_gt.le⟩ hH
  have ht := h.next_argument_mem (t := 1) ⟨le_rfl,h.b_gt.le⟩
  have h₂ := (h.cut_displacement ⟨ht.1.le,ht.2⟩ hH).second_exclusion
    D.α_pos D.α_lt hp (h₁.first_growth D.α_pos)
  rw [turnPoint_succ, ← D.G_neg_root h.nonempty, h.first_point]
  linarith only [h₂]

theorem forced_negative (hp : P₀ ≤ |D.Pval C 1|) (hH : h₀ D.α ≤ D.Hval C 1) :
    D.G C ((D.partner C 1)^D.α) < 0 := by
  have hr := Real.rpow_lt_rpow (h.turnPoint_pos 2).le (h.stage_lt 2) D.α_pos
  have hd := (h.stage_signed (i := 2) (u := (D.turnPoint C 1 2)^D.α)
    (abs_of_pos (Real.rpow_pos_of_pos (h.turnPoint_pos 2) _)).le).1
  exact (h.G_decreases hd h.signed_at_partner hr).trans (h.second_negative hp hH)

/-- A nonnegative left endpoint excludes the large multiplier range
whenever the inductive cycle bound is available. -/
theorem p_small (hb : D.CycleBound C 1) (hG : 0 ≤ D.G C ((D.partner C 1)^D.α)) :
    |D.Pval C 1| < max (13/23) (D.threshold/(1+D.α)) := by
  by_contra! hp
  have ha := D.α_pos
  have hc := (div_le_iff₀' (by positivity : 0 < 1+D.α)).mp ((max_le_iff.mp hp).2)
  unfold CycleBound at hb
  rw [min_eq_left hc, D.threshold_eq_h₀] at hb
  exact hG.not_gt (h.forced_negative (max_le_iff.mp hp).1 hb)

theorem p_lt (hb : D.CycleBound C 1) (hG : 0 ≤ D.G C ((D.partner C 1)^D.α)) :
    |D.Pval C 1| < 4/7 := by
  apply (h.p_small hb hG).trans_le
  rw [D.threshold_div]
  refine max_le (by norm_num) ?_
  rw [div_le_div_iff₀ (M₀_pos D.α) (by norm_num)]
  linarith only [M₀_lower D.α]

theorem p_le_H (hb : D.CycleBound C 1) (hG : 0 ≤ D.G C ((D.partner C 1)^D.α)) :
    |D.Pval C 1| ≤ D.Hval C 1 := by
  apply le_trans _ hb
  rw [D.threshold_eq_h₀]
  exact le_min ((h.p_lt hb hG).le.trans (four_sevenths_le_h₀ D.α_pos D.α_lt.le))
    (le_mul_of_one_le_left h.p_pos.le (le_add_of_nonneg_right D.α_pos.le))

end NegativeCycle

end Model

end RealPowers
