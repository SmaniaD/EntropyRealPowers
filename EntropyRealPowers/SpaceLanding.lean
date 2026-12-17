import EntropyRealPowers.Space
import EntropyRealPowers.PartnerVisits

/-!
# How a landing restricts the multiplier

A landing ends at the minimum. For a positive cycle its starting
point must be at or to the left of the opposite preimage. For a
negative cycle it must be at or to the left of the point which
returns to that preimage. Thus the tangent estimates give a bound
on the inverse multiplier in both cases.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

theorem Landing.length_pos (h : D.Landing A x t) : 0 < A.length :=
  (word_ne_iff _).mp h.nonempty

/-- If the opposite preimage of the minimum were to the left
of the landing, the landing would go below the minimum before it
could reach it. -/
theorem Cycle.landing_left (h : D.Cycle C t) (hl : D.Landing A x t) :
    x ≤ D.G C (-(t^D.α)) := by
  by_contra! hx
  have hr := Real.rpow_pos_of_pos h.pos D.α
  have he : D.G C (t^D.α) = t := (D.G_root h.nonempty t).trans h.start
  have hx' : x ∈ Icc (D.G C (-(t^D.α))) (D.G C (t^D.α)) :=
    ⟨hx.le,hl.lt.le.trans_eq he.symm⟩
  obtain ⟨u,hu,hux⟩ := intermediate_value_Icc (neg_le_self hr.le)
    (D.G_continuous C).continuousOn hx'
  have hlu : |u| < t^D.α := by
    apply abs_lt.mpr
    exact ⟨hu.1.lt_of_ne (fun e ↦ hx.ne ((congrArg (D.G C) e).trans hux)),
      hu.2.lt_of_ne (fun e ↦ hl.lt.ne (hux.symm.trans ((congrArg (D.G C) e).trans he)))⟩
  obtain ⟨hd,hh⟩ := h.signed_interval hlu.le
  rw [hux] at hh
  have hlt := Real.rpow_lt_rpow (abs_nonneg _) hlu (order_pos D.order)
  rw [root_pow D.order h.pos.le, ← hd.iterate, hux] at hlt
  have hc := h.length_pos
  rcases lt_trichotomy A.length C.length with ha | ha | ha
  · exact (hh _ hl.length_pos ha).ne hl.iterate.symm
  · rw [← ha,hl.iterate] at hlt
    exact lt_irrefl _ hlt
  · exact hlt.not_ge (hl.high _ hc ha).le

/-- The opposite preimage is at least the starting point of the
landing, hence nonnegative. The signed inverse takes one to one. Its
displacement between −1 and 1 is thus at most one, which we combine
with the lower chord estimate to bound the multiplier. -/
theorem Cycle.positive_landing (h : D.Cycle C 1) (hl : D.Landing A x 1)
    (hp : 0 < D.Pval C 1) (hH : 0 < D.Hval C 1) :
    0 ≤ D.G C (-1) ∧ D.Pval C 1 ≤ 1/2 := by
  have hx := hl.nonneg.trans (h.landing_left hl)
  rw [Real.one_rpow] at hx
  refine ⟨hx,?_⟩
  have hd := (h.signed_interval (u := -1) (by simp)).1
  have ho := h.domain.signed_one h.nonempty
  have h₁ := (D.G_strictMono (h.domain.orientation_pos.mp hp) hd ho (by norm_num)).trans_eq
    h.data.fixed
  have ht := ho.tangent hd
  have h₂ := (div_le_iff₀ ht.pos).mp ht.chord_lower
  rw [h.data.fixed, h.data.derivative, abs_of_pos hp, abs_sub_comm (D.G C (-1)) 1,
    abs_of_pos (sub_pos.mpr h₁), show |(-1:ℝ)-1| = 1+1 by norm_num] at h₂
  have h₃ := h₂.trans (mul_le_of_le_one_left ht.pos.le (sub_le_self _ hx))
  rw [tangentFactor, h.data.nonlinearity,
    show 1-(-1-1)*(RealPowers.Comparison.σ D.α*(1-D.Hval C 1)) =
      1+RealPowers.Comparison.σ D.α*(1-D.Hval C 1)*(1+1) by ring,
    tangent_R D.α_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right D.α_pos] at h₃
  unfold R at h₃
  linarith only [h₃, mul_pos (sub_pos.mpr D.α_lt) hH]

namespace NegativeCycle

variable (h : D.NegativeCycle C t)
include h

/-- In the decreasing case we need one more inverse step along C.
If the landing started to the right of the proposed bound, its next
visits would be forced to follow copies of the word with the last sign
changed. Their order contradicts the decrease of the original branch. -/
theorem landing_left (hl : D.Landing A x t) : x ≤ D.g C (D.turnPoint C t 1) := by
  by_contra! hx
  have hd := (h.domain_pair (h.turnPoint_pos 1) (h.stage_lt 1).le).1
  have hS := h.g_decreases hd h.partner_domain (h.stage_lt 1)
  rw [← D.G_root h.nonempty (D.partner C t)] at hS
  have hx' : x ∈ Ioo (D.G C ((D.partner C t)^D.α)) (D.partner C t) :=
    ⟨hS.trans hx,hl.lt.trans h.lt_partner⟩
  have hq : C.length ≤ A.length := by
    by_contra! hlt
    have hh := h.high_inside hx' _ hl.length_pos hlt
    rw [hl.iterate] at hh
    exact h.lt_partner.not_ge hh.le
  have hs := h.left_branch (x := x) ⟨hx'.1.le,hl.lt⟩
    (t := D.f^[C.length] x) rfl (hl.toSegment.positive h.length_pos hq)
  rcases hq.eq_or_lt with he | he
  · rw [he,hl.iterate] at hs
    exact hl.lt.ne (hs.start.symm.trans h.start)
  · have hu := hl.high _ h.length_pos he
    have hfu : D.f^[A.length-C.length] (D.f^[C.length] x) = t := by
      rw [← iterate_add_apply, Nat.sub_add_cancel he.le, hl.iterate]
    obtain ⟨_,j,hj,hj'⟩ := h.visits ⟨hu,h.return_lt hx'⟩ ⟨le_rfl,h.lt_partner⟩
      (by omega) (hl.high.right (by omega)) hfu
    have he' : D.g (turns (flipLast C) j) t = D.f^[C.length] x := by
      have hseg := segment_read (regular_of_positive (D := D)
        (x := D.f^[C.length] x) (n := A.length-C.length) (by
          intro i hi hi'
          rw [← iterate_add_apply]
          exact hl.toSegment.positive (by omega) (by omega)))
      rw [hfu,hj'] at hseg
      exact hseg.start
    rw [g_turns_flip] at he'
    have hle := h.g_decreases.antitoneOn hd hs.domain
      ((h.stages_increase.monotone (show 1 ≤ j from hj)).trans_eq he')
    rw [hs.start] at hle
    exact hx.not_ge hle

end NegativeCycle

/-- The preceding order gives room for two applications of the
inverse. The two-displacement estimate then bounds the square of the
absolute inverse multiplier. -/
theorem NegativeCycle.negative_landing (h : D.NegativeCycle C 1) (hl : D.Landing A x 1)
    (hH : 0 < D.Hval C 1) :
    0 ≤ D.G C (D.G C (-1)^D.α) ∧ |D.Pval C 1|^2 ≤ 1/2 := by
  have hx := hl.nonneg.trans (h.landing_left hl)
  rw [h.first_point, ← D.G_root h.nonempty] at hx
  have hg := h.first_displacement.gap D.α_pos D.α_lt h.p_pos h.P_lt hH
  exact ⟨hx, by linarith only [hg.1.trans hg.2,hx]⟩

end Model

end RealPowers
