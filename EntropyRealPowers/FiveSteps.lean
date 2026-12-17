import EntropyRealPowers.Quadratic
import EntropyRealPowers.MeetingFromLeft
import EntropyRealPowers.OrbitEstimates
import Mathlib.Tactic.IntervalCases

/-!
# The five-step meeting in Section 9

We first compute the inverse multiplier and the two curvature sums at
the meeting. This gives a direct verification of the sign at the endpoint
without an appeal to the induction. We then check that an increase of the
terminal value up to this point really gives a first meeting.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Examples
namespace Quadratic

variable (d : Quadratic)

/-- The two derivatives along the cycle have opposite signs. -/
theorem inverse_multiplier :
    P (T 2 (-d.a)) d.t 2 = -1 / (4 * d.r * (1+d.r)) := by
  have ht := d.orbit.2.2.2.1
  rw [P, deriv_iterate_succ (T_differentiable (by norm_num : (1:ℝ) < 2) _) _ 1,
    iterate_one, ht, T_deriv (by norm_num : (1:ℝ) < 2), T_deriv (by norm_num : (1:ℝ) < 2),
    d.q_eq, show d.t + -d.a = -(1+d.r) by unfold t; linarith [d.relation]]
  rw [sub_self, Real.rpow_zero, Real.rpow_zero, neg_div, one_div, ← inv_neg]
  congr 1
  ring

theorem multiplier_range :
    -1 < P (T 2 (-d.a)) d.t 2 ∧ P (T 2 (-d.a)) d.t 2 < 0 := by
  rw [d.inverse_multiplier]
  have hr := d.r_pos
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  nlinarith [d.lower, sq_nonneg d.r]

/-- In the quadratic case each new term in H only needs the position
immediately before that step and the previous value of H. -/
theorem next_H {z : ℝ} {n : ℕ} (hz : (T 2 (-d.a))^[n] z ≠ 0) :
    H (T 2 (-d.a)) z (n+1) =
      1 + (((T 2 (-d.a))^[n] z - d.a) / (2 * (T 2 (-d.a))^[n] z)) *
        H (T 2 (-d.a)) z n := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  rw [H_add (T_differentiable h₂ _) hz (by decide : 0 < 1), H_one, Py_succ h₂]
  simp only [alpha, P_zero, mul_one, iterate_zero_apply]
  ring

theorem cycle_H :
    H (T 2 (-d.a)) d.t 2 = 1 + d.r / (2 * (1+d.r)^2) := by
  have hq := zero_lt_one.trans d.q_gt
  have ht : (T 2 (-d.a))^[1] d.t = d.q := d.orbit.2.2.2.1
  rw [d.next_H (ht.trans_ne hq.ne'), H_one, ht, mul_one, show d.q-d.a = d.r by rw [d.q_eq]; ring]
  rfl

theorem prefix_H :
    H (T 2 (-d.a)) d.x 3 = 1 - d.r/(2*d.v) - d.r/(4*d.u*√d.v) := by
  have hu := zero_lt_one.trans d.u_gt
  have hv := zero_lt_one.trans d.v_gt
  have h₁ : (T 2 (-d.a))^[1] d.x = d.u := d.orbit.1
  have h₂ : (T 2 (-d.a))^[2] d.x = d.v := by
    rw [iterate_succ_apply' _ 1, h₁, d.orbit.2.1]
  rw [d.next_H (h₂.trans_ne hv.ne'), d.next_H (h₁.trans_ne hu.ne'), h₂, h₁, H_one,
    show d.v-d.a = -d.r by unfold v; ring,
    show d.u-d.a = √d.v by unfold u; ring]
  have hs := Real.sqrt_pos_of_pos hv
  field_simp
  nlinarith [congrArg (d.r * ·) (Real.sq_sqrt hv.le)]

theorem prefix_range :
    0 < H (T 2 (-d.a)) d.x 3 ∧ H (T 2 (-d.a)) d.x 3 < 1 := by
  have hr := d.r_pos
  have hu := d.u_gt
  have hv := d.v_gt
  have hs : 1 < √d.v := (Real.lt_sqrt zero_le_one).mpr (by simpa using hv)
  have h₁ : d.r/(2*d.v) < 1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith [d.upper])
  have h₂ : d.r/(4*d.u*√d.v) < 1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [one_lt_mul_of_lt_of_le hu hs.le, d.upper]
  rw [d.prefix_H]
  exact ⟨by linarith, sub_lt_self _ (by positivity) |>.trans (sub_lt_self _ (by positivity))⟩

/-- The complete sum is the contribution of the cycle plus the
contribution of the prefix multiplied by the negative inverse multiplier. -/
theorem meeting_sign :
    H (T 2 (-d.a)) d.x 5 =
      H (T 2 (-d.a)) d.t 2 + P (T 2 (-d.a)) d.t 2 * H (T 2 (-d.a)) d.x 3 ∧
    0 < H (T 2 (-d.a)) d.x 5 := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  obtain ⟨hx,hu,hv,ht,hq⟩ := d.orbit
  have he : (T 2 (-d.a))^[3] d.x = d.t := by
    change T 2 (-d.a) (T 2 (-d.a) (T 2 (-d.a) d.x)) = d.t
    rw [hx,hu,hv]
  have hc : (T 2 (-d.a))^[2] d.t = d.t := by
    change T 2 (-d.a) (T 2 (-d.a) d.t) = d.t
    rw [ht,hq]
  rw [show 5 = 3+2 by rfl, H_add (T_differentiable h₂ _) (he.trans_ne d.t_pos.ne')
    (by decide : 0 < 2), he, Py, hc, mul_div_cancel_right₀ _ d.t_pos.ne']
  refine ⟨rfl, ?_⟩
  have hbig : 1 < H (T 2 (-d.a)) d.t 2 := by
    rw [d.cycle_H]
    have := d.r_pos
    exact lt_add_of_pos_right _ (by positivity)
  have hm := mul_lt_mul_of_neg_left d.prefix_range.2 d.multiplier_range.2
  linarith [d.multiplier_range.1]

/-- The prefix and cycle of the five-step segment. The last equality
is included to identify the starting point of the inverse at the meeting. -/
theorem splitting :
    ∃ A C : Word, A.length = 3 ∧ C.length = 2 ∧
      d.model.Pieces (A ++ C) A C 1 d.t ∧ d.model.Pval C d.t < 0 ∧
      d.model.g A d.t = d.x := by
  have ho : d.model.f d.x = d.u ∧ d.model.f d.u = d.v ∧ d.model.f d.v = d.t ∧
      d.model.f d.t = d.q ∧ d.model.f d.q = d.t := by rw [d.model_f]; exact d.orbit
  obtain ⟨hx,hu,hv,ht,hq⟩ := ho
  have h₂ : d.model.f^[2] d.x = d.v := by
    change d.model.f (d.model.f d.x) = d.v
    rw [hx,hu]
  have h₃ : d.model.f^[3] d.x = d.t := by rw [iterate_succ_apply' _ 2,h₂,hv]
  have hr : Regular d.model.f d.x 3 := by
    apply Model.regular_of_positive
    intro i hi hi'
    interval_cases i
    · rw [iterate_one, hx]; exact zero_lt_one.trans d.u_gt
    · rw [h₂]; exact zero_lt_one.trans d.v_gt
    · rw [h₃]; exact d.t_pos
  have hs := Model.segment_read hr
  rw [h₃] at hs
  have hC : d.model.Cycle (d.model.read d.t 2) d.t := by
    refine Model.cycle_from_orbit (by decide) d.t_pos ?_ ?_
    · change d.model.f (d.model.f d.t) = d.t
      rw [ht,hq]
    · intro i hi hi'
      rw [show i = 1 by omega, iterate_one,ht]
      exact d.t_lt.trans d.q_gt
  refine ⟨_,_,d.model.read_length d.x 3,d.model.read_length d.t 2,
    ⟨by rw [turns_one], by decide, hC, ?_, hs.domain, hs.start.trans_lt d.x_lt, ?_⟩,
      ?_,hs.start⟩
  · rw [word_ne_iff, Model.read_length]
    decide
  · rw [hs.start,Model.read_length]
    intro i hi hi'
    interval_cases i
    · rw [iterate_one,hx]; exact d.t_lt.trans d.u_gt
    · rw [h₂]; exact d.t_lt.trans d.v_gt
  · rw [hC.P_eq, Model.read_length,d.model_f]
    exact d.multiplier_range.2

/-- For all terminal points sufficiently close to t on the left, the
initial point is positive. The first meeting is at t, and only time
three realizes the intermediate equality. -/
theorem five_step_meeting :
    ∃ (W : Word) (l : ℝ), W.length = 5 ∧ l < d.t ∧ d.model.g W d.t = d.x ∧
      (∀ y ∈ Ioo l d.t, d.model.Meeting W y d.t ∧ 0 < d.model.g W y) ∧
      (∀ i : ℕ, 0 < i → i < 5 → (d.model.f^[i] d.x = d.t ↔ i = 3)) := by
  obtain ⟨A,C,hA,hC,h,hp,he⟩ := d.splitting
  obtain ⟨l,hl,hs⟩ := h.meeting_from_left hp (he.symm ▸ d.x_pos)
  have hlen : (A ++ C).length = 5 := by rw [List.length_append,hA,hC]
  have hstart := h.segment.start.trans he
  refine ⟨A ++ C,l,hlen,hl,hstart,hs,?_⟩
  intro i hi hi'
  rw [← hstart, ← hA]
  exact (h.single_minimum hi (hi'.trans_eq hlen.symm)).2

end Quadratic
end Examples

end RealPowers
