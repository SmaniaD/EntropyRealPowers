import EntropyRealPowers.ScaleBound
import EntropyRealPowers.Attraction
import Mathlib.Tactic.LinearCombination

/-!
# A concrete orbit with a first meeting after three steps

We construct the example in Section 9 for the quadratic map. The
parameter a is chosen by a critical relation of period three. The
additional number r locates a negative cycle of period two. The two
relations determine the inequalities needed for the five-step orbit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Examples

/-- In the translated coordinate the quadratic map is a square. -/
theorem quadratic_map (a z : ℝ) : T 2 (-a) z = (z-a)^2 := by
  rw [T, Real.rpow_two, sq_abs, sub_eq_add_neg]

/-- The numbers giving the critical orbit and the two-cycle. -/
structure Quadratic where
  a : ℝ
  left : 7 / 4 < a
  right : a < 2
  critical : a ^ 2 - a = √a
  r : ℝ
  lower : 1 / 2 < r
  upper : r < 1
  relation : a = 1 + r + r^2

namespace Quadratic

/-- We use the open-interval form of the intermediate value theorem
twice, first for the parameter and then for the smaller point of the cycle. -/
theorem exists_example : Nonempty Quadratic := by
  let f := fun a : ℝ ↦ a^2 - a - √a
  have h₁ : f (7/4) < 0 := by
    apply sub_neg.mpr
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ (7/4)^2 - 7/4)]
    norm_num
  have h₂ : 0 < f 2 := by
    apply sub_pos.mpr
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2^2 - 2)]
    norm_num
  have hf : Continuous f :=
    ((continuous_id.pow 2).sub continuous_id).sub Real.continuous_sqrt
  obtain ⟨a, ⟨ha,ha'⟩, he⟩ := intermediate_value_Ioo (by norm_num : (7:ℝ)/4 ≤ 2)
    hf.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨h₁,h₂⟩)
  let g := fun r : ℝ ↦ 1 + r + r^2
  have hg : Continuous g := (continuous_const.add continuous_id).add (continuous_id.pow 2)
  have hmem : a ∈ Ioo (g (1/2)) (g 1) := by
    unfold g
    constructor <;> linarith
  obtain ⟨r, ⟨hr,hr'⟩, hr''⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/2 ≤ 1)
    hg.continuousOn hmem
  exact ⟨⟨a,ha,ha',sub_eq_zero.mp he,r,hr,hr',hr''.symm⟩⟩

variable (d : Quadratic)

theorem a_pos : 0 < d.a := by linarith [d.left]

theorem r_pos : 0 < d.r := by linarith [d.lower]

theorem interior : InteriorParam 2 (-d.a) := by
  have h : aStar 2 = 2 := by norm_num [aStar]
  exact ⟨neg_lt_neg (h.symm ▸ d.right), by linarith [d.left]⟩

/-- The three images of zero are a², a and zero. -/
theorem critical_orbit :
    T 2 (-d.a) 0 = d.a^2 ∧ T 2 (-d.a) (d.a^2) = d.a ∧ T 2 (-d.a) d.a = 0 := by
  simp [quadratic_map, d.critical, Real.sq_sqrt d.a_pos.le]

theorem repels : RepelsPositive (T 2 (-d.a)) := by
  apply repelsPositive_of_periodic (by norm_num)
  refine ⟨3, by decide, (T_periodic_zero_iff (by norm_num : (1 : ℝ) < 2) _ _).mp ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := d.critical_orbit
  change T 2 (-d.a) (T 2 (-d.a) (T 2 (-d.a) 0)) = 0
  rw [h₁,h₂,h₃]

/-- We keep the original unit of length. -/
def model : Model := originalModel (by norm_num) d.interior d.repels

theorem model_f : d.model.f = T 2 (-d.a) := originalModel_f _ _ _

/-- The minimum of the two-cycle. -/
def t := d.r^2

/-- The other point on the two-cycle. -/
def q := (1+d.r)^2

/-- This preimage of the minimum lies on the opposite side from q. -/
def v := d.a - d.r

def u := d.a + √d.v

def x := d.a - √d.u

theorem q_eq : d.q = d.a + d.r := by
  unfold q
  linear_combination -d.relation

theorem v_eq : d.v = 1 + d.r^2 := by
  unfold v
  linear_combination d.relation

theorem t_pos : 0 < d.t := pow_pos d.r_pos _

theorem t_lt : d.t < 1 := pow_lt_one₀ d.r_pos.le d.upper (by decide)

theorem v_gt : 1 < d.v := by rw [d.v_eq]; exact lt_add_of_pos_right _ d.t_pos

theorem v_lt : d.v < d.a := sub_lt_self _ d.r_pos

theorem q_gt : 1 < d.q := by rw [d.q_eq]; linarith [d.left,d.r_pos]

theorem q_lt_u : d.q < d.u := by
  rw [d.q_eq, u, add_lt_add_iff_left]
  exact (Real.lt_sqrt d.r_pos.le).mpr (by rw [d.v_eq]; linarith)

theorem u_gt : 1 < d.u := d.q_gt.trans d.q_lt_u

theorem u_lt : d.u < d.a^2 := by
  have h : √d.v < √d.a := Real.sqrt_lt_sqrt (zero_lt_one.trans d.v_gt).le d.v_lt
  unfold u
  linarith [d.critical]

theorem x_pos : 0 < d.x :=
  sub_pos.mpr ((Real.sqrt_lt' d.a_pos).mpr d.u_lt)

theorem x_lt : d.x < d.t := by
  have h := (Real.lt_sqrt (show 0 ≤ 1 + d.r by linarith [d.r_pos])).mpr d.q_lt_u
  unfold x t
  linarith [d.relation]

/-- The segment is x → u → v → t. The last two steps are t → q → t. -/
theorem orbit :
    T 2 (-d.a) d.x = d.u ∧ T 2 (-d.a) d.u = d.v ∧ T 2 (-d.a) d.v = d.t ∧
    T 2 (-d.a) d.t = d.q ∧ T 2 (-d.a) d.q = d.t := by
  simp only [quadratic_map]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [x, sub_right_comm, sub_self, zero_sub, neg_sq, Real.sq_sqrt (zero_lt_one.trans d.u_gt).le]
  · rw [u, add_sub_cancel_left, Real.sq_sqrt (zero_lt_one.trans d.v_gt).le]
  · rw [v, sub_right_comm, sub_self, zero_sub, neg_sq, t]
  · rw [show d.t-d.a = -(1+d.r) by unfold t; linarith [d.relation], neg_sq, q]
  · rw [d.q_eq, add_sub_cancel_left, t]

end Quadratic

end Examples

end RealPowers
