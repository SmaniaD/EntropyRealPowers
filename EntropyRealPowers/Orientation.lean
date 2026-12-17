import EntropyRealPowers.InverseCalculus

/-!
# Reading the orientation of a branch

The product of the signs determines the direction of monotonicity on
the entire interval of definition. In the signed variable the last
factor is the derivative of an affine function, so the orientation
remains unchanged as the argument passes through zero.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem Py_one (D : Model) (x : ℝ) :
    Py D.f x 1 = D.α * (x-D.a) := by
  apply mul_left_cancel₀ D.unit_ne
  rw [D.Py_eq, Py_succ D.order, P_zero, iterate_zero_apply, mul_one,
    mul_left_comm D.r, mul_sub, D.mul_a, sub_neg_eq_add]

theorem P_one_formula (D : Model) (x : ℝ) (hx : x ≠ D.a) :
    P D.f x 1 = D.α * (x-D.a) / D.f x :=
  (eq_div_iff (D.f_pos.mpr hx).ne').mpr (D.Py_one x)

/-- The factor contributed by a single letter has the indicated sign. -/
theorem Domain.first_sign (h : D.Domain (b :: W) y) :
    0 < RealPowers.signed b 1 * P D.f (D.g (b :: W) y) 1 := by
  rw [D.P_one_formula _ h.ne_a, h.step, g, add_sub_cancel_left]
  have hp := mul_pos D.rootFactor_pos (Real.rpow_pos_of_pos h.2 D.α)
  cases b
  · exact mul_pos one_pos (div_pos (mul_pos D.α_pos hp) h.2)
  · simp only [RealPowers.signed, ite_true, neg_mul, one_mul, mul_neg, neg_div, neg_neg]
    exact div_pos (mul_pos D.α_pos hp) h.2

/-- At each step the first letter determines the sign of the inverse
derivative. Multiply by the corresponding sign for the shorter word.
This gives a positive product of the orientation and the derivative. -/
theorem Domain.oriented (h : D.Domain W y) : 0 < orientation W * D.Pval W y := by
  induction W with
  | nil => simp [Pval,orientation]
  | cons b W ih =>
    have hp := mul_pos h.first_sign (ih h.1)
    rw [orientation, Pval, List.length_cons, Nat.add_comm W.length, P_add D.diff,
      iterate_one, h.step]
    simpa only [Pval, mul_mul_mul_comm (RealPowers.signed b 1) (P _ _ 1)] using hp

/-- For a signed branch, separate the last factor. The affine step
has the sign of the last letter even at argument zero. All preceding
factors belong to the ordinary inverse of the shorter word. -/
theorem SignedDomain.oriented (h : D.SignedDomain W u) :
    0 < orientation W * deriv (D.G W) u := by
  have ho : orientation W = orientation W.dropLast * signed (lastSign W) 1 := by
    have he := orientation_append W.dropLast [lastSign W]
    rw [word_decompose h.1, orientation, orientation, mul_one] at he
    exact he
  rw [h.deriv_G, ho, mul_mul_mul_comm]
  apply mul_pos h.2.oriented
  cases lastSign W <;> simpa [signed] using D.rootFactor_pos

theorem Domain.orientation_neg (h : D.Domain W y) :
    D.Pval W y < 0 ↔ orientation W = -1 := by
  have hp := h.oriented
  rcases orientation_cases W with he | he <;> rw [he] at hp ⊢ <;> constructor <;>
    intro <;> linarith

theorem Domain.orientation_pos (h : D.Domain W y) :
    0 < D.Pval W y ↔ orientation W = 1 := by
  have hp := h.oriented
  rcases orientation_cases W with he | he <;> rw [he] at hp ⊢ <;> constructor <;>
    intro <;> linarith

theorem SignedDomain.orientation_neg (h : D.SignedDomain W u) :
    deriv (D.G W) u < 0 ↔ orientation W = -1 := by
  have hp := h.oriented
  rcases orientation_cases W with he | he <;> rw [he] at hp ⊢ <;> constructor <;>
    intro <;> linarith

theorem SignedDomain.orientation_pos (h : D.SignedDomain W u) :
    0 < deriv (D.G W) u ↔ orientation W = 1 := by
  have hp := h.oriented
  rcases orientation_cases W with he | he <;> rw [he] at hp ⊢ <;> constructor <;>
    intro <;> linarith

/-- The sign of the derivative gives a comparison between any two
points of the domain because the entire interval between them also
lies in the domain. -/
theorem g_strictMono (D : Model) (ho : orientation W = 1) :
    StrictMonoOn (D.g W) {x | D.Domain W x} := by
  apply strictMonoOn_of_deriv_pos (D.domain_connected W).convex
    (D.g_continuous W).continuousOn
  intro z hz
  have hd : D.Domain W z := interior_subset hz
  rw [hd.deriv_g]
  exact hd.orientation_pos.mpr ho

theorem g_strictAnti (D : Model) (ho : orientation W = -1) :
    StrictAntiOn (D.g W) {x | D.Domain W x} := by
  apply strictAntiOn_of_deriv_neg (D.domain_connected W).convex
    (D.g_continuous W).continuousOn
  intro z hz
  have hd : D.Domain W z := interior_subset hz
  rw [hd.deriv_g]
  exact hd.orientation_neg.mpr ho

theorem G_strictMono (D : Model) (ho : orientation W = 1) :
    StrictMonoOn (D.G W) {x | D.SignedDomain W x} := by
  apply strictMonoOn_of_deriv_pos (D.signedDomain_connected W).convex
    (D.G_continuous W).continuousOn
  intro z hz
  have hd := interior_subset hz
  change D.SignedDomain W z at hd
  exact hd.orientation_pos.mpr ho

theorem G_strictAnti (D : Model) (ho : orientation W = -1) :
    StrictAntiOn (D.G W) {x | D.SignedDomain W x} := by
  apply strictAntiOn_of_deriv_neg (D.signedDomain_connected W).convex
    (D.G_continuous W).continuousOn
  intro z hz
  have hd := interior_subset hz
  change D.SignedDomain W z at hd
  exact hd.orientation_neg.mpr ho

/-- The signed branch is injective in both orientations. We can thus
recover a signed argument from the starting point of its orbit. -/
theorem G_injOn (D : Model) (W : Word) : InjOn (D.G W) {x | D.SignedDomain W x} := by
  rcases orientation_cases W with ho | ho
  · exact (D.G_strictMono ho).injOn
  · exact (D.G_strictAnti ho).injOn

theorem SignedDomain.deriv_neg (h : D.SignedDomain W u) (hd : D.Domain W y)
    (hn : D.Pval W y < 0) : deriv (D.G W) u < 0 :=
  h.orientation_neg.mpr (hd.orientation_neg.mp hn)

theorem SignedDomain.deriv_pos (h : D.SignedDomain W u) (hd : D.Domain W y)
    (hp : 0 < D.Pval W y) : 0 < deriv (D.G W) u :=
  h.orientation_pos.mpr (hd.orientation_pos.mp hp)

end Model

end RealPowers
