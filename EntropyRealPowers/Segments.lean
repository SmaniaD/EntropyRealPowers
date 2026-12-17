import EntropyRealPowers.Units
import EntropyRealPowers.WordAlgebra

/-!
# Realizations of a word

We recover the forward orbit from a word and its endpoint. Conversely,
a regular finite orbit specifies the word uniquely. We record the exact
concatenation and cutting rules, including the strict inequalities at
intermediate points. These rules apply in every choice of unit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

@[simp] theorem g_nil (D : Model) (y : ℝ) : D.g [] y = y := rfl

@[simp] theorem domain_nil (D : Model) (y : ℝ) : D.Domain [] y := trivial

/-- We record the signs in forward order. To recover the starting point,
first undo the suffix B from y, then undo A from that intermediate point. -/
theorem g_append (D : Model) (A B : Word) (y : ℝ) :
    D.g (A ++ B) y = D.g A (D.g B y) := by
  induction A with
  | nil => rfl
  | cons b A ih => rw [List.cons_append, g, g, ih]

theorem domain_append (D : Model) (A B : Word) (y : ℝ) :
    D.Domain (A ++ B) y ↔ D.Domain B y ∧ D.Domain A (D.g B y) := by
  induction A with
  | nil => simp
  | cons b A ih => rw [List.cons_append, Domain, Domain, ih, g_append, and_assoc]

theorem Domain.step (h : D.Domain (b :: W) y) :
    D.f (D.g (b :: W) y) = D.g W y :=
  D.f_step b h.2.le

/-- Strict positivity in the domain gives a nonzero root. Hence the
first letter specifies the side of the critical point unambiguously. -/
theorem Domain.side (h : D.Domain (b :: W) y) :
    D.g (b :: W) y < D.a ↔ b = true := by
  rw [g, add_lt_iff_neg_left]
  exact signed_lt b (mul_pos D.rootFactor_pos (Real.rpow_pos_of_pos h.2 _))

theorem Domain.ne_a (h : D.Domain (b :: W) y) : D.g (b :: W) y ≠ D.a :=
  D.f_pos.mp (h.step.symm ▸ h.2)

theorem Domain.pos (h : D.Domain W y) (hw : W ≠ []) : 0 < y := by
  rw [← word_decompose hw, domain_append] at h
  exact h.1.2

theorem Domain.iterate (h : D.Domain W y) : D.f^[W.length] (D.g W y) = y := by
  induction W with
  | nil => rfl
  | cons b W ih => rw [List.length_cons, iterate_succ_apply, h.step, ih h.1]

theorem Domain.regular (h : D.Domain W y) : Regular D.f (D.g W y) W.length := by
  induction W with
  | nil => exact fun _ hi ↦ by simp at hi
  | cons b W ih =>
    rintro (_ | i) hi
    · exact D.deriv_ne.mpr h.ne_a
    · rw [iterate_succ_apply, h.step]
      exact ih h.1 _ (Nat.lt_of_succ_lt_succ hi)

/-- Reading the forward orbit recovers the original signs. This is why
we can later compare two candidate words by comparing orbit segments. -/
theorem Domain.read_eq (h : D.Domain W y) : D.read (D.g W y) W.length = W := by
  induction W with
  | nil => rfl
  | cons b W ih =>
    rw [List.length_cons, read, h.step, ih h.1]
    cases b <;> simp [h.side]

@[simp] theorem read_length (D : Model) (x : ℝ) (n : ℕ) : (D.read x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [read, ih]

theorem read_add (D : Model) (x : ℝ) (n m : ℕ) :
    D.read x (n+m) = D.read x n ++ D.read (D.f^[n] x) m := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, read, read, ih, List.cons_append, iterate_succ_apply]

/-- A zero derivative at time i is equivalent to a zero image at time
i+1. Thus regularity through the last step uses positivity at the endpoint,
whereas the starting point itself may be zero. -/
theorem regular_of_positive (h : ∀ i, 0 < i → i ≤ n → 0 < D.f^[i] x) :
    Regular D.f x n := by
  intro i hi
  rw [D.deriv_ne, ← D.f_pos, ← iterate_succ_apply' D.f]
  exact h _ (Nat.succ_pos _) hi

/-- Conversely, start with a regular orbit and read its signs. Peeling
off the first step reduces the assertion to the orbit starting at f(x).
The sign at x then selects the inverse taking f(x) back to x. -/
theorem segment_read (h : Regular D.f x n) :
    D.Segment (D.read x n) x (D.f^[n] x) := by
  induction n generalizing x with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have hh := ih (x := D.f x) (fun i hi ↦ h (i+1) (by omega))
    have hp := D.f_pos.mpr (D.deriv_ne.mp (h 0 (Nat.succ_pos _)))
    rw [read, iterate_succ_apply]
    exact ⟨⟨hh.domain,hh.start.symm ▸ hp⟩,by rw [g, hh.start, D.f_undo]⟩

theorem Segment.iterate (h : D.Segment W x y) : D.f^[W.length] x = y := by
  rw [← h.start]
  exact h.domain.iterate

theorem Segment.read_eq (h : D.Segment W x y) : D.read x W.length = W := by
  rw [← h.start]
  exact h.domain.read_eq

theorem Segment.regular (h : D.Segment W x y) : Regular D.f x W.length := by
  rw [← h.start]
  exact h.domain.regular

theorem Segment.positive (h : D.Segment W x y) (hi : 0 < i) (hle : i ≤ W.length) :
    0 < D.f^[i] x := by
  cases i with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply', D.f_pos, ← D.deriv_ne]
    exact h.regular i hle

theorem Segment.append (h : D.Segment A x y) (h' : D.Segment B y z) :
    D.Segment (A ++ B) x z := by
  constructor
  · rw [domain_append, h'.start]
    exact ⟨h'.domain,h.domain⟩
  · rw [g_append, h'.start, h.start]

/-- Both pieces must have the same point at the cut. It can be found
from the terminal value z alone, by applying the inverse for B. -/
theorem Segment.split (h : D.Segment (A ++ B) x z) :
    D.Segment A x (D.g B z) ∧ D.Segment B (D.g B z) z :=
  ⟨⟨((D.domain_append _ _ _).mp h.domain).2, (D.g_append _ _ _).symm.trans h.start⟩,
    ⟨((D.domain_append _ _ _).mp h.domain).1,rfl⟩⟩

theorem Segment.at_cut (h : D.Segment (A ++ B) x z) :
    D.f^[A.length] x = D.g B z := h.split.1.iterate

theorem Segment.unique (h : D.Segment A x y) (h' : D.Segment B x z)
    (he : A.length = B.length) : A = B := by
  exact h.read_eq.symm.trans (he.symm ▸ h'.read_eq)

/-- When a segment is known, we can compute P, H and K either from
the terminal point and the signs, or directly along the orbit of x. -/
theorem Segment.P_eq (h : D.Segment W x y) : D.Pval W y = P D.f x W.length := by
  rw [Pval, h.start]

theorem Segment.H_eq (h : D.Segment W x y) : D.Hval W y = H D.f x W.length := by
  rw [Hval, h.start]

theorem Segment.K_eq (h : D.Segment W x y) : D.Kval W y = curv D.f x W.length := by
  rw [Kval, h.start]

/-- Restrict a bound on intermediate points to a prefix or a suffix. -/
theorem High.left (h : D.High x n t) (hm : m ≤ n) : D.High x m t :=
  fun i hi him ↦ h i hi (him.trans_le hm)

theorem High.right (h : D.High x n t) (hm : i+m ≤ n) : D.High (D.f^[i] x) m t := by
  intro j hj hjm
  rw [← iterate_add_apply]
  exact h _ (by omega) (by omega)

theorem High.weaken (h : D.High x n t) (hu : u ≤ t) : D.High x n u :=
  fun i hi hin ↦ hu.trans_lt (h i hi hin)

/-- Neither of the two bounds checks the point where the pieces meet.
We therefore supply that inequality separately and split the indices
according to whether they fall before, at or after the cut. -/
theorem High.join (h : D.High x n t) (hy : t < D.f^[n] x)
    (h' : D.High (D.f^[n] x) m t) : D.High x (n+m) t := by
  intro i hi hin
  rcases lt_trichotomy i n with hlt | he | hgt
  · exact h _ hi hlt
  · exact he.symm ▸ hy
  · have := h' (i-n) (by omega) (by omega)
    rwa [← iterate_add_apply, Nat.sub_add_cancel hgt.le] at this

theorem Segment.high_suffix (h : D.Segment (A ++ B) x z)
    (hh : D.High x (A ++ B).length t) : D.High (D.g B z) B.length t := by
  rw [← h.at_cut]
  exact hh.right (by rw [List.length_append])

theorem Segment.high_prefix (h : D.Segment (A ++ B) x z)
    (hh : D.High x (A ++ B).length t) : D.High (D.g A (D.g B z)) A.length t := by
  rw [← g_append, h.start]
  exact hh.left (by rw [List.length_append]; omega)

theorem Segment.high_join (h : D.Segment A x y) (h₁ : D.High x A.length t) (hy : t < y)
    (h₂ : D.High y B.length t) : D.High x (A ++ B).length t := by
  rw [List.length_append]
  rw [← h.iterate] at hy h₂
  exact h₁.join hy h₂

theorem Domain.toSegment (h : D.Domain W y) : D.Segment W (D.g W y) y := ⟨h,rfl⟩

theorem Domain.P_ne (h : D.Domain W y) : D.Pval W y ≠ 0 := h.regular.P_ne D.diff

theorem Domain.H_eq (h : D.Domain W y) (hw : W ≠ []) :
    D.Hval W y = y * D.Kval W y := by
  have hy := h.pos hw
  rw [Hval, Kval, RealPowers.H_eq D.diff (h.iterate.symm ▸ hy.ne'), h.iterate]

theorem Domain.P_append (h : D.Domain (A ++ B) y) :
    D.Pval (A ++ B) y = D.Pval A (D.g B y) * D.Pval B y := by
  obtain ⟨hp,_⟩ := h.toSegment.split
  rw [Pval, List.length_append, P_add D.diff, hp.iterate, hp.P_eq]
  rfl

/-- To use the addition formula for H in inverse coordinates, write
the point at the cut as g B y. The prefix is nonempty, so its endpoint
is positive. This justifies the denominator in the contribution from A. -/
theorem Domain.H_append (h : D.Domain (A ++ B) y) (ha : A ≠ []) (hb : B ≠ []) :
    D.Hval (A ++ B) y = D.Hval B y +
      D.Pval B y * y / D.g B y * D.Hval A (D.g B y) := by
  obtain ⟨hp,hs⟩ := h.toSegment.split
  have hne : D.f^[A.length] (D.g (A ++ B) y) ≠ 0 := by
    rw [hp.iterate]
    exact (hp.domain.pos ha).ne'
  rw [Hval, List.length_append, H_add D.diff hne ((word_ne_iff _).mp hb),
    hp.iterate, Py, hs.iterate, hp.H_eq, hs.H_eq, hs.P_eq]

end Model

end RealPowers
