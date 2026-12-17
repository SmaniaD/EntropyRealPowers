import EntropyRealPowers.Cycles
import EntropyRealPowers.Orientation

/-!
# Changing units at a meeting

Write `D'` for the model in which the new unit has length t in the
old coordinate. An ordinary terminal point y then represents ty. A
signed argument u represents `t^α u`. We verify the two changes of
variable separately. In particular a witness remains a witness and
the sign and cycle estimates survive a change of unit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

/-- A segment can be recognized using forward data alone. We check
regularity, the endpoint and the word obtained by reading the orbit.
This avoids rescaling a nested sequence of inverse powers. -/
theorem segment_iff (D : Model) (W : Word) (x y : ℝ) :
    D.Segment W x y ↔ Regular D.f x W.length ∧ D.f^[W.length] x = y ∧
      D.read x W.length = W := by
  refine ⟨fun h ↦ ⟨h.regular,h.iterate,h.read_eq⟩, ?_⟩
  rintro ⟨hr, he, hw⟩
  have hs := segment_read hr
  rwa [he, hw] at hs

section Scale

variable (D : Model) (t : ℝ) (ht : 0 < t)

/-- The critical point and each orbit point change by the same
positive factor, so every test for being to the left is preserved. -/
theorem rescale_read (x : ℝ) (n : ℕ) :
    (D.rescale t ht).read x n = D.read (t*x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : x < (D.rescale t ht).a ↔ t*x < D.a := by
      rw [← D.rescale_a t ht, mul_lt_mul_iff_right₀ ht]
    rw [read, read, ih, D.rescale_f t ht]
    simp only [he]

theorem rescale_regular (x : ℝ) (n : ℕ) :
    Regular (D.rescale t ht).f x n ↔ Regular D.f (t*x) n := by
  unfold Regular
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [deriv_ne, deriv_ne, ← D.rescale_iterate t ht, ← D.rescale_a t ht, ne_eq, ne_eq, mul_right_inj' ht.ne']

theorem rescale_high (x : ℝ) (n : ℕ) (b : ℝ) :
    (D.rescale t ht).High x n b ↔ D.High (t*x) n (t*b) := by
  simp only [High, ← D.rescale_iterate t ht, mul_lt_mul_iff_right₀ ht]

theorem rescale_segment (W : Word) (x y : ℝ) :
    (D.rescale t ht).Segment W x y ↔ D.Segment W (t*x) (t*y) := by
  rw [segment_iff, segment_iff, D.rescale_regular, D.rescale_read, ← D.rescale_iterate,
    mul_right_inj' ht.ne']

/-- Having a regular inverse at y means having a segment ending at y.
We thus obtain the domain equivalence by changing both endpoints. -/
theorem rescale_domain (W : Word) (y : ℝ) :
    (D.rescale t ht).Domain W y ↔ D.Domain W (t*y) := by
  constructor
  · intro h
    exact ((D.rescale_segment t ht _ _ _).mp h.toSegment).domain
  · intro h
    have hs := (D.rescale_segment t ht W (D.g W (t*y)/t) y).mpr
      (by rw [mul_div_cancel₀ _ ht.ne']; exact h.toSegment)
    exact hs.domain

theorem rescale_cycle (W : Word) (y : ℝ) :
    (D.rescale t ht).Cycle W y ↔ D.Cycle W (t*y) := by
  constructor
  · intro h
    exact ⟨(D.rescale_segment t ht _ _ _).mp h.toSegment, h.nonempty, mul_pos ht h.pos,
      (D.rescale_high t ht _ _ _).mp h.high⟩
  · intro h
    exact ⟨(D.rescale_segment t ht _ _ _).mpr h.toSegment, h.nonempty,
      (mul_pos_iff_of_pos_left ht).mp h.pos, (D.rescale_high t ht _ _ _).mpr h.high⟩

/-- The witness condition tests a second orbit. Scale its two
endpoints and every intermediate inequality, keeping the list of signs. -/
theorem rescale_witness (W : Word) (x y : ℝ) :
    (D.rescale t ht).Witness W x y ↔ D.Witness W (t*x) (t*y) := by
  constructor
  · intro h
    refine ⟨mul_nonneg ht.le h.nonneg, (mul_le_mul_iff_right₀ ht).mpr h.le, ?_,
      (D.rescale_high t ht _ _ _).mp h.high, (D.rescale_read t ht x _).symm.trans h.signs⟩
    rw [← D.rescale_iterate t ht]
    exact mul_le_mul_of_nonneg_left h.last ht.le
  · intro h
    refine ⟨(mul_nonneg_iff_of_pos_left ht).mp h.nonneg, (mul_le_mul_iff_right₀ ht).mp h.le, ?_,
      (D.rescale_high t ht _ _ _).mpr h.high, (D.rescale_read t ht x _).trans h.signs⟩
    rw [← mul_le_mul_iff_right₀ ht, D.rescale_iterate]
    exact h.last

/-- The signed argument represents a root of the terminal length.
Thus its change of scale is t^α even though the point after the affine
inverse step changes by t. -/
theorem rescale_seed (W : Word) (u : ℝ) :
    t * (D.rescale t ht).seed W u = D.seed W (t^D.α * u) := by
  rw [seed, seed, mul_add, D.rescale_a, mul_signed, ← mul_assoc,
    D.rescale_rootFactor, mul_assoc]

theorem rescale_signedDomain (W : Word) (u : ℝ) :
    (D.rescale t ht).SignedDomain W u ↔ D.SignedDomain W (t^D.α * u) := by
  rw [SignedDomain, SignedDomain, D.rescale_domain, D.rescale_seed]

end Scale

theorem Domain.rescale_g {ht : 0 < t} (h : (D.rescale t ht).Domain W y) :
    t * (D.rescale t ht).g W y = D.g W (t*y) :=
  ((D.rescale_segment t ht _ _ _).mp h.toSegment).start.symm

theorem SignedDomain.rescale_G {ht : 0 < t} (h : (D.rescale t ht).SignedDomain W u) :
    t * (D.rescale t ht).G W u = D.G W (t^D.α * u) := by
  rw [G, G, h.2.rescale_g, D.rescale_seed]

theorem Domain.rescale_Pval {ht : 0 < t} (h : (D.rescale t ht).Domain W y) :
    (D.rescale t ht).Pval W y = D.Pval W (t*y) := by
  rw [Pval, Pval, D.rescale_P, h.rescale_g]

theorem Domain.rescale_Hval {ht : 0 < t} (h : (D.rescale t ht).Domain W y) :
    (D.rescale t ht).Hval W y = D.Hval W (t*y) := by
  rw [Hval, Hval, D.rescale_H, h.rescale_g]

/-- Both quantities in the cycle estimate are unchanged when evaluated
at corresponding points. The threshold depends only on the order. -/
theorem Domain.rescale_bound {ht : 0 < t} (h : (D.rescale t ht).Domain W y) :
    (D.rescale t ht).CycleBound W y ↔ D.CycleBound W (t*y) := by
  rw [CycleBound, CycleBound, h.rescale_Hval, h.rescale_Pval]
  rfl

/-- Changing units preserves the word length. We can apply the original
induction hypothesis to the rescaled endpoints and witness at the same
stage m. -/
theorem SignThrough.rescale (h : D.SignThrough m) (t : ℝ) (ht : 0 < t) :
    (D.rescale t ht).SignThrough m := by
  rintro W y hw hle hd hy hs hh ⟨x,hx⟩
  rw [hd.rescale_Hval]
  have hhi := (D.rescale_high t ht _ _ _).mp hh
  rw [hd.rescale_g] at hhi
  refine h W (t*y) hw hle ((D.rescale_domain t ht _ _).mp hd)
    (mul_pos ht hy) ?_ hhi ⟨_,(D.rescale_witness t ht _ _ _).mp hx⟩
  rw [← hd.rescale_g]
  exact mul_le_mul_of_nonneg_left hs ht.le

theorem CyclesThrough.rescale (h : D.CyclesThrough m) (t : ℝ) (ht : 0 < t) :
    (D.rescale t ht).CyclesThrough m := by
  intro W y hle hc hn
  rw [hc.domain.rescale_bound]
  rw [hc.domain.rescale_Pval] at hn
  exact h _ _ hle ((D.rescale_cycle t ht _ _).mp hc) hn

/-- Taking the positive minimum as the new unit makes it one.
The next two identities show that this normalization preserves the
inverse multiplier and H at the minimum. -/
theorem Cycle.normalize (h : D.Cycle W t) : (D.rescale t h.pos).Cycle W 1 := by
  rwa [D.rescale_cycle, mul_one]

theorem Cycle.normalize_P (h : D.Cycle W t) :
    (D.rescale t h.pos).Pval W 1 = D.Pval W t := by
  rw [h.normalize.domain.rescale_Pval, mul_one]

theorem Cycle.normalize_H (h : D.Cycle W t) :
    (D.rescale t h.pos).Hval W 1 = D.Hval W t := by
  rw [h.normalize.domain.rescale_Hval, mul_one]

end Model

end RealPowers
