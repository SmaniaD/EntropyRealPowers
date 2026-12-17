import EntropyRealPowers.LapIterate
import EntropyRealPowers.EntropySeparated
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Counting laps in a dynamical ball

Fix a block length `q`. We choose a scale depending only on the
partition for the iterate of order `q`. In a ball of this radius we
need just one bit to specify a branch of that iterate. At a shared
endpoint we use the branch on the left.

We then assign to an interior point of each lap at time `n` a nearby
center in a maximal separated set, together with one bit for each
block of length `q`. Equal records force injectivity on the interval
joining the two points. This is the finite lower estimate of
Proposition 2.2.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f g : ℝ → ℝ} {a b x y d e : ℝ} {n q : ℕ}

/-- An interval of sufficiently small radius contains at most one
point of a given finite set. No minimum is needed if there is at most
one point in the set. -/
private theorem single_cut_scale (s : Finset ℝ) :
    ∃ ε > (0 : ℝ), ∀ z, ∀ u ∈ s, ∀ v ∈ s, dist u z < ε → dist v z < ε → u = v := by
  by_cases h : s.offDiag.Nonempty
  · obtain ⟨w, hw, hmin⟩ := s.offDiag.exists_min_image (fun p ↦ dist p.1 p.2) h
    have hp := dist_pos.mpr (Finset.mem_offDiag.mp hw).2.2
    refine ⟨_, half_pos hp, ?_⟩
    intro z u hu v hv huz hvz
    by_contra huv
    have hle : dist w.1 w.2 ≤ dist u v := hmin (u, v) (Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩)
    linarith [dist_triangle_right u v z]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z u hu v hv _ _
    exact by_contra fun huv ↦ h ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩

namespace LapCuts

variable (p : LapCuts g a b)

include p in
/-- Inside each small ball, points with the same bit lie in a common
lap. Only the center and the point are needed to compute the bit. -/
theorem two_choices :
    ∃ ε > (0 : ℝ), ∃ bit : ℝ → ℝ → Bool, ∀ z, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist x z < ε → dist y z < ε → bit z x = bit z y → InjOn g (uIcc x y) := by
  classical
  obtain ⟨ε, he, huniq⟩ := single_cut_scale p.cuts
  let bit := fun z x : ℝ ↦ decide (∃ u ∈ p.cuts, dist u z < ε ∧ u < x)
  have haux (z x y : ℝ) (hx : a ≤ x) (hy : y ≤ b)
      (hxz : dist x z < ε) (hyz : dist y z < ε) (heq : bit z x = bit z y) :
      InjOn g (Icc x y) := by
    apply (p.criterion hx hy).mpr
    intro v hv hv'
    have hvz : dist v z < ε := by
      rw [Real.dist_eq, abs_lt] at hxz hyz ⊢
      exact ⟨hxz.1.trans (sub_lt_sub_right hv'.1 _),
        (sub_lt_sub_right hv'.2 _).trans hyz.2⟩
    obtain ⟨u, hu, huz, hux⟩ := (decide_eq_decide.mp heq).mpr ⟨v, hv, hvz, hv'.2⟩
    exact hv'.1.not_ge (huniq z u hu v hv huz hvz ▸ hux.le)
  refine ⟨ε, he, bit, ?_⟩
  intro z x hx y hy hxz hyz heq
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]
    exact haux z x y hx.1 hy.2 hxz hyz heq
  · rw [uIcc_of_ge h]
    exact haux z y x hy.1 hx.2 hyz hxz heq.symm

/-- We use the midpoint to avoid any ambiguity at shared endpoints. -/
def witness (d : ℝ) := (d + p.right d) / 2

theorem witness_interior (hd : d ∈ p.starts) : p.witness d ∈ Ioo d (p.right d) := by
  unfold witness
  constructor <;> linarith [p.lt_right hd]

theorem witness_mem (hd : d ∈ p.starts) : p.witness d ∈ Icc a b :=
  p.gap_subset hd (Ioo_subset_Icc_self (p.witness_interior hd))

theorem not_injOn_of_start_lt (hd : d ∈ p.starts) (he : e ∈ p.starts) (h : d < e) :
    ¬ InjOn g (uIcc (p.witness d) (p.witness e)) := by
  have hcut : e ∈ p.cuts := (Finset.mem_insert.mp he).resolve_left fun heq ↦
    (p.start_mem hd).1.not_gt (h.trans_eq heq)
  have h₁ := (p.witness_interior hd).2.trans_le (p.right_le_start hd he h)
  have h₂ := (p.witness_interior he).1
  rw [uIcc_of_le (h₁.trans h₂).le]
  intro hi
  exact (p.criterion (p.witness_mem hd).1 (p.witness_mem he).2).mp hi _ hcut ⟨h₁, h₂⟩

theorem eq_of_injOn_witnesses (hd : d ∈ p.starts) (he : e ∈ p.starts)
    (hi : InjOn g (uIcc (p.witness d) (p.witness e))) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact (p.not_injOn_of_start_lt hd he h hi).elim
  · exact h
  · rw [uIcc_comm] at hi
    exact (p.not_injOn_of_start_lt he hd h hi).elim

end LapCuts

/-- Read the record one block at a time. Injectivity up to time `i*q`
identifies the image of the original interval with the interval
between the two images. We can therefore use the next bit on this
whole image. -/
theorem injOn_of_blocks (hc : ContinuousOn f (Icc a b))
    (hf : MapsTo f (Icc a b) (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (m : ℕ) (hblock : ∀ i < m, InjOn (f^[q]) (uIcc (f^[i*q] x) (f^[i*q] y))) :
    InjOn (f^[m*q]) (uIcc x y) := by
  induction m with
  | zero => simp
  | succ i ih =>
    have hi := ih fun j hj ↦ hblock j (Nat.lt_succ_of_lt hj)
    have him := image_uIcc_of_injOn
      ((hc.iterate hf _).mono (uIcc_subset_Icc hx hy)) hi
    rw [Nat.succ_mul, Nat.add_comm, iterate_add, hi.comp_iff, him]
    exact hblock i (Nat.lt_succ_self _)

/-- The number of blocks, including the last (possibly incomplete)
one. Only their initial times occur in the dynamical ball. -/
theorem block_times (n : ℕ) (hq : 0 < q) :
    n ≤ ⌈(n : ℝ) / q⌉₊ * q ∧ ∀ i < ⌈(n : ℝ) / q⌉₊, i * q < n := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · exact_mod_cast (div_le_iff₀ hp).mp (Nat.le_ceil ((n : ℝ) / q))
  · intro i hi
    exact_mod_cast (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp hi)

/-- Counting the possible records. The record consists of a list of
bits and one center. It is enough that the centers cover the witnesses,
although we have a cover of the whole interval. -/
theorem LapCuts.card_le_records (r : LapCuts (f^[n]) a b)
    (hc : ContinuousOn f (Icc a b)) (hf : MapsTo f (Icc a b) (Icc a b))
    (m : ℕ) (hm : n ≤ m * q) (htime : ∀ i < m, i * q < n)
    {ε : ℝ} (bit : ℝ → ℝ → Bool)
    (hsame : ∀ z, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x z < ε → dist y z < ε →
      bit z x = bit z y → InjOn (f^[q]) (uIcc x y))
    (t : Finset ℝ) (hcov : ∀ x ∈ Icc a b, ∃ y ∈ t,
      ∀ j < n, dist (f^[j] x) (f^[j] y) < ε) :
    r.starts.card ≤ 2 ^ m * t.card := by
  let w : r.starts → ℝ := fun d ↦ r.witness d
  have hw (d : r.starts) : w d ∈ Icc a b := r.witness_mem d.property
  have hcent (d : r.starts) : ∃ z : t, ∀ j < n,
      dist (f^[j] (w d)) (f^[j] z.val) < ε := by
    obtain ⟨z, hz, h⟩ := hcov _ (hw d)
    exact ⟨⟨z, hz⟩, h⟩
  choose center hclose using hcent
  let bits : r.starts → Fin m → Bool := fun d i ↦
    bit (f^[i.val*q] (center d).val) (f^[i.val*q] (w d))
  let record : r.starts → (Fin m → Bool) × t := fun d ↦ (bits d, center d)
  have hi : Injective record := by
    intro d e hde
    have h₁ : bits d = bits e := congrArg Prod.fst hde
    have h₂ : center d = center e := congrArg Prod.snd hde
    have hblocks : ∀ i < m, InjOn (f^[q]) (uIcc (f^[i*q] (w d)) (f^[i*q] (w e))) := by
      intro i hi
      have hi' := htime i hi
      have hp := congrFun h₁ ⟨i, hi⟩
      dsimp [bits] at hp
      rw [h₂] at hp
      have hd := hclose d (i*q) hi'
      rw [h₂] at hd
      exact hsame _ _ (hf.iterate _ (hw d)) _ (hf.iterate _ (hw e)) hd (hclose e _ hi') hp
    have hinj := injOn_of_blocks hc hf (hw d) (hw e) m hblocks
    exact Subtype.ext (r.eq_of_injOn_witnesses d.property e.property
      (injOn_of_iterate_injOn hinj hm))
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using Fintype.card_le_of_injective record hi

/-- Proposition 2.2, the finite lower estimate. The scale is chosen for
`q` before choosing the time `n`. -/
theorem LapCuts.lapCount_le (p : LapCuts f a b)
    (hf : MapsTo f (Icc a b) (Icc a b)) (hq : 0 < q) :
    ∃ ε > (0 : ℝ), ∀ n : ℕ, lapCount f (Icc a b) n ≤
      2 ^ ⌈(n : ℝ) / q⌉₊ * separatedCount f (Icc a b) n ε := by
  obtain ⟨ε, he, bit, hsame⟩ := (p.iterate hf q).two_choices
  refine ⟨ε, he, fun n ↦ ?_⟩
  obtain ⟨t, _, hcard, hcov⟩ := exists_separated_cover isCompact_Icc hf n he
  obtain ⟨hm, htime⟩ := block_times n hq
  rw [p.lapCount_eq hf, ← (p.iterate hf n).card_starts, ← hcard]
  exact (p.iterate hf n).card_le_records p.continuous hf _ hm htime bit hsame t hcov

end RealPowers
