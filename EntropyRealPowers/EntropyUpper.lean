import EntropyRealPowers.LapIterate
import EntropyRealPowers.EntropySeparated

/-!
# The upper estimate for separated sets

On a single lap we measure distance from the first point by the sum
of the distances over the first `n` iterates. For points in increasing
order these sums telescope. We first isolate the resulting elementary
counting argument. The same argument works for a compact invariant
subset of an interval if points with the same record are on a common
branch of the iterate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f : ℝ → ℝ} {s : Set ℝ} {t : Finset ℝ}
  {a b x y z ε : ℝ} {n : ℕ}

/-- Summing the increments of an increasing function over a finite
ordered set. We state the conclusion with an extra `ε` to cover the
one-point case without subtracting natural numbers. -/
private theorem last_increment (t : Finset ℝ) (A : ℝ → ℝ)
    (h₀ : ∀ x ∈ t, 0 ≤ A x)
    (hstep : ∀ x ∈ t, ∀ y ∈ t, x < y → A x + ε ≤ A y)
    (hne : t.Nonempty) : ∃ z ∈ t, (t.card : ℝ) * ε ≤ A z + ε := by
  induction t using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert z t hlt ih =>
    refine ⟨z, Finset.mem_insert_self _ _, ?_⟩
    have hz : z ∉ t := fun h ↦ (hlt z h).false
    rw [Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases t.eq_empty_or_nonempty with he | ht
    · simpa [he] using h₀ z (Finset.mem_insert_self _ _)
    · have hsub := Finset.subset_insert z t
      obtain ⟨y, hy, h⟩ := ih (fun x hx ↦ h₀ x (hsub hx))
        (fun x hx y hy ↦ hstep x (hsub hx) y (hsub hy)) ht
      exact add_le_add_left
        (h.trans (hstep y (hsub hy) z (Finset.mem_insert_self _ _) (hlt y hy))) _

/-- Sum of distances at all times before `n`. -/
def orbitDistanceSum (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, dist (f^[j] x) (f^[j] y)

theorem orbitDistanceSum_nonneg (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    0 ≤ orbitDistanceSum f n x y := Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- The two possible orientations give the same telescoping identity. -/
theorem orbitDistanceSum_add (hy : y ∈ Icc x z)
    (hc : ∀ j < n, ContinuousOn (f^[j]) (Icc x z)) (hi : InjOn (f^[n]) (Icc x z)) :
    orbitDistanceSum f n x y + orbitDistanceSum f n y z = orbitDistanceSum f n x z := by
  unfold orbitDistanceSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hm := mem_image_of_mem (f^[j]) hy
  rw [(images_of_injOn_Icc (hy.1.trans hy.2) (hc j hj')
    (injOn_of_iterate_injOn hi hj'.le)).1, mem_uIcc] at hm
  simp only [Real.dist_eq]
  rcases hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    ring

theorem orbitDistanceSum_le (hf : MapsTo f s s) (hs : s ⊆ Icc a b)
    (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) :
    orbitDistanceSum f n x y ≤ n * (b - a) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (b - a) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.dist_eq, abs_le]
      obtain ⟨h₁, h₂⟩ := hs (hf.iterate j hx)
      obtain ⟨h₃, h₄⟩ := hs (hf.iterate j hy)
      constructor <;> linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem Separated.le_orbitDistanceSum (ht : Separated f s n ε t)
    (hx : x ∈ t) (hy : y ∈ t) (hne : x ≠ y) : ε ≤ orbitDistanceSum f n x y := by
  obtain ⟨i, hi, hd⟩ := ht.2 hx hy hne
  exact hd.trans (Finset.single_le_sum (f := fun j ↦ dist (f^[j] x) (f^[j] y))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_range.mpr hi))

/-- A single lap contributes at most a linear factor. The hypothesis
`hi` concerns the intervals between pairs of points, so it also applies
to the sets of points with a given list of signs in the escape case. -/
theorem Separated.card_le_one_piece (ht : Separated f s n ε t) (he : 0 < ε)
    (hab : a ≤ b) (hs : s ⊆ Icc a b) (hf : MapsTo f s s)
    (hc : ∀ j < n, ContinuousOn (f^[j]) (Icc a b))
    (hi : ∀ x ∈ t, ∀ y ∈ t, x ≤ y → InjOn (f^[n]) (Icc x y)) :
    (t.card : ℝ) ≤ 1 + n * (b - a) / ε := by
  rcases t.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) he.le)
  let x := t.min' h
  have hx : x ∈ t := t.min'_mem h
  have hstep : ∀ y ∈ t, ∀ z ∈ t, y < z →
      orbitDistanceSum f n x y + ε ≤ orbitDistanceSum f n x z := by
    intro y hy z hz hyz
    have hxy : x ≤ y := t.min'_le y hy
    have hsub := Icc_subset_Icc (hs (ht.1 hx)).1 (hs (ht.1 hz)).2
    rw [← orbitDistanceSum_add (show y ∈ Icc x z from ⟨hxy, hyz.le⟩)
      (fun j hj ↦ (hc j hj).mono hsub) (hi x hx z hz (hxy.trans hyz.le))]
    exact add_le_add_right (ht.le_orbitDistanceSum hy hz hyz.ne) _
  obtain ⟨z, hz, hsum⟩ := last_increment t (orbitDistanceSum f n x)
    (fun _ _ ↦ orbitDistanceSum_nonneg _ _ _ _) hstep h
  rw [← sub_le_iff_le_add', le_div_iff₀ he]
  linarith [orbitDistanceSum_le hf hs (ht.1 hx) (ht.1 hz) n]

/-- Sum the one-piece estimate over a finite cover. Counting points at
common endpoints twice is harmless for this upper bound. -/
theorem Separated.card_le_cover {ι : Type*} (ht : Separated f s n ε t) (he : 0 < ε)
    (hab : a ≤ b) (hs : s ⊆ Icc a b) (hf : MapsTo f s s)
    (hc : ∀ j < n, ContinuousOn (f^[j]) (Icc a b))
    (u : Finset ι) (J : ι → Set ℝ) (hcov : ∀ x ∈ s, ∃ i ∈ u, x ∈ J i)
    (hi : ∀ i ∈ u, ∀ x ∈ J i, ∀ y ∈ J i, x ≤ y → InjOn (f^[n]) (Icc x y)) :
    (t.card : ℝ) ≤ u.card * (1 + n * (b - a) / ε) := by
  classical
  let T := fun i ↦ t.filter (· ∈ J i)
  have hsub : t ⊆ u.biUnion T := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := hcov x (ht.1 hx)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ i ∈ u, ((T i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i ∈ u, (1 + n * (b - a) / ε) := by
      refine Finset.sum_le_sum fun i hu ↦ ?_
      have hTi : (T i : Set ℝ) ⊆ t := fun _ h ↦ (Finset.mem_filter.mp h).1
      have hs' : Separated f s n ε (T i) := ⟨hTi.trans ht.1, ht.2.mono hTi⟩
      exact hs'.card_le_one_piece he hab hs hf hc fun x hx y hy ↦
        hi i hu x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Proposition 2.2, the finite upper estimate. -/
theorem LapCuts.separatedCount_le (p : LapCuts f a b)
    (hf : MapsTo f (Icc a b) (Icc a b)) (n : ℕ) (he : 0 < ε) :
    (separatedCount f (Icc a b) n ε : ℝ) ≤
      lapCount f (Icc a b) n * (1 + n * (b - a) / ε) := by
  obtain ⟨t, ht, hcard⟩ := exists_max_separated isCompact_Icc hf n he
  let r := p.iterate hf n
  have hcount : lapCount f (Icc a b) n = r.starts.card := by
    rw [p.lapCount_eq hf, r.card_starts]
  rw [← hcard, hcount]
  apply ht.card_le_cover he p.nondegenerate.le Subset.rfl hf
    (fun j _ ↦ p.continuous.iterate hf j) r.starts r.gap (fun _ ↦ r.exists_gap)
  intro i hi x hx y hy _
  exact (r.injOn_gap hi).mono (Icc_subset_Icc hx.1 hy.2)

end RealPowers
