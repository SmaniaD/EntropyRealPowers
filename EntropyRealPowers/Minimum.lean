import EntropyRealPowers.Orbit

/-!
# Rectangles determined by the last minimum

This file proves the finite partition behind Proposition 5.4. The orbit is
an arbitrary sequence `z` for this purpose. To each pair `1 ≤ h ≤ j < n`
we associate the last place where the minimum between `h` and `j` occurs.
The earlier entries can be equal to the minimum. A later entry must be
strictly larger. This explains the two different comparisons below.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- Last index strictly below the value at `i`. We use it only when
there is such a point, for example when `z 0 < z i`. -/
def leftIndex (z : ℕ → ℝ) (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j ↦ z j < z i).sup id

/-- First index at or below the value at `i`, with the search stopped
at `n`. The endpoint `n` is always included in the candidates. -/
def rightIndex (z : ℕ → ℝ) (n i : ℕ) : ℕ :=
  (insert n ((Finset.Ioo i n).filter fun j ↦ z j ≤ z i)).min'
    ⟨n, Finset.mem_insert_self _ _⟩

variable {z : ℕ → ℝ} {i j n k h : ℕ}

theorem le_leftIndex (hji : j < i) (hj : z j < z i) : j ≤ leftIndex z i :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hj⟩)

theorem leftIndex_spec (hi : 0 < i) (h₀ : z 0 < z i) :
    leftIndex z i < i ∧ z (leftIndex z i) < z i := by
  let S := (Finset.range i).filter fun j ↦ z j < z i
  have hs : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h₀⟩⟩
  have hm : leftIndex z i ∈ S := by
    simpa only [Set.image_id, Finset.mem_coe] using!
      (Finset.sup_mem_of_nonempty (f := id) hs)
  simpa only [S, Finset.mem_filter, Finset.mem_range] using hm

theorem leftIndex_between (hl : leftIndex z i < j) (hj : j ≤ i) : z i ≤ z j := by
  by_contra! hlt
  exact hl.not_ge (le_leftIndex (hj.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)) hlt)

theorem rightIndex_le (hij : i < j) (hj : j ≤ n) (hz : z j ≤ z i) :
    rightIndex z n i ≤ j := by
  apply Finset.min'_le
  rcases hj.eq_or_lt with rfl | hlt
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hij,hlt⟩,hz⟩)

theorem rightIndex_le_end (z : ℕ → ℝ) (n i : ℕ) : rightIndex z n i ≤ n :=
  Finset.min'_le _ n (Finset.mem_insert_self _ _)

theorem rightIndex_spec (z : ℕ → ℝ) (hi : i < n) :
    i < rightIndex z n i ∧ (rightIndex z n i = n ∨ z (rightIndex z n i) ≤ z i) := by
  have hm : rightIndex z n i ∈ insert n ((Finset.Ioo i n).filter fun j ↦ z j ≤ z i) :=
    Finset.min'_mem _ _
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo] at hm
  rcases hm with he | ⟨⟨hlt,_⟩,hz⟩
  · exact ⟨he.symm ▸ hi, Or.inl he⟩
  · exact ⟨hlt, Or.inr hz⟩

theorem rightIndex_between (hij : i < j) (hj : j < rightIndex z n i) : z i < z j := by
  by_contra! hz
  have hle := hj.le.trans (rightIndex_le_end z n i)
  exact hj.not_ge (rightIndex_le hij hle hz)

/-- A first return from a higher point stops exactly at the right index. -/
theorem FirstReturn.from_intermediate {f : ℝ → ℝ} {s : ℝ}
    (hr : FirstReturn f s n) (hi : 0 < i) (hin : i < n) :
    FirstReturn f (f^[i] s) (rightIndex (fun j ↦ f^[j] s) n i - i) := by
  let z := fun j ↦ f^[j] s
  obtain ⟨hlt, hp⟩ := rightIndex_spec z hin
  refine ⟨Nat.sub_pos_of_lt hlt, ?_, ?_⟩
  · change f^[rightIndex z n i - i] (f^[i] s) ≤ z i
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    rcases hp with he | hz
    · rw [he]
      exact hr.last.trans (hr.above i hi hin).le
    · exact hz
  · intro k hk hki
    rw [← iterate_add_apply]
    change k < rightIndex z n i - i at hki
    exact rightIndex_between (i := i) (j := k + i) (z := z) (n := n) (by omega) (by omega)

/-- Existence of a last minimum in any nonempty finite interval. Taking
the maximum of all minimizing indices handles repeated values. -/
theorem last_minimum (z : ℕ → ℝ) (hhj : h ≤ j) :
    ∃ i ∈ Finset.Icc h j, (∀ k ∈ Finset.Icc h j, z i ≤ z k) ∧
      ∀ k, i < k → k ≤ j → z i < z k := by
  let S := Finset.Icc h j
  obtain ⟨p, hp, he⟩ := S.exists_min_image z ⟨h, Finset.mem_Icc.mpr ⟨le_rfl,hhj⟩⟩
  let A := S.filter (fun k ↦ z k = z p)
  have ha : A.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hi, hmi⟩ := Finset.mem_filter.mp (A.max'_mem ha)
  refine ⟨A.max' ha, hi, fun k hk ↦ hmi.le.trans (he k hk), ?_⟩
  intro k hik hkj
  have hk : k ∈ S := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1.trans hik.le, hkj⟩
  rw [hmi]
  exact (he k hk).lt_of_ne (fun heq ↦ hik.not_ge
    (A.le_max' k (Finset.mem_filter.mpr ⟨hk, heq.symm⟩)))

/-- The pair `(h,j)` lies in the rectangle of its last minimum. -/
theorem pair_in_rectangle (hz : ∀ i, 0 < i → i < n → z 0 < z i)
    (hh : 0 < h) (hhj : h ≤ j) (hj : j < n) :
    ∃ i ∈ Finset.Ioo 0 n, h ∈ Finset.Ioc (leftIndex z i) i ∧
      j ∈ Finset.Ico i (rightIndex z n i) := by
  obtain ⟨i, hi, hmin, hstrict⟩ := last_minimum z hhj
  obtain ⟨hhi,hij⟩ := Finset.mem_Icc.mp hi
  have hi₀ := hh.trans_le hhi
  have hin := hij.trans_lt hj
  refine ⟨i, Finset.mem_Ioo.mpr ⟨hi₀, hin⟩, Finset.mem_Ioc.mpr ⟨?_,hhi⟩,
    Finset.mem_Ico.mpr ⟨hij, ?_⟩⟩
  · by_contra! hle
    obtain ⟨hl, hlow⟩ := leftIndex_spec hi₀ (hz i hi₀ hin)
    exact hlow.not_ge (hmin _ (Finset.mem_Icc.mpr ⟨hle, hl.le.trans hij⟩))
  · by_contra! hle
    obtain ⟨hp, he | he⟩ := rightIndex_spec z hin
    · exact hj.not_ge (he ▸ hle)
    · exact (hstrict _ hp hle).not_ge he

/-- Two rectangles containing a common pair have the same index. -/
theorem rectangle_unique (hi : leftIndex z i < h) (hhi : h ≤ i)
    (hij : i ≤ j) (hji : j < rightIndex z n i)
    (hk : leftIndex z k < h) (hhk : h ≤ k)
    (hkj : k ≤ j) (hjk : j < rightIndex z n k) : i = k := by
  rcases lt_trichotomy i k with hlt | he | hgt
  · exact ((rightIndex_between hlt (hkj.trans_lt hji)).not_ge
      (leftIndex_between (hk.trans_le hhi) hlt.le)).elim
  · exact he
  · exact ((rightIndex_between hgt (hij.trans_lt hjk)).not_ge
      (leftIndex_between (hi.trans_le hhk) hgt.le)).elim

/-- Partition a triangular sum into rectangles. The change of variables
forgets the minimizing index. The preceding two lemmas give surjectivity
and injectivity of this map. -/
theorem sum_by_last_minimum (hz : ∀ i, 0 < i → i < n → z 0 < z i) (F : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ h ∈ Finset.Ioc 0 j, F h j) =
    ∑ i ∈ Finset.Ioo 0 n, ∑ h ∈ Finset.Ioc (leftIndex z i) i,
      ∑ j ∈ Finset.Ico i (rightIndex z n i), F h j := by
  symm
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun a _ ↦ ⟨a.2.2, a.2.1⟩)
  · rintro ⟨i,h,j⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_product, Finset.mem_Ioc,
      Finset.mem_Ico, Finset.mem_range] at ha ⊢
    have := rightIndex_le_end z n i
    omega
  · rintro ⟨i,h,j⟩ hi ⟨k,h',j'⟩ hk he
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico] at hi hk
    obtain ⟨_,⟨a,b⟩,⟨c,d⟩⟩ := hi
    obtain ⟨_,⟨e,f⟩,⟨g,l⟩⟩ := hk
    rw [rectangle_unique a b c d e f g l]
  · rintro ⟨j,h⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioc] at ha
    obtain ⟨i,hi,hh,hj⟩ := pair_in_rectangle hz ha.2.1 ha.2.2 ha.1
    exact ⟨⟨i,h,j⟩, Finset.mem_sigma.mpr ⟨hi,Finset.mem_product.mpr ⟨hh,hj⟩⟩, rfl⟩
  · exact fun _ _ ↦ rfl

end RealPowers
