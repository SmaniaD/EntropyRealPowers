import EntropyRealPowers.Rising
import EntropyRealPowers.LogExpansion

/-!
# The weights at successive minima

We prove Proposition 7.1 from the estimate at the smallest intermediate
point and the sign on rising segments. We first keep only the terms
whose left neighbor is time zero. They correspond precisely to strict
record minima. At the last minimum the H identity cancels the last
inverse derivative. The other records are exactly the records of a
shorter initial segment with a different reference value.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The estimate of Proposition 6.2. Here `b` can be any positive
lower bound on the intermediate points that is strictly above the
endpoint. We will use the minimum for the entire segment and its same
value as a lower bound on the terminal segment. -/
def MinimumScale (ℓ c : ℝ) : Prop :=
  ∀ {x b : ℝ} {m : ℕ}, 0 < m → 0 ≤ x → 0 < b → (T ℓ c)^[m] x < b →
    (∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x ∧ b ≤ (T ℓ c)^[i] x) →
    1 - ((T ℓ c)^[m] x / b) ^ (alpha ℓ / 2) ≤ H (T ℓ c) x m

/-- The inverse derivative in logarithmic coordinates, extended by zero
when a return lands at zero. This is the quantity called `qᵢ` in §7. -/
def returnRatio (f : ℝ → ℝ) (x : ℝ) (d i : ℕ) : ℝ :=
  Py f (f^[i] x) (rightTime f x d i) / f^[i] x

/-- One term of the sum in Proposition 7.1, with exponent `p` and
reference value `r`. Both `leftH` and `returnRatio` use the original
orbit from `x`. -/
def weightTerm (f : ℝ → ℝ) (x : ℝ) (d : ℕ) (p r : ℝ) (i : ℕ) : ℝ :=
  (r / f^[i] x) ^ p * (1 - returnRatio f x d i) * leftH f x i

variable {f : ℝ → ℝ} {ℓ c x p b r : ℝ} {d m i : ℕ}

/-- The return from an intermediate point is a first return in the
same invariant interval. -/
theorem FirstReturn.ratio_lt_one (h : FirstReturn (T ℓ c) x d) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (hx : x ∈ Ioc 0 (M ℓ c))
    (hi : 0 < i) (hid : i < d) : |returnRatio (T ℓ c) x d i| < 1 := by
  have hz : (T ℓ c)^[i] x ∈ Ioc 0 (M ℓ c) :=
    ⟨hx.1.trans (h.above _ hi hid), (hc.orbit hℓ ⟨hx.1.le, hx.2⟩ i).2⟩
  rw [returnRatio, abs_div, abs_of_pos hz.1, div_lt_one hz.1]
  exact firstReturn_expansion hℓ hc hr hz (h.from_intermediate hi hid)

theorem FirstReturn.weightTerm_pos (h : FirstReturn (T ℓ c) x d) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (hx : x ∈ Ioc 0 (M ℓ c))
    (hsgn : SignOn (T ℓ c)) (hr₀ : 0 < r) (p : ℝ) (hi : 0 < i) (hid : i < d) :
    0 < weightTerm (T ℓ c) x d p r i := by
  have hq := (abs_lt.mp (h.ratio_lt_one hℓ hc hr hx hi hid)).2
  have hz := hx.1.trans (h.above _ hi hid)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hr₀ hz) _) (sub_pos.mpr hq))
    (h.leftH_pos (T_differentiable hℓ c) hx.1.le hsgn hi hid)

namespace Weight

/-- The minimum is attained at a unique time. A repetition before the
return is impossible, even for a return ending at the initial point. -/
theorem exists_minimum (h : FirstReturn f x d) (hm : 1 < m) (hmd : m ≤ d) :
    ∃ i, 0 < i ∧ i < m ∧ ∀ j, 0 < j → j < m → j ≠ i → f^[i] x < f^[j] x := by
  obtain ⟨i, hi, hmin⟩ := (Finset.Ioo 0 m).exists_min_image (track f x)
    ⟨1, Finset.mem_Ioo.mpr ⟨Nat.one_pos, hm⟩⟩
  obtain ⟨hi₀, him⟩ := Finset.mem_Ioo.mp hi
  refine ⟨i, hi₀, him, fun j hj hjm hne ↦ ?_⟩
  have hle : f^[i] x ≤ f^[j] x := hmin j (Finset.mem_Ioo.mpr ⟨hj, hjm⟩)
  apply hle.lt_of_ne
  rcases hne.lt_or_gt with hji | hij
  · exact (h.ne_of_lt hji (him.trans_le hmd)).symm
  · exact h.ne_of_lt hij (hjm.trans_le hmd)

/-- At the minimum, the left segment starts at time zero. -/
theorem leftH_minimum (h : FirstReturn f x d) (hi : 0 < i) (him : i < m)
    (hmd : m ≤ d) (hmin : ∀ j, 0 < j → j < m → j ≠ i → f^[i] x < f^[j] x) :
    leftH f x i = H f x i := by
  obtain ⟨hl, hlt⟩ := leftIndex_spec (z := track f x) hi (h.above i hi (him.trans_le hmd))
  have hz : leftIndex (track f x) i = 0 := by
    by_contra! hn
    exact (hmin _ (Nat.pos_of_ne_zero hn) (hl.trans him) hl.ne).not_ge hlt.le
  simp [leftH, hz]

/-- At the same minimum, the right segment ends at time `m`. -/
theorem rightTime_minimum (h : FirstReturn f x d) (hi : 0 < i) (him : i < m)
    (hmd : m ≤ d) (hmin : ∀ j, 0 < j → j < m → j ≠ i → f^[i] x < f^[j] x)
    (hend : f^[m] x ≤ f^[i] x) :
    rightTime f x d i = m-i := by
  have hret : FirstReturn f (f^[i] x) (m-i) := by
    refine ⟨Nat.sub_pos_of_lt him, ?_, ?_⟩
    · rwa [← iterate_add_apply, Nat.sub_add_cancel him.le]
    · intro j hj hjm
      rw [← iterate_add_apply]
      exact hmin _ (by omega) (by omega) (by omega)
  exact (h.from_intermediate hi (him.trans_le hmd)).unique hret

/-- Changing the reference value rescales every earlier term by the
same factor. The neighboring indices have not changed. -/
theorem change_reference (f : ℝ → ℝ) (x : ℝ) (d i : ℕ) (p : ℝ)
    (hr : 0 < r) (hb : 0 < b) (hz : ∀ j, 0 < j → j < i → 0 < f^[j] x) :
    (∑ j ∈ Finset.Ioo 0 i, weightTerm f x d p r j) =
      (r / b) ^ p * ∑ j ∈ Finset.Ioo 0 i, weightTerm f x d p b j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hz' := hz j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2
  have heq : r / f^[j] x = (r / b) * (b / f^[j] x) := by field_simp
  rw [weightTerm, weightTerm, heq,
    Real.mul_rpow (div_pos hr hb).le (div_pos hb hz').le]
  ring

/-- The estimate at the actual endpoint also gives one at any larger
reference value below `b`. Keeping the comparison through `r/b` avoids
a separate power calculation when the endpoint is zero. -/
theorem scaled_bound (hℓ : 1 < ℓ) (hscale : MinimumScale ℓ c) (hp : p ≤ alpha ℓ / 2)
    (hm : 0 < m) (hx : 0 ≤ x) (hr : 0 < r) (hb : r < b)
    (hy : (T ℓ c)^[m] x ≤ r)
    (hi : ∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x ∧ b ≤ (T ℓ c)^[i] x) :
    1 - (r/b)^p ≤ H (T ℓ c) x m := by
  have hb₀ := hr.trans hb
  refine le_trans (sub_le_sub_left ?_ 1) (hscale hm hx hb₀ (hy.trans_lt hb) hi)
  exact (Real.rpow_le_rpow
    (div_nonneg (T_iterate_nonneg ℓ c x hm) hb₀.le)
    (div_le_div_of_nonneg_right hy hb₀.le) (half_pos (alpha_pos hℓ)).le).trans
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hr hb₀) (div_le_one_of_le₀ hb.le hb₀.le) hp)

/-- The cancellation at the minimum. Here `A`, `B`, and `C` are the
values of H for the whole segment, its suffix, and its prefix. The
sum at earlier indices with reference value `b` is `S`. -/
theorem combine {A B C S w q : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hA : 1-w ≤ A) (hB : 1-w ≤ B) (hsplit : A = B + q*C) (hprev : 1 ≤ C+S) :
    1 ≤ A + (w * (1-q) * C + w * S) := by
  calc
    1 = (1-w)*(1-w) + w*(1-w) + w*1 := by ring
    _ ≤ (1-w)*A + w*B + w*(C+S) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hw'))
        (mul_le_mul_of_nonneg_left hB hw)) (mul_le_mul_of_nonneg_left hprev hw)
    _ = _ := by rw [hsplit]; ring

/-- The successive strict minima among the intermediate points.
At time i this means that the last strictly lower point is time zero. -/
def records (f : ℝ → ℝ) (x : ℝ) (m : ℕ) :=
  (Finset.Ioo 0 m).filter fun i ↦ leftIndex (track f x) i = 0

theorem records_subset (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : records f x m ⊆ Finset.Ioo 0 m :=
  Finset.filter_subset _ _

theorem mem_records_iff (h : FirstReturn f x d) (hmd : m ≤ d) :
    i ∈ records f x m ↔ 0 < i ∧ i < m ∧ ∀ j, 0 < j → j < i → f^[i] x < f^[j] x := by
  rw [records, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hi,him⟩,hl⟩
    refine ⟨hi,him,fun j hj hji ↦ ?_⟩
    have hlt : leftIndex (track f x) i < j := by rwa [hl]
    exact (leftIndex_between hlt hji.le).lt_of_ne (h.ne_of_lt hji (him.trans_le hmd)).symm
  · rintro ⟨hi,him,hmin⟩
    refine ⟨⟨hi,him⟩,?_⟩
    obtain ⟨hl, hlt⟩ := leftIndex_spec (z := track f x) hi (h.above i hi (him.trans_le hmd))
    by_contra! hn
    exact (hmin _ (Nat.pos_of_ne_zero hn) hl).not_ge hlt.le

/-- Cutting after the smallest intermediate point keeps exactly the
earlier records and that last minimum. -/
theorem records_at_minimum (h : FirstReturn f x d) (hi : 0 < i) (him : i < m)
    (hmd : m ≤ d) (hmin : ∀ j, 0 < j → j < m → j ≠ i → f^[i] x < f^[j] x) :
    records f x m = insert i (records f x i) := by
  ext j
  rw [Finset.mem_insert, mem_records_iff h hmd, mem_records_iff h (him.le.trans hmd)]
  constructor
  · rintro ⟨hj,hjm,hprev⟩
    rcases lt_trichotomy j i with hji | he | hij
    · exact Or.inr ⟨hj,hji,hprev⟩
    · exact Or.inl he
    · exact False.elim ((hprev i hi hij).not_ge (hmin j hj hjm hij.ne').le)
  · rintro (rfl | ⟨hj,hji,hprev⟩)
    · exact ⟨hi,him,fun j hj hji ↦ hmin j hj (hji.trans him) hji.ne⟩
    · exact ⟨hj,hji.trans him,hprev⟩

/-- The contribution of a segment landing at zero has logarithmic
inverse derivative zero by the extension convention. -/
theorem ratio_zero (hz : f^[rightIndex (track f x) d i] x = 0)
    (hid : i < d) : returnRatio f x d i = 0 := by
  have hle := (rightIndex_spec (track f x) hid).1.le
  have he : f^[rightTime f x d i] (f^[i] x) = 0 := by
    rw [rightTime, ← iterate_add_apply, Nat.sub_add_cancel hle]
    exact hz
  rw [returnRatio, Py_zero_of_hit he, zero_div]

/-- If H is smaller than one, the terminal point cannot be too
far below the intermediate minimum b in relative terms. -/
theorem endpoint_ratio (hℓ : 1 < ℓ) (hscale : MinimumScale ℓ c) (hm : 0 < m)
    (hx : 0 ≤ x) (hb : 0 < b) (hy : (T ℓ c)^[m] x < b)
    (hi : ∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x ∧ b ≤ (T ℓ c)^[i] x)
    (hH : H (T ℓ c) x m < 1) :
    (1-H (T ℓ c) x m)^(2/alpha ℓ) ≤ (T ℓ c)^[m] x / b := by
  have hα := alpha_pos hℓ
  have h : 1-H (T ℓ c) x m ≤ ((T ℓ c)^[m] x / b)^(alpha ℓ/2) :=
    sub_le_comm.mp (hscale hm hx hb hy hi)
  refine (Real.rpow_le_rpow (sub_nonneg.mpr hH.le) h
    (show 0 ≤ 2/alpha ℓ by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (div_nonneg (T_iterate_nonneg ℓ c x hm) hb.le),
    show alpha ℓ / 2 * (2/alpha ℓ) = 1 by field_simp, Real.rpow_one]

/-- Changing the reference value rescales every earlier term by the
same factor. The neighboring indices have not changed. -/
theorem change_records (f : ℝ → ℝ) (x : ℝ) (d i : ℕ) (p : ℝ)
    (hr : 0 < r) (hb : 0 < b) (hz : ∀ j, 0 < j → j < i → 0 < f^[j] x) :
    (∑ j ∈ records f x i, weightTerm f x d p r j) =
      (r / b) ^ p * ∑ j ∈ records f x i, weightTerm f x d p b j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij := records_subset f x i hj
  have hz' := hz j (Finset.mem_Ioo.mp hij).1 (Finset.mem_Ioo.mp hij).2
  have heq : r / f^[j] x = (r / b) * (b / f^[j] x) := by field_simp
  rw [weightTerm, weightTerm, heq,
    Real.mul_rpow (div_pos hr hb).le (div_pos hb hz').le]
  ring

/-- We vary both the length and the reference value. Since the
neighboring indices are always computed in the original orbit, the
induction needs no comparison of two different lists of minima. -/
theorem record_bound (hℓ : 1 < ℓ) (hscale : MinimumScale ℓ c)
    (hp : 0 < p) (hp' : p ≤ alpha ℓ / 2) (hx : x ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) x d) (hm : 0 < m) (hmd : m ≤ d) (hr₀ : 0 < r)
    (hend : (T ℓ c)^[m] x ≤ r) (hhigh : ∀ j, 0 < j → j < m → r < (T ℓ c)^[j] x) :
    1 ≤ H (T ℓ c) x m + ∑ j ∈ records (T ℓ c) x m, weightTerm (T ℓ c) x d p r j := by
  induction m using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    rcases (show 1 ≤ m from hm).eq_or_lt with heq | hm'
    · subst m
      simp [records, show Finset.Ioo 0 (1 : ℕ) = ∅ by decide]
    obtain ⟨i, hi, him, hmin⟩ := exists_minimum h hm' hmd
    let b := (T ℓ c)^[i] x
    have hrb : r < b := hhigh i hi him
    have hb := hr₀.trans hrb
    have hid := him.trans_le hmd
    have hleft := leftH_minimum h hi him hmd hmin
    have hright := rightTime_minimum h hi him hmd hmin (hend.trans hrb.le)
    -- The estimate applies to both the original segment and its suffix.
    have hA : 1 - (r/b)^p ≤ H (T ℓ c) x m := by
      refine scaled_bound hℓ hscale hp' hm hx.1.le hr₀ hrb hend fun j hj hjm ↦
        ⟨h.above j hj (hjm.trans_le hmd), ?_⟩
      rcases eq_or_ne j i with rfl | hne
      · exact le_rfl
      exact (hmin _ hj hjm hne).le
    have hB : 1 - (r/b)^p ≤ H (T ℓ c) b (m-i) := by
      have he : (T ℓ c)^[m-i] b = (T ℓ c)^[m] x := by
        rw [show b = (T ℓ c)^[i] x from rfl, ← iterate_add_apply, Nat.sub_add_cancel him.le]
      refine scaled_bound hℓ hscale hp' (Nat.sub_pos_of_lt him) hb.le hr₀ hrb
        (he.trans_le hend) ?_
      intro j hj hjm
      rw [show b = (T ℓ c)^[i] x from rfl, ← iterate_add_apply]
      have hlt := hmin (j+i) (by omega) (by omega) (by omega)
      exact ⟨hlt, hlt.le⟩
    have hprev := ih i him hi hid.le hb le_rfl fun j hj hji ↦
      hmin j hj (hji.trans him) hji.ne
    have hsplit : H (T ℓ c) x m = H (T ℓ c) b (m-i) +
        returnRatio (T ℓ c) x d i * H (T ℓ c) x i := by
      rw [returnRatio, hright]
      simpa only [Nat.add_sub_of_le him.le] using
        H_add (T_differentiable hℓ c) (x := x) (n := i) hb.ne' (Nat.sub_pos_of_lt him)
    -- The sum before the last minimum has precisely the records
    -- of the shorter segment. Only their reference value changes.
    have hn : i ∉ records (T ℓ c) x i :=
      fun hmem ↦ lt_irrefl i (Finset.mem_Ioo.mp (records_subset _ _ _ hmem)).2
    rw [records_at_minimum h hi him hmd hmin, Finset.sum_insert hn,
      change_records _ _ _ _ _ hr₀ hb (fun j hj hji ↦
        hx.1.trans (h.above _ hj (hji.trans hid)))]
    rw [weightTerm, hleft]
    exact combine (Real.rpow_nonneg (div_pos hr₀ hb).le _)
      (Real.rpow_le_one (div_pos hr₀ hb).le (div_le_one_of_le₀ hrb.le hb.le) hp.le)
      hA hB hsplit hprev

/-- Restore the remaining terms. This is the only place where
the sign theorem for the rising segments is needed. -/
theorem initial_segment (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (hp : 0 < p) (hp' : p ≤ alpha ℓ / 2) (hx : x ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) x d) (hm : 0 < m) (hmd : m ≤ d) (hr₀ : 0 < r)
    (hend : (T ℓ c)^[m] x ≤ r) (hhigh : ∀ j, 0 < j → j < m → r < (T ℓ c)^[j] x) :
    1 ≤ H (T ℓ c) x m + ∑ j ∈ Finset.Ioo 0 m, weightTerm (T ℓ c) x d p r j := by
  refine (record_bound hℓ hscale hp hp' hx h hm hmd hr₀ hend hhigh).trans
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (records_subset _ _ _) ?_))
  intro j hj _
  obtain ⟨hj₀, hjm⟩ := Finset.mem_Ioo.mp hj
  exact (h.weightTerm_pos hℓ hc hr hx hsgn hr₀ p hj₀ (hjm.trans_le hmd)).le

end Weight

/-- Proposition 7.1, with any positive exponent at most `α/2`. The
proof also allows equality at the final return. -/
theorem successive_minima (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (hp : 0 < p) (hp' : p ≤ alpha ℓ / 2) (hx : x ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) x d) :
    1 ≤ H (T ℓ c) x d + ∑ i ∈ Finset.Ioo 0 d, weightTerm (T ℓ c) x d p x i :=
  Weight.initial_segment hℓ hc hr hsgn hscale hp hp' hx h h.time_pos le_rfl hx.1 h.last h.above

end RealPowers
