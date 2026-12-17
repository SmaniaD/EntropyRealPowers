import EntropyRealPowers.LapVisits

/-!
# The lap numbers for parameters at least minus one

For a negative parameter in this range, the two preimages of zero
are opposite. The negative one is at most the critical value. Thus
only the positive one has nonzero preimages. We keep this inequality
in the induction and obtain exactly two first visits at every positive
time. For a nonnegative parameter there are none.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x y : ℝ} {n : ℕ}

theorem firstHit_succ_iff {f : ℝ → ℝ} :
    FirstHit f x (n+1) ↔ x ≠ 0 ∧ FirstHit f (f x) n := by
  constructor
  · intro h
    refine ⟨h.avoids 0 (Nat.succ_pos _), ?_, ?_⟩
    · rw [← iterate_succ_apply]
      exact h.hit
    · intro i hi
      rw [← iterate_succ_apply]
      exact h.avoids _ (Nat.succ_lt_succ hi)
  · rintro ⟨hx, h⟩
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply]
      exact h.hit
    · rintro (_ | i) hi
      · exact hx
      · rw [iterate_succ_apply]
        exact h.avoids _ (Nat.lt_of_succ_lt_succ hi)

theorem critical_value_lt_of_ne_zero (ℓ c : ℝ) (hx : x ≠ 0) : c < family ℓ c x :=
  lt_add_of_pos_left _ (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)

/-- The negative preimage of a nonnegative point cannot be the image
of a nonzero point. This includes the boundary case `c = -1`. -/
theorem preimage_pair_of_nonneg (hℓ : 1 < ℓ) (hc : -1 ≤ c) (hc' : c < 0)
    (hy : 0 ≤ y) :
    ∃ z : ℝ, 0 < z ∧ -z ≤ c ∧ ∀ x : ℝ, family ℓ c x = y ↔ x = z ∨ x = -z := by
  let z := (y - c) ^ alpha ℓ
  have hp := sub_pos.mpr (hc'.trans_le hy)
  have hz : 0 < z := Real.rpow_pos_of_pos hp _
  have he : z ^ ℓ = y - c := root_pow hℓ hp.le
  have hneg : -c ≤ z := by
    rw [← Real.rpow_le_rpow_iff (neg_nonneg.mpr hc'.le) hz.le (order_pos hℓ), he]
    have h := Real.rpow_le_self_of_le_one (neg_nonneg.mpr hc'.le)
      (show -c ≤ 1 by linarith) hℓ.le
    linarith
  refine ⟨z, hz, by linarith, fun x ↦ ?_⟩
  rw [family, ← eq_sub_iff_add_eq, ← he,
    Real.rpow_left_inj (abs_nonneg _) hz.le (order_pos hℓ).ne', abs_eq hz.le]

/-- At any positive time there are exactly two choices. The proof
also identifies why the negative one can occur only as the initial
point of a first visit. -/
theorem firstHit_pair (hℓ : 1 < ℓ) (hc : -1 ≤ c) (hc' : c < 0) (n : ℕ) :
    ∃ z : ℝ, 0 < z ∧ -z ≤ c ∧
      ∀ x, FirstHit (family ℓ c) x (n+1) ↔ x = z ∨ x = -z := by
  induction n with
  | zero =>
    obtain ⟨z, hz, hn, he⟩ := preimage_pair_of_nonneg hℓ hc hc' (le_refl 0)
    refine ⟨z, hz, hn, fun x ↦ ?_⟩
    rw [firstHit_succ_iff]
    constructor
    · exact fun h ↦ (he x).mp h.2.hit
    · intro hx
      refine ⟨?_, (he x).mpr hx, by simp⟩
      rintro rfl
      rcases hx with h | h
      · exact hz.ne h
      · exact (neg_neg_of_pos hz).ne' h
  | succ n ih =>
    obtain ⟨y, hy, hyn, hi⟩ := ih
    obtain ⟨z, hz, hn, he⟩ := preimage_pair_of_nonneg hℓ hc hc' hy.le
    refine ⟨z, hz, hn, fun x ↦ ?_⟩
    rw [firstHit_succ_iff, hi, ← he]
    constructor
    · intro h
      exact h.2.resolve_right fun hneg ↦
        (critical_value_lt_of_ne_zero ℓ c h.1).not_ge (hneg.le.trans hyn)
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro rfl
      rw [family_zero hℓ] at h
      exact (hc'.trans hy).ne h

theorem firstVisitCount_eq_two (hℓ : 1 < ℓ) (hc : -1 ≤ c) (hc' : c < 0)
    (n : ℕ) : firstVisitCount ℓ c (n+1) = 2 := by
  have h₀ : 0 ∈ K ℓ c := (zero_mem_K_iff hℓ c).mpr
    ⟨(neg_le_neg (aStar_gt_one hℓ).le).trans hc, (hc'.trans (cPlus_pos hℓ)).le⟩
  obtain ⟨z, hz, _, he⟩ := firstHit_pair hℓ hc hc' n
  have hset : firstVisits ℓ c (K ℓ c) (n+1) = {z, -z} := by
    ext x
    rw [firstVisits, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← he]
    exact ⟨And.right, fun h ↦ ⟨h.mem_K h₀, h⟩⟩
  rw [firstVisitCount, hset, ncard_pair ((neg_neg_of_pos hz).trans hz).ne']

theorem firstVisitCount_eq_zero_of_nonneg (ℓ : ℝ) (hc : 0 ≤ c)
    (n : ℕ) : firstVisitCount ℓ c (n+1) = 0 := by
  have hset : firstVisits ℓ c (K ℓ c) (n+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hp := hc.trans_lt (critical_value_lt_of_ne_zero ℓ c (hx.2.avoids n (Nat.lt_succ_self _)))
    rw [← iterate_succ_apply' (family ℓ c), hx.2.hit] at hp
    exact hp.false
  rw [firstVisitCount, hset, ncard_empty]

theorem lapCount_K_succ (hℓ : 1 < ℓ) (hz : 0 ∈ K ℓ c) (n : ℕ) :
    lapCount (family ℓ c) (K ℓ c) (n+1) =
      lapCount (family ℓ c) (K ℓ c) n + firstVisitCount ℓ c n := by
  rw [lapCount_K_eq hℓ hz, lapCount_K_eq hℓ hz, Finset.sum_range_succ, add_assoc]

theorem lapCount_K_one (hℓ : 1 < ℓ) (hz : 0 ∈ K ℓ c) :
    lapCount (family ℓ c) (K ℓ c) 1 = 2 := by
  simp [lapCount_K_eq hℓ hz, firstVisitCount_zero hz]

/-- On the negative part of the zero-entropy range `L_n = 2n` for
every positive `n`. -/
theorem lapCount_eq_two_mul (hℓ : 1 < ℓ) (hc : -1 ≤ c) (hc' : c < 0)
    (hn : 0 < n) : lapCount (family ℓ c) (K ℓ c) n = 2 * n := by
  have hz : 0 ∈ K ℓ c := (zero_mem_K_iff hℓ c).mpr
    ⟨(neg_le_neg (aStar_gt_one hℓ).le).trans hc, (hc'.trans (cPlus_pos hℓ)).le⟩
  cases n with
  | zero => exact hn.false.elim
  | succ n =>
    clear hn
    induction n with
    | zero => simpa using lapCount_K_one hℓ hz
    | succ n ih =>
      rw [lapCount_K_succ hℓ hz, ih, firstVisitCount_eq_two hℓ hc hc']
      omega

/-- Once the critical value is nonnegative, only the cut at zero
remains. -/
theorem lapCount_eq_two_of_nonneg (hℓ : 1 < ℓ) (hc : 0 ≤ c)
    (hc' : c ≤ cPlus ℓ) (hn : 0 < n) :
    lapCount (family ℓ c) (K ℓ c) n = 2 := by
  have hz := (zero_mem_K_iff hℓ c).mpr
    ⟨(neg_nonpos.mpr (aStar_pos hℓ).le).trans hc, hc'⟩
  cases n with
  | zero => exact hn.false.elim
  | succ n =>
    clear hn
    induction n with
    | zero => exact lapCount_K_one hℓ hz
    | succ n ih =>
      rw [lapCount_K_succ hℓ hz, ih, firstVisitCount_eq_zero_of_nonneg ℓ hc, add_zero]

end RealPowers
