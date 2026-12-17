import EntropyRealPowers.LapVisits
import Mathlib.Data.Fintype.Pi

/-!
# Full branches at and to the left of the boundary parameter

At `c = -aStar ℓ` we invert the two branches at zero. Each word gives
a first visit, including at large depths. Farther to the left the
critical orbit escapes. There we invert at the positive fixed point
instead. The strict gap between the branches then distinguishes the
two signs at a uniform scale.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x y b : ℝ} {n : ℕ}

/-- The list convention for inverse branches and the finite-function
convention for counting give identical signs. -/
theorem itinerary_eq_ofFn (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    itinerary f x n = List.ofFn (signWord f n x) := by
  induction n generalizing x with
  | zero => simp [itinerary]
  | succ n ih =>
    rw [itinerary, List.ofFn_succ, ih]
    simp only [signWord, Fin.val_zero, iterate_zero_apply, Fin.val_succ, iterate_succ_apply]
    rfl

/-- The two branches cover the whole interval at the boundary
parameter. -/
theorem boundary_full_branches (hℓ : 1 < ℓ) :
    let a := aStar ℓ
    family ℓ (-a) '' Icc (-a) 0 = Icc (-a) a ∧
    family ℓ (-a) '' Icc 0 a = Icc (-a) a := by
  intro a
  have ha : 0 < a := aStar_pos hℓ
  have he : family ℓ (-a) a = a :=
    large_fixed_eq hℓ ((cusp_lt_one hℓ).trans (aStar_gt_one hℓ)).le (fixedHeight_aStar hℓ)
  have hc := continuous_family hℓ (-a)
  constructor
  · have hm := (family_strictAnti_left hℓ (-a)).antitoneOn
    rw [hc.continuousOn.image_Icc_of_antitoneOn (neg_nonpos.mpr ha.le)
      (hm.mono (fun _ hx ↦ hx.2)), family_zero hℓ, family_even, he]
  · have hm := (family_strictMono_right hℓ (-a)).monotoneOn
    rw [hc.continuousOn.image_Icc_of_monotoneOn ha.le
      (hm.mono (fun _ hx ↦ hx.1)), family_zero hℓ, he]

/-- An inverse image of an interior point is interior as well. If
`c < -b`, the endpoints can also be inverted without ever reaching
the critical point. We keep these two cases in a single induction. -/
theorem full_inverse (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b) (he : fixedHeight ℓ b = c)
    (hc : c ≤ -b) (hy : c < y) (hyb : y ≤ b) (hstrict : y < b ∨ c < -b)
    (w : Word) :
    Admissible ℓ c w y ∧ c < invF ℓ c w y ∧ invF ℓ c w y ≤ b ∧
      (invF ℓ c w y < b ∨ c < -b) := by
  induction w with
  | nil => exact ⟨trivial, hy, hyb, hstrict⟩
  | cons s w ih =>
    obtain ⟨ha, hl, hr, h⟩ := ih
    have bp := (cusp_pos hℓ).trans_le hb
    have hpos := sub_pos.mpr hl
    have hp : |invF ℓ c (s :: w) y| ^ ℓ = invF ℓ c w y - c := by
      rw [invF, signed_abs _ (Real.rpow_nonneg hpos.le _), root_pow hℓ hpos.le]
    have hbound : |invF ℓ c (s :: w) y| ≤ b := by
      rw [← Real.rpow_le_rpow_iff (abs_nonneg _) bp.le (order_pos hℓ), hp]
      unfold fixedHeight at he
      linarith
    refine ⟨⟨ha, hl⟩, ?_⟩
    rcases h with h | h
    · have hlt : |invF ℓ c (s :: w) y| < b := by
        rw [← Real.rpow_lt_rpow_iff (abs_nonneg _) bp.le (order_pos hℓ), hp]
        unfold fixedHeight at he
        linarith
      exact ⟨hc.trans_lt (abs_lt.mp hlt).1, (abs_le.mp hbound).2, Or.inl (abs_lt.mp hlt).2⟩
    · exact ⟨h.trans_le (abs_le.mp hbound).1, (abs_le.mp hbound).2, Or.inr h⟩

/-- Each admissible word can be read back from the orbit. -/
theorem signWord_invF (hℓ : 1 < ℓ) (w : Fin n → Bool)
    (h : Admissible ℓ c (List.ofFn w) y) :
    signWord (family ℓ c) n (invF ℓ c (List.ofFn w) y) = w := by
  have h' := h.read hℓ
  rw [List.length_ofFn, itinerary_eq_ofFn, List.ofFn_inj] at h'
  exact h'

/-- At the boundary parameter all sign lists occur as first visits
to zero. -/
theorem boundary_firstVisits_full (hℓ : 1 < ℓ) (n : ℕ) :
    signWord (family ℓ (-aStar ℓ)) n '' firstVisits ℓ (-aStar ℓ) (K ℓ (-aStar ℓ)) n =
      univ := by
  have ha := aStar_pos hℓ
  have hz := (zero_mem_K_iff hℓ (-aStar ℓ)).mpr
    ⟨le_rfl, (neg_neg_of_pos ha).le.trans (cPlus_pos hℓ).le⟩
  apply eq_univ_of_forall
  intro w
  have hw := (full_inverse hℓ ((cusp_lt_one hℓ).trans (aStar_gt_one hℓ)).le
    (fixedHeight_aStar hℓ) le_rfl (neg_neg_of_pos ha) ha.le (Or.inl ha) (List.ofFn w)).1
  have hh := hw.firstHit hℓ
  rw [List.length_ofFn] at hh
  exact ⟨_, ⟨hh.mem_K hz, hh⟩, signWord_invF hℓ w hw⟩

theorem firstVisitCount_boundary (hℓ : 1 < ℓ) (n : ℕ) :
    firstVisitCount ℓ (-aStar ℓ) n = 2 ^ n := by
  let c := -aStar ℓ
  have hi : InjOn (signWord (family ℓ c) n) (firstVisits ℓ c (K ℓ c) n) :=
    fun _ hx _ hy h ↦ eq_of_signWord hℓ h (hx.2.hit.trans hy.2.hit.symm)
  rw [firstVisitCount, ← hi.ncard_image, boundary_firstVisits_full hℓ,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- At the boundary the number of laps doubles at each step. -/
theorem lapCount_boundary (hℓ : 1 < ℓ) (n : ℕ) :
    lapCount (family ℓ (-aStar ℓ)) (K ℓ (-aStar ℓ)) n = 2 ^ n := by
  have hz := (zero_mem_K_iff hℓ (-aStar ℓ)).mpr
    ⟨le_rfl, (neg_neg_of_pos (aStar_pos hℓ)).le.trans (cPlus_pos hℓ).le⟩
  rw [lapCount_K_eq hℓ hz]
  simp_rw [firstVisitCount_boundary hℓ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    omega

/-- At a parameter strictly to the left of the boundary we may use the
positive fixed point as terminal value. All its preimages are bounded. -/
theorem signWord_onto_of_gap (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (hc : c < -b) (w : Fin n → Bool) :
    ∃ x ∈ K ℓ c, signWord (family ℓ c) n x = w := by
  have bp := (cusp_pos hℓ).trans_le hb
  have hcb := hc.trans ((neg_neg_of_pos bp).trans bp)
  have hw := (full_inverse hℓ hb he hc.le hcb le_rfl (Or.inr hc) (List.ofFn w)).1
  have hhit := hw.iterate hℓ
  rw [List.length_ofFn] at hhit
  refine ⟨_, ?_, signWord_invF hℓ w hw⟩
  rw [← iterate_mem_K_iff ℓ c _ n, hhit]
  exact periodic_pt_mem_K ℓ c Nat.one_pos (large_fixed_eq hℓ hb he)

/-- The preimage of the interval of possible bounded values stays at
least this far from zero. -/
theorem escape_gap (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b) (he : fixedHeight ℓ b = c)
    (hc : c < -b) (hx : x ∈ K ℓ c) : (-b - c) ^ alpha ℓ ≤ |x| := by
  have hm := (K_subset_interval hℓ hb he (K_invariant ℓ c hx)).1
  rw [family] at hm
  have hp := (sub_pos.mpr hc).le
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hp _) (abs_nonneg x)
    (order_pos hℓ), root_pow hℓ hp]
  linarith

/-- Distinct signs can be detected at a single positive scale which
does not depend on the length of the word. -/
theorem escape_gap_separates (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (hc : c < -b) (hx : x ∈ K ℓ c) (hy : y ∈ K ℓ c)
    (hd : ¬ (x < 0 ↔ y < 0)) : 2 * (-b - c) ^ alpha ℓ ≤ dist x y := by
  have hx' := escape_gap hℓ hb he hc hx
  have hy' := escape_gap hℓ hb he hc hy
  rw [Real.dist_eq]
  rcases lt_or_ge x 0 with h | h
  · have h' : 0 ≤ y := le_of_not_gt fun hy ↦ hd (iff_of_true h hy)
    rw [abs_of_neg h] at hx'
    rw [abs_of_nonneg h'] at hy'
    rw [abs_of_nonpos (sub_nonpos.mpr (h.le.trans h'))]
    linarith
  · have h' : y < 0 := lt_of_not_ge fun hy ↦ hd (iff_of_false h.not_gt hy.not_gt)
    rw [abs_of_nonneg h] at hx'
    rw [abs_of_neg h'] at hy'
    rw [abs_of_nonneg (sub_nonneg.mpr (h'.le.trans h))]
    linarith

end RealPowers
