import EntropyRealPowers.LapFull
import EntropyRealPowers.EntropyLap

/-!
# Entropy to the left of the boundary

The two branches give an upper bound of `log 2` even when there is
a gap in the invariant set. To obtain the reverse bound in the presence
of a gap, we put one point in the separated set for each word. The
separation scale is the fixed length of the gap.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c b ε : ℝ}

/-- The list of signs is defined at every point and takes at most
`2 ^ n` values. Each class contributes only a linear factor to the
cardinality of a separated set. -/
theorem separatedCount_K_le (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (n : ℕ) (hε : 0 < ε) :
    (separatedCount (family ℓ c) (K ℓ c) n ε : ℝ) ≤
      (2 : ℝ) ^ n * (1 + n * (2 * b) / ε) := by
  obtain ⟨t, ht, hcard⟩ := exists_max_separated (K_compact hℓ c) (K_invariant ℓ c) n hε
  let J := fun w : Fin n → Bool ↦ {x | signWord (family ℓ c) n x = w}
  have bp := (cusp_pos hℓ).trans_le hb
  have hab := (neg_neg_of_pos bp).le.trans bp.le
  have hcov : ∀ x ∈ K ℓ c, ∃ w ∈ (Finset.univ : Finset (Fin n → Bool)), x ∈ J w :=
    fun x _ ↦ ⟨_, Finset.mem_univ _, rfl⟩
  have hi (w : Fin n → Bool) (_ : w ∈ Finset.univ)
      (x : ℝ) (hx : x ∈ J w) (y : ℝ) (hy : y ∈ J w) (h : x ≤ y) :
      InjOn ((family ℓ c)^[n]) (Icc x y) := by
    rw [← uIcc_of_le h]
    exact injOn_of_signWord hℓ (Eq.trans hx (Eq.symm hy))
  have h := ht.card_le_cover hε hab (K_subset_interval hℓ hb he) (K_invariant ℓ c)
    (fun j _ ↦ ((continuous_family hℓ c).iterate j).continuousOn) Finset.univ J hcov hi
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, show b - -b = 2 * b by ring, hcard] at h
  exact h

/-- The upper bound is useful also for comparing a parameter in the
connectedness interval with one to its left. -/
theorem topEntropy_K_le_log_two (hℓ : 1 < ℓ) (c : ℝ) :
    topEntropy (family ℓ c) (K ℓ c) ≤ ↑(Real.log 2) := by
  rcases le_or_gt c (cPlus ℓ) with hc | hc
  · obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc
    have hbK : b ∈ K ℓ c := periodic_pt_mem_K ℓ c Nat.one_pos (large_fixed_eq hℓ hb he)
    rw [← countGrowth_two_pow]
    apply topEntropy_le_countGrowth (K_compact hℓ c) ⟨b, hbK⟩ (K_invariant ℓ c)
    intro ε hε
    have bp := (cusp_pos hℓ).trans_le hb
    refine ⟨2 * b / ε, by positivity, ?_⟩
    intro n
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc]
    exact separatedCount_K_le hℓ hb he n hε
  · rw [K_empty_of_gt_cPlus hℓ hc, topEntropy_empty, EReal.coe_nonneg]
    exact Real.log_nonneg (by norm_num)

/-- A point for each sign list gives the reverse finite estimate when
the gap is nonempty. -/
theorem two_pow_le_separatedCount_of_gap (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (hc : c < -b) (n : ℕ) :
    2 ^ n ≤ separatedCount (family ℓ c) (K ℓ c) n (2 * (-b - c) ^ alpha ℓ) := by
  let ε := 2 * (-b - c) ^ alpha ℓ
  have hε : 0 < ε := mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr hc) _)
  choose u hu hw using (signWord_onto_of_gap (n := n) hℓ hb he hc)
  have huinj : Injective u := LeftInverse.injective (g := signWord (family ℓ c) n) hw
  let t := Finset.univ.image u
  have ht : Separated (family ℓ c) (K ℓ c) n ε t := by
    constructor
    · intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact hu w
    · intro x hx y hy hxy
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      by_contra! h
      have hsign : signWord (family ℓ c) n (u w) = signWord (family ℓ c) n (u v) := by
        apply signWord_eq_iff.mpr
        intro j hj
        by_contra hd
        exact (h j hj).not_ge (escape_gap_separates hℓ hb he hc
          ((K_invariant ℓ c).iterate j (hu w)) ((K_invariant ℓ c).iterate j (hu v)) hd)
      rw [hw w, hw v] at hsign
      exact hxy (congrArg u hsign)
  have hcount := ht.card_le (K_compact hℓ c) (K_invariant ℓ c) hε
  rw [show t = Finset.univ.image u from rfl, Finset.card_image_of_injective _ huinj,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcount
  exact hcount

/-- If the critical value is strictly to the left of `-aStar ℓ`,
the maximal entropy is attained on the disconnected bounded set. -/
theorem topEntropy_K_of_lt_boundary (hℓ : 1 < ℓ) (hc : c < -aStar ℓ) :
    topEntropy (family ℓ c) (K ℓ c) = ↑(Real.log 2) := by
  have hc' := hc.trans ((neg_neg_of_pos (aStar_pos hℓ)).trans (cPlus_pos hℓ))
  obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc'.le
  have hbK := periodic_pt_mem_K ℓ c Nat.one_pos (large_fixed_eq hℓ hb he)
  have hgap : c < -b :=
    lt_of_not_ge fun h ↦ hc.not_ge ((neg_large_fixed_le_iff hℓ hb he).mp h)
  have hε : 0 < 2 * (-b - c) ^ alpha ℓ :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr hgap) _)
  refine le_antisymm (topEntropy_K_le_log_two hℓ c) ?_
  rw [topEntropy_eq_separated (K_compact hℓ c) ⟨b, hbK⟩ (K_invariant ℓ c),
    ← countGrowth_two_pow]
  refine le_iSup₂_of_le _ hε ?_
  exact countGrowth_mono (b := fun n ↦ separatedCount (family ℓ c) (K ℓ c) n
    (2 * (-b - c) ^ alpha ℓ)) (two_pow_le_separatedCount_of_gap hℓ hb he hgap)

end RealPowers
