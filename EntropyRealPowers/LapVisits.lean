import EntropyRealPowers.Interval
import EntropyRealPowers.LapFamily
import EntropyRealPowers.Words

/-!
# Counting first visits on the bounded set

For a parameter with bounded critical orbit, the two endpoints of the
bounded interval both go to the positive fixed point. Therefore every
preimage of zero is an interior point. We obtain formula (2.2) and
apply Proposition 2.1 to compare the numbers of first visits at two
parameters.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c c₁ c₂ b x : ℝ} {n : ℕ}

/-- The number `N_n(c)` of points of the bounded set whose first visit
to zero takes place at time `n`. -/
def firstVisitCount (ℓ c : ℝ) (n : ℕ) : ℕ := (firstVisits ℓ c (K ℓ c) n).ncard

theorem FirstHit.mem_K (h : FirstHit (family ℓ c) x n)
    (hz : 0 ∈ K ℓ c) : x ∈ K ℓ c :=
  (iterate_mem_K_iff ℓ c x n).mp (h.hit.symm ▸ hz)

/-- Endpoints do not hit the critical point. Both go to the positive
fixed point in one step. -/
theorem mem_interior_of_zero_iterate (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (hx : x ∈ Icc (-b) b)
    (hh : (family ℓ c)^[n] x = 0) : x ∈ Ioo (-b) b := by
  have bp := (cusp_pos hℓ).trans_le hb
  have hfix := large_fixed_eq hℓ hb he
  have hav : (family ℓ c)^[n] b ≠ 0 := by
    have hp : IsFixedPt (family ℓ c) b := hfix
    exact (hp.iterate n).eq.symm ▸ bp.ne'
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro h
    rw [← h] at hh
    cases n with
    | zero => exact (neg_neg_of_pos bp).ne hh
    | succ n =>
      rw [iterate_succ_apply] at hav hh
      rw [family_even] at hh
      exact hav hh
  · intro h
    exact hav (h ▸ hh)

theorem firstVisits_eq_interior (hℓ : 1 < ℓ) (hc : -aStar ℓ ≤ c) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (n : ℕ) :
    firstVisits ℓ c (K ℓ c) n = firstVisits ℓ c (Ioo (-b) b) n := by
  rw [K_eq_interval hℓ hc hb he]
  exact Set.Subset.antisymm
    (fun _ hx ↦ ⟨mem_interior_of_zero_iterate hℓ hb he hx.1 hx.2.hit, hx.2⟩)
    (fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)

theorem firstVisitCount_zero (hz : 0 ∈ K ℓ c) : firstVisitCount ℓ c 0 = 1 := by
  have h : firstVisits ℓ c (K ℓ c) 0 = {0} := by
    ext x
    constructor
    · exact fun hx ↦ hx.2.hit
    · rintro (rfl : x = 0)
      exact ⟨hz, rfl, by simp⟩
  rw [firstVisitCount, h, ncard_singleton]

/-- Formula (2.2), including `L₀ = 1`. -/
theorem lapCount_K_eq (hℓ : 1 < ℓ) (hz : 0 ∈ K ℓ c) (n : ℕ) :
    lapCount (family ℓ c) (K ℓ c) n =
      1 + ∑ j ∈ Finset.range n, firstVisitCount ℓ c j := by
  obtain ⟨hc, hc'⟩ := (zero_mem_K_iff hℓ c).mp hz
  obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc'
  have bp := (cusp_pos hℓ).trans_le hb
  have hf := K_invariant ℓ c
  rw [K_eq_interval hℓ hc hb he] at hf ⊢
  rw [lapCount_interval_eq hℓ ⟨neg_neg_of_pos bp, bp⟩ hf]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦
    congrArg Set.ncard (firstVisits_eq_interior hℓ hc hb he j).symm)

/-- Persistence gives an injection, since equal images must have the
same signs and these signs recover the original preimage. -/
theorem firstVisitCount_antitone (hℓ : 1 < ℓ) (ht : Transversality ℓ)
    (hz : 0 ∈ K ℓ c₁) (hle : c₁ ≤ c₂) (n : ℕ) :
    firstVisitCount ℓ c₂ n ≤ firstVisitCount ℓ c₁ n := by
  have h (x : ℝ) (hx : x ∈ firstVisits ℓ c₂ (K ℓ c₂) n) :
      ∃ y ∈ firstVisits ℓ c₁ (K ℓ c₁) n,
        signWord (family ℓ c₂) n x = signWord (family ℓ c₁) n y := by
    obtain ⟨y, hy, hs⟩ := persist_signs hℓ ht hle hx.2
    exact ⟨y, ⟨hy.mem_K hz, hy⟩, signWord_eq_iff.mpr hs⟩
  choose! u hu hs using h
  apply ncard_le_ncard_of_injOn u hu _ (firstVisits_finite hℓ _ _ _)
  intro x hx y hy hxy
  exact eq_of_signWord hℓ ((hs x hx).trans ((congrArg _ hxy).trans (hs y hy).symm))
    (hx.2.hit.trans hy.2.hit.symm)

/-- The lap-count assertion of Theorem 1.1, conditional on positive
transversality. Nothing is lost at the endpoints of the parameter
interval. -/
theorem lapCount_antitone_of_transversality (hℓ : 1 < ℓ) (ht : Transversality ℓ)
    (n : ℕ) : AntitoneOn (fun c ↦ lapCount (family ℓ c) (K ℓ c) n)
      (Icc (-aStar ℓ) (cPlus ℓ)) := by
  intro c₁ h₁ c₂ h₂ hle
  have hz₁ := (zero_mem_K_iff hℓ c₁).mpr h₁
  have hz₂ := (zero_mem_K_iff hℓ c₂).mpr h₂
  dsimp only
  rw [lapCount_K_eq hℓ hz₁, lapCount_K_eq hℓ hz₂]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum fun j _ ↦ firstVisitCount_antitone hℓ ht hz₁ hle j) _

end RealPowers
