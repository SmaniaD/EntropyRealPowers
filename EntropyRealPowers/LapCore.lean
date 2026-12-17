import EntropyRealPowers.LapConstants

/-!
# The interval spanned by the first two critical images

Let `d = family ℓ c c`. The interval `[c,d]` is invariant for
`-aStar ℓ ≤ c ≤ 0`. When `c < -1`, we count the first visits of
points outside this interval without dividing the line explicitly
according to the entry times. A point at or above `d` has only one
possible positive inverse on that part of the line. The resulting
recursion sums the first visits in the interior of `[c,d]`. The
endpoint `d` belongs to the outer part in this argument.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c d : ℝ} {n : ℕ}

/-- The second critical image cannot exceed the reflection of the
critical value in the parameter range under consideration. -/
theorem second_critical_le (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c) (h₂ : c ≤ 0) :
    family ℓ c c ≤ -c := by
  rw [family, abs_of_nonpos h₂]
  rcases h₂.eq_or_lt with rfl | h
  · simp [Real.zero_rpow (order_pos hℓ).ne']
  have hp := neg_pos.mpr h
  have hs : -c ≤ aStar ℓ := by linarith
  have hpow := Real.rpow_le_rpow hp.le hs (sub_pos.mpr hℓ).le
  rw [Real.rpow_sub_one hp.ne', aStar_pow_sub hℓ, div_le_iff₀ hp] at hpow
  linarith

theorem second_critical_pos (hℓ : 1 < ℓ) (h : c < -1) : 0 < family ℓ c c := by
  rw [family, abs_of_neg (by linarith : c < 0)]
  linarith [Real.self_lt_rpow_of_one_lt (by linarith : 1 < -c) hℓ]

theorem critical_interval_abs_le (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c)
    (h₂ : c ≤ 0) {x : ℝ} (hx : x ∈ Icc c (family ℓ c c)) : |x| ≤ -c := by
  rw [abs_le, neg_neg]
  exact ⟨hx.1, hx.2.trans (second_critical_le hℓ h₁ h₂)⟩

theorem critical_interval_invariant (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c) (h₂ : c ≤ 0) :
    MapsTo (family ℓ c) (Icc c (family ℓ c c)) (Icc c (family ℓ c c)) := by
  intro x hx
  refine ⟨family_lower _ _ _, ?_⟩
  rw [family, family, abs_of_nonpos h₂]
  exact add_le_add_left (Real.rpow_le_rpow (abs_nonneg x)
    (critical_interval_abs_le hℓ h₁ h₂ hx) (order_pos hℓ).le) _

theorem critical_interval_subset_K (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c) (h₂ : c ≤ 0) :
    Icc c (family ℓ c c) ⊆ K ℓ c := by
  intro x hx
  exact ⟨-c, fun n ↦ critical_interval_abs_le hℓ h₁ h₂
    ((critical_interval_invariant hℓ h₁ h₂).iterate n hx)⟩

/-- Given the first image and the first sign we recover the point. A
nonzero point necessarily has image strictly greater than `c`. -/
theorem firstVisitCount_le_twice (hℓ : 1 < ℓ) (c : ℝ) (n : ℕ) :
    firstVisitCount ℓ c (n+1) ≤ 2 * (firstVisits ℓ c (Ioi c) n).ncard := by
  let S := (univ : Set Bool) ×ˢ firstVisits ℓ c (Ioi c) n
  have hs : S.Finite := finite_univ.prod (firstVisits_finite hℓ c _ n)
  have hc : S.ncard = 2 * (firstVisits ℓ c (Ioi c) n).ncard := by
    rw [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← hc]
  let u := fun x ↦ (decide (x < (0 : ℝ)), family ℓ c x)
  refine ncard_le_ncard_of_injOn u ?_ ?_ hs
  · intro x hx
    obtain ⟨hx', hh⟩ := firstHit_succ_iff.mp hx.2
    exact ⟨mem_univ _, critical_value_lt_of_ne_zero ℓ c hx', hh⟩
  · intro x hx y hy hxy
    have hsign : x < 0 ↔ y < 0 := decide_eq_decide.mp (congrArg Prod.fst hxy)
    exact family_injOn_of_same_sign hℓ c hsign left_mem_uIcc right_mem_uIcc
      (congrArg Prod.snd hxy)

/-- The contribution from points at or above the right endpoint loses
one unit of time, without any factor of two. -/
theorem firstVisits_outer_le (hℓ : 1 < ℓ) (c : ℝ) (hd : 0 < d) (n : ℕ) :
    (firstVisits ℓ c (Ici d) (n+1)).ncard ≤ (firstVisits ℓ c (Ioi c) n).ncard := by
  refine ncard_le_ncard_of_injOn (family ℓ c) ?_ ?_ (firstVisits_finite hℓ _ _ _)
  · intro x hx
    obtain ⟨hx', hh⟩ := firstHit_succ_iff.mp hx.2
    exact ⟨critical_value_lt_of_ne_zero ℓ c hx', hh⟩
  · exact (family_strictMono_right hℓ c).injOn.mono fun _ hx ↦ hd.le.trans hx.1

/-- Split the first visits above the critical value into the interior
and the exterior. Only the interior points add cuts to the interval. -/
theorem firstVisits_above_le (hℓ : 1 < ℓ) (h₀ : (0 : ℝ) ∈ Ioo c d)
    (hf : MapsTo (family ℓ c) (Icc c d) (Icc c d)) (n : ℕ) :
    (firstVisits ℓ c (Ioi c) n).ncard + 1 ≤ lapCount (family ℓ c) (Icc c d) (n+1) := by
  have hsplit (j : ℕ) : (firstVisits ℓ c (Ioi c) j).ncard ≤
      (firstVisits ℓ c (Ioo c d) j).ncard + (firstVisits ℓ c (Ici d) j).ncard := by
    have hsub : firstVisits ℓ c (Ioi c) j ⊆
        firstVisits ℓ c (Ioo c d) j ∪ firstVisits ℓ c (Ici d) j := by
      intro x hx
      rcases lt_or_ge x d with h | h
      · exact Or.inl ⟨⟨hx.1, h⟩, hx.2⟩
      · exact Or.inr ⟨h, hx.2⟩
    exact (ncard_le_ncard hsub ((firstVisits_finite hℓ _ _ _).union
      (firstVisits_finite hℓ _ _ _))).trans (ncard_union_le _ _)
  induction n with
  | zero =>
    have hnone : firstVisits ℓ c (Ici d) 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact h₀.2.not_ge ((show d ≤ x from hx.1).trans_eq hx.2.hit)
    have h := hsplit 0
    rw [hnone, ncard_empty] at h
    rw [lapCount_succ_firstVisits hℓ h₀ hf, lapCount_zero hℓ (h₀.1.trans h₀.2) hf]
    omega
  | succ n ih =>
    rw [lapCount_succ_firstVisits hℓ h₀ hf (n+1)]
    have h := hsplit (n+1)
    have h' := firstVisits_outer_le hℓ c h₀.2 n
    omega

/-- The finite comparison in the last paragraph of Section 2. The
outer part is controlled by the sum of lap counts, independently of
how long individual points take to enter the interval. -/
theorem lapCount_compare_critical_interval (hℓ : 1 < ℓ) (h₁ : -aStar ℓ ≤ c)
    (h₂ : c < -1) (n : ℕ) :
    let I := Icc c (family ℓ c c)
    lapCount (family ℓ c) I n ≤ lapCount (family ℓ c) (K ℓ c) n ∧
    lapCount (family ℓ c) (K ℓ c) n ≤
      2 * (1 + ∑ j ∈ Finset.range n, lapCount (family ℓ c) I j) := by
  dsimp only
  have hn : c < 0 := by linarith
  have h₀ : (0 : ℝ) ∈ Ioo c (family ℓ c c) := ⟨hn, second_critical_pos hℓ h₂⟩
  have hf := critical_interval_invariant hℓ h₁ hn.le
  have hs := critical_interval_subset_K hℓ h₁ hn.le
  have hz := hs (Ioo_subset_Icc_self h₀)
  rw [lapCount_K_eq hℓ hz]
  constructor
  · rw [lapCount_interval_eq hℓ h₀ hf n]
    apply Nat.add_le_add_left
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact ncard_le_ncard (fun x hx ↦ ⟨hs (Ioo_subset_Icc_self hx.1), hx.2⟩)
      (firstVisits_finite hℓ c (K ℓ c) j)
  · have hcount (j : ℕ) : firstVisitCount ℓ c j ≤
        2 * lapCount (family ℓ c) (Icc c (family ℓ c c)) j := by
      cases j with
      | zero =>
        rw [firstVisitCount_zero hz, lapCount_zero hℓ (h₀.1.trans h₀.2) hf]
        decide
      | succ j =>
        apply (firstVisitCount_le_twice hℓ c j).trans
        exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (firstVisits_above_le hℓ h₀ hf j))
    rw [mul_add, Finset.mul_sum]
    exact Nat.add_le_add (by decide) (Finset.sum_le_sum fun j _ ↦ hcount j)

end RealPowers
