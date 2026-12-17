import EntropyRealPowers.AvoidGaps

/-!
# Finite interval covers of arbitrarily small total length

In each interval we remove the relative gap before passing to the next
generation. The two remaining closed intervals give a cover. Its total
length decreases by the same factor at every generation. The construction
works directly for the image of any subset under a Lipschitz function.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

open MeasureTheory

/-- The union of the closed intervals described by a finite list. -/
def intervalUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: I => Icc p.1 p.2 ∪ intervalUnion I

/-- Total length, counting each interval separately. -/
def totalLength (I : List (ℝ × ℝ)) : ℝ := (I.map fun p ↦ |p.2 - p.1|).sum

/-- A finite cover of the indicated set with a prescribed length budget. -/
def Covered (S : Set ℝ) (r : ℝ) : Prop :=
  ∃ I : List (ℝ × ℝ), S ⊆ intervalUnion I ∧ totalLength I ≤ r

theorem intervalUnion_append (I J : List (ℝ × ℝ)) :
    intervalUnion (I ++ J) = intervalUnion I ∪ intervalUnion J := by
  induction I with
  | nil => simp [intervalUnion]
  | cons p I ih => simp [intervalUnion, ih, union_assoc]

theorem totalLength_nonneg (I : List (ℝ × ℝ)) : 0 ≤ totalLength I := by
  induction I with
  | nil => simp [totalLength]
  | cons p I ih => exact add_nonneg (abs_nonneg _) ih

theorem volume_intervalUnion (I : List (ℝ × ℝ)) :
    volume (intervalUnion I) ≤ ENNReal.ofReal (totalLength I) := by
  induction I with
  | nil => simp [intervalUnion, totalLength]
  | cons p I ih =>
    apply (measure_union_le _ _).trans
    rw [Real.volume_Icc]
    change _ ≤ ENNReal.ofReal (|p.2 - p.1| + totalLength I)
    rw [ENNReal.ofReal_add (abs_nonneg _) (totalLength_nonneg I)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) ih

variable {X Y S : Set ℝ} {a b r s L B : ℝ} {F : ℝ → ℝ}

theorem Covered.mono (h : Covered X r) (hsub : Y ⊆ X) (hle : r ≤ s) :
    Covered Y s := by
  obtain ⟨I, hI, hlen⟩ := h
  exact ⟨I, hsub.trans hI, hlen.trans hle⟩

theorem Covered.union (h : Covered X r) (h' : Covered Y s) :
    Covered (X ∪ Y) (r+s) := by
  obtain ⟨I, hI, hi⟩ := h
  obtain ⟨J, hJ, hj⟩ := h'
  refine ⟨I ++ J, by rw [intervalUnion_append]; exact union_subset_union hI hJ, ?_⟩
  simpa only [totalLength, List.map_append, List.sum_append] using add_le_add hi hj

/-- The initial bound uses an interval centered at the image of any
chosen point. Empty intersections require no intervals. -/
theorem covered_image (hL : 0 ≤ L) (hF : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ L * |y-x|)
    (hab : a ≤ b) :
    Covered (F '' (S ∩ Icc a b)) (2 * L * (b-a)) := by
  have hpos := mul_nonneg hL (sub_nonneg.mpr hab)
  rcases (S ∩ Icc a b).eq_empty_or_nonempty with he | ⟨x, hx, hx'⟩
  · exact ⟨[], by simp [he], by simp [totalLength]; linarith⟩
  · let d := L * (b-a)
    refine ⟨[(F x - d, F x + d)], ?_, ?_⟩
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      have hdist : |y-x| ≤ b-a :=
        abs_sub_le_iff.mpr ⟨sub_le_sub hy'.2 hx'.1, sub_le_sub hx'.2 hy'.1⟩
      have hh := abs_le.mp ((hF x hx y hy).trans (mul_le_mul_of_nonneg_left hdist hL))
      exact Or.inl ⟨by dsimp [d]; linarith [hh.1], by dsimp [d]; linarith [hh.2]⟩
    · simp only [totalLength, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [abs_of_nonneg (by dsimp [d]; linarith)]
      dsimp [d]
      linarith

/-- A finite cover after `n` removals. The argument allows a gap to meet
either boundary. A degenerate remaining piece costs zero length. -/
theorem repeated_cover (hsub : S ⊆ X) (hL : 0 ≤ L)
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ L * |y-x|)
    {θ : ℝ} (hθ : 0 < θ)
    (hg : ∀ a b : ℝ, a < b → Icc a b ⊆ Icc 0 B →
      ∃ l u, a ≤ l ∧ u ≤ b ∧ u-l = θ * (b-a) ∧
        ∀ w ∈ X, w ∈ Icc a b → w ≤ l ∨ u ≤ w)
    (n : ℕ) (hab : a ≤ b) (hI : Icc a b ⊆ Icc 0 B) :
    Covered (F '' (S ∩ Icc a b)) ((1-θ) ^ n * (2 * L * (b-a))) := by
  induction n generalizing a b with
  | zero => simpa using covered_image hL hF hab
  | succ n ih =>
    rcases hab.eq_or_lt with he | hlt
    · subst b
      simpa using covered_image hL hF (le_refl a)
    obtain ⟨l, u, hl, hu, hd, hhole⟩ := hg a b hlt hI
    have hlu : l ≤ u := sub_nonneg.mp (hd.symm ▸ (mul_pos hθ (sub_pos.mpr hlt)).le)
    have hleft := ih hl ((Icc_subset_Icc le_rfl (hlu.trans hu)).trans hI)
    have hright := ih hu ((Icc_subset_Icc (hl.trans hlu) le_rfl).trans hI)
    apply (hleft.union hright).mono
    · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      rcases hhole w (hsub hw) hw' with hs | ht
      · exact Or.inl ⟨w, ⟨hw, hw'.1, hs⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw, ht, hw'.2⟩, rfl⟩
    · apply le_of_eq
      rw [pow_succ]
      linear_combination -2 * L * (1-θ)^n * hd

/-- The finite-cover definition of length zero used in the manuscript. -/
def LengthZero (S : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ I : List (ℝ × ℝ), S ⊆ intervalUnion I ∧ totalLength I < ε

theorem HasRelativeGaps.image_length_zero (hg : HasRelativeGaps X B)
    (hB : 0 ≤ B) (hsub : S ⊆ X) (hS : S ⊆ Icc 0 B)
    (hL : 0 ≤ L) (hF : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ L * |y-x|) :
    LengthZero (F '' S) := by
  obtain ⟨θ, hθ, hθ', hg⟩ := hg
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hθ').le
    (sub_lt_self (1 : ℝ) hθ)).mul_const (2 * L * (B - 0))
  rw [zero_mul] at ht
  intro ε hε
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
  have h := repeated_cover hsub hL hF hθ hg n hB Subset.rfl
  rw [inter_eq_self_of_subset_left hS] at h
  obtain ⟨I, hI, hi⟩ := h
  exact ⟨I, hI, hi.trans_lt hn⟩

theorem LengthZero.mono (h : LengthZero X) (hsub : S ⊆ X) : LengthZero S := by
  intro ε hε
  obtain ⟨I, hI, hlen⟩ := h ε hε
  exact ⟨I, hsub.trans hI, hlen⟩

/-- A set of length zero omits a point of every nonempty open interval.
The volume computation is only used for the finite union of covering
intervals. No measurability assumption on the set is needed. -/
theorem LengthZero.omits (h : LengthZero S) (hab : a < b) :
    ∃ v ∈ Ioo a b, v ∉ S := by
  obtain ⟨I, hI, hi⟩ := h (b-a) (sub_pos.mpr hab)
  by_contra! hn
  have hvol := (measure_mono ((show Ioo a b ⊆ S from hn).trans hI)).trans (volume_intervalUnion I)
  rw [Real.volume_Ioo] at hvol
  exact hvol.not_gt ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr hi)

end Avoidance

/-- Lemma 8.1. The avoiding set has length zero in the finite-cover sense. -/
theorem avoidsBelow_length_zero {ℓ c e : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) :
    Avoidance.LengthZero (AvoidsBelow ℓ c e) := by
  have h := (Avoidance.relative_gaps hℓ hc hr he).image_length_zero
    (F := id) (hc.M_pos hℓ).le Subset.rfl (fun _ hx ↦ hx.1) zero_le_one
    (fun _ _ _ _ ↦ by simp)
  simpa using h

theorem noStrictReturn_length_zero {ℓ c e : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) :
    Avoidance.LengthZero (NoStrictReturn ℓ c e) :=
  (avoidsBelow_length_zero hℓ hc hr he).mono (noStrictReturn_subset he.1)

end RealPowers
