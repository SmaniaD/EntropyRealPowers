import EntropyRealPowers.LapIterate
import EntropyRealPowers.Orbit

/-!
# Turning points for real powers

The first iterate has one cut if zero is in the interior, and no cuts
otherwise. The composition rule now identifies the cuts of every
iterate. We count a point only once, at its first visit to zero.

The sign of a point, including a possible endpoint, tells us on which
branch we can invert. Equal lists of signs imply injectivity on the
interval between the two points. This works on the whole real line,
also when the invariant set is disconnected.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x y a b : ℝ} {n : ℕ}

theorem family_strictMono_right (hℓ : 1 < ℓ) (c : ℝ) :
    StrictMonoOn (family ℓ c) (Ici 0) := by
  intro x hx y hy h
  rw [family, family, abs_of_nonneg hx, abs_of_nonneg hy]
  exact add_lt_add_left (Real.rpow_lt_rpow hx h (order_pos hℓ)) _

theorem family_strictAnti_left (hℓ : 1 < ℓ) (c : ℝ) :
    StrictAntiOn (family ℓ c) (Iic 0) := by
  intro x hx y hy h
  rw [family, family, abs_of_nonpos hy, abs_of_nonpos hx]
  exact add_lt_add_left
    (Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg h) (order_pos hℓ)) _

/-- On an interval containing points of both signs we can find a pair
of opposite, nonzero points. This also proves necessity of the cut. -/
theorem family_injOn_iff (hℓ : 1 < ℓ) (c x y : ℝ) :
    InjOn (family ℓ c) (Icc x y) ↔ (0 : ℝ) ∉ Ioo x y := by
  constructor
  · rintro hi ⟨hx, hy⟩
    let t := min (-x) y
    have ht : 0 < t := lt_min (neg_pos.mpr hx) hy
    have h₁ : -t ∈ Icc x y :=
      ⟨le_neg.mpr (min_le_left _ _), (neg_neg_of_pos ht).le.trans hy.le⟩
    have h₂ : t ∈ Icc x y := ⟨hx.le.trans ht.le, min_le_right _ _⟩
    exact ((neg_neg_of_pos ht).trans ht).ne (hi h₁ h₂ (family_even ℓ c t))
  · intro h
    rcases le_or_gt 0 x with hx | hx
    · exact (family_strictMono_right hℓ c).injOn.mono fun _ hz ↦ hx.trans hz.1
    · have hy : y ≤ 0 := le_of_not_gt fun h' ↦ h ⟨hx, h'⟩
      exact (family_strictAnti_left hℓ c).injOn.mono fun _ hz ↦ hz.2.trans hy

/-- The two branches may be restricted to any nondegenerate interval. -/
def familyCuts (hℓ : 1 < ℓ) (c : ℝ) (hab : a < b) : LapCuts (family ℓ c) a b where
  nondegenerate := hab
  continuous := (continuous_family hℓ c).continuousOn
  cuts := if (0 : ℝ) ∈ Ioo a b then {0} else ∅
  inside := by split <;> simp_all
  criterion := by
    intro x y hx hy
    rw [family_injOn_iff hℓ]
    split
    · simp
    · next h =>
      have h' : (0 : ℝ) ∉ Ioo x y := fun h' ↦ h (Ioo_subset_Ioo hx hy h')
      simp [h']

/-- A `true` entry records a negative iterate. We assign zero to the
nonnegative branch. At first visits the recorded entries are all
strict signs. -/
def signWord (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Fin n → Bool :=
  fun i ↦ decide (f^[i.val] x < 0)

theorem signWord_eq_iff {f g : ℝ → ℝ} :
    signWord f n x = signWord g n y ↔
      ∀ i < n, (f^[i] x < 0 ↔ g^[i] y < 0) := by
  constructor
  · intro h i hi
    exact decide_eq_decide.mp (congrFun h ⟨i, hi⟩)
  · intro h
    exact funext fun i ↦ decide_eq_decide.mpr (h i i.isLt)

theorem family_injOn_of_same_sign (hℓ : 1 < ℓ) (c : ℝ)
    (h : x < 0 ↔ y < 0) : InjOn (family ℓ c) (uIcc x y) := by
  rcases le_total x y with hxy | hxy
  · rw [uIcc_of_le hxy, family_injOn_iff hℓ]
    exact fun hz ↦ hz.2.not_ge (h.mp hz.1).le
  · rw [uIcc_of_ge hxy, family_injOn_iff hℓ]
    exact fun hz ↦ hz.2.not_ge (h.mpr hz.1).le

/-- A branch indexed by the signs through time `n-1` is injective
under the iterate at time `n`. This needs no boundedness assumption. -/
theorem injOn_of_signWord (hℓ : 1 < ℓ)
    (h : signWord (family ℓ c) n x = signWord (family ℓ c) n y) :
    InjOn ((family ℓ c)^[n]) (uIcc x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := signWord_eq_iff.mp h
    have hi := ih (signWord_eq_iff.mpr fun i hi ↦ hs i (Nat.lt_succ_of_lt hi))
    rw [iterate_succ', hi.comp_iff,
      image_uIcc_of_injOn ((continuous_family hℓ c).iterate n).continuousOn hi]
    exact family_injOn_of_same_sign hℓ c (hs n (Nat.lt_succ_self _))

/-- A visit to a prescribed point, together with the previous signs,
determines the initial point uniquely. -/
theorem eq_of_signWord (hℓ : 1 < ℓ)
    (h : signWord (family ℓ c) n x = signWord (family ℓ c) n y)
    (he : (family ℓ c)^[n] x = (family ℓ c)^[n] y) : x = y :=
  injOn_of_signWord hℓ h left_mem_uIcc right_mem_uIcc he

/-- First visits from a specified subset of the line. Taking this set
to be `K ℓ c` gives the counts in the formula in Section 2. -/
def firstVisits (ℓ c : ℝ) (s : Set ℝ) (n : ℕ) : Set ℝ :=
  {x ∈ s | FirstHit (family ℓ c) x n}

theorem firstVisits_finite (hℓ : 1 < ℓ) (c : ℝ) (s : Set ℝ) (n : ℕ) :
    (firstVisits ℓ c s n).Finite := by
  have hi : InjOn (signWord (family ℓ c) n) (firstVisits ℓ c s n) :=
    fun _ hx _ hy h ↦ eq_of_signWord hℓ h (hx.2.hit.trans hy.2.hit.symm)
  exact finite_univ.of_injOn (mapsTo_univ _ _) hi

/-- A cut appears exactly when the orbit reaches zero before time
`n`, provided zero is an interior point of the invariant interval. -/
theorem mem_family_iterate_cuts (hℓ : 1 < ℓ) (h₀ : (0 : ℝ) ∈ Ioo a b)
    (hf : MapsTo (family ℓ c) (Icc a b) (Icc a b)) (n : ℕ) :
    x ∈ ((familyCuts hℓ c (h₀.1.trans h₀.2)).iterate hf n).cuts ↔
      x ∈ Ioo a b ∧ ∃ j < n, (family ℓ c)^[j] x = 0 := by
  rw [LapCuts.mem_iterate_cuts]
  simp [familyCuts, h₀]

/-- New cuts at the next iterate are precisely first visits at the
current time. This equality does not count a repeated return as a new
cut. -/
theorem family_cuts_succ (hℓ : 1 < ℓ) (h₀ : (0 : ℝ) ∈ Ioo a b)
    (hf : MapsTo (family ℓ c) (Icc a b) (Icc a b)) (n : ℕ) :
    let p := familyCuts hℓ c (h₀.1.trans h₀.2)
    ((p.iterate hf (n+1)).cuts : Set ℝ) =
      ((p.iterate hf n).cuts : Set ℝ) ∪ firstVisits ℓ c (Ioo a b) n := by
  intro p
  ext x
  dsimp only [p]
  rw [mem_union, Finset.mem_coe, Finset.mem_coe,
    mem_family_iterate_cuts hℓ h₀, mem_family_iterate_cuts hℓ h₀]
  constructor
  · rintro ⟨hx, j, hj, h⟩
    by_cases ha : ∃ i < n, (family ℓ c)^[i] x = 0
    · exact Or.inl ⟨hx, ha⟩
    · have he : j = n := le_antisymm (Nat.le_of_lt_succ hj)
        (le_of_not_gt fun hj' ↦ ha ⟨j, hj', h⟩)
      exact Or.inr ⟨hx, he ▸ h, fun i hi he ↦ ha ⟨i, hi, he⟩⟩
  · rintro (⟨hx, j, hj, h⟩ | ⟨hx, h⟩)
    · exact ⟨hx, j, Nat.lt_succ_of_lt hj, h⟩
    · exact ⟨hx, n, Nat.lt_succ_self _, h.hit⟩

theorem lapCount_succ_firstVisits (hℓ : 1 < ℓ) (h₀ : (0 : ℝ) ∈ Ioo a b)
    (hf : MapsTo (family ℓ c) (Icc a b) (Icc a b)) (n : ℕ) :
    lapCount (family ℓ c) (Icc a b) (n+1) =
      lapCount (family ℓ c) (Icc a b) n + (firstVisits ℓ c (Ioo a b) n).ncard := by
  let p := familyCuts hℓ c (h₀.1.trans h₀.2)
  have hd : Disjoint ((p.iterate hf n).cuts : Set ℝ) (firstVisits ℓ c (Ioo a b) n) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨_, j, hj, he⟩ := (mem_family_iterate_cuts hℓ h₀ hf n).mp hx
    exact hx'.2.avoids j hj he
  have hcard := congrArg Set.ncard (family_cuts_succ hℓ h₀ hf n)
  rw [ncard_union_eq hd (Finset.finite_toSet _) (firstVisits_finite hℓ _ _ _),
    ncard_coe_finset, ncard_coe_finset] at hcard
  rw [p.lapCount_eq hf, p.lapCount_eq hf, hcard, Nat.add_right_comm]

theorem lapCount_zero (hℓ : 1 < ℓ) (hab : a < b)
    (hf : MapsTo (family ℓ c) (Icc a b) (Icc a b)) :
    lapCount (family ℓ c) (Icc a b) 0 = 1 := by
  rw [(familyCuts hℓ c hab).lapCount_eq hf]
  simp [LapCuts.iterate, LapCuts.identity]

/-- This formula also applies on smaller invariant intervals. Only
interior points create new laps. -/
theorem lapCount_interval_eq (hℓ : 1 < ℓ) (h₀ : (0 : ℝ) ∈ Ioo a b)
    (hf : MapsTo (family ℓ c) (Icc a b) (Icc a b)) (n : ℕ) :
    lapCount (family ℓ c) (Icc a b) n =
      1 + ∑ j ∈ Finset.range n, (firstVisits ℓ c (Ioo a b) j).ncard := by
  induction n with
  | zero => simp [lapCount_zero hℓ (h₀.1.trans h₀.2) hf]
  | succ n ih =>
    rw [lapCount_succ_firstVisits hℓ h₀ hf, ih, Finset.sum_range_succ, add_assoc]

end RealPowers
