import EntropyRealPowers.Lap

/-!
# Cuts of an iterate

We prove the rule for composing partitions and apply it by induction.
The interior endpoints for the composition are exactly the old cuts
and the interior preimages of the new cuts. A union is needed here.
A preimage may already be an old cut.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {g f : ℝ → ℝ} {a b x y : ℝ}

/-- An equality at time `j` persists at all later times. -/
theorem injOn_of_iterate_injOn {n j : ℕ} {s : Set ℝ} (h : InjOn (f^[n]) s)
    (hj : j ≤ n) : InjOn (f^[j]) s := by
  rw [← Nat.sub_add_cancel hj, iterate_add] at h
  exact h.of_comp

/-- The two image formulas allow for both orientations. We need the
closed interval to test injectivity of the composition and the open
interval to locate its cuts. -/
theorem images_of_injOn_Icc (hxy : x ≤ y) (hc : ContinuousOn g (Icc x y))
    (hi : InjOn g (Icc x y)) :
    g '' Icc x y = uIcc (g x) (g y) ∧ g '' Ioo x y = uIoo (g x) (g y) := by
  have hx := left_mem_Icc.mpr hxy
  have hy := right_mem_Icc.mpr hxy
  rcases hc.strictMonoOn_of_injOn_Icc' hxy hi with hm | hm
  · have h := hm.monotoneOn hx hy hxy
    rw [uIcc_of_le h, uIoo_of_le h]
    refine ⟨hc.image_Icc_of_monotoneOn hxy hm.monotoneOn,
      Subset.antisymm ?_ (intermediate_value_Ioo hxy hc)⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' := Ioo_subset_Icc_self hz
    exact ⟨hm hx hz' hz.1, hm hz' hy hz.2⟩
  · have h := hm.antitoneOn hx hy hxy
    rw [uIcc_of_ge h, uIoo_of_ge h]
    refine ⟨hc.image_Icc_of_antitoneOn hxy hm.antitoneOn,
      Subset.antisymm ?_ (intermediate_value_Ioo' hxy hc)⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' := Ioo_subset_Icc_self hz
    exact ⟨hm hz' hy hz.2, hm hx hz' hz.1⟩

theorem image_uIcc_of_injOn (hc : ContinuousOn g (uIcc x y))
    (hi : InjOn g (uIcc x y)) : g '' uIcc x y = uIcc (g x) (g y) := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at hc hi ⊢
    exact (images_of_injOn_Icc h hc hi).1
  · rw [uIcc_of_ge h] at hc hi ⊢
    rw [uIcc_comm]
    exact (images_of_injOn_Icc h hc hi).1

namespace LapCuts

variable (p : LapCuts g a b)

include p in
/-- Each lap contributes at most one preimage of a given point. -/
theorem finite_preimage {s : Set ℝ} (hs : s.Finite) :
    (Ioo a b ∩ g ⁻¹' s).Finite := by
  have h : (⋃ d ∈ (p.starts : Set ℝ), p.gap d ∩ g ⁻¹' s).Finite := by
    apply (Finset.finite_toSet _).biUnion
    intro d hd
    have hsub : g '' (p.gap d ∩ g ⁻¹' s) ⊆ s := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    exact (hs.subset hsub).of_finite_image ((p.injOn_gap hd).mono inter_subset_left)
  apply h.subset
  rintro x ⟨hx, hg⟩
  obtain ⟨d, hd, hd'⟩ := p.exists_gap (Ioo_subset_Icc_self hx)
  exact mem_biUnion hd ⟨hd', hg⟩

theorem criterion_uIcc (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    InjOn g (uIcc x y) ↔ ∀ z ∈ p.cuts, z ∉ uIoo x y := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h, uIoo_of_le h]
    exact p.criterion hx.1 hy.2
  · rw [uIcc_of_ge h, uIoo_of_ge h]
    exact p.criterion hy.1 hx.2

variable (r : LapCuts f a b)

def compCuts : Finset ℝ :=
  p.cuts ∪ (p.finite_preimage (Finset.finite_toSet r.cuts)).toFinset

theorem mem_compCuts {z : ℝ} : z ∈ p.compCuts r ↔
    z ∈ p.cuts ∨ z ∈ Ioo a b ∧ g z ∈ r.cuts := by
  simp [compCuts]

theorem criterion_comp (hg : MapsTo g (Icc a b) (Icc a b))
    (hx : a ≤ x) (hy : y ≤ b) :
    InjOn (f ∘ g) (Icc x y) ↔ ∀ z ∈ p.compCuts r, z ∉ Ioo x y := by
  rcases le_or_gt x y with hxy | hxy
  · have hs := Icc_subset_Icc hx hy
    have h₁ := hg (hs (left_mem_Icc.mpr hxy))
    have h₂ := hg (hs (right_mem_Icc.mpr hxy))
    have hiff (hi : InjOn g (Icc x y)) :
        InjOn (f ∘ g) (Icc x y) ↔ ∀ t ∈ r.cuts, t ∉ g '' Ioo x y := by
      obtain ⟨hcc, hoo⟩ := images_of_injOn_Icc hxy (p.continuous.mono hs) hi
      rw [hi.comp_iff, hcc, hoo, r.criterion_uIcc h₁ h₂]
    constructor
    · intro h z hz hz'
      rcases (p.mem_compCuts r).mp hz with ho | ⟨_, hn⟩
      · exact (p.criterion hx hy).mp h.of_comp z ho hz'
      · exact (hiff h.of_comp).mp h (g z) hn ⟨z, hz', rfl⟩
    · intro h
      have hi := (p.criterion hx hy).mpr fun z hz ↦ h z ((p.mem_compCuts r).mpr (.inl hz))
      apply (hiff hi).mpr
      rintro t ht ⟨z, hz, rfl⟩
      exact h z ((p.mem_compCuts r).mpr (.inr ⟨Ioo_subset_Ioo hx hy hz, ht⟩)) hz
  · simp [Icc_eq_empty_of_lt hxy, Ioo_eq_empty_of_le hxy.le]

/-- Composition is possible as soon as the first map sends the interval
back into itself. We do not need an invariance assumption on the last map. -/
def comp (hg : MapsTo g (Icc a b) (Icc a b)) : LapCuts (f ∘ g) a b where
  nondegenerate := p.nondegenerate
  continuous := r.continuous.comp p.continuous hg
  cuts := p.compCuts r
  inside z hz := ((p.mem_compCuts r).mp hz).elim (p.inside z) And.left
  criterion := p.criterion_comp r hg

def identity (hab : a < b) : LapCuts id a b where
  nondegenerate := hab
  continuous := continuousOn_id
  cuts := ∅
  inside := by simp
  criterion := by simp

/-- Changing the formula of a map preserves its partition. This allows
us to calculate the cuts without transporting finite sets. -/
def congr {u : ℝ → ℝ} (e : g = u) : LapCuts u a b where
  nondegenerate := p.nondegenerate
  continuous := e ▸ p.continuous
  cuts := p.cuts
  inside := p.inside
  criterion := by rw [← e]; exact fun hx hy ↦ p.criterion hx hy

/-- A partition for every iterate, starting with the interval itself at
time zero. -/
def iterate (hg : MapsTo g (Icc a b) (Icc a b)) : (n : ℕ) → LapCuts (g^[n]) a b
  | 0 => identity p.nondegenerate
  | n+1 => ((iterate hg n).comp p (hg.iterate n)).congr (iterate_succ' _ _).symm

theorem mem_iterate_cuts (hg : MapsTo g (Icc a b) (Icc a b)) (n : ℕ) :
    x ∈ (p.iterate hg n).cuts ↔ x ∈ Ioo a b ∧ ∃ j < n, g^[j] x ∈ p.cuts := by
  induction n with
  | zero => simp [iterate, identity]
  | succ n ih =>
    change x ∈ (p.iterate hg n).compCuts p ↔ _
    rw [mem_compCuts, ih]
    constructor
    · rintro (⟨hx, j, hj, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, j, Nat.lt_succ_of_lt hj, h⟩
      · exact ⟨hx, n, Nat.lt_succ_self _, h⟩
    · rintro ⟨hx, j, hj, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
      · exact Or.inl ⟨hx, j, h', h⟩
      · exact Or.inr ⟨hx, h⟩

theorem lapCount_eq (hg : MapsTo g (Icc a b) (Icc a b)) (n : ℕ) :
    lapCount g (Icc a b) n = (p.iterate hg n).cuts.card + 1 :=
  (p.iterate hg n).ncard_laps

end LapCuts

end RealPowers
