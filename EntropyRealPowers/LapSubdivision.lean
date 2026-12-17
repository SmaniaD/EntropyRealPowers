import EntropyRealPowers.EntropyLap

/-!
# Removing redundant cuts of an interval map

A subdivision into pieces of strict monotonicity may contain unnecessary
cuts. We choose one with as few cuts as possible. If a continuous map
is injective on a neighborhood of a cut, the pieces on its two sides
have the same orientation. They can then be joined, contradicting
minimality.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {g : ℝ → ℝ} {a b x y z u v : ℝ}

/-- A subdivision requires strict monotonicity on each closed piece.
For example, the identity has a subdivision with any finite set of
interior cuts. -/
def IsSubdivision (g : ℝ → ℝ) (a b : ℝ) (s : Finset ℝ) : Prop :=
  ∀ x y : ℝ, a ≤ x → y ≤ b → (∀ z ∈ s, z ∉ Ioo x y) →
    StrictMonoOn g (Icc x y) ∨ StrictAntiOn g (Icc x y)

/-- Piecewise strict monotonicity with finitely many pieces. -/
def PiecewiseStrictMonotone (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ s : Finset ℝ, (∀ z ∈ s, z ∈ Ioo a b) ∧ IsSubdivision g a b s

/-- We allow any linearly ordered target to handle a decreasing branch
by reversing the order of that target. -/
private theorem join_increasing {δ : Type*} [LinearOrder δ] {G : ℝ → δ}
    (hxz : x < z) (hzy : z < y) (huz : u < z) (hzv : z < v)
    (hl : StrictMonoOn G (Icc x z) ∨ StrictAntiOn G (Icc x z))
    (hr : StrictMonoOn G (Icc z y) ∨ StrictAntiOn G (Icc z y))
    (hm : StrictMonoOn G (Icc u v)) : StrictMonoOn G (Icc x y) := by
  have hleft : StrictMonoOn G (Icc x z) := by
    apply hl.resolve_right
    intro ha
    have hw := max_lt hxz huz
    have h₁ := hm (show max x u ∈ Icc u v from
      ⟨le_max_right _ _, (hw.trans hzv).le⟩) ⟨huz.le, hzv.le⟩ hw
    exact h₁.not_gt (ha ⟨le_max_left _ _, hw.le⟩ ⟨hxz.le, le_rfl⟩ hw)
  have hright : StrictMonoOn G (Icc z y) := by
    apply hr.resolve_right
    intro ha
    have hw := lt_min hzy hzv
    have h₁ := hm ⟨huz.le, hzv.le⟩ (show min y v ∈ Icc u v from
      ⟨(huz.trans hw).le, min_le_right _ _⟩) hw
    exact h₁.not_gt (ha ⟨le_rfl, hzy.le⟩ ⟨hw.le, min_le_left _ _⟩ hw)
  intro r hr t ht hrt
  rcases le_or_gt t z with h | h
  · exact hleft ⟨hr.1, hrt.le.trans h⟩ ⟨ht.1, h⟩ hrt
  rcases le_or_gt z r with h' | h'
  · exact hright ⟨h', hr.2⟩ ⟨h.le, ht.2⟩ hrt
  · exact (hleft ⟨hr.1, h'.le⟩ ⟨hxz.le, le_rfl⟩ h').trans
      (hright ⟨le_rfl, hzy.le⟩ ⟨h.le, ht.2⟩ h)

/-- Strict monotonicity across a cut lets us erase it. -/
theorem IsSubdivision.erase {s : Finset ℝ} (hs : IsSubdivision g a b s)
    (huz : u < z) (hzv : z < v)
    (hm : StrictMonoOn g (Icc u v) ∨ StrictAntiOn g (Icc u v)) :
    IsSubdivision g a b (s.erase z) := by
  intro x y hx hy h
  by_cases hz : z ∈ Ioo x y
  · have hl := hs x z hx (hz.2.le.trans hy) fun w hw hw' ↦
      h w (Finset.mem_erase.mpr ⟨hw'.2.ne, hw⟩) ⟨hw'.1, hw'.2.trans hz.2⟩
    have hr := hs z y (hx.trans hz.1.le) hy fun w hw hw' ↦
      h w (Finset.mem_erase.mpr ⟨hw'.1.ne', hw⟩) ⟨hz.1.trans hw'.1, hw'.2⟩
    rcases hm with h' | h'
    · exact .inl (join_increasing hz.1 hz.2 huz hzv hl hr h')
    · have hl' := hl.symm.imp StrictAntiOn.dual_right StrictMonoOn.dual_right
      have hr' := hr.symm.imp StrictAntiOn.dual_right StrictMonoOn.dual_right
      exact .inr (join_increasing hz.1 hz.2 huz hzv hl' hr' h'.dual_right)
  · apply hs x y hx hy
    intro w hw hw'
    exact h w (Finset.mem_erase.mpr ⟨fun e ↦ hz (e ▸ hw'), hw⟩) hw'

/-- A continuous piecewise strictly monotone map admits a partition
with exactly the necessary cuts. -/
theorem PiecewiseStrictMonotone.exists_lapCuts (hp : PiecewiseStrictMonotone g a b)
    (hab : a < b) (hc : ContinuousOn g (Icc a b)) : Nonempty (LapCuts g a b) := by
  classical
  obtain ⟨s, hs, h⟩ := hp
  let F := s.powerset.filter (IsSubdivision g a b)
  have hsF : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, h⟩
  obtain ⟨t, ht, hmin⟩ := F.exists_min_image Finset.card ⟨s, hsF⟩
  obtain ⟨ht', hsub⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp ht'
  refine ⟨⟨hab, hc, t, fun z hz ↦ hs z (hts hz), ?_⟩⟩
  intro x y hx hy
  constructor
  · intro hi z hz hz'
    have hm := (hc.mono (Icc_subset_Icc hx hy)).strictMonoOn_of_injOn_Icc'
      (hz'.1.trans hz'.2).le hi
    have he : t.erase z ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z t).trans hts),
       hsub.erase hz'.1 hz'.2 hm⟩
    exact (Finset.card_erase_lt_of_mem hz).not_ge (hmin _ he)
  · intro hnone
    exact (hsub x y hx hy hnone).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Proposition 2.2 beginning with an arbitrary finite subdivision,
before any redundant cuts have been removed. -/
theorem PiecewiseStrictMonotone.entropy_and_laps (hp : PiecewiseStrictMonotone g a b)
    (hab : a < b) (hc : ContinuousOn g (Icc a b)) (hf : MapsTo g (Icc a b) (Icc a b)) :
    (∀ n : ℕ, (laps (g^[n]) (Icc a b)).Finite) ∧
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → (separatedCount g (Icc a b) n ε : ℝ) ≤
      lapCount g (Icc a b) n * (1 + n * (b - a) / ε)) ∧
    (∀ q : ℕ, 0 < q → ∃ ε > (0 : ℝ), ∀ n : ℕ, lapCount g (Icc a b) n ≤
      2 ^ ⌈(n : ℝ) / q⌉₊ * separatedCount g (Icc a b) n ε) ∧
    Dynamics.coverEntropy g (Icc a b) = countGrowth (lapCount g (Icc a b)) := by
  obtain ⟨p⟩ := hp.exists_lapCuts hab hc
  exact ⟨fun n ↦ (p.iterate hf n).finite_laps, fun n _ ↦ p.separatedCount_le hf n,
    fun _ ↦ p.lapCount_le hf, p.coverEntropy_eq_lapGrowth hf⟩

end RealPowers
