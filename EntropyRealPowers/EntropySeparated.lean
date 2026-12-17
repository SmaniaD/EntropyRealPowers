import EntropyRealPowers.Basic
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Separated sets and topological entropy

We compare exactly the separated sets used in the article with
Mathlib's entropy defined by covers. The scales in these definitions
are slightly different. Disjoint open dynamical balls of radius
`ε / 2` suffice for the upper estimate on the size of a separated set.
For the converse we use open balls of radius `ε` centered at a
separated set of maximum size.

In particular the entropy in the final statement refers to Mathlib's
topological entropy on the given compact invariant set. We adopt the
value zero on the empty set.
-/

open Function Set Filter Topology Dynamics ExpGrowth
open scoped ENNReal
noncomputable section

namespace RealPowers

/-- Topological entropy, with the convention of the article for the
empty set. On nonempty sets this is `Dynamics.coverEntropy`. -/
def topEntropy (f : ℝ → ℝ) (s : Set ℝ) : EReal := max 0 (coverEntropy f s)

/-- A finite set is separated when, for each pair of different points,
some time strictly before `n` distinguishes the points at scale `ε`. -/
def Separated (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (ε : ℝ) (t : Finset ℝ) : Prop :=
  (t : Set ℝ) ⊆ s ∧ (t : Set ℝ).Pairwise fun x y ↦
    ∃ i < n, ε ≤ dist (f^[i] x) (f^[i] y)

/-- The number `N_n(f, ε)`. We prove below that this supremum is a
maximum on compact invariant sets. -/
def separatedCount (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (ε : ℝ) : ℕ :=
  sSup {k | ∃ t : Finset ℝ, Separated f s n ε t ∧ t.card = k}

/-- The small entourage associated to a positive real number. -/
def distRel (ε : ℝ) : SetRel ℝ ℝ := {p | dist p.1 p.2 < ε}

variable {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ} {ε : ℝ} {t : Finset ℝ}

theorem topEntropy_eq (f : ℝ → ℝ) (hs : s.Nonempty) :
    topEntropy f s = coverEntropy f s :=
  max_eq_right (coverEntropy_nonneg f hs)

@[simp] theorem topEntropy_empty (f : ℝ → ℝ) : topEntropy f ∅ = 0 := by
  simp [topEntropy]

theorem topEntropy_nonneg (f : ℝ → ℝ) (s : Set ℝ) : 0 ≤ topEntropy f s :=
  le_max_left _ _

theorem topEntropy_mono (f : ℝ → ℝ) : Monotone (topEntropy f) :=
  fun _ _ h ↦ max_le_max le_rfl (coverEntropy_monotone f h)

theorem Separated.isDynNetIn (ht : Separated f s n ε t) :
    IsDynNetIn f s (distRel (ε / 2)) n t := by
  refine ⟨ht.1, fun x hx y hy hxy ↦ disjoint_left.mpr ?_⟩
  intro z hxz hyz
  obtain ⟨j, hj, he⟩ := ht.2 hx hy hxy
  have hx' : dist (f^[j] x) (f^[j] z) < ε / 2 :=
    mem_ball_dynEntourage.mp hxz j hj
  have hy' : dist (f^[j] y) (f^[j] z) < ε / 2 :=
    mem_ball_dynEntourage.mp hyz j hj
  linarith [dist_triangle_right (f^[j] x) (f^[j] y) (f^[j] z)]

theorem bddAbove_separated (hs : IsCompact s) (hf : MapsTo f s s)
    (n : ℕ) (he : 0 < ε) :
    BddAbove {k | ∃ t : Finset ℝ, Separated f s n ε t ∧ t.card = k} := by
  obtain ⟨u, hu, _⟩ := (coverMincard_finite_iff f s (distRel (ε / 2)) n).mp
    (coverMincard_finite_of_isCompact_invariant hs hf (Metric.dist_mem_uniformity (half_pos he)) n)
  refine ⟨u.card, ?_⟩
  rintro k ⟨t, ht, rfl⟩
  exact ht.isDynNetIn.card_le_card_of_isDynCoverOf hu

theorem Separated.card_le (ht : Separated f s n ε t) (hs : IsCompact s)
    (hf : MapsTo f s s) (he : 0 < ε) : t.card ≤ separatedCount f s n ε :=
  le_csSup (bddAbove_separated hs hf n he) ⟨t, ht, rfl⟩

theorem exists_max_separated (hs : IsCompact s) (hf : MapsTo f s s)
    (n : ℕ) (he : 0 < ε) :
    ∃ t : Finset ℝ, Separated f s n ε t ∧ t.card = separatedCount f s n ε := by
  have h₀ : Separated f s n ε ∅ := by simp [Separated]
  exact Nat.sSup_mem (s := {k | ∃ t : Finset ℝ, Separated f s n ε t ∧ t.card = k})
    ⟨_, ∅, h₀, rfl⟩ (bddAbove_separated hs hf n he)

/-- If a point were not covered, we could add it to the separated set. -/
theorem exists_separated_cover (hs : IsCompact s) (hf : MapsTo f s s)
    (n : ℕ) (he : 0 < ε) :
    ∃ t : Finset ℝ, Separated f s n ε t ∧ t.card = separatedCount f s n ε ∧
      ∀ x ∈ s, ∃ y ∈ t, ∀ j < n, dist (f^[j] x) (f^[j] y) < ε := by
  obtain ⟨t, ht, hcard⟩ := exists_max_separated hs hf n he
  refine ⟨t, ht, hcard, ?_⟩
  intro x hx
  by_contra! h
  have hxt : x ∉ t := by
    intro h'
    obtain ⟨j, _, hed⟩ := h x h'
    rw [dist_self] at hed
    exact he.not_ge hed
  have hins : Separated f s n ε (insert x t) := by
    rw [Separated, Finset.coe_insert]
    refine ⟨insert_subset hx ht.1, ht.2.insert ?_⟩
    intro y hy _
    obtain ⟨j, hj, hed⟩ := h y hy
    exact ⟨⟨j, hj, hed⟩, ⟨j, hj, by rwa [dist_comm]⟩⟩
  have hmore := hins.card_le hs hf he
  rw [Finset.card_insert_of_notMem hxt, hcard] at hmore
  exact Nat.not_succ_le_self _ hmore

/-- For each fixed positive scale we compare the two counting functions
before taking logarithms. -/
theorem separated_sandwich (hs : IsCompact s) (hf : MapsTo f s s)
    (n : ℕ) (he : 0 < ε) :
    coverMincard f s (distRel ε) n ≤ separatedCount f s n ε ∧
    ↑(separatedCount f s n ε) ≤ coverMincard f s (distRel (ε / 2)) n := by
  obtain ⟨t, ht, hcard, hcover⟩ := exists_separated_cover hs hf n he
  rw [← hcard]
  have hc : IsDynCoverOf f s (distRel ε) n t := by
    intro x hx
    obtain ⟨y, hy, hp⟩ := hcover x hx
    exact ⟨y, hy, mem_dynEntourage.mpr hp⟩
  exact ⟨hc.coverMincard_le_card,
    ht.isDynNetIn.card_le_netMaxcard.trans (netMaxcard_le_coverMincard _ _ _)⟩

/-- The exponential growth rate at a prescribed scale, with the upper
limit of the normalized logarithms. -/
def separatedGrowth (f : ℝ → ℝ) (s : Set ℝ) (ε : ℝ) : EReal :=
  expGrowthSup fun n ↦ (separatedCount f s n ε : ℝ≥0∞)

theorem coverEntropy_eq_separated (hs : IsCompact s) (hf : MapsTo f s s) :
    coverEntropy f s = ⨆ ε > 0, separatedGrowth f s ε := by
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  apply le_antisymm
  · refine iSup₂_le fun ε he ↦ le_iSup₂_of_le ε he ?_
    apply expGrowthSup_monotone
    intro n
    simpa only [ENat.toENNReal_coe] using!
      ENat.toENNReal_mono (separated_sandwich hs hf n he).1
  · refine iSup₂_le fun ε he ↦ le_iSup₂_of_le (ε / 2) (half_pos he) ?_
    apply expGrowthSup_monotone
    intro n
    simpa only [ENat.toENNReal_coe] using!
      ENat.toENNReal_mono (separated_sandwich hs hf n he).2

theorem topEntropy_eq_separated (hs : IsCompact s) (hne : s.Nonempty)
    (hf : MapsTo f s s) : topEntropy f s = ⨆ ε > 0, separatedGrowth f s ε :=
  (topEntropy_eq f hne).trans (coverEntropy_eq_separated hs hf)

end RealPowers
