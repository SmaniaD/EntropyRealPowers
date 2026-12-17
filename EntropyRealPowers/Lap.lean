import EntropyRealPowers.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counting maximal intervals of strict monotonicity

A lap is a maximal interval on which a map is strictly monotone. To
compute the number of laps it is convenient to specify the interior
endpoints at which we cut the interval. We verify that this procedure
counts the laps themselves. In particular, a list with an unnecessary
cut would give a wrong count and cannot satisfy `LapCuts.criterion`.

The criterion is phrased using injectivity on closed intervals. It is
well suited to iteration. If two points have the same image at one
step, none of the later iterates can distinguish them.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The monotonicity can have either orientation. We include all
subintervals in the definition, without assuming the interval closed. -/
def MonotonePiece (g : ℝ → ℝ) (s J : Set ℝ) : Prop :=
  J ⊆ s ∧ J.OrdConnected ∧ (StrictMonoOn g J ∨ StrictAntiOn g J)

/-- The set of laps, ordered by inclusion in the maximality condition. -/
def laps (g : ℝ → ℝ) (s : Set ℝ) : Set (Set ℝ) :=
  {J | Maximal (MonotonePiece g s) J}

/-- We use the number of laps only after proving that there are
finitely many. At time zero the iterate is the identity. -/
def lapCount (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) : ℕ :=
  (laps (f^[n]) s).ncard

/-- A finite partition into laps is specified by its interior cuts. An
interval is a piece of one lap exactly when it has no cut in its
*interior*. The endpoints of adjacent laps are shared. -/
structure LapCuts (g : ℝ → ℝ) (a b : ℝ) where
  nondegenerate : a < b
  continuous : ContinuousOn g (Icc a b)
  cuts : Finset ℝ
  inside : ∀ z ∈ cuts, z ∈ Ioo a b
  criterion : ∀ {x y : ℝ}, a ≤ x → y ≤ b →
    (InjOn g (Icc x y) ↔ ∀ z ∈ cuts, z ∉ Ioo x y)

variable {g f : ℝ → ℝ} {a b d e x y : ℝ} {J : Set ℝ}

theorem MonotonePiece.injOn {s : Set ℝ} (h : MonotonePiece g s J) :
    InjOn g J := h.2.2.elim StrictMonoOn.injOn StrictAntiOn.injOn

namespace LapCuts

variable (p : LapCuts g a b)

/-- Add the left endpoint to obtain one starting point per lap. -/
def starts := insert a p.cuts

theorem card_starts : p.starts.card = p.cuts.card + 1 :=
  Finset.card_insert_of_notMem fun h ↦ (p.inside _ h).1.false

theorem start_mem (hd : d ∈ p.starts) : d ∈ Ico a b := by
  rcases Finset.mem_insert.mp hd with rfl | h
  · exact ⟨le_rfl, p.nondegenerate⟩
  · exact ⟨(p.inside d h).1.le, (p.inside d h).2⟩

/-- The next endpoint to the right of `d`. The extra candidate `b` is
needed when there are no cuts after `d`. -/
def right (d : ℝ) :=
  (insert b (p.cuts.filter (d < ·))).min' (Finset.insert_nonempty _ _)

def gap (d : ℝ) := Icc d (p.right d)

theorem lt_right (hd : d ∈ p.starts) : d < p.right d := by
  apply (Finset.lt_min'_iff _ _).mpr
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact (p.start_mem hd).2
  · exact (Finset.mem_filter.mp h).2

theorem right_le (d : ℝ) : p.right d ≤ b :=
  Finset.min'_le _ b (Finset.mem_insert_self _ _)

theorem right_le_cut (he : e ∈ p.cuts) (h : d < e) : p.right d ≤ e :=
  Finset.min'_le _ e (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he, h⟩))

theorem right_le_start (hd : d ∈ p.starts) (he : e ∈ p.starts)
    (h : d < e) : p.right d ≤ e := by
  rcases Finset.mem_insert.mp he with rfl | he
  · exact ((p.start_mem hd).1.not_gt h).elim
  · exact p.right_le_cut he h

theorem gap_subset (hd : d ∈ p.starts) : p.gap d ⊆ Icc a b :=
  Icc_subset_Icc (p.start_mem hd).1 (p.right_le _)

theorem injOn_gap (hd : d ∈ p.starts) : InjOn g (p.gap d) := by
  refine (p.criterion (p.start_mem hd).1 (p.right_le d)).mpr ?_
  exact fun z hz h ↦ h.2.not_ge (p.right_le_cut hz h.1)

theorem piece_gap (hd : d ∈ p.starts) : MonotonePiece g (Icc a b) (p.gap d) :=
  ⟨p.gap_subset hd, ordConnected_Icc,
    (p.continuous.mono (p.gap_subset hd)).strictMonoOn_of_injOn_Icc'
      (p.lt_right hd).le (p.injOn_gap hd)⟩

/-- Different gaps can intersect only at a common endpoint. In
particular, inclusion forces equality of their left endpoints. -/
theorem eq_of_gap_subset (hd : d ∈ p.starts) (he : e ∈ p.starts)
    (h : p.gap d ⊆ p.gap e) : d = e := by
  obtain ⟨hed, hr⟩ := (Icc_subset_Icc_iff (p.lt_right hd).le).mp h
  exact le_antisymm (le_of_not_gt fun h' ↦
    (p.lt_right hd).not_ge (hr.trans (p.right_le_start he hd h'))) hed

/-- Every monotone piece lies in a gap. Take the last starting point
which is a lower bound for the piece. If the piece extended past the
next cut, there would be points on both sides of this cut. -/
theorem exists_gap_of_piece (h : MonotonePiece g (Icc a b) J) :
    ∃ d ∈ p.starts, J ⊆ p.gap d := by
  classical
  let s := p.starts.filter (fun t ↦ ∀ x ∈ J, t ≤ x)
  have ha : a ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, fun x hx ↦ (h.1 hx).1⟩
  let d := s.max' ⟨a, ha⟩
  have hd : d ∈ s := Finset.max'_mem _ _
  obtain ⟨hd', hlo⟩ := Finset.mem_filter.mp hd
  refine ⟨d, hd', fun x hx ↦ ⟨hlo x hx, ?_⟩⟩
  rcases Finset.mem_insert.mp (show p.right d ∈ insert b (p.cuts.filter (d < ·))
    from Finset.min'_mem _ _) with hlast | hc
  · exact (h.1 hx).2.trans_eq hlast.symm
  obtain ⟨hcut, hdc⟩ := Finset.mem_filter.mp hc
  by_contra! hcx
  have hs : p.right d ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hcut, ?_⟩
    intro y hy
    by_contra! hyc
    have hinj := h.injOn.mono (h.2.1.out hy hx)
    exact (p.criterion (h.1 hy).1 (h.1 hx).2).mp hinj _ hcut ⟨hyc, hcx⟩
  exact hdc.not_ge (Finset.le_max' _ _ hs)

theorem exists_gap (hx : x ∈ Icc a b) : ∃ d ∈ p.starts, x ∈ p.gap d := by
  obtain ⟨d, hd, hs⟩ := p.exists_gap_of_piece (J := {x})
    ⟨singleton_subset_iff.mpr hx, ordConnected_singleton,
      Or.inl (Set.Subsingleton.strictMonoOn g subsingleton_singleton)⟩
  exact ⟨d, hd, hs rfl⟩

theorem gap_mem_laps (hd : d ∈ p.starts) : p.gap d ∈ laps g (Icc a b) := by
  refine ⟨p.piece_gap hd, ?_⟩
  intro J hJ h
  obtain ⟨e, he, hs⟩ := p.exists_gap_of_piece hJ
  have hde := p.eq_of_gap_subset hd he (Subset.trans h hs)
  exact hde.symm ▸ hs

theorem laps_eq : laps g (Icc a b) = p.gap '' (p.starts : Set ℝ) := by
  ext J
  constructor
  · intro h
    obtain ⟨d, hd, hs⟩ := p.exists_gap_of_piece (Maximal.prop h)
    exact ⟨d, hd, (Maximal.eq_of_le h (p.piece_gap hd) hs).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact p.gap_mem_laps hd

include p in
theorem finite_laps : (laps g (Icc a b)).Finite := by
  rw [p.laps_eq]
  exact (Finset.finite_toSet _).image _

theorem ncard_laps : (laps g (Icc a b)).ncard = p.cuts.card + 1 := by
  have hinj : InjOn p.gap (p.starts : Set ℝ) :=
    fun _ hd _ he h ↦ p.eq_of_gap_subset hd he (le_of_eq h)
  rw [p.laps_eq, hinj.ncard_image, ncard_coe_finset, p.card_starts]

end LapCuts

end RealPowers
