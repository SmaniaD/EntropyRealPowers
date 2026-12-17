import EntropyRealPowers.Schwarzian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Components of sets defined by orbit conditions

A closed set of possible starting points can have many components. We need
two facts about the component through a given point. It is a compact interval
if the set is compact, and neither endpoint has a neighborhood in the set.
This lets us stop a branch precisely when a constraint on an input is met.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Expansion

variable {Y : Set ℝ} {x y : ℝ} {f : ℝ → ℝ}

theorem compact_component (hY : IsCompact Y) (hx : x ∈ Y) :
    IsCompact (connectedComponentIn Y x) := by
  refine hY.of_isClosed_subset ?_ (connectedComponentIn_subset Y x)
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx))
    (closure_minimal (connectedComponentIn_subset Y x) hY.isClosed)

/-- A nonempty compact connected subset of the line is the closed interval
with endpoints its infimum and supremum. -/
theorem interval_eq (hY : IsCompact Y) (hconn : IsPreconnected Y) (hne : Y.Nonempty) :
    Y = Icc (sInf Y) (sSup Y) := by
  apply Subset.antisymm
  · exact fun _ hz ↦ ⟨csInf_le hY.bddBelow hz, le_csSup hY.bddAbove hz⟩
  · exact hconn.ordConnected.out (hY.sInf_mem hne) (hY.sSup_mem hne)

theorem component_mem_nhds (hy : y ∈ connectedComponentIn Y x) (h : Y ∈ 𝓝 y) :
    connectedComponentIn Y x ∈ 𝓝 y := by
  obtain ⟨a, b, hy', hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  rw [connectedComponentIn_eq hy]
  exact mem_of_superset (Ioo_mem_nhds hy'.1 hy'.2)
    (isPreconnected_Ioo.subset_connectedComponentIn hy' hs)

/-- Choose either endpoint according to the sign of a slope `d`. -/
theorem component_endpoint (hY : IsCompact Y) (hx : x ∈ Y) (d : ℝ) :
    ∃ y, uIcc x y ⊆ Y ∧ 0 ≤ d * (y - x) ∧ Y ∉ 𝓝 y := by
  let C := connectedComponentIn Y x
  have hc := compact_component hY hx
  have hx' : x ∈ C := mem_connectedComponentIn hx
  have hi : C.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  rcases le_total 0 d with hd | hd
  · have hy : sSup C ∈ C := hc.sSup_mem ⟨x, hx'⟩
    refine ⟨sSup C, (hi.uIcc_subset hx' hy).trans (connectedComponentIn_subset Y x),
      mul_nonneg hd (sub_nonneg.mpr (le_csSup hc.bddAbove hx')), ?_⟩
    intro h
    obtain ⟨a, b, ht, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (component_mem_nhds hy h)
    obtain ⟨z, hz, hz'⟩ := exists_between ht.2
    exact hz.not_ge (le_csSup hc.bddAbove (hs ⟨ht.1.trans hz, hz'⟩))
  · have hy : sInf C ∈ C := hc.sInf_mem ⟨x, hx'⟩
    refine ⟨sInf C, (hi.uIcc_subset hx' hy).trans (connectedComponentIn_subset Y x),
      mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr (csInf_le hc.bddBelow hx')), ?_⟩
    intro h
    obtain ⟨a, b, ht, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (component_mem_nhds hy h)
    obtain ⟨z, hz, hz'⟩ := exists_between ht.1
    exact hz'.not_ge (csInf_le hc.bddBelow (hs ⟨hz, hz'.trans ht.2⟩))

/-- The `n` inputs to an iterate of a regular map are enough to guarantee
both smoothness and a nonzero derivative of the iterate. -/
theorem regular_iterate {n : ℕ} (h : ∀ i < n, ContDiffAt ℝ 2 f (f^[i] x) ∧
    deriv f (f^[i] x) ≠ 0) :
    ContDiffAt ℝ 2 (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 := by
  induction n with
  | zero => exact ⟨contDiffAt_id, by simp⟩
  | succ n ih =>
    obtain ⟨hc, hd⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨hc', hd'⟩ := ih fun i hi ↦ h i (by omega)
    rw [iterate_succ']
    refine ⟨hc.comp x hc', ?_⟩
    rw [deriv_comp x (hc.differentiableAt (by norm_num)) (hc'.differentiableAt (by norm_num))]
    exact mul_ne_zero hd hd'

/-- If a point survives the first `n` steps, so does the point at time
`k` for the remaining `n-k` steps. -/
theorem inputs_shift {n k m : ℕ} (h : ∀ i < n, f^[i] x ∈ Y) (hkm : k + m ≤ n) :
    ∀ i < m, f^[i] (f^[k] x) ∈ Y := by
  intro i hi
  rw [← iterate_add_apply]
  exact h _ (by omega)

/-- First `n` inputs in `Y`. -/
def inputs (f : ℝ → ℝ) (Y : Set ℝ) (n : ℕ) : Set ℝ :=
  {x | ∀ i < n, f^[i] x ∈ Y}

theorem inputs_compact (hf : Continuous f) (hY : IsCompact Y) {n : ℕ} (hn : 0 < n) :
    IsCompact (inputs f Y n) := by
  refine hY.of_isClosed_subset ?_ fun x hx ↦ hx 0 hn
  have he : inputs f Y n = ⋂ i < n, f^[i] ⁻¹' Y := by ext; simp [inputs]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ hY.isClosed.preimage (hf.iterate i)

/-- All forward inputs in `Y`. -/
def trapped (f : ℝ → ℝ) (Y : Set ℝ) : Set ℝ :=
  {x | ∀ i : ℕ, f^[i] x ∈ Y}

theorem trapped_compact (hf : Continuous f) (hY : IsCompact Y) :
    IsCompact (trapped f Y) := by
  refine hY.of_isClosed_subset ?_ fun x hx ↦ hx 0
  have he : trapped f Y = ⋂ i : ℕ, f^[i] ⁻¹' Y := by ext; simp [trapped]
  rw [he]
  exact isClosed_iInter fun i ↦ hY.isClosed.preimage (hf.iterate i)

theorem trapped_invariant : MapsTo f (trapped f Y) (trapped f Y) :=
  fun _ hx i ↦ hx (i + 1)

theorem component_mapsTo (hf : Continuous f) (hY : MapsTo f Y Y) (hx : x ∈ Y) (n : ℕ) :
    MapsTo (f^[n]) (connectedComponentIn Y x) (connectedComponentIn Y (f^[n] x)) := by
  intro y hy
  exact connectedComponentIn_mono _ (hY.iterate n).image_subset
    ((hf.iterate n).continuousOn.mapsTo_connectedComponentIn hx hy)

/-- A continuous map into a nondegenerate interval has a fixed point with
derivative at most one. In this lemma the bound is *signed*. We apply it
later to an increasing iterate, where it bounds the absolute value too. -/
theorem exists_fixed_deriv_le {a b : ℝ} (hf : Continuous f) (hab : a < b)
    (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ z ∈ Icc a b, f z = z ∧ deriv f z ≤ 1 := by
  by_contra! h
  have slope_gt : ∀ z ∈ Icc a b, f z = z → ∀ᶠ t in 𝓝[≠] z, 1 < slope f z t := by
    intro z hz he
    have hd : 1 < deriv f z := h z hz he
    have hdiff : DifferentiableAt ℝ f z := differentiableAt_of_deriv_ne_zero
      (zero_lt_one.trans hd).ne'
    exact (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).eventually_const_lt hd
  -- Move in from the right if the right endpoint happens to be fixed.
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc a b, f t < t := by
    rcases hb.eq_or_lt with he | hlt
    · have h₁ := (slope_gt b ⟨hab.le, le_rfl⟩ he).filter_mono (nhdsLT_le_nhdsNE b)
      obtain ⟨t, ht, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and h₁).exists
      rw [slope_def_field, he, lt_div_iff_of_neg (sub_neg.mpr ht.2)] at hs
      exact ⟨t, Ioo_subset_Icc_self ht, by linarith⟩
    · exact ⟨b, ⟨hab.le, le_rfl⟩, hlt⟩
  -- The largest fixed point up to t must have another one to its right.
  have hc := (isCompact_Icc (a := a) (b := t)).inter_right (isClosed_eq hf continuous_id)
  obtain ⟨w, hw, hw'⟩ := exists_mem_Icc_isFixedPt hf.continuousOn ht.1 ha ht'.le
  obtain ⟨z, ⟨hz, he⟩, hmax⟩ := hc.exists_isGreatest ⟨w, hw, hw'⟩
  change f z = z at he
  have hzt : z < t := lt_of_le_of_ne hz.2 (by rintro rfl; exact ht'.ne he)
  have h₁ := (slope_gt z ⟨hz.1, hz.2.trans ht.2⟩ he).filter_mono (nhdsGT_le_nhdsNE z)
  obtain ⟨u, hu, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hzt)).and h₁).exists
  rw [slope_def_field, he, lt_div_iff₀ (sub_pos.mpr hu.1)] at hs
  obtain ⟨v, hv, hv'⟩ := exists_mem_Icc_isFixedPt hf.continuousOn hu.2.le (by linarith) ht'.le
  exact (hu.1.trans_le hv.1).not_ge (hmax ⟨⟨hz.1.trans (hu.1.le.trans hv.1), hv.2⟩, hv'⟩)

/-- A continuous nonvanishing derivative has constant sign on an interval. -/
theorem deriv_mul_pos {I : Set ℝ} (hI : IsPreconnected I)
    (hc : ContinuousOn (deriv f) I) (hd : ∀ z ∈ I, deriv f z ≠ 0)
    (hx : x ∈ I) (hy : y ∈ I) : 0 < deriv f x * deriv f y := by
  rcases lt_or_gt_of_ne (hd x hx) with hx' | hx' <;>
    rcases lt_or_gt_of_ne (hd y hy) with hy' | hy'
  · exact mul_pos_of_neg_of_neg hx' hy'
  · obtain ⟨z, hz, he⟩ := hI.intermediate_value hx hy hc ⟨hx'.le, hy'.le⟩
    exact (hd z hz he).elim
  · obtain ⟨z, hz, he⟩ := hI.intermediate_value hy hx hc ⟨hy'.le, hx'.le⟩
    exact (hd z hz he).elim
  · exact mul_pos hx' hy'

/-- No nondegenerate interval of regular inputs is mapped into itself by an
iterate. We double the iterate to make its derivative positive, then use
the preceding fixed point lemma. -/
theorem no_periodic_interval {U : Set ℝ} {a b : ℝ} {p : ℕ}
    (hf : Continuous f) (hc : ∀ z ∈ U, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hr : RepellingOn f U) (hab : a < b) (hp : 0 < p)
    (hi : ∀ z ∈ Icc a b, ∀ i : ℕ, f^[i] z ∈ U)
    (hm : MapsTo (f^[p]) (Icc a b) (Icc a b)) : False := by
  have hreg (z : ℝ) (hz : z ∈ Icc a b) :
      ContDiffAt ℝ 2 (f^[p]) z ∧ deriv (f^[p]) z ≠ 0 :=
    regular_iterate fun i _ ↦ hc _ (hi z hz i)
  have hcont : ContinuousOn (deriv (f^[p])) (Icc a b) := by
    intro z hz
    have h : ContDiffAt ℝ 1 (deriv (f^[p])) z := (hreg z hz).1.derivWithin (by norm_num)
    exact h.continuousAt.continuousWithinAt
  have hm' : MapsTo (f^[p+p]) (Icc a b) (Icc a b) := by rw [iterate_add]; exact hm.comp hm
  obtain ⟨z, hz, he, hd⟩ := exists_fixed_deriv_le (hf.iterate (p+p)) hab
    (hm' (left_mem_Icc.mpr hab.le)).1 (hm' (right_mem_Icc.mpr hab.le)).2
  have hpos : 0 < deriv (f^[p+p]) z := by
    rw [iterate_add, deriv_comp z ((hreg _ (hm hz)).1.differentiableAt (by norm_num))
      ((hreg _ hz).1.differentiableAt (by norm_num))]
    exact deriv_mul_pos isPreconnected_Icc hcont (fun w hw ↦ (hreg w hw).2) (hm hz) hz
  have hrep := hr z (p+p) (by omega) he fun i _ ↦ hi z hz i
  rw [abs_of_pos hpos] at hrep
  exact hd.not_gt hrep

/-- Length of a bounded interval. It is convenient to use the same
expression for all compact subsets of the line. -/
def width (I : Set ℝ) : ℝ := sSup I - sInf I

theorem abs_sub_le_width (hY : IsCompact Y) (hx : x ∈ Y) (hy : y ∈ Y) :
    |x - y| ≤ width Y :=
  abs_sub_le_iff.mpr ⟨sub_le_sub (le_csSup hY.bddAbove hx) (csInf_le hY.bddBelow hy),
    sub_le_sub (le_csSup hY.bddAbove hy) (csInf_le hY.bddBelow hx)⟩

/-- The component through the point at time `n`. -/
def component (f : ℝ → ℝ) (Y : Set ℝ) (x : ℝ) (n : ℕ) :=
  connectedComponentIn Y (f^[n] x)

theorem component_forward (hf : Continuous f) (hY : MapsTo f Y Y) (hx : x ∈ Y) (n k : ℕ) :
    MapsTo (f^[k]) (component f Y x n) (component f Y x (n+k)) := by
  unfold component
  rw [Nat.add_comm n k, iterate_add_apply]
  exact component_mapsTo hf hY (hY.iterate n hx) k

theorem component_width_pos (hf : Continuous f)
    (hc : ∀ z ∈ Y, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hY : IsCompact Y) (hi : MapsTo f Y Y) (hne : y ≠ x)
    (hs : uIcc x y ⊆ Y) (n : ℕ) : 0 < width (component f Y x n) := by
  have hx := hs left_mem_uIcc
  have hy := isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hs right_mem_uIcc
  have hreg (z : ℝ) (hz : z ∈ uIcc x y) :
      ContDiffAt ℝ 2 (f^[n]) z ∧ deriv (f^[n]) z ≠ 0 :=
    regular_iterate fun i _ ↦ hc _ (hi.iterate i (hs hz))
  obtain ⟨t, ht, he⟩ := exists_deriv_between hne (hf.iterate n).continuousOn
    (fun z hz ↦ ((hreg z (uIoo_subset_uIcc_self hz)).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have hne' : f^[n] y - f^[n] x ≠ 0 := by
    rw [he]
    exact mul_ne_zero (hreg _ (uIoo_subset_uIcc_self ht)).2 (sub_ne_zero.mpr hne)
  exact (abs_pos.mpr hne').trans_le (abs_sub_le_width
    (compact_component hY (hi.iterate n hx)) (component_mapsTo hf hi hx n hy)
    (mem_connectedComponentIn (hi.iterate n hx)))

/-- If two components meet, they coincide. The earlier one would then be
mapped into itself, contradicting repulsion of periodic points. -/
theorem components_disjoint {U : Set ℝ} (hf : Continuous f)
    (hc : ∀ z ∈ U, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hr : RepellingOn f U) (hY : IsCompact Y) (hYU : Y ⊆ U)
    (hi : MapsTo f Y Y) (hx : x ∈ Y)
    (hw : ∀ n, 0 < width (component f Y x n)) :
    Pairwise (fun i j ↦ Disjoint (component f Y x i) (component f Y x j)) := by
  have aux (i j : ℕ) (hij : i < j) :
      Disjoint (component f Y x i) (component f Y x j) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have he : component f Y x j = component f Y x i :=
      (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
    have hm := component_forward hf hi hx i (j-i)
    rw [Nat.add_sub_of_le hij.le, he] at hm
    have hk := compact_component hY (hi.iterate i hx)
    have he' : component f Y x i = Icc (sInf (component f Y x i)) (sSup (component f Y x i)) :=
      interval_eq hk isPreconnected_connectedComponentIn ⟨z, hz⟩
    rw [he'] at hm
    apply no_periodic_interval hf hc hr (sub_pos.mp (hw i)) (Nat.sub_pos_of_lt hij) _ hm
    rw [← he']
    exact fun w h i ↦ hYU (hi.iterate i (connectedComponentIn_subset Y _ h))
  intro i j h
  rcases lt_or_gt_of_ne h with h' | h'
  · exact aux i j h'
  · exact (aux j i h').symm

end Expansion

end RealPowers
