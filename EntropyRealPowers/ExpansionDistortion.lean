import EntropyRealPowers.ExpansionIntervals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Distortion on a short tail of intervals

Suppose that every forward image of an interval stays in a compact subset
of the regular set. In a slightly larger compact set, follow the components
containing the images of this interval. We have seen that they are disjoint.
Their lengths therefore form a summable series. In this file we use a short
tail of the series to control distortion, then enlarge one component.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Expansion

open MeasureTheory

variable {f : ℝ → ℝ} {B Y W : Set ℝ} {x y D : ℝ}

/-- On the line, the widths of pairwise disjoint compact intervals in a
compact set form a summable series. -/
theorem summable_width {C : ℕ → Set ℝ} (hY : IsCompact Y)
    (hc : ∀ n, IsCompact (C n)) (hi : ∀ n, IsPreconnected (C n))
    (hs : ∀ n, C n ⊆ Y) (hn : ∀ n, (C n).Nonempty)
    (hd : Pairwise (fun i j ↦ Disjoint (C i) (C j))) :
    Summable (fun i ↦ width (C i)) := by
  have hmeas : ∀ n, MeasurableSet (C n) := fun n ↦ (hc n).isClosed.measurableSet
  have hfin : ∑' n, volume (C n) ≠ ⊤ := by
    rw [← measure_iUnion hd hmeas]
    exact ((measure_mono (iUnion_subset hs)).trans_lt hY.measure_lt_top).ne
  refine (ENNReal.summable_toReal hfin).congr fun n ↦ ?_
  have hle := csInf_le (hc n).bddBelow ((hc n).sSup_mem (hn n))
  rw [interval_eq (hc n) (hi n) (hn n), Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  exact congrArg width (interval_eq (hc n) (hi n) (hn n))

/-- Choose the tail once. Every image will have length below `ρ`, and the
logarithm of the distortion will be less than `log 2`. -/
theorem short_tail {w : ℕ → ℝ} {ρ : ℝ} (hs : Summable w)
    (hρ : 0 < ρ) (D : ℝ) :
    ∃ n : ℕ, Summable (fun k ↦ w (n+k)) ∧
      4 * (∑' k, w (n+k)) < ρ ∧ 4 * D * (∑' k, w (n+k)) < Real.log 2 := by
  have h := tendsto_sum_nat_add w
  have h₁ : Tendsto (fun i ↦ 4 * ∑' k, w (k+i)) atTop (𝓝 0) := by
    simpa using h.const_mul 4
  have h₂ : Tendsto (fun i ↦ 4 * D * ∑' k, w (k+i)) atTop (𝓝 0) := by
    simpa using h.const_mul (4 * D)
  obtain ⟨n, hn, hn'⟩ := ((h₁.eventually_lt_const hρ).and
    (h₂.eventually_lt_const (Real.log_pos (show (1 : ℝ) < 2 by norm_num)))).exists
  refine ⟨n, ?_⟩
  simp only [Nat.add_comm n]
  exact ⟨(summable_nat_add_iff n).mpr hs, hn, hn'⟩

/-- We use the logarithmic derivative to control the distortion of each
individual step. -/
theorem nonlinearity_bound (hB : IsCompact B) (hn : B.Nonempty)
    (hc : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ B, |nonlinearity f z| ≤ D := by
  have hcont : ContinuousOn (fun z ↦ |nonlinearity f z|) B := by
    intro z hz
    have h₁ : ContDiffAt ℝ 1 (deriv f) z := (hc z hz).1.derivWithin (by norm_num)
    have h₀ : ContDiffAt ℝ 0 (deriv (deriv f)) z := h₁.derivWithin (by norm_num)
    exact (h₀.continuousAt.div h₁.continuousAt (hc z hz).2).abs.continuousWithinAt
  obtain ⟨z, hz, hm⟩ := hB.exists_isMaxOn hn hcont
  exact ⟨_, abs_nonneg _, fun w hw ↦ hm hw⟩

theorem distortion_step (hc : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hd : ∀ z ∈ B, |nonlinearity f z| ≤ D) (hi : uIcc x y ⊆ B) :
    |Real.log (deriv f y) - Real.log (deriv f x)| ≤ D * |y - x| := by
  by_cases he : y = x
  · simp [he]
  have h (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivAt (fun z ↦ Real.log (deriv f z)) (nonlinearity f z) z := by
    have h₁ : ContDiffAt ℝ 1 (deriv f) z := (hc z (hi hz)).1.derivWithin (by norm_num)
    exact (h₁.differentiableAt one_ne_zero).hasDerivAt.log (hc z (hi hz)).2
  obtain ⟨t, ht, ht'⟩ := exists_deriv_between (f := fun z ↦ Real.log (deriv f z)) he
    (fun z hz ↦ (h z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (h z (uIoo_subset_uIcc_self hz)).differentiableAt.differentiableWithinAt)
  have ht'' := uIoo_subset_uIcc_self ht
  rw [ht', (h t ht'').deriv, abs_mul]
  exact mul_le_mul_of_nonneg_right (hd t (hi ht'')) (abs_nonneg _)

/-- Each of the first `k` images of `W` lies in `B` and has all pairwise
distances at most four times the corresponding width. We sum the logarithmic
distortion estimates for these images. -/
theorem distortion_sum {k : ℕ} {w : ℕ → ℝ} (hf : Continuous f)
    (hc : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hD : 0 ≤ D) (hd : ∀ z ∈ B, |nonlinearity f z| ≤ D)
    (hW : IsPreconnected W) (hx : x ∈ W) (hy : y ∈ W)
    (hi : ∀ i < k, MapsTo (f^[i]) W B)
    (hw : ∀ i < k, ∀ z ∈ W, ∀ t ∈ W, |f^[i] z - f^[i] t| ≤ 4 * w i) :
    |Real.log (deriv (f^[k]) y) - Real.log (deriv (f^[k]) x)| ≤
      4 * D * ∑ i ∈ Finset.range k, w i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := hi k (Nat.lt_succ_self k)
    have hm (z : ℝ) (hz : z ∈ W) :
        Real.log (deriv (f^[k+1]) z) = Real.log (deriv f (f^[k] z)) +
          Real.log (deriv (f^[k]) z) := by
      have hreg : ContDiffAt ℝ 2 (f^[k]) z ∧ deriv (f^[k]) z ≠ 0 :=
        regular_iterate fun i h ↦ hc _ (hi i (by omega) hz)
      rw [iterate_succ', deriv_comp z ((hc _ (hh hz)).1.differentiableAt (by norm_num))
        (hreg.1.differentiableAt (by norm_num)), Real.log_mul (hc _ (hh hz)).2 hreg.2]
    have hsub := (hW.image _ (hf.iterate k).continuousOn).ordConnected.uIcc_subset
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have hstep := (distortion_step hc hd (hsub.trans hh.image_subset)).trans
      (mul_le_mul_of_nonneg_left (hw k (Nat.lt_succ_self k) y hy x hx) hD)
    have hsum := ih (fun i h ↦ hi i (by omega)) (fun i h ↦ hw i (by omega))
    rw [hm y hy, hm x hx, add_sub_add_comm, Finset.sum_range_succ]
    exact (abs_add_le _ _).trans ((add_le_add hstep hsum).trans_eq (by ring))

/-- If the total logarithmic distortion is below `log 2`, the derivatives
at any two points differ in absolute value by a factor smaller than two. -/
theorem distortion_ratio {k : ℕ} {w : ℕ → ℝ} (hf : Continuous f)
    (hc : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hD : 0 ≤ D) (hd : ∀ z ∈ B, |nonlinearity f z| ≤ D)
    (hs : Summable w) (hn : ∀ i, 0 < w i)
    (hlog : 4 * D * (∑' i, w i) < Real.log 2)
    (hW : IsPreconnected W)
    (hi : ∀ i < k, MapsTo (f^[i]) W B)
    (hw : ∀ i < k, ∀ z ∈ W, ∀ t ∈ W, |f^[i] z - f^[i] t| ≤ 4 * w i)
    (hx : x ∈ W) (hy : y ∈ W) :
    |deriv (f^[k]) y| < 2 * |deriv (f^[k]) x| := by
  have hreg (z : ℝ) (hz : z ∈ W) : deriv (f^[k]) z ≠ 0 :=
    (regular_iterate fun i h ↦ hc _ (hi i h hz)).2
  have he := (distortion_sum hf hc hD hd hW hx hy hi hw).trans_lt
    ((mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ ↦ (hn i).le))
      (mul_nonneg (by norm_num) hD)).trans_lt hlog)
  have hx' := abs_pos.mpr (hreg x hx)
  apply (Real.log_lt_log_iff (abs_pos.mpr (hreg y hy)) (by positivity)).mp
  rw [Real.log_mul two_ne_zero hx'.ne', Real.log_abs, Real.log_abs]
  exact sub_lt_iff_lt_add.mp (lt_of_le_of_lt (le_abs_self _) he)

/-- Apply the mean value theorem on the old interval and the enlarged
one. The two factors of two have different origins. One bounds the
distortion and the other is the ratio of the lengths. -/
theorem enlarged_width {a b w : ℝ} (hW : IsPreconnected W) (hab : a < b)
    (ha : a ∈ W) (hb : b ∈ W) (hbound : |f b - f a| ≤ w)
    (hd : ∀ t ∈ W, DifferentiableAt ℝ f t)
    (hr : ∀ u ∈ W, ∀ v ∈ W, |deriv f v| < 2 * |deriv f u|)
    (hx : x ∈ W) (hy : y ∈ W) (hlen : |y - x| ≤ 2 * (b - a)) :
    |f y - f x| ≤ 4 * w := by
  have h0 := (abs_nonneg _).trans hbound
  by_cases he : y = x
  · simpa [he] using mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) h0
  have mvt (p q : ℝ) (hp : p ∈ W) (hq : q ∈ W) (hne : q ≠ p) :
      ∃ t ∈ W, |f q - f p| = |deriv f t| * |q - p| := by
    have hs := hW.ordConnected.uIcc_subset hp hq
    obtain ⟨t, ht, ht'⟩ := exists_deriv_between (f := f) hne
      (fun z hz ↦ (hd z (hs hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (hs (uIoo_subset_uIcc_self hz))).differentiableWithinAt)
    exact ⟨t, hs (uIoo_subset_uIcc_self ht), by rw [ht', abs_mul]⟩
  obtain ⟨u, hu, hu'⟩ := mvt _ _ ha hb hab.ne'
  obtain ⟨v, hv, hv'⟩ := mvt _ _ hx hy he
  rw [hu', abs_of_pos (sub_pos.mpr hab)] at hbound
  rw [hv']
  calc
    _ ≤ (2 * |deriv f u|) * (2 * (b - a)) :=
      mul_le_mul (hr _ hu _ hv).le hlen (abs_nonneg _) (by positivity)
    _ = 4 * (|deriv f u| * (b - a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- At each time `k` the old interval contains a distinguished point `x`
whose orbit stays in `L`. Thus the length bound also keeps the enlarged
image inside the closed thickening of `L`. -/
theorem enlarged_trapped {a b ρ : ℝ} {L : Set ℝ} {w : ℕ → ℝ}
    (hf : Continuous f) (hc : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hD : 0 ≤ D) (hd : ∀ z ∈ B, |nonlinearity f z| ≤ D)
    (hs : Summable w) (hn : ∀ i, 0 < w i)
    (hρ : 4 * (∑' i, w i) < ρ)
    (hlog : 4 * D * (∑' i, w i) < Real.log 2)
    (hB : Metric.cthickening ρ L ⊆ B)
    (hW : IsPreconnected W) (hab : a < b)
    (ha : a ∈ W) (hb : b ∈ W) (hx : x ∈ W) (hstay : x ∈ trapped f L)
    (hbound : ∀ k : ℕ, |f^[k] b - f^[k] a| ≤ w k)
    (hlen : ∀ y ∈ W, ∀ z ∈ W, |y - z| ≤ 2 * (b - a)) :
    W ⊆ trapped f B := by
  have claim (k : ℕ) : MapsTo (f^[k]) W B ∧
      ∀ y ∈ W, ∀ z ∈ W, |f^[k] y - f^[k] z| ≤ 4 * w k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hi : ∀ i < k, MapsTo (f^[i]) W B := fun i h ↦ (ih i h).1
      have hdiff (t : ℝ) (ht : t ∈ W) : DifferentiableAt ℝ (f^[k]) t :=
        (regular_iterate fun i h ↦ hc _ (hi i h ht)).1.differentiableAt (by norm_num)
      have hr : ∀ u ∈ W, ∀ v ∈ W, |deriv (f^[k]) v| < 2 * |deriv (f^[k]) u| :=
        fun _ hu _ hv ↦ distortion_ratio hf hc hD hd hs hn hlog hW hi
          (fun i h ↦ (ih i h).2) hu hv
      have hw (y : ℝ) (hy : y ∈ W) (z : ℝ) (hz : z ∈ W) :
          |f^[k] y - f^[k] z| ≤ 4 * w k :=
        enlarged_width hW hab ha hb (hbound k) hdiff hr hz hy (hlen y hy z hz)
      refine ⟨?_, hw⟩
      intro y hy
      apply hB
      apply Metric.mem_cthickening_of_dist_le _ _ _ _ (hstay k)
      rw [Real.dist_eq]
      exact (hw y hy x hx).trans ((mul_le_mul_of_nonneg_left
        (hs.le_tsum k fun i _ ↦ (hn i).le) (by norm_num)).trans hρ.le)
  exact fun _ hy k ↦ (claim k).1 hy

/-- The key contradiction in Lemma 4.1. A surviving interval would allow
us to extend a late component past its right endpoint. -/
theorem no_trapped_interval {U L : Set ℝ} (hf : Continuous f) (ho : IsOpen U)
    (hc : ∀ z ∈ U, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hr : RepellingOn f U) (hL : IsCompact L) (hLU : L ⊆ U)
    (hne : y ≠ x) (h : uIcc x y ⊆ trapped f L) : False := by
  obtain ⟨ρ, hρ, hU⟩ := hL.exists_cthickening_subset_open ho hLU
  let B := Metric.cthickening ρ L
  let Y := trapped f B
  have hB : IsCompact B := hL.cthickening
  have hY : IsCompact Y := trapped_compact hf hB
  have hi : MapsTo f Y Y := trapped_invariant
  have hYU : Y ⊆ U := fun z hz ↦ hU (hz 0)
  have hsub : uIcc x y ⊆ Y := fun z hz i ↦ Metric.self_subset_cthickening L (h hz i)
  have hx := hsub left_mem_uIcc
  let C := component f Y x
  have hcC (i : ℕ) : IsCompact (C i) := compact_component hY (hi.iterate i hx)
  have hxC (i : ℕ) : f^[i] x ∈ C i := mem_connectedComponentIn (hi.iterate i hx)
  have hnC (i : ℕ) : (C i).Nonempty := ⟨_, hxC i⟩
  have hw : ∀ i, 0 < width (C i) :=
    component_width_pos hf (fun z hz ↦ hc z (hYU hz)) hY hi hne hsub
  have hsum := summable_width hY hcC (fun _ ↦ isPreconnected_connectedComponentIn)
    (fun _ ↦ connectedComponentIn_subset _ _) hnC (components_disjoint hf hc hr hY hYU hi hx hw)
  have hbreg : ∀ z ∈ B, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0 := fun z hz ↦ hc z (hU hz)
  obtain ⟨D, hD, hd⟩ := nonlinearity_bound hB ⟨_, hx 0⟩ hbreg
  obtain ⟨n, hs, hsmall, hlog⟩ := short_tail hsum hρ D
  -- We extend only to the right. The ratio of lengths is still two.
  let a := sInf (C n)
  let b := sSup (C n)
  let W := Icc a (b + (b - a))
  have hab : a < b := sub_pos.mp (hw n)
  have hsubW : C n ⊆ W := fun z hz ↦
    ⟨csInf_le (hcC n).bddBelow hz, (le_csSup (hcC n).bddAbove hz).trans (by dsimp [b]; linarith)⟩
  have ha : a ∈ C n := (hcC n).sInf_mem (hnC n)
  have hb : b ∈ C n := (hcC n).sSup_mem (hnC n)
  have hstay : f^[n] x ∈ trapped f L := by
    intro i
    rw [← iterate_add_apply]
    exact h left_mem_uIcc _
  have hbound (k : ℕ) : |f^[k] b - f^[k] a| ≤ width (C (n+k)) :=
    abs_sub_le_width (hcC _) (component_forward hf hi hx n k hb)
      (component_forward hf hi hx n k ha)
  have hlen (z : ℝ) (hz : z ∈ W) (t : ℝ) (ht : t ∈ W) :
      |z - t| ≤ 2 * (b - a) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hz.1, hz.2, ht.1, ht.2]
  have hW : W ⊆ Y := enlarged_trapped hf hbreg hD hd hs (fun i ↦ hw (n+i)) hsmall
    hlog (Subset.rfl) isPreconnected_Icc hab (hsubW ha) (hsubW hb) (hsubW (hxC n)) hstay
    hbound hlen
  have hmax : W ⊆ C n :=
    isPreconnected_Icc.subset_connectedComponentIn (hsubW (hxC n)) hW
  have he : b + (b - a) ≤ b :=
    le_csSup (hcC n).bddAbove (hmax (right_mem_Icc.mpr (by linarith)))
  linarith

end Expansion

/-- Lemma 4.1 (lengths of intervals). The maps only need to be C² here.
We take a length-`τ` interval inside each hypothetical counterexample.
After passing to a subsequence of left endpoints each point of the limit
interval is the limit of points with the same offset from the left end. -/
theorem small_intervals {f : ℝ → ℝ} {U L : Set ℝ} {τ : ℝ}
    (hf : Continuous f) (ho : IsOpen U) (hc : ContDiffOn ℝ 2 f U)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) (hr : RepellingOn f U)
    (hL : IsCompact L) (hLU : L ⊆ U) (hτ : 0 < τ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x y : ℝ,
      (∀ z ∈ uIcc x y, ∀ i < N, f^[i] z ∈ L) → |y - x| < τ := by
  by_contra! h
  have hseq (n : ℕ) : ∃ a ∈ L, ∀ t ∈ Icc 0 τ, ∀ i < n + 1, f^[i] (a + t) ∈ L := by
    obtain ⟨x, y, hstay, hlen⟩ := h (n+1) (Nat.succ_pos _)
    rw [← max_sub_min_eq_abs] at hlen
    have hxy : min x y ∈ uIcc x y := left_mem_Icc.mpr (inf_le_sup (a := x) (b := y))
    refine ⟨min x y, hstay _ hxy 0 (Nat.succ_pos _), fun t ht ↦ hstay _ ?_⟩
    exact ⟨le_add_of_nonneg_right ht.1, by change min x y + t ≤ max x y; linarith [ht.2]⟩
  choose a ha hstay using hseq
  obtain ⟨x, _, φ, hφ, hx⟩ := hL.tendsto_subseq ha
  apply Expansion.no_trapped_interval (x := x) (y := x + τ) hf ho
    (fun z hz ↦ ⟨hc.contDiffAt (ho.mem_nhds hz), hd z hz⟩) hr hL hLU
    (ne_of_gt (lt_add_of_pos_right _ hτ))
  rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)]
  intro z hz i
  have ht : z - x ∈ Icc 0 τ := ⟨sub_nonneg.mpr hz.1, by linarith [hz.2]⟩
  have hlim := (hf.iterate i).continuousAt.tendsto.comp (hx.add_const (z - x))
  rw [add_sub_cancel] at hlim
  apply hL.isClosed.mem_of_tendsto hlim
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
  exact hstay (φ n) _ ht i (by omega)

end RealPowers
