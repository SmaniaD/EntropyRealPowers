import EntropyRealPowers.ExpansionDistortion

/-!
# Expansion on finite orbit segments

This file proves Proposition 4.2. First we find a block length for which
the derivative is always larger than two. The proof compares two estimates
for the length of an image. The upper estimate uses the sign of the
Schwarzian. The lower one uses the first time an endpoint has moved away
from the compact set, and the fact that there are few steps left after that.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Expansion

variable {f : ℝ → ℝ} {K L U : Set ℝ} {x y r b : ℝ} {k n m : ℕ}

theorem derivative_lower_bound (hL : IsCompact L)
    (hc : ∀ z ∈ L, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ z ∈ L, b ≤ |deriv f z| := by
  rcases L.eq_empty_or_nonempty with he | hn
  · exact ⟨1, zero_lt_one, le_rfl, by simp [he]⟩
  have ht : ContinuousOn (fun z ↦ |deriv f z|) L := by
    intro z hz
    have h : ContDiffAt ℝ 1 (deriv f) z := (hc z hz).1.derivWithin (by norm_num)
    exact h.continuousAt.abs.continuousWithinAt
  obtain ⟨w, hw, hmin⟩ := hL.exists_isMinOn hn ht
  exact ⟨min 1 |deriv f w|, lt_min zero_lt_one (abs_pos.mpr (hc w hw).2),
    min_le_left _ _, fun z hz ↦ (min_le_right _ _).trans (hmin hz)⟩

/-- Split a segment after the first `m` inputs. -/
theorem deriv_add_abs (hc : ∀ z ∈ L, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hi : ∀ i < n+m, f^[i] x ∈ L) :
    |deriv (f^[n+m]) x| = |deriv (f^[n]) (f^[m] x)| * |deriv (f^[m]) x| := by
  have h₁ : ContDiffAt ℝ 2 (f^[m]) x :=
    (regular_iterate fun i h ↦ hc _ (hi i (by omega))).1
  have h₂ : ContDiffAt ℝ 2 (f^[n]) (f^[m] x) :=
    (regular_iterate fun i h ↦ hc _ (inputs_shift hi (by omega : m+n ≤ n+m) i h)).1
  rw [iterate_add, deriv_comp x (h₂.differentiableAt (by norm_num))
    (h₁.differentiableAt (by norm_num)), abs_mul]

theorem deriv_lower (hc : ∀ z ∈ L, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hb : 0 < b) (hd : ∀ z ∈ L, b ≤ |deriv f z|) (hi : ∀ i < n, f^[i] x ∈ L) :
    b ^ n ≤ |deriv (f^[n]) x| := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, deriv_add_abs hc hi, iterate_one]
    exact mul_le_mul (ih (inputs_shift hi (by omega : 1+n ≤ n+1)))
      (hd _ (hi 0 (Nat.succ_pos _))) hb.le (abs_nonneg _)

/-- The same lower bound applies to the ratio of distances of endpoints.
For this we require the input condition on the whole interval. -/
theorem length_lower (hf : Continuous f)
    (hc : ∀ z ∈ L, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hb : 0 < b) (hd : ∀ z ∈ L, b ≤ |deriv f z|)
    (hi : ∀ z ∈ uIcc x y, ∀ i < n, f^[i] z ∈ L) :
    b ^ n * |y - x| ≤ |f^[n] y - f^[n] x| := by
  by_cases h : y = x
  · simp [h]
  have hdiff : DifferentiableOn ℝ (f^[n]) (uIoo x y) := by
    intro z hz
    have ht : ContDiffAt ℝ 2 (f^[n]) z :=
      (regular_iterate fun i h ↦ hc _ (hi z (uIoo_subset_uIcc_self hz) i h)).1
    exact (ht.differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨z, hz, he⟩ := exists_deriv_between h (hf.iterate n).continuousOn hdiff
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (deriv_lower hc hb hd (hi z (uIoo_subset_uIcc_self hz)))
    (abs_nonneg _)

/-- A uniform estimate on one block yields exponential expansion on all
segments. Short segments use the one-step lower bound, and longer ones
are reduced by peeling off a block. -/
theorem expansion_of_block (hc : ∀ z ∈ K, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hb : 0 < b) (hb' : b ≤ 1) (hd : ∀ z ∈ K, b ≤ |deriv f z|)
    (hm : 0 < m)
    (hblock : ∀ z : ℝ, (∀ i < m, f^[i] z ∈ K) → 2 < |deriv (f^[m]) z|) :
    ExpansionOn f K := by
  let r := (2 : ℝ) ^ (m : ℝ)⁻¹
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr' : 0 < r := zero_lt_one.trans hr
  have hrm : r ^ m = 2 := Real.rpow_inv_natCast_pow (by norm_num) hm.ne'
  have hratio : 0 < b/r := div_pos hb hr'
  have hratio' : b/r ≤ 1 := (div_le_one hr').mpr (hb'.trans hr.le)
  let A := (b/r) ^ (m-1)
  have hA : 0 < A := pow_pos hratio _
  refine ⟨A, r, hA, hr, ?_⟩
  suffices ∀ n : ℕ, ∀ x : ℝ, (∀ i < n, f^[i] x ∈ K) → A * r ^ n ≤ |deriv (f^[n]) x| from
    fun x n _ ↦ this n x
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hi
    rcases lt_or_ge n m with hlt | hge
    · calc
        _ ≤ (b/r) ^ n * r ^ n := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hratio.le hratio' (by omega : n ≤ m-1)) (pow_pos hr' n).le
        _ = b ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hr'.ne']
        _ ≤ _ := deriv_lower hc hb hd hi
    · have hfirst := hblock x (fun i h ↦ hi i (h.trans_le hge))
      have hrest := ih (n-m) (by omega) (f^[m] x)
        (inputs_shift hi (by omega : m+(n-m) ≤ n))
      have hi' : ∀ i < (n-m)+m, f^[i] x ∈ K := by rwa [Nat.sub_add_cancel hge]
      rw [← Nat.sub_add_cancel hge, deriv_add_abs hc hi', pow_add, ← mul_assoc, hrm]
      exact mul_le_mul hrest hfirst.le (by norm_num) (abs_nonneg _)

/-- For an endpoint of the set of admissible inputs, at least one image
has distance at least `r` from the corresponding image of `x`. Otherwise
all inequalities would persist in a neighborhood of the endpoint. -/
theorem endpoint_separated (hf : Continuous f)
    (hL : Metric.cthickening r K ⊆ L) (hx : ∀ i < m, f^[i] x ∈ K)
    (hy : inputs f L m ∉ 𝓝 y) :
    ∃ k < m, r ≤ |f^[k] y - f^[k] x| := by
  by_contra! h
  apply hy
  change ∀ᶠ z in 𝓝 y, ∀ i ∈ Set.Iio m, f^[i] z ∈ L
  apply (eventually_all_finite (Set.finite_Iio m)).mpr
  intro i hi
  have hmem : f^[i] y ∈ Metric.thickening r K :=
    Metric.mem_thickening_iff.mpr ⟨_, hx i hi, by rw [Real.dist_eq]; exact h i hi⟩
  filter_upwards [(hf.iterate i).continuousAt.eventually
    (Metric.isOpen_thickening.eventually_mem hmem)] with z hz
  exact hL (Metric.thickening_subset_cthickening _ _ hz)

theorem slope_side {d z : ℝ} (hdir : 0 ≤ d * (y - x)) (hz : z ∈ uIcc x y) :
    0 ≤ d * (z - x) := by
  rcases mul_nonneg_iff.mp hdir with ⟨hd, h⟩ | ⟨hd, h⟩
  · rw [uIcc_of_le (sub_nonneg.mp h)] at hz
    exact mul_nonneg hd (sub_nonneg.mpr hz.1)
  · rw [uIcc_of_ge (sub_nonpos.mp h)] at hz
    exact mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr hz.2)

/-- On the chosen side the tangent estimate bounds the derivative at
the point supplied by the mean value theorem. -/
theorem length_upper (hreg : ∀ z ∈ uIcc x y,
    ContDiffAt ℝ 3 f z ∧ deriv f z ≠ 0 ∧ schwarzian f z < 0)
    (hdir : 0 ≤ deriv (inverseRootDeriv f) x * (y - x))
    (hder : |deriv f x| ≤ 2) :
    |f y - f x| ≤ 2 * |y - x| := by
  by_cases h : y = x
  · simp [h]
  obtain ⟨z, hz, he⟩ := exists_deriv_between (f := f) h
    (fun z hz ↦ (hreg z hz).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ ((hreg z (uIoo_subset_uIcc_self hz)).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have hxz : z ≠ x := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [uIoo_of_gt hlt] at hz
      exact hz.2.ne
    · rw [uIoo_of_lt hgt] at hz
      exact hz.1.ne'
  have hz' := uIoo_subset_uIcc_self hz
  have hsmall := abs_deriv_lt_of_schwarzian hxz
    (fun t ht ↦ hreg t (uIcc_subset_uIcc_left hz' ht)) (slope_side hdir hz')
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hsmall.le.trans hder) (abs_nonneg _)

/-- An image of length at least `r` must occur within the last `N` steps.
Every remaining step preserves at least a fraction `b` of its length. -/
theorem length_lower_of_separation {N : ℕ} (hf : Continuous f)
    (hc : ∀ z ∈ L, ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0)
    (hb : 0 < b) (hb' : b ≤ 1) (hd : ∀ z ∈ L, b ≤ |deriv f z|)
    (hN : ∀ u v : ℝ, (∀ z ∈ uIcc u v, ∀ i < N, f^[i] z ∈ L) → |v-u| < r)
    (hi : ∀ z ∈ uIcc x y, ∀ i < m, f^[i] z ∈ L)
    (hk : k < m) (hsep : r ≤ |f^[k] y - f^[k] x|) :
    r * b ^ N ≤ |f^[m] y - f^[m] x| := by
  have hsub := (isPreconnected_uIcc.image _ (hf.iterate k).continuousOn).ordConnected.uIcc_subset
    (mem_image_of_mem _ (left_mem_uIcc (a := x) (b := y)))
    (mem_image_of_mem _ right_mem_uIcc)
  have hrest (z : ℝ) (hz : z ∈ uIcc (f^[k] x) (f^[k] y)) :
      ∀ i < m-k, f^[i] z ∈ L := by
    obtain ⟨w, hw, rfl⟩ := hsub hz
    exact inputs_shift (hi w hw) (by omega)
  have hlt : m-k < N := by
    by_contra! h
    exact hsep.not_gt (hN _ _ (fun z hz i hi ↦ hrest z hz i (hi.trans_le h)))
  have hlow := length_lower hf hc hb hd hrest
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hk.le] at hlow
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hsep (pow_pos hb N).le).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb' hlt.le)
      (abs_nonneg _)).trans hlow)

end Expansion

open Expansion in
/-- Proposition 4.2. We obtain a common exponent on a compact set for all
orbit segments whose inputs belong to that set. -/
theorem expansion_on_compact {f : ℝ → ℝ} {U L : Set ℝ}
    (hf : Continuous f) (ho : IsOpen U) (hc : ContDiffOn ℝ 3 f U)
    (hd : ∀ x ∈ U, deriv f x ≠ 0) (hs : ∀ x ∈ U, schwarzian f x < 0)
    (hr : RepellingOn f U) (hL : IsCompact L) (hLU : L ⊆ U) :
    ExpansionOn f L := by
  obtain ⟨r, hr', hsub⟩ := hL.exists_cthickening_subset_open ho hLU
  let B := Metric.cthickening r L
  have hB : IsCompact B := hL.cthickening
  have hLB : L ⊆ B := Metric.self_subset_cthickening _
  have hc₂ : ContDiffOn ℝ 2 f U := hc.of_le (by norm_num)
  have hreg (z : ℝ) (hz : z ∈ B) : ContDiffAt ℝ 2 f z ∧ deriv f z ≠ 0 :=
    ⟨hc₂.contDiffAt (ho.mem_nhds (hsub hz)), hd z (hsub hz)⟩
  obtain ⟨b, hb, hb', hbder⟩ := derivative_lower_bound hB hreg
  obtain ⟨N, _, hN⟩ := small_intervals hf ho hc₂ hd hr hB hsub hr'
  obtain ⟨m, hm, hsmall⟩ := small_intervals hf ho hc₂ hd hr hB hsub
    (show 0 < r * b ^ N / 2 by positivity)
  apply expansion_of_block (fun z hz ↦ hreg z (hLB hz)) hb hb'
    (fun z hz ↦ hbder z (hLB hz)) hm
  intro x hx
  by_contra! hder
  have hxB : x ∈ inputs f B m := fun i hi ↦ hLB (hx i hi)
  obtain ⟨y, hi, hdir, hy⟩ := component_endpoint (inputs_compact hf hB hm)
    hxB (deriv (inverseRootDeriv (f^[m])) x)
  obtain ⟨k, hk, hsep⟩ := endpoint_separated hf (Subset.rfl : Metric.cthickening r L ⊆ B) hx hy
  have hlo := length_lower_of_separation hf hreg hb hb' hbder hN (fun z hz ↦ hi hz) hk hsep
  have hreg' (z : ℝ) (hz : z ∈ uIcc x y) :
      ContDiffAt ℝ 3 (f^[m]) z ∧ deriv (f^[m]) z ≠ 0 ∧ schwarzian (f^[m]) z < 0 := by
    apply schwarzian_iterate_neg hm
    intro i h
    have hu := hsub (hi hz i h)
    exact ⟨hc.contDiffAt (ho.mem_nhds hu), hd _ hu, hs _ hu⟩
  have hup := length_upper hreg' hdir hder
  linarith [hsmall x y (fun z hz ↦ hi hz)]

end RealPowers
