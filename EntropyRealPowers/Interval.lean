import EntropyRealPowers.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The interval of bounded orbits

We determine the parameters for which the critical orbit is bounded. We
also need information about the other orbits. An orbit which leaves a
sufficiently large interval tends to positive infinity. In the presence
of a fixed point, we can use the largest positive fixed point for the
right endpoint of this interval.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x b : ℝ}

/-- Removing the first point of the orbit does not affect boundedness. -/
theorem family_mem_K_iff (ℓ c x : ℝ) : family ℓ c x ∈ K ℓ c ↔ x ∈ K ℓ c := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨max |x| R, ?_⟩
    rintro (_ | n)
    · exact le_max_left _ _
    · rw [iterate_succ_apply]
      exact (hR n).trans (le_max_right _ _)
  · rintro ⟨R, hR⟩
    refine ⟨R, fun n ↦ ?_⟩
    rw [← iterate_succ_apply]
    exact hR _

theorem iterate_mem_K_iff (ℓ c x : ℝ) (n : ℕ) :
    (family ℓ c)^[n] x ∈ K ℓ c ↔ x ∈ K ℓ c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', family_mem_K_iff, ih]

theorem K_invariant (ℓ c : ℝ) : MapsTo (family ℓ c) (K ℓ c) (K ℓ c) :=
  fun x hx ↦ (family_mem_K_iff ℓ c x).mpr hx

/-- A periodic orbit is finite. We use the largest modulus in a period. -/
theorem periodic_pt_mem_K (ℓ c : ℝ) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : (family ℓ c)^[n] x = x) : x ∈ K ℓ c := by
  have hp : IsPeriodicPt (family ℓ c) n x := hx
  obtain ⟨i, _, hi⟩ := (Finset.range n).exists_max_image
    (fun j ↦ |(family ℓ c)^[j] x|) (Finset.nonempty_range_iff.mpr hn.ne')
  refine ⟨|(family ℓ c)^[i] x|, fun m ↦ ?_⟩
  rw [← hp.iterate_mod_apply m]
  exact hi _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))

theorem not_mem_K_of_escape
    (h : Tendsto (fun n ↦ (family ℓ c)^[n] x) atTop atTop) : x ∉ K ℓ c := by
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop R).exists
  exact hn.not_ge ((le_abs_self _).trans (hR n))

/-- A uniform increment on the positive tail gives a linear lower bound
on the iterates. At the first step we use the symmetry of the map. -/
theorem escape_of_increment {d : ℝ} (hd : 0 < d)
    (h : ∀ y : ℝ, |x| ≤ y → y + d ≤ y ^ ℓ + c) :
    Tendsto (fun n ↦ (family ℓ c)^[n] x) atTop atTop := by
  have hstep : ∀ n : ℕ, |x| + n * d ≤ (family ℓ c)^[n + 1] x := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, iterate_one]
      exact (lt_add_of_pos_right |x| hd).le.trans (h _ le_rfl)
    | succ n ih =>
      have hy : |x| ≤ (family ℓ c)^[n+1] x :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hd.le)).trans ih
      rw [iterate_succ_apply', family, abs_of_nonneg ((abs_nonneg x).trans hy)]
      have hinc := h _ hy
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left ih _).trans hinc
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_mono hstep
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd))

theorem two_mul_le_pow (hℓ : 1 < ℓ) (hx : aStar ℓ ≤ x) : 2 * x ≤ x ^ ℓ := by
  have xp := (aStar_pos hℓ).trans_le hx
  have hp := Real.rpow_le_rpow (aStar_pos hℓ).le hx (sub_pos.mpr hℓ).le
  rw [aStar_pow_sub hℓ, Real.rpow_sub_one xp.ne'] at hp
  exact (le_div_iff₀ xp).mp hp

/-- Outside this preliminary interval the orbit gains at least `aStar ℓ`
at each subsequent iterate. We will improve the bound below. -/
theorem escape_of_radius (hℓ : 1 < ℓ) (hx : aStar ℓ + |c| ≤ |x|) :
    Tendsto (fun n ↦ (family ℓ c)^[n] x) atTop atTop := by
  refine escape_of_increment (aStar_pos hℓ) ?_
  intro y hy
  have hm := two_mul_le_pow hℓ
    ((le_add_of_nonneg_right (abs_nonneg c)).trans (hx.trans hy))
  linarith [neg_le_abs c]

theorem escape_of_not_mem_K (hℓ : 1 < ℓ) (hx : x ∉ K ℓ c) :
    Tendsto (fun n ↦ (family ℓ c)^[n] x) atTop atTop := by
  obtain ⟨n, hn⟩ := not_forall.mp (show ¬ ∀ n : ℕ,
      |(family ℓ c)^[n] x| ≤ aStar ℓ + |c| from fun h ↦ hx ⟨_, h⟩)
  apply (tendsto_add_atTop_iff_nat n).mp
  simp only [iterate_add_apply]
  exact escape_of_radius hℓ (not_le.mp hn).le

theorem K_compact (hℓ : 1 < ℓ) (c : ℝ) : IsCompact (K ℓ c) := by
  let R := aStar ℓ + |c|
  have hr : ∀ x ∈ K ℓ c, |x| ≤ R :=
    fun x hx ↦ le_of_not_gt fun h ↦ not_mem_K_of_escape (escape_of_radius hℓ h.le) hx
  have heq : K ℓ c = ⋂ n : ℕ, {x | |(family ℓ c)^[n] x| ≤ R} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun hx n ↦ hr _ ((K_invariant ℓ c).iterate n hx), fun h ↦ ⟨R, h⟩⟩
  have hc : IsClosed (K ℓ c) := by
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_le ((continuous_family hℓ c).iterate n).abs continuous_const
  exact isCompact_Icc.of_isClosed_subset hc
    (show K ℓ c ⊆ Icc (-R) R from fun x hx ↦ abs_le.mp (hr x hx))

/-- On the positive axis `x` is fixed at parameter `fixedHeight ℓ x`. -/
def fixedHeight (ℓ x : ℝ) := x - x ^ ℓ

theorem continuous_fixedHeight (hℓ : 1 < ℓ) :
    Continuous (fixedHeight ℓ) :=
  continuous_id.sub (continuous_id.rpow_const fun _ ↦ Or.inr (order_pos hℓ).le)

theorem deriv_fixedHeight (hℓ : 1 < ℓ) (x : ℝ) :
    deriv (fixedHeight ℓ) x = 1 - ℓ * x ^ (ℓ - 1) :=
  ((hasDerivAt_id' x).sub (Real.hasDerivAt_rpow_const (Or.inr hℓ.le))).deriv

theorem cusp_lt_one (hℓ : 1 < ℓ) : cusp ℓ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hℓ (neg_lt_zero.mpr (inv_pos.mpr (sub_pos.mpr hℓ)))

theorem fixedHeight_cusp (hℓ : 1 < ℓ) : fixedHeight ℓ (cusp ℓ) = cPlus ℓ :=
  cusp_sub_pow hℓ

theorem fixedHeight_aStar (hℓ : 1 < ℓ) : fixedHeight ℓ (aStar ℓ) = -aStar ℓ := by
  rw [fixedHeight, aStar_pow hℓ]
  ring

theorem fixedHeight_zero (hℓ : 1 < ℓ) : fixedHeight ℓ 0 = 0 := by
  simp [fixedHeight, Real.zero_rpow (order_pos hℓ).ne']

theorem slope_lt_one_of_lt_cusp (hℓ : 1 < ℓ) (hx : x ∈ Ioo 0 (cusp ℓ)) :
    ℓ * x ^ (ℓ - 1) < 1 := by
  have h := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hℓ)) (order_pos hℓ)
  rwa [cusp_pow_sub hℓ, mul_inv_cancel₀ (order_pos hℓ).ne'] at h

theorem fixedHeight_strictMonoOn (hℓ : 1 < ℓ) :
    StrictMonoOn (fixedHeight ℓ) (Icc 0 (cusp ℓ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_fixedHeight hℓ).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_fixedHeight hℓ]
  exact sub_pos.mpr (slope_lt_one_of_lt_cusp hℓ hx)

theorem fixedHeight_strictAntiOn (hℓ : 1 < ℓ) :
    StrictAntiOn (fixedHeight ℓ) (Ici (cusp ℓ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_fixedHeight hℓ).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  have h := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (cusp_pos hℓ).le hx (sub_pos.mpr hℓ)) (order_pos hℓ)
  rw [cusp_pow_sub hℓ, mul_inv_cancel₀ (order_pos hℓ).ne'] at h
  rw [deriv_fixedHeight hℓ]
  exact sub_neg.mpr h

/-- The largest parameter at which a positive fixed point is possible. -/
theorem fixedHeight_le_cPlus (hℓ : 1 < ℓ) (hx : 0 ≤ x) :
    fixedHeight ℓ x ≤ cPlus ℓ := by
  rw [← fixedHeight_cusp hℓ]
  rcases le_total x (cusp ℓ) with h | h
  · exact (fixedHeight_strictMonoOn hℓ).monotoneOn ⟨hx, h⟩
      ⟨(cusp_pos hℓ).le, le_rfl⟩ h
  · exact (fixedHeight_strictAntiOn hℓ).antitoneOn (mem_Ici.mpr le_rfl) h h

theorem all_pts_escape_of_gt_cPlus (hℓ : 1 < ℓ) (hc : cPlus ℓ < c)
    (x : ℝ) : x ∉ K ℓ c := by
  apply not_mem_K_of_escape
  refine escape_of_increment (sub_pos.mpr hc) ?_
  intro y hy
  have h := fixedHeight_le_cPlus hℓ ((abs_nonneg x).trans hy)
  unfold fixedHeight at h
  linarith

theorem K_empty_of_gt_cPlus (hℓ : 1 < ℓ) (hc : cPlus ℓ < c) :
    K ℓ c = ∅ := Set.eq_empty_of_forall_notMem (all_pts_escape_of_gt_cPlus hℓ hc)

/-- The smaller of the two positive fixed points is attracting. -/
theorem exists_small_fixed (hℓ : 1 < ℓ) (h₀ : 0 < c) (h₁ : c < cPlus ℓ) :
    ∃ u ∈ Ioo 0 (cusp ℓ), family ℓ c u = u ∧ |deriv (family ℓ c) u| < 1 := by
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (cusp_pos hℓ).le
    (continuous_fixedHeight hℓ).continuousOn (show c ∈ _ by
      rw [fixedHeight_zero hℓ, fixedHeight_cusp hℓ]
      exact ⟨h₀.le, h₁.le⟩)
  have hu' : u ∈ Ioo 0 (cusp ℓ) := by
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl
      rw [fixedHeight_zero hℓ] at he
      exact h₀.ne he
    · intro h
      rw [h, fixedHeight_cusp hℓ] at he
      exact h₁.ne' he
  refine ⟨u, hu', ?_, ?_⟩
  · unfold fixedHeight at he
    rw [family, abs_of_pos hu'.1]
    linarith
  · rw [family_deriv hℓ, abs_of_pos hu'.1, mul_assoc, ← Real.rpow_add_one hu'.1.ne',
      show ℓ - 2 + 1 = ℓ - 1 by ring,
      abs_of_pos (mul_pos (order_pos hℓ) (Real.rpow_pos_of_pos hu'.1 _))]
    exact slope_lt_one_of_lt_cusp hℓ hu'

/-- On the decreasing part of the graph the fixed point is unique. We
choose it by the intermediate value theorem so that no inverse function
on the parameter line needs to be fixed. -/
theorem exists_large_fixed (hℓ : 1 < ℓ) (hc : c ≤ cPlus ℓ) :
    ∃ b : ℝ, cusp ℓ ≤ b ∧ fixedHeight ℓ b = c := by
  let R := aStar ℓ + |c|
  have hr : aStar ℓ ≤ R := le_add_of_nonneg_right (abs_nonneg c)
  have hcusp := ((cusp_lt_one hℓ).trans (aStar_gt_one hℓ)).le.trans hr
  have hR : fixedHeight ℓ R ≤ c := by
    have h := two_mul_le_pow hℓ hr
    unfold fixedHeight
    dsimp [R] at *
    linarith [aStar_pos hℓ, neg_le_abs c]
  obtain ⟨b, hb, e⟩ := intermediate_value_Icc' hcusp
    (continuous_fixedHeight hℓ).continuousOn
    (show c ∈ _ from ⟨hR, by rwa [fixedHeight_cusp hℓ]⟩)
  exact ⟨b, hb.1, e⟩

/-- To the right of the largest fixed point the positive orbit gains at
least `c - fixedHeight ℓ |x|` in one step. -/
theorem escape_of_gt_large_fixed (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) (hx : b < |x|) :
    Tendsto (fun n ↦ (family ℓ c)^[n] x) atTop atTop := by
  have hm := fixedHeight_strictAntiOn hℓ
  have h₀ : |x| ∈ Ici (cusp ℓ) := hb.trans hx.le
  have hd : fixedHeight ℓ |x| < c := (hm hb h₀ hx).trans_eq he
  refine escape_of_increment (sub_pos.mpr hd) ?_
  intro y hy
  have hy' := hm.antitoneOn h₀ (mem_Ici.mpr ((hb.trans hx.le).trans hy)) hy
  unfold fixedHeight at *
  linarith

theorem K_subset_interval (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) : K ℓ c ⊆ Icc (-b) b := by
  intro x hx
  apply abs_le.mp
  exact le_of_not_gt fun h ↦ not_mem_K_of_escape (escape_of_gt_large_fixed hℓ hb he h) hx

theorem large_fixed_eq (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) : family ℓ c b = b := by
  rw [family, abs_of_pos ((cusp_pos hℓ).trans_le hb)]
  unfold fixedHeight at he
  linarith

/-- The two inequalities `c ≥ -b` and `c ≥ -aStar ℓ` are equivalent.
We compare the first to `b^(ℓ-1) ≤ 2`, then use the decreasing branch
of the graph of `fixedHeight` to compare the parameters. -/
theorem neg_large_fixed_le_iff (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) : -b ≤ c ↔ -aStar ℓ ≤ c := by
  have bp := (cusp_pos hℓ).trans_le hb
  have ha : aStar ℓ ∈ Ici (cusp ℓ) := ((cusp_lt_one hℓ).trans (aStar_gt_one hℓ)).le
  have heq := (fixedHeight_strictAntiOn hℓ).le_iff_ge ha (mem_Ici.mpr hb)
  rw [fixedHeight_aStar hℓ, he] at heq
  rw [heq, ← Real.rpow_le_rpow_iff bp.le (aStar_pos hℓ).le (sub_pos.mpr hℓ),
    aStar_pow_sub hℓ, Real.rpow_sub_one bp.ne', div_le_iff₀ bp]
  unfold fixedHeight at he
  constructor <;> intro h <;> linarith

theorem closed_interval_image (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) :
    family ℓ c '' Icc (-b) b = Icc c b := by
  have bp := (cusp_pos hℓ).trans_le hb
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨family_lower _ _ _, ?_⟩
    have h := Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (order_pos hℓ).le
    rw [family]
    unfold fixedHeight at he
    linarith
  · have h := intermediate_value_Icc bp.le (continuous_family hℓ c).continuousOn
    rw [family_zero hℓ, large_fixed_eq hℓ hb he] at h
    exact h.trans (image_mono (Icc_subset_Icc (neg_nonpos.mpr bp.le) le_rfl))

theorem K_eq_interval (hℓ : 1 < ℓ) (hc : -aStar ℓ ≤ c) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) : K ℓ c = Icc (-b) b := by
  refine Subset.antisymm (K_subset_interval hℓ hb he) ?_
  have hm : MapsTo (family ℓ c) (Icc (-b) b) (Icc (-b) b) := by
    intro x hx
    have hy := mem_image_of_mem (family ℓ c) hx
    rw [closed_interval_image hℓ hb he] at hy
    exact ⟨((neg_large_fixed_le_iff hℓ hb he).mpr hc).trans hy.1, hy.2⟩
  exact fun x hx ↦ ⟨b, fun n ↦ abs_le.mpr (hm.iterate n hx)⟩

/-- This formulation also describes the bounded set to the left of the
connectedness interval. There one has to impose the condition at all
times, including time zero. -/
theorem mem_K_iff_stays_in_interval (hℓ : 1 < ℓ) (hb : cusp ℓ ≤ b)
    (he : fixedHeight ℓ b = c) :
    x ∈ K ℓ c ↔ ∀ n : ℕ, (family ℓ c)^[n] x ∈ Icc (-b) b := by
  exact ⟨fun hx n ↦ K_subset_interval hℓ hb he ((K_invariant ℓ c).iterate n hx),
    fun h ↦ ⟨b, fun n ↦ abs_le.mpr (h n)⟩⟩

theorem zero_mem_K_iff (hℓ : 1 < ℓ) (c : ℝ) :
    0 ∈ K ℓ c ↔ -aStar ℓ ≤ c ∧ c ≤ cPlus ℓ := by
  constructor
  · intro hz
    have hc := le_of_not_gt fun h ↦ all_pts_escape_of_gt_cPlus hℓ h 0 hz
    obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc
    have hf := K_subset_interval hℓ hb he (K_invariant ℓ c hz)
    rw [family_zero hℓ] at hf
    exact ⟨(neg_large_fixed_le_iff hℓ hb he).mp hf.1, hc⟩
  · rintro ⟨hc, hc'⟩
    obtain ⟨b, hb, he⟩ := exists_large_fixed hℓ hc'
    rw [K_eq_interval hℓ hc hb he]
    exact abs_le.mp (by rw [abs_zero]; exact (cusp_pos hℓ).le.trans hb)

end RealPowers
