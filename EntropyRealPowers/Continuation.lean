import EntropyRealPowers.Words

/-!
# Which preimage is moving?

The parameter alone does not determine the distance in Theorem 1.4.
We attach a word to a pair satisfying (1.5). The length of the word
is one less than the depth of the pair, since the final step in the
translated coordinate is critical. The function `branchDist ℓ w` follows
exactly this choice of preimage.

First we show that every continuous solution through the given initial
point coincides locally with this formula. Then we show how to continue
the same formula along a connected set of parameters on which the
critical point is never periodic.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The function denoted by `s(c)` in Theorem 1.4 with the word fixed. -/
def branchDist (ℓ : ℝ) (w : Word) (c : ℝ) : ℝ := invF ℓ c w 0 - c

variable {ℓ c s : ℝ} {n d : ℕ} {w : Word} {y : ℝ → ℝ}

/-- The signs of a continuous solution are locally fixed. We undo the
first step only after the induction has recovered the remaining tail. -/
theorem FirstHit.local_inverse (h : FirstHit (family ℓ c) (y c) n) (hℓ : 1 < ℓ)
    (hy : ContinuousAt y c) (he : ∀ᶠ u in 𝓝 c, (family ℓ u)^[n] (y u) = 0) :
    y =ᶠ[𝓝 c] fun u ↦ invF ℓ u (itinerary (family ℓ c) (y c) n) 0 := by
  induction n generalizing y with
  | zero => exact he
  | succ n ih =>
    let v : ℝ → ℝ := fun u ↦ family ℓ u (y u)
    have hv : ContinuousAt v c :=
      (hy.abs.rpow_const (Or.inr (order_pos hℓ).le)).add continuousAt_id
    have hh : FirstHit (family ℓ c) (v c) n :=
      ⟨h.hit,
       fun i hi ↦ h.avoids (i+1) (by omega)⟩
    have ht := ih hh hv he
    have h0 : y c ≠ 0 := h.avoids 0 (by omega)
    have hs : ∀ᶠ u in 𝓝 c, (y u < 0 ↔ y c < 0) := by
      rcases h0.lt_or_gt with hneg | hpos
      · filter_upwards [hy.eventually (gt_mem_nhds hneg)] with u hu
        exact iff_of_true hu hneg
      · filter_upwards [hy.eventually (lt_mem_nhds hpos)] with u hu
        exact iff_of_false (not_lt.mpr (le_of_lt hu)) hpos.not_gt
    filter_upwards [ht, hs] with u hu hsign
    rw [itinerary, invF, ← hu, show v u = |y u| ^ ℓ + u from rfl,
      add_sub_cancel_right, pow_root hℓ (abs_nonneg _)]
    simp only [← hsign, signed_recover]

theorem branchDist_continuous (hℓ : 1 < ℓ) (w : Word) : Continuous (branchDist ℓ w) :=
  (continuous_invF hℓ continuous_id continuous_const w).sub continuous_id

theorem Admissible.dist_analytic (h : Admissible ℓ c w 0) :
    AnalyticAt ℝ (branchDist ℓ w) c :=
  h.branch_analytic.sub analyticAt_id

theorem Admissible.dist_hit (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ) :
    (T ℓ c)^[w.length+1] (branchDist ℓ w c) = 0 := by
  rw [iterate_succ_apply', T_eq_zero_iff hℓ, ← family_iterate_translate,
    branchDist, sub_add_cancel, h.iterate hℓ]

theorem Admissible.dist_derivative (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ) :
    HasDerivAt (branchDist ℓ w) (-C (T ℓ c) (branchDist ℓ w c) (w.length+1) 1) c :=
  distance_derivative hℓ h.branch_analytic.differentiableAt
    (h.firstHit hℓ) (h.local_hit hℓ)

/-- Choose the word of the original orbit starting at `s+c`. -/
theorem Preimage.word (h : Preimage ℓ c s d) (hℓ : 1 < ℓ) :
    ∃ w : Word, d = w.length + 1 ∧ Admissible ℓ c w 0 ∧ branchDist ℓ w c = s := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ h.time_pos).elim
  | succ n =>
    obtain ⟨ha, he⟩ := (h.firstHit hℓ).inverse hℓ
    exact ⟨itinerary (family ℓ c) (s+c) n, by rw [itinerary_length], ha,
      by rw [branchDist, he, add_sub_cancel_right]⟩

/-- An intrinsic description of the continuation used in Theorem 1.4.
Two representatives have the same germ at the base parameter. -/
structure Continues (ℓ c s : ℝ) (d : ℕ) (x : ℝ → ℝ) : Prop where
  value : x c = s + c
  cont : ContinuousAt x c
  hit : ∀ᶠ u in 𝓝 c, (family ℓ u)^[d-1] (x u) = 0

theorem Continues.eq_formula (h : Continues ℓ c s d y)
    (hp : Preimage ℓ c s d) (hℓ : 1 < ℓ) :
    y =ᶠ[𝓝 c] fun u ↦ invF ℓ u (itinerary (family ℓ c) (s+c) (d-1)) 0 := by
  have hh : FirstHit (family ℓ c) (y c) (d-1) := by
    rw [h.value]
    cases d with
    | zero => exact (Nat.lt_irrefl _ hp.time_pos).elim
    | succ n => exact hp.firstHit hℓ
  have he := hh.local_inverse hℓ h.cont h.hit
  rwa [h.value] at he

theorem Continues.unique {x : ℝ → ℝ} (hx : Continues ℓ c s d x)
    (hy : Continues ℓ c s d y) (hp : Preimage ℓ c s d) (hℓ : 1 < ℓ) :
    x =ᶠ[𝓝 c] y :=
  (hx.eq_formula hp hℓ).trans (hy.eq_formula hp hℓ).symm

theorem Preimage.exists_continuation (hp : Preimage ℓ c s d) (hℓ : 1 < ℓ) :
    ∃ y, Continues ℓ c s d y ∧ AnalyticAt ℝ y c := by
  obtain ⟨w, rfl, ha, he⟩ := hp.word hℓ
  refine ⟨fun u ↦ invF ℓ u w 0, ⟨?_, ha.branch_analytic.continuousAt, ha.local_hit hℓ⟩,
    ha.branch_analytic⟩
  rw [← he, branchDist, sub_add_cancel]

theorem Continues.analytic (h : Continues ℓ c s d y) (hp : Preimage ℓ c s d)
    (hℓ : 1 < ℓ) : AnalyticAt ℝ y c := by
  obtain ⟨x, hx, ha⟩ := hp.exists_continuation hℓ
  exact ha.congr (hx.unique h hp hℓ)

/-- The velocity formula applies to any representative of the local branch. -/
theorem Continues.velocity (h : Continues ℓ c s d y) (hp : Preimage ℓ c s d)
    (hℓ : 1 < ℓ) :
    HasDerivAt (fun u ↦ y u - u) (-C (T ℓ c) s d 1) c := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hp.time_pos).elim
  | succ n =>
    have hh := hp.firstHit hℓ
    rw [← h.value] at hh
    have he := distance_derivative hℓ (h.analytic hp hℓ).differentiableAt hh h.hit
    rwa [h.value, add_sub_cancel_right] at he

theorem continuous_T_orbit {X : Type*} [TopologicalSpace X] {u v : X → ℝ} (hℓ : 1 < ℓ)
    (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    Continuous fun t ↦ (T ℓ (u t))^[n] (v t) := by
  simp only [T_iterate]
  exact (continuous_orbit hℓ hu (hv.add hu) n).sub hu

theorem continuous_M (hℓ : 1 < ℓ) : Continuous (M ℓ) :=
  continuous_id.neg.rpow_const fun _ ↦ Or.inr (order_pos hℓ).le

/-- The inequalities (1.5) are open along a fixed admissible branch. -/
theorem Admissible.local_pair (ha : Admissible ℓ c w 0)
    (hp : Preimage ℓ c (branchDist ℓ w c) (w.length+1)) (hℓ : 1 < ℓ) :
    ∀ᶠ u in 𝓝 c, Preimage ℓ u (branchDist ℓ w u) (w.length+1) := by
  have hc := branchDist_continuous hℓ w
  have hs := ha.eventually (t := c) (u := id) (v := fun _ ↦ 0) hℓ continuous_id continuous_const
  have hg : ∀ᶠ u in 𝓝 c, ∀ i ∈ Set.Ioo 0 (w.length+1),
      branchDist ℓ w u < (T ℓ u)^[i] (branchDist ℓ w u) := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro i hi
    exact hc.continuousAt.eventually_lt (continuous_T_orbit hℓ continuous_id hc i).continuousAt
      (hp.above i hi.1 hi.2)
  filter_upwards [hs, hg, hc.continuousAt.eventually (lt_mem_nhds hp.pos),
    hc.continuousAt.eventually_lt (continuous_M hℓ).continuousAt hp.lt] with u hu hi hz hm
  exact ⟨hz, hm, Nat.succ_pos _, hu.dist_hit hℓ, fun i a b ↦ hi i ⟨a,b⟩⟩

section Connected

variable {J : Set ℝ} {u : ℝ}

/-- A strict inequality persists on a connected set once equality has
been ruled out everywhere on that set. -/
theorem lt_on_connected {f g : ℝ → ℝ} (hj : IsPreconnected J)
    (hf : ContinuousOn f J) (hg : ContinuousOn g J)
    (hc : c ∈ J) (h : f c < g c) (hne : ∀ z ∈ J, f z ≠ g z) (hu : u ∈ J) :
    f u < g u := by
  by_contra! hle
  obtain ⟨z, hz, he⟩ := hj.intermediate_value hc hu (hf.sub hg)
    (show (0 : ℝ) ∈ Icc (f c - g c) (f u - g u) from
      ⟨(sub_neg.mpr h).le, sub_nonneg.mpr hle⟩)
  exact hne z hz (sub_eq_zero.mp he)

/-- An equality at an inverse step gives a critical relation of shorter
length. This rules out a boundary of the domain anywhere in `J`. -/
theorem Admissible.on_connected (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ)
    (hj : IsPreconnected J) (hc : c ∈ J)
    (hper : ∀ z ∈ J, ¬ CriticalPeriodic ℓ z) (hu : u ∈ J) :
    Admissible ℓ u w 0 := by
  induction w generalizing u with
  | nil => trivial
  | cons b w ih =>
    have hi : ∀ {z}, z ∈ J → Admissible ℓ z w 0 := fun hz ↦ ih h.1 hz
    refine ⟨hi hu, lt_on_connected hj continuous_id.continuousOn
      (continuous_invF hℓ continuous_id continuous_const w).continuousOn hc h.2 ?_ hu⟩
    intro z hz he
    have hh := (hi hz).firstHit hℓ
    change z = invF ℓ z w 0 at he
    rw [← he] at hh
    exact hper z hz ⟨_, Nat.succ_pos _, hh.periodic hℓ⟩

/-- If the point repeats before reaching zero, then zero also repeats.
We only need commutation of iterates here. -/
theorem criticalPeriodic_of_repeat (hℓ : 1 < ℓ)
    (he : (T ℓ c)^[d] s = 0) (hn : 0 < n) (hr : (T ℓ c)^[n] s = s) :
    CriticalPeriodic ℓ c := by
  refine ⟨n, hn, (T_periodic_zero_iff hℓ c n).mp ?_⟩
  rw [← he, ← iterate_add_apply, add_comm, iterate_add_apply, hr]

/-- Continuation along the whole of `J`. In each comparison we give the
critical relation that would result from an equality. For the upper
endpoint we use `M = T 0`, which explains the extra iterate. -/
theorem Admissible.pair_on_connected (ha : Admissible ℓ c w 0)
    (hp : Preimage ℓ c (branchDist ℓ w c) (w.length+1)) (hℓ : 1 < ℓ)
    (hj : IsPreconnected J) (hc : c ∈ J) (hneg : ∀ z ∈ J, z ≤ 0)
    (hper : ∀ z ∈ J, ¬ CriticalPeriodic ℓ z) (hu : u ∈ J) :
    Preimage ℓ u (branchDist ℓ w u) (w.length+1) := by
  have hf := branchDist_continuous hℓ w
  have he : ∀ z ∈ J, (T ℓ z)^[w.length+1] (branchDist ℓ w z) = 0 :=
    fun z hz ↦ (ha.on_connected hℓ hj hc hper hz).dist_hit hℓ
  refine ⟨?_, ?_, hp.time_pos, he u hu, ?_⟩
  · refine lt_on_connected hj (continuous_const (y := (0 : ℝ))).continuousOn
      hf.continuousOn hc hp.pos ?_ hu
    intro z hz hz0
    have hh := he z hz
    rw [← hz0] at hh
    exact hper z hz ⟨_, hp.time_pos, (T_periodic_zero_iff hℓ z _).mp hh⟩
  · refine lt_on_connected hj hf.continuousOn (continuous_M hℓ).continuousOn hc hp.lt ?_ hu
    intro z hz hzm
    apply hper z hz
    refine ⟨w.length+1+1, Nat.succ_pos _, (T_periodic_zero_iff hℓ z _).mp ?_⟩
    rw [iterate_succ_apply, T_zero ℓ (hneg z hz), ← hzm, he z hz]
  · intro i hi hi'
    refine lt_on_connected hj hf.continuousOn
      (continuous_T_orbit hℓ continuous_id hf i).continuousOn hc (hp.above i hi hi') ?_ hu
    intro z hz heq
    exact hper z hz (criticalPeriodic_of_repeat hℓ (he z hz) hi heq.symm)

end Connected

end RealPowers
