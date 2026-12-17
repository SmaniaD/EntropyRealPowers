import EntropyRealPowers.Rising
import EntropyRealPowers.Speed
import EntropyRealPowers.Interval
import EntropyRealPowers.ReturnRegular

/-!
# Critical returns and the strict inequality at the origin

A pointwise lower bound for a return sum at positive points need not
remain strict at zero. At a periodic critical point, however, all small
positive starting points have the same return time. The decomposition
at the minimum then shows that the sum is nonincreasing. We compare
its value at zero with the value at one fixed positive point.

We first dispose of the parameter ranges outside the interior interval
directly. The two short periods require no sign theorem.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c s x t : ℝ} {n d : ℕ}

theorem FirstHit.param_nonpos (h : FirstHit (family ℓ c) c n) : c ≤ 0 := by
  rw [← h.hit]
  cases n with
  | zero => exact le_rfl
  | succ n => rw [iterate_succ_apply']; exact family_lower _ _ _

theorem FirstHit.param_gt_left (h : FirstHit (family ℓ c) c n) (hℓ : 1 < ℓ) :
    -aStar ℓ < c := by
  by_contra! hc
  have hle : aStar ℓ ≤ -c := by linarith
  have hp := (aStar_pos hℓ).trans_le hle
  have step : ∀ z : ℝ, -c ≤ |z| → -c ≤ |family ℓ c z| := by
    intro z hz
    have hu := two_mul_le_pow hℓ (hle.trans hz)
    exact le_trans (by unfold family; linarith) (le_abs_self (family ℓ c z))
  have hbound : ∀ k : ℕ, -c ≤ |(family ℓ c)^[k] c| := by
    intro k
    induction k with
    | zero => exact neg_le_abs c
    | succ k ih => rw [iterate_succ_apply']; exact step _ ih
  have := hbound n
  rw [h.hit, abs_zero] at this
  exact hp.not_ge this

theorem FirstHit.not_between (h : FirstHit (family ℓ c) c n) (hℓ : 1 < ℓ)
    (hneg : c < 0) (hsmall : -1 < c) : False := by
  have hpow := Real.rpow_lt_self_of_lt_one (neg_pos.mpr hneg)
    (show -c < 1 by linarith) hℓ
  have hstay : ∀ k : ℕ, (family ℓ c)^[k] c ∈ Ico c 0 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hneg⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      refine ⟨family_lower _ _ _, ?_⟩
      have hle := Real.rpow_le_rpow (abs_nonneg ((family ℓ c)^[k] c))
        (show |(family ℓ c)^[k] c| ≤ -c from by rw [abs_of_neg ih.2]; exact neg_le_neg ih.1)
        (order_pos hℓ).le
      unfold family at *
      linarith
  exact (hstay n).2.ne h.hit

/-- The two possible short orbits. -/
theorem FirstHit.param_cases (h : FirstHit (family ℓ c) c n) (hℓ : 1 < ℓ) :
    (c = 0 ∧ n = 0) ∨ (c = -1 ∧ n = 1) ∨ InteriorParam ℓ c := by
  rcases h.param_nonpos.eq_or_lt with hc | hc
  · exact Or.inl ⟨hc, h.unique ⟨hc, fun _ hi ↦ by omega⟩⟩
  right
  rcases lt_trichotomy c (-1) with hlt | he | hgt
  · exact Or.inr ⟨h.param_gt_left hℓ, hlt⟩
  · subst c
    left
    refine ⟨rfl, h.unique ⟨?_, ?_⟩⟩
    · simp [family]
    · intro i hi
      rw [show i = 0 by omega]
      simp
  · exact (h.not_between hℓ hc hgt).elim

theorem period_two_sum (hℓ : 1 < ℓ) (t : ℝ) :
    C (family ℓ (-1)) (-1) 2 t = 1 - alpha ℓ * t := by
  rw [C_succ, C_one, P_one, family_deriv hℓ]
  simp [alpha]
  ring

/-- If the critical value first hits zero after `n` steps, the translated
origin returns after `n+1` steps and all intermediate points are positive. -/
theorem FirstHit.translated (h : FirstHit (family ℓ c) c n) (hℓ : 1 < ℓ) :
    FirstReturn (T ℓ c) 0 (n+1) := by
  refine ⟨Nat.succ_pos _, ((T_periodic_zero_iff hℓ c _).mpr (h.periodic hℓ)).le, ?_⟩
  intro i hi hin
  refine (T_iterate_nonneg ℓ c 0 hi).lt_of_ne ?_
  intro he
  have he' := (T_periodic_zero_iff hℓ c i).mp he.symm
  cases i with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply, family_zero hℓ] at he'
    exact h.avoids i (Nat.lt_of_succ_lt_succ hin) he'

/-- The return sum can only decrease at a positive first return. This
is a statement about the derivative at fixed time `d`, even when times
of nearby returns are different. -/
theorem return_sum_nonpos (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hsgn : SignOn (T ℓ c)) (hlower : ReturnBound ℓ c)
    (hs : s ∈ Ioc 0 (M ℓ c)) (hr : FirstReturn (T ℓ c) s d) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun u ↦ C (T ℓ c) u d t) s ≤ 0 := by
  rw [(decomposition_at_minimum hℓ hs.1 hr.above t).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (delta_pos hℓ).le)
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨hi₀,hin⟩ := Finset.mem_Ioo.mp hi
  have hK := hr.leftCurv_pos hs.1.le hsgn hi₀ hin
  have hC := hlower.sum_pos hℓ (hs.1.trans (hr.above i hi₀ hin))
    (hc.orbit hℓ ⟨hs.1.le,hs.2⟩ i).2 (hr.from_intermediate hi₀ hin) ht
  exact mul_nonneg (mul_nonneg (pow_nonneg ht.1 i) hK.le) hC.le

/-- The endpoint inequality is strict because we compare with a single
nonzero point, rather than take the limit of the lower bound. -/
theorem periodic_sum_pos (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hsgn : SignOn (T ℓ c)) (hlower : ReturnBound ℓ c)
    (hr : FirstReturn (T ℓ c) 0 d) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < C (T ℓ c) 0 d t := by
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 (M ℓ c) ∧ FirstReturn (T ℓ c) s d :=
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (hc.M_pos hℓ))).and (hr.near_origin hℓ)
  obtain ⟨b, hb, hseg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  change 0 < b at hb
  have hpos : ∀ u ∈ Ioc 0 b, u ∈ Ioc 0 (M ℓ c) ∧ FirstReturn (T ℓ c) u d :=
    fun _ hu ↦ hseg hu
  let F := fun u ↦ C (T ℓ c) u d t
  have hdiff : ∀ u ∈ Icc 0 b, DifferentiableAt ℝ F u := by
    intro u hu
    have hru : FirstReturn (T ℓ c) u d := by
      rcases hu.1.eq_or_lt with he | hlt
      · rwa [← he]
      · exact (hpos u ⟨hlt,hu.2⟩).2
    exact (C_hasDerivAt hℓ (fun _ h ↦ hru.regular_before hℓ hu.1 h) t).differentiableAt
  obtain ⟨v, hv, hvd⟩ := exists_deriv_eq_slope F hb
    (fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hdiff u (Ioo_subset_Icc_self hu)).differentiableWithinAt)
  obtain ⟨hs, hrv⟩ := hpos v ⟨hv.1,hv.2.le⟩
  have hle : deriv F v ≤ 0 := return_sum_nonpos hℓ hc hsgn hlower hs hrv ht
  rw [hvd, sub_zero, div_le_iff₀ hb, zero_mul, sub_nonpos] at hle
  obtain ⟨hsm, hrb⟩ := hpos b (right_mem_Ioc.mpr hb)
  exact (hlower.sum_pos hℓ hb hsm.2 hrb ht).trans_le hle

/-- Reduction of Theorem 1.3 to the two analytic assertions of Section 5
and repulsion away from the critical cycle. -/
theorem positiveTransversality_of_bounds (hℓ : 1 < ℓ)
    (hrep : ∀ c, CriticalPeriodic ℓ c → RepelsPositive (T ℓ c))
    (hsgn : ∀ c, InteriorParam ℓ c → RepelsPositive (T ℓ c) → SignOn (T ℓ c))
    (hlower : ∀ c, InteriorParam ℓ c → RepelsPositive (T ℓ c) → ReturnBound ℓ c) :
    PositiveTransversality ℓ := by
  intro c n h t ht
  rcases h.param_cases hℓ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hc
  · simp
  · rw [period_two_sum hℓ, sub_pos]
    exact (mul_le_of_le_one_right (alpha_pos hℓ).le ht.2).trans_lt (alpha_lt_one hℓ)
  · have hR := hrep c ⟨_,Nat.succ_pos _,h.periodic hℓ⟩
    rw [← C_at_zero hℓ]
    exact periodic_sum_pos hℓ hc (hsgn c hc hR) (hlower c hc hR) (h.translated hℓ) ht

end RealPowers
