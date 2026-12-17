import EntropyRealPowers.AttractionInterval
import EntropyRealPowers.Orbit
import EntropyRealPowers.Interval

/-!
# Attraction of the critical point

For a cycle of period `n` we use the iterate of order `2*n`, whose
derivative at every point of the cycle is nonnegative. The previous file
finds a critical point of this iterate in the basin. By the chain rule
one of its first `2*n` inputs is zero. We give the resulting phase of
the critical orbit explicitly.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c p x : ℝ} {n m : ℕ}

/-- A critical input makes the whole product vanish. -/
theorem family_iterate_zero_deriv (hℓ : 1 < ℓ) {j : ℕ} (hj : j < n)
    (he : (family ℓ c)^[j] x = 0) : deriv ((family ℓ c)^[n]) x = 0 := by
  have hf := family_differentiable hℓ c
  rw [show n = (j+1) + (n-(j+1)) by omega, deriv_iterate_add hf,
    deriv_iterate_succ hf, he, family_deriv_zero hℓ, mul_zero, zero_mul]

theorem family_iterate_deriv_ne_iff (hℓ : 1 < ℓ) :
    deriv ((family ℓ c)^[n]) x ≠ 0 ↔ ∀ j < n, (family ℓ c)^[j] x ≠ 0 := by
  constructor
  · exact fun hd _ hj he ↦ hd (family_iterate_zero_deriv hℓ hj he)
  · intro h
    have hreg : Regular (family ℓ c) x n := fun j hj ↦ family_deriv_ne hℓ c (h j hj)
    exact hreg.deriv_ne (family_differentiable hℓ c)

/-- Every iterate is C¹ even at points whose orbits encounter zero. -/
theorem family_iterate_smooth_one (hℓ : 1 < ℓ) (c : ℝ) (n : ℕ) :
    ContDiff ℝ 1 ((family ℓ c)^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [iterate_succ']
    exact (family_smooth_one hℓ c).comp ih

/-- Away from its critical points the iterate is C³ with negative
Schwarzian. -/
theorem family_iterate_schwarzian_neg (hℓ : 1 < ℓ) (hn : 0 < n)
    (hd : deriv ((family ℓ c)^[n]) x ≠ 0) :
    ContDiffAt ℝ 3 ((family ℓ c)^[n]) x ∧ schwarzian ((family ℓ c)^[n]) x < 0 := by
  have h := schwarzian_iterate_neg (f := family ℓ c) (x := x) hn (by
    intro i hi
    have hx := (family_iterate_deriv_ne_iff hℓ).mp hd i hi
    exact ⟨(family_analyticAt ℓ c hx).contDiffAt, family_deriv_ne hℓ c hx,
      family_schwarzian_neg hℓ c hx⟩)
  exact ⟨h.1, h.2.2⟩

/-- A subsequence indexed by multiples of a positive integer still
escapes. -/
theorem tendsto_nat_left_mul (hn : 0 < n) :
    Tendsto (fun k : ℕ ↦ n*k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hn) tendsto_id

theorem no_limit_on_tails (hℓ : 1 < ℓ) (hn : 0 < n) (p : ℝ)
    (hx : aStar ℓ + |c| ≤ |x|) :
    ¬ Tendsto (fun k : ℕ ↦ ((family ℓ c)^[n])^[k] x) atTop (𝓝 p) := by
  intro h
  have htop : Tendsto (fun k : ℕ ↦ ((family ℓ c)^[n])^[k] x) atTop atTop := by
    simpa only [comp_def, iterate_mul] using (escape_of_radius hℓ hx).comp (tendsto_nat_left_mul hn)
  obtain ⟨k, hk, hk'⟩ := ((htop.eventually_gt_atTop (p+1)).and
    (h.eventually_lt_const (lt_add_one _))).exists
  exact hk.not_ge hk'.le

/-- If a nonrepelling return preserves orientation at `p`, an iterate
starting from zero converges to a specific point of the orbit of `p`. -/
theorem attraction_preserving (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : (family ℓ c)^[n] p = p) (hd : 0 ≤ deriv ((family ℓ c)^[n]) p)
    (hd' : deriv ((family ℓ c)^[n]) p ≤ 1) :
    ∃ j < n, Tendsto (fun k : ℕ ↦ ((family ℓ c)^[n])^[k] 0)
      atTop (𝓝 ((family ℓ c)^[j] p)) := by
  have hs := family_iterate_smooth_one hℓ c n
  obtain ⟨z, hz, hlim⟩ := Attraction.exists_critical_attracted
    ((family_differentiable hℓ c).iterate n) (hs.continuous_deriv le_rfl)
    (fun _ h ↦ family_iterate_schwarzian_neg hℓ hn h) hp hd hd' (aStar ℓ + |c|)
    (fun _ h ↦ no_limit_on_tails hℓ hn p h)
  have hne : ¬ ∀ j < n, (family ℓ c)^[j] z ≠ 0 :=
    fun h ↦ (family_iterate_deriv_ne_iff hℓ).mpr h hz
  push Not at hne
  obtain ⟨j, hj, he⟩ := hne
  refine ⟨j, hj, ?_⟩
  have he' : (fun k : ℕ ↦ ((family ℓ c)^[n])^[k] 0) =
      (family ℓ c)^[j] ∘ (fun k : ℕ ↦ ((family ℓ c)^[n])^[k] z) := by
    funext k
    rw [comp_apply, ← iterate_mul, ← iterate_add_apply,
      Nat.add_comm j, iterate_add_apply, he]
  rw [he']
  exact ((continuous_family hℓ c).iterate j).continuousAt.tendsto.comp hlim

/-- Lemma 3.1 (attraction of the critical point). Both signs of the
multiplier, and both equality and strict inequality, are covered. -/
theorem critical_attraction (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : (family ℓ c)^[n] p = p) (hd : |deriv ((family ℓ c)^[n]) p| ≤ 1) :
    ∃ j < 2*n, Tendsto (fun k : ℕ ↦ ((family ℓ c)^[2*n])^[k] 0)
      atTop (𝓝 ((family ℓ c)^[j] p)) := by
  have hret : (family ℓ c)^[2*n] p = p := by rw [two_mul, iterate_add_apply, hp, hp]
  have hder : deriv ((family ℓ c)^[2*n]) p = (deriv ((family ℓ c)^[n]) p) ^ 2 := by
    rw [two_mul, deriv_iterate_add (family_differentiable hℓ c), hp, sq]
  apply attraction_preserving hℓ (by omega) hret
  · rw [hder]
    exact sq_nonneg _
  · rw [hder, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hd

/-- When the critical point itself is periodic, a nonrepelling orbit
necessarily contains zero. Indeed the critical orbit returns to zero at
a subsequence of the times used in Lemma 3.1. -/
theorem zero_on_nonrepelling_orbit (hℓ : 1 < ℓ) (hp : CriticalPeriodic ℓ c)
    (hn : 0 < n) (he : (family ℓ c)^[n] p = p) (hd : |deriv ((family ℓ c)^[n]) p| ≤ 1) :
    ∃ j < 2*n, (family ℓ c)^[j] p = 0 := by
  obtain ⟨m, hm, hm'⟩ := hp
  obtain ⟨j, hj, hlim⟩ := critical_attraction hℓ hn he hd
  refine ⟨j, hj, ?_⟩
  have hp' : IsPeriodicPt (family ℓ c) m 0 := hm'
  have hseq : (fun k : ℕ ↦ ((family ℓ c)^[2*n])^[k] 0) ∘
      (fun k : ℕ ↦ m*k) = (fun _ : ℕ ↦ (0 : ℝ)) := by
    funext k
    rw [comp_apply, ← iterate_mul, ← Nat.mul_assoc, Nat.mul_comm (2*n) m, Nat.mul_assoc]
    exact hp'.mul_const _
  have hlim' := hlim.comp (tendsto_nat_left_mul hm)
  rw [hseq] at hlim'
  exact tendsto_nhds_unique hlim' tendsto_const_nhds

/-- Assumption (5.1) at a periodic critical point. The exceptional cycle
meets zero in the translated coordinate at the step after a critical input. -/
theorem repelsPositive_of_periodic (hℓ : 1 < ℓ) (hp : CriticalPeriodic ℓ c) :
    RepelsPositive (T ℓ c) := by
  intro x n hn he hpos
  rw [T_deriv_iterate hℓ]
  by_contra! hd
  have he' : (family ℓ c)^[n] (x+c) = x+c := by rw [family_iterate_translate, he]
  obtain ⟨j, _, hj⟩ := zero_on_nonrepelling_orbit hℓ hp hn he' hd
  have hzero : (T ℓ c)^[j+1] x = 0 := by
    rw [iterate_succ_apply', T_eq_zero_iff hℓ, ← family_iterate_translate]
    exact hj
  have hx : IsPeriodicPt (T ℓ c) n x := he
  have h := hpos ((j+1) % n) (Nat.mod_lt _ hn)
  rw [hx.iterate_mod_apply, hzero] at h
  exact lt_irrefl _ h

end RealPowers
