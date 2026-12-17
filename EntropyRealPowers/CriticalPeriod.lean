import EntropyRealPowers.AnalyticResults

/-!
# The polynomial at the least period of the critical point

The first hit of zero by the critical value takes one step less than the
critical period. We use this difference to express the analytic theorem
with precisely the indices of (1.2) and (1.3). In particular every denominator
in the displayed sum is nonzero, including the last one.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c : ℝ} {n : ℕ}

/-- The return at time one corresponds to an empty inverse word. -/
theorem firstHit_iff_minimalPeriod (hℓ : 1 < ℓ) :
    FirstHit (family ℓ c) c n ↔ minimalPeriod (family ℓ c) 0 = n+1 := by
  constructor
  · intro h
    have hper : IsPeriodicPt (family ℓ c) (n+1) 0 := h.periodic hℓ
    apply (hper.minimalPeriod_le (Nat.succ_pos _)).eq_of_not_lt
    intro hlt
    have hpos := hper.minimalPeriod_pos (Nat.succ_pos _)
    have he := iterate_minimalPeriod (f := family ℓ c) (x := 0)
    generalize minimalPeriod (family ℓ c) 0 = m at he hlt hpos
    cases m with
    | zero => omega
    | succ i =>
      rw [iterate_succ_apply, family_zero hℓ] at he
      exact h.avoids i (Nat.lt_of_succ_lt_succ hlt) he
  · intro h
    constructor
    · have he := iterate_minimalPeriod (f := family ℓ c) (x := 0)
      rwa [h, iterate_succ_apply, family_zero hℓ] at he
    · intro i hi he
      have hlt : i+1 < minimalPeriod (family ℓ c) 0 := by omega
      apply not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero i) hlt
      change (family ℓ c)^[i+1] 0 = 0
      rwa [iterate_succ_apply, family_zero hℓ]

/-- Theorem 1.3, written at the least period, with the polynomial expanded.
The condition `0 < n` excludes Mathlib's convention of period zero for a
nonperiodic point. -/
theorem transversality_at_period (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : minimalPeriod (family ℓ c) 0 = n) :
    (∀ j < n, deriv ((family ℓ c)^[j]) c ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      0 < ∑ j ∈ Finset.range n, t^j / deriv ((family ℓ c)^[j]) c) ∧
    deriv (fun u ↦ (family ℓ u)^[n] 0) c / deriv ((family ℓ c)^[n-1]) c =
      ∑ j ∈ Finset.range n, 1 / deriv ((family ℓ c)^[j]) c ∧
    0 < deriv (fun u ↦ (family ℓ u)^[n] 0) c / deriv ((family ℓ c)^[n-1]) c := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (firstHit_iff_minimalPeriod hℓ).mpr hp
    refine ⟨?_, ?_, ?_, transversality hℓ c n h⟩
    · intro j hj
      exact ((h.regular hℓ).mono (Nat.le_of_lt_succ hj)).deriv_ne (family_differentiable hℓ c)
    · intro t ht
      simpa only [C, P, div_eq_mul_inv] using positive_transversality hℓ c n h t ht
    · simpa only [C, P, one_pow, Nat.add_sub_cancel, div_eq_mul_inv] using critical_ratio hℓ h

/-- Equation (1.1), now with its strict sign. The local branch `x` is
constructed by inverting the signs of the critical orbit. The final
inequality is the velocity of the difference from the critical value. -/
theorem crossing_at_period (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : minimalPeriod (family ℓ c) 0 = n) :
    ∃ x : ℝ → ℝ, AnalyticAt ℝ x c ∧ x c = c ∧
      (∀ᶠ u in 𝓝 c, (family ℓ u)^[n-1] (x u) = 0) ∧
      1 - deriv x c = deriv (fun u ↦ (family ℓ u)^[n] 0) c / deriv ((family ℓ c)^[n-1]) c ∧
      deriv (fun u ↦ x u - u) c < 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (firstHit_iff_minimalPeriod hℓ).mpr hp
    obtain ⟨ha, he⟩ := h.inverse hℓ
    have hd := ha.branch_analytic.differentiableAt.hasDerivAt
    have hh := ha.local_hit hℓ
    rw [itinerary_length] at hh
    have hco := collision hℓ hd (by simpa only [he] using h) hh he
    refine ⟨_, ha.branch_analytic, he, hh, hco, ?_⟩
    apply (hd.sub (hasDerivAt_id' c)).deriv.trans_lt
    linarith [transversality hℓ c n h]

end RealPowers
