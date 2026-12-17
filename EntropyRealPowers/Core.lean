import EntropyRealPowers.Orbit

/-!
# The invariant interval in the translated coordinate

For a parameter strictly between the left endpoint and `-1` we have
`1 < -c < M < -2c`. These inequalities place the critical point in
the interior of the interval and give the strict return of its right
endpoint. We record the bounds for all iterates as well.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c s : ℝ} {d : ℕ}

theorem InteriorParam.neg (h : InteriorParam ℓ c) : c < 0 := by linarith [h.2]

theorem InteriorParam.one_lt (h : InteriorParam ℓ c) : 1 < -c := by linarith [h.2]

theorem InteriorParam.pos (h : InteriorParam ℓ c) : 0 < -c := neg_pos.mpr h.neg

theorem InteriorParam.lt_aStar (h : InteriorParam ℓ c) : -c < aStar ℓ := by linarith [h.1]

theorem InteriorParam.lt_M (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) : -c < M ℓ c := by
  simpa [M] using Real.rpow_lt_rpow_of_exponent_lt h.one_lt hℓ

theorem InteriorParam.one_lt_M (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) : 1 < M ℓ c :=
  h.one_lt.trans (h.lt_M hℓ)

theorem InteriorParam.M_pos (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) : 0 < M ℓ c :=
  h.pos.trans (h.lt_M hℓ)

theorem InteriorParam.M_lt (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) : M ℓ c < 2 * (-c) := by
  have hp := Real.rpow_lt_rpow h.pos.le h.lt_aStar (sub_pos.mpr hℓ)
  rw [aStar_pow_sub hℓ, Real.rpow_sub_one h.pos.ne'] at hp
  exact (div_lt_iff₀ h.pos).mp hp

theorem InteriorParam.M_lt_pow (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) :
    M ℓ c < aStar ℓ ^ ℓ := Real.rpow_lt_rpow h.pos.le h.lt_aStar (order_pos hℓ)

theorem InteriorParam.shift_bound (h : InteriorParam ℓ c) (hℓ : 1 < ℓ)
    (hs : s ∈ Icc 0 (M ℓ c)) : |s+c| ≤ -c :=
  abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, h.M_lt hℓ]⟩

theorem InteriorParam.invariant (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) :
    MapsTo (T ℓ c) (Icc 0 (M ℓ c)) (Icc 0 (M ℓ c)) :=
  fun _ hs ↦ ⟨T_nonneg _ _ _, Real.rpow_le_rpow (abs_nonneg _)
    (h.shift_bound hℓ hs) (order_pos hℓ).le⟩

theorem InteriorParam.image_core (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) :
    T ℓ c '' Icc 0 (M ℓ c) = Icc 0 (M ℓ c) := by
  refine Subset.antisymm (h.invariant hℓ).image_subset ?_
  have hi := intermediate_value_Icc' h.pos.le (continuous_T hℓ c).continuousOn
  rw [T_critical hℓ, T_zero ℓ h.neg.le] at hi
  exact hi.trans (image_mono (Icc_subset_Icc_right (h.lt_M hℓ).le))

theorem InteriorParam.orbit (h : InteriorParam ℓ c) (hℓ : 1 < ℓ)
    (hs : s ∈ Icc 0 (M ℓ c)) (i : ℕ) : (T ℓ c)^[i] s ∈ Icc 0 (M ℓ c) :=
  (h.invariant hℓ).iterate i hs

theorem InteriorParam.T_lt_M (h : InteriorParam ℓ c) (hℓ : 1 < ℓ)
    (hs : s ∈ Ioc 0 (M ℓ c)) : T ℓ c s < M ℓ c :=
  Real.rpow_lt_rpow (abs_nonneg _) (abs_lt.mpr
    ⟨by linarith [hs.1], by linarith [hs.2, h.M_lt hℓ]⟩) (order_pos hℓ)

theorem InteriorParam.M_return (h : InteriorParam ℓ c) (hℓ : 1 < ℓ) :
    FirstReturn (T ℓ c) (M ℓ c) 1 :=
  ⟨Nat.one_pos, (h.T_lt_M hℓ ⟨h.M_pos hℓ, le_rfl⟩).le, fun _ i j ↦ by omega⟩

theorem T_iterate_nonneg (ℓ c s : ℝ) {i : ℕ} (hi : 0 < i) : 0 ≤ (T ℓ c)^[i] s := by
  cases i with
  | zero => omega
  | succ i => rw [iterate_succ_apply']; exact T_nonneg _ _ _

theorem FirstReturn.regular_before (h : FirstReturn (T ℓ c) s d)
    (hℓ : 1 < ℓ) (hs : 0 ≤ s) {n : ℕ} (hn : n < d) :
    Regular (T ℓ c) s n :=
  T_regular hℓ fun i hi hle ↦ hs.trans_lt (h.above i hi (hle.trans_lt hn))

theorem FirstReturn.regular_of_pos (h : FirstReturn (T ℓ c) s d)
    (hℓ : 1 < ℓ) (hy : 0 < (T ℓ c)^[d] s) : Regular (T ℓ c) s d := by
  apply T_regular hℓ
  intro i hi hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact hy
  · exact (hy.trans_le h.last).trans (h.above i hi hlt)

end RealPowers
