import EntropyRealPowers.AvoidLength

/-!
# The series on the exceptional set

We first prove a uniform Lipschitz estimate for every inverse product
on the avoiding set. For an interval between two points we stop at the
first separation time. Terms before that time have a bounded derivative
on the whole interval. Later terms contain a common initial product,
small because the image has grown to a fixed size. Summing with the
weights `t^j` now gives a single Lipschitz bound.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

variable {ℓ c e x y a b t : ℝ} {k j : ℕ}

/-- This coefficient works for every term and every pair of initial
points in the avoiding set. -/
def Decay.productConstant (D : Decay ℓ c e) :=
  max D.gradient (2 * (D.factor / margin ℓ e) * D.A)

theorem Decay.productConstant_pos (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e) :
    0 < D.productConstant :=
  (D.gradient_pos hℓ he).trans_le (le_max_left _ _)

theorem Decay.P_bound (D : Decay ℓ c e) (h : Safe ℓ c e x k) :
    |P (T ℓ c) x k| ≤ D.A :=
  (D.bound h).trans (mul_le_of_le_one_right D.A_pos.le (pow_le_one₀ D.r_pos.le D.r_lt.le))

/-- Split a long product at the separation time. -/
theorem Decay.P_after (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (hx : x ∈ AvoidsBelow ℓ c e) (hkj : k ≤ j) :
    |P (T ℓ c) x j| ≤ |P (T ℓ c) x k| * D.A := by
  have h' := (avoidsBelow_invariant hℓ hc e).iterate k hx
  have hsafe := safe_of_avoids hℓ hc he h' (j-k)
  rw [← Nat.add_sub_of_le hkj, P_add (T_differentiable hℓ c), abs_mul]
  exact mul_le_mul_of_nonneg_left (D.P_bound hsafe) (abs_nonneg _)

theorem Decay.P_lipschitz_ordered (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (he : 0 < e)
    (hx : x ∈ AvoidsBelow ℓ c e) (hy : y ∈ AvoidsBelow ℓ c e) (hxy : x < y) (j : ℕ) :
    |P (T ℓ c) y j - P (T ℓ c) x j| ≤ D.productConstant * |y-x| := by
  have hI := Icc_subset_Icc hx.1.1 hy.1.2
  obtain ⟨k, hi, z, hz, hsep⟩ := separation_time hℓ hc hr he hxy hI hx
  rcases le_total j k with hle | hle
  · have hs : ∀ u ∈ uIcc x y, Safe ℓ c e u j := by
      rw [uIcc_of_le hxy.le]
      exact fun u hu ↦ (hi u hu).mono hle
    exact (D.P_sub_bound hℓ he hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hx' := left_mem_Icc.mpr hxy.le
  have hy' := right_mem_Icc.mpr hxy.le
  have hbound (u : ℝ) (hu : u ∈ Icc x y) (hu' : u ∈ AvoidsBelow ℓ c e) :
      |P (T ℓ c) u j| ≤ D.factor / margin ℓ e * (y-x) * D.A :=
    (D.P_after hℓ hc he hu' hle).trans (mul_le_mul_of_nonneg_right (D.small_inverse hℓ hc he hI hi hx' hz hsep hu) D.A_pos.le)
  rw [abs_of_pos (sub_pos.mpr hxy)]
  refine (abs_sub _ _).trans ((add_le_add (hbound y hy' hy) (hbound x hx' hx)).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_pos.mpr hxy).le)
  exact le_of_eq (by ring)

theorem Decay.P_lipschitz (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (he : 0 < e)
    (hx : x ∈ AvoidsBelow ℓ c e) (hy : y ∈ AvoidsBelow ℓ c e) (j : ℕ) :
    |P (T ℓ c) y j - P (T ℓ c) x j| ≤ D.productConstant * |y-x| := by
  rcases lt_trichotomy x y with h | h | h
  · exact D.P_lipschitz_ordered hℓ hc hr he hx hy h j
  · simp [h]
  · rw [abs_sub_comm, abs_sub_comm y]
    exact D.P_lipschitz_ordered hℓ hc hr he hy hx h j

/-- The series before multiplying by the scalar factor. -/
def orbitSum (ℓ c t x : ℝ) := ∑' j : ℕ, t^j * P (T ℓ c) x j

theorem weighted_summable {u : ℕ → ℝ} {B : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, |u j| ≤ B) : Summable (fun j ↦ t^j * u j) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one ht.1.le ht.2).mul_right B)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_pos ht.1 j).le]
  exact mul_le_mul_of_nonneg_left (hu j) (pow_pos ht.1 j).le

theorem weighted_bound {u : ℕ → ℝ} {B : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, |u j| ≤ B) :
    |∑' j : ℕ, t^j * u j| ≤ (1-t)⁻¹ * B := by
  have h := (weighted_summable ht hu).norm
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm h).trans
  rw [← tsum_geometric_of_lt_one ht.1.le ht.2, ← tsum_mul_right]
  refine h.tsum_le_tsum ?_ ((summable_geometric_of_lt_one ht.1.le ht.2).mul_right B)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_pos ht.1 j).le]
  exact mul_le_mul_of_nonneg_left (hu j) (pow_pos ht.1 j).le

theorem Decay.summable (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ AvoidsBelow ℓ c e) :
    Summable (fun j : ℕ ↦ t^j * P (T ℓ c) x j) :=
  weighted_summable ht fun j ↦ D.P_bound (safe_of_avoids hℓ hc he hx j)

theorem Decay.orbitSum_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ AvoidsBelow ℓ c e) :
    |orbitSum ℓ c t x| ≤ (1-t)⁻¹ * D.A :=
  weighted_bound ht fun j ↦ D.P_bound (safe_of_avoids hℓ hc he hx j)

theorem Decay.orbitSum_lipschitz (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (he : 0 < e)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ AvoidsBelow ℓ c e) (hy : y ∈ AvoidsBelow ℓ c e) :
    |orbitSum ℓ c t y - orbitSum ℓ c t x| ≤ (1-t)⁻¹ * (D.productConstant * |y-x|) := by
  unfold orbitSum
  rw [← (D.summable hℓ hc he ht hy).tsum_sub (D.summable hℓ hc he ht hx)]
  simp only [← mul_sub]
  exact weighted_bound ht (D.P_lipschitz hℓ hc hr he hx hy)

theorem eta_sub_one_neg (hℓ : 1 < ℓ) : eta ℓ - 1 < 0 := by
  linarith [two_eta_le_alpha ℓ, alpha_lt_one hℓ]

/-- On the interval starting at `e`, the scalar multiplier and its
derivative are both bounded by their absolute values at `e`. -/
theorem weight_lipschitz (hℓ : 1 < ℓ) (he : 0 < e) (hx : e ≤ x) (hy : e ≤ y) :
    |y ^ (eta ℓ - 1) - x ^ (eta ℓ - 1)| ≤
      (|eta ℓ - 1| * e ^ (eta ℓ - 1 - 1)) * |y-x| := by
  by_cases h : y = x
  · simp [h]
  have hlow (z : ℝ) (hz : z ∈ uIcc x y) : e ≤ z := (le_min hx hy).trans hz.1
  have hd (z : ℝ) (hz : z ∈ uIcc x y) :=
    Real.hasDerivAt_rpow_const (p := eta ℓ - 1) (Or.inl (he.trans_le (hlow z hz)).ne')
  obtain ⟨z, hz, heq⟩ := exists_deriv_between (f := fun u ↦ u ^ (eta ℓ - 1)) h
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (uIoo_subset_uIcc_self hz)).differentiableAt.differentiableWithinAt)
  have hz' := uIoo_subset_uIcc_self hz
  have hz₀ := he.trans_le (hlow z hz')
  rw [heq, (hd z hz').deriv, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz₀ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos he (hlow z hz') (by linarith [eta_sub_one_neg hℓ]))
    (abs_nonneg _)) (abs_nonneg _)

theorem seriesAt_eq (hx : 0 < x) (ℓ c t : ℝ) :
    seriesAt ℓ c t x = x ^ (eta ℓ - 1) * orbitSum ℓ c t x := by
  rw [Real.rpow_sub_one hx.ne', seriesAt, orbitSum, div_mul_eq_mul_div]

/-- The image of the exceptional set is controlled by a Lipschitz
estimate for the *whole* function, including the power of the start. -/
theorem Decay.series_lipschitz (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) (he : 0 < e)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ NoStrictReturn ℓ c e, ∀ y ∈ NoStrictReturn ℓ c e,
      |seriesAt ℓ c t y - seriesAt ℓ c t x| ≤ L * |y-x| := by
  have hA := D.A_pos
  have hC := D.productConstant_pos hℓ he
  have hpos := sub_pos.mpr ht.2
  let B := |eta ℓ - 1| * e ^ (eta ℓ - 1 - 1)
  refine ⟨e ^ (eta ℓ - 1) * ((1-t)⁻¹ * D.productConstant) + B * ((1-t)⁻¹ * D.A),
    by dsimp [B]; positivity, ?_⟩
  intro x hx y hy
  have hx' := noStrictReturn_subset he hx
  have hy' := noStrictReturn_subset he hy
  have hx₀ := he.trans_le hx.1.1
  have hy₀ := he.trans_le hy.1.1
  have h₁ := D.orbitSum_lipschitz hℓ hc hr he ht hx' hy'
  have h₂ := D.orbitSum_bound hℓ hc he ht hx'
  have h₃ := weight_lipschitz hℓ he hx.1.1 hy.1.1
  have h₄ : |y ^ (eta ℓ - 1)| ≤ e ^ (eta ℓ - 1) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hy₀ _)]
    exact Real.rpow_le_rpow_of_nonpos he hy.1.1 (eta_sub_one_neg hℓ).le
  rw [seriesAt_eq hy₀, seriesAt_eq hx₀]
  have hsplit : y ^ (eta ℓ - 1) * orbitSum ℓ c t y - x ^ (eta ℓ - 1) * orbitSum ℓ c t x =
      y ^ (eta ℓ - 1) * (orbitSum ℓ c t y - orbitSum ℓ c t x) +
      (y ^ (eta ℓ - 1) - x ^ (eta ℓ - 1)) * orbitSum ℓ c t x := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h₄ h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul h₃ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₃))).trans_eq ?_
  dsimp [B]
  ring

/-- Lemma 8.2, the smallness of the exceptional values. This applies
to the series at every exceptional point, including periodic minima. -/
theorem series_image_length_zero (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c))
    (he : e ∈ Ioo 0 (M ℓ c)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    LengthZero (seriesAt ℓ c t '' NoStrictReturn ℓ c e) := by
  obtain ⟨D⟩ := decay_exists hℓ hr he.1
  obtain ⟨L, hL, hF⟩ := D.series_lipschitz hℓ hc hr he.1 ht
  exact (relative_gaps hℓ hc hr he).image_length_zero (hc.M_pos hℓ).le
    (noStrictReturn_subset he.1) (fun x hx ↦ (noStrictReturn_subset he.1 hx).1) hL hF

/-- Split the infinite sum at an arbitrary time. For a periodic input
this gives the cancellation required for continuity without having to
introduce the least period. -/
theorem orbitSum_split (hℓ : 1 < ℓ)
    (hs : Summable (fun j : ℕ ↦ t^j * P (T ℓ c) x j)) (k : ℕ) :
    orbitSum ℓ c t x = C (T ℓ c) x k t +
      t^k * P (T ℓ c) x k * orbitSum ℓ c t ((T ℓ c)^[k] x) := by
  unfold orbitSum C
  rw [← hs.sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [Nat.add_comm j, pow_add, P_add (T_differentiable hℓ c)]
  ring

/-- The finite and infinite definitions coincide at every positive
return time of a periodic minimum. The time may be a multiple of its
least period. -/
theorem quotientAt_periodic (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ NoStrictReturn ℓ c e) (hk : 0 < k) (h : (T ℓ c)^[k] x = x) :
    0 < L (T ℓ c) x k t ∧ quotientAt ℓ c t k x = seriesAt ℓ c t x := by
  have hx₀ := he.trans_le hx.1.1
  have hx' := noStrictReturn_subset he hx
  have hb := hr.cycle_bound hk h hx₀ (fun i _ ↦ he.trans_le (hx'.2 i))
  have hlt : |t^k * Py (T ℓ c) x k| < x := by
    rw [abs_mul, abs_of_pos (pow_pos ht.1 k)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)).trans_lt hb
  have hpos : 0 < L (T ℓ c) x k t := sub_pos.mpr (abs_lt.mp hlt).2
  obtain ⟨D⟩ := decay_exists hℓ hr he
  have heq := orbitSum_split hℓ (D.summable hℓ hc he ht hx') k
  rw [h] at heq
  refine ⟨hpos, ?_⟩
  change x ^ eta ℓ * C (T ℓ c) x k t / L (T ℓ c) x k t = x ^ eta ℓ * orbitSum ℓ c t x / x
  rw [div_eq_div_iff hpos.ne' hx₀.ne', L, Py, h]
  linear_combination -(x ^ eta ℓ * x) * heq

end Avoidance

end RealPowers
