import EntropyRealPowers.Avoidance

/-!
# Uniform distortion on a regular orbit segment

We estimate the derivative of the signed inverse product `P` by splitting
off its first step. This gives a geometric series. Cauchy's mean value
theorem then controls the logarithm of the derivative directly, since
the derivative of `log |P|` divided by the derivative of the forward
iterate equals the derivative of `P`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

variable {ℓ c e x y a b : ℝ} {k j : ℕ}

theorem away_image_lower (hℓ : 1 < ℓ) (he : 0 < e) (hx : x ∈ away ℓ c e) :
    margin ℓ e ^ ℓ ≤ T ℓ c x :=
  Real.rpow_le_rpow (margin_pos ℓ he).le hx.2 (order_pos hℓ).le

/-- The bound for the curvature sum comes from the sum of inverse
derivatives of terminal subsegments. -/
def Decay.curvBound (D : Decay ℓ c e) :=
  D.A / (margin ℓ e ^ ℓ * (1 - D.r))

theorem Decay.curvBound_pos (D : Decay ℓ c e) (he : 0 < e) :
    0 < D.curvBound :=
  div_pos D.A_pos (mul_pos (Real.rpow_pos_of_pos (margin_pos ℓ he) _) (sub_pos.mpr D.r_lt))

theorem Decay.curv_partial (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (h : Safe ℓ c e x k) :
    |curv (T ℓ c) x k| ≤ D.curvBound * (1 - D.r ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf := T_differentiable hℓ c
    have hx : x ∈ away ℓ c e := h 0 (Nat.succ_pos k)
    have hb := away_image_lower hℓ he hx
    have hm := Real.rpow_pos_of_pos (margin_pos ℓ he) ℓ
    have hpos := hm.trans_le hb
    have hpiece : |P (T ℓ c) (T ℓ c x) k * (1 / T ℓ c x)| ≤ D.A * D.r ^ k / margin ℓ e ^ ℓ := by
      rw [← mul_div_assoc, mul_one, abs_div, abs_of_pos hpos]
      exact div_le_div₀ ((abs_nonneg _).trans (D.bound h.tail)) (D.bound h.tail) hm hb
    rw [Nat.add_comm k 1, curv_add hf _ 1 k, curv_one hf, iterate_one]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih h.tail) hpiece).trans_eq
    have h₁ := sub_pos.mpr D.r_lt
    rw [Decay.curvBound, Nat.add_comm 1 k, pow_succ]
    field_simp
    ring

/-- A common bound for the derivative of every inverse product on the
regular region. -/
def Decay.gradient (D : Decay ℓ c e) := delta ℓ * D.curvBound

theorem Decay.gradient_pos (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e) :
    0 < D.gradient := mul_pos (delta_pos hℓ) (D.curvBound_pos he)

theorem Decay.P_deriv_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (h : Safe ℓ c e x k) :
    |deriv (fun u ↦ P (T ℓ c) u k) x| ≤ D.gradient := by
  rw [(P_hasDerivAt hℓ (h.regular hℓ he)).deriv, abs_mul, abs_neg, abs_of_pos (delta_pos hℓ)]
  exact mul_le_mul_of_nonneg_left ((D.curv_partial hℓ he h).trans
    (mul_le_of_le_one_right (D.curvBound_pos he).le
      (sub_le_self _ (pow_pos D.r_pos _).le))) (delta_pos hℓ).le

/-- The inverse products on the segment are uniformly Lipschitz in the
initial point, even when the length of the segment is large. -/
theorem Decay.P_sub_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (hi : ∀ z ∈ uIcc x y, Safe ℓ c e z k) :
    |P (T ℓ c) y k - P (T ℓ c) x k| ≤ D.gradient * |y-x| := by
  by_cases h : y = x
  · simp [h]
  have hP (z : ℝ) (hz : z ∈ uIcc x y) := P_hasDerivAt hℓ ((hi z hz).regular hℓ he)
  obtain ⟨t, ht, ht'⟩ := exists_deriv_between (f := fun u ↦ P (T ℓ c) u k) h
    (fun z hz ↦ (hP z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hP z (uIoo_subset_uIcc_self hz)).differentiableAt.differentiableWithinAt)
  rw [ht', abs_mul]
  exact mul_le_mul_of_nonneg_right (D.P_deriv_bound hℓ he (hi _ (uIoo_subset_uIcc_self ht)))
    (abs_nonneg _)

/-- The logarithm is even on the real line in Mathlib. Cauchy's theorem
compares its difference with the displacement of the image. -/
theorem Decay.log_distortion (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (hab : a < b) (hi : ∀ z ∈ Icc a b, Safe ℓ c e z k) :
    |Real.log (P (T ℓ c) b k) - Real.log (P (T ℓ c) a k)| ≤
      D.gradient * |(T ℓ c)^[k] b - (T ℓ c)^[k] a| := by
  let g := (T ℓ c)^[k]
  let p : ℝ → ℝ := fun z ↦ P (T ℓ c) z k
  have hf := T_differentiable hℓ c
  have hd (z : ℝ) (hz : z ∈ Icc a b) : DifferentiableAt ℝ p z :=
    (P_hasDerivAt hℓ ((hi z hz).regular hℓ he)).differentiableAt
  have hlog (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (fun u ↦ Real.log (p u)) (deriv p z / p z) z :=
    (hd z hz).hasDerivAt.log (((hi z hz).regular hℓ he).P_ne hf)
  obtain ⟨t, ht, h⟩ := exists_ratio_deriv_eq_ratio_slope (fun u ↦ Real.log (p u)) hab
    (fun z hz ↦ (hlog z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hlog z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
    g (hf.iterate k).continuous.continuousOn (hf.iterate k).differentiableOn
  have ht' := Ioo_subset_Icc_self ht
  have hpt : p t = (deriv g t)⁻¹ := rfl
  rw [(hlog t ht').deriv, hpt, div_inv_eq_mul, ← mul_assoc] at h
  have hc : deriv g t ≠ 0 := ((hi t ht').regular hℓ he).deriv_ne hf
  have hratio := mul_right_cancel₀ hc h
  change |Real.log (p b) - Real.log (p a)| ≤ D.gradient * |g b - g a|
  rw [← hratio, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (D.P_deriv_bound hℓ he (hi t ht')) (abs_nonneg _)

/-- The diameter of every image is at most `M`, so the distortion factor
does not depend on the number of iterates. -/
def Decay.factor (D : Decay ℓ c e) := Real.exp (D.gradient * M ℓ c)

theorem Decay.factor_pos (D : Decay ℓ c e) : 0 < D.factor := Real.exp_pos _

theorem core_distance {v w : ℝ} (hv : v ∈ Icc 0 (M ℓ c)) (hw : w ∈ Icc 0 (M ℓ c)) :
    |v - w| ≤ M ℓ c := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hv.2, hw.1], by linarith [hw.2, hv.1]⟩

theorem Decay.ratio (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hI : Icc a b ⊆ Icc 0 (M ℓ c)) (hi : ∀ z ∈ Icc a b, Safe ℓ c e z k)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |P (T ℓ c) y k| ≤ D.factor * |P (T ℓ c) x k| := by
  have hlog : |Real.log (P (T ℓ c) y k) - Real.log (P (T ℓ c) x k)| ≤
      D.gradient * |(T ℓ c)^[k] y - (T ℓ c)^[k] x| := by
    rcases lt_trichotomy x y with h | h | h
    · exact D.log_distortion hℓ he h fun z hz ↦ hi z (Icc_subset_Icc hx.1 hy.2 hz)
    · simp [h]
    · rw [abs_sub_comm, abs_sub_comm ((T ℓ c)^[k] y)]
      exact D.log_distortion hℓ he h fun z hz ↦ hi z (Icc_subset_Icc hy.1 hx.2 hz)
  have hm := core_distance (hc.orbit hℓ (hI hy) k) (hc.orbit hℓ (hI hx) k)
  have hb := (le_abs_self _).trans (hlog.trans
    (mul_le_mul_of_nonneg_left hm (D.gradient_pos hℓ he).le))
  have hpx := abs_pos.mpr (((hi x hx).regular hℓ he).P_ne (T_differentiable hℓ c))
  have hpy := abs_pos.mpr (((hi y hy).regular hℓ he).P_ne (T_differentiable hℓ c))
  apply (Real.log_le_log_iff hpy (mul_pos D.factor_pos hpx)).mp
  rw [Real.log_mul D.factor_pos.ne' hpx.ne', Real.log_abs, Real.log_abs, Decay.factor,
    Real.log_exp]
  exact sub_le_iff_le_add.mp hb

theorem Decay.deriv_ratio (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hI : Icc a b ⊆ Icc 0 (M ℓ c)) (hi : ∀ z ∈ Icc a b, Safe ℓ c e z k)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |deriv ((T ℓ c)^[k]) y| ≤ D.factor * |deriv ((T ℓ c)^[k]) x| := by
  have h := D.ratio hℓ hc he hI hi hy hx
  have h₁ := abs_pos.mpr (((hi x hx).regular hℓ he).deriv_ne (T_differentiable hℓ c))
  have h₂ := abs_pos.mpr (((hi y hy).regular hℓ he).deriv_ne (T_differentiable hℓ c))
  rw [P, P, abs_inv, abs_inv] at h
  field_simp at h
  rw [mul_comm]
  exact h

theorem image_mvt (hℓ : 1 < ℓ) (c : ℝ) (k : ℕ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ z ∈ Icc a b, |(T ℓ c)^[k] y - (T ℓ c)^[k] x| =
      |deriv ((T ℓ c)^[k]) z| * |y-x| := by
  by_cases he : y = x
  · exact ⟨x, hx, by simp [he]⟩
  obtain ⟨z, hz, hz'⟩ := exists_deriv_between he ((continuous_T hℓ c).iterate k).continuousOn
    ((T_differentiable hℓ c).iterate k).differentiableOn
  exact ⟨z, isPreconnected_Icc.ordConnected.uIcc_subset hx hy (uIoo_subset_uIcc_self hz),
    by rw [hz', abs_mul]⟩

/-- Relative displacement of two points of a regular interval. This is
the form of distortion needed to pull a gap back to the original scale. -/
theorem Decay.relative_growth (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (he : 0 < e) (hab : a < b)
    (hI : Icc a b ⊆ Icc 0 (M ℓ c)) (hi : ∀ z ∈ Icc a b, Safe ℓ c e z k)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(T ℓ c)^[k] y - (T ℓ c)^[k] x| * (b-a) ≤ D.factor * M ℓ c * |y-x| := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  obtain ⟨t, ht, ht'⟩ := image_mvt hℓ c k hx hy
  obtain ⟨v, hv, hv'⟩ := image_mvt hℓ c k ha hb
  have hle := core_distance (hc.orbit hℓ (hI hb) k) (hc.orbit hℓ (hI ha) k)
  rw [hv', abs_of_pos (sub_pos.mpr hab)] at hle
  rw [ht', mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hratio := D.deriv_ratio hℓ hc he hI hi hv ht
  calc
    _ ≤ (D.factor * |deriv ((T ℓ c)^[k]) v|) * (b-a) :=
      mul_le_mul_of_nonneg_right hratio (sub_pos.mpr hab).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle D.factor_pos.le

/-- Once a regular image spans the margin, its inverse derivative at
*every* point is controlled by the length of the original interval. -/
theorem Decay.small_inverse (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (he : 0 < e)
    (hI : Icc a b ⊆ Icc 0 (M ℓ c)) (hi : ∀ z ∈ Icc a b, Safe ℓ c e z k)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hsep : margin ℓ e ≤ |(T ℓ c)^[k] y - (T ℓ c)^[k] x|)
    {z : ℝ} (hz : z ∈ Icc a b) :
    |P (T ℓ c) z k| ≤ D.factor / margin ℓ e * (b-a) := by
  obtain ⟨u, hu, hu'⟩ := image_mvt hℓ c k hx hy
  have hne := ((hi u hu).regular hℓ he).deriv_ne (T_differentiable hℓ c)
  rw [hu'] at hsep
  have hd : |y - x| ≤ b-a :=
    abs_sub_le_iff.mpr ⟨sub_le_sub hy.2 hx.1, sub_le_sub hx.2 hy.1⟩
  have hP : |P (T ℓ c) u k| ≤ (b-a) / margin ℓ e := by
    rw [P, abs_inv, le_div_iff₀ (margin_pos ℓ he), inv_mul_le_iff₀ (abs_pos.mpr hne)]
    exact hsep.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  refine (D.ratio hℓ hc he hI hi hu hz).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hP D.factor_pos.le

end Avoidance

end RealPowers
