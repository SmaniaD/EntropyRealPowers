import EntropyRealPowers.LastShortConstants

/-!
# Two bounds on the available logarithmic length

The two displacement inequalities give different restrictions on how
the interval can be divided. The first uses the value of the inverse
at zero. The second uses its displacement between `Z` and `t`. We prove
both restrictions before replacing `K` by its uniform upper bound.
-/

noncomputable section

namespace RealPowers.Last.Short

open Real

/-- Contribution from the first interval to the bound on the three lengths. -/
def r (v : Data) : ℝ := 2 * v.p / (v.U * v.C)

/-- The displacement still available after subtracting the last length. -/
def f (v : Data) : ℝ :=
  ceiling (v.α ^ 2) * v.p * v.barΛ - v.barΛ * v.U / (Q v.α v.U * (1 - v.h))

/-- Maximum in the auxiliary variable `h`. -/
def φ (x : ℝ) : ℝ := (x - 1) ^ 2 / (4 * x)

variable {v : Data} {p : Prefix}

theorem r_pos (h : Bounds v) : 0 < r v :=
  div_pos (mul_pos (by norm_num) h.p_pos) (mul_pos h.U_pos h.C_pos)

theorem r_width (h : Bounds v) (hw : v.Widths) :
    r v + v.barΛ / (Q v.α v.U * v.h * (1 - v.h)) ≤ 1 :=
  le_trans hw (div_le_self zero_le_one (R₀_one h.U_pos))

theorem r_lt (h : Bounds v) (hw : v.Widths) : r v < 1 :=
  (lt_add_of_pos_right _ (div_pos h.bar_pos
    (mul_pos (mul_pos h.Q_pos h.h_pos) h.h_sub_pos))).trans_le (r_width h hw)

theorem bar_bound (h : Bounds v) (hw : v.Widths) :
    v.barΛ ≤ Q v.α v.U * v.h * (1 - v.h) * (1 - r v) := by
  have hu := le_sub_iff_add_le'.mpr (r_width h hw)
  rw [div_le_iff₀ (mul_pos (mul_pos h.Q_pos h.h_pos) h.h_sub_pos), mul_comm] at hu
  exact hu

theorem Kr_eq (h : Bounds v) :
    K v * r v = ceiling (v.α ^ 2) * v.p * Q v.α v.U / v.U := by
  have hU := h.U_pos
  have hC := h.C_pos
  unfold K r
  field_simp

theorem M'_gt (h : Bounds v) : 1 < M' v.U :=
  Real.one_lt_exp_iff.mpr (add_pos zero_lt_one h.U_pos)

/-- Write the total displacement as `p L barΛ τ` and replace `τ` by
its upper bound. -/
theorem s_upper (h : Bounds v) (c : Chain v) :
    v.s ≤ v.L * (ceiling (v.α ^ 2) * v.p * v.barΛ) := by
  apply (mul_le_mul_of_nonneg_left c.τ_le h.m_pos.le).trans
  unfold Data.m Data.Λ
  exact le_of_eq (by ring)

/-- The inequality obtained by adding `s` to the estimate on `1-s`. -/
theorem room_left (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    1 / v.L < v.U * (1 - r v) + f v := by
  have hl : r v * v.U ≤ log p.Y := k.tangents.log_first h
  have hr := k.tangents.log_last h
  rw [Real.log_div (exp_pos _).ne' k.tangents.Z_pos.ne', Real.log_exp] at hr
  rw [div_lt_iff₀ h.L_pos, f]
  linarith only [k.log_left h, s_upper h c,
    mul_le_mul_of_nonneg_left hl h.L_pos.le, mul_le_mul_of_nonneg_left hr h.L_pos.le]

/-- On the right, subtract the displacement of the prefix instead. -/
theorem room_right (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    v.p * v.U ≤ 1 - p.g (exp v.U) ∧ 1 - p.g (exp v.U) ≤ v.L * f v := by
  refine ⟨h.E_ge.trans k.left_area, ?_⟩
  unfold f
  linarith only [k.log_right h, s_upper h c,
    mul_le_mul_of_nonneg_left (k.tangents.log_last h) h.L_pos.le]

theorem f_pos (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) : 0 < f v := by
  have h₁ := room_right h c k
  exact pos_of_mul_pos_right ((mul_pos h.p_pos h.U_pos).trans_le (h₁.1.trans h₁.2))
    h.L_pos.le

theorem inverse_factor (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    1 / D v.α ≤ (M' v.U - 1) / v.L + f v := by
  have hD := D_pos h
  have hL := h.L_pos
  have hl : v.L ≤ D v.α * (M' v.U - p.g (exp v.U)) := k.L_bound h
  have hr := mul_le_mul_of_nonneg_left (room_right h c k).2 hD.le
  field_simp
  linarith only [hl, hr]

/-- An increase of the displacement increases its ratio to the sum
of itself and a fixed positive length. -/
theorem f_lower (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    v.p * v.U / (D v.α * (M' v.U - 1 + v.p * v.U)) ≤ f v := by
  have hD := D_pos h
  have hM := sub_pos.mpr (M'_gt h)
  have hp := mul_pos h.p_pos h.U_pos
  have hz := room_right h c k
  have h₁ : v.L ≤ D v.α * (M' v.U - p.g (exp v.U)) := k.L_bound h
  have h₂ : 0 < M' v.U - p.g (exp v.U) := sub_pos.mpr (k.z_lt h)
  apply le_trans (b := (1 - p.g (exp v.U)) / (D v.α * (M' v.U - p.g (exp v.U))))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hz.1 (mul_pos hD hM).le]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hz.2, mul_le_mul_of_nonneg_right h₁ (f_pos h c k).le]

theorem f_eq (h : Bounds v) :
    f v = v.barΛ * v.U / (Q v.α v.U * (1 - v.h)) * (K v * r v * (1 - v.h) - 1) := by
  have hQ := h.Q_pos
  have hU := h.U_pos
  have hh := h.h_sub_pos
  rw [Kr_eq h, f]
  field_simp

theorem Kr_gap (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    0 < K v * r v * (1 - v.h) - 1 := by
  have hf := f_pos h c k
  rw [f_eq h] at hf
  exact pos_of_mul_pos_right hf
    (div_pos (mul_pos h.bar_pos h.U_pos) (mul_pos h.Q_pos h.h_sub_pos)).le

theorem Kr_gt (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) : 1 < K v * r v :=
  (sub_pos.mp (Kr_gap h c k)).trans_le
    (mul_le_of_le_one_right (mul_pos (K_pos h) (r_pos h)).le (sub_le_self _ h.h_pos.le))

/-- The difference from the maximum is a single square divided by `4x`. -/
theorem φ_max {x : ℝ} (hx : 0 < x) (y : ℝ) : y * (x * (1 - y) - 1) ≤ φ x := by
  rw [φ, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2 * x * y - (x - 1))]

theorem f_upper (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    f v ≤ v.U * (1 - r v) * φ (K v * r v) := by
  have hQ := h.Q_pos
  have hh := h.h_sub_pos
  have hu := h.U_pos
  have hr := sub_pos.mpr (r_lt h (k.widths h))
  have hb : v.barΛ * v.U / (Q v.α v.U * (1 - v.h)) ≤ v.U * (1 - r v) * v.h := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (bar_bound h (k.widths h)) hu.le]
  rw [f_eq h]
  apply (mul_le_mul_of_nonneg_right hb (Kr_gap h c k).le).trans
  rw [mul_assoc (v.U * (1 - r v))]
  exact mul_le_mul_of_nonneg_left (φ_max (mul_pos (K_pos h) (r_pos h)) v.h) (mul_pos hu hr).le

/-- The first inequality favours a small `r`, since it contains `1-r`. -/
theorem room_one (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    1 < D v.α * v.U * (1 - r v) * (M' v.U - 1 + M' v.U * φ (K v * r v)) := by
  have hl := inverse_factor h c k
  have h₁ := mul_lt_mul_of_pos_left (room_left h c k) (sub_pos.mpr (M'_gt h))
  rw [mul_one_div] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (f_upper h c k) (M'_pos v.U).le
  have h₃ : 1 / D v.α < v.U * (1 - r v) * (M' v.U - 1 + M' v.U * φ (K v * r v)) := by
    linarith only [hl, h₁, h₂]
  linarith only [(div_lt_iff₀ (D_pos h)).mp h₃]

theorem φ_eq {x : ℝ} (hx : 0 < x) : φ x = x / 4 * (1 - 1 / x) ^ 2 := by
  unfold φ
  field_simp

theorem f_upper_eq (h : Bounds v) :
    v.U * (1 - r v) * φ (K v * r v) =
      v.p / 4 * (ceiling (v.α ^ 2) * Q v.α v.U) * ((1 - r v) * (1 - 1 / (K v * r v)) ^ 2) := by
  rw [φ_eq (mul_pos (K_pos h) (r_pos h))]
  have h₁ : v.U * (K v * r v) = ceiling (v.α ^ 2) * v.p * Q v.α v.U := by
    rw [Kr_eq h, mul_div_cancel₀ _ h.U_pos.ne']
  linarith only [congrArg (fun x => x * ((1 - r v) * (1 - 1 / (K v * r v)) ^ 2)) h₁]

/-- The second inequality prevents `K r` from being too close to one.
We clear the positive denominator to simplify the final comparison. -/
theorem room_two (h : Bounds v) (c : Chain v) (k : PrefixBounds v p) :
    4 * v.U ≤ D v.α * ceiling (v.α ^ 2) * Q v.α v.U * (M' v.U - 1 + v.U ^ 2 / 2) *
      ((1 - r v) * (1 - 1 / (K v * r v)) ^ 2) := by
  have hD := D_pos h
  have hp := h.p_pos
  have hu := h.U_pos
  have hm := sub_pos.mpr (M'_gt h)
  have hf := (f_lower h c k).trans (f_upper h c k)
  rw [f_upper_eq h, div_le_iff₀ (by positivity)] at hf
  have ha : v.p * v.U ≤ v.U ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right h.p_le hu.le]
  let A := (1 - r v) * (1 - 1 / (K v * r v)) ^ 2
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr (r_lt h (k.widths h)).le) (sq_nonneg _)
  have h₁ : 4 * v.U ≤ D v.α * ceiling (v.α ^ 2) * Q v.α v.U *
      (M' v.U - 1 + v.p * v.U) * A := by
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold A
    linarith only [hf]
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right ha _)
      (mul_pos (mul_pos hD (ceiling_pos _)) h.Q_pos).le) hA)

/-- On `[1,∞)` both factors in the expression for `φ` increase. -/
theorem gap_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (1 - 1 / x) ^ 2 ≤ (1 - 1 / y) ^ 2 := by
  have hp := zero_lt_one.trans_le hx
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hx)))
    (sub_le_sub_left (one_div_le_one_div_of_le hp hxy) _) 2

theorem φ_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : φ x ≤ φ y := by
  have hp := zero_lt_one.trans_le hx
  have hp' := hp.trans_le hxy
  rw [φ_eq hp, φ_eq hp']
  exact mul_le_mul (div_le_div_of_nonneg_right hxy (by norm_num)) (gap_mono hx hxy)
    (sq_nonneg _) (by positivity)

/-- The two constraints after replacing the orbit-dependent coefficient
by the upper bound depending only on `α`. -/
structure Constraints (v : Data) : Prop where
  r_lt : r v < 1
  gap : 1 < K₀ v.α * r v
  one : 1 < D v.α * v.U * (1 - r v) * (M' v.U - 1 + M' v.U * φ (K₀ v.α * r v))
  two : 4 * v.U ≤ D v.α * ceiling (v.α ^ 2) * Q v.α v.U * (M' v.U - 1 + v.U ^ 2 / 2) *
    ((1 - r v) * (1 - 1 / (K₀ v.α * r v)) ^ 2)

theorem constraints (h : Bounds v) (c : Chain v) (hc : Cycle v) (k : PrefixBounds v p)
    (hu : v.U ≤ 0.48) : Constraints v := by
  have hr := r_lt h (k.widths h)
  have hg := Kr_gt h c k
  have hkr := mul_le_mul_of_nonneg_right (K_le h hc hu) (r_pos h).le
  have hD := D_pos h
  have hr' := sub_pos.mpr hr
  have hM := M'_pos v.U
  have hm := sub_pos.mpr (M'_gt h)
  have ht := ceiling_pos (v.α ^ 2)
  have hq := h.Q_pos
  have hU := h.U_pos
  refine ⟨hr, hg.trans_le hkr, ?_, ?_⟩
  · apply (room_one h c k).trans_le
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (φ_mono hg.le hkr) hM.le) _) (by positivity)
  · apply (room_two h c k).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gap_mono hg.le hkr) hr'.le) (by positivity)

end RealPowers.Last.Short
