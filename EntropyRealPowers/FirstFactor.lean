import EntropyRealPowers.DisplacementEndpoint

/-!
# The two terms at the first displacement

We compare the factor (exp(2u)−1)/(BᵤWᵤ) at two values of u. It is
twice the product of sinh(u)/Bᵤ and the reciprocal of E(u). Both
factors increase. The derivative used for the first factor reduces
to a product of two nonnegative hyperbolic sines.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

theorem E_anti (hα : 0 < α) (ha : α < 1) : AntitoneOn (E α) (Ici 0) := by
  have hd := E_deriv hα
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
  · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (exp_pos _).le)
      (B_nonneg hα (interior_subset hx))

theorem sinh_compare (hα : 0 < α) (ha : α < 1) (hu : 0 ≤ u) :
    0 ≤ cosh u * B α u - sinh u * A α u := by
  have he := Last.le_of_nonneg_deriv
    (f := fun z ↦ cosh z * B α z - sinh z * A α z)
    (d := fun z ↦ (1-α^2) * sinh z * B α z) hu
    (fun z _ ↦ (((hasDerivAt_cosh z).fun_mul (B_deriv hα z)).sub
      ((hasDerivAt_sinh z).fun_mul (A_deriv hα z))).congr_deriv (by ring))
    (fun z hz ↦ mul_nonneg (mul_nonneg (by nlinarith) (sinh_nonneg_iff.mpr hz.1))
      (B_nonneg hα hz.1))
  simpa only [B_zero,sinh_zero,mul_zero,zero_mul,sub_zero] using he

theorem sinh_ratio_mono (hα : 0 < α) (ha : α < 1) (hu : 0 < u) (huv : u ≤ v) :
    sinh u / B α u ≤ sinh v / B α v := by
  exact Last.le_of_nonneg_deriv (f := fun z ↦ sinh z / B α z)
    (d := fun z ↦ (cosh z * B α z - sinh z * A α z)/(B α z)^2) huv
    (fun z hz ↦ (hasDerivAt_sinh z).div (B_deriv hα z) (B_pos hα (hu.trans_le hz.1)).ne')
    (fun z hz ↦ div_nonneg (sinh_compare hα ha (hu.le.trans hz.1)) (sq_nonneg _))

theorem sinh_exp (u : ℝ) : exp (2*u) - 1 = 2*exp u*sinh u := by
  rw [two_mul,exp_add,sinh_eq,exp_neg]
  field_simp

theorem first_ratio (α u : ℝ) :
    (exp (2*u)-1)/(B α u*W α u) = 2 * (sinh u / B α u) / E α u := by
  rw [sinh_exp,E,exp_neg]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem first_ratio_mono (hα : 0 < α) (ha : α < 1) (hu : 0 < u) (huv : u ≤ v) :
    (exp (2*u)-1)/(B α u*W α u) ≤ (exp (2*v)-1)/(B α v*W α v) := by
  rw [first_ratio,first_ratio]
  have hv := hu.trans_le huv
  have hh := sinh_nonneg_iff.mpr hv.le
  have hb := B_pos hα hv
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (sinh_ratio_mono hα ha hu huv) (by norm_num))
    (E_pos hα hv.le) ((E_anti hα ha) hu.le hv.le huv)

theorem sum_endpoint (hα : 0 < α) (ha : α < 1) :
    (exp (2*(L₀ α/2))-1)/(B α (L₀ α/2)*W α (L₀ α/2)) +
      2*(B α (L₀ α/2)/W α (L₀ α/2)) = Ω α := by
  have hb := B_pos hα (half_pos (L₀_pos hα ha))
  have hd := d₀_pos α
  rw [show 2*(L₀ α/2) = L₀ α by ring,W,A_endpoint hα ha,Ω]
  congr 1
  · rw [show d₀ α*B α (L₀ α/2) + B α (L₀ α/2) = (1+d₀ α)*B α (L₀ α/2) by ring]
    field_simp
    linarith only [congrArg (fun t ↦ (exp (L₀ α)-1)*t) (B_endpoint hα ha)]
  · field_simp
    ring

theorem first_sum_le (hα : 0 < α) (ha : α < 1) (hu : 0 < u) (hu' : u ≤ L₀ α/2) :
    (exp (2*u)-1)/(B α u*W α u) + 2*(B α u/W α u) ≤ Ω α := by
  rw [← sum_endpoint hα ha]
  exact add_le_add (first_ratio_mono hα ha hu hu')
    (mul_le_mul_of_nonneg_left (B_ratio_mono hα hu.le hu') (by norm_num))

/-- Complete a square to estimate the displacement divided by the
inverse derivative at the meeting. -/
theorem factor_le_κ {d : ℝ} (hα : 0 < α) (ha : α < 1) (hd : ρ₀ α ≤ d) (u : ℝ) :
    2*B α u * (A α u-d*B α u) ≤ κ₀ α := by
  have ht := κ₀_pos α
  have he : κ₀ α * (κ₀ α - 2*B α u * (A α u-ρ₀ α*B α u)) =
      (κ₀ α * A α u - B α u)^2 := by
    linarith only [congrArg (fun v ↦ v * κ₀ α ^ 2) (A_sq hα u),
      congrArg (fun v ↦ v * B α u ^ 2) (κ₀_identity hα ha)]
  have hh := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) he.ge) ht
  linarith only [hh, mul_le_mul_of_nonneg_right hd (sq_nonneg (B α u))]

end Displacement

end RealPowers
