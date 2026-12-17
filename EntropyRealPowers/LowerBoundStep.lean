import EntropyRealPowers.Weight
import EntropyRealPowers.QuotientDefs

/-!
# Comparing the terms of the differentiated quotient

Suppose the quotient at `s` is positive and its values to the right
are larger. Each intermediate point in the return lies to the right
of `s`. Using the quotient there, we can estimate each term in the
decomposition of the derivative of C. We then add the estimate for
the derivative of L. The two pieces give exactly the expression in
the inequality for successive minima.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace LowerBound

variable {ℓ c s e t : ℝ} {d i : ℕ} {F : ℝ → ℝ}

/-- The time on the right is at most the number of remaining steps. -/
theorem power_comparison {q : ℝ} {k : ℕ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q < 1) (hle : i + k ≤ d) :
    t^d * (1-q) ≤ t^i * (1 - t^k*q) := by
  have h₁ : t^d ≤ t^(i+k) := pow_le_pow_of_le_one ht.1.le ht.2.le hle
  have h₂ : t^(i+k) ≤ t^i := pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_add_right i k)
  apply (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hq.le)).trans
  rw [pow_add] at *
  linarith only [h₂]

/-- Write the factor multiplying the left curvature using the quotient
at the intermediate point `z`. Positivity of L is essential here. -/
theorem quotient_identity {f : ℝ → ℝ} {z : ℝ} {k : ℕ} {v : ℝ}
    (hz : 0 < z) (hL : 0 < L f z k t) (hv : v = z ^ eta ℓ * C f z k t / L f z k t) :
    C f z k t = (1 - t^k * (Py f z k / z)) * z * v / z ^ eta ℓ := by
  have he : (1 - t^k * (Py f z k / z)) * z = L f z k t := by
    rw [L]
    field_simp
  rw [he, hv, mul_div_cancel₀ _ hL.ne', mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hz _).ne']

/-- With the two formulas for H and the quotient, the powers simplify
to the weight of Proposition 7.1. -/
theorem compare_factor {q K z v u : ℝ} {k : ℕ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hq : q < 1) (hle : i + k ≤ d)
    (hz : 0 < z) (hs : 0 < s) (hK : 0 < K) (hu : 0 < u) (huv : u ≤ v) :
    t^d * ((s / z) ^ eta ℓ * (1-q) * (z*K)) * u ≤
      s ^ eta ℓ * (t^i * K * ((1 - t^k*q) * z * v / z ^ eta ℓ)) := by
  have hpow := power_comparison ht hq hle
  have ha := mul_pos (pow_pos ht.1 d) (sub_pos.mpr hq)
  have hb := mul_le_mul hpow huv hu.le (ha.le.trans hpow)
  have hcoef := div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hs (eta ℓ)) hz) hK)
    (Real.rpow_pos_of_pos hz (eta ℓ))
  rw [Real.div_rpow hs.le hz.le]
  convert mul_le_mul_of_nonneg_left hb hcoef.le using 1 <;> ring

/-- A typical term in the sum for `-C'(s)/δ`. -/
def derivativeTerm (f : ℝ → ℝ) (s : ℝ) (d : ℕ) (t : ℝ) (i : ℕ) :=
  t^i * leftCurv f s i * C f (f^[i] s) (rightTime f s d i) t

theorem term_bound (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hF : ReturnQuotient ℓ c e t F)
    (hs : s ∈ Ioc 0 (M ℓ c)) (hes : e ≤ s) (h : FirstReturn (T ℓ c) s d)
    (hpos : 0 < F s) (hright : ∀ z ∈ Ioc s (M ℓ c), F s < F z)
    (hi : 0 < i) (hid : i < d) :
    t^d * weightTerm (T ℓ c) s d (eta ℓ) s i * F s ≤
      s ^ eta ℓ * derivativeTerm (T ℓ c) s d t i := by
  let z := (T ℓ c)^[i] s
  let k := rightTime (T ℓ c) s d i
  have hsz : s < z := h.above i hi hid
  have hz := hs.1.trans hsz
  have hM : z ≤ M ℓ c := (hc.orbit hℓ ⟨hs.1.le, hs.2⟩ i).2
  have hret : FirstReturn (T ℓ c) z k := h.from_intermediate hi hid
  have hL := (L_bounds hℓ hc hr ⟨hz, hM⟩ hret ⟨ht.1.le, ht.2.le⟩).1
  have hv := hF.finite z ⟨hes.trans hsz.le, hM⟩ k hret
  have hq := (abs_lt.mp (h.ratio_lt_one hℓ hc hr hs hi hid)).2
  have hK := h.leftCurv_pos hs.1.le hsgn hi hid
  have hle : i + k ≤ d := by
    have he := rightIndex_le_end (track (T ℓ c) s) d i
    dsimp [k, rightTime]
    omega
  rw [weightTerm, h.leftH_eq (T_differentiable hℓ c) hs.1.le hi hid, derivativeTerm,
    quotient_identity (ℓ := ℓ) hz hL hv]
  exact compare_factor ht hq hle hz hs.1 hK hpos (hright _ ⟨hsz, hM⟩).le

/-- Once the terms are compared, the inequality for successive
minima gives a lower bound on the sum from the numerator. We move
the H of the entire segment to the other side for differentiation. -/
theorem sum_bound (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hF : ReturnQuotient ℓ c e t F)
    (hs : s ∈ Ioc 0 (M ℓ c)) (hes : e ≤ s) (h : FirstReturn (T ℓ c) s d)
    (hpos : 0 < F s) (hright : ∀ z ∈ Ioc s (M ℓ c), F s < F z) :
    t^d * (1 - H (T ℓ c) s d) * F s ≤
      s ^ eta ℓ * ∑ i ∈ Finset.Ioo 0 d, derivativeTerm (T ℓ c) s d t i := by
  have hp : eta ℓ ≤ alpha ℓ / 2 := by linarith [two_eta_le_alpha ℓ]
  have hmin := successive_minima hℓ hc hr hsgn hscale (eta_pos hℓ) hp hs h
  rw [add_comm, ← sub_le_iff_le_add] at hmin
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin (pow_pos ht.1 d).le) hpos.le) ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi₀, hid⟩ := Finset.mem_Ioo.mp hi
  exact term_bound hℓ hc hr hsgn ht hF hs hes h hpos hright hi₀ hid

/-- The numerical step of the derivative test. The bound for L costs
`2η`. The term from the sum and the contribution from H in the derivative
of L add to `δ t^d`, independently of the sign of H. -/
theorem numerator_lt {C L H D v : ℝ} (hℓ : 1 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : 0 < d) (hs : 0 < s) (hv : 0 < v)
    (heq : s ^ eta ℓ * C = L * v) (hL : L < 2 * s)
    (hsum : t^d * (1-H) * v ≤ s ^ eta ℓ * D) :
    eta ℓ * s ^ (eta ℓ - 1) * C + s ^ eta ℓ * (-delta ℓ * D) <
      (1 - t^d + delta ℓ * t^d * H) * v := by
  have h₁ : eta ℓ * s ^ (eta ℓ - 1) * C ≤ 2 * eta ℓ * v := by
    rw [Real.rpow_sub_one hs.ne', mul_div_assoc', div_mul_eq_mul_div,
      mul_assoc, heq, div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      hL.le hv.le) (eta_pos hℓ).le]
  have h₂ := mul_le_mul_of_nonneg_left hsum (delta_pos hℓ).le
  have h₃ := mul_le_mul_of_nonneg_right (two_eta_le_delta ℓ) hv.le
  have h₄ := mul_pos (mul_pos (sub_pos.mpr (delta_lt_one hℓ))
    (sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hd.ne'))) hv
  linarith only [h₁, h₂, h₃, h₄]

/-- If the value at `s` lies strictly below every value on its right,
the finite formula with the return time at `s` has negative derivative.
For a strict return this is the formula on a neighborhood as well. -/
theorem quotient_deriv_neg (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hF : ReturnQuotient ℓ c e t F)
    (hs : s ∈ Ioc 0 (M ℓ c)) (hes : e ≤ s) (h : FirstReturn (T ℓ c) s d)
    (hpos : 0 < F s) (hright : ∀ z ∈ Ioc s (M ℓ c), F s < F z) :
    deriv (quotientAt ℓ c t d) s < 0 := by
  have hsum := sum_bound hℓ hc hr hsgn hscale ht hF hs hes h hpos hright
  obtain ⟨hL, hL'⟩ := L_bounds hℓ hc hr hs h ⟨ht.1.le, ht.2.le⟩
  have heq : s ^ eta ℓ * C (T ℓ c) s d t = L (T ℓ c) s d t * F s := by
    rw [hF.finite s ⟨hes, hs.2⟩ d h, quotientAt, mul_div_cancel₀ _ hL.ne']
  have hlt := numerator_lt hℓ ht h.time_pos hs.1 hpos heq hL' hsum
  have hpow := Real.hasDerivAt_rpow_const (x := s) (p := eta ℓ) (Or.inl hs.1.ne')
  have hC := decomposition_at_minimum hℓ hs.1 h.above t
  have hD : HasDerivAt (fun u ↦ L (T ℓ c) u d t)
      (1 - t^d + delta ℓ * t^d * H (T ℓ c) s d) s := by
    cases d with
    | zero => exact (Nat.lt_irrefl _ h.time_pos).elim
    | succ d => exact L_hasDerivAt hℓ (h.regular_before hℓ hs.1.le (Nat.lt_succ_self d)) t
  have hder := (hpow.fun_mul hC).fun_div hD hL.ne'
  unfold quotientAt
  rw [hder.deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos hL _)
  apply sub_neg.mpr
  refine (mul_lt_mul_of_pos_right hlt hL).trans_eq ?_
  rw [heq]
  ring

end LowerBound

end RealPowers
