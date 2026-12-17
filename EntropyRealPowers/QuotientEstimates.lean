import EntropyRealPowers.Quotient
import EntropyRealPowers.ExpansionFormulas

/-!
# Estimates for subsegments and finite covers

This file records three facts used in Section 8. An arbitrary Lipschitz
image preserves the finite-cover definition of length zero. On a return
the two geometric bounds have a common constant, including when the
last image is zero. On the set of avoiding orbits we give an explicit
bound for each tail of the infinite sum, uniform even in the weight.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

variable {S : Set ℝ} {F : ℝ → ℝ} {K ℓ c e x y t : ℝ} {d i j k : ℕ}

/-- Cover each image piece by an interval centered at one of its
values. This pays a harmless factor of two and requires neither the
extrema of the piece nor compactness of S. -/
theorem covered_intervalUnion (hK : 0 ≤ K)
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ K*|y-x|) (I : List (ℝ × ℝ)) :
    Covered (F '' (S ∩ intervalUnion I)) (2*K*totalLength I) := by
  induction I with
  | nil => exact ⟨[],by simp [intervalUnion],by simp [totalLength]⟩
  | cons p I ih =>
    have hc : Covered (F '' (S ∩ Icc p.1 p.2)) (2*K*|p.2-p.1|) := by
      rcases le_or_gt p.1 p.2 with hp | hp
      · rw [abs_of_nonneg (sub_nonneg.mpr hp)]
        exact covered_image hK hF hp
      · exact ⟨[],by simp [Icc_eq_empty_of_lt hp],by simp [totalLength]; positivity⟩
    rw [intervalUnion, inter_union_distrib_left, image_union]
    change Covered _ (2*K*(|p.2-p.1|+totalLength I))
    rw [mul_add]
    exact hc.union ih

theorem LengthZero.image (h : LengthZero S) (hK : 0 ≤ K)
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ K*|y-x|) : LengthZero (F '' S) := by
  intro ε hε
  obtain ⟨I, hI, hi⟩ := h (ε/(2*K+1)) (by positivity)
  have hc := covered_intervalUnion hK hF I
  rw [inter_eq_self_of_subset_left hI] at hc
  obtain ⟨J,hJ,hj⟩ := hc
  refine ⟨J,hJ,hj.trans_lt ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hi
  linarith only [hi,totalLength_nonneg I]

/-- An input interval for an iterate supplies every shorter segment
starting later, including one of length zero. -/
theorem Safe.subsegment (h : Safe ℓ c e x k) (hle : i+j ≤ k) :
    Safe ℓ c e ((T ℓ c)^[i] x) j := by
  intro n hn
  rw [← iterate_add_apply]
  exact h _ (by omega)

/-- The last factor is bounded by αa when multiplied by its image.
One extra factor 1/r lets us use the full length of the segment in
the exponent even when the last input equals the critical point. -/
def Decay.returnConstant (D : Decay ℓ c e) :=
  D.A * max 1 (alpha ℓ * (-c) / D.r)

theorem Decay.A_le_returnConstant (D : Decay ℓ c e) : D.A ≤ D.returnConstant :=
  le_mul_of_one_le_right D.A_pos.le (le_max_left _ _)

theorem Decay.return_before (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (hx : x ∈ Icc e (M ℓ c)) (h : FirstReturn (T ℓ c) x d)
    (hij : i ≤ j) (hjd : j < d) :
    |P (T ℓ c) ((T ℓ c)^[i] x) (j-i)| ≤ D.returnConstant * D.r ^ (j-i) := by
  exact (D.bound ((safe_before_return hℓ hc he hx h hjd).subsegment
    (Nat.add_sub_of_le hij).le)).trans
    (mul_le_mul_of_nonneg_right D.A_le_returnConstant (pow_pos D.r_pos _).le)

theorem Decay.return_last (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (hx : x ∈ Icc e (M ℓ c)) (h : FirstReturn (T ℓ c) x d)
    (hid : i < d) :
    |Py (T ℓ c) ((T ℓ c)^[i] x) (d-i)| ≤ D.returnConstant * D.r ^ (d-i) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hid).ne'
  have hsafe := (safe_before_return hℓ hc he hx h (show i+m < d by omega)).subsegment
    (le_refl (i+m))
  have hp := D.bound hsafe
  have hb := hc.shift_bound hℓ (hc.orbit hℓ
    (hc.orbit hℓ ⟨he.le.trans hx.1, hx.2⟩ i) m)
  rw [hm,Py_succ hℓ,abs_mul,abs_mul,abs_of_pos (alpha_pos hℓ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (alpha_pos hℓ).le) hb
    (abs_nonneg _) (mul_nonneg (alpha_pos hℓ).le ((abs_nonneg _).trans hp))).trans ?_
  have hr := D.r_pos
  have hA := D.A_pos
  calc
    _ = D.A * (alpha ℓ * (-c) / D.r) * D.r ^ (m+1) := by
      rw [pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le) (by positivity)

/-- Bound the absolute sum of every tail simultaneously for all
points of Xₑ and every weight between zero and one. -/
theorem Decay.tail_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ AvoidsBelow ℓ c e) (k : ℕ) :
    Summable (fun j : ℕ ↦ |t^(k+j)*P (T ℓ c) x (k+j)|) ∧
      (∑' j : ℕ, |t^(k+j)*P (T ℓ c) x (k+j)|) ≤ D.A * D.r^k / (1-D.r) := by
  have hgeom := (summable_geometric_of_lt_one D.r_pos.le D.r_lt).mul_left (D.A * D.r^k)
  have hb (j : ℕ) : |t^(k+j)*P (T ℓ c) x (k+j)| ≤ D.A*D.r^k * D.r^j := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),mul_assoc,← pow_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (D.bound (safe_of_avoids hℓ hc he hx _))
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hb hgeom
  refine ⟨hs,(hs.tsum_le_tsum hb hgeom).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one D.r_pos.le D.r_lt,div_eq_mul_inv]

/-- If every point in an interval is regular for k steps, the inverse
bound controls the ratio of the initial distance to the final distance.
The mean value theorem supplies the same intermediate point for the
whole composition. -/
theorem Decay.pullback (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (hS : IsPreconnected S) (hi : ∀ z ∈ S, Safe ℓ c e z k) (hx : x ∈ S) (hy : y ∈ S) :
    |y-x| ≤ D.A*D.r^k * |(T ℓ c)^[k] y - (T ℓ c)^[k] x| := by
  by_cases h : y = x
  · simp [h]
  have hf := (T_differentiable hℓ c).iterate k
  obtain ⟨z,hz,hz'⟩ := exists_deriv_between (f := (T ℓ c)^[k]) h
    hf.continuous.continuousOn hf.differentiableOn
  have hs := hi z (hS.ordConnected.uIcc_subset hx hy (uIoo_subset_uIcc_self hz))
  have hd := abs_pos.mpr ((hs.regular hℓ he).deriv_ne (T_differentiable hℓ c))
  have hb := D.bound hs
  rw [P, abs_inv, inv_le_iff_one_le_mul₀ hd] at hb
  rw [hz', abs_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) hb

/-- The distortion bound from Section 8 with the constants in the
article. Applying the preceding estimate at each time gives a geometric
sum. We express the partial sum as (1−rᵏ)/(1−r). -/
theorem Decay.distortion_partial (D : Decay ℓ c e) (hℓ : 1 < ℓ) (he : 0 < e)
    (hS : IsPreconnected S) (hi : ∀ z ∈ S, Safe ℓ c e z k) (hx : x ∈ S) (hy : y ∈ S) :
    |Real.log (deriv ((T ℓ c)^[k]) y) - Real.log (deriv ((T ℓ c)^[k]) x)| ≤
      ((ℓ-1)/margin ℓ e) * D.A * ((1-D.r^k)/(1-D.r)) *
      |(T ℓ c)^[k] y - (T ℓ c)^[k] x| := by
  induction k generalizing S x y with
  | zero => simp
  | succ k ih =>
    have hm := margin_pos ℓ he
    have hL := div_pos (sub_pos.mpr hℓ) hm
    have hA := D.A_pos
    have hr := D.r_pos
    have hδ := sub_pos.mpr D.r_lt
    have hreg (z : ℝ) (hz : z ∈ away ℓ c e) :
        ContDiffAt ℝ 2 (T ℓ c) z ∧ deriv (T ℓ c) z ≠ 0 :=
      ⟨(T_analyticAt ℓ c (away_regular he hz)).contDiffAt,
        T_deriv_ne hℓ (T_pos_away hℓ (away_regular he hz))⟩
    have hbound (z : ℝ) (hz : z ∈ away ℓ c e) :
        |nonlinearity (T ℓ c) z| ≤ (ℓ-1)/margin ℓ e := by
      rw [(T_local_formulas hℓ (away_regular he hz)).1,abs_div,abs_of_pos (sub_pos.mpr hℓ)]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hℓ.le) hm hz.2
    have hsub : uIcc x y ⊆ away ℓ c e :=
      fun z hz ↦ hi z (hS.ordConnected.uIcc_subset hx hy hz) 0 (Nat.succ_pos k)
    have hb := Expansion.distortion_step hreg hbound hsub
    have hp := (D.pullback hℓ he hS hi hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le D.r_lt.le (Nat.le_succ k)) hA.le) (abs_nonneg _))
    have h₁ := hb.trans (mul_le_mul_of_nonneg_left hp hL.le)
    have h₂ := ih (hS.image _ (continuous_T hℓ c).continuousOn)
      (by rintro _ ⟨z,hz,rfl⟩; exact (hi z hz).tail)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have hsplit (z : ℝ) (hz : z ∈ S) :
        Real.log (deriv ((T ℓ c)^[k+1]) z) = Real.log (deriv (T ℓ c) z) +
          Real.log (deriv ((T ℓ c)^[k]) (T ℓ c z)) := by
      rw [Nat.add_comm, deriv_iterate_add (T_differentiable hℓ c), iterate_one,
        Real.log_mul (hreg z (hi _ hz 0 (Nat.succ_pos _))).2
          (((hi _ hz).tail.regular hℓ he).deriv_ne (T_differentiable hℓ c))]
    rw [hsplit y hy, hsplit x hx, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [iterate_succ_apply, iterate_succ_apply, pow_succ]
    field_simp
    ring

theorem Decay.distortion (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (he : 0 < e) (hS : IsPreconnected S) (hI : S ⊆ Icc 0 (M ℓ c))
    (hi : ∀ z ∈ S, Safe ℓ c e z k) (hx : x ∈ S) (hy : y ∈ S) :
    |Real.log (|deriv ((T ℓ c)^[k]) y| / |deriv ((T ℓ c)^[k]) x|)| ≤
      2*(ℓ-1)*D.A*M ℓ c / (e ^ alpha ℓ * (1-D.r)) := by
  have hpx := ((hi x hx).regular hℓ he).deriv_ne (T_differentiable hℓ c)
  have hpy := ((hi y hy).regular hℓ he).deriv_ne (T_differentiable hℓ c)
  rw [Real.log_div (abs_pos.mpr hpy).ne' (abs_pos.mpr hpx).ne', Real.log_abs, Real.log_abs]
  have hL := div_pos (sub_pos.mpr hℓ) (margin_pos ℓ he)
  have hA := D.A_pos
  have hδ := sub_pos.mpr D.r_lt
  have hm := core_distance (hc.orbit hℓ (hI hy) k) (hc.orbit hℓ (hI hx) k)
  have hp := div_le_div_of_nonneg_right (sub_le_self 1 (pow_pos D.r_pos k).le) hδ.le
  refine (D.distortion_partial hℓ he hS hi hx hy).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hp (mul_pos hL hA).le)
      hm (abs_nonneg _) (by positivity)).trans_eq ?_)
  rw [margin]
  have he' := Real.rpow_pos_of_pos he (alpha ℓ)
  field_simp

end Avoidance

variable {f F : ℝ → ℝ} {ℓ c e x t : ℝ} {d : ℕ}

/-- A return to equality identifies both the least period and the
minimum of the entire periodic orbit. -/
theorem FirstReturn.periodic_minimum (h : FirstReturn f x d) (he : f^[d] x = x) :
    minimalPeriod f x = d ∧ ∀ j : ℕ, x ≤ f^[j] x := by
  have hp : IsPeriodicPt f d x := he
  constructor
  · apply (hp.minimalPeriod_le h.time_pos).eq_of_not_lt
    intro hlt
    exact (h.above _ (hp.minimalPeriod_pos h.time_pos) hlt).ne' iterate_minimalPeriod
  intro j
  rw [← hp.iterate_mod_apply j]
  rcases Nat.eq_zero_or_pos (j%d) with hz | hz
  · rw [hz, iterate_zero_apply]
  exact (h.above _ hz (Nat.mod_lt _ h.time_pos)).le

theorem noStrictReturn_iff (hx : x ∈ Icc e (M ℓ c)) :
    x ∈ NoStrictReturn ℓ c e ↔
      (∀ n, ¬ FirstReturn (T ℓ c) x n) ∨
      (∃ n, FirstReturn (T ℓ c) x n ∧ (T ℓ c)^[n] x = x) := by
  constructor
  · intro h
    by_cases hf : ∃ n, FirstReturn (T ℓ c) x n
    · obtain ⟨n,hn⟩ := hf
      exact Or.inr ⟨n,hn,hn.last.antisymm (h.2 _ hn.time_pos)⟩
    · exact Or.inl (not_exists.mp hf)
  · rintro (hn | ⟨n,hn,he⟩)
    · by_contra h
      obtain ⟨n,hr,_⟩ := Avoidance.strict_return_of_not_mem hx h
      exact hn n hr
    · exact ⟨hx, fun j _ ↦ (hn.periodic_minimum he).2 j⟩

/-- Uniqueness of the continuous quotient on its stated interval.
Finite returns use the polynomial expression, and all other starts
use the infinite series. -/
theorem ReturnQuotient.eq_joined (hF : ReturnQuotient ℓ c e t F) :
    EqOn F (Avoidance.joined ℓ c t) (Icc e (M ℓ c)) := by
  intro x hx
  by_cases hf : ∃ d, FirstReturn (T ℓ c) x d
  · obtain ⟨d,hd⟩ := hf
    exact (hF.finite x hx d hd).trans (Avoidance.joined_finite hd t).symm
  have h := not_exists.mp hf
  exact (hF.series x ((noStrictReturn_iff hx).mpr (Or.inl h))).trans
    (Avoidance.joined_infinite h t).symm

/-- The finite and infinite definitions need not be distinguished
to get a Lipschitz estimate on the exceptional set. -/
theorem ReturnQuotient.lipschitz_on_noStrictReturn (hF : ReturnQuotient ℓ c e t F)
    (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c))
    (he : 0 < e) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ NoStrictReturn ℓ c e, ∀ y ∈ NoStrictReturn ℓ c e,
      |F y - F x| ≤ L * |y-x| := by
  obtain ⟨D⟩ := Avoidance.decay_exists hℓ hr he
  obtain ⟨L,hL,hlip⟩ := D.series_lipschitz hℓ hc hr he ht
  refine ⟨L,hL,fun x hx y hy ↦ ?_⟩
  rw [hF.series _ hy, hF.series _ hx]
  exact hlip x hx y hy

namespace Avoidance

/-- The stopped sum has the same geometric estimate up to its last
term, including points which never return. This gives an absolute
tail bound simultaneously for finite and infinite return times. -/
theorem Decay.stopped_tail_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (he : 0 < e) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc e (M ℓ c)) (k : ℕ) :
    Summable (fun j : ℕ ↦ |beforeTerm ℓ c t x (k+j)|) ∧
      (∑' j : ℕ, |beforeTerm ℓ c t x (k+j)|) ≤ D.A * D.r^k / (1-D.r) := by
  have hgeom := (summable_geometric_of_lt_one D.r_pos.le D.r_lt).mul_left (D.A * D.r^k)
  have hb (j : ℕ) : |beforeTerm ℓ c t x (k+j)| ≤ D.A*D.r^k * D.r^j := by
    by_cases h : returnedBy ℓ c x (k+j)
    · rw [beforeTerm,ite_eq_left h,abs_zero]
      exact mul_nonneg (mul_nonneg D.A_pos.le (pow_pos D.r_pos _).le) (pow_pos D.r_pos _).le
    have hsafe : Safe ℓ c e x (k+j) := by
      refine safe_of_lower hℓ hc he ⟨he.le.trans hx.1,hx.2⟩ fun i hi hij ↦ hx.1.trans ?_
      by_contra! hlt
      obtain ⟨n, hn, hret⟩ := exists_firstReturn hi hlt.le
      exact h ⟨n,hn.trans hij,hret⟩
    rw [beforeTerm,ite_eq_right h,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),mul_assoc,← pow_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (D.bound hsafe)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hb hgeom
  refine ⟨hs,(hs.tsum_le_tsum hb hgeom).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one D.r_pos.le D.r_lt,div_eq_mul_inv]

/-- Control the error in the denominator by the full return time.
Only intermediate points need to stay above the cut. -/
theorem Decay.denominator_error (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (he : 0 < e) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc e (M ℓ c)) (h : FirstReturn (T ℓ c) x d) :
    |L (T ℓ c) x d t - x| ≤ D.returnConstant * D.r^d := by
  have hb := D.return_last hℓ hc he hx h h.time_pos
  rw [Nat.sub_zero, iterate_zero_apply] at hb
  rw [L, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hb

end Avoidance

end RealPowers
