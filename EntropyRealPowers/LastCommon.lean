import EntropyRealPowers.LastPair

/-!
# A common interval for the two inverse words

The estimates depend only on the regularity and order of the two
inverse words at the endpoint. At every intermediate point the order
follows from their opposite orientations. This lets us test a long
interval at `exp 4` before using estimates valid on shorter intervals.

We write `U = log t`. The quantity `tangent α U (α^2)` is the
function `I(t)` in Section 18.
-/

noncomputable section

namespace RealPowers

open Real Set Model

namespace Last

variable {p L s τ U α a : ℝ}

/-- A single scalar bound gives all three upper bounds on the length.
The estimate involving `p²` keeps the correction from the initial
displacement. -/
theorem displacement_ratio (hp : 0 < p) (hp' : p ≤ 4/7) (hL : 0 < L)
    (hs : 0 < s) (he : p * L * τ = s) (ht : τ ≤ 5.48)
    (hprod : s * τ ≤ 6.5) (hs' : s ≤ 1 + 7/6 * (p*L)) :
    s / (p+L) < 1.28 ∧ s / (p+L) ≤ 5.48 * p ∧
    s / (p+L) ≤ 1.27 * p / (p^2 + 0.23) ∧ s / (p+L) ≤ √6.5 / 2 := by
  have hsum := add_pos hp hL
  have h₁ : s ≤ 5.48 * (p * L) := by
    linarith only [he,mul_le_mul_of_nonneg_left ht (mul_pos hp hL).le]
  have h₂ : s ^ 2 ≤ 6.5 * (p * L) := by
    linarith only [mul_le_mul_of_nonneg_left hprod (mul_pos hp hL).le,
      congrArg (fun x => s*x) he]
  have h₃ : (s / (p+L)) ^ 2 ≤ 6.5 / 4 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [h₂,sq_nonneg (p-L)]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    linarith only [h₃,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.28) h 2]
  · rw [div_le_iff₀ hsum]
    linarith only [h₁,sq_nonneg p]
  · have hi := pow_le_pow_left₀ hp.le hp' 2
    have hb : 0 ≤ 1 - 7/6 * p ^ 2 := by linarith only [hi]
    have hm : 0 < 1 + (5.48 - 7/6) * p ^ 2 := by
      linarith only [sq_nonneg p]
    apply le_trans (b := 5.48 * p / (1 + (5.48 - 7/6) * p ^ 2))
    · rw [div_le_div_iff₀ hsum hm]
      linarith only [mul_le_mul_of_nonneg_left h₁ hb,
        mul_le_mul_of_nonneg_left hs' (sq_nonneg p)]
    · rw [div_le_div_iff₀ hm (by positivity)]
      linarith only [hp,mul_le_mul_of_nonneg_left hi hp.le]
  · rw [← sq_le_sq₀ (by positivity) (by positivity),div_pow (√6.5),Real.sq_sqrt (by norm_num)]
    linarith only [h₃]

theorem tangent_log (hα : 0 < α) (hu : 0 < U) (hu' : U ≤ 4) (ha : α ^ 2 < d α U) :
    U ≤ tangent α U (α ^ 2) := by
  have hd := mul_le_mul_of_nonneg_right (d_upper hα hu) hu.le
  rw [add_mul,div_mul_cancel₀ _ hu.ne'] at hd
  rw [tangent, le_div_iff₀ (sub_pos.mpr ha)]
  linarith only [hd, mul_le_mul_of_nonneg_left hu' (mul_nonneg (sq_nonneg α) hu.le),
    mul_nonneg (sq_nonneg α) hu.le]

/-- The complete collection of endpoint estimates used to compare
the order and orientation of the first meetings. -/
structure Interval (D : Model) (C W : Word) (t : ℝ) : Prop where
  t_gt : 1 < t
  U_le : log t < 1.28
  U_p : log t ≤ 5.48 * |D.Pval C 1|
  U_quad : log t ≤ 1.27 * |D.Pval C 1| / (|D.Pval C 1|^2 + 0.23)
  scaled_W : D.Pval W 1 ≤ t * D.Pval W t
  scaled_C : |D.Pval C 1| ≤ t * |D.Pval C t|
  area_W : D.Pval W 1 * log t ≤ D.g W t - D.g W 1
  area_C : |D.Pval C 1| * log t ≤ 1 - D.g C t
  gap : D.g C t - D.g W t ≤ 1 - D.g W 1 - (|D.Pval C 1| + D.Pval W 1) * log t
  tangent_W : A D W 1 < d D.α (log t) ∧
    D.Pval W 1 * tangent D.α (log t) (A D W 1) ≤ D.g W t - D.g W 1
  tangent_C : A D C 1 < d D.α (log t) ∧
    |D.Pval C 1| * tangent D.α (log t) (A D C 1) ≤ 1 - D.g C t
  I_ge : log t ≤ tangent D.α (log t) (D.α ^ 2)
  I_le : tangent D.α (log t) (D.α ^ 2) ≤
    (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1)
  I_lt : tangent D.α (log t) (D.α ^ 2) < 1.28
  I_quad : tangent D.α (log t) (D.α ^ 2) ≤
    1.27 * |D.Pval C 1| / (|D.Pval C 1|^2 + 0.23)

end Last

namespace LastPair

open Last

variable {D : Model} {C W : Word} {m : ℕ} {v t : ℝ} (h : LastPair D m C W v)
include h

theorem ratio :
    (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1) < 1.28 ∧
    (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1) ≤ 5.48 * |D.Pval C 1| ∧
    (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1) ≤
      1.27 * |D.Pval C 1| / (|D.Pval C 1|^2 + 0.23) ∧
    (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1) ≤ √6.5 / 2 :=
  displacement_ratio h.p_pos h.p_lt.le h.positive (sub_pos.mpr h.comp.start)
    h.displacement h.tau_lt.le h.product_le h.displacement_le

theorem tangent_W (ht : 1 < t) (hw : D.Domain W t) :
    A D W 1 < d D.α (log t) ∧
      D.Pval W 1 * tangent D.α (log t) (A D W 1) ≤ D.g W t - D.g W 1 := by
  have hi := h.comp.domain
  have hd : D.Domain W (exp (log t)) := by rwa [exp_log (zero_lt_one.trans ht)]
  have hh := ordinary_area hi hd h.nonempty (log_pos ht)
  have hg := D.g_strictMono h.orient hi hw ht
  rwa [exp_log (zero_lt_one.trans ht),abs_of_pos h.positive,abs_of_pos (sub_pos.mpr hg)] at hh

theorem tangent_C (ht : 1 < t) (hc : D.Domain C t) :
    A D C 1 < d D.α (log t) ∧
      |D.Pval C 1| * tangent D.α (log t) (A D C 1) ≤ 1 - D.g C t := by
  have hn := h.negativeCycle
  have hd : D.Domain C (exp (log t)) := by rwa [exp_log (zero_lt_one.trans ht)]
  have hh := ordinary_area hn.domain hd hn.nonempty (log_pos ht)
  have hg := hn.g_decreases hn.domain hc ht
  rw [exp_log (zero_lt_one.trans ht),abs_of_neg (sub_neg.mpr hg),hn.start] at hh
  rwa [neg_sub] at hh

/-- Each branch accounts for at least its initial speed times the
same tangent integral. The remaining gap is nonnegative. -/
theorem integral_le (ht : 1 < t) (hw : D.Domain W t) (hc : D.Domain C t)
    (hord : D.g W t ≤ D.g C t) :
    tangent D.α (log t) (D.α ^ 2) ≤ (1 - D.g W 1) / (|D.Pval C 1| + D.Pval W 1) := by
  obtain ⟨ha,hh⟩ := h.tangent_W ht hw
  obtain ⟨hb,hg⟩ := h.tangent_C ht hc
  rw [le_div_iff₀ (add_pos h.p_pos h.positive)]
  linarith only [hh,hg,hord,mul_le_mul_of_nonneg_left (tangent_mono h.coeff ha) h.positive.le,
    mul_le_mul_of_nonneg_left (tangent_mono h.cycle_coeff hb) h.p_pos.le]

theorem ordered_left (ht : 1 < t) (hw : D.Domain W t) (hc : D.Domain C t)
    (hord : D.g W t ≤ D.g C t) {y : ℝ} (hy : y ∈ Icc 1 t) :
    D.Domain W y ∧ D.Domain C y ∧ D.g W y ≤ D.g C y := by
  have hy' : y ∈ uIcc 1 t := by rwa [uIcc_of_le ht.le]
  have hd := h.comp.domain.interval hw hy'
  have hd' := h.comp.cycle.domain.interval hc hy'
  exact ⟨hd,hd',(D.g_strictMono h.orient).monotoneOn hd hw hy.2 |>.trans
    (hord.trans (h.negativeCycle.g_decreases.antitoneOn hd' hc hy.2))⟩

theorem log_lt_four (ht : 1 < t) (hw : D.Domain W t) (hc : D.Domain C t)
    (hord : D.g W t ≤ D.g C t) : log t < 4 := by
  by_contra! hb
  have he := one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have hle := (le_log_iff_exp_le (zero_lt_one.trans ht)).mp hb
  obtain ⟨hd,hd',hg⟩ := h.ordered_left ht hw hc hord ⟨he.le,hle⟩
  have ha := h.coeff.trans_lt (h.tangent_W he hd).1
  have h₁ := tangent_log D.α_pos (log_pos he) (by rw [log_exp]) ha
  have hh := h₁.trans_lt ((h.integral_le he hd hd' hg).trans_lt h.ratio.1)
  rw [log_exp] at hh
  norm_num at hh

/-- Common endpoint estimates, including the chord and the scaled
derivative for each orientation. -/
theorem interval (ht : 1 < t) (hw : D.Domain W t) (hc : D.Domain C t)
    (hord : D.g W t ≤ D.g C t) : Interval D C W t := by
  have hp := zero_lt_one.trans ht
  have hu := log_pos ht
  have hu' := (h.log_lt_four ht hw hc hord).le
  have hw' := h.tangent_W ht hw
  have hc' := h.tangent_C ht hc
  have hh := tangent_log D.α_pos hu hu' (h.coeff.trans_lt hw'.1)
  have hi := h.integral_le ht hw hc hord
  have hle := hh.trans hi
  obtain ⟨h₁,h₂,h₃,_⟩ := h.ratio
  have ha := (mul_le_mul_of_nonneg_left (hh.trans (tangent_mono h.coeff hw'.1))
    h.positive.le).trans hw'.2
  have hb := (mul_le_mul_of_nonneg_left (hh.trans (tangent_mono h.cycle_coeff hc'.1))
    h.p_pos.le).trans hc'.2
  refine ⟨ht,hle.trans_lt h₁,hle.trans h₂,hle.trans h₃,?_,?_,ha,hb,?_,hw',hc',hh,hi,
    hi.trans_lt h₁,hi.trans h₃⟩
  · have hd : D.Domain W (exp (log t)) := by rwa [exp_log hp]
    have hs := ordinary_scaled h.comp.domain hd h.nonempty hu hu' h.coeff
    rwa [exp_log hp,abs_of_pos h.positive,abs_of_pos (hw.orientation_pos.mpr h.orient)] at hs
  · have hd : D.Domain C (exp (log t)) := by rwa [exp_log hp]
    have hn := h.comp.cycle
    have hs := ordinary_scaled hn.domain hd hn.nonempty hu hu' h.cycle_coeff
    rwa [exp_log hp] at hs
  · linarith only [ha,hb]

end LastPair

end RealPowers
