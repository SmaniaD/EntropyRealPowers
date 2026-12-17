import EntropyRealPowers.PositiveData

/-!
# Bounding the distance to the meeting

For lengths above `8/3` we use only the chord of the prefix extending
to minus one. A putative failure forces the reciprocal order to exceed
`3/4`. The cubic correction to the transfer bound then dominates both
the loss at the middle point and the change of hyperbolic sine with
the order. This proves Lemma 14.3.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

variable {α x v t L H₁ H₂ q : ℝ}

/-- The factor in the chord estimate, after transferring H on the
prefix from one to the middle point. Here V is the root of v. -/
def omega (α V : ℝ) := 4*α*V / ((1+V)*((1+α)-(1-α)*V))

theorem omega_pos (hα : 0 < α) (hα' : α < 1) (hV : 0 < v) (hV' : v ≤ 1) :
    0 < omega α v :=
  div_pos (by positivity) (mul_pos (by positivity) (denom_pos hα hα' hV'))

theorem omega_chord (hα : 0 < α) (hα' : α < 1) (hv : 0 < v) (hv' : v < 1)
    (h₁ : h α v ≤ H₁) :
    α*v^α/(v^α+1) + (1-α)/2*(1-H₁) ≤ omega α (v^α) / 2 := by
  have hV := rpow_pos_of_pos hv α
  have hV' := rpow_le_one hv.le hv'.le hα.le
  have hden := denom_pos hα hα' hV'
  have hdn : 0 < 1+α-v^α*(1-α) := by rw [mul_comm _ (1-α)]; exact hden
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h₁ 1) (half_pos (sub_pos.mpr hα')).le)).trans_eq ?_
  rw [h_eq hα hα' hV', omega, add_comm (v^α) 1]
  field_simp
  ring

/-- Expressing h through the same factor makes it possible to cancel
the unknown derivative of the suffix. -/
theorem omega_identity (hα : 0 < α) (hα' : α < 1) (hv : 0 < v) (hv' : v < 1) :
    h α v = (1+α)/2 * omega α (v^α) * (sinh (α*(-log v))/α) := by
  have hV := rpow_pos_of_pos hv α
  have hV' := rpow_le_one hv.le hv'.le hα.le
  have hden := denom_pos hα hα' hV'
  have hdn : 0 < 1+α-v^α*(1-α) := by rw [mul_comm _ (1-α)]; exact hden
  have he : exp (α*(-log v)) = (v^α)⁻¹ := by
    rw [root_exp hv, exp_neg, inv_inv]
  rw [h_eq hα hα' hV', omega, sinh_eq, he, ← root_exp hv]
  field_simp
  ring

/-- For the other use of the chord we bound the same factor from
above. Concavity of `1 - exp (-t)` supplies the change of scale. -/
theorem omega_upper (hα : 0 < α) (hα' : α < 1) (hv : 0 < v) (hv' : v < 1) :
    omega α (v^α) * (exp (-log v) - 1) ≤
      exp ((1-α)*(-log v)) * (sinh (α*(-log v))/α) := by
  let V := v^α
  have hV : 0 < V := rpow_pos_of_pos hv α
  have hV' : V < 1 := rpow_lt_one hv.le hv' hα
  have hden := denom_pos hα hα' hV'.le
  have h₁ : omega α V ≤ 2*V/(1+V) := by
    rw [omega, div_le_div_iff₀ (mul_pos (by positivity) hden) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (mul_pos hV (add_pos one_pos hV)).le
      (sub_nonneg.mpr hα'.le)) (sub_nonneg.mpr hV'.le)]
  have h₂ : α * (1-v) ≤ 1-V := by
    have h := exp_sub_scale hα.le hα'.le (neg_nonneg.mpr (log_nonpos hv.le hv'.le))
    rwa [neg_neg, exp_log hv, ← root_exp hv] at h
  have he : exp (α*(-log v)) = V⁻¹ := by
    rw [show V = v^α from rfl, root_exp hv, exp_neg, inv_inv]
  have h₃ : 2*(1-V)/(1+V) ≤ sinh (α*(-log v)) := by
    rw [sinh_eq, he, ← root_exp hv]
    change 2*(1-V)/(1+V) ≤ (V⁻¹-V)/2
    field_simp
    linarith only [pow_nonneg (sub_nonneg.mpr hV'.le) 3]
  have h₄ : exp ((1-α)*(-log v)) = V/v := by
    rw [sub_mul, one_mul, exp_sub, he, exp_neg, exp_log hv]
    field_simp
  rw [h₄, exp_log_ratio hv]
  refine (mul_le_mul_of_nonneg_right h₁ (div_pos (sub_pos.mpr hv') hv).le).trans ?_
  calc
    _ = V/v * (2*(α*(1-v))/(1+V)/α) := by field_simp
    _ ≤ V/v * (sinh (α*(-log v))/α) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hV hv).le
      apply div_le_div_of_nonneg_right _ hα.le
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ two_pos.le)
        (by positivity)).trans h₃

/-- The increase of `log (sinh u/u)` is bounded by the increase of
`u²/6`, using the upper bound for the reciprocal hyperbolic tangent. -/
theorem log_ratio (hα : 0 < α) (hα' : α < 1) (hL : 0 < L) :
    log (α*sinh (L/2)/sinh (α*L/2)) ≤ (1-α^2)*L^2/24 := by
  let f := fun u : ℝ ↦ u^2/6 - log (sinh u/u)
  have hder (u : ℝ) (hu : 0 < u) : HasDerivAt f
      (((1+u^2/3)*sinh u - u*cosh u)/(u*sinh u)) u := by
    have hs := sinh_pos_iff.mpr hu
    have h := ((hasDerivAt_sinh u).div (hasDerivAt_id' u) hu.ne').log (div_pos hs hu).ne'
    apply (((hasDerivAt_pow 2 u).div_const 6).sub h).congr_deriv
    norm_num
    field_simp
    ring
  have ha : 0 < α*L/2 := by positivity
  have hb := half_pos hL
  have hab : α*L/2 ≤ L/2 := by linarith [mul_le_of_le_one_left hL.le hα'.le]
  have h := le_of_nonneg_deriv (f := f) (d := fun u ↦
    ((1+u^2/3)*sinh u - u*cosh u)/(u*sinh u)) hab
    (fun u hu ↦ hder u (ha.trans_le hu.1)) (by
      intro u hu
      have hp := ha.trans_le hu.1
      exact div_nonneg (sub_nonneg.mpr (coth_upper_mul hp.le)) (by positivity))
  have he : α*sinh (L/2)/sinh (α*L/2) = (sinh (L/2)/(L/2))/(sinh (α*L/2)/(α*L/2)) := by
    field_simp
  rw [he, Real.log_div (by positivity) (by positivity)]
  dsimp [f] at h
  linarith only [h]

/-- For long intervals the cubic correction pays for the change in
the hyperbolic sine and for the length of the last piece. -/
theorem long_gain (hα : 3/4 ≤ α) (hα' : α < 1) (hL : 8/3 ≤ L) (ht : t < 1) :
    exp ((1-α)*t - (1-α^2)*L^3/12) * (α*sinh (L/2)/sinh (α*L/2))^2 ≤ 1 := by
  have ha : 0 < α := by linarith
  have hL' : 0 < L := by linarith
  have hc : 12*t < (1+α)*L^2*(L-1) := by
    calc
      12*t < 7/4*(8/3)^2*(8/3-1) := by linarith
      _ ≤ _ := by gcongr; linarith
  apply (log_nonpos_iff (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), log_exp, log_pow, Nat.cast_ofNat]
  linarith only [log_ratio ha hα' hL', mul_lt_mul_of_pos_left hc (sub_pos.mpr hα')]

/-- A strict bound on W of the displayed size contradicts its lower
bound as soon as the length is at least `8/3`. -/
theorem long_contradiction (hα : 3/4 ≤ α) (hα' : α < 1) (hL : 8/3 ≤ L) (ht : t < 1)
    (h : 4 / (d α L ^ 2 - α^2) <
      (exp L - 1) * (1-exp (-L)) * exp ((1-α)*t - (1-α^2)*L^3/12)) : False := by
  have ha : 0 < α := by linarith
  have hL' : 0 < L := by linarith
  have h₁ := long_gain hα hα' hL ht
  rw [div_lt_iff₀ (d_sq_pos ha hL'), d_sq ha hL', product_exp_eq] at h
  rw [div_pow, mul_pow] at h₁
  simp only [div_eq_mul_inv] at h h₁
  linarith only [h, h₁]

namespace Failure

variable (a : Failure α x v H₁ H₂ q)
include a

/-- For long distances the second term in the threshold is already
below the contribution of H₂. Thus H is below `(1+α)/2`. -/
theorem long_order (hL : 8/3 ≤ -log x) :
    3/4 ≤ α ∧ H₂ + q*H₁ < (1+α)/2 ∧ 1 < d α (-log x) := by
  have hd := d_pos a.order_pos a.L_pos
  have h₁ := a.second
  rw [h_in_length a.order_pos a.order_lt a.x_pos a.x_lt] at h₁
  have hle := d_antitone a.order_pos (by norm_num : (0:ℝ) < 8/3) hL
  have ha := a.order_pos
  have h₂ := (threshold_second_le a.order_pos).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add le_rfl hle))
  have hlt := (lt_max_iff.mp a.threshold).resolve_right ((h₂.trans h₁).trans a.second_lt.le).not_gt
  have h₃ := h₁.trans_lt (a.second_lt.trans hlt)
  rw [div_lt_div_iff₀ (by positivity) two_pos] at h₃
  have h₄ : 1 < d α (-log x) := by
    by_contra! hn
    linarith only [h₃, mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+α by positivity)]
  have h₅ := h₄.trans_le (hle.trans (d_upper ha (by norm_num)))
  refine ⟨?_, hlt, h₄⟩
  by_contra! hlow
  linarith only [h₅, pow_le_pow_left₀ ha.le hlow.le 2]

theorem far_bound :
    H₂ + q*H₁ < ((1+α)/2*q) * ((1-x)/x) * omega α (v^α) := by
  have h₁ := a.order_pos
  have h₂ := a.q_pos
  have h₃ := a.x_pos
  have h₄ := sub_pos.mpr a.x_lt
  refine a.far.trans_le ?_
  apply (mul_le_mul_of_nonneg_left (omega_chord a.order_pos a.order_lt a.v_pos a.mid_lt
    a.first) (by positivity : 0 ≤ (1+α)*q*((1-x)/x))).trans_eq
  ring

/-- After canceling q, the transfer estimate bounds the distance
from the middle point to the meeting. The cubic correction will be
needed again below. -/
theorem middle_bound (hbelow : H₂ + q*H₁ < (1+α)/2) :
    sinh (α*(-log v))/α < (1-x)*exp (-((1-α^2)*(-log x)^3/12)) := by
  let E := exp (-((1-α^2)*(-log x)^3/12))
  have hE : 0 < E := exp_pos _
  have ha := a.order_pos
  have hq := a.q_pos
  have hx := a.x_pos
  have hω := omega_pos ha a.order_lt a.V_pos a.V_lt.le
  have hgap := transfer_exp ha a.order_lt hx a.x_lt
  have hle : (1+α)/2 * (1-x*E) ≤ H₂ := by
    apply le_trans _ a.second
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (1+α)/2)]
    exact sub_le_comm.mp hgap
  have hcomp : H₂ + q*H₁ - (H₂ + q*H₁)*(x*E) ≤ H₂ := by
    rcases le_total (x*E) 1 with h | h
    · linarith only [hle, mul_le_mul_of_nonneg_right hbelow.le (sub_nonneg.mpr h)]
    · have hH := a.second_pos.trans a.second_lt
      linarith only [a.second_pos, mul_le_mul_of_nonneg_left h hH.le]
  have hbind : q * h α v ≤ (H₂+q*H₁)*(x*E) := by
    linarith only [hcomp, mul_le_mul_of_nonneg_left a.first hq.le]
  have hlt := hbind.trans_lt (mul_lt_mul_of_pos_right a.far_bound (mul_pos hx hE))
  rw [omega_identity ha a.order_lt a.v_pos a.mid_lt] at hlt
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (1+α)/2*q*omega α (v^α))
  convert hlt using 1
  · ring
  · dsimp [E]
    field_simp

theorem middle_lt_one (hbelow : H₂ + q*H₁ < (1+α)/2) : -log v < 1 := by
  have hδ := sub_nonneg.mpr (pow_le_one₀ a.order_pos.le a.order_lt.le (n := 2))
  have hL := a.L_pos
  have ha := a.order_pos
  have h₁ : -log v ≤ sinh (α*(-log v))/α := by
    rw [le_div_iff₀ ha, mul_comm]
    exact self_le_sinh_iff.mpr (mul_pos ha a.t_pos).le
  have h₂ := mul_le_of_le_one_right (sub_pos.mpr a.x_lt).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (1-α^2)*(-log x)^3/12 by positivity)))
  exact (h₁.trans_lt (a.middle_bound hbelow)).trans_le (h₂.trans (sub_le_self _ a.x_pos.le))

/-- Compare the estimate for W with the remaining chord bound and
remove the factor omega. -/
theorem long_W (hbelow : H₂ + q*H₁ < (1+α)/2) :
    W α (-log x) H₂ < (exp (-log x)-1)*(1-exp (-(-log x))) *
      exp ((1-α)*(-log v) - (1-α^2)*(-log x)^3/12) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr a.t_pos)
  have h₂ := mul_pos (half_pos (add_pos one_pos a.order_pos)) a.q_pos
  have h₃ := div_pos (sub_pos.mpr a.x_lt) a.x_pos
  have h₄ : W α (-log x) H₂ < (1-x)/x * (omega α (v^α) * (exp (-log v)-1)) := by
    apply lt_of_mul_lt_mul_right _ h₂.le
    refine a.W_upper.trans_lt ((mul_lt_mul_of_pos_right
      (a.second_lt.trans a.far_bound) h₁).trans_eq ?_)
    ring
  have h₅ := (omega_upper a.order_pos a.order_lt a.v_pos a.mid_lt).trans
    (mul_le_mul_of_nonneg_left (a.middle_bound hbelow).le (exp_pos _).le)
  refine h₄.trans_le ((mul_le_mul_of_nonneg_left h₅ h₃.le).trans_eq ?_)
  rw [exp_log_ratio a.x_pos, neg_neg, exp_log a.x_pos, sub_eq_add_neg ((1-α)*(-log v)),
    exp_add]
  ring

/-- Lemma 14.3. The estimates in the long case even rule out equality
at the separating length. -/
theorem length_lt : -log x < 8/3 := by
  by_contra! hL
  obtain ⟨ha, hb, hd⟩ := a.long_order hL
  exact long_contradiction ha a.order_lt hL (a.middle_lt_one hb)
    ((a.W_lower_large_d hd.le).trans_lt (a.long_W hb))

end Failure

end Positive

end RealPowers
