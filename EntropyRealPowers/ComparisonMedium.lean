import EntropyRealPowers.ComparisonSmall
import EntropyRealPowers.ComparisonOneVisit

/-!
# Intermediate inverse multipliers

We handle the three scalar estimates in Lemma 13.3. The entry bound
suffices if there are no visits. When there are visits, the position
of the first one in forward time gives a constant induction bound.
At the last step of the backwards induction the cut inequality
improves that bound to the one required for the comparison.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p t b a C L H : ℝ}

/-- At the first argument, equal to one, the bound takes this form
after substituting the lower bound on the tangent factor. -/
def atOne (α p B H : ℝ) :=
  1 + α*(1-B)/R α B + α^2*p/(R α B*(R α B+2*p))*H

theorem U_one (hα : 0 < α) (C : ℝ) : U α C 1 = R α C / α := by
  unfold U σ R
  field_simp
  ring

theorem step_one_le {B : ℝ} (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hB : B ≤ 1) (hH : 0 ≤ H) (hH' : (1-α)*H ≤ 2)
    (hL : 1/U α B 1 ≤ L) :
    step α p 1 L H ≤ atOne α p B H := by
  have hu := U_pos hα hα' hB zero_lt_one
  have hr := R_pos hα hα'.le hB
  apply (step_antitone hα hα' hp zero_lt_one hH hH' (one_div_pos.mpr hu) hL).trans_eq
  rw [step_at_reciprocal hα hα' hp zero_lt_one hu, U_one hα, atOne]
  field_simp
  ring

/-- When no return blocks occur, the increase from one to `b` already
improves the entry estimate. -/
theorem medium_entry (hα : 0 < α) (hα' : α < 1) (hp : 1/M₀ α < p)
    (hb : 1+2*α*p ≤ b) :
    1 + 1/((1+σ α)*b + σ α*1) ≤ h₀ α/P₀ := by
  have hs := σ_pos hα hα'
  have hm := M₀_pos α
  have h₁ : h₀ α ≤ (1+α)*p := by
    rw [h₀, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hp.le (by positivity)
  have h₂ : h₀ α ≤ (1+σ α)*(b-1) := by
    apply h₁.trans
    linarith only [mul_le_mul_of_nonneg_left (show 2*α*p ≤ b-1 by linarith)
      (show 0 ≤ 1+σ α by positivity), congrArg (· * p) (two_mul_σ hα)]
  have h₃ := h₀_pos hα
  have hb' : 0 < b := by
    have := (one_div_pos.mpr hm).trans hp
    linarith [mul_pos hα this]
  apply le_trans _ (cut_entry hα hα')
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hα.le, two_mul_σ hα]

/-- At the cut, after the last step, the upper estimate is exactly
the inequality checked by the intermediate polynomial. -/
theorem atOne_cut (hα : 0 < α) (hα' : α < 1) :
    atOne α P₀ (h₀ α) (J₀ α) ≤ h₀ α/P₀ := by
  have hA := A₀_pos α
  have hp := P₀_pos
  have hh := h₀_pos hα
  have h₁ : 1 + α*(1-h₀ α)/A₀ α = 1+α - α^2*h₀ α/A₀ α := by
    field_simp
    unfold A₀
    ring
  rw [atOne, show R α (h₀ α) = A₀ α from rfl, h₁]
  have h := cut_medium hα hα'
  have hm := M₀_pos α
  have h₂ : M₀ α * h₀ α = 1+α := (mul_comm _ _).trans (h₀_mul α)
  rw [← h₂] at h
  field_simp at h ⊢
  linear_combination h + (A₀ α+2*P₀)*P₀ *
    (h₀ α * (A₀_mul α) - A₀ α * h₂)

theorem medium_last_step (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hp' : p ≤ P₀)
    (hL : 1/U α (h₀ α) 1 ≤ L) : step α p 1 L (J₀ α) ≤ h₀ α/P₀ := by
  apply (step_one_le hα hα' hp (h₀_le_one hα'.le) (J₀_pos hα).le
    (J₀_bound hα'.le).le hL).trans
  apply le_trans _ (atOne_cut hα hα')
  have hr := R_pos hα hα'.le (h₀_le_one hα'.le)
  have h := fraction_mono hr (by norm_num : (0:ℝ) ≤ 2) hp.le hp'
  unfold atOne
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (J₀_pos hα).le
  rw [mul_div_mul_comm, mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The previous comparison of nonlinearities, written without a
division by a possibly negative numerator. -/
theorem halfN_le_fraction {k : ℝ} (hpos : 0 < 1+(1+t)*k)
    (h : 1 ≤ (1-(1+t)*a)*(1+(1+t)*k)) (ht : 0 < t) :
    a ≤ k/(1+(1+t)*k) := by
  rw [le_div_iff₀ hpos]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+t)).mp
  linarith only [h]

/-- In the only case where the logarithmic derivative can be positive
we know also that `t ≤ 1 + 2α`. The two pieces of information combine
to give a bound independent of the visit. -/
theorem nonlinearity_le_V (hα : 0 < α) (hα' : α < 1) (ht : 0 < t)
    (hC : h₀ α ≤ C) (ht' : C < 1 → t ≤ 1+2*α)
    (hpos : 0 < 1+(1+t)*(σ α*(1-C)))
    (ha : a ≤ σ α*(1-C)/(1+(1+t)*(σ α*(1-C)))) :
    γ α*t*a ≤ V α := by
  have hs := σ_pos hα hα'
  have hg := γ_pos hα hα'
  rcases le_or_gt 1 C with hc | hc
  · have ha' := ha.trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hc)) hpos.le)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha').trans (V_nonneg hα hα')
  let k := σ α*(1-C)
  let k₀ := σ α*((1-α)/2)
  let T := 1+2*α
  have hk : 0 < k := mul_pos hs (sub_pos.mpr hc)
  have hk' : k ≤ k₀ :=
    mul_le_mul_of_nonneg_left (by linarith [half_one_add_le_h₀ hα]) hs.le
  have hk₀ := hk.trans_le hk'
  have h₁ : a ≤ k₀/(1+(1+t)*k₀) :=
    ha.trans (fraction_mono zero_lt_one (by positivity) hk.le hk')
  have h₂ := fraction_mono (show 0 < 1+k₀ by positivity) hk₀.le ht.le (ht' hc)
  calc
    _ ≤ γ α*t*(k₀/(1+(1+t)*k₀)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = γ α*k₀*(t/(1+k₀+k₀*t)) := by rw [show 1+(1+t)*k₀=1+k₀+k₀*t by ring]; ring
    _ ≤ γ α*k₀*(T/(1+k₀+k₀*T)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = V α := by
      have hd := V_denom hα hα'
      have hT : 0 < T := by unfold T; positivity
      unfold V
      rw [show γ α*k₀ = (1-α)/2 by
        unfold k₀
        rw [← mul_assoc, γ_mul_σ hα hα', one_mul]]
      field_simp
      unfold T k₀ σ
      field_simp
      ring

/-- The displacement to the first visit bounds the unknown derivative
at every preceding argument. Here `r` is that first visit argument
and `D` stands for the absolute derivative divided by the next point. -/
theorem medium_step {r D : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ht : 0 < t) (hr : t ≤ r) (hD : 0 ≤ D) (hD' : D ≤ 1/(t+r)-a)
    (ha : γ α*t*a ≤ V α) (hH : H ≤ J₀ α) :
    1 + γ α*t*a + α*t*D*H ≤ J₀ α := by
  have hJ := J₀_pos hα
  have hg := γ_pos hα hα'
  have htr : 0 < t+r := add_pos ht (ht.trans_le hr)
  have h₁ : t*D ≤ 1/2 - t*a := by
    have h := mul_le_mul_of_nonneg_left hD' ht.le
    have h' : t/(t+r) ≤ 1/2 := by
      rw [div_le_div_iff₀ htr two_pos]
      linarith
    rw [mul_sub, mul_one_div] at h
    linarith
  have h₂ : 0 ≤ 1-(1-α)*J₀ α/2 := by linarith [J₀_bound hα'.le]
  calc
    _ ≤ 1 + γ α*t*a + α*t*D*J₀ α := add_le_add_right
      (mul_le_mul_of_nonneg_left hH (by positivity)) _
    _ ≤ 1 + γ α*t*a + α*J₀ α*(1/2 - t*a) := by
      linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hα hJ).le]
    _ = 1 + α*J₀ α/2 + (1-(1-α)*J₀ α/2)*(γ α*t*a) := by
      linear_combination (J₀ α*t*a/2) * (δ_mul_γ hα hα')
    _ ≤ 1 + α*J₀ α/2 + (1-(1-α)*J₀ α/2)*V α :=
      add_le_add_right (mul_le_mul_of_nonneg_left ha h₂) _
    _ ≤ _ := intermediate_induction hα hα'

end Comparison

end RealPowers
