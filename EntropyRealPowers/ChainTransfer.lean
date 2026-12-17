import EntropyRealPowers.LogTangent

/-!
# Moving the terminal point in a chain

We do the arithmetic in three steps. First the opposite preimage of
Y and the two tangents at one and Y bound the new displacement.
Next the corrected coefficient lets us express this bound in terms of
the quotient controlled by the fixed-terminal comparison. Finally we
bound that quotient on the whole interval from one to Y.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u c d n N T Y s z r c₀ p l ξ : ℝ}

/-- Eliminate the speed N at the new endpoint. The opposite chord
gives a second bound for the tangent factor T at one. -/
theorem LogBounds.opposite_turn
    (h : LogBounds α u c d n N (s-z))
    (hα : 0 < α) (hu : 0 < u) (hn : 0 < n) (hN : 0 < N)
    (hs : s < Y) (hop : 2*n*A α u ≤ (Y-s)*(c*A α u-α^2*B α u)) :
    (Y-z)/N ≤ (Y-s)*(A α u-c*B α u)/(n*A α u) := by
  let T := A α u-c*B α u
  have hT : 0 < T := h.pos
  have ha := A_pos α u
  have hb := B_pos hα hu
  have h₁ : A α u * ((Y-s)*T+2*B α u*n) ≤ Y-s := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right hop hb.le,
      congrArg (fun a ↦ (Y-s)*a) (A_sq hα u)]
  have h₂ := h.upper_speed hα hu hN.le
  have h₃ : n*(Y-z) ≤ N*T*((Y-s)*T+2*B α u*n) := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left h₂ hn.le,
      mul_le_mul_of_nonneg_left h.deriv (sub_nonneg.mpr hs.le)]
  rw [div_le_div_iff₀ hN (mul_pos hn ha)]
  change (Y-z)*(n*A α u) ≤ (Y-s)*T*N
  linarith only [mul_le_mul_of_nonneg_left h₃ ha.le,
    mul_le_mul_of_nonneg_left h₁ (mul_pos hN hT).le]

/-- The corrected coefficient absorbs exactly the lower chord term
at the last interval. Here r stands for g(s). -/
theorem LogBounds.corrected_turn
    (h : LogBounds α u c d n N (s-z))
    (hα : 0 < α) (hu : 0 < u) (hn : 0 < n) (hN : 0 < N)
    (hs : s < Y) (hr : r < z) (hz : z < s)
    (hop : 2*n*A α u ≤ (Y-s)*(c*A α u-α^2*B α u))
    (hc : c₀ ≤ c+2*n/(s-r)) :
    0 < A α u-c₀*B α u ∧
      (Y-z)/N ≤ (Y-s)*(s-r)/(n*(z-r)) * ((A α u-c₀*B α u)/A α u) := by
  have ha := A_pos α u
  have hb := B_pos hα hu
  have hsr := sub_pos.mpr (hr.trans hz)
  have hzr := sub_pos.mpr hr
  have hys := sub_pos.mpr hs
  have hc' : (c₀-c)*(s-r) ≤ 2*n := by
    rw [← le_div_iff₀ hsr]
    linarith only [hc]
  have h₁ : (z-r)*(A α u-c*B α u) ≤ (s-r)*(A α u-c₀*B α u) := by
    linarith only [h.lower, mul_le_mul_of_nonneg_right hc' hb.le]
  constructor
  · exact pos_of_mul_pos_right ((mul_pos hzr h.pos).trans_le h₁) hsr.le
  · apply (h.opposite_turn hα hu hn hN hs hop).trans
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hn ha)
      (mul_pos (mul_pos hn hzr) ha)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hys (mul_pos hn ha)).le]

/-- The quotient for the whole interval. The first factor on the
right is the original displacement divided by its speed. -/
theorem LogBounds.whole_quotient
    (h : LogBounds α u c d l N (z-ξ))
    (hα : 0 < α) (hu : 0 < u) (hp : 0 < p) (hl : 0 < l)
    (hξ : ξ < 1) (hz : ξ < z) (hY : Y = exp (2*u))
    (hT : A α u-c*B α u ≤ 1/(A α u+α^2*B α u)) :
    (Y-1)*(1-ξ)/(p*(z-ξ)) ≤
      (1-ξ)/(p*l) * (exp u*sinh u/(B α u*(A α u+α^2*B α u))) := by
  have ha := A_pos α u
  have hb := B_pos hα hu
  have hd : 0 < A α u+α^2*B α u := by positivity
  have hz' := sub_pos.mpr hz
  have h₁ := h.lower.trans (mul_le_mul_of_nonneg_left hT hz'.le)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hd] at h₁
  have he : Y-1 = 2*exp u*sinh u := by
    rw [hY,two_mul,exp_add,sinh_eq,exp_neg]
    have hx := exp_pos u
    field_simp
  rw [he, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_pos (mul_pos (sub_pos.mpr hξ) hp) (mul_pos (exp_pos u) (sinh_pos_iff.mpr hu))
  linarith only [mul_le_mul_of_nonneg_right h₁ hh.le]

end Displacement

end RealPowers
