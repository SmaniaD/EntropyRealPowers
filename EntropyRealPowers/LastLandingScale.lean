import EntropyRealPowers.LastLandingLarge

/-!
# Landing estimates in the original unit

These are the estimates of Lemmas 17.1, 19.1 and 19.2 as used in the
word decompositions. The coefficient and the inverse derivative agree
in both units. A value of the inverse and its derivative with respect
to the logarithmic coordinate both acquire the scale factor `t`.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model

variable {D : Model} {B : Word} {m : ℕ} {t y b : ℝ}

/-- A positive landing with its target and sign induction. -/
structure LandingAt (D : Model) (m : ℕ) (B : Word) (t : ℝ) : Prop where
  word : D.Landing B (D.g B t) t
  pos : 0 < D.g B t
  orient : orientation B = 1
  target : ∃ C, D.Cycle C t
  sign : D.SignThrough m
  length : B.length ≤ m

namespace LandingAt

variable (h : LandingAt D m B t)
include h

theorem t_pos : 0 < t := h.pos.trans h.word.lt

/-- Take t as unit so that the target cycle has minimum one. A positive
change of unit preserves the orientation and the length bound needed by
the sign hypothesis. -/
theorem unit : Landing.Positive (D.rescale t h.t_pos) m B := by
  obtain ⟨C,hc⟩ := h.target
  exact Landing.Positive.normalize h.word hc h.sign h.length h.pos h.orient

/-- The normalized branch is defined down to every positive y/t at
most one. Returning to the old unit gives the whole interval (0,t]. -/
theorem domain (hy : 0 < y) (hy' : y ≤ t) : D.Domain B y := by
  have ht := h.t_pos
  have hd := h.unit.domain (div_pos hy ht) ((div_le_one ht).mpr hy')
  rwa [rescale_domain,mul_div_cancel₀ _ ht.ne'] at hd

theorem P_pos (hy : 0 < y) (hy' : y ≤ t) : 0 < D.Pval B y :=
  (h.domain hy hy').orientation_pos.mpr h.orient

theorem P_one : (D.rescale t h.t_pos).Pval B 1 = D.Pval B t := by
  rw [h.unit.landing.domain.rescale_Pval,mul_one]

theorem H_pos (hy : 0 < y) (hy' : y ≤ t) : 0 < D.Hval B y := by
  have ht := h.t_pos
  rw [← (h.domain hy hy').H_div ht]
  exact h.unit.H_pos (div_pos hy ht) ((div_le_one ht).mpr hy')

theorem H_upper (hy : 0 < y) (hy' : y ≤ t) : D.Hval B y ≤ 1 + D.α := by
  have ht := h.t_pos
  rw [← (h.domain hy hy').H_div ht]
  exact h.unit.H_upper (div_pos hy ht) ((div_le_one ht).mpr hy')

theorem opposite_nonneg : 0 ≤ D.Hval (flipLast B) t := by
  have hd := h.unit.opposite
  have hh := h.unit.opposite_nonneg
  rwa [hd.rescale_Hval,mul_one] at hh

theorem coeff_lower (hy : 0 < y) (hy' : y ≤ t) : D.α ^ 2 ≤ A D B y := by
  have ht := h.t_pos
  rw [A, ← (h.domain hy hy').H_div ht]
  exact h.unit.coeff_lower (div_pos hy ht) ((div_le_one ht).mpr hy')

theorem coeff_upper (hy : 0 < y) (hy' : y ≤ t) : A D B y < 1 :=
  sub_lt_self _ (mul_pos D.δ_pos (h.H_pos hy hy'))

/-- When the endpoint derivative is large, use the stronger normalized
coefficient estimate. The derivative at the new endpoint one equals
the original derivative at t. -/
theorem coeff_strong (hw : D.α ^ 2 ≤ 9 / 16) (hμ : 1.85 ≤ D.Pval B t)
    (hy : 0 < y) (hy' : y ≤ t) : bLow (D.α ^ 2) ≤ A D B y := by
  have ht := h.t_pos
  rw [A, ← (h.domain hy hy').H_div ht]
  rw [← h.P_one] at hμ
  exact h.unit.strong hw hμ (div_pos hy ht) ((div_le_one ht).mpr hy')

/-- Multiplying the inverse derivative by its argument gives the
derivative with respect to the logarithm of that argument. Both sides
therefore acquire the same factor t on returning to the original unit. -/
theorem scaled (hy : 0 < y) (hy' : y ≤ t) : y * D.Pval B y ≤ t * D.Pval B t := by
  have ht := h.t_pos
  have hp := h.unit.scaled_upper (div_pos hy ht) ((div_le_one ht).mpr hy')
  rw [(h.domain hy hy').P_div ht,h.P_one,div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm _ t] at hp
  exact hp

theorem derivative_lt : D.Pval B t < exp 1 := h.P_one ▸ h.unit.P_lt_exp

theorem endpoint : t * D.Pval B t ≤ exp 1 * t - D.g B t := by
  have hp := h.unit.bound
  have hg := h.unit.landing.lt.trans (one_lt_exp_iff.mpr one_pos)
  have hb := mul_nonneg (sq_nonneg (D.rescale t h.t_pos).α) (sub_pos.mpr hg).le
  have hh : D.Pval B t ≤ exp 1 - (D.rescale t h.t_pos).g B 1 := by
    rw [h.P_one] at hp
    linarith only [hp,hb]
  have he := mul_le_mul_of_nonneg_left hh h.t_pos.le
  rwa [mul_sub,h.unit.landing.domain.rescale_g,mul_one,mul_comm t (exp 1)] at he

/-- The diagonal estimate compares a derivative with a ratio of
lengths. In normalized coordinates the starting point of the branch is
g B t divided by t. The coefficient A is unchanged. -/
theorem diagonal (hb : b < 1) (hb' : b ≤ A D B t)
    (ha : b = D.α ^ 2 ∨ 1.85 ≤ D.Pval B t) :
    D.Pval B t ≤ (exp 1 - D.g B t / t) * (d D.α 1 - b) / 2 := by
  have hd := h.unit.landing.domain
  have hg : (D.rescale t h.t_pos).g B 1 = D.g B t / t := by
    rw [eq_div_iff h.t_pos.ne',mul_comm,hd.rescale_g,mul_one]
  have hc : A (D.rescale t h.t_pos) B 1 = A D B t := by
    rw [A,A,hd.rescale_Hval,mul_one]
    rfl
  rw [← h.P_one] at ha ⊢
  rw [← hg]
  exact h.unit.diagonal_bound hb (hb'.trans_eq hc.symm) ha

theorem basic_diagonal :
    D.Pval B t ≤ (exp 1 - D.g B t / t) * (d D.α 1 - D.α ^ 2) / 2 :=
  h.diagonal (pow_lt_one₀ D.α_pos.le D.α_lt (by decide : 2 ≠ 0))
    (h.coeff_lower h.t_pos le_rfl) (Or.inl rfl)

theorem strong_diagonal (hw : D.α ^ 2 ≤ 9 / 16) (hμ : 1.85 ≤ D.Pval B t) :
    D.Pval B t ≤ (exp 1 - D.g B t / t) * (d D.α 1 - bLow (D.α ^ 2)) / 2 :=
  h.diagonal (bLow_lt (sq_nonneg _) hw) (h.coeff_strong hw hμ h.t_pos le_rfl) (Or.inr hμ)

end LandingAt

end RealPowers.Last
