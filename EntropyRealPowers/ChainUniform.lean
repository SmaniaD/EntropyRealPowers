import EntropyRealPowers.ChainCompensation
import EntropyRealPowers.OrderLength

/-!
# A uniform bound along the chain of first meetings

The estimate of the first displacement involves a point v₀, and the
estimate at the last meeting contains a coefficient c. First we find
a point v that works for both estimates. The subtraction formula for
W then puts their product in the form needed for Lemma 17.4.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v t : ℝ}

variable {v₀ c D p s a τ₀ τ : ℝ}

/-- A fixed choice in the case c < D. We use only A(1/4) ≤ 5B(1/4)
and the definition of the logarithmic derivative. -/
theorem ρ_quarter (hα : 0 < α) (ha : α < 1) :
    ρ α (1/4) ≤ (5+α^2)/6 := by
  have hw : 0 ≤ 1-α^2 := by nlinarith
  have hb := B_pos hα (by norm_num : (0:ℝ) < 1/4)
  have he : A α (1/4) ≤ 5*B α (1/4) := by
    linarith only [B_coth hα (by norm_num : (0:ℝ) ≤ 1/4),hb,mul_nonneg hw hb.le]
  rw [ρ,div_le_div_iff₀ (W_pos hα (by norm_num)) (by norm_num),W]
  linarith only [mul_nonneg hw (sub_nonneg.mpr he)]

/-- A linear lower bound on each factor gives E(1/4) ≥ 15/16.
Thus the universal lower bound of three for the ceiling suffices. -/
theorem quarter_bound (hα : 0 < α) (ha : α < 1) :
    7/3 ≤ Last.ceiling (α^2) * E α (1/4)^2 := by
  have hb : 1/4 ≤ B α (1/4) := by
    rw [B, le_div_iff₀ hα, mul_comm _ α]
    exact self_le_sinh_iff.mpr (by positivity)
  have hw : 5/4 ≤ W α (1/4) := by
    unfold W
    linarith only [A_ge α (1/4),hb]
  have he : 15/16 ≤ E α (1/4) := by
    rw [show (15:ℝ)/16 = 3/4*(5/4) by norm_num]
    exact mul_le_mul (by linarith only [add_one_le_exp (-(1/4))]) hw (by norm_num)
      (exp_pos _).le
  exact le_trans (by norm_num : (7:ℝ)/3 ≤ 3*(15/16)^2)
    (mul_le_mul (Last.ceiling_lower (by nlinarith : α^2 ≤ 1)).le
      (pow_le_pow_left₀ (by norm_num) he 2) (sq_nonneg _) (Last.ceiling_pos _).le)

/-- If c is smaller than D, the initial displacement must be short.
The same inequalities put c above the threshold for the choice v = 1/4. -/
theorem short_start (hp : 0 < p) (hp' : p < 4/7) (hs : 0 < s)
    (ha : α^2 ≤ a) (hτ₀ : 0 < τ₀) (hc : c = D + p*(2/s - (1-a)))
    (hs' : s ≤ 1 + (7/6)*(s/τ₀)) (hD : 2 ≤ D*τ₀) (h : c < D) :
    (5+α^2)/6 < c ∧ τ₀ < 7/3 := by
  have hn : 2/s - (1-a) < 0 := by
    exact neg_of_mul_neg_right (by linarith only [h,hc] : p*(2/s-(1-a)) < 0) hp.le
  have h₁ : 2-7/3/τ₀ ≤ 2/s := by
    rw [le_div_iff₀ hs]
    rw [div_eq_mul_inv s τ₀] at hs'
    rw [div_eq_mul_inv (7/3) τ₀]
    linarith only [hs']
  have h₂ : 2-7/6*D ≤ 2/s := by
    have ht : 2/τ₀ ≤ D := (div_le_iff₀ hτ₀).mpr hD
    rw [div_eq_mul_inv 2 τ₀] at ht
    rw [div_eq_mul_inv (7/3) τ₀] at h₁
    linarith only [h₁, ht]
  constructor
  · linarith only [hc, mul_lt_mul_of_neg_right hp' hn, hn, h₂, ha, sq_nonneg α]
  · have he : 1 < 7/3/τ₀ := by linarith only [h₁,hn,ha,sq_nonneg α]
    simpa using (lt_div_iff₀ hτ₀).mp he

/-- Use v₀ whenever possible. In the other case the two estimates
at 1/4 apply simultaneously. -/
theorem common_time (hα : 0 < α) (ha : α < 1)
    (hv₀ : v₀ ∈ Icc 0 (L₀ α/2)) (hρ : ρ α v₀ ≤ D) (hp : 0 < p)
    (hp' : p < 4/7) (hs : 0 < s) (ha₁ : α^2 ≤ a) (hτ₀ : 0 < τ₀)
    (hc : c = D + p*(2/s - (1-a))) (hs' : s ≤ 1 + (7/6)*(s/τ₀))
    (hD : 2 ≤ D*τ₀) (hstart : τ₀ ≤ Last.ceiling (α^2) * E α v₀^2) :
    ∃ v ∈ Icc 0 (L₀ α/2), ρ α v ≤ c ∧ τ₀ ≤ Last.ceiling (α^2) * E α v^2 := by
  rcases le_or_gt D c with h | h
  · exact ⟨v₀,hv₀,hρ.trans h,hstart⟩
  · obtain ⟨hc',hτ'⟩ := short_start hp hp' hs ha₁ hτ₀ hc hs' hD h
    exact ⟨1/4,⟨by norm_num, le_trans (by norm_num) (L₀_ge hα ha)⟩,
      (ρ_quarter hα ha).trans hc'.le,hτ'.le.trans (quarter_bound hα ha)⟩

/-- This identity explains the square on E in the initial estimate.
One of the two arguments moves by u, the other stays at v. -/
theorem E_sub (hα : 0 < α) (hv : 0 ≤ v) (u : ℝ) :
    E α v^2 * exp u * (A α u - ρ α v * B α u) = E α v * E α (v-u) := by
  have hw := W_pos hα hv
  rw [tangent_eq hα hv, E, E, neg_sub, exp_sub, exp_neg]
  field_simp

/-- After choosing the same time v, the bound on the chain quotient
can be multiplied by the square of E(v). -/
theorem quotient_compensation (hα : 0 < α) (ha : α < 1) (hu : 0 < u)
    (hv : v ∈ Icc 0 (L₀ α/2)) (hc : ρ α v ≤ c)
    (ht : 0 < A α u - c*B α u) :
    (exp u * sinh u / (B α u * (A α u + α^2 * B α u)) *
      ((A α u - c * B α u) / A α u)) * E α v^2 ≤ 1 := by
  have hB := B_pos hα hu
  have hA := A_pos α u
  have hs := sinh_pos_iff.mpr hu
  have hm := sub_le_sub_left (mul_le_mul_of_nonneg_right hc hB.le) (A α u)
  have hw : 0 < W α (v-u) := by
    have h := ht.trans_le hm
    rw [tangent_eq hα hv.1] at h
    simpa using (lt_div_iff₀ (W_pos hα hv.1)).mp h
  have hv' (h : α < 1/2) : v ≤ 4/3 := by
    linarith only [hv.2, L₀_le hα ha (by nlinarith)]
  calc
    _ ≤ (exp u * sinh u / (B α u * (A α u + α^2 * B α u)) *
      ((A α u - ρ α v * B α u) / A α u)) * E α v^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hm hA.le) (by positivity)) (sq_nonneg _)
    _ = sinh u / (B α u * A α u * (A α u + α^2 * B α u)) * E α v * E α (v-u) := by
      rw [mul_assoc _ (E α v) (E α (v-u)), ← E_sub hα hv.1]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 := compensation hα ha hu hv.1 hw hv'

/-- Proposition 17.5 for a chain with at least one meeting.
The hypotheses list the estimates of the first displacement and the
comparison with the last one. The conclusion is independent of the
number of intervening copies of the prefix. -/
theorem uniform (hα : 0 < α) (ha : α < 1) (hu : 0 < u)
    (hv₀ : v₀ ∈ Icc 0 (L₀ α/2)) (hρ : ρ α v₀ ≤ D) (_hD' : D ≤ 1)
    (hp : 0 < p) (hp' : p < 4/7) (hs : 0 < s) (ha₁ : α^2 ≤ a)
    (_ha₁' : a < 1) (hτ₀ : 0 < τ₀) (hτ : 0 < τ)
    (hc : c = D + p*(2/s - (1-a))) (hs' : s ≤ 1 + (7/6)*(s/τ₀))
    (hD : 2 ≤ D*τ₀) (hstart : τ₀ ≤ Last.ceiling (α^2) * E α v₀^2)
    (ht : 0 < A α u - c*B α u)
    (hchain : τ/τ₀ ≤ exp u * sinh u / (B α u * (A α u + α^2 * B α u)) *
      ((A α u - c * B α u) / A α u)) :
    τ ≤ Last.ceiling (α^2) := by
  obtain ⟨v,hv,hc',hτ'⟩ :=
    common_time hα ha hv₀ hρ hp hp' hs ha₁ hτ₀ hc hs' hD hstart
  have h := (mul_le_mul_of_nonneg_right hchain (sq_nonneg (E α v))).trans
    (quotient_compensation hα ha hu hv hc' ht)
  calc
    τ = τ/τ₀ * τ₀ := (div_mul_cancel₀ _ hτ₀.ne').symm
    _ ≤ τ/τ₀ * (Last.ceiling (α^2) * E α v^2) :=
      mul_le_mul_of_nonneg_left hτ' (div_pos hτ hτ₀).le
    _ = Last.ceiling (α^2) * (τ/τ₀ * E α v^2) := by ring
    _ ≤ Last.ceiling (α^2) := mul_le_of_le_one_right (Last.ceiling_pos _).le h

/-- In a chain of length zero only the initial estimate is needed. -/
theorem uniform_start (hα : 0 < α) (ha : α < 1) (hv₀ : 0 ≤ v₀)
    (hstart : τ₀ ≤ Last.ceiling (α^2) * E α v₀^2) : τ₀ ≤ Last.ceiling (α^2) :=
  hstart.trans (mul_le_of_le_one_right (Last.ceiling_pos _).le
    (pow_le_one₀ (E_pos hα hv₀).le (E_le hα ha _)))

end Displacement

end RealPowers
