import EntropyRealPowers.PeriodSplit

/-!
# Tangents to the whole inverse and the prefix

There are two estimates on the inverse multiplier of the original
cycle. For the first one we move toward the opposite argument. It uses
the position of the image. For the second we move toward the first
meeting. It uses the inverse multiplier at that meeting.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

/-- A signed branch through a periodic minimum can be continued to
all arguments strictly smaller in modulus than the positive root of
that minimum. We work in units of the minimum. The initial value
of the inverse may be negative. -/
theorem Cycle.continue_prefix_below (hc : D.Cycle C 1)
    (hd : D.Domain A 1) (ha : A ≠ []) (hh : D.High (D.g A 1) A.length 1)
    (hu : |u| < 1) : D.SignedDomain A u ∧ D.High (D.G A u) A.length 1 := by
  have h₁ := hd.signed_one ha
  have h₂ : D.High (D.G A 1) A.length 1 := by rwa [D.G_one ha]
  have he := (D.high_open (D.G_continuous A) A.length 1).mem_nhds h₂
  have hv : ∀ᶠ v in 𝓝[<] (1 : ℝ),
      v ∈ Ioo (-1) 1 ∧ D.SignedDomain A v ∧ D.High (D.G A v) A.length 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
      h₁.eventually.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds he]
      with v hv hd' hh'
    exact ⟨hv,hd',hh'⟩
  obtain ⟨v,hv,hv',hv''⟩ := hv.exists
  refine signed_continue_on isPreconnected_Ioo hv hv' hv'' one_pos ?_ (abs_lt.mp hu)
  intro t ht i _ _
  exact ((Real.rpow_lt_one (abs_nonneg t) (abs_lt.mpr ht)
    (order_pos D.order)).trans_le (hc.minimum i)).ne'

/-- The chord estimate at the original minimum in terms of H rather
than the half nonlinearity. -/
theorem PeriodData.whole (h : D.PeriodData W A C j x)
    (hb : 0 < t) (hd : D.SignedDomain W (-t)) (hs : D.G W (-t) ≤ z) :
    |D.Pval W x| ≤ (z-x)/x *
      (D.α*x^D.α/(t+x^D.α)+D.δ/2*(1-D.Hval W x)) := by
  have hα := D.α_pos
  have hx := h.x_pos
  have hy := h.root_pos
  have ho := h.cycle.domain.orientation_neg.mp h.negative
  have ht := h.signed.tangent hd
  have hlt : -t < x^D.α := (neg_neg_of_pos hb).trans hy
  have hG := D.G_strictAnti ho hd h.signed hlt
  rw [h.signed_start] at hG
  have hc := ht.chord_lower
  rw [h.signed_start,abs_of_pos (sub_pos.mpr hG), abs_of_neg (sub_neg.mpr hlt)] at hc
  have he := (div_le_iff₀ ht.pos).mp (hc.trans (sub_le_sub_right hs x))
  rw [tangentFactor,h.cycle.domain.k_jet h.cycle.nonempty,σ] at he
  rw [h.cycle.domain.P_jet h.cycle.nonempty,abs_mul,abs_of_pos (div_pos (mul_pos hα hy) hx)]
  field_simp at he ⊢
  linarith only [he]

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem signed_zero : D.SignedDomain A 0 :=
  (h.parts.cycle.continue_prefix_below h.parts.domain h.parts.nonempty h.parts.high
    (by simp : |(0:ℝ)| < 1)).1

/-- The tangent at Y toward one has a factor strictly below one.
This strict inequality is useful when comparing the two multipliers. -/
theorem factor_lt : tangentFactor (D.G W) (x^D.α) 1 < 1 := by
  have he : 0 < halfN (D.G W) (x^D.α) := by
    rw [h.cycle.domain.k_jet h.cycle.nonempty]
    exact div_pos (mul_pos D.σ_pos (sub_pos.mpr h.H_lt_one)) h.toPeriodData.root_pos
  exact sub_lt_self _ (mul_pos (sub_pos.mpr h.toPeriodData.root_lt) he)

theorem derivative_strict : x * |D.Pval W x| < x^D.α * |D.Pval W 1| := by
  have hx := h.toPeriodData.x_pos
  have hy := h.toPeriodData.root_pos
  have ht := h.toPeriodData.signed.tangent (h.meeting.domain.signed_one h.cycle.nonempty)
  have hlt := div_lt_div_of_pos_left (abs_pos.mpr h.toPeriodData.signed.deriv_ne)
    (sq_pos_of_pos ht.pos) (pow_lt_one₀ ht.pos.le h.factor_lt (by decide : (2:ℕ) ≠ 0))
  rw [div_one] at hlt
  have hr := hlt.trans_le ht.deriv_le
  have hα := D.α_pos
  rw [h.cycle.domain.P_jet h.cycle.nonempty, h.meeting.domain.P_at_one h.cycle.nonempty,
    abs_mul, abs_of_pos (div_pos (mul_pos hα hy) hx), abs_mul, abs_of_pos hα]
  field_simp
  exact hr

/-- The inequality forced by the assumption that the derivative of
the prefix at one is at most x. -/
theorem multiplier_upper (hp : D.Pval A 1 ≤ x) :
    |D.Pval W x| < |D.Pval C 1| * x^D.α := by
  have hle : |D.Pval W 1| ≤ |D.Pval C 1| * x := by
    rw [h.abs_at_meeting]
    exact mul_le_mul h.power_le hp h.prefix_pos.le h.p_pos.le
  apply lt_of_mul_lt_mul_left _ h.toPeriodData.x_pos.le
  exact (h.derivative_strict.trans_le
    (mul_le_mul_of_nonneg_left hle h.toPeriodData.root_pos.le)).trans_eq (by ring)

/-- The tangent on the prefix forces its value at zero below zero as
soon as the derivative at one is larger than x. -/
theorem zero_neg (hh : 0 < D.Hval A 1) (hle : x < D.Pval A 1) :
    D.G A 0 < 0 := by
  have hi := h.parts.domain.signed_one h.parts.nonempty
  have hd := hi.deriv_pos h.parts.domain h.prefix_pos
  have hlt : D.G A 0 < D.G A 1 := D.G_strictMono h.increasing h.signed_zero hi zero_lt_one
  have ht := hi.tangent h.signed_zero
  have he := ht.chord_lower
  rw [abs_of_pos hd,zero_sub,abs_neg,abs_one,mul_one,abs_of_neg (sub_neg.mpr hlt),
    neg_sub, div_le_iff₀ ht.pos] at he
  have ha := D.α_pos
  have hb : D.α * tangentFactor (D.G A) 1 0 < 1 := by
    rw [tangentFactor,h.parts.domain.k_at_one h.parts.nonempty,σ]
    field_simp
    linarith only [D.α_lt, mul_pos D.δ_pos hh, show D.δ = 1-D.α from rfl]
  have hdiff := mul_lt_of_lt_one_right (sub_pos.mpr hlt) hb
  rw [h.parts.domain.P_at_one h.parts.nonempty] at hle
  have hg : D.G A 1 < x := (D.G_one h.parts.nonempty).trans_lt h.below_x
  linarith only [hle, hg, hdiff, mul_le_mul_of_nonneg_left he ha.le]

end BadCycle

/-- Tangent to the increasing signed inverse at one. The left side
is the derivative of the ordinary inverse. -/
theorem Domain.prefix_chord (h : D.Domain A 1) (ha : A ≠ [])
    (hp : 0 < D.Pval A 1) (ht : D.SignedDomain A t) (hlt : 1 < t) :
    D.Pval A 1 ≤ (D.G A t - D.g A 1) * (D.α/(t-1)+D.δ/2*(D.Hval A 1-1)) := by
  have h1 := h.signed_one ha
  have hd := h1.deriv_pos h hp
  have he := D.G_strictMono (h.orientation_pos.mp hp) h1 ht hlt
  have hc := h1.tangent ht
  have hch := hc.chord_lower
  rw [abs_of_pos hd,abs_of_pos (sub_pos.mpr hlt),abs_of_pos (sub_pos.mpr he),
    div_le_iff₀ hc.pos,D.G_one ha,tangentFactor,h.k_at_one ha,σ] at hch
  have hα := D.α_pos
  have hu := sub_pos.mpr hlt
  rw [h.P_at_one ha]
  field_simp at hch ⊢
  linarith only [hch]

/-- Using the displacement in two turns removes the signed argument
from the denominator of the chord estimate. -/
theorem growth_ratio {p H T a : ℝ} (ha : 0 < a) (hp : 0 < p)
    (ht : 1 < t)
    (hd : 0 < 1+(1-a)/(2*a)*(1-H+p)*(1+t))
    (hg : 1+p*(1+t)/(1+(1-a)/(2*a)*(1-H+p)*(1+t)) ≤ t) :
    a/(t-1)+(1-a)/2*(T-1) ≤ (1-(1-a)*H+(1-a)*p*T)/(2*p) := by
  have hr : p*(1+t)/(1+(1-a)/(2*a)*(1-H+p)*(1+t)) ≤ t-1 := by linarith
  rw [div_le_iff₀ hd] at hr
  have he : p/(t-1) ≤ 1/(1+t)+(1-a)/(2*a)*(1-H+p) := by
    have ht' : 0 < 1+t := by linarith
    have htt := sub_pos.mpr ht
    field_simp at hr ⊢
    linarith only [hr]
  have hi : 1/(1+t) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hj := he.trans (add_le_add_left hi ((1-a)/(2*a)*(1-H+p)))
  have htt := sub_pos.mpr ht
  field_simp at hj ⊢
  linarith only [hj]

end Model

end RealPowers
