import EntropyRealPowers.LastTurns

/-!
# The opposite preimage of a landing

A landing on a periodic minimum sweeps out an interval when the
last sign varies. No interior point of this interval can begin
another landing on the same minimum. We also record the resulting
estimate at a smaller endpoint of a negative word.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Function

variable {D : Model} {B V N : Word} {x y z t u : ℝ} {m : ℕ}

/-- Normalization for either orientation and a possibly zero start. -/
theorem landing_unit (b : D.Landing B x t) (ht : 0 < t) :
    (D.rescale t ht).Landing B (x/t) 1 := by
  refine ⟨?_,b.nonempty,div_nonneg b.nonneg ht.le,(div_lt_one ht).mpr b.lt,?_⟩
  · rw [rescale_segment,mul_one,mul_div_cancel₀ _ ht.ne']
    exact b.toSegment
  · rw [rescale_high,mul_one,mul_div_cancel₀ _ ht.ne']
    exact b.high

theorem landing_inside (b : D.Landing B x t) (c : D.Cycle N t) (hu : |u| < t ^ D.α) :
    D.SignedDomain B u ∧ D.High (D.G B u) B.length t := by
  have ht := c.pos
  have hr := rpow_pos_of_pos ht D.α
  have hv : |u / t ^ D.α| < 1 := by
    rw [abs_div,abs_of_pos hr,div_lt_one hr]
    exact hu
  obtain ⟨hd,hh⟩ := Landing.interior_high (landing_unit b ht) c.normalize hv
  rw [rescale_high,hd.rescale_G,mul_one,mul_div_cancel₀ _ hr.ne'] at hh
  rw [rescale_signedDomain,mul_div_cancel₀ _ hr.ne'] at hd
  exact ⟨hd,hh⟩

theorem landing_signed (b : D.Landing B x t) (c : D.Cycle N t) (hu : |u| ≤ t ^ D.α) :
    D.SignedDomain B u := by
  have ht := c.pos
  have hr := rpow_pos_of_pos ht D.α
  have hv : |u / t ^ D.α| ≤ 1 := by
    rw [abs_div,abs_of_pos hr,div_le_one hr]
    exact hu
  have hd := Landing.signed_window (landing_unit b ht) c.normalize hv
  rwa [rescale_signedDomain,mul_div_cancel₀ _ hr.ne'] at hd

/-- At an interior signed argument, a point reaches a value below
the minimum with no previous visit to the minimum. -/
theorem no_landing_inside (b : D.Landing B x t) (c : D.Cycle N t)
    (d : D.Landing V z t) (hu : |u| < t ^ D.α) : D.G B u ≠ z := by
  intro he
  obtain ⟨hd,hh⟩ := landing_inside b c hu
  have hlast := hd.iterate
  rw [he] at hh hlast
  have hl := Real.rpow_lt_rpow (abs_nonneg u) hu (order_pos D.order)
  rw [root_pow D.order c.pos.le,← hlast] at hl
  rcases lt_trichotomy B.length V.length with ha|ha|ha
  · exact (d.high _ ((word_ne_iff _).mp b.nonempty) ha).not_ge hl.le
  · rw [ha,d.iterate] at hl
    exact lt_irrefl _ hl
  · exact (hh _ ((word_ne_iff _).mp d.nonempty) ha).ne d.iterate.symm

theorem negative_end (b : D.Landing B x t) (c : D.Cycle N t)
    (d : D.Landing V z t) (hx : x < z) : D.G B (-(t^D.α)) ≤ z := by
  by_contra! he
  have hr := rpow_pos_of_pos c.pos D.α
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' (neg_le_self hr.le)
    (D.G_continuous B).continuousOn
    (show z ∈ Ioo _ _ from ⟨((D.G_root b.nonempty t).trans b.start).trans_lt hx,he⟩)
  exact no_landing_inside b c d (abs_lt.mpr hu) hu'

theorem positive_end (b : D.Landing B x t) (c : D.Cycle N t)
    (d : D.Landing V z t) (hx : z < x) : z ≤ D.G B (-(t^D.α)) := by
  by_contra! he
  have hr := rpow_pos_of_pos c.pos D.α
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo (neg_le_self hr.le)
    (D.G_continuous B).continuousOn
    (show z ∈ Ioo _ _ from ⟨he,hx.trans_eq ((D.G_root b.nonempty t).trans b.start).symm⟩)
  exact no_landing_inside b c d (abs_lt.mpr hu) hu'

/-- The tangent estimate with an arbitrary unit. -/
theorem twice_derivative_at (hd : D.Domain B y) (ho : D.SignedDomain B (-(y ^ D.α)))
    (hh : 0 < D.Hval B y) :
    2 * y * |D.Pval B y| ≤ |D.G B (-(y ^ D.α)) - D.g B y| := by
  have hw := ho.1
  have ht := (hd.signed hw).tangent ho
  have hr := rpow_pos_of_pos (hd.pos hw) D.α
  have ha : D.α * tangentFactor (D.G B) (y ^ D.α) (-(y ^ D.α)) ≤ 1 := by
    have h₁ : coefficient D.α (D.G B) (y ^ D.α) ≤ 1 := by
      rw [ordinary_coefficient hd hw,A]
      exact sub_le_self _ (mul_pos D.δ_pos hh).le
    unfold tangentFactor
    unfold coefficient at h₁
    linarith only [h₁]
  have hc := ht.chord_lower
  rw [D.G_root hw,show -(y ^ D.α) - y ^ D.α = -(2 * y ^ D.α) by ring,
    abs_neg,abs_of_pos (mul_pos two_pos hr),div_le_iff₀ ht.pos] at hc
  rw [mul_assoc,signed_speed hd hw]
  linarith only [mul_le_mul_of_nonneg_left hc D.α_pos.le,
    mul_le_mul_of_nonneg_left ha (abs_nonneg (D.G B (-(y ^ D.α)) - D.g B y))]

theorem negative_distinct (b : D.Landing B x t) (c : D.Cycle N t) (d : D.Landing V z t)
    (hx : x < z) (ho : orientation B = -1) (hs : D.SignThrough m) (hl : B.length ≤ m) :
    2 * t * |D.Pval B t| ≤ z - x := by
  have hh := hs.self b.toSegment b.nonempty hl b.nonneg b.lt.le b.high
  have hr := rpow_pos_of_pos c.pos D.α
  have hd := landing_signed b c (u := -(t^D.α)) (by rw [abs_neg,abs_of_pos hr])
  have hg := D.G_strictAnti ho hd (b.domain.signed b.nonempty) (neg_lt_self hr)
  rw [D.G_root b.nonempty] at hg
  have he := twice_derivative_at b.domain hd hh
  rw [abs_of_pos (sub_pos.mpr hg),b.start] at he
  exact he.trans (sub_le_sub (negative_end b c d hx) le_rfl)

/-- Positive landing, with the actual opposite point retained.
This stronger form will be used in the overlap argument. -/
theorem positive_chord (b : D.Landing B x t) (c : D.Cycle N t)
    (ho : orientation B = 1) (hs : D.SignThrough m) (hl : B.length ≤ m) :
    2 * t * D.Pval B t ≤ x - D.G B (-(t ^ D.α)) := by
  have hh := hs.self b.toSegment b.nonempty hl b.nonneg b.lt.le b.high
  have hr := rpow_pos_of_pos c.pos D.α
  have hd := landing_signed b c (u := -(t^D.α)) (by rw [abs_neg,abs_of_pos hr])
  have hg := D.G_strictMono ho hd (b.domain.signed b.nonempty) (neg_lt_self hr)
  rw [D.G_root b.nonempty] at hg
  have he := twice_derivative_at b.domain hd hh
  rwa [abs_of_neg (sub_neg.mpr hg),b.start,neg_sub,
    abs_of_pos (b.domain.orientation_pos.mpr ho)] at he

/-- At an earlier terminal value, a landing starting at one admits
the negative-end tangent with the same upper bound `t`. -/
theorem negative_earlier (b : D.Landing B x t) (c : D.Cycle N t)
    (ho : orientation B = -1) (hs : D.SignThrough m) (hl : B.length ≤ m)
    (hy : 1 < y) (hy' : y < t) (he : D.g B y = 1) :
    2 * y * |D.Pval B y| ≤ t - 1 := by
  have hp := zero_lt_one.trans hy
  have hr := rpow_pos_of_pos hp D.α
  have hr' := rpow_lt_rpow hp.le hy' D.α_pos
  obtain ⟨hd,hh⟩ := landing_inside b c (u := y ^ D.α) (by rwa [abs_of_pos hr])
  have hd' := (D.signedDomain_root b.nonempty hp).mp hd
  rw [D.G_root b.nonempty] at hh
  have hv := hs.self hd'.toSegment b.nonempty hl (zero_le_one.trans he.ge)
    (he.le.trans hy.le) (hh.weaken hy'.le)
  have hn := landing_signed b c (u := -(y^D.α)) (by rw [abs_neg,abs_of_pos hr]; exact hr'.le)
  have hg := D.G_strictAnti ho hn hd (neg_lt_self hr)
  rw [D.G_root b.nonempty] at hg
  have hc := twice_derivative_at hd' hn hv
  rw [abs_of_pos (sub_pos.mpr hg),he] at hc
  apply hc.trans
  apply sub_le_sub _ le_rfl
  by_contra! hx
  have ha : D.G B (y ^ D.α) < t := by rw [D.G_root b.nonempty,he]; exact hy.trans hy'
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' (neg_le_self hr.le)
    (D.G_continuous B).continuousOn (show t ∈ Ioo _ _ from ⟨ha,hx⟩)
  have hu'' := (abs_lt.mpr hu).trans hr'
  have he' := (landing_inside b c hu'').1.iterate
  have hlt := rpow_lt_rpow (abs_nonneg u) hu'' (order_pos D.order)
  rw [hu'] at he'
  rw [root_pow D.order c.pos.le,← he'] at hlt
  exact (c.minimum _).not_gt hlt

theorem H_pos_before (ht : D.Domain B t) (hy : D.Domain B y)
    (hb : B ≠ []) (hyt : y < t) (hh : 0 ≤ D.Hval B t) : 0 < D.Hval B y := by
  rw [ht.H_eq hb] at hh
  rw [hy.H_eq hb]
  have hk := nonneg_of_mul_nonneg_right hh (ht.pos hb)
  exact mul_pos (hy.pos hb) (hk.trans_lt (hy.Kval_strictAnti ht hb hyt))

end RealPowers.Last
