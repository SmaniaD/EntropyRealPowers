import EntropyRealPowers.Rescale
import EntropyRealPowers.Meeting
import EntropyRealPowers.Jet

/-!
# Using the meeting point as unit

At the first meeting we set the new unit equal to the minimum of the
cycle. We keep both the original word and the full interval of continuation.
Its left endpoint becomes strictly less than one. The quantities P and H
at corresponding points are unchanged.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

theorem Clear.rescale_iff (D : Model) (t : ℝ) (ht : 0 < t) (W : Word) (y : ℝ) :
    (D.rescale t ht).Clear W y ↔ D.Clear W (t*y) := by
  constructor
  · intro h
    have hh := (D.rescale_high t ht _ _ _).mp h.high
    rw [h.domain.rescale_g] at hh
    exact ⟨(D.rescale_domain t ht _ _).mp h.domain, mul_pos ht h.pos, hh⟩
  · intro h
    have hd := (D.rescale_domain t ht _ _).mpr h.domain
    refine ⟨hd,(mul_pos_iff_of_pos_left ht).mp h.pos,?_⟩
    rw [D.rescale_high, hd.rescale_g]
    exact h.high

/-- The change of unit sends the whole interval from y to the first
meeting t onto the interval from y/t to one. We check the strict
inequalities before the meeting and the equality at the meeting separately. -/
theorem Meeting.normalize (h : D.Meeting W y t) :
    (D.rescale t h.pos).Meeting W (y/t) 1 := by
  have ht := h.pos
  let E := D.rescale t ht
  have hd : E.Domain W 1 := (D.rescale_domain _ ht _ _).mpr (by simpa using h.domain)
  have he (i : ℕ) : t * E.f^[i] (E.g W 1) = D.f^[i] (D.g W t) := by
    rw [D.rescale_iterate t ht, hd.rescale_g, mul_one]
  refine ⟨(div_lt_one ht).mpr h.lt,?_,hd,?_,?_,?_⟩
  · intro v hv
    rw [Clear.rescale_iff]
    exact h.before _ ⟨by rw [mul_comm]; exact (div_le_iff₀ ht).mp hv.1,
      mul_lt_of_lt_one_right ht hv.2⟩
  · intro i hi hiw
    change 1 ≤ E.f^[i] (E.g W 1)
    rw [← mul_le_mul_iff_right₀ ht, he, mul_one]
    exact h.minimum i hi hiw
  · obtain ⟨i,hi,hiw,hv⟩ := h.hit
    exact ⟨i,hi,hiw,mul_left_cancel₀ ht.ne' ((he i).trans (hv.trans (mul_one _).symm))⟩
  · intro v hv
    have hs : t*v ∈ Ioc y t :=
      ⟨by rw [mul_comm]; exact (div_lt_iff₀ ht).mp hv.1, mul_le_of_le_one_right ht.le hv.2⟩
    have hvd : D.Domain W (t*v) :=
      h.initial.domain.interval h.domain (by rw [uIcc_of_le h.lt.le]; exact Ioc_subset_Icc_self hs)
    have ha := (D.rescale_domain t ht W v).mpr hvd
    rw [← mul_lt_mul_iff_right₀ ht, ha.rescale_g]
    exact h.below _ hs

/-- Normalize at the minimum of the shorter cycle. The word, the cut
and the number of turns of the suffix stay fixed. -/
theorem Pieces.normalize (h : D.Pieces W A C j t) :
    (D.rescale t h.cycle.pos).Pieces W A C j 1 := by
  have ht := h.cycle.pos
  have hd := (D.rescale_domain t ht A 1).mpr (by simpa using h.domain)
  refine ⟨h.word, h.copies, h.cycle.normalize, h.nonempty, hd, ?_, ?_⟩
  · rw [← mul_lt_mul_iff_right₀ ht, hd.rescale_g, mul_one]
    exact h.start_lt
  · rw [D.rescale_high, hd.rescale_g, mul_one]
    exact h.high

theorem Witness.normalize (h : D.Witness W x y) (ht : 0 < t) :
    (D.rescale t ht).Witness W (x/t) (y/t) := by
  rw [D.rescale_witness, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
  exact h

theorem Segment.rescale_div (h : D.Segment W x y) (ht : 0 < t) :
    (D.rescale t ht).Segment W (x/t) (y/t) := by
  rw [D.rescale_segment, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
  exact h

theorem Cycle.rescale_div (h : D.Cycle W y) (ht : 0 < t) :
    (D.rescale t ht).Cycle W (y/t) := by
  rw [D.rescale_cycle, mul_div_cancel₀ _ ht.ne']
  exact h

theorem Domain.rescale_div (h : D.Domain W y) (ht : 0 < t) :
    (D.rescale t ht).Domain W (y/t) := by
  rw [D.rescale_domain, mul_div_cancel₀ _ ht.ne']
  exact h

/-- At corresponding terminal points, H has exactly the same value.
We use the same change of variables for the inverse multiplier below. -/
theorem Domain.H_div (h : D.Domain W y) (ht : 0 < t) :
    (D.rescale t ht).Hval W (y/t) = D.Hval W y := by
  rw [(h.rescale_div ht).rescale_Hval, mul_div_cancel₀ _ ht.ne']

theorem Domain.P_div (h : D.Domain W y) (ht : 0 < t) :
    (D.rescale t ht).Pval W (y/t) = D.Pval W y := by
  rw [(h.rescale_div ht).rescale_Pval, mul_div_cancel₀ _ ht.ne']

theorem Domain.bound_div (h : D.Domain W y) (ht : 0 < t) :
    (D.rescale t ht).CycleBound W (y/t) ↔ D.CycleBound W y := by
  rw [(h.rescale_div ht).rescale_bound, mul_div_cancel₀ _ ht.ne']

/-- At the meeting we only need a weak sign. Dividing by the positive
terminal point gives K ≥ 0 there. Strict decrease of K gives the strict
inequality at the earlier point y. -/
theorem Meeting.positive_of_meeting (h : D.Meeting W y t) (he : 0 ≤ D.Hval W t) :
    0 < D.Hval W y := by
  rw [h.domain.H_eq h.nonempty] at he
  have hK := nonneg_of_mul_nonneg_right he h.pos
  rw [h.initial.domain.H_eq h.nonempty]
  exact mul_pos h.initial.pos
    (hK.trans_lt (h.initial.domain.Kval_strictAnti h.domain h.nonempty h.lt))

/-- To recover a signed argument from the last input, undo the affine
seed. The argument may vanish, in which case there is no last sign to
recover from the forward orbit. -/
theorem seed_surjective (D : Model) (W : Word) (x : ℝ) : ∃ u, D.seed W u = x := by
  refine ⟨RealPowers.signed (lastSign W) ((x-D.a)/D.rootFactor), ?_⟩
  rw [seed, mul_signed, mul_div_cancel₀ _ D.rootFactor_pos.ne']
  cases lastSign W <;> simp [signed]

/-- The witness fixes the signs only up to the penultimate step.
Recover those steps from the regular orbit, then solve the affine equation
at the final input. This also covers an orbit ending at zero. -/
theorem Witness.exists_signed (h : D.Witness W x y) (hw : W ≠ []) (hy : 0 < y) :
    ∃ u, D.SignedDomain W u ∧ D.G W u = x ∧ |u|^D.ℓ ≤ y := by
  have hr : Regular D.f x (W.length-1) :=
    regular_of_positive fun i hi hin ↦ hy.trans (h.high i hi (by omega))
  have hs := segment_read hr
  rw [h.signs] at hs
  obtain ⟨u,he⟩ := D.seed_surjective W (D.f^[W.length-1] x)
  rw [← he] at hs
  have hd : D.SignedDomain W u := ⟨hw,hs.domain⟩
  have hx : D.G W u = x := hs.start
  exact ⟨u,hd,hx,by rw [← hd.iterate,hx]; exact h.last⟩

theorem Witness.signed_lt_one (h : D.Witness W x y) (hw : W ≠ []) (hy : 0 < y)
    (hy' : y < 1) : ∃ u, D.SignedDomain W u ∧ D.G W u = x ∧ |u| < 1 := by
  obtain ⟨u,hd,he,hpow⟩ := h.exists_signed hw hy
  refine ⟨u,hd,he,?_⟩
  exact lt_of_not_ge fun hge ↦ (hpow.trans_lt hy').not_ge
    (Real.one_le_rpow hge (order_pos D.order).le)

/-- A signed terminal value of modulus less than one rules out an
intermediate occurrence of one. Only the lower bound on its forward
orbit is needed. -/
theorem SignedDomain.no_one (h : D.SignedDomain W u) (hu : |u| < 1)
    (hmin : ∀ i : ℕ, 1 ≤ D.f^[i] 1) {i : ℕ} (hi : i ≤ W.length) :
    D.f^[i] (D.G W u) ≠ 1 := by
  intro he
  have hle := hmin (W.length - i)
  rw [image_of_intermediate h.iterate hi he] at hle
  exact (Real.rpow_lt_one (abs_nonneg u) hu (order_pos D.order)).not_ge hle

/-- Follow the prefix from the meeting along the signed branch. An
intermediate point of the prefix cannot cross one, since its terminal
image has to be strictly below one. -/
theorem Pieces.high_signed (h : D.Pieces W A C j 1) (hu : D.SignedDomain W u)
    (hu' : |u| < 1) : D.High (D.G W u) A.length 1 := by
  have h1 := h.segment.domain.signed_one (by rw [h.word]; simp [h.nonempty])
  have hval : D.G W 1 = D.g A 1 := by
    rw [D.G_one h1.1, h.segment.start]
  have hlt := abs_lt.mp hu'
  intro i hi hia
  by_contra! hle
  let z : ℝ → ℝ := fun v ↦ D.f^[i] (D.G W v)
  have hpos : 1 < z 1 := by unfold z; rw [hval]; exact h.high i hi hia
  have hc : Continuous z := (D.continuous.iterate i).comp (D.G_continuous W)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hlt.2.le hc.continuousOn
    (show 1 ∈ Icc (z u) (z 1) from ⟨hle,hpos.le⟩)
  have hv' := hv.2.lt_of_ne (fun heq ↦ hpos.ne' (heq ▸ he))
  have hd := hu.interval h1 (show v ∈ uIcc u 1 from by rwa [uIcc_of_le hlt.2.le])
  exact hd.no_one (abs_lt.mpr ⟨hlt.1.trans_le hv.1,hv'⟩) h.cycle.minimum
    (hia.trans h.prefix_shorter).le he

end Model

end RealPowers
