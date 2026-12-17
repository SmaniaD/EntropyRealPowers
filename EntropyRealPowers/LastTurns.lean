import EntropyRealPowers.LastLandingBase
import EntropyRealPowers.SignStep

/-!
# One or two turns at a minimum

A single turn has a signed inverse on the whole interval from minus
one to one. For two turns around a negative cycle the first inverse
has to extend further. We only need to reach the opposite preimage
of one. The interval of points between one and that preimage contains
no other point of the cycle, which permits the continuation.

The shortest positive return gives the gap used in the induction
for the derivative of a positive landing.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Function

variable {D : Model} {W C E : Word} {m j : ℕ} {x y u : ℝ}

/-- Shortest positive return. Inside the signed interval the whole
excursion avoids the minimum up to its last step. -/
structure PositiveReturn (D : Model) (E : Word) : Prop where
  nonempty : E ≠ []
  fixed : D.Segment E 1 1
  orient : orientation E = 1
  signed : ∀ u : ℝ, |u| ≤ 1 → D.SignedDomain E u
  high : ∀ u : ℝ, |u| < 1 → D.High (D.G E u) E.length 1

namespace PositiveReturn

theorem single (hc : D.Cycle C 1) (ho : orientation C = 1) : PositiveReturn D C :=
  ⟨hc.nonempty,hc.toSegment,ho,
   fun _ hu => (hc.signed_interval (by simpa using hu)).1,
   fun _ hu => (hc.signed_interval (by simpa using hu.le)).2⟩

/-- A point of the cycle other than one cannot lie on the interval
covered by the signed inverse. It reaches one in fewer than a period. -/
theorem obstacle (hc : D.Cycle C 1) (i : ℕ) (hi : 0 < i) (hi' : i < C.length) :
    D.G C (-1) < D.f^[i] 1 := by
  by_contra! he
  have hg : D.f^[i] 1 ∈ Icc (D.G C 1) (D.G C (-1)) := by
    rw [D.G_one hc.nonempty,hc.start]
    exact ⟨(hc.high _ hi hi').le,he⟩
  obtain ⟨u,hu,hv⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    (D.G_continuous C).continuousOn hg
  have hh := (hc.signed_interval (u := u) (by simpa using abs_le.mpr hu)).2
  have hgt := hh (C.length-i) (by omega) (by omega)
  rw [hv, ← iterate_add_apply, Nat.sub_add_cancel hi'.le, hc.iterate] at hgt
  exact lt_irrefl _ hgt

theorem extended (hc : D.Cycle C 1) (hy : 1 ≤ y) (hy' : y ≤ D.G C (-1)) :
    D.Domain C y ∧ D.High (D.g C y) C.length 1 := by
  have hp := zero_lt_one.trans_le hy
  have hh : D.High (D.G C 1) C.length 1 := by
    rw [D.G_one hc.nonempty, hc.start]
    exact hc.high
  have hr := Real.one_le_rpow hy D.α_pos.le
  have hd := signed_continue (v := y^D.α) (hc.domain.signed_one hc.nonempty) hh one_pos
  rw [D.signedDomain_root hc.nonempty hp, D.G_root hc.nonempty] at hd
  apply hd
  intro u hu j hj hjc
  rw [uIcc_of_le hr] at hu
  rw [abs_of_pos (zero_lt_one.trans_le hu.1)]
  have he := rpow_le_rpow (zero_lt_one.trans_le hu.1).le hu.2 (order_pos D.order).le
  rw [root_pow D.order hp.le] at he
  exact ((he.trans hy').trans_lt (obstacle hc j hj hjc)).ne'

theorem double (hc : D.Cycle C 1) (ho : orientation C = -1) :
    PositiveReturn D (C ++ C) := by
  have hG := D.G_strictAnti ho
  have h1 := hc.domain.signed_one hc.nonempty
  have hneg := (hc.signed_interval (u := -1) (by simp)).1
  have hh (u : ℝ) (hu : |u| ≤ 1) :
      D.SignedDomain C u ∧ D.Domain C (D.G C u) ∧ D.High (D.g C (D.G C u)) C.length 1 := by
    have hd := (hc.signed_interval (u := u) (by simpa using hu)).1
    refine ⟨hd, extended hc ?_ (hG.antitoneOn hneg hd (abs_le.mp hu).1)⟩
    have ht := hG.antitoneOn hd h1 (abs_le.mp hu).2
    rwa [D.G_one hc.nonempty, hc.start] at ht
  refine ⟨by simp [hc.nonempty],hc.toSegment.append hc.toSegment,?_,?_,?_⟩
  · rw [orientation_append,ho]; norm_num
  · intro u hu
    rw [D.signedDomain_append C hc.nonempty]
    exact ⟨(hh u hu).1,(hh u hu).2.1⟩
  · intro u hu
    obtain ⟨hd,hd',hh'⟩ := hh u hu.le
    have ht := hG hd h1 (abs_lt.mp hu).2
    rw [D.G_one hc.nonempty,hc.start] at ht
    rw [D.G_append C hc.nonempty]
    exact hd'.toSegment.high_join hh' ht (hc.signed_interval (by simpa using hu.le)).2

end PositiveReturn

/-- At any endpoint with positive H, the displacement to the opposite
argument dominates twice the absolute derivative. -/
theorem twice_derivative (hd : D.Domain W 1) (hneg : D.SignedDomain W (-1))
    (hh : 0 < D.Hval W 1) : 2 * |D.Pval W 1| ≤ |D.G W (-1) - D.g W 1| := by
  have hw := hneg.1
  have ht := signed_opposite D.α_pos (s := 1) (by norm_num)
    ((hd.signed_one hw).tangent hneg)
  rw [speed_one hd hw, coefficient_one hd hw, D.G_one hw] at ht
  have ha : A D W 1 ≤ 1 := sub_le_self _ (mul_pos D.δ_pos hh).le
  exact (le_div_self (by positivity) ht.1 ha).trans ht.2

/-- A landing cannot start inside the interval swept out by the
shortest positive return. At an interior argument it would fall
strictly below one before hitting one. -/
theorem PositiveReturn.space (r : PositiveReturn D E) (h : D.Landing W x 1) :
    x ≤ D.G E (-1) := by
  by_contra! hlt
  have hG : D.G E 1 = 1 := (D.G_one r.nonempty).trans r.fixed.start
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (D.G_continuous E).continuousOn
    (show x ∈ Ioo _ _ from ⟨hlt,h.lt.trans_eq hG.symm⟩)
  have hab := abs_lt.mpr hu
  have hh := r.high u hab
  have he' := (r.signed u hab.le).iterate
  rw [he] at hh he'
  have hl := he'.trans_lt (rpow_lt_one (abs_nonneg _) hab (order_pos D.order))
  rcases lt_trichotomy W.length E.length with hw | hw | hw
  · exact (hh _ ((word_ne_iff W).mp h.nonempty) hw).ne h.iterate.symm
  · rw [← hw, h.iterate] at hl
    exact lt_irrefl _ hl
  · exact (h.high _ ((word_ne_iff E).mp r.nonempty) hw).not_ge hl.le

theorem PositiveReturn.gap (r : PositiveReturn D E) (hh : 0 < D.Hval E 1)
    (h : D.Landing W x 1) : 2 * |D.Pval E 1| ≤ 1 - x := by
  have hG : D.G E 1 = 1 := (D.G_one r.nonempty).trans r.fixed.start
  have hd := r.signed (-1) (by norm_num)
  have hg := D.G_strictMono r.orient hd (r.signed 1 (by norm_num)) (by norm_num)
  rw [hG] at hg
  have hp := twice_derivative r.fixed.domain hd hh
  rw [r.fixed.start, abs_of_neg (sub_neg.mpr hg)] at hp
  linarith only [hp,r.space h]

/-- More turns decrease the multiplier, so the displacement needed
for the shortest positive return also suffices for any positive suffix. -/
theorem turns_gap (hc : D.Cycle C 1) (hs : D.SignThrough m) (hl : C.length ≤ m)
    (hj : 0 < j) (ho : orientation (turns C j) = 1) (h : D.Landing W x 1) :
    2 * |D.Pval (turns C j) 1| ≤ 1 - x := by
  rw [hc.P_turns,abs_pow]
  rcases orientation_cases C with hp|hn
  · have hle := pow_le_of_le_one (abs_nonneg _) hc.P_lt.le hj.ne'
    exact (mul_le_mul_of_nonneg_left hle two_pos.le).trans
      ((PositiveReturn.single hc hp).gap (hc.H_pos hs hl) h)
  · have hj' : 2 ≤ j := by
      by_contra! hh
      have he : j = 1 := by omega
      rw [he,turns_one,hn] at ho
      norm_num at ho
    have he : turns C 2 = C ++ C := (turns_succ C 1).trans (by rw [turns_one])
    have h₂ := hc.H_turns_pos hs hl (by decide : 0 < 2)
    rw [he] at h₂
    have hh := (PositiveReturn.double hc hn).gap h₂ h
    rw [← he,hc.P_turns,abs_pow] at hh
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) hc.P_lt.le hj') two_pos.le).trans hh

/-- The opposite preimage of a negative landing cannot exceed the
minimum. Otherwise one would map below itself along an interior
signed argument. -/
theorem negative_gap (h : D.Landing W x 1) (hc : D.Cycle C 1)
    (hs : D.SignThrough m) (hl : W.length ≤ m) (ho : orientation W = -1) :
    2 * |D.Pval W 1| ≤ 1 - x := by
  have hh := hs.self h.toSegment h.nonempty hl h.nonneg h.lt.le h.high
  have hd := Landing.signed_window h hc (u := -1) (by norm_num)
  have hp := twice_derivative h.domain hd hh
  have hg := D.G_strictAnti ho hd (h.domain.signed_one h.nonempty) (by norm_num)
  rw [D.G_one h.nonempty,h.start] at hg
  rw [h.start, abs_of_pos (sub_pos.mpr hg)] at hp
  suffices hle : D.G W (-1) ≤ 1 from hp.trans (sub_le_sub hle le_rfl)
  by_contra! he
  have hG : D.G W 1 < 1 := by rw [D.G_one h.nonempty, h.start]; exact h.lt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1)
    (D.G_continuous W).continuousOn (show (1 : ℝ) ∈ Ioo _ _ from ⟨hG,he⟩)
  have hab := abs_lt.mpr hu
  have he' := (Landing.signed_window h hc hab.le).iterate
  rw [hu'] at he'
  exact (hc.minimum _).not_gt (he'.trans_lt (rpow_lt_one (abs_nonneg u) hab (order_pos D.order)))

end RealPowers.Last
