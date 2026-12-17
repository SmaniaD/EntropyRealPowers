import EntropyRealPowers.LastDistinct
import EntropyRealPowers.Partner

/-!
# Stopping the opposite segment at its first visit

Suppose the decreasing word itself lands on the new minimum. At the
opposite sign the endpoint still has a regular preimage, but one of
the intermediate points can equal the minimum. We stop the segment at
the first such equality. The start lies strictly between the partner
and the new minimum, by repulsion at every regular fixed point.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Function

variable {D : Model} {W C N : Word} {x y z t : ℝ} {m : ℕ}

/-- A regular positive fixed point of an inverse word has inverse
multiplier of absolute value below one. The chosen point need not
be the minimum of its orbit. -/
theorem fixed_contraction (hd : D.Domain W y) (hw : W ≠ []) (he : D.g W y = y) :
    |D.Pval W y| < 1 := by
  rw [Pval,P,abs_inv]
  apply inv_lt_one_of_one_lt₀
  apply D.repelling _ _ ((word_ne_iff W).mp hw) (hd.iterate.trans he.symm)
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [iterate_zero_apply,he]
    exact hd.pos hw
  · exact hd.toSegment.positive hp hi.le

theorem below_fixed (h₁ : D.Segment W x x) (h₂ : D.Domain W y) (hw : W ≠ []) (hl : x < y) :
    D.g W y < y := by
  apply sub_pos.mp
  apply positive_of_upcrossings (f := fun t => t - D.g W t) hl
    (continuous_id.sub (D.g_continuous W)) (sub_nonneg.mpr h₁.start.le)
  intro t ht he
  have hd := h₁.domain.interval h₂ (t := t) (by rwa [uIcc_of_le hl.le])
  have hp := fixed_contraction hd hw (sub_eq_zero.mp he).symm
  rw [((hasDerivAt_id' t).fun_sub hd.hasDerivAt).deriv]
  exact sub_pos.mpr ((le_abs_self _).trans_lt hp)

theorem opposite_weak (b : D.Landing W x t) (c : D.Cycle N t) :
    D.Domain (flipLast W) t ∧
      ∀ i, 0 < i → i < (flipLast W).length → t ≤ D.f^[i] (D.g (flipLast W) t) := by
  have hr := rpow_pos_of_pos c.pos D.α
  have hs : Ioo (-(t^D.α)) (t^D.α) ⊆
      {u | D.SignedDomain W u ∧ D.High (D.G W u) W.length t} :=
    fun _ hu => landing_inside b c (abs_lt.mpr hu)
  have hh := signed_domain_closure (W := W) (v := -(t^D.α)) c.pos (closure_mono hs
    (by rw [closure_Ioo (neg_lt_self hr).ne]; exact left_mem_Icc.mpr (neg_le_self hr.le)))
  rw [D.signedDomain_neg_root b.nonempty c.pos,D.G_neg_root b.nonempty] at hh
  rwa [flipLast_length]

/-- A segment whose intermediate points are weakly above the terminal
point contains a landing with the same start. -/
theorem landing_of_weak (hd : D.Segment W x t) (hw : W ≠ []) (hx : 0 ≤ x) (hxt : x < t)
    (hh : ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] x) :
    ∃ V, D.Landing V x t := by
  classical
  have hv : ∃ i, 0 < i ∧ i ≤ W.length ∧ D.f^[i] x = t :=
    ⟨W.length,(word_ne_iff W).mp hw,le_rfl,hd.iterate⟩
  let k := Nat.find hv
  have hk : 0 < k ∧ k ≤ W.length ∧ D.f^[k] x = t := Nat.find_spec hv
  have hs := segment_read (regular_of_positive (D := D) (x := x) (n := k)
    (fun _ hi hi' => hd.positive hi (hi'.trans hk.2.1)))
  rw [hk.2.2] at hs
  refine ⟨D.read x k,hs,(word_ne_iff _).mpr (by rw [read_length]; exact hk.1),hx,hxt,?_⟩
  rw [read_length]
  intro i hi hi'
  have hw' := hi'.trans_le hk.2.1
  exact (hh i hi hw').lt_of_ne (fun he => Nat.find_min hv hi' ⟨hi,hw'.le,he.symm⟩)

/-- Bound on two turns after returning to the original unit. -/
theorem negative_space (b : D.Landing W x t) (c : D.Cycle N t)
    (hn : D.Pval N t < 0) (hs : D.SignThrough m) (hl : N.length ≤ m) :
    2 * |D.Pval N t| ^ 2 ≤ 1 - x / t := by
  have h := c.normalize
  have hp : (D.rescale t c.pos).Pval N 1 < 0 := by
    rw [c.normalize_P]
    exact hn
  have hh := h.H_turns_pos (hs.rescale t c.pos) hl (by decide : 0 < 2)
  have he : turns N 2 = N ++ N := (turns_succ N 1).trans (by rw [turns_one])
  rw [he] at hh
  have hd := (PositiveReturn.double h (h.domain.orientation_neg.mp hp)).gap hh (landing_unit b c.pos)
  rwa [← he,h.P_turns,abs_pow,c.normalize_P] at hd

/-- If the partner is strictly earlier, we can use the opposite
sign to bound the distance between the partner and the new minimum.
The bound is expressed in units of the new minimum. -/
theorem opposite_room (hc : D.NegativeCycle C 1) (b : D.Landing C x t)
    (c : D.Cycle N t) (hn : D.Pval N t < 0) (hs : D.SignThrough m) (hl : N.length ≤ m)
    (ht : D.partner C 1 < t) : 2 * |D.Pval N t| ^ 2 ≤ 1 - D.partner C 1 / t := by
  obtain ⟨hd,hh⟩ := opposite_weak b c
  have hw := flipLast_ne_nil.mpr hc.nonempty
  have hx := hc.partner_fixed.symm.trans_lt (hc.flip_increases hc.partner_segment.domain hd ht)
  have hxt := below_fixed hc.partner_segment hd hw ht
  obtain ⟨V,hv⟩ := landing_of_weak hd.toSegment hw (hc.partner_pos.trans hx).le hxt hh
  exact (negative_space hv c hn hs hl).trans
    (sub_le_sub_left (div_le_div_of_nonneg_right hx.le c.pos.le) _)

end RealPowers.Last
