import EntropyRealPowers.LastBeta
import EntropyRealPowers.PositiveTransfer
import EntropyRealPowers.PartnerBranches

/-!
# Transfer of curvature in the double-turn case

The fixed endpoint for the opposite period is its own partner.
Use that endpoint as unit for the transfer inequality, then return
to the unit of the smaller minimum. The linear part of the transfer
already suffices. In the concatenation of the two words the first
part contributes with a positive sign.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model

variable {D : Model} {N : Word} {t y : ℝ} {m : ℕ}

/-- A regular word evaluated below a larger endpoint at which its
curvature quantity is nonnegative. -/
theorem transfer_between (hd : D.Domain N y) (ht : D.Domain N t) (hw : N ≠ [])
    (hy : y < t) (hh : 0 ≤ D.Hval N t) :
    (1 + D.α)/2 * (1-y/t) ≤ D.Hval N y := by
  have hp := ht.pos hw
  have h₁ : (D.rescale t hp).Domain N 1 := by rwa [rescale_domain,mul_one]
  have h₂ := hd.rescale_div hp
  have hx := (div_lt_one hp).mpr hy
  have he := (D.rescale t hp).transfer_linear (div_pos (hd.pos hw) hp) hx
  rw [← hd.H_div hp]
  apply he.trans
  apply h₂.transfer_lower h₁ hw hx
  rwa [h₁.rescale_Hval,mul_one]

theorem turn_minimum (c : D.NegativeCycle N 1) (hs : D.SignThrough m)
    (hc : D.CyclesThrough m) (hl : N.length ≤ m) :
    (1 + D.α) * min |D.Pval N 1| (1/2) / (1 + min |D.Pval N 1| (1/2)) ≤
      D.Hval (flipLast N) 1 := by
  have hw := flipLast_ne_nil.mpr c.nonempty
  have hh := c.partner_segment.H_pos_of_minimum hw (fun i _ _ => c.partner_minimum i)
    hs (by rwa [flipLast_length])
  have ht := transfer_between (c.domain_pair one_pos c.lt_partner.le).2 c.partner_segment.domain
    hw c.lt_partner hh.le
  have ha := add_pos zero_lt_one D.α_pos
  have hb : (1 + D.α) * min |D.Pval N 1| (1/2) ≤ D.Hval N 1 := by
    apply le_trans _ (hc N 1 hl c.toCycle c.negative)
    refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans
      (by rw [mul_one_div]; exact le_max_left _ _)
  have h₁ := c.partner_lower hb
  let r := min |D.Pval N 1| (1/2)
  have hr : 0 ≤ r := le_min (abs_nonneg _) (by norm_num)
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hp := c.partner_pos
  have h₂ : r / (1+r) ≤ (1 - 1/D.partner N 1)/2 := by
    have h₃ := (div_le_iff₀ (sub_pos.mpr hr')).mp h₁
    field_simp
    linarith only [h₃]
  apply le_trans _ ht
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le]

/-- Return to an arbitrary unit. -/
theorem turn_minimum_at (c : D.NegativeCycle N t) (hs : D.SignThrough m)
    (hc : D.CyclesThrough m) (hl : N.length ≤ m) :
    (1 + D.α) * min |D.Pval N t| (1/2) / (1 + min |D.Pval N t| (1/2)) ≤
      D.Hval (flipLast N) t := by
  have hn : (D.rescale t c.pos).NegativeCycle N 1 :=
    ⟨c.normalize,by rw [c.normalize_P]; exact c.negative⟩
  have hh := turn_minimum hn (hs.rescale t c.pos) (hc.rescale t c.pos) hl
  have hd := (hn.domain_pair one_pos hn.lt_partner.le).2
  rw [c.normalize_P,hd.rescale_Hval,mul_one] at hh
  exact hh

/-- For the first word the junction is the value at the opposite
sign of the new cycle. It lies strictly below that cycle's partner. -/
theorem double_coeff (c : D.NegativeCycle N t) (hs : D.SignThrough m)
    (hc : D.CyclesThrough m) (hl : N.length ≤ m) (h : D.Clear (N ++ flipLast N) t)
    (hp : 0 < D.g (N ++ flipLast N) t) (hx : D.g (N ++ flipLast N) t < t) :
    A D (N ++ flipLast N) t ≤
      1 - (1-D.α^2) * min |D.Pval N t| (1/2) / (1 + min |D.Pval N t| (1/2)) := by
  obtain ⟨h₁,h₂⟩ := h.domain.toSegment.split
  have hz : D.g (flipLast N) t ∈ Ico t (D.partner N t) :=
    ⟨(c.flip_gt c.pos h₂.domain).le,c.flip_lt_partner c.pos c.lt_partner⟩
  have hh := c.high_terminal hz (h.high.left (by simp)) h₁.iterate
  have hH := hs.self h₁ c.nonempty hl hp.le (hx.le.trans hz.1) hh
  have hr := turn_minimum_at c hs hc hl
  have hP := h₂.domain.orientation_pos.mpr c.flipped
  have he : (1 + D.α) * min |D.Pval N t| (1/2) / (1 + min |D.Pval N t| (1/2)) ≤
      D.Hval (N ++ flipLast N) t := by
    rw [h.domain.H_append c.nonempty (flipLast_ne_nil.mpr c.nonempty)]
    exact hr.trans (le_add_of_nonneg_right (mul_pos (div_pos (mul_pos hP c.pos)
      (c.pos.trans_le hz.1)) hH).le)
  have hd : D.δ * (1+D.α) = 1-D.α^2 := by
    rw [show D.δ = 1-D.α from rfl]
    ring
  rw [A,← hd,mul_assoc D.δ,mul_div_assoc D.δ]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he D.δ_pos.le) _

end RealPowers.Last
