import EntropyRealPowers.LastNextRoom
import EntropyRealPowers.PartnerVisits

/-!
# No landing before the first point of the opposite branch

We can shorten the prefix argument of Section 18. Suppose the two
positive landings start at different points. Follow the inverse of
the first landing while increasing the terminal value from the new
minimum to its first preimage on the opposite branch. The other
starting point cannot lie inside this interval. Indeed, the remaining
signs would have to be one or more complete turns of the opposite
branch, so the intermediate visit would already be at least as high
as that first preimage.

This gives one lower bound for the separation of the two starts. The
other follows from the signed chord of the second landing.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Function

variable {D : Model} {W N B : Word} {m : ℕ} {t x y z : ℝ}

/-- At a visit strictly between the minimum and its partner, the
remaining word consists of entire turns. Read the word at the visit
to obtain the lower bound for its height. -/
theorem first_visit (c : D.NegativeCycle N t) (a : D.Segment W x y)
    (ha : D.High x W.length t) (b : D.Landing B x t)
    (hy : y ∈ Ioo t (D.partner N t)) : D.g (flipLast N) t ≤ y := by
  have hl : W.length < B.length := by
    rcases lt_trichotomy W.length B.length with h|h|h
    · exact h
    · have ht := a.iterate
      rw [h,b.iterate] at ht
      exact (hy.1.ne ht).elim
    · exact ((ha _ ((word_ne_iff _).mp b.nonempty) h).ne b.iterate.symm).elim
  have hh := b.high.right (show W.length+(B.length-W.length) ≤ B.length by omega)
  have he : D.f^[B.length-W.length] (D.f^[W.length] x) = t := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hl.le,b.iterate]
  have hv : D.f^[W.length] x ∈ Ioo t (D.partner N t) := a.iterate.symm ▸ hy
  obtain ⟨_,k,hk,hr⟩ := c.visits hv ⟨le_rfl,c.lt_partner⟩ (by omega) hh he
  have hB := D.read_add x W.length (B.length-W.length)
  rw [Nat.add_sub_of_le hl.le,b.read_eq,a.read_eq,hr] at hB
  have hb : D.Segment (W ++ turns (flipLast N) k) x t := hB ▸ b.toSegment
  have hcut := hb.at_cut
  rw [a.iterate,D.g_turns_flip] at hcut
  exact (c.stages_increase.monotone (show 1 ≤ k from hk)).trans_eq hcut.symm

/-- Continue the first positive branch only until its first possible
visit to the starting point of another landing. -/
theorem next_visit (a : D.Landing W z t) (b : D.Landing B x t)
    (c : D.NegativeCycle N t) (hx : z < x) :
    D.g W (D.g (flipLast N) t) ≤ x := by
  by_contra! he
  have hz := c.flip_larger le_rfl c.lt_partner
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hz.le (D.g_continuous W).continuousOn
    (show x ∈ Ioo _ _ from ⟨a.start.trans_lt hx,he⟩)
  have hβ := hy.2.trans (c.flip_lt_partner c.pos c.lt_partner)
  have hp := c.pos.trans hy.1
  have hh := c.continue_prefix a.toSegment a.lt ⟨le_rfl,c.lt_partner⟩ a.high
    (u := y^D.α) ⟨rpow_lt_rpow c.pos.le hy.1 D.α_pos,rpow_lt_rpow hp.le hβ D.α_pos⟩
  rw [D.signedDomain_root a.nonempty hp,D.G_root a.nonempty,hy'] at hh
  exact hy.2.not_ge (first_visit c ⟨hh.1,hy'⟩ hh.2.1 b ⟨hy.1,hβ⟩)

end RealPowers.Last
