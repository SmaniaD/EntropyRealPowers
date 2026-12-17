import EntropyRealPowers.SingleTurn
import EntropyRealPowers.ChainScale
import EntropyRealPowers.ChainUniform
import EntropyRealPowers.LastPair

/-!
# Control at the last minimum

The initial chain has one cycle and has not been extended. In this case
the prefix at one may start below zero. After any extension it starts
from a positive point at the new minimum. We construct the comparison
in both cases, and transfer the bound for the displacement to the unit
used at that minimum.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open Displacement Real

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

variable {N : Word}

theorem rescale_one (D : Model) : D.rescale 1 one_pos = D := by
  cases D
  simp [Model.rescale]

/-- A landing with positive initial point admits the second realization
by a small increase of the terminal point. All the inequalities used
for this increase are strict. -/
theorem NegativeCycle.comparison_of_landing (hc : D.NegativeCycle C 1)
    (hb : D.CycleBound C 1) (hm : C.length ≤ m) (ha : A.length ≤ m)
    (hl : D.Landing A (D.g A 1) 1) (hp : 0 < D.g A 1) :
    ∃ v, D.Comparison m C A v ∧ 0 < D.g A v := by
  have ho := (D.high_open (D.g_continuous A) A.length 1).mem_nhds hl.high
  have hv : ∀ᶠ y in 𝓝[>] (1 : ℝ), y ∈ Ioo 1 (D.G C (-1)) ∧
      D.Domain A y ∧ D.g A y ∈ Ioo 0 1 ∧ D.High (D.g A y) A.length 1 := by
    have hg := (D.g_continuous A).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hp hl.lt)
    filter_upwards [Ioo_mem_nhdsGT hc.Z_gt,
      hl.domain.eventually.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds hg, mem_nhdsWithin_of_mem_nhds ho] with y hy hd hy' hh
    exact ⟨hy,hd,hy',hh⟩
  obtain ⟨v,hv',hd,hv'',hh⟩ := hv.exists
  exact ⟨v,⟨hc.toCycle,hc.negative,hb,hm,ha,hl.domain,hl.lt,hl.high,hd,hv'.1,hv'.2,
    hv''.1.le,hv''.2,hh⟩,hv''.1⟩

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem shorter_sign : D.SignThrough (W.length-1) := h.sign.mono (Nat.sub_le _ 1)

theorem prefix_short : A.length ≤ W.length-1 := by
  have := h.parts.prefix_shorter
  omega

theorem chain_domain (hc : D.Chain A C N t) : D.Domain A t := by
  rcases hc.one_le.eq_or_lt with he | ht
  · rw [← he]; exact h.parts.domain
  · exact (hc.landing ht).2.domain

theorem chain_start (hc : D.Chain A C N t) : D.g A t < t := by
  rcases hc.one_le.eq_or_lt with he | ht
  · rw [← he]; exact h.parts.start_lt
  · exact (hc.landing ht).2.lt

theorem chain_positive (hc : D.Chain A C N t) : 0 < D.chainTau A N t :=
  div_pos (sub_pos.mpr (h.chain_start hc))
    (mul_pos (mul_pos hc.cycle.pos (abs_pos.mpr hc.cycle.P_ne))
      ((h.chain_domain hc).orientation_pos.mpr h.increasing))

theorem chain_bound (hc : D.Chain A C N t) : D.CycleBound N t :=
  h.shorter _ _ (hc.length.trans h.toPeriodData.shorter_period) hc.cycle.toCycle hc.cycle.negative

/-- Normalize the last minimum. For a chain of length zero we need
the original cycle as the second realization. -/
theorem comparison_at_last (hc : D.Chain A C N t) :
    ∃ v, (D.rescale t hc.cycle.pos).Comparison (W.length-1) N A v ∧
      0 < (D.rescale t hc.cycle.pos).g A v := by
  rcases hc.one_le.eq_or_lt with he | ht
  · subst t
    have hN := hc.first rfl
    subst N
    rw [rescale_one]
    refine ⟨D.g (turns C j) x,h.comp,?_⟩
    rw [h.toPeriodData.prefix_segment.start]
    exact h.toPeriodData.x_pos
  · have ht' := hc.cycle.pos
    let M := D.rescale t ht'
    obtain ⟨hp,hl⟩ := hc.landing ht
    have hd : M.Domain A 1 := (D.rescale_domain _ ht' _ _).mpr (by simpa using hl.domain)
    have hx : 0 < M.g A 1 := by
      rw [← mul_pos_iff_of_pos_left ht',hd.rescale_g,mul_one]
      exact hp
    have hland : M.Landing A (M.g A 1) 1 := by
      refine ⟨hd.toSegment,hl.nonempty,hx.le,?_,?_⟩
      · rw [← mul_lt_mul_iff_right₀ ht',hd.rescale_g,mul_one]
        exact hl.lt
      · rw [D.rescale_high, hd.rescale_g, mul_one]
        exact hl.high
    have hb : M.CycleBound N 1 := by
      rw [hc.cycle.normalize_unit.domain.rescale_bound,mul_one]
      exact h.chain_bound hc
    exact hc.cycle.normalize_unit.comparison_of_landing hb
      (hc.length.trans h.toPeriodData.shorter_period) h.prefix_short hland hx

/-- The same quotient is obtained before and after a change of unit.
The numerator and the speed are both divided by t. -/
theorem chainTau_scale (hc : D.Chain A C N t) :
    Last.tau (D.rescale t hc.cycle.pos) N A = D.chainTau A N t := by
  have ht := hc.cycle.pos
  have hA := (h.chain_domain hc).rescale_div ht
  rw [div_self ht.ne'] at hA
  have hh := hA.rescale_g
  rw [mul_one] at hh
  rw [Last.tau,Last.mass,chainTau,hA.rescale_Pval,hc.cycle.normalize_unit.domain.rescale_Pval,
    mul_one, ← hh]
  rw [show t - t * (D.rescale t ht).g A 1 = t * (1-(D.rescale t ht).g A 1) by ring,
    mul_assoc t, mul_div_mul_left _ _ ht.ne']

theorem zero_at_last (hc : D.Chain A C N t) :
    (D.rescale t hc.cycle.pos).G A 0 < 0 := by
  have ht := hc.cycle.pos
  have hd : (D.rescale t ht).SignedDomain A 0 := by
    rw [rescale_signedDomain,mul_zero]
    exact h.signed_zero
  rw [← mul_lt_mul_iff_right₀ ht,hd.rescale_G,mul_zero,mul_zero]
  exact h.zero_negative

theorem start_at_last (hc : D.Chain A C N t) :
    let M := D.rescale t hc.cycle.pos
    1-M.g A 1 ≤ 1 ∨
    1-M.g A 1 ≤ (if M.α ^ 2 ≤ 9/16 then 0.931 else 1) +
      Last.κ (M.α^2) * Last.mass M N A := by
  dsimp only
  rcases hc.one_le.eq_or_lt with he | ht
  · subst t
    have hN := hc.first rfl
    subst N
    rw [rescale_one]
    exact Or.inr h.start_displacement
  · have hp := hc.cycle.pos
    have hd := (h.chain_domain hc).rescale_div hp
    rw [div_self hp.ne'] at hd
    left
    refine sub_le_self _ (le_of_lt ?_)
    rw [← mul_pos_iff_of_pos_left hp, hd.rescale_g,mul_one]
    exact (hc.landing ht).1

/-- The two words at the last minimum have all the properties needed
for the comparison of meetings in Section 18. -/
theorem last_pair (hc : D.Chain A C N t)
    (htau : D.chainTau A N t ≤ Last.ceiling (D.α^2)) :
    ∃ v, LastPair (D.rescale t hc.cycle.pos) (W.length-1) N A v := by
  let M := D.rescale t hc.cycle.pos
  obtain ⟨v,hv,hpos⟩ := h.comparison_at_last hc
  have hs := h.shorter_sign.rescale t hc.cycle.pos
  have hb := hv.bounds hs
  have hp : 0 < M.Pval A 1 := hv.domain.orientation_pos.mpr h.increasing
  have hm : 0 < Last.mass M N A := mul_pos (abs_pos.mpr hv.cycle.P_ne) hp
  refine ⟨v,hv,hs,hp,h.zero_at_last hc,hpos,hb.1,hv.p_small h.increasing,
    ?_,h.start_at_last hc,?_⟩
  · rwa [h.chainTau_scale hc]
  · obtain ⟨h₁,h₂⟩ := hv.displacement_bounds h.increasing hb.2
    rw [Last.tau,le_div_iff₀ hm,Last.mass,← mul_assoc]
    exact h₂.trans h₁

end BadCycle

end Model

end RealPowers
