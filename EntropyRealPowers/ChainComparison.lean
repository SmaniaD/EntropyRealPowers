import EntropyRealPowers.ChainFixed
import EntropyRealPowers.ChainTransfer
import EntropyRealPowers.SpacePositive
import EntropyRealPowers.LastLandingScale

/-!
# Comparing the last displacement with the first one

At the last splitting R = VN there are two useful choices of the
terminal sign. The opposite sign for R bounds the tangent of the
decreasing inverse. The opposite sign for the landing V controls the
quotient for the whole interval. The fixed-terminal induction connects
the two estimates, with no restriction on the number of meetings.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

open Real

variable {D : Model} {V C R N : Word} {a b c r s t u x y z : ℝ} {m : ℕ}

open RealPowers.Displacement

/-- The opposite preimage under N lies between the minimum and its
partner. On this interval the increasing prefix is still defined,
and its value at the partner lies below the minimum. -/
theorem Pieces.chain_opposite (parts : D.Pieces R V N 1 t)
    (ho : orientation V = 1) (hn : D.Pval N t < 0) :
    D.SignedDomain R (-(t^D.α)) ∧ D.G R (-(t^D.α)) ≤ t := by
  have hN : D.NegativeCycle N t := ⟨parts.cycle,hn⟩
  have hspace := hN.positive_space parts.domain.toSegment ho parts.start_lt
    ⟨le_rfl,hN.lt_partner⟩ parts.high
  have hb := (D.signedDomain_root parts.nonempty hN.partner_pos).mp hspace.1
  have hleft := hspace.2.trans hN.left_lt.le
  rw [D.G_root parts.nonempty] at hleft
  have hy := hN.flip_larger le_rfl hN.lt_partner
  have hy' := hN.flip_lt_partner hN.pos hN.lt_partner
  have hm := parts.domain.interval hb (show D.g (flipLast N) t ∈ uIcc t (D.partner N t) by
    rw [uIcc_of_le hN.lt_partner.le]
    exact ⟨hy.le,hy'.le⟩)
  rw [parts.word,turns_one,D.signedDomain_append V hN.nonempty,
    D.G_append V hN.nonempty,D.G_neg_root hN.nonempty]
  exact ⟨⟨(D.signedDomain_neg_root hN.nonempty hN.pos).mpr
    (hN.domain_pair hN.pos hN.lt_partner.le).2,hm⟩,
    (D.g_strictMono ho hm hb hy').le.trans hleft⟩

/-- The new displacement uses the speed of the preceding inverse
at the new terminal point. -/
theorem Pieces.chain_tau (parts : D.Pieces R V N 1 t) (ho : orientation V = 1) :
    D.chainTau V N t = (t-D.g V t)/(t*|D.Pval R t|) := by
  have hw : R = V ++ N := by simpa using parts.word
  have hd := parts.segment.domain
  rw [hw] at hd
  rw [chainTau,hw,hd.P_append,parts.cycle.start,abs_mul,
    abs_of_pos (parts.domain.orientation_pos.mpr ho),mul_comm (D.Pval V t),mul_assoc]

namespace Chain

/-- The initial quotient controlled by the increase of the common
prefix. The sign at the opposite argument comes from the landing
estimate of Section 17. -/
theorem first_quotient (h : D.Chain V C N t) (hs : D.SignThrough m)
    (hl : V.length ≤ m) (hd : D.Domain V 1) (hp : 0 < D.Pval V 1)
    (hx : D.g V 1 < 1) (hu : 0 < u) (ht : t = exp (2*u)) :
    (t-1)*(1-D.g V 1)/(|D.Pval C 1| *(D.g V t-D.g V 1)) ≤
      D.chainTau V C 1 * (exp u*sinh u/(B D.α u*(A D.α u+D.α^2*B D.α u))) := by
  have hgt : 1 < t := ht.symm ▸ Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*u)
  obtain ⟨hz,hL⟩ := h.landing hgt
  have ho := hd.orientation_pos.mp hp
  have hV : Last.LandingAt D m V t := ⟨hL,hz,ho,⟨N,h.cycle.toCycle⟩,hs,hl⟩
  have hf := hV.unit.opposite
  rw [rescale_domain,mul_one] at hf
  have he : t = 1*exp (2*u) := by rwa [one_mul]
  have hop := (opposite_tangent hd hf hL.nonempty hu he hV.opposite_nonneg).2
  have hlt := D.g_strictMono ho hd hL.domain hgt
  have hlog := two_tangents hd hL.domain hL.nonempty hu he
  rw [one_mul,abs_of_pos hp,abs_of_pos (sub_pos.mpr hlt)] at hlog
  rw [chainTau,one_mul]
  exact hlog.whole_quotient D.α_pos hu (abs_pos.mpr h.initial_cycle.P_ne) hp hx hlt ht hop

/-- At the last splitting use both signs of the final inverse.
After the fixed-terminal comparison the right-hand side involves only
the initial cycle and the two values of the common prefix. -/
theorem last_quotient (prev : D.Chain V C R y) (parts : D.Pieces R V N 1 t)
    (beyond : D.partner R y < t) (hn : D.Pval N t < 0)
    (hd : D.Domain V 1) (hp : 0 < D.Pval V 1) (hx : D.g V 1 < 1)
    (hu : 0 < u) (ht : t = exp (2*u)) :
    0 < A D.α u-D.chainCoeff V C*B D.α u ∧
      D.chainTau V N t ≤
      (t-1)*(1-D.g V 1)/(|D.Pval C 1| *(D.g V t-D.g V 1)) *
        ((A D.α u-D.chainCoeff V C*B D.α u)/A D.α u) := by
  have ho := hd.orientation_pos.mp hp
  have hfix := prev.fixed hd hp hx
  have hs := prev.point_mem.2.trans beyond
  have hgt := prev.one_le.trans_lt (prev.point_mem.1.trans_lt hs)
  have hlt := D.g_strictMono ho hfix.prefixDomain parts.domain hs
  have hz : D.g V t < D.g R 1 :=
    parts.segment.start.symm.trans_lt
      (prev.cycle.g_decreases prev.domain_one parts.segment.domain hgt)
  have hlog := two_tangents prev.domain_one parts.segment.domain prev.cycle.nonempty hu
    (show t = 1*exp (2*u) by rwa [one_mul])
  rw [one_mul,parts.segment.start,abs_sub_comm (D.g V t),
    abs_of_pos (sub_pos.mpr hz)] at hlog
  obtain ⟨hd',hz'⟩ := parts.chain_opposite ho hn
  have hop := opposite_chord prev.domain_one prev.cycle.nonempty prev.inverse_negative
    hu ht hd' hz'
  have hN := mul_pos parts.cycle.pos (abs_pos.mpr parts.segment.domain.P_ne)
  obtain ⟨hpos,hq⟩ := hlog.corrected_turn D.α_pos hu prev.n_pos hN
    hs hlt hz hop hfix.coefficient
  rw [parts.chain_tau ho]
  exact ⟨hpos,hq.trans (mul_le_mul_of_nonneg_right
    (hfix.quotient t hs parts.domain) (div_pos hpos (A_pos _ _)).le)⟩

/-- Lemma 17.3. No new cycle estimates are needed in this calculation.
The sign hypothesis at the positive landing suffices. -/
theorem comparison (h : D.Chain V C N t) (hs : D.SignThrough m)
    (_hc : D.CyclesThrough m) (_hl : C.length ≤ m) (hl' : V.length ≤ m)
    (hd : D.Domain V 1) (hp : 0 < D.Pval V 1) (hx : D.g V 1 < 1)
    (hu : 0 < u) (ht : t = exp (2*u)) :
    0 < A D.α u-D.chainCoeff V C*B D.α u ∧
      D.chainTau V N t / D.chainTau V C 1 ≤
        exp u*sinh u/(B D.α u*(A D.α u+D.α^2*B D.α u)) *
          ((A D.α u-D.chainCoeff V C*B D.α u)/A D.α u) := by
  have hgt : 1 < t := ht.symm ▸ Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*u)
  have hq := h.first_quotient hs hl' hd hp hx hu ht
  have ht₀ : 0 < D.chainTau V C 1 :=
    div_pos (sub_pos.mpr hx) (mul_pos (mul_pos zero_lt_one (abs_pos.mpr h.initial_cycle.P_ne)) hp)
  cases h with
  | initial _ => exact (lt_irrefl _ hgt).elim
  | next prev _ parts beyond _ hn =>
    obtain ⟨hpos,hlast⟩ := prev.last_quotient parts beyond hn hd hp hx hu ht
    refine ⟨hpos,?_⟩
    rw [div_le_iff₀' ht₀,← mul_assoc]
    exact hlast.trans (mul_le_mul_of_nonneg_right hq (div_pos hpos (A_pos _ _)).le)

end Chain

end Model

end RealPowers
