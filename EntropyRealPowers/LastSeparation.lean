import EntropyRealPowers.LastTurns

/-!
# Separation of two minima

For the shortest positive return, repulsion keeps the increasing
inverse above the diagonal on the left of the fixed point. An
intermediate signed argument would take a smaller periodic minimum
strictly below itself. This explains why the opposite preimage of
that minimum stays on its right. Additional turns preserve this order.

At zero we use continuity of the signed inverse, without asserting
regularity of the ordinary inverse there.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Function Filter Topology

variable {D : Model} {C E : Word} {j : ℕ} {β y u : ℝ}

namespace PositiveReturn

variable (r : PositiveReturn D E)
include r

theorem one : D.G E 1 = 1 := (D.G_one r.nonempty).trans r.fixed.start

theorem domain (hy : 0 < y) (hy' : y ≤ 1) : D.Domain E y := by
  rw [← D.signedDomain_root r.nonempty hy]
  apply r.signed
  rw [abs_of_pos (rpow_pos_of_pos hy _)]
  exact rpow_le_one hy.le hy' D.α_pos.le

theorem signed_lt_one (hu : |u| < 1) : D.G E u < 1 :=
  (D.G_strictMono r.orient (r.signed u hu.le) (r.signed 1 (by norm_num))
    (abs_lt.mp hu).2).trans_eq r.one

/-- A second fixed point would force an additional intersection
at which the derivative is at least one. -/
theorem above (hc : ∀ i, 1 ≤ D.f^[i] 1) (hy : 0 < y) (hy' : y < 1) : y < D.g E y := by
  by_contra! he
  apply r.fixed.start.not_lt
  apply below_diagonal r.nonempty hy' he
  intro v hv
  have hp := hy.trans_le hv.1
  refine ⟨r.domain hp hv.2,?_⟩
  rcases hv.2.eq_or_lt with hv'|hv'
  · rw [hv',r.fixed.start]
    exact fun i _ _ => hc i
  have hle := r.high (v ^ D.α) (by
    rw [abs_of_pos (rpow_pos_of_pos hp _)]
    exact rpow_lt_one hp.le hv' D.α_pos)
  rw [D.G_root r.nonempty] at hle
  exact fun i hi hi' => hv'.le.trans (hle i hi hi').le

theorem at_zero (hc : ∀ i, 1 ≤ D.f^[i] 1) : 0 ≤ D.G E 0 := by
  have hl : Tendsto (D.g E) (𝓝[>] 0) (𝓝 (D.G E 0)) := by
    have he := D.G_root r.nonempty 0
    rw [zero_rpow D.α_pos.ne'] at he
    rw [he]
    exact (D.g_continuous E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
  exact (hy.1.trans (r.above hc hy.1 hy.2)).le

/-- The minimum condition alone suffices at the smaller orbit. -/
theorem opposite (hc : ∀ i, 1 ≤ D.f^[i] 1) (hb : 0 ≤ β) (hb' : β < 1)
    (hm : ∀ i, β ≤ D.f^[i] β) : β ≤ D.G E (-(β ^ D.α)) := by
  rcases hb.eq_or_lt with he|hp
  · rw [← he, zero_rpow D.α_pos.ne',neg_zero]
    exact r.at_zero hc
  have hr := rpow_pos_of_pos hp D.α
  have hr' := rpow_lt_one hb hb' D.α_pos
  by_contra! hlt
  have hg : β < D.G E (β ^ D.α) := by rw [D.G_root r.nonempty]; exact r.above hc hp hb'
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo (neg_le_self hr.le)
    (D.G_continuous E).continuousOn (show β ∈ Ioo _ _ from ⟨hlt,hg⟩)
  have hu' := abs_lt.mpr hu
  have hh := (r.signed u (hu'.trans hr').le).iterate
  have hv := Real.rpow_lt_rpow (abs_nonneg u) hu' (order_pos D.order)
  rw [root_pow D.order hb] at hv
  rw [he] at hh
  exact (hm _).not_gt (hh.trans_lt hv)

theorem self_map (hc : ∀ i, 1 ≤ D.f^[i] 1) (hy : 0 ≤ y) (hy' : y < 1) :
    y ≤ D.g E y ∧ D.g E y < 1 := by
  rcases hy.eq_or_lt with he|hp
  · rw [← he,← D.G_root r.nonempty,zero_rpow D.α_pos.ne']
    exact ⟨r.at_zero hc,r.signed_lt_one (by norm_num)⟩
  exact ⟨(r.above hc hp hy').le,
    (D.g_strictMono r.orient (r.domain hp hy'.le) r.fixed.domain hy').trans_eq r.fixed.start⟩

/-- Once the shortest inverse gives a point in the interval, all
additional turns stay in the same interval. -/
theorem extra (hc : ∀ i, 1 ≤ D.f^[i] 1) (hj : 0 < j)
    (hu : |u| < 1) (hy : 0 ≤ D.G E u) :
    D.G E u ≤ D.G (turns E j) u ∧ D.G (turns E j) u < 1 ∧
    (0 < D.G E u → D.SignedDomain (turns E j) u) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [turns_one]
    exact ⟨le_rfl,r.signed_lt_one hu,fun _ => r.signed u hu.le⟩
  | succ n hn ih =>
    have hne := turns_ne_nil r.nonempty hn
    rw [turns_succ,D.G_append E hne,D.signedDomain_append E hne]
    obtain ⟨hle,hlt⟩ := r.self_map hc (hy.trans ih.1) ih.2.1
    exact ⟨ih.1.trans hle,hlt,fun hp => ⟨ih.2.2 hp,r.domain (hp.trans_le ih.1) ih.2.1.le⟩⟩

end PositiveReturn

theorem doubled_turns (W : Word) (j : ℕ) :
    turns W (j + j) = turns (W ++ W) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + (j + 1) = 2 + (j + j) by omega,turns_add,ih,
      turns_succ (W ++ W) j,turns_succ W 1,turns_one]

/-- Find the shortest positive return and the number of times it occurs. -/
theorem group_positive_turns (hc : D.Cycle C 1) (hj : 0 < j)
    (ho : orientation (turns C j) = 1) :
    ∃ E k, PositiveReturn D E ∧ 0 < k ∧ turns C j = turns E k := by
  rcases orientation_cases C with hp|hn
  · exact ⟨C,j,PositiveReturn.single hc hp,hj,rfl⟩
  have he : Even j := by
    rw [orientation_turns,hn] at ho
    rcases Nat.even_or_odd j with he|he
    · exact he
    · rw [he.neg_one_pow] at ho
      norm_num at ho
  obtain ⟨n,hn'⟩ := he
  exact ⟨C ++ C,n,PositiveReturn.double hc hn,by omega,by rw [hn',doubled_turns]⟩

/-- Separation of two minima in the unit of the larger minimum.
For a positive smaller minimum both signed arguments are regular. -/
theorem separation (hc : D.Cycle C 1) (hj : 0 < j)
    (ho : orientation (turns C j) = 1) (hb : 0 ≤ β) (hb' : β < 1)
    (hm : ∀ i, β ≤ D.f^[i] β) (hy : 0 < y) (hy' : y < 1) :
    β ≤ D.G (turns C j) (-(β ^ D.α)) ∧
      D.G (turns C j) (-(β ^ D.α)) < D.G (turns C j) (y ^ D.α) ∧
      D.G (turns C j) (y ^ D.α) < 1 ∧
      D.Domain (turns C j) y ∧
      (0 < β → D.SignedDomain (turns C j) (-(β ^ D.α))) := by
  obtain ⟨E,k,r,hk,he⟩ := group_positive_turns hc hj ho
  rw [he] at ho ⊢
  have hr := r.opposite hc.minimum hb hb' hm
  have hd := r.extra hc.minimum hk (u := -(β ^ D.α)) (by
    rw [abs_neg,abs_of_nonneg (rpow_nonneg hb _)]
    exact rpow_lt_one hb hb' D.α_pos) (hb.trans hr)
  have hp : 0 < D.G E (y ^ D.α) := by
    rw [D.G_root r.nonempty]
    exact hy.trans (r.above hc.minimum hy hy')
  have ht := r.extra hc.minimum hk (u := y ^ D.α) (by
    rw [abs_of_pos (rpow_pos_of_pos hy _)]
    exact rpow_lt_one hy.le hy' D.α_pos) hp.le
  have hne := turns_ne_nil r.nonempty hk
  refine ⟨hr.trans hd.1,?_,ht.2.1,(D.signedDomain_root hne hy).mp (ht.2.2 hp),
    fun h => hd.2.2 (h.trans_le hr)⟩
  rcases (hb.trans hr).eq_or_lt with hz|hz
  · have hzero : β = 0 := le_antisymm (hr.trans hz.ge) hb
    have hg : D.G (turns E k) 0 = 0 := by
      rw [hzero,zero_rpow D.α_pos.ne',neg_zero] at hz
      clear ho he hd ht hne
      induction k, hk using Nat.le_induction with
      | base => rw [turns_one,← hz]
      | succ n hn ih =>
        rw [turns_succ,D.G_append E (turns_ne_nil r.nonempty hn),ih,← D.G_root r.nonempty,
          zero_rpow D.α_pos.ne',← hz]
    rw [hzero,zero_rpow D.α_pos.ne',neg_zero,hg]
    exact hp.trans_le ht.1
  exact D.G_strictMono ho (hd.2.2 hz) (ht.2.2 hp)
    ((neg_nonpos.mpr (rpow_nonneg hb _)).trans_lt (rpow_pos_of_pos hy _))

/-- Express the separation at the terminal point one, in the unit
used before arriving at the larger minimum `t`. -/
theorem separation_at {t : ℝ} {N : Word} (hc : D.Cycle C t) (hj : 0 < j)
    (ho : orientation (turns C j) = 1) (hβ : D.Cycle N β)
    (hb : 1 < β) (hbt : β < t) :
    D.SignedDomain (turns C j) (-(β ^ D.α)) ∧ D.Domain (turns C j) 1 ∧
    β ≤ D.G (turns C j) (-(β ^ D.α)) ∧
      D.G (turns C j) (-(β ^ D.α)) < D.g (turns C j) 1 ∧
      D.g (turns C j) 1 < t := by
  have ht := hc.pos
  have hv := hβ.rescale_div ht
  obtain ⟨hle,hlt,hlt',hd,hd'⟩ := separation hc.normalize hj ho hv.pos.le
    ((div_lt_one ht).mpr hbt) hv.minimum (div_pos one_pos ht)
    ((div_lt_one ht).mpr (hb.trans hbt))
  have hs := hd' hv.pos
  have hw := turns_ne_nil hc.nonempty hj
  rw [G_root _ hw] at hlt hlt'
  have hu : t ^ D.α * (-((β / t) ^ (D.rescale t ht).α)) = -(β ^ D.α) := by
    rw [show (D.rescale t ht).α = D.α from rfl,Real.div_rpow hβ.pos.le ht.le,mul_neg,
      mul_div_cancel₀ _ (rpow_pos_of_pos ht D.α).ne']
  have h₁ := mul_le_mul_of_nonneg_left hle ht.le
  have h₂ := mul_lt_mul_of_pos_left hlt ht
  have h₃ := mul_lt_mul_of_pos_left hlt' ht
  rw [mul_div_cancel₀ _ ht.ne',hs.rescale_G,hu] at h₁
  rw [hs.rescale_G,hu,hd.rescale_g,mul_div_cancel₀ _ ht.ne'] at h₂
  rw [hd.rescale_g,mul_div_cancel₀ _ ht.ne',mul_one] at h₃
  rw [rescale_domain,mul_div_cancel₀ _ ht.ne'] at hd
  rw [rescale_signedDomain,hu] at hs
  exact ⟨hs,hd,h₁,h₂,h₃⟩

end RealPowers.Last
