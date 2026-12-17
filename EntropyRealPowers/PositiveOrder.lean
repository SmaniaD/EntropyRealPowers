import EntropyRealPowers.PeriodSplit

/-!
# Order of the preimages for a positive suffix

The meeting is at one. As the signed argument of the prefix varies
between minus one and one, none of its intermediate points can cross
one. If changing the last sign put the preimage above the middle point
of the original cycle, the same prefix would start at that middle
point and end below one. Its orientation would then be positive, a
contradiction.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

namespace PeriodData

variable {D : Model} {W A C : Word} {x u : ℝ} {j : ℕ}
variable (h : D.PeriodData W A C j x)
include h

/-- Realize the prefix at any signed argument strictly between the
two endpoints. Every intermediate point stays above one, since any
crossing of one would make a forward image of one smaller than one. -/
theorem prefix_signed_inside (hp : 0 < D.Pval C 1 ^ j) (hu : |u| < 1) :
    D.SignedDomain A u ∧ D.High (D.G A u) A.length 1 := by
  let v := D.g (turns C j) x
  have hv : 0 < v := h.mid_pos
  have hV : |v ^ D.α| < 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hv _)]
    exact Real.rpow_lt_one hv.le (h.mid_lt_one hp) D.α_pos
  have hG : D.G A (v ^ D.α) = x := by rw [D.G_root h.parts.nonempty, h.prefix_segment.start]
  apply signed_continue_on (isPreconnected_Ioo (a := (-1:ℝ)) (b := 1))
    (abs_lt.mp hV) (h.prefix_segment.domain.signed h.parts.nonempty) _ one_pos _ (abs_lt.mp hu)
  · rw [hG]; exact h.prefix_high
  · intro z hz n _ _
    have hlt := Real.rpow_lt_one (abs_nonneg z) (abs_lt.mpr hz) (order_pos D.order)
    exact (hlt.trans_le (h.parts.cycle.minimum n)).ne'

/-- The endpoint itself belongs to the domain because the intermediate
points stay at least one in the limit. -/
theorem prefix_signed_minus_one (hp : 0 < D.Pval C 1 ^ j) : D.SignedDomain A (-1) := by
  have hsub : Ioo (-1 : ℝ) 1 ⊆
      {u | D.SignedDomain A u ∧ D.High (D.G A u) A.length 1} :=
    fun _ hu ↦ h.prefix_signed_inside hp (abs_lt.mpr hu)
  have hc := closure_mono hsub
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hc
  exact (signed_domain_closure one_pos (hc (left_mem_Icc.mpr (by norm_num)))).1

theorem prefix_minus_one_le (hp : 0 < D.Pval C 1 ^ j) :
    D.G A (-1) ≤ 1 := by
  let v := D.g (turns C j) x
  have hv : 0 < v := h.mid_pos
  have hV := Real.rpow_lt_one hv.le (h.mid_lt_one hp) D.α_pos
  have hG : D.G A (v ^ D.α) = x := by rw [D.G_root h.parts.nonempty, h.prefix_segment.start]
  by_contra! hlt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc'
    ((show (-1:ℝ) < 0 by norm_num).trans (Real.rpow_pos_of_pos hv D.α)).le
    (D.G_continuous A).continuousOn
    (show (1:ℝ) ∈ Icc (D.G A (v ^ D.α)) (D.G A (-1)) from
      ⟨hG.trans_le h.x_lt.le, hlt.le⟩)
  have h₁ := hu.1.lt_of_ne (by rintro rfl; exact hlt.ne' he)
  have hu' : |u| < 1 := abs_lt.mpr ⟨h₁, hu.2.trans_lt hV⟩
  have hi := (h.prefix_signed_inside hp hu').1.iterate
  rw [he] at hi
  exact (Real.rpow_lt_one (abs_nonneg u) hu' (order_pos D.order)).not_ge
    ((h.parts.cycle.minimum _).trans_eq hi)

/-- Suppose the prefix can also start at the middle point and end
somewhere below one. It will then be a prefix of the suffix. The
remaining inverse takes the original minimum to a point below one
and takes one to a point at least one. Hence it is increasing. -/
theorem prefix_of_suffix_positive (hp : 0 < D.Pval C 1 ^ j) {z : ℝ}
    (hz : z < 1) (ha : D.Segment A (D.g (turns C j) x) z)
    (hh : D.High (D.g (turns C j) x) A.length 1) :
    orientation A = 1 := by
  let E := turns C j
  have he : E ≠ [] := h.parts.tail_nonempty
  have hle : A.length ≤ E.length := by
    by_contra! hlt
    exact (hh _ ((word_ne_iff _).mp he) hlt).not_ge (h.suffix_segment.iterate.trans_le h.x_lt.le)
  have hpre : E.take A.length = A := by
    have hr : D.read (D.g E x) E.length = E := h.suffix_segment.read_eq
    exact (congrArg (fun W : Word ↦ W.take A.length) hr).symm.trans
      ((D.read_take _ hle).trans ha.read_eq)
  let U := E.drop A.length
  have hword : A ++ U = E := by
    simpa only [hpre] using List.take_append_drop A.length E
  have h₁ : D.Segment (A ++ U) (D.g E x) x := hword.symm ▸ h.suffix_segment
  have h₂ : D.Segment (A ++ U) 1 1 := hword.symm ▸ h.parts.cycle.turns_segment j
  have hlow : D.g U x < 1 := h₁.at_cut.symm.trans_lt (ha.iterate.trans_lt hz)
  have hhigh : 1 ≤ D.g U 1 := (h.parts.cycle.minimum _).trans_eq h₂.at_cut
  have hu : orientation U = 1 := by
    rcases orientation_cases U with hpos | hneg
    · exact hpos
    exact ((D.g_strictAnti hneg h₁.split.2.domain h₂.split.2.domain h.x_lt).not_ge
      (hlow.le.trans hhigh)).elim
  have hE : orientation E = 1 := h.suffix_segment.domain.orientation_pos.mp (h.suffix_pos hp)
  rw [← hword, orientation_append, hu, mul_one] at hE
  exact hE

/-- Lemma 14.2 at the second negative argument. A preimage above the
middle point would realize the prefix again starting at this point.
The minimum of the cycle forces that realization to have the original
last sign. -/
theorem prefix_minus_root_le (hp : 0 < D.Pval C 1 ^ j) :
    D.G A (-(x ^ D.α)) ≤ D.g (turns C j) x := by
  let v := D.g (turns C j) x
  have hv : 0 < v := h.mid_pos
  have hV := Real.rpow_lt_one hv.le (h.mid_lt_one hp) D.α_pos
  have hG : D.G A (v ^ D.α) = x := by rw [D.G_root h.parts.nonempty, h.prefix_segment.start]
  by_contra! hlt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc'
    ((neg_neg_of_pos h.root_pos).trans (Real.rpow_pos_of_pos hv D.α)).le
    (D.G_continuous A).continuousOn
    (show v ∈ Icc (D.G A (v ^ D.α)) (D.G A (-(x ^ D.α))) from
      ⟨hG.trans_le h.mid_gt.le, hlt.le⟩)
  have h₁ : -(x ^ D.α) < u := hu.1.lt_of_ne (by rintro rfl; exact hlt.ne' he)
  have hu' : |u| < 1 := abs_lt.mpr ⟨(neg_lt_neg h.root_lt).trans h₁, hu.2.trans_lt hV⟩
  obtain ⟨hd, hhigh⟩ := h.prefix_signed_inside hp hu'
  rw [he] at hhigh
  have hi := hd.iterate
  rw [he] at hi
  have hmin : x ≤ |u| ^ D.ℓ := by
    rw [← hi, show v = D.g (turns C j) x from rfl, ← h.as_append.at_cut, ← iterate_add_apply]
    exact h.cycle.minimum _
  have hu₀ : 0 < u := by
    by_contra! hneg
    have hlt' : |u| < x ^ D.α := by rw [abs_of_nonpos hneg]; linarith only [h₁]
    have hpow := Real.rpow_lt_rpow (abs_nonneg u) hlt' (order_pos D.order)
    rw [root_pow D.order h.x_pos.le] at hpow
    exact hpow.not_ge hmin
  have hr : (|u| ^ D.ℓ) ^ D.α = u :=
    (pow_root D.order (abs_nonneg u)).trans (abs_of_pos hu₀)
  have ha : D.Segment A v (|u| ^ D.ℓ) := by
    refine ⟨(D.signedDomain_root h.parts.nonempty (h.x_pos.trans_le hmin)).mp ?_, ?_⟩
    · rwa [hr]
    · rw [← D.G_root h.parts.nonempty, hr, he]
  have hor := h.prefix_of_suffix_positive hp (Real.rpow_lt_one (abs_nonneg _) hu'
    (order_pos D.order)) ha hhigh
  have hneg := h.parts.domain.orientation_neg.mp (h.prefix_neg hp)
  linarith only [hor, hneg]

end PeriodData

end Model

end RealPowers
