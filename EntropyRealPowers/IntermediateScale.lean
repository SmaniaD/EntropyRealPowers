import EntropyRealPowers.Meeting
import EntropyRealPowers.Jet

/-!
# How far can we increase the terminal value?

We give a direct proof of the geometric mean estimate in Proposition 6.2.
If the terminal value v lies strictly below every intermediate point,
logarithmic expansion on the suffix gives

`d (v zᵢ(v)) / dv = zᵢ(v) + v Pᵢₘ(v) > 0`.

At the first meeting one of the products is the square of the meeting
point. Hence the geometric mean of the original terminal value and
the smallest intermediate point lies strictly *before* the meeting.
This lets us work at the geometric mean itself.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

/-- At an intermediate time the position on the continued inverse is
the inverse of the remaining suffix. -/
theorem Domain.intermediate (h : D.Domain W y) (hi : i ≤ W.length) :
    D.f^[i] (D.g W y) = D.g (W.drop i) y := by
  have he : D.Segment (W.take i ++ W.drop i) (D.g W y) y := by
    rw [List.take_append_drop]
    exact h.toSegment
  simpa only [List.length_take, Nat.min_eq_left hi] using he.at_cut

theorem Domain.suffix (h : D.Domain W y) (i : ℕ) : D.Domain (W.drop i) y := by
  have he := D.domain_append (W.take i) (W.drop i) y
  rw [List.take_append_drop] at he
  exact (he.mp h).1

theorem Domain.intermediate_derivative (h : D.Domain W y) (hi : i ≤ W.length) :
    HasDerivAt (fun v ↦ D.f^[i] (D.g W v))
      (P D.f (D.f^[i] (D.g W y)) (W.length-i)) y := by
  rw [h.intermediate hi, ← List.length_drop]
  exact (h.suffix i).hasDerivAt.congr_of_eventuallyEq
    (h.eventually.mono fun _ hv ↦ hv.intermediate hi)

theorem Clear.product_derivative (h : D.Clear W y) (hi : 0 < i) (hiw : i < W.length) :
    0 < deriv (fun v ↦ v * D.f^[i] (D.g W v)) y := by
  have hd := (hasDerivAt_id' y).fun_mul (h.domain.intermediate_derivative hiw.le)
  have he : D.f^[W.length-i] (D.f^[i] (D.g W y)) = y := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hiw.le, h.domain.iterate]
  have hx := h.high i hi hiw
  have hb : |Py D.f (D.f^[i] (D.g W y)) (W.length-i)| < D.f^[i] (D.g W y) := by
    apply D.log_expanding (by omega)
    · rw [he]; exact h.pos
    · rw [he]; exact hx.le
    · rw [he]
      exact h.high.right (by omega)
  rw [Py, he, mul_comm] at hb
  rw [hd.deriv, one_mul]
  linarith only [(abs_lt.mp hb).1]

theorem product_strictMono (h : ∀ v ∈ Ico y t, D.Clear W v) (hi : 0 < i)
    (hiw : i < W.length) :
    StrictMonoOn (fun v ↦ v * D.f^[i] (D.g W v)) (Icc y t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_id.mul ((D.continuous.iterate i).comp (D.g_continuous W))).continuousOn
  intro v hv
  rw [interior_Icc] at hv
  exact (h v ⟨hv.1.le,hv.2⟩).product_derivative hi hiw

/-- No intermediate point can meet the starting point before it meets
the endpoint. A repetition at time i would place the terminal value at
the intermediate time `|W|-i`. -/
theorem Clear.ne_start (h : D.Clear W y) (hi : 0 < i) (hiw : i < W.length) :
    D.f^[i] (D.g W y) ≠ D.g W y := by
  intro he
  exact (h.high (W.length-i) (by omega) (by omega)).ne'
    (image_of_intermediate h.domain.iterate hiw.le he)

/-- This version of the diagonal estimate permits a starting point
above the original terminal value. We need the comparison only at t.
If it fails, an intermediate point crosses the starting point earlier. -/
theorem diagonal_at_meeting (hlt : y < t) (h : ∀ v ∈ Ico y t, D.Clear W v)
    (hx : D.High (D.g W y) W.length (D.g W y))
    (hi : 0 < i) (hiw : i < W.length) (he : D.f^[i] (D.g W t) = t) :
    D.g W t ≤ t := by
  by_contra! hgt
  have hf := (D.continuous.iterate i).comp (D.g_continuous W)
  obtain ⟨v,hv,heq⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    (D.g_continuous W).continuousOn hf.continuousOn (hx _ hi hiw).le (he.le.trans hgt.le)
  have hv' : v < t := hv.2.lt_of_ne fun e ↦ by
    subst v
    exact hgt.ne (he.symm.trans heq.symm)
  exact (h v ⟨hv.1,hv'⟩).ne_start hi hiw heq.symm

/-- Transfer the lower bound using monotonicity of the half
nonlinearity of the signed branch. -/
theorem Domain.transfer (hy : D.Domain W y) (hv : D.Domain W v) (hw : W ≠ [])
    (hle : y ≤ v) :
    1 - (y/v)^D.α + (y/v)^D.α * D.Hval W v ≤ D.Hval W y := by
  have hy₀ := hy.pos hw
  have hv₀ := hv.pos hw
  have hk := (hy.signed hw).halfN_mono (hv.signed hw)
    (Real.rpow_le_rpow hy₀.le hle D.α_pos.le)
  have hp := Real.rpow_pos_of_pos hv₀ D.α
  have hm := mul_le_mul_of_nonneg_left hk
    (mul_pos D.γ_pos (Real.rpow_pos_of_pos hy₀ D.α)).le
  rw [hy.H_jet hw, hv.H_jet hw, Real.div_rpow hy₀.le hv₀.le]
  calc
    _ = 1 - D.γ * y^D.α * halfN (D.G W) (v^D.α) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hm _

/-- If the inverse starts above v, a fixed point between v and t
ends a segment of whole turns. Otherwise we use the original segment
or a fixed point to its left as a witness. -/
theorem positive_before_meeting (hs : D.SignThrough W.length) (hw : W ≠ [])
    (hbefore : ∀ z ∈ Ico y t, D.Clear W z)
    (ht : D.Domain W t) (htm : ∀ i, 0 < i → i < W.length → t ≤ D.f^[i] (D.g W t))
    (htt : D.g W t ≤ t) (hx : 0 ≤ D.g W y) (hv : v ∈ Ico y t)
    (hh : ∀ u ∈ Icc y v, D.High (D.g W u) W.length v) :
    0 < D.Hval W v := by
  have h := hbefore v hv
  have hy := hbefore y (left_mem_Ico.mpr (hv.1.trans_lt hv.2))
  rcases le_or_gt (D.g W v) v with hl | hg
  · apply hs W v hw le_rfl h.domain h.pos hl h.high
    rcases le_or_gt (D.g W y) v with hle | hgt
    · exact ⟨_,hx,hle,hy.domain.iterate.le.trans hv.1,hh _ (left_mem_Icc.mpr hv.1),
        hy.domain.toSegment.signs⟩
    obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value₂
      (left_mem_Icc.mpr hv.1) (right_mem_Icc.mpr hv.1) continuous_id.continuousOn
      (D.g_continuous W).continuousOn (hv.1.trans hgt.le) hl
    have hd := (hbefore r ⟨hr.1,hr.2.trans_lt hv.2⟩).domain
    change r = D.g W r at he
    exact ⟨_,(hd.pos hw).le.trans he.le,he.ge.trans hr.2,hd.iterate.le.trans hr.2,hh _ hr,
      hd.toSegment.signs⟩
  · obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value₂
      (left_mem_Icc.mpr hv.2.le) (right_mem_Icc.mpr hv.2.le) continuous_id.continuousOn
      (D.g_continuous W).continuousOn hg.le htt
    change r = D.g W r at he
    have hd := h.domain.interval ht (t := r) (by rwa [uIcc_of_le hv.2.le])
    have hm : ∀ i, 0 < i → i < W.length → r ≤ D.f^[i] r := by
      intro i hi hiw
      rw [show D.f^[i] r = D.f^[i] (D.g W r) from congrArg (D.f^[i]) he]
      rcases hr.2.eq_or_lt with hr' | hr'
      · subst r; exact htm _ hi hiw
      · exact ((hbefore r ⟨hv.1.trans hr.1, hr'⟩).high _ hi hiw).le
    have hpos := Segment.H_pos_of_minimum (D := D) ⟨hd,he.symm⟩ hw hm hs le_rfl
    rw [hd.H_eq hw] at hpos
    have hk := pos_of_mul_pos_right hpos (hd.pos hw).le
    have hvr := hr.1.lt_of_ne (by intro eq; subst r; exact hg.ne he)
    rw [h.domain.H_eq hw]
    exact mul_pos h.pos (hk.trans (h.domain.Kval_strictAnti hd hw hvr))

/-- The geometric mean lies strictly before the first meeting. For
every earlier argument, all intermediate values exceed that same mean. -/
theorem geometric_mean_before {b : ℝ} (hy : 0 < y) (hyb : y < b)
    (hmin : ∀ i, 0 < i → i < W.length → b ≤ D.f^[i] (D.g W y))
    (hyt : y < t) (hbefore : ∀ u ∈ Ico y t, D.Clear W u)
    (hit : ∃ i, 0 < i ∧ i < W.length ∧ D.f^[i] (D.g W t) = t) :
    √(y*b) ∈ Ioo y t ∧
    ∀ u ∈ Icc y (√(y*b)), D.High (D.g W u) W.length (√(y*b)) := by
  let v := √(y*b)
  have hb := hy.trans hyb
  have hv2 : v^2 = y*b := Real.sq_sqrt (mul_pos hy hb).le
  have hv : y < v := (Real.lt_sqrt hy.le).mpr (by rw [sq]; exact mul_lt_mul_of_pos_left hyb hy)
  have hvb : v < b := (Real.sqrt_lt' hb).mpr (by rw [sq]; exact mul_lt_mul_of_pos_right hyb hb)
  have hprod : ∀ i, 0 < i → i < W.length → ∀ u ∈ Ioc y t,
      v^2 < u * D.f^[i] (D.g W u) := by
    intro i hi hiw u hu
    have hlt := product_strictMono hbefore hi hiw
      (left_mem_Icc.mpr hyt.le) (Ioc_subset_Icc_self hu) hu.1
    rw [hv2]
    exact (mul_le_mul_of_nonneg_left (hmin i hi hiw) hy.le).trans_lt hlt
  obtain ⟨i,hi,hiw,he⟩ := hit
  have hvt : v < t := by
    have he' := hprod i hi hiw t (right_mem_Ioc.mpr hyt)
    rw [he, ← sq, hv2] at he'
    exact (Real.sqrt_lt' (hy.trans hyt)).mpr he'
  refine ⟨⟨hv,hvt⟩,?_⟩
  intro u hu j hj hjw
  rcases hu.1.eq_or_lt with he | hlt
  · subst u
    exact hvb.trans_le (hmin j hj hjw)
  have hle := mul_le_mul_of_nonneg_right hu.2 (hy.trans hv).le
  apply (mul_lt_mul_iff_right₀ (hy.trans hlt)).mp
  rw [← sq] at hle
  exact hle.trans_lt (hprod j hj hjw u ⟨hlt,hu.2.trans hvt.le⟩)

/-- Proposition 6.2 in arbitrary units at a positive terminal value.
The lower bound b need not be attained. -/
theorem smallest_intermediate_pos {b : ℝ} (hs : D.SignThrough W.length)
    (hw : 2 ≤ W.length) (hd : D.Domain W y) (hx : 0 ≤ D.g W y)
    (hh : D.High (D.g W y) W.length (D.g W y)) (hyb : y < b)
    (hmin : ∀ i, 0 < i → i < W.length → b ≤ D.f^[i] (D.g W y)) :
    1 - (y/b) ^ (D.α/2) ≤ D.Hval W y := by
  have hne : W ≠ [] := (word_ne_iff _).mpr (by omega)
  have hy := hd.pos hne
  have hb := hy.trans hyb
  have h : D.Clear W y := ⟨hd,hy,fun i hi hiw ↦ hyb.trans_le (hmin i hi hiw)⟩
  obtain ⟨t,hyt,hbefore,ht,htm,hit⟩ := end_of_clear hw h
  obtain ⟨hv,hhi⟩ := geometric_mean_before hy hyb hmin hyt hbefore hit
  obtain ⟨i,hi,hiw,he⟩ := hit
  have htt := diagonal_at_meeting hyt hbefore hh hi hiw he
  have hv' : √(y*b) ∈ Ico y t := ⟨hv.1.le,hv.2⟩
  have hp := positive_before_meeting hs hne hbefore ht htm htt hx hv' hhi
  have hle := hd.transfer (hbefore _ hv').domain hne hv.1.le
  have hpos := hy.trans hv.1
  have heq : √(y/b) = y / √(y*b) := by
    rw [Real.sqrt_eq_iff_eq_sq (div_nonneg hy.le hb.le) (div_nonneg hy.le hpos.le),
      div_pow, Real.sq_sqrt (mul_pos hy hb).le]
    field_simp
  rw [Real.rpow_div_two_eq_sqrt _ (div_nonneg hy.le hb.le), heq]
  exact (le_add_of_nonneg_right (mul_pos
    (Real.rpow_pos_of_pos (div_pos hy hpos) D.α) hp).le).trans hle

end Model

end RealPowers
