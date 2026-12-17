import EntropyRealPowers.Cycles
import EntropyRealPowers.Jet

/-!
# Constructing the adjacent periodic minimum

Start at the minimum of a negative cycle. Take successively the
preimage on the other branch of the return. At the same time we
prove that every point between the minimum and the new preimage
has all its intermediate images above the new preimage. This
allows us to repeat the construction at the next step.

Here we retain an arbitrary unit. Thus the minimum `y` plays the role
of one in Section 11, and the point at step i plays the role of uᵢ.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

/-- A cycle whose ordinary inverse reverses orientation. -/
structure NegativeCycle (D : Model) (C : Word) (y : ℝ) : Prop extends D.Cycle C y where
  negative : D.Pval C y < 0

/-- The successive orbit points, as opposed to their signed arguments. -/
def turnPoint (D : Model) (C : Word) (y : ℝ) (i : ℕ) :=
  (D.g (flipLast C))^[i] y

/-- The limit, shown below to be finite and strictly larger than y. -/
def partner (D : Model) (C : Word) (y : ℝ) :=
  sSup (range (D.turnPoint C y))

variable {D : Model} {C : Word} {y t u v x : ℝ} {i : ℕ}

@[simp] theorem turnPoint_zero (D : Model) (C : Word) (y : ℝ) : D.turnPoint C y 0 = y := rfl

theorem turnPoint_succ (D : Model) (C : Word) (y : ℝ) (i : ℕ) :
    D.turnPoint C y (i+1) = D.g (flipLast C) (D.turnPoint C y i) :=
  iterate_succ_apply' _ _ _

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

theorem oriented : orientation C = -1 := h.domain.orientation_neg.mp h.negative

theorem flipped : orientation (flipLast C) = 1 := by
  rw [orientation_flipLast h.nonempty, h.oriented, neg_neg]

theorem G_decreases : StrictAntiOn (D.G C) {x | D.SignedDomain C x} :=
  D.G_strictAnti h.oriented

theorem g_decreases : StrictAntiOn (D.g C) {x | D.Domain C x} :=
  D.g_strictAnti h.oriented

theorem flip_increases : StrictMonoOn (D.g (flipLast C)) {x | D.Domain (flipLast C) x} :=
  D.g_strictMono h.flipped

theorem fixed : D.G C (y^D.α) = y := (D.G_root h.nonempty y).trans h.start

theorem signed : D.SignedDomain C (y^D.α) := h.domain.signed h.nonempty

/-- At each stage the intermediate points over the old interval
prevent the continued branch from meeting the old endpoint. -/
theorem extend (ht : y ≤ t) (hh : ∀ x ∈ Icc y t, D.High x C.length t)
    (hu : |u| ≤ t^D.α) :
    D.SignedDomain C u ∧ D.High (D.G C u) C.length t := by
  have ht' := h.pos.trans_le ht
  have h₀ : D.High (D.G C (y^D.α)) C.length t := by
    rw [h.fixed]
    exact hh _ (left_mem_Icc.mpr ht)
  apply signed_continue h.signed h₀ ht'
  intro v hv j hj hjc
  have hy := Real.rpow_pos_of_pos h.pos D.α
  have hyt := Real.rpow_le_rpow h.pos.le ht D.α_pos.le
  have hv' : |v| ≤ t^D.α := abs_le.mpr (uIcc_subset_Icc
    (show y^D.α ∈ Icc (-(t^D.α)) (t^D.α) from
      ⟨(neg_nonpos.mpr (hy.le.trans hyt)).trans hy.le, hyt⟩) (abs_le.mp hu) hv)
  have hp := Real.rpow_le_rpow (abs_nonneg _) hv' (order_pos D.order).le
  rw [root_pow D.order ht'.le] at hp
  exact (hp.trans_lt (hh _ (right_mem_Icc.mpr ht) _ hj hjc)).ne'

/-- The other preimage is strictly larger than the minimum. -/
theorem flip_gt (ht : 0 < t) (hd : D.Domain (flipLast C) t) :
    y < D.g (flipLast C) t := by
  rw [← D.G_neg_root h.nonempty]
  apply lt_of_eq_of_lt h.fixed.symm
  apply h.G_decreases ((D.signedDomain_neg_root h.nonempty ht).mpr hd) h.signed
  linarith [Real.rpow_pos_of_pos ht D.α, Real.rpow_pos_of_pos h.pos D.α]

/-- Every point of the enlarged interval has its final image at most
t, and all its intermediate images strictly above t. -/
theorem enlarge (ht : y ≤ t) (hh : ∀ x ∈ Icc y t, D.High x C.length t)
    (hx : x ∈ Icc y (D.g (flipLast C) t)) :
    D.High x C.length t ∧ D.f^[C.length] x ≤ t := by
  have ht' := h.pos.trans_le ht
  have hyt := Real.rpow_le_rpow h.pos.le ht D.α_pos.le
  have hl : -(t^D.α) ≤ y^D.α := by
    linarith [Real.rpow_pos_of_pos h.pos D.α]
  have hx' : x ∈ Icc (D.G C (y^D.α)) (D.G C (-(t^D.α))) := by
    rw [h.fixed, D.G_neg_root h.nonempty]
    exact hx
  obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc' hl (D.G_continuous C).continuousOn hx'
  have hu' := abs_le.mpr ⟨hu.1,hu.2.trans hyt⟩
  have hs := h.extend ht hh hu'
  refine ⟨hs.2, ?_⟩
  rw [hs.1.iterate]
  have hp := Real.rpow_le_rpow (abs_nonneg _) hu' (order_pos D.order).le
  rwa [root_pow D.order ht'.le] at hp

/-- To improve the old bound, suppose an intermediate image belongs
to the enlarged interval. The remaining number of steps is less than
one period, so the previous lemma would put the terminal point above
t as well as at or below t. -/
theorem stages (i : ℕ) : y ≤ D.turnPoint C y i ∧
    ∀ x ∈ Icc y (D.turnPoint C y i), D.High x C.length (D.turnPoint C y i) := by
  induction i with
  | zero =>
    rw [turnPoint_zero]
    refine ⟨le_rfl, fun x hx ↦ ?_⟩
    rw [le_antisymm hx.2 hx.1]
    exact h.high
  | succ i ih =>
    obtain ⟨ht,hh⟩ := ih
    rw [turnPoint_succ]
    have ht' := h.pos.trans_le ht
    have hs := h.extend ht hh (u := -((D.turnPoint C y i)^D.α))
      (by rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos ht' _)])
    have hd := (D.signedDomain_neg_root h.nonempty ht').mp hs.1
    refine ⟨(h.flip_gt ht' hd).le, ?_⟩
    intro x hx j hj hjc
    have hx' := h.enlarge ht hh hx
    by_contra! hm
    have hv := h.enlarge ht hh (show D.f^[j] x ∈ Icc y (D.g (flipLast C)
      (D.turnPoint C y i)) from ⟨ht.trans (hx'.1 j hj hjc).le, hm⟩)
    have he := image_of_intermediate (y := D.f^[C.length] x) rfl hjc.le
      (show D.f^[j] x = D.f^[j] x from rfl)
    have he' := hv.1 (C.length-j) (by omega) (by omega)
    rw [he] at he'
    exact (not_le.mpr he') hx'.2

theorem turnPoint_pos (i : ℕ) : 0 < D.turnPoint C y i := h.pos.trans_le (h.stages i).1

theorem stage_signed (hu : |u| ≤ (D.turnPoint C y i)^D.α) :
    D.SignedDomain C u ∧ D.High (D.G C u) C.length (D.turnPoint C y i) :=
  h.extend (h.stages i).1 (h.stages i).2 hu

theorem stage_flip (i : ℕ) : D.Domain (flipLast C) (D.turnPoint C y i) := by
  rw [← D.signedDomain_neg_root h.nonempty (h.turnPoint_pos i)]
  exact (h.stage_signed (i := i) (by rw [abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos (h.turnPoint_pos i) _)])).1

theorem stage_return (i : ℕ) : D.f^[C.length] (D.turnPoint C y (i+1)) = D.turnPoint C y i := by
  rw [turnPoint_succ]
  simpa using (h.stage_flip i).iterate

theorem stages_increase : StrictMono (D.turnPoint C y) := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero =>
    rw [turnPoint_succ, turnPoint_zero]
    exact h.flip_gt h.pos (h.stage_flip 0)
  | succ i ih =>
    simpa only [turnPoint_succ] using h.flip_increases (h.stage_flip i)
      (h.stage_flip (i+1)) ih

/-- Far enough to the right every positive iterate of f increases
the starting point. Every stage returns to a smaller point. -/
theorem stages_bounded : BddAbove (range (D.turnPoint C y)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 D.eventual_growth
  have hbig (x : ℝ) (hx : R ≤ x) (n : ℕ) : x ≤ D.f^[n] x := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hR _ (hx.trans ih)).le
  refine ⟨R, ?_⟩
  rintro _ ⟨i,rfl⟩
  have hlt := h.stages_increase (Nat.lt_succ_self i)
  by_contra! hl
  have hm := hbig _ (hl.trans hlt).le C.length
  rw [h.stage_return] at hm
  exact hlt.not_ge hm

/-- The limit is approached strictly from below. -/
theorem stages_tendsto : Tendsto (D.turnPoint C y) atTop (𝓝 (D.partner C y)) :=
  tendsto_atTop_ciSup h.stages_increase.monotone h.stages_bounded

theorem stage_lt (i : ℕ) : D.turnPoint C y i < D.partner C y :=
  (h.stages_increase (Nat.lt_succ_self i)).trans_le
    (le_csSup h.stages_bounded (mem_range_self _))

theorem lt_partner : y < D.partner C y := h.stage_lt 0

theorem partner_pos : 0 < D.partner C y := h.pos.trans h.lt_partner

end NegativeCycle

end Model

end RealPowers
