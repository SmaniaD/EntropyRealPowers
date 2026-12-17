import EntropyRealPowers.PositiveData
import EntropyRealPowers.PositiveOrder

/-!
# The chord bounds at the two ends of the prefix

We first combine the lower chord bound for a signed inverse with its
first and second derivative formulas. For the positive suffix the chord
ends at one. For the negative prefix it ends at either of the negative
arguments treated in the preceding order lemma. The resulting three
bounds are the inputs to the numerical part of Section 14.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

open Real

variable {D : Model} {W A C : Word} {x y z u r : ℝ} {j : ℕ}

/-- Clear the distance of the endpoint in the formula for the
derivative. This works on either side of the signed coordinate. -/
theorem Domain.scaled_chord (hy : D.Domain W y) (hu : D.SignedDomain W u)
    (hne : u ≠ y^D.α) :
    |D.Pval W y| * y ≤ |D.G W u - D.g W y| *
      ((D.α * y^D.α - (u - y^D.α) * (D.δ/2) * (1-D.Hval W y)) / |u - y^D.α|) := by
  have hw := hu.1
  have hy₀ := hy.pos hw
  have hz := Real.rpow_pos_of_pos hy₀ D.α
  have hα := D.α_pos
  have ht := (hy.signed hw).tangent hu
  have hch := (div_le_iff₀ ht.pos).mp ht.chord_lower
  rw [D.G_root hw] at hch
  have he : D.α * y^D.α - (u - y^D.α) * (D.δ/2) * (1-D.Hval W y) =
      D.α * y^D.α * tangentFactor (D.G W) (y^D.α) u := by
    rw [tangentFactor, hy.k_jet hw, σ]
    field_simp
  have hp : |D.Pval W y| * y = D.α * y^D.α * |deriv (D.G W) (y^D.α)| := by
    rw [hy.P_jet hw, abs_mul, abs_of_pos (by positivity)]
    field_simp
  rw [hp, he, ← mul_div_assoc, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  linarith only [mul_le_mul_of_nonneg_left hch (mul_pos hα hz).le]

namespace PeriodData

variable (a : D.PeriodData W A C j x)
include a

/-- At the right endpoint of the suffix the value of the inverse is
one. The derivative here is taken in logarithmic coordinates. -/
theorem suffix_chord (hp : 0 < D.Pval C 1 ^ j) :
    let E := turns C j
    let v := D.g E x
    D.Pval E x * x / v ≤ (1-v)/v/2 *
      (Last.d D.α (-log x) - 1 + (1-D.α)*D.Hval E x) := by
  let E := turns C j
  let v := D.g E x
  let Y := x ^ D.α
  have hv : 0 < v := a.mid_pos
  have hY := sub_pos.mpr a.root_lt
  have h1 := a.parts.cycle.turns_segment j
  have h := a.suffix_segment.domain.scaled_chord
    (h1.domain.signed_one a.parts.tail_nonempty) a.root_lt.ne'
  rw [D.G_one a.parts.tail_nonempty, h1.start, abs_of_pos (a.suffix_pos hp),
    abs_of_pos (sub_pos.mpr (a.mid_lt_one hp)), abs_of_pos hY] at h
  have he : (D.α * Y - (1-Y)*(D.δ/2)*(1-D.Hval E x))/(1-Y) =
      (Last.d D.α (-log x) - 1 + (1-D.α)*D.Hval E x)/2 := by
    rw [Positive.d_exp, ← Positive.root_exp a.x_pos, show D.δ = 1 - D.α from rfl]
    dsimp [Y]
    field_simp
    ring
  rw [he] at h
  refine (div_le_div_of_nonneg_right h hv.le).trans_eq ?_
  dsimp only [E, v]
  ring

/-- Bounds for the prefix from a negative argument. We keep an upper
bound `z` on the value there, since we know it only by its order with
respect to another point of the cycle. -/
theorem prefix_chord (hp : 0 < D.Pval C 1 ^ j) (hr : 0 < r)
    (hd : D.SignedDomain A (-r)) (hz : D.G A (-r) ≤ z) :
    let v := D.g (turns C j) x
    |D.Pval A v| * v ≤ (z-x) *
      (D.α * v^D.α / (v^D.α+r) + (1-D.α)/2 * (1-D.Hval A v)) := by
  let v := D.g (turns C j) x
  have hv : 0 < v := a.mid_pos
  have hV := Real.rpow_pos_of_pos hv D.α
  have hlt := (neg_neg_of_pos hr).trans hV
  have h := a.prefix_segment.domain.scaled_chord hd hlt.ne
  have hanti := D.G_strictAnti (a.parts.domain.orientation_neg.mp (a.prefix_neg hp))
    hd (a.prefix_segment.domain.signed a.parts.nonempty) hlt
  rw [D.G_root a.parts.nonempty, a.prefix_segment.start] at hanti
  rw [a.prefix_segment.start, abs_of_pos (sub_pos.mpr hanti),
    abs_of_neg (sub_neg.mpr hlt), show D.δ = 1 - D.α from rfl] at h
  have he : (D.α * v^D.α - (-r-v^D.α)*((1-D.α)/2)*(1-D.Hval A v))/(-(-r-v^D.α)) =
      D.α * v^D.α / (v^D.α+r) + (1-D.α)/2 * (1-D.Hval A v) := by
    rw [show -(-r-v^D.α) = v^D.α+r by ring]
    field_simp
    ring
  rw [he] at h
  have hc := mul_pos (abs_pos.mpr a.prefix_segment.domain.P_ne) hv
  exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub hz le_rfl)
    (pos_of_mul_pos_right (hc.trans_le h) (sub_pos.mpr hanti).le).le)

/-- Substitute a chord bound from the prefix in the product giving
the multiplier of the entire cycle. The inequality with the multiplier
is strict if the cycle estimate fails. -/
theorem multiplier_chord (hp : 0 < D.Pval C 1 ^ j)
    (hbad : D.Hval W x < (1+D.α)*|D.Pval W x|) {B : ℝ}
    (hbound : |D.Pval A (D.g (turns C j) x)| * D.g (turns C j) x ≤ (z-x)*B) :
    D.Hval W x < (1+D.α) * (D.Pval (turns C j) x * x / D.g (turns C j) x) *
      ((z-x)/x) * B := by
  have hα := D.α_pos
  have hx := a.x_pos
  have hv := a.mid_pos
  have hq := a.suffix_pos hp
  refine hbad.trans_le ?_
  rw [a.P_at_x, abs_mul, abs_of_pos hq]
  have hcoef := mul_pos (add_pos one_pos hα) (div_pos hq hv)
  convert mul_le_mul_of_nonneg_left hbound hcoef.le using 1 <;> field_simp

/-- End of the dynamical part of Proposition 14.4. The H estimate
comes from the transfer along each word, the derivative estimates
from the three chords above. -/
theorem positive_failure (hp : 0 < D.Pval C 1 ^ j) (hbad : ¬ D.CycleBound W x) :
    let E := turns C j
    let v := D.g E x
    Positive.Failure D.α x v (D.Hval A v) (D.Hval E x) (D.Pval E x * x / v) := by
  obtain ⟨h₀, hm⟩ := lt_min_iff.mp (lt_of_not_ge hbad)
  have hv := a.mid_lt_one hp
  have hA := a.prefix_segment.domain.transfer_lower a.parts.domain a.parts.nonempty
    hv (a.prefix_H_pos hp).le
  have hE := a.suffix_segment.domain.transfer_lower (a.parts.cycle.turns_segment j).domain
    a.parts.tail_nonempty a.x_lt (a.parts.cycle.H_turns_pos a.sign
      a.parts.cycle_shorter.le a.parts.copies).le
  refine ⟨D.α_pos, D.α_lt, a.x_pos, a.mid_gt, hv,
    div_pos (mul_pos (a.suffix_pos hp) a.x_pos) a.mid_pos, hA,
    (D.transfer_linear a.mid_pos hv).trans hA, hE, a.suffix_chord hp, ?_, ?_, ?_⟩
  · rw [← a.H_at_x]
    exact h₀
  · rw [← a.H_at_x]
    exact a.multiplier_chord hp hm
      (a.prefix_chord hp one_pos (a.prefix_signed_minus_one hp) (a.prefix_minus_one_le hp))
  · have hu : |-(x ^ D.α)| < 1 := by rw [abs_neg]; exact a.root_abs
    rw [← a.H_at_x]
    exact a.multiplier_chord hp hm
      (a.prefix_chord hp a.root_pos (a.prefix_signed_inside hp hu).1 (a.prefix_minus_root_le hp))

end PeriodData

end Model

end RealPowers
