import EntropyRealPowers.Avoidance
import EntropyRealPowers.Minimum
import EntropyRealPowers.Speed

/-!
# Accumulation of preimages at zero

If a positive interval starting at zero contained no preimage, every
iterate would have nonzero derivative on it. No orbit from the interval
could then return below its starting point. Indeed a return would produce
a fixed point of an iterate. Doubling the time gives a positive derivative
there, and hence throughout the interval. A fixed point with derivative
at most one now contradicts repulsion.

We use this observation to find a preimage, then start at the last
minimum before that visit to zero.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Accumulation

variable {ℓ c x b : ℝ} {j n : ℕ}

/-- A periodic orbit of zero would have multiplier zero. -/
theorem positive_at_zero (hℓ : 1 < ℓ) (hr : Repelling (T ℓ c)) (hn : 0 < n) :
    0 < (T ℓ c)^[n] 0 := by
  refine (T_iterate_nonneg ℓ c 0 hn).lt_of_ne fun he ↦ ?_
  have h := hr 0 n hn he.symm
  rw [T_deriv_of_hit hℓ hn he.symm, abs_zero] at h
  exact h.not_ge zero_le_one

/-- If every positive iterate stays positive on the interval, all the
iterates are regular there. The last step can be treated in exactly the
same way as the intermediate steps. -/
theorem regular_on (hℓ : 1 < ℓ)
    (ha : ∀ z ∈ Icc 0 b, ∀ n : ℕ, 0 < n → 0 < (T ℓ c)^[n] z)
    (hx : x ∈ Icc 0 b) (n : ℕ) :
    ContDiffAt ℝ 2 ((T ℓ c)^[n]) x ∧ deriv ((T ℓ c)^[n]) x ≠ 0 := by
  apply Expansion.regular_iterate
  intro i _
  have h := ha x hx (i+1) (Nat.succ_pos i)
  rw [iterate_succ_apply'] at h
  have hne : (T ℓ c)^[i] x ≠ -c := by
    intro he
    rw [he, T_critical hℓ] at h
    exact lt_irrefl _ h
  exact ⟨(T_analyticAt ℓ c hne).contDiffAt, T_deriv_ne hℓ h⟩

/-- Doubling an iterate with a fixed point gives a positive derivative
there. It must have the same sign at any second fixed point in the
interval. -/
theorem no_return (hℓ : 1 < ℓ) (hr : Repelling (T ℓ c))
    (ha : ∀ z ∈ Icc 0 b, ∀ n : ℕ, 0 < n → 0 < (T ℓ c)^[n] z)
    (hx : x ∈ Ioc 0 b) (hj : 0 < j) :
    x < (T ℓ c)^[j] x := by
  by_contra! hle
  have hcont := continuous_T hℓ c
  obtain ⟨p, hp, he⟩ := exists_mem_Icc_isFixedPt (hcont.iterate j).continuousOn
    hx.1.le (positive_at_zero hℓ hr hj).le hle
  have hp₀ : 0 < p := hp.1.lt_of_ne fun h ↦
    (positive_at_zero hℓ hr hj).ne' (by simpa [← h] using! he)
  have hpI : p ∈ Icc 0 b := ⟨hp.1, hp.2.trans hx.2⟩
  have hj' : 0 < j+j := by omega
  have he' : (T ℓ c)^[j+j] p = p := by rw [iterate_add_apply, he, he]
  have hpos : 0 < deriv ((T ℓ c)^[j+j]) p := by
    rw [deriv_iterate_add (T_differentiable hℓ c), he, ← sq]
    exact sq_pos_of_ne_zero (regular_on hℓ ha hpI j).2
  obtain ⟨q, hq, hqeq, hqle⟩ := Expansion.exists_fixed_deriv_le (hcont.iterate (j+j))
    hp₀ (positive_at_zero hℓ hr hj').le he'.le
  have hreg := fun z (hz : z ∈ Icc 0 b) ↦ regular_on hℓ ha hz (j+j)
  have hd : ContinuousOn (deriv ((T ℓ c)^[j+j])) (Icc 0 b) := by
    intro z hz
    have h : ContDiffAt ℝ 1 (deriv ((T ℓ c)^[j+j])) z :=
      (hreg z hz).1.derivWithin (by norm_num)
    exact h.continuousAt.continuousWithinAt
  have hmul := Expansion.deriv_mul_pos isPreconnected_Icc hd (fun z hz ↦ (hreg z hz).2)
    (Icc_subset_Icc_right hpI.2 hq) hpI
  have hqpos := pos_of_mul_pos_left hmul hpos.le
  have hrep := hr q (j+j) hj' hqeq
  rw [abs_of_pos hqpos] at hrep
  exact hqle.not_gt hrep

/-- Even a small closed interval at the origin must contain a
positive-order preimage. Its upper half would otherwise stay away
from the origin forever. -/
theorem exists_hit (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (hr : Repelling (T ℓ c))
    (hb : b ∈ Ioc 0 (M ℓ c)) :
    ∃ x ∈ Icc 0 b, ∃ n : ℕ, 0 < n ∧ (T ℓ c)^[n] x = 0 := by
  by_contra! h
  have ha : ∀ z ∈ Icc 0 b, ∀ n : ℕ, 0 < n → 0 < (T ℓ c)^[n] z := fun z hz n hn ↦
    (T_iterate_nonneg ℓ c z hn).lt_of_ne (h z hz n hn).symm
  have he : b/2 ∈ Ioo 0 (M ℓ c) := ⟨half_pos hb.1, (half_lt_self hb.1).trans_le hb.2⟩
  apply avoidsBelow_gap hℓ hc hr.positive he (half_lt_self hb.1)
  intro x hx
  have h₁ := he.1.trans_le hx.1
  refine ⟨⟨h₁.le, hx.2.trans hb.2⟩, ?_⟩
  rintro (_ | j)
  · exact hx.1
  · exact hx.1.trans (no_return hℓ hr ha ⟨h₁, hx.2⟩ (Nat.succ_pos j)).le

/-- The minimum before a hit is positive, since a second visit to zero
would make zero periodic. Taking the last minimizing index gives all
the strict inequalities in the definition of a preimage. -/
theorem preimage_of_hit (hℓ : 1 < ℓ) (hr : Repelling (T ℓ c))
    (hx : x ∈ Ico 0 (M ℓ c)) (hn : 0 < n) (hhit : (T ℓ c)^[n] x = 0) :
    ∃ s d, Preimage ℓ c s d ∧ s ≤ x := by
  obtain ⟨i, hi, hmin, hafter⟩ := last_minimum (fun j ↦ (T ℓ c)^[j] x)
    (Nat.zero_le (n-1))
  have hin : i < n := by
    have := (Finset.mem_Icc.mp hi).2
    omega
  have hle : (T ℓ c)^[i] x ≤ x := hmin 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hd := Nat.sub_pos_of_lt hin
  have he : (T ℓ c)^[n-i] ((T ℓ c)^[i] x) = 0 := by
    rwa [← iterate_add_apply, Nat.sub_add_cancel hin.le]
  have hnonneg : 0 ≤ (T ℓ c)^[i] x := by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact hx.1
    · exact T_iterate_nonneg ℓ c x hi'
  have hpos : 0 < (T ℓ c)^[i] x := hnonneg.lt_of_ne fun hz ↦
    (positive_at_zero hℓ hr hd).ne' (by rwa [← hz] at he)
  refine ⟨_, n-i, ⟨hpos, hle.trans_lt hx.2, hd, he, ?_⟩, hle⟩
  intro j hj hjd
  rw [← iterate_add_apply]
  exact hafter (j+i) (by omega) (by omega)

end Accumulation

/-- Lemma 8.3. The small points obtained here satisfy every strict
inequality required for continuation of their signs. -/
theorem smallPreimages {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : Repelling (family ℓ c)) : SmallPreimages ℓ c := by
  intro ε hε
  obtain ⟨b, hb, hlt⟩ := exists_between (lt_min hε (hc.M_pos hℓ))
  obtain ⟨hbε, hbM⟩ := lt_min_iff.mp hlt
  have hT := hr.translate hℓ
  obtain ⟨x, hx, n, hn, hhit⟩ := Accumulation.exists_hit hℓ hc hT ⟨hb, hbM.le⟩
  obtain ⟨s, d, hp, hs⟩ := Accumulation.preimage_of_hit hℓ hT
    ⟨hx.1, hx.2.trans_lt hbM⟩ hn hhit
  exact ⟨s, d, hp, hs.trans_lt (hx.2.trans_lt hbε)⟩

end RealPowers
