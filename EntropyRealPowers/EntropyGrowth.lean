import EntropyRealPowers.EntropySeparated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential growth rates of counting functions

We collect the two limiting arguments used after the finite
comparisons in Proposition 2.2. The upper limit of the normalized
logarithms is unchanged by a positive linear factor. For the reverse
comparison we sample nondecreasing sequences at multiples of a fixed
block length. This eliminates the rounding in the number of blocks.
-/

open Function Set Filter Topology ExpGrowth
open scoped ENNReal
noncomputable section

namespace RealPowers

/-- The upper limit of `log (u n) / n`, in the extended reals.
Mathlib's logarithm of zero is `⊥` in this definition. -/
def countGrowth (u : ℕ → ℕ) : EReal := expGrowthSup fun n ↦ (u n : ℝ≥0∞)

variable {u v : ℕ → ℕ}

theorem countGrowth_mono : Monotone countGrowth :=
  fun _ _ h ↦ expGrowthSup_monotone fun n ↦ Nat.cast_le.mpr (h n)

theorem countGrowth_const {k : ℕ} (hk : 0 < k) :
    countGrowth (fun _ ↦ k) = 0 :=
  expGrowthSup_const (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _)

theorem countGrowth_two_pow : countGrowth (fun n ↦ 2 ^ n) = ↑(Real.log 2) := by
  unfold countGrowth
  simp only [Nat.cast_pow, Nat.cast_ofNat, expGrowthSup_pow]
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal_of_pos (by norm_num)]

theorem countGrowth_natCast : expGrowthSup (fun n : ℕ ↦ (n : ℝ≥0∞)) = 0 := by
  have h : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := EReal.tendsto_coe.mpr h
  rw [EReal.coe_zero] at ht
  apply Tendsto.limsup_eq
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [EReal.coe_div, EReal.coe_natCast, ← ENNReal.ofReal_natCast,
    ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hn)]

/-- Positive time and a constant may be absorbed in the upper estimate.
The comparison need hold only for sufficiently large times. -/
theorem countGrowth_le_of_linear {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, (u n : ℝ) ≤ (v n : ℝ) * (1 + n * C)) :
    countGrowth u ≤ countGrowth v := by
  let w := fun n : ℕ ↦ (n : ℝ≥0∞)
  let z := fun n : ℕ ↦ (v n : ℝ≥0∞)
  have hw : expGrowthSup w = 0 := countGrowth_natCast
  have h₁ : countGrowth u ≤ expGrowthSup (w * z) := by
    apply expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal (1 + C)) ENNReal.ofReal_ne_top
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
    have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hh : (u n : ℝ) ≤ (1 + C) * (n * (v n : ℝ)) := by
      calc
        _ ≤ (v n : ℝ) * (n + n * C) :=
          hn.trans (mul_le_mul_of_nonneg_left (add_le_add_left hp _) (Nat.cast_nonneg _))
        _ = _ := by ring
    have hy := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (add_nonneg zero_le_one hC),
      ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hy
    simpa only [ENNReal.ofReal_natCast] using! hy
  have h₂ : expGrowthSup (w * z) ≤ expGrowthSup w + expGrowthSup z :=
    expGrowthSup_mul_le (.inl (hw ▸ EReal.zero_ne_bot)) (.inl (hw ▸ EReal.zero_ne_top))
  rw [hw, zero_add] at h₂
  exact h₁.trans h₂

/-- For a nondecreasing count we can sample every `q` iterates. The
normalization then multiplies the growth rate by `q`. -/
theorem countGrowth_blocks (h : Monotone u) {q : ℕ} (hq : 0 < q) :
    countGrowth (fun n ↦ u (q * n)) = q * countGrowth u := by
  have hm : Monotone (fun n ↦ (u n : ℝ≥0∞)) :=
    fun _ _ he ↦ Nat.cast_le.mpr (h he)
  exact hm.expGrowthSup_comp_mul hq.ne'

/-- Each block adds one bit to the record. We write the estimate at
times which are multiples of the block length. -/
theorem countGrowth_le_of_records (h : ∀ n : ℕ, u n ≤ 2 ^ n * v n) :
    countGrowth u ≤ ↑(Real.log 2) + countGrowth v := by
  refine (countGrowth_mono (show u ≤ fun n ↦ 2 ^ n * v n from h)).trans ?_
  let w := fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ≥0∞)
  let z := fun n : ℕ ↦ (v n : ℝ≥0∞)
  have hw : expGrowthSup w = ↑(Real.log 2) := countGrowth_two_pow
  have h₂ : expGrowthSup (w * z) ≤ expGrowthSup w + expGrowthSup z :=
    expGrowthSup_mul_le (.inl (hw ▸ EReal.coe_ne_bot _)) (.inl (hw ▸ EReal.coe_ne_top _))
  rw [hw] at h₂
  simpa only [countGrowth, Nat.cast_mul, w, z, Pi.mul_def] using h₂

/-- Letting the block size tend to infinity. If two finite rates
differ by `d > 0`, a block of size greater than `log 2 / d` contradicts
the estimate. The extended real cases are included. -/
theorem le_of_all_blocks {L H : EReal} (hH : 0 ≤ H)
    (h : ∀ q : ℕ, 0 < q → q * L ≤ ↑(Real.log 2) + q * H) : L ≤ H := by
  by_cases htop : H = ⊤
  · exact htop ▸ le_top
  have hbot : H ≠ ⊥ := ne_of_gt (EReal.bot_lt_zero.trans_le hH)
  have hLtop : L ≠ ⊤ := by
    intro ht
    have h₁ := h 1 Nat.one_pos
    rw [Nat.cast_one, one_mul, one_mul, ht] at h₁
    exact EReal.add_ne_top (EReal.coe_ne_top _) htop (top_unique h₁)
  by_cases hLbot : L = ⊥
  · exact hLbot ▸ bot_le
  have hL := EReal.coe_toReal hLtop hLbot
  have hH' := EReal.coe_toReal htop hbot
  rw [← hL, ← hH', EReal.coe_le_coe_iff]
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  obtain ⟨q, hq⟩ := exists_nat_gt (Real.log 2 / (L.toReal - H.toReal))
  have hq' : 0 < q := Nat.cast_pos.mp
    ((div_nonneg (Real.log_nonneg (by norm_num)) hd.le).trans_lt hq)
  have hqL := h q hq'
  rw [← hL, ← hH', ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hqL
  linarith [(div_lt_iff₀ hd).mp hq]

/-- It suffices to compare with one auxiliary count per block size.
This count will be the number of separated points at the scale chosen
for that block size. -/
theorem countGrowth_le_of_block_comparisons (hu : Monotone u)
    {H : EReal} (hH : 0 ≤ H)
    (h : ∀ q : ℕ, 0 < q → ∃ v : ℕ → ℕ, Monotone v ∧ countGrowth v ≤ H ∧
      ∀ n, u (q*n) ≤ 2 ^ n * v (q*n)) :
    countGrowth u ≤ H := by
  apply le_of_all_blocks hH
  intro q hq
  obtain ⟨v, hv, hvH, hcount⟩ := h q hq
  rw [← countGrowth_blocks hu hq]
  apply (countGrowth_le_of_records (v := fun n ↦ v (q*n)) hcount).trans
  rw [countGrowth_blocks hv hq]
  have hq' : 0 ≤ (q : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_nonneg]
    exact Nat.cast_nonneg _
  exact add_le_add_right (mul_le_mul_of_nonneg_left hvH hq') _

end RealPowers
