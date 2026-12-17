import EntropyRealPowers.Weight

/-!
# Two computations with first returns

The orbit in Section 7 has three intermediate points. We identify
the two successive minima and the lengths of their right segments.
The cancellation in Section 8 can be seen already for two copies of
a single periodic segment. Both calculations apply to any differentiable
real map with the indicated orbit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Examples

variable {f : ℝ → ℝ} {s : ℝ} {d : ℕ}

/-- In the ordering z₄ < s < z₂ < z₃ < z₁ we retain times one and
two. The contribution from time two ends at time four, while that
from time one already ends at time two. -/
theorem four_steps (hf : Differentiable ℝ f) (hs : 0 < s)
    (h₄ : f^[4] s < s) (h₂ : s < f^[2] s) (h₃ : f^[2] s < f^[3] s)
    (h₁ : f^[3] s < f^[1] s) :
    FirstReturn f s 4 ∧ Weight.records f s 4 = {1,2} ∧
    rightTime f s 4 1 = 1 ∧ rightTime f s 4 2 = 2 ∧
    H f s 4 = H f (f^[2] s) 2 + returnRatio f s 4 2 * H f s 2 ∧
    H f s 2 = H f (f^[1] s) 1 + returnRatio f s 4 1 * H f s 1 := by
  have h : FirstReturn f s 4 := by
    refine ⟨by decide, h₄.le, ?_⟩
    intro i hi hi'
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact (h₂.trans h₃).trans h₁
    · exact h₂
    · exact h₂.trans h₃
  have hm : ∀ j : ℕ, 0 < j → j < 4 → j ≠ 2 → f^[2] s < f^[j] s := by
    intro j hj hj' hj₂
    rcases (show j = 1 ∨ j = 3 by omega) with rfl | rfl
    · exact h₃.trans h₁
    · exact h₃
  have hm' : ∀ j : ℕ, 0 < j → j < 2 → j ≠ 1 → f^[1] s < f^[j] s := by
    intros
    omega
  have hr : Weight.records f s 4 = {1,2} := by
    rw [Weight.records_at_minimum h (by decide) (by decide) le_rfl hm,
      Weight.records_at_minimum h (by decide) (by decide) (by decide) hm']
    have he : Weight.records f s 1 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_Ioo.mp (Weight.records_subset _ _ _ hi)
      omega
    rw [he]
    decide
  have hr₁ : rightTime f s 4 1 = 1 :=
    Weight.rightTime_minimum h (by decide) (by decide) (by decide) hm' (h₃.trans h₁).le
  have hr₂ : rightTime f s 4 2 = 2 :=
    Weight.rightTime_minimum h (by decide) (by decide) le_rfl hm (h₄.trans h₂).le
  refine ⟨h, hr, hr₁, hr₂, ?_, ?_⟩
  · rw [returnRatio, hr₂]
    exact H_add (n := 2) (m := 2) hf (hs.trans h₂).ne' (by decide)
  · rw [returnRatio, hr₁]
    exact H_add (n := 1) (m := 1) hf (((hs.trans h₂).trans h₃).trans h₁).ne' (by decide)

/-- At a periodic point, taking the segment twice introduces precisely
the same factor into the numerator and denominator. Neither identity
requires a bound on the multiplier. -/
theorem two_turns (hf : Differentiable ℝ f) (he : f^[d] s = s) (t : ℝ) :
    C f s (2*d) t = (1+t^d * P f s d) * C f s d t ∧
    L f s (2*d) t = (1+t^d * P f s d) * L f s d t := by
  rw [two_mul, C_add hf, L, L, Py, Py, P_add hf, iterate_add_apply, he, he, pow_add]
  constructor <;> ring

/-- Thus the quotient has the same value. The expansion inequality
at a positive periodic minimum implies the hypothesis on the factor. -/
theorem two_turns_cancel (hf : Differentiable ℝ f) (he : f^[d] s = s) {t : ℝ}
    (hm : |t^d * P f s d| < 1) :
    C f s (2*d) t / L f s (2*d) t = C f s d t / L f s d t := by
  have hp : 0 < 1+t^d * P f s d := by linarith [(abs_lt.mp hm).1]
  obtain ⟨hn,hd⟩ := two_turns hf he t
  rw [hn, hd, mul_div_mul_left _ _ hp.ne']

end Examples

end RealPowers
