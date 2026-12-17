import EntropyRealPowers.Curvature
import EntropyRealPowers.Minimum

/-!
# Differentiation and the preceding minimum (Proposition 5.4)

The previous file describes a partition of the pairs of times. In one
rectangle the inverse derivative factors at its minimizing index. Its
left sum gives K on the segment leading to that minimum, and its right
sum gives C on the segment that follows it. For a first return these
are precisely the two types of segments to which we can apply the sign
theorem and the bound for later returns.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- Values along the orbit, as a sequence indexed by time. -/
abbrev track (f : ℝ → ℝ) (x : ℝ) (i : ℕ) := f^[i] x

/-- Length of the segment to the right of the minimum. -/
def rightTime (f : ℝ → ℝ) (x : ℝ) (n i : ℕ) :=
  rightIndex (track f x) n i - i

/-- The coefficient K on the segment from the last lower point to `i`. -/
def leftCurv (f : ℝ → ℝ) (x : ℝ) (i : ℕ) :=
  let l := leftIndex (track f x) i
  curv f (f^[l] x) (i-l)

/-- Its version H in logarithmic coordinates. -/
def leftH (f : ℝ → ℝ) (x : ℝ) (i : ℕ) :=
  let l := leftIndex (track f x) i
  H f (f^[l] x) (i-l)

/-- The geometric hypotheses (5.9) on a segment ending at a minimum. -/
structure Rising (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : Prop where
  time_pos : 0 < n
  start_nonneg : 0 ≤ x
  le_end : x ≤ f^[n] x
  end_pos : 0 < f^[n] x
  above : ∀ i, 0 < i → i < n → f^[n] x < f^[i] x

/-- The sign in Theorem 5.2. Its equivalent differential forms will be
proved separately. -/
def SignOn (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), Rising f x n → 0 < curv f x n

variable {f : ℝ → ℝ} {x ℓ c : ℝ} {l h i j n p : ℕ}

/-- Reindex K by absolute times, for a segment beginning at time `l`. -/
theorem curv_between (f : ℝ → ℝ) (x : ℝ) (l i : ℕ) :
    curv f (f^[l] x) (i-l) = ∑ h ∈ Finset.Ioc l i, P f (f^[h] x) (i-h) / f^[h] x := by
  unfold curv
  refine Finset.sum_bij' (fun k _ ↦ k+l) (fun h _ ↦ h-l) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioc] at hk ⊢
    omega
  · intro h hh
    simp only [Finset.mem_Ioc] at hh ⊢
    omega
  · exact fun k _ ↦ Nat.add_sub_cancel k l
  · exact fun h hh ↦ Nat.sub_add_cancel (Finset.mem_Ioc.mp hh).1.le
  · intro k _
    rw [← iterate_add_apply, show i-l-k = i-(k+l) by omega]

theorem C_between (f : ℝ → ℝ) (x t : ℝ) (i p : ℕ) :
    C f (f^[i] x) (p-i) t =
      ∑ j ∈ Finset.Ico i p, t^(j-i) * P f (f^[i] x) (j-i) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, C]

theorem P_between (hf : Differentiable ℝ f) (x : ℝ) (hhi : h ≤ i) (hij : i ≤ j) :
    P f (f^[h] x) (j-h) = P f (f^[h] x) (i-h) * P f (f^[i] x) (j-i) := by
  rw [show j-h = (i-h)+(j-i) by omega, P_add hf, ← iterate_add_apply, Nat.sub_add_cancel hhi]

/-- Factor the sum over a single rectangle. The power of `t` is split
at the same index as the inverse derivative. -/
theorem rectangle_factor (hf : Differentiable ℝ f) (x t : ℝ) (l i p : ℕ) :
    (∑ h ∈ Finset.Ioc l i, ∑ j ∈ Finset.Ico i p, t^j * (P f (f^[h] x) (j-h) / f^[h] x)) =
    t^i * curv f (f^[l] x) (i-l) * C f (f^[i] x) (p-i) t := by
  rw [curv_between, C_between, Finset.mul_sum (Finset.Ioc l i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij := (Finset.mem_Ico.mp hj).1
  have ht : t^j = t^i * t^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hij]
  rw [ht, P_between hf x (Finset.mem_Ioc.mp hh).2 hij]
  ring

theorem sum_curv_by_minimum (hf : Differentiable ℝ f)
    (hz : ∀ i, 0 < i → i < n → x < f^[i] x) (t : ℝ) :
    (∑ j ∈ Finset.range n, t^j * curv f x j) =
      ∑ i ∈ Finset.Ioo 0 n, t^i * leftCurv f x i * C f (f^[i] x) (rightTime f x n i) t := by
  unfold curv
  simp_rw [Finset.mul_sum]
  rw [sum_by_last_minimum (z := track f x) hz
    (fun h j ↦ t^j * (P f (f^[h] x) (j-h) / f^[h] x))]
  exact Finset.sum_congr rfl fun i _ ↦ rectangle_factor hf x t _ i _

/-- Proposition 5.4. Regularity of every proper initial segment follows
from the strict inequalities, even when the endpoint is critical. -/
theorem decomposition_at_minimum (hℓ : 1 < ℓ) (hx : 0 < x)
    (hz : ∀ i, 0 < i → i < n → x < (T ℓ c)^[i] x) (t : ℝ) :
    HasDerivAt (fun s ↦ C (T ℓ c) s n t)
      (-delta ℓ * ∑ i ∈ Finset.Ioo 0 n,
        t^i * leftCurv (T ℓ c) x i * C (T ℓ c) ((T ℓ c)^[i] x)
          (rightTime (T ℓ c) x n i) t) x := by
  rw [← sum_curv_by_minimum (T_differentiable hℓ c) hz]
  apply C_hasDerivAt hℓ _ t
  exact fun j hj ↦ T_regular hℓ fun i hi hij ↦ hx.trans (hz i hi (hij.trans_lt hj))

/-- At a first return there are no earlier equalities, so the left
segment satisfies the *strict* inequalities of the sign theorem. -/
theorem FirstReturn.left_rising (hr : FirstReturn f x n) (hx : 0 ≤ x)
    (hi : 0 < i) (hin : i < n) :
    Rising f (f^[leftIndex (track f x) i] x) (i - leftIndex (track f x) i) := by
  let l := leftIndex (track f x) i
  have hxi := hr.above i hi hin
  have hl : l < i ∧ f^[l] x < f^[i] x := leftIndex_spec (z := track f x) hi hxi
  have he : f^[i-l] (f^[l] x) = f^[i] x := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hl.1.le]
  have hl₀ : 0 ≤ f^[l] x := by
    rcases Nat.eq_zero_or_pos l with hz | hp
    · rwa [hz, iterate_zero_apply]
    · exact hx.trans (hr.above l hp (hl.1.trans hin)).le
  change Rising f (f^[l] x) (i-l)
  refine ⟨Nat.sub_pos_of_lt hl.1, hl₀, he.symm ▸ hl.2.le, he.symm ▸ hx.trans_lt hxi, ?_⟩
  intro j hj hji
  rw [he, ← iterate_add_apply]
  have hlt : j+l < i := by omega
  have hw : f^[i] x ≤ f^[j+l] x :=
    leftIndex_between (z := track f x) (i := i) (show l < j+l by omega) hlt.le
  exact hw.lt_of_ne (hr.ne_of_lt hlt hin).symm

theorem FirstReturn.leftCurv_pos (hr : FirstReturn f x n) (hx : 0 ≤ x)
    (hsgn : SignOn f) (hi : 0 < i) (hin : i < n) : 0 < leftCurv f x i :=
  hsgn _ _ (hr.left_rising hx hi hin)

theorem FirstReturn.leftH_eq (hr : FirstReturn f x n) (hf : Differentiable ℝ f)
    (hx : 0 ≤ x) (hi : 0 < i) (hin : i < n) :
    leftH f x i = f^[i] x * leftCurv f x i := by
  have hrise := hr.left_rising hx hi hin
  have hl := (leftIndex_spec (z := track f x) hi (hr.above i hi hin)).1
  unfold leftH leftCurv
  rw [H_eq hf hrise.end_pos.ne', ← iterate_add_apply, Nat.sub_add_cancel hl.le]

theorem FirstReturn.leftH_pos (hr : FirstReturn f x n) (hf : Differentiable ℝ f)
    (hx : 0 ≤ x) (hsgn : SignOn f) (hi : 0 < i) (hin : i < n) : 0 < leftH f x i := by
  rw [hr.leftH_eq hf hx hi hin]
  exact mul_pos (hx.trans_lt (hr.above i hi hin)) (hr.leftCurv_pos hx hsgn hi hin)

theorem Rising.regular (h : Rising (T ℓ c) x n) (hℓ : 1 < ℓ) :
    Regular (T ℓ c) x n := by
  apply T_regular hℓ
  intro i hi hin
  rcases hin.eq_or_lt with rfl | hlt
  · exact h.end_pos
  · exact h.end_pos.trans (h.above i hi hlt)

end RealPowers
