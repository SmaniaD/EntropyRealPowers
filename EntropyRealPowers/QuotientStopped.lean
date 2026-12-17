import EntropyRealPowers.QuotientSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Letting a return time tend to infinity

To use one formula at all points, we write two sums. In the first we
keep each term strictly before the first return. In the second we keep
only the term at the first return. With no return the first sum is the
full series and the second sum is zero.

If points approach a periodic minimum, their return times need not be
bounded. The geometric weight gives a common summable bound on both
sums, so that we can take their limits term by term in this case.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

open scoped Classical

variable {ℓ c e x t : ℝ} {d : ℕ}

/-- The orbit has returned by time `j`, including equality at that time. -/
def returnedBy (ℓ c x : ℝ) (j : ℕ) := ∃ d ≤ j, FirstReturn (T ℓ c) x d

def beforeTerm (ℓ c t x : ℝ) (j : ℕ) : ℝ :=
  if returnedBy ℓ c x j then 0 else t^j * P (T ℓ c) x j

def lastTerm (ℓ c t x : ℝ) (j : ℕ) : ℝ :=
  if FirstReturn (T ℓ c) x j then t^j * Py (T ℓ c) x j else 0

/-- Our candidate for the continuous quotient. -/
def joined (ℓ c t x : ℝ) : ℝ :=
  x ^ eta ℓ * (∑' j : ℕ, beforeTerm ℓ c t x j) / (x - ∑' j : ℕ, lastTerm ℓ c t x j)

theorem joined_finite (h : FirstReturn (T ℓ c) x d) (t : ℝ) :
    joined ℓ c t x = quotientAt ℓ c t d x := by
  have h₁ : ∑' j : ℕ, beforeTerm ℓ c t x j = C (T ℓ c) x d t := by
    rw [tsum_eq_sum (s := Finset.range d), C]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hn : ¬ returnedBy ℓ c x j := by
        rintro ⟨k, hk, hret⟩
        exact (Finset.mem_range.mp hj).not_ge ((h.unique hret).trans_le hk)
      rw [beforeTerm, ite_eq_right hn]
    · intro j hj
      have hy : returnedBy ℓ c x j := ⟨d, le_of_not_gt (mt Finset.mem_range.mpr hj), h⟩
      rw [beforeTerm, ite_eq_left hy]
  have h₂ : ∑' j : ℕ, lastTerm ℓ c t x j = t^d * Py (T ℓ c) x d := by
    rw [tsum_eq_single d]
    · rw [lastTerm, ite_eq_left h]
    · intro j hj
      rw [lastTerm, ite_eq_right (fun g ↦ hj (FirstReturn.unique g h))]
  rw [joined, h₁, h₂, quotientAt, L]

theorem joined_infinite (h : ∀ d, ¬ FirstReturn (T ℓ c) x d) (t : ℝ) :
    joined ℓ c t x = seriesAt ℓ c t x := by
  have hn (j : ℕ) : ¬ returnedBy ℓ c x j := fun ⟨d, _, hd⟩ ↦ h d hd
  simp [joined, beforeTerm, lastTerm, hn, h, seriesAt]

/-- A finite return from the exceptional set is necessarily a return
to the starting point. The two formulas agree there as well. -/
theorem joined_series (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ NoStrictReturn ℓ c e) :
    joined ℓ c t x = seriesAt ℓ c t x := by
  by_cases h : ∃ d, FirstReturn (T ℓ c) x d
  · obtain ⟨d, hd⟩ := h
    have hfix := hd.last.antisymm (hx.2 d hd.time_pos)
    exact (joined_finite hd t).trans (quotientAt_periodic hℓ hc hr he ht hx hd.time_pos hfix).2
  exact joined_infinite (not_exists.mp h) t

/-- Before a return, every image lies above the positive cut. -/
theorem Decay.beforeTerm_bound (D : Decay ℓ c e) (hℓ : 1 < ℓ)
    (hc : InteriorParam ℓ c) (he : 0 < e) (ht : 0 < t)
    (hx : x ∈ Icc e (M ℓ c)) (j : ℕ) :
    ‖beforeTerm ℓ c t x j‖ ≤ t^j * D.A := by
  by_cases h : returnedBy ℓ c x j
  · rw [beforeTerm, ite_eq_left h, norm_zero]
    exact mul_nonneg (pow_pos ht j).le D.A_pos.le
  have hsafe : Safe ℓ c e x j := by
    refine safe_of_lower hℓ hc he ⟨he.le.trans hx.1, hx.2⟩ fun i hi hij ↦ hx.1.trans ?_
    by_contra! hlt
    obtain ⟨d, hd, hret⟩ := exists_firstReturn hi hlt.le
    exact h ⟨d, hd.trans hij, hret⟩
  rw [beforeTerm, ite_eq_right h, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht j)]
  exact mul_le_mul_of_nonneg_left (D.P_bound hsafe) (pow_pos ht j).le

/-- At the last step use the expansion in logarithmic coordinates.
This bound still works when the last input is critical. -/
theorem lastTerm_bound (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : 0 < t)
    (hx : x ∈ Icc e (M ℓ c)) (j : ℕ) :
    ‖lastTerm ℓ c t x j‖ ≤ t^j * M ℓ c := by
  by_cases h : FirstReturn (T ℓ c) x j
  · have hlast := firstReturn_expansion hℓ hc hr ⟨he.trans_le hx.1, hx.2⟩ h
    rw [lastTerm, ite_eq_left h, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht j)]
    exact mul_le_mul_of_nonneg_left (hlast.le.trans hx.2) (pow_pos ht j).le
  rw [lastTerm, ite_eq_right h, norm_zero]
  exact mul_nonneg (pow_pos ht j).le (hc.M_pos hℓ).le

/-- We take the limit along an arbitrary filter of points close to
`x`. Excluding each fixed return time eventually allows either longer
returns or orbits without any return. -/
theorem joined_long_limit (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ NoStrictReturn ℓ c e) {l : Filter ℝ} (hl : l ≤ 𝓝 x)
    (hI : ∀ᶠ y in l, y ∈ Icc e (M ℓ c))
    (havoid : ∀ d, ∀ᶠ y in l, ¬ FirstReturn (T ℓ c) y d) :
    Tendsto (joined ℓ c t) l (𝓝 (seriesAt ℓ c t x)) := by
  obtain ⟨D⟩ := decay_exists hℓ hr he
  have hsum := summable_geometric_of_lt_one ht.1.le ht.2
  have h₁ : Tendsto (fun y ↦ ∑' j : ℕ, beforeTerm ℓ c t y j) l (𝓝 (orbitSum ℓ c t x)) := by
    refine tendsto_tsum_of_dominated_convergence (f := beforeTerm ℓ c t)
      (g := fun j ↦ t^j * P (T ℓ c) x j) (hsum.mul_right D.A) ?_ ?_
    · intro j
      have ha : ∀ᶠ y in l, ∀ d ∈ Iic j, ¬ FirstReturn (T ℓ c) y d :=
        (eventually_all_finite (finite_Iic j)).mpr fun d _ ↦ havoid d
      have hsafe := safe_of_avoids hℓ hc he (noStrictReturn_subset he hx) j
      have hp := (P_hasDerivAt hℓ (hsafe.regular hℓ he)).continuousAt
      refine ((hp.tendsto.mono_left hl).const_mul (t^j)).congr' ?_
      filter_upwards [ha] with y hy
      have hn : ¬ returnedBy ℓ c y j := fun ⟨d, hd, hf⟩ ↦ hy d hd hf
      rw [beforeTerm, ite_eq_right hn]
    · exact hI.mono fun _ hy ↦ D.beforeTerm_bound hℓ hc he ht.1 hy
  have h₂ : Tendsto (fun y ↦ ∑' j : ℕ, lastTerm ℓ c t y j) l (𝓝 0) := by
    have hh : (∑' _ : ℕ, (0 : ℝ)) = 0 := tsum_zero
    rw [← hh]
    refine tendsto_tsum_of_dominated_convergence (f := lastTerm ℓ c t)
      (g := fun _ ↦ (0 : ℝ)) (hsum.mul_right (M ℓ c)) ?_ ?_
    · intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [havoid j] with y hy
      rw [lastTerm, ite_eq_right hy]
    · exact hI.mono fun _ hy ↦ lastTerm_bound hℓ hc hr he ht.1 hy
  have hy : Tendsto (fun y ↦ y) l (𝓝 x) := tendsto_id.mono_left hl
  have hpow : Tendsto (fun y ↦ y ^ eta ℓ) l (𝓝 (x ^ eta ℓ)) :=
    hy.rpow_const (Or.inr (eta_pos hℓ).le)
  have hden := hy.sub h₂
  rw [sub_zero] at hden
  exact (hpow.mul h₁).div hden (he.trans_le hx.1.1).ne'

end Avoidance

end RealPowers
