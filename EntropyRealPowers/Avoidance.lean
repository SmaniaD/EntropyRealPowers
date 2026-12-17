import EntropyRealPowers.QuotientDefs
import EntropyRealPowers.Expansion

/-!
# Segments that stay away from the critical point

We work in the translated coordinate of Section 8. If the next image is
at least `e`, the distance from the critical point is at least `e^α`.
We keep half of this margin in reserve. Every interval containing a
point of `AvoidsBelow` stays in the regular region until its image has
grown by a definite amount.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c e x y a b : ℝ} {k d : ℕ}

theorem avoidsBelow_compact (hℓ : 1 < ℓ) (c e : ℝ) :
    IsCompact (AvoidsBelow ℓ c e) := by
  have he : AvoidsBelow ℓ c e =
      Icc 0 (M ℓ c) ∩ ⋂ j : ℕ, {x | e ≤ (T ℓ c)^[j] x} := by
    ext; simp [AvoidsBelow]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_T hℓ c).iterate j))

theorem noStrictReturn_compact (hℓ : 1 < ℓ) (c e : ℝ) :
    IsCompact (NoStrictReturn ℓ c e) := by
  have he : NoStrictReturn ℓ c e =
      Icc e (M ℓ c) ∩ ⋂ j : ℕ, ⋂ _ : 0 < j, {x | x ≤ (T ℓ c)^[j] x} := by
    ext; simp [NoStrictReturn]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_id ((continuous_T hℓ c).iterate j))

theorem noStrictReturn_subset (he : 0 < e) :
    NoStrictReturn ℓ c e ⊆ AvoidsBelow ℓ c e := by
  rintro x ⟨hx, h⟩
  refine ⟨⟨he.le.trans hx.1, hx.2⟩, ?_⟩
  rintro (_ | i)
  · exact hx.1
  · exact hx.1.trans (h _ (Nat.succ_pos i))

theorem avoidsBelow_invariant (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (e : ℝ) :
    MapsTo (T ℓ c) (AvoidsBelow ℓ c e) (AvoidsBelow ℓ c e) :=
  fun _ hx ↦ ⟨hc.invariant hℓ hx.1, fun i ↦ hx.2 (i+1)⟩

namespace Avoidance

/-- Half of the distance guaranteed by the lower bound on the next image. -/
def margin (ℓ e : ℝ) := e ^ alpha ℓ / 2

theorem margin_pos (ℓ : ℝ) (he : 0 < e) : 0 < margin ℓ e :=
  half_pos (Real.rpow_pos_of_pos he _)

/-- A fixed compact subset of the regularity domain. -/
def away (ℓ c e : ℝ) :=
  {x ∈ Icc 0 (M ℓ c) | margin ℓ e ≤ |x+c|}

/-- `k` successive inputs to the translated map lie in the regular region. -/
def Safe (ℓ c e x : ℝ) (k : ℕ) : Prop :=
  ∀ i < k, (T ℓ c)^[i] x ∈ away ℓ c e

theorem away_compact (ℓ c e : ℝ) : IsCompact (away ℓ c e) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_id.add continuous_const).abs)

theorem away_regular (he : 0 < e) (hx : x ∈ away ℓ c e) : x ≠ -c := by
  intro h
  have hpos := (margin_pos ℓ he).trans_le hx.2
  simp [h] at hpos

theorem T_pos_away (hℓ : 1 < ℓ) (hx : x ≠ -c) : 0 < T ℓ c x :=
  (T_nonneg _ _ _).lt_of_ne fun he ↦ hx (eq_neg_of_add_eq_zero_left
    ((T_eq_zero_iff hℓ).mp he.symm))

theorem Safe.regular (h : Safe ℓ c e x k) (hℓ : 1 < ℓ) (he : 0 < e) :
    Regular (T ℓ c) x k :=
  fun i hi ↦ T_deriv_ne hℓ (T_pos_away hℓ (away_regular he (h i hi)))

theorem Safe.mono (h : Safe ℓ c e x k) (hd : d ≤ k) : Safe ℓ c e x d :=
  fun i hi ↦ h i (hi.trans_le hd)

theorem Safe.tail (h : Safe ℓ c e x (k+1)) : Safe ℓ c e (T ℓ c x) k :=
  fun i hi ↦ h (i+1) (by omega)

theorem safe_of_lower (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hx : x ∈ Icc 0 (M ℓ c)) (h : ∀ i, 0 < i → i ≤ k → e ≤ (T ℓ c)^[i] x) :
    Safe ℓ c e x k := by
  intro i hi
  refine ⟨hc.orbit hℓ hx i, ?_⟩
  have hh := h (i+1) (Nat.succ_pos i) hi
  rw [iterate_succ_apply'] at hh
  rw [← T_root hℓ]
  exact (half_le_self (Real.rpow_nonneg he.le (alpha ℓ))).trans
    (Real.rpow_le_rpow he.le hh (alpha_pos hℓ).le)

theorem safe_of_avoids (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hx : x ∈ AvoidsBelow ℓ c e) (k : ℕ) : Safe ℓ c e x k :=
  safe_of_lower hℓ hc he hx.1 fun i _ _ ↦ hx.2 i

theorem safe_before_return (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hx : x ∈ Icc e (M ℓ c)) (h : FirstReturn (T ℓ c) x d) (hk : k < d) :
    Safe ℓ c e x k :=
  safe_of_lower hℓ hc he ⟨he.le.trans hx.1, hx.2⟩ fun i hi hle ↦
    hx.1.trans (h.above i hi (hle.trans_lt hk)).le

/-- Every periodic orbit avoiding the critical point is strictly positive.
In particular it is covered by the repulsion hypothesis in Section 5. -/
theorem repels_off_critical (hℓ : 1 < ℓ) (hr : RepelsPositive (T ℓ c)) :
    RepellingOn (T ℓ c) ({-c}ᶜ) := by
  intro x n hn he h
  apply hr x n hn he
  rintro (_ | i) hi
  · have hp := T_pos_away hℓ (show (T ℓ c)^[n-1] x ≠ -c from h _ (by omega))
    rw [← iterate_succ_apply' (T ℓ c), show (n-1).succ = n by omega, he] at hp
    exact hp
  · rw [iterate_succ_apply']
    exact T_pos_away hℓ (h _ (by omega))

theorem away_expansion (hℓ : 1 < ℓ) (hr : RepelsPositive (T ℓ c)) (he : 0 < e) :
    ExpansionOn (T ℓ c) (away ℓ c e) :=
  expansion_on_compact (continuous_T hℓ c) (U := ({-c} : Set ℝ)ᶜ)
    isClosed_singleton.isOpen_compl
    (fun _ hx ↦ (T_analyticAt ℓ c hx).contDiffAt.contDiffWithinAt)
    (fun _ hx ↦ T_deriv_ne hℓ (T_pos_away hℓ hx)) (fun _ hx ↦ T_schwarzian_neg hℓ c hx)
    (repels_off_critical hℓ hr) (away_compact ℓ c e) (fun _ hx ↦ away_regular he hx)

/-- Uniform inverse bounds with constants independent of the starting
point and the length of the segment. -/
structure Decay (ℓ c e : ℝ) where
  A : ℝ
  r : ℝ
  one_le : 1 ≤ A
  r_pos : 0 < r
  r_lt : r < 1
  bound : ∀ {x : ℝ} {k : ℕ}, Safe ℓ c e x k → |P (T ℓ c) x k| ≤ A * r ^ k

theorem Decay.A_pos (D : Decay ℓ c e) : 0 < D.A := zero_lt_one.trans_le D.one_le

theorem decay_exists (hℓ : 1 < ℓ) (hr : RepelsPositive (T ℓ c)) (he : 0 < e) :
    Nonempty (Decay ℓ c e) := by
  obtain ⟨A, r, hA, hr', h⟩ := away_expansion hℓ hr he
  have hpos : 0 < r := zero_lt_one.trans hr'
  refine ⟨⟨max 1 A⁻¹, r⁻¹, le_max_left _ _, inv_pos.mpr hpos,
    inv_lt_one_of_one_lt₀ hr', ?_⟩⟩
  intro x k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos'
  · simp
  have hlow := h x k hpos' hk
  have hh := (inv_le_inv₀ ((mul_pos hA (pow_pos hpos _)).trans_le hlow)
    (mul_pos hA (pow_pos hpos _))).mpr hlow
  rw [P, abs_inv, inv_pow]
  rw [mul_inv] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The last input of a finite return may approach the critical point.
The product with its image is controlled by the preceding regular steps. -/
theorem Decay.terminal (D : Decay ℓ c e) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hx : x ∈ Icc e (M ℓ c)) (h : FirstReturn (T ℓ c) x (k+1)) :
    |Py (T ℓ c) x (k+1)| ≤ alpha ℓ * (D.A * D.r ^ k) * (-c) := by
  rw [Py_succ hℓ, abs_mul, abs_mul, abs_of_pos (alpha_pos hℓ)]
  have hP := D.bound (safe_before_return hℓ hc he hx h (Nat.lt_succ_self k))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hP (alpha_pos hℓ).le)
    (hc.shift_bound hℓ (hc.orbit hℓ ⟨he.le.trans hx.1, hx.2⟩ k)) (abs_nonneg _)
      (mul_nonneg (alpha_pos hℓ).le ((abs_nonneg _).trans hP))

/-- Even a short interval cannot have all of its iterates in the
regular region. This is precisely the conclusion of Lemma 4.1 here. -/
theorem no_safe_interval (hℓ : 1 < ℓ) (hr : RepelsPositive (T ℓ c)) (he : 0 < e)
    (hab : a < b) (h : ∀ z ∈ Icc a b, ∀ k, Safe ℓ c e z k) : False := by
  obtain ⟨N, _, hN⟩ := small_intervals (continuous_T hℓ c) (U := ({-c} : Set ℝ)ᶜ)
    isClosed_singleton.isOpen_compl
    (fun _ hx ↦ (T_analyticAt ℓ c hx).contDiffAt.contDiffWithinAt)
    (fun _ hx ↦ T_deriv_ne hℓ (T_pos_away hℓ hx))
    (repels_off_critical hℓ hr) (away_compact ℓ c e) (fun _ hx ↦ away_regular he hx)
    (sub_pos.mpr hab)
  have hs := hN a b (by rw [uIcc_of_le hab.le]; exact fun z hz ↦ h z hz N)
  exact hs.not_ge (le_abs_self _)

/-- An interval meeting the avoiding set remains regular until one
of its points has separated from the distinguished point by the margin. -/
theorem safe_near (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (he : 0 < e)
    (hx : x ∈ AvoidsBelow ℓ c e) (hy : y ∈ Icc 0 (M ℓ c))
    (h : ∀ i < k, |(T ℓ c)^[i] y - (T ℓ c)^[i] x| < margin ℓ e) :
    Safe ℓ c e y k := by
  intro i hi
  refine ⟨hc.orbit hℓ hy i, ?_⟩
  have h₁ := hx.2 (i+1)
  rw [iterate_succ_apply'] at h₁
  have h₂ := Real.rpow_le_rpow he.le h₁ (alpha_pos hℓ).le
  rw [T_root hℓ] at h₂
  have h₃ := abs_sub_abs_le_abs_sub ((T ℓ c)^[i] x + c) ((T ℓ c)^[i] y + c)
  rw [add_sub_add_right_eq_sub, abs_sub_comm] at h₃
  have h₄ := h i hi
  unfold margin at *
  linarith

/-- First time at which the image is large enough to contain a gap
of controlled size. We need no regularity at the output of this step. -/
theorem separation_time (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (hab : a < b)
    (hI : Icc a b ⊆ Icc 0 (M ℓ c)) (hX : x ∈ AvoidsBelow ℓ c e) :
    ∃ k : ℕ, (∀ z ∈ Icc a b, Safe ℓ c e z k) ∧
      ∃ y ∈ Icc a b, margin ℓ e ≤ |(T ℓ c)^[k] y - (T ℓ c)^[k] x| := by
  classical
  have hex : ∃ k : ℕ, ∃ y ∈ Icc a b,
      margin ℓ e ≤ |(T ℓ c)^[k] y - (T ℓ c)^[k] x| := by
    by_contra! h
    exact no_safe_interval hℓ hr he hab fun z hz _ ↦
      safe_near hℓ hc he hX (hI hz) (fun i _ ↦ h i z hz)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro z hz
  apply safe_near hℓ hc he hX (hI hz)
  intro i hi
  exact lt_of_not_ge fun h ↦ Nat.find_min hex hi ⟨z, hz, h⟩

end Avoidance

/-- First assertion of Lemma 8.1. The avoiding set contains no
nondegenerate interval. -/
theorem avoidsBelow_gap (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) (hab : a < b) :
    ¬ Icc a b ⊆ AvoidsBelow ℓ c e :=
  fun h ↦ Avoidance.no_safe_interval hℓ hr he.1 hab fun _ hz ↦
    Avoidance.safe_of_avoids hℓ hc he.1 (h hz)

end RealPowers
