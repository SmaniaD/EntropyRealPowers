import EntropyRealPowers.LapVisits
import EntropyRealPowers.Critical

/-!
# Calculations in the reading guide

These examples use the definitions in the proof of the article. They can
be read in the order of the four statements. For the two admissible
distances at a single parameter see also `Examples.two_distances` and
`Examples.short_distances` in `ShortOrbits.lean`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Examples

variable {ℓ c : ℝ}

/-- At c = 0 a point mapping to zero must itself be zero. Hence no
point can reach it for the first time after a positive number of steps. -/
theorem no_later_visit_at_zero (ℓ : ℝ) (j : ℕ) :
    firstVisits ℓ 0 (K ℓ 0) (j+1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h := hx.2.hit
  rw [iterate_succ_apply', family, add_zero] at h
  have hne := hx.2.avoids j (Nat.lt_succ_self j)
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) ℓ).ne' h

/-- Theorem 1.1, page 3. For every positive time the only contribution
to the sum counting cuts is the visit at time zero. -/
theorem two_laps_at_zero (hℓ : 1 < ℓ) :
    K ℓ 0 = Icc (-1) 1 ∧
    ∀ n : ℕ, 0 < n → lapCount (family ℓ 0) (K ℓ 0) n = 2 := by
  have hK := K_eq_interval hℓ (neg_nonpos.mpr (aStar_pos hℓ).le)
    (cusp_lt_one hℓ).le (by simp [fixedHeight])
  have hz : 0 ∈ K ℓ 0 := by rw [hK]; norm_num
  refine ⟨hK, fun n hn ↦ ?_⟩
  rw [lapCount_K_eq hℓ hz, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn),
    firstVisitCount_zero hz]
  intro j _ hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [firstVisitCount, no_later_visit_at_zero ℓ, ncard_empty]

/-- Theorem 1.2, page 5. The minimum of x² + 1 − x is 3/4. Thus
every step gives an increment of at least 3/4 and the orbit escapes. -/
theorem escape_at_one :
    (∀ n : ℕ, 3 * (n : ℝ) / 4 ≤ (family 2 1)^[n] 0) ∧
    Tendsto (fun n ↦ (family 2 1)^[n] 0) atTop atTop := by
  have hstep (y : ℝ) : y + 3/4 ≤ y ^ (2 : ℝ) + 1 := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (y - 1/2)]
  refine ⟨?_, escape_of_increment (d := 3/4) (by norm_num) (fun y _ ↦ hstep y)⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', family, Nat.cast_succ]
    linarith [hstep |(family 2 1)^[n] 0|, le_abs_self ((family 2 1)^[n] 0)]

/-- Theorem 1.2, page 6. For c = −3 the quadratic critical orbit
escapes, but the larger fixed point gives a bounded orbit. This is an
example where expansion in the escape case has a nonempty domain. -/
theorem escape_with_fixed_point :
    Tendsto (fun n ↦ (family 2 (-3))^[n] 0) atTop atTop ∧
    family 2 (-3) ((1 + Real.sqrt 13) / 2) = (1 + Real.sqrt 13) / 2 ∧
    (1 + Real.sqrt 13) / 2 ∈ K 2 (-3) := by
  have hfix : family 2 (-3) ((1 + Real.sqrt 13) / 2) = (1 + Real.sqrt 13) / 2 := by
    rw [family, Real.rpow_two, sq_abs]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  refine ⟨escape_of_not_mem_K (by norm_num) ?_, hfix,
    periodic_pt_mem_K 2 (-3) (n := 1) (by norm_num) hfix⟩
  intro h
  have hleft := ((zero_mem_K_iff (by norm_num : (1 : ℝ) < 2) _).mp h).1
  norm_num [aStar] at hleft

/-- Theorem 1.3, page 8. Both derivatives are negative at period two.
Their quotient is the value at one of the polynomial in the last line. -/
theorem derivatives_at_minus_one (hℓ : 1 < ℓ) :
    deriv (family ℓ (-1)) (-1) = -ℓ ∧
    deriv (fun u ↦ (family ℓ u)^[2] 0) (-1) = 1-ℓ ∧
    ∀ t : ℝ, C (family ℓ (-1)) (-1) 2 t = 1 - t / ℓ := by
  have hsp : deriv (family ℓ (-1)) (-1) = -ℓ := by simp [family_deriv hℓ]
  refine ⟨hsp, ?_, fun t ↦ ?_⟩
  · have hh : FirstHit (family ℓ (-1)) (-1) 1 := by
      refine ⟨by simp [family], fun i hi ↦ ?_⟩
      rw [show i = 0 by omega]
      simp
    have he := critical_ratio hℓ hh
    rw [iterate_one, hsp, period_two_sum hℓ, alpha, mul_one] at he
    have hn := (order_pos hℓ).ne'
    rw [(div_eq_iff (neg_ne_zero.mpr hn)).mp he]
    field_simp
    ring
  · rw [period_two_sum hℓ, alpha, div_eq_mul_inv, mul_comm ℓ⁻¹]

/-- Theorem 1.4, page 10. Small admissible distances can be chosen
with depth larger than any prescribed integer. This implication uses
only finiteness of first visits, so the small-distance assertion can be
read independently of the argument proving it. -/
theorem small_preimages_iff_deep (hℓ : 1 < ℓ) :
    SmallPreimages ℓ c ↔ ∀ (ε : ℝ), 0 < ε → ∀ D : ℕ,
      ∃ s d, Preimage ℓ c s d ∧ s < ε ∧ D < d := by
  constructor
  · intro h ε hε D
    -- Record all possible starting points with first visit at time at most D.
    let F := ⋃ i ∈ Iic D, firstVisits ℓ c univ i
    have hf : F.Finite := (finite_Iic D).biUnion fun i _ ↦ firstVisits_finite hℓ c _ i
    -- A finite set has a gap immediately to the right of the critical value.
    obtain ⟨r,hr,hgap⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ F, c < x → r ≤ x-c := by
      by_cases hn : (F ∩ Ioi c).Nonempty
      · obtain ⟨x,hx,hl⟩ := (hf.inter_of_left _).isCompact.exists_isLeast hn
        exact ⟨x-c, sub_pos.mpr hx.2, fun y hy hcy ↦ sub_le_sub_right (hl ⟨hy,hcy⟩) c⟩
      · exact ⟨1, one_pos, fun x hx hcx ↦ (hn ⟨x,hx,hcx⟩).elim⟩
    obtain ⟨s,d,hp,hs⟩ := h (min ε r) (lt_min hε hr)
    refine ⟨s,d,hp,hs.trans_le (min_le_left _ _),?_⟩
    by_contra! hle
    cases d with
    | zero => exact (Nat.lt_irrefl _ hp.time_pos).elim
    | succ j =>
      have hm : s + c ∈ F := mem_biUnion (show j ∈ Iic D from by
        change j ≤ D
        omega) ⟨mem_univ _, hp.firstHit hℓ⟩
      have hg := hgap _ hm (lt_add_of_pos_left c hp.pos)
      rw [add_sub_cancel_right] at hg
      exact (hs.trans_le (min_le_right _ _)).not_ge hg
  · intro h ε hε
    obtain ⟨s,d,hp,hs,_⟩ := h ε hε 0
    exact ⟨s,d,hp,hs⟩

/-- Theorem 1.4, page 11. The bound controls the derivative of the
power. Since the initial distance is positive, it also determines the
sign of the derivative of the distance itself. -/
theorem distance_deriv_neg (hℓ : 1 < ℓ) {x : ℝ → ℝ}
    (hx : AnalyticAt ℝ x c) (hs : c < x c)
    (hb : eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun u ↦ (x u - u) ^ eta ℓ) c) :
    deriv (fun u ↦ x u - u) c < 0 := by
  have hd : HasDerivAt (fun u ↦ x u - u) (deriv x c - 1) c :=
    hx.differentiableAt.hasDerivAt.sub (hasDerivAt_id' c)
  have hp := hd.rpow_const (p := eta ℓ) (Or.inl (sub_pos.mpr hs).ne')
  have hn := (speed_constant_pos hℓ).trans_le hb
  rw [hp.deriv, neg_pos, mul_assoc] at hn
  rw [hd.deriv]
  exact neg_of_mul_neg_left hn (mul_pos (eta_pos hℓ)
    (Real.rpow_pos_of_pos (sub_pos.mpr hs) _)).le

end RealPowers.Examples
