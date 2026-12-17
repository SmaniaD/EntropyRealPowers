import EntropyRealPowers.Neutral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The basin of an attracting periodic orbit

We work with the distance to the whole periodic orbit. This removes
the choice of a starting phase from the definition. To prove convergence
it suffices to find a positive iterate for which the orbit converges to
one point of the cycle. We also verify that the basin is open.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- For a periodic point this is the entire cycle, including its starting
point, independently of which period was used to describe it. -/
def cycleOrbit (f : ℝ → ℝ) (p : ℝ) : Set ℝ := range (fun j : ℕ ↦ f^[j] p)

/-- Basin of the orbit of `p`, using the distance to the orbit as in
Theorem 1.2. We use this definition only at periodic points. -/
def basin (f : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {x | Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) (cycleOrbit f p)) atTop (𝓝 0)}

/-- A point on an attracting cycle with a specified positive return
time. It is not necessary to choose the least return time. -/
structure Attracting (f : ℝ → ℝ) (p : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  periodic : f^[n] p = p
  multiplier : |deriv (f^[n]) p| < 1

variable {f : ℝ → ℝ} {p q x y ℓ c : ℝ} {n m : ℕ}

theorem cycleOrbit_nonempty (f : ℝ → ℝ) (p : ℝ) : (cycleOrbit f p).Nonempty :=
  ⟨p, 0, rfl⟩

theorem cycleOrbit_invariant (f : ℝ → ℝ) (p : ℝ) : MapsTo f (cycleOrbit f p) (cycleOrbit f p) := by
  rintro _ ⟨j, rfl⟩
  exact ⟨j+1, iterate_succ_apply' f j p⟩

theorem cycleOrbit_finite (hn : 0 < n) (hp : f^[n] p = p) : (cycleOrbit f p).Finite := by
  have he : IsPeriodicPt f n p := hp
  refine ((Set.finite_Iio n).image fun j ↦ f^[j] p).subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j % n, Nat.mod_lt j hn, he.iterate_mod_apply j⟩

/-- Convergence of the distance is unaffected by deleting any finite
initial segment of the orbit. -/
theorem iterate_mem_basin_iff (f : ℝ → ℝ) (p x : ℝ) (n : ℕ) :
    f^[n] x ∈ basin f p ↔ x ∈ basin f p := by
  simpa only [iterate_add_apply] using!
    (tendsto_add_atTop_iff_nat (f := fun k ↦ Metric.infDist (f^[k] x) (cycleOrbit f p))
      (l := 𝓝 0) n)

theorem cycleOrbit_subset_basin (f : ℝ → ℝ) (p : ℝ) : cycleOrbit f p ⊆ basin f p := by
  intro x hx
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
    (Metric.infDist_zero_of_mem ((cycleOrbit_invariant f p).iterate n hx)).symm)

/-- Combine the finitely many phases modulo `m` into a single limit. -/
theorem tendsto_of_phases {u : ℕ → ℝ} {a : ℝ} (hm : 0 < m)
    (h : ∀ i < m, Tendsto (fun j ↦ u (i + m*j)) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  apply tendsto_def.mpr
  intro V hV
  have he : ∀ᶠ j in atTop, ∀ i ∈ Set.Iio m, u (i + m*j) ∈ V :=
    (eventually_all_finite (Set.finite_Iio m)).mpr fun i hi ↦ (h i hi).eventually
      (eventually_mem_set.mpr hV)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (N*m)] with k hk
  have h' := hN (k / m) ((Nat.le_div_iff_mul_le hm).mpr hk) (k % m) (Nat.mod_lt k hm)
  rwa [Nat.mod_add_div] at h'

/-- A limit at one phase is enough, since all the remaining phases
have limits on the same cycle. -/
theorem mem_basin_of_iterate_limit (hf : Continuous f) (hm : 0 < m)
    (hq : q ∈ cycleOrbit f p)
    (h : Tendsto (fun j : ℕ ↦ (f^[m])^[j] x) atTop (𝓝 q)) :
    x ∈ basin f p := by
  apply tendsto_of_phases hm
  intro i _
  have hi := (cycleOrbit_invariant f p).iterate i hq
  have hlim := (Metric.continuous_infDist_pt (cycleOrbit f p)).continuousAt.tendsto.comp
    ((hf.iterate i).continuousAt.tendsto.comp h)
  simpa only [comp_def, iterate_add_apply, iterate_mul, Metric.infDist_zero_of_mem hi] using hlim

/-- Conversely, any subsequential limit of an orbit in the basin belongs
to the cycle, because the latter is finite. -/
theorem limit_mem_cycleOrbit (hn : 0 < n) (hp : f^[n] p = p) (hx : x ∈ basin f p)
    (hm : 0 < m) (h : Tendsto (fun j : ℕ ↦ (f^[m])^[j] x) atTop (𝓝 q)) :
    q ∈ cycleOrbit f p := by
  apply ((cycleOrbit_finite hn hp).isClosed.mem_iff_infDist_zero (cycleOrbit_nonempty _ _)).mpr
  have ht := (Metric.continuous_infDist_pt (cycleOrbit f p)).continuousAt.tendsto.comp h
  apply tendsto_nhds_unique ht
  simpa only [comp_def, iterate_mul] using
    (show Tendsto _ _ _ from hx).comp (tendsto_nat_left_mul hm)

/-- The multiplier does not depend on the chosen point of the cycle.
Split the product at time `j` and interchange its two factors. -/
theorem deriv_at_cycle (hf : Differentiable ℝ f) (hn : 0 < n)
    (hp : f^[n] p = p) (hq : q ∈ cycleOrbit f p) : deriv (f^[n]) q = deriv (f^[n]) p := by
  obtain ⟨i, rfl⟩ := hq
  have he : IsPeriodicPt f n p := hp
  let j := i % n
  have hj : j < n := Nat.mod_lt i hn
  have hr : f^[n-j] (f^[j] p) = p := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hp]
  have h₁ := deriv_iterate_add hf p j (n-j)
  have h₂ := deriv_iterate_add hf (f^[j] p) (n-j) j
  rw [Nat.add_sub_of_le hj.le] at h₁
  rw [Nat.sub_add_cancel hj.le, hr, mul_comm] at h₂
  change deriv (f^[n]) (f^[i] p) = _
  rw [← he.iterate_mod_apply i]
  exact h₂.trans h₁.symm

theorem Attracting.at_cycle (h : Attracting f p n) (hf : Differentiable ℝ f)
    (hq : q ∈ cycleOrbit f p) : Attracting f q n := by
  refine ⟨h.pos, ?_, by rw [deriv_at_cycle hf h.pos h.periodic hq]; exact h.multiplier⟩
  obtain ⟨i, rfl⟩ := hq
  exact (show IsPeriodicPt f n p from h.periodic).apply_iterate i

/-- The derivative at the fixed point supplies a one-point contraction
estimate. It is enough to compare each point to the fixed point. -/
theorem local_contraction (hf : DifferentiableAt ℝ f p) (hp : f p = p)
    (hd : |deriv f p| < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ y in 𝓝 p, |f y - p| ≤ b * |y - p| := by
  obtain ⟨b, hb, hb'⟩ := exists_between hd
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).abs
  have h := eventually_nhdsWithin_iff.mp (ht.eventually_lt_const hb)
  refine ⟨b, (abs_nonneg _).trans_lt hb, hb', ?_⟩
  filter_upwards [h] with y hy
  by_cases he : y = p
  · simp [he, hp]
  have h' := hy he
  rw [slope_def_field, hp, abs_div, div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))] at h'
  exact h'.le

theorem attracts_neighborhood (hf : DifferentiableAt ℝ f p) (hp : f p = p)
    (hd : |deriv f p| < 1) :
    ∀ᶠ y in 𝓝 p, Tendsto (fun k : ℕ ↦ f^[k] y) atTop (𝓝 p) := by
  obtain ⟨b, hb, hb', h⟩ := local_contraction hf hp hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds p hr] with y hy
  have he (k : ℕ) : dist (f^[k] y) p ≤ b ^ k * dist y p := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : f^[k] y ∈ Metric.ball p r := by
        rw [Metric.mem_ball]
        have hpow : b ^ k ≤ 1 := pow_le_one₀ hb.le hb'.le
        exact ih.trans_lt ((mul_le_of_le_one_left dist_nonneg hpow).trans_lt
          (Metric.mem_ball.mp hy))
      have hs : dist (f (f^[k] y)) p ≤ b * dist (f^[k] y) p := by
        rw [Real.dist_eq, Real.dist_eq]
        exact hball hmem
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_left ih hb.le)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').mul_const (dist y p)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ dist_nonneg) he

/-- The basin is open. A small neighborhood of the finite cycle lies in
the basin by the one-point contraction estimate. Every orbit in the basin
eventually enters this neighborhood. -/
theorem Attracting.isOpen_basin (h : Attracting f p n) (hf : Differentiable ℝ f) :
    IsOpen (basin f p) := by
  have hsub : cycleOrbit f p ⊆ interior (basin f p) := by
    intro q hq
    have hq' := h.at_cycle hf hq
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [attracts_neighborhood (hf.iterate n q) hq'.periodic hq'.multiplier] with y hy
    exact mem_basin_of_iterate_limit hf.continuous h.pos hq hy
  obtain ⟨r, hr, hnear⟩ := (cycleOrbit_finite h.pos h.periodic).isCompact
    |>.exists_thickening_subset_open isOpen_interior hsub
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨j, hj⟩ := ((show Tendsto _ _ _ from hx).eventually_lt_const hr).exists
  have hin := hnear ((Metric.mem_thickening_iff_infDist_lt (cycleOrbit_nonempty f p)).mpr hj)
  filter_upwards [(hf.continuous.iterate j).continuousAt.eventually
    (isOpen_interior.eventually_mem hin)] with y hy
  exact (iterate_mem_basin_iff f p y j).mp (interior_subset hy)

/-- The critical point belongs to the basin of every attracting cycle.
In fact the same conclusion about convergence holds for neutral cycles. -/
theorem zero_mem_basin_of_nonrepelling (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : (family ℓ c)^[n] p = p) (hd : |deriv ((family ℓ c)^[n]) p| ≤ 1) :
    0 ∈ basin (family ℓ c) p := by
  obtain ⟨j, _, hlim⟩ := critical_attraction hℓ hn hp hd
  exact mem_basin_of_iterate_limit (continuous_family hℓ c) (by omega)
    ⟨j, rfl⟩ hlim

theorem Attracting.zero_mem_basin (h : Attracting (family ℓ c) p n) (hℓ : 1 < ℓ) :
    0 ∈ basin (family ℓ c) p :=
  zero_mem_basin_of_nonrepelling hℓ h.pos h.periodic h.multiplier.le

end RealPowers
