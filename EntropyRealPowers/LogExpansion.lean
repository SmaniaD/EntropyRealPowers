import EntropyRealPowers.ReturnRegular
import EntropyRealPowers.SchwarzianMinimum

/-!
# Expansion in logarithmic coordinates (Proposition 6.1)

For a prescribed time d we work on the closure of the open set of
strict returns with nonzero endpoint. The product with the endpoint is
continuous there, even at a critical landing. At every positive boundary
point the desired inequality is strict. The estimate at the origin may
be an equality, so we first show nonnegativity everywhere, then exclude
a zero in the open set by the same local argument.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c s x : ℝ} {d n m : ℕ}

/-- A regular iterate has negative Schwarzian derivative. -/
theorem Regular.T_schwarzian (h : Regular (T ℓ c) x n) (hℓ : 1 < ℓ) (hn : 0 < n) :
    ContDiffAt ℝ 3 ((T ℓ c)^[n]) x ∧ deriv ((T ℓ c)^[n]) x ≠ 0 ∧
    schwarzian ((T ℓ c)^[n]) x < 0 := by
  apply schwarzian_iterate_neg hn
  intro i hi
  have he : (T ℓ c)^[i] x ≠ -c := fun e ↦
    h i hi (by rw [e, T_deriv_zero hℓ])
  exact ⟨(T_analyticAt ℓ c he).contDiffAt, h i hi, T_schwarzian_neg hℓ c he⟩

/-- The open set is defined for a fixed time. No continuity of the
integer-valued return time will be assumed at its boundary. -/
def strictRegion (ℓ c : ℝ) (d : ℕ) : Set ℝ :=
  {x | x ∈ Ioo 0 (M ℓ c) ∧ 0 < (T ℓ c)^[d] x ∧ (T ℓ c)^[d] x < x ∧
    ∀ i, 0 < i → i < d → x < (T ℓ c)^[i] x}

theorem strictRegion_open (hℓ : 1 < ℓ) (c : ℝ) (d : ℕ) :
    IsOpen (strictRegion ℓ c d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hy,hl,hi⟩
  have hf := continuous_T hℓ c
  have ha : ∀ᶠ u in 𝓝 x, ∀ i ∈ Ioo 0 d, u < (T ℓ c)^[i] u := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro i hi'
    exact continuousAt_id.eventually_lt (hf.iterate i).continuousAt (hi i hi'.1 hi'.2)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, (hf.iterate d).continuousAt.eventually
    (lt_mem_nhds hy), (hf.iterate d).continuousAt.eventually_lt continuousAt_id hl, ha]
    with u hu hu' hu'' h
  exact ⟨hu,hu',hu'',fun i a b ↦ h i ⟨a,b⟩⟩

theorem strictRegion_subset (ℓ c : ℝ) (d : ℕ) :
    closure (strictRegion ℓ c d) ⊆ Icc 0 (M ℓ c) :=
  closure_minimal (fun _ hx ↦ Ioo_subset_Icc_self hx.1) isClosed_Icc

theorem strictRegion_terminal (hℓ : 1 < ℓ) (hx : x ∈ closure (strictRegion ℓ c d)) :
    (T ℓ c)^[d] x ≤ x :=
  closure_minimal (s := strictRegion ℓ c d) (fun _ hu ↦ hu.2.2.1.le)
    (isClosed_le ((continuous_T hℓ c).iterate d) continuous_id) hx

theorem strictRegion_intermediate (hℓ : 1 < ℓ) (hx : x ∈ closure (strictRegion ℓ c d))
    {i : ℕ} (hi : 0 < i) (hid : i < d) : x ≤ (T ℓ c)^[i] x :=
  closure_minimal (s := strictRegion ℓ c d) (fun _ hu ↦ (hu.2.2.2 i hi hid).le)
    (isClosed_le continuous_id ((continuous_T hℓ c).iterate i)) hx

/-- At zero, a previous critical return would have derivative zero.
Immediately to the right it would then be a strict return, which is
incompatible with the prescribed time d. -/
theorem strictRegion_positive (hℓ : 1 < ℓ) (hx : x ∈ closure (strictRegion ℓ c d))
    {i : ℕ} (hi : 0 < i) (hid : i < d) : 0 < (T ℓ c)^[i] x := by
  have hn := (strictRegion_subset ℓ c d hx).1
  rcases hn.eq_or_lt with he | hp
  · subst x
    refine (T_iterate_nonneg ℓ c 0 hi).lt_of_ne ?_
    intro he
    have hd := ((T_differentiable hℓ c).iterate i 0).hasDerivAt
    rw [T_deriv_of_hit hℓ hi he.symm] at hd
    have hlt := right_of_increasing_zero (f := fun u ↦ u - (T ℓ c)^[i] u)
      (sub_eq_zero.mpr he) ((hasDerivAt_id' _).sub hd) (by norm_num)
    obtain ⟨u, hu, hu'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
      (eventually_nhdsWithin_iff.mp hlt)).exists
    exact (hu.2.2.2 i hi hid).not_ge (sub_pos.mp (hu' hu.1.1)).le
  · exact hp.trans_le (strictRegion_intermediate hℓ hx hi hid)

theorem strictRegion_continuous (hℓ : 1 < ℓ) (hd : 0 < d) (c : ℝ) :
    ContinuousOn (fun x ↦ x - |Py (T ℓ c) x d|) (closure (strictRegion ℓ c d)) := by
  cases d with
  | zero => omega
  | succ n =>
    intro x hx
    have hreg : Regular (T ℓ c) x n := T_regular hℓ fun i hi hle ↦
      strictRegion_positive hℓ hx hi (Nat.lt_succ_of_le hle)
    exact (continuousAt_id.sub (Py_hasDerivAt hℓ hreg).continuousAt.abs).continuousWithinAt

theorem strictRegion_no_min (hℓ : 1 < ℓ) (hd : 0 < d) (hx : x ∈ strictRegion ℓ c d) :
    ¬ IsLocalMin (fun u ↦ u - |Py (T ℓ c) u d|) x := by
  have hr : FirstReturn (T ℓ c) x d := ⟨hd,hx.2.2.1.le,hx.2.2.2⟩
  obtain ⟨hf,hne,hs⟩ := (hr.regular_of_pos hℓ hx.2.1).T_schwarzian hℓ hd
  have he : (fun u ↦ Py (T ℓ c) u d) = recipLogDeriv ((T ℓ c)^[d]) := by
    ext u
    rw [Py, P, recipLogDeriv, div_eq_mul_inv, mul_comm]
  simp_rw [show ∀ u, Py (T ℓ c) u d = recipLogDeriv ((T ℓ c)^[d]) u from congrFun he]
  exact schwarzian_no_min hf hne hs hx.2.1.ne'

/-- Repulsion gives the desired inequality at any positive periodic
return, even if the length is a multiple of the least period. -/
theorem RepelsPositive.cycle_bound {f : ℝ → ℝ} (h : RepelsPositive f)
    (hd : 0 < d) (he : f^[d] x = x) (hx : 0 < x)
    (hpos : ∀ i < d, 0 < f^[i] x) : |Py f x d| < x := by
  have hr := h x d hd he hpos
  rw [Py, P, he, abs_mul, abs_inv, abs_of_pos hx]
  exact mul_lt_of_lt_one_left hx (inv_lt_one_of_one_lt₀ hr)

/-- At and beyond the right endpoint a single inverse step suffices. -/
theorem InteriorParam.one_step_bound (hc : InteriorParam ℓ c) (hℓ : 1 < ℓ)
    (hx : M ℓ c ≤ x) : |Py (T ℓ c) x 1| < x := by
  have hz : 0 < x+c := by linarith [hc.lt_M hℓ]
  rw [Py_succ hℓ, P_zero, iterate_zero_apply, mul_one, abs_mul,
    abs_of_pos (alpha_pos hℓ), abs_of_pos hz]
  exact (mul_lt_of_lt_one_left hz (alpha_lt_one hℓ)).trans
    (add_lt_of_neg_right x hc.neg)

/-- A strict return in the closure has no intermediate equality. If it
did, the end of the segment would coincide with an intermediate point. -/
theorem strictRegion_above (hℓ : 1 < ℓ) (hx : x ∈ closure (strictRegion ℓ c d))
    (hy : (T ℓ c)^[d] x < x) (i : ℕ) (hi : 0 < i) (hid : i < d) :
    x < (T ℓ c)^[i] x := by
  apply (strictRegion_intermediate hℓ hx hi hid).lt_of_ne
  intro he
  have hle := strictRegion_intermediate hℓ hx (i := d-i) (by omega) (by omega)
  have he' : (T ℓ c)^[d] x = (T ℓ c)^[d-i] x := by
    calc
      _ = (T ℓ c)^[d-i] ((T ℓ c)^[i] x) := by
        rw [← iterate_add_apply, Nat.sub_add_cancel hid.le]
      _ = _ := by rw [← he]
  exact hy.not_ge (he'.symm ▸ hle)

theorem strictRegion_boundary (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hd : 0 < d)
    (hx : x ∈ closure (strictRegion ℓ c d)) (hout : x ∉ strictRegion ℓ c d) :
    0 ≤ x - |Py (T ℓ c) x d| := by
  have hs := strictRegion_subset ℓ c d hx
  have he := strictRegion_terminal hℓ hx
  rw [sub_nonneg]
  rcases (T_iterate_nonneg ℓ c x hd).eq_or_lt with hy | hy
  · rw [Py_zero_of_hit hy.symm, abs_zero]
    exact hs.1
  have hpos := hy.trans_le he
  rcases he.eq_or_lt with hsame | hlt
  · apply (hr.cycle_bound hd hsame hpos _).le
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact hpos
    · exact strictRegion_positive hℓ hx hi' hi
  have ha := strictRegion_above hℓ hx hlt
  have hM : x = M ℓ c := hs.2.eq_of_not_lt
    (fun hsmall ↦ hout ⟨⟨hpos,hsmall⟩,hy,hlt,ha⟩)
  have hd1 : d = 1 := by
    by_contra hn
    have hlt' := ha 1 Nat.one_pos (by omega)
    exact hlt'.not_ge (hM ▸ hc.M_return hℓ |>.last)
  rw [hd1]
  exact (hc.one_step_bound hℓ hM.ge).le

/-- A minimum on the closure must occur at a boundary point. There the
value is nonnegative. Equality inside would itself be a local minimum. -/
theorem positive_of_boundary {U : Set ℝ} {F : ℝ → ℝ}
    (ho : IsOpen U) (hk : IsCompact (closure U)) (hf : ContinuousOn F (closure U))
    (hb : ∀ x ∈ closure U, x ∉ U → 0 ≤ F x) (hm : ∀ x ∈ U, ¬ IsLocalMin F x)
    (hx : x ∈ U) : 0 < F x := by
  obtain ⟨u, hu, hmin⟩ := hk.exists_isMinOn ⟨x, subset_closure hx⟩ hf
  have hmem : ∀ v ∈ U, closure U ∈ 𝓝 v :=
    fun v hv ↦ mem_of_superset (ho.mem_nhds hv) subset_closure
  have hout : u ∉ U := fun h ↦ hm u h (hmin.isLocalMin (hmem u h))
  have hle : ∀ z ∈ closure U, 0 ≤ F z := fun z hz ↦ (hb u hu hout).trans (hmin hz)
  by_contra! he
  have hmin' : IsMinOn F (closure U) x := fun z hz ↦ he.trans (hle z hz)
  exact hm x hx (hmin'.isLocalMin (hmem x hx))

theorem strictRegion_bound (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hd : 0 < d) (hx : x ∈ strictRegion ℓ c d) :
    |Py (T ℓ c) x d| < x := by
  apply sub_pos.mp
  exact positive_of_boundary (F := fun u ↦ u - |Py (T ℓ c) u d|)
    (strictRegion_open hℓ c d)
    (isCompact_Icc.of_isClosed_subset isClosed_closure (strictRegion_subset ℓ c d))
    (strictRegion_continuous hℓ hd c) (fun _ ↦ strictRegion_boundary hℓ hc hr hd)
    (fun _ ↦ strictRegion_no_min hℓ hd) hx

/-- Proposition 6.1 at a first return. A critical endpoint contributes
zero. A periodic endpoint is handled by repulsion. -/
theorem firstReturn_expansion (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : s ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) s d) : |Py (T ℓ c) s d| < s := by
  rcases hs.2.eq_or_lt with he | he
  · subst s
    rw [h.unique (hc.M_return hℓ)]
    exact hc.one_step_bound hℓ le_rfl
  rcases (T_iterate_nonneg ℓ c s h.time_pos).eq_or_lt with hy | hy
  · rw [Py_zero_of_hit hy.symm, abs_zero]
    exact hs.1
  rcases h.last.eq_or_lt with heq | hlt
  · apply hr.cycle_bound h.time_pos heq hs.1
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact hs.1
    · exact hs.1.trans (h.above i hp hi)
  exact strictRegion_bound hℓ hc hr h.time_pos ⟨⟨hs.1,he⟩,hy,hlt,h.above⟩

/-- If the last point is at or below the start, a first return occurs
no later than the prescribed time. -/
theorem exists_firstReturn {f : ℝ → ℝ} (hn : 0 < n) (hy : f^[n] x ≤ x) :
    ∃ d ≤ n, FirstReturn f x d := by
  have h : ∃ i : ℕ, 0 < i ∧ f^[i] x ≤ x := ⟨n,hn,hy⟩
  exact ⟨Nat.find h, Nat.find_min' h ⟨hn,hy⟩, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hi hi' ↦ lt_of_not_ge fun he ↦ Nat.find_min h hi' ⟨hi,he⟩⟩

/-- Proposition 6.1 for a segment ending below its intermediate points.
As long as the current point is beyond M we take just one step.
Otherwise we cut at its first return. Both operations strictly decrease
the length, and the signed products multiply at the cut. -/
theorem log_expansion (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hn : 0 < n) (hy : 0 < (T ℓ c)^[n] x)
    (hle : (T ℓ c)^[n] x ≤ x)
    (ha : ∀ i, 0 < i → i < n → (T ℓ c)^[n] x < (T ℓ c)^[i] x) :
    |Py (T ℓ c) x n| < x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have cut : ∃ i, 0 < i ∧ i ≤ n ∧ |Py (T ℓ c) x i| < x := by
      rcases le_total (M ℓ c) x with hm | hm
      · exact ⟨1, Nat.one_pos, hn, hc.one_step_bound hℓ hm⟩
      obtain ⟨i, hi, hret⟩ := exists_firstReturn hn hle
      exact ⟨i, hret.time_pos, hi,
        firstReturn_expansion hℓ hc hr ⟨hy.trans_le hle,hm⟩ hret⟩
    obtain ⟨i, hi, hin, hcut⟩ := cut
    rcases hin.eq_or_lt with rfl | hlt
    · exact hcut
    let z := (T ℓ c)^[i] x
    have he : (T ℓ c)^[n-i] z = (T ℓ c)^[n] x := by
      rw [show z = (T ℓ c)^[i] x from rfl, ← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    have htail : |Py (T ℓ c) z (n-i)| < z := by
      apply ih (n-i) (by omega) (by omega)
      · rwa [he]
      · rw [he]
        exact (ha i hi hlt).le
      · intro k hk hki
        rw [he, show z = (T ℓ c)^[i] x from rfl, ← iterate_add_apply]
        exact ha _ (by omega) (by omega)
    have hsplit : Py (T ℓ c) x n = P (T ℓ c) x i * Py (T ℓ c) z (n-i) := by
      simpa only [Nat.add_sub_of_le hlt.le] using Py_add (T_differentiable hℓ c) x i (n-i)
    rw [hsplit, abs_mul]
    rw [Py, abs_mul, abs_of_pos (hy.trans (ha i hi hlt))] at hcut
    exact (mul_le_mul_of_nonneg_left htail.le (abs_nonneg _)).trans_lt hcut

/-- The numerator and denominator of the quotient will be compared
without changing the direction of inequalities. -/
theorem L_bounds (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : s ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) s d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < L (T ℓ c) s d t ∧ L (T ℓ c) s d t < 2 * s := by
  have he := firstReturn_expansion hℓ hc hr hs h
  have hb : |t^d * Py (T ℓ c) s d| < s := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans_lt he
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hb
  exact ⟨sub_pos.mpr h₂, by unfold L; linarith⟩

end RealPowers
