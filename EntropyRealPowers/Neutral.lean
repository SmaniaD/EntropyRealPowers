import EntropyRealPowers.NeutralLocal

/-!
# Local finiteness at fixed period

We finish Lemma 3.3. Periodic points are uniformly bounded on compact
parameter intervals. This allows us to lift accumulation on the parameter
axis to accumulation in the plane and use the local analytic result.
Connectedness then rules out accumulation altogether.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {a ℓ c x : ℝ} {n : ℕ}

/-- The parameter enters additively, so the spatial derivative does not
depend on it. This is useful at the critical point when the order is below
two and the formula containing `|x|^(ℓ-2)` has a singular factor. -/
theorem continuous_orbit_deriv {X : Type*} [TopologicalSpace X] (hℓ : 1 < ℓ)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    Continuous fun t ↦ deriv ((family ℓ (u t))^[n]) (v t) := by
  induction n with
  | zero => simpa using (continuous_const (X := X) (y := (1 : ℝ)))
  | succ n ih =>
    have hd := (family_smooth_one hℓ 0).continuous_deriv le_rfl
    have h := ih.fun_mul (hd.comp (continuous_orbit hℓ hu hv n))
    simpa only [deriv_iterate_succ (family_differentiable hℓ _), family_deriv hℓ, comp_apply]
      using h

namespace Neutral

/-- We work on a bounded parameter interval around `a`. The escape
radius from Section 2 bounds every point of every periodic orbit there. -/
theorem lift_accumulation (hℓ : 1 < ℓ) (hn : 0 < n)
    (h : ∃ᶠ c in 𝓝[≠] a, c ∈ multiple ℓ n) :
    ∃ x, deriv ((family ℓ a)^[n]) x = 1 ∧
      ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ (family ℓ z.1)^[n] z.2 = z.2 ∧
        deriv ((family ℓ z.1)^[n]) z.2 = 1 := by
  let R := aStar ℓ + (|a| + 1)
  have hnear : ∀ᶠ c in 𝓝 a, |c| < |a| + 1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  have hcl : a ∈ closure {c | (c ∈ multiple ℓ n ∧ c ≠ a) ∧ |c| < |a| + 1} :=
    mem_closure_iff_frequently.mpr ((frequently_nhdsWithin_iff.mp h).and_eventually hnear)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose v hv hv' using (fun i ↦ (hu i).1.1)
  have hb (i : ℕ) : v i ∈ Icc (-R) R := by
    have hK := periodic_pt_mem_K _ _ hn (hv i)
    have hbound : |v i| < aStar ℓ + |u i| :=
      lt_of_not_ge fun hle ↦ not_mem_K_of_escape (escape_of_radius hℓ hle) hK
    exact abs_le.mp (hbound.le.trans (add_le_add_right (hu i).2.le _))
  obtain ⟨x, _, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq hb
  have ht := (hlim.comp hφ.tendsto_atTop).prodMk_nhds hx
  have hfreq : ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ (family ℓ z.1)^[n] z.2 = z.2 ∧
      deriv ((family ℓ z.1)^[n]) z.2 = 1 :=
    ht.frequently (Frequently.of_forall fun i ↦ ⟨(hu (φ i)).1.2, hv _, hv' _⟩)
  refine ⟨x, ?_, hfreq⟩
  have hc := continuous_orbit_deriv hℓ continuous_fst continuous_snd n
  exact (isClosed_eq hc (continuous_const (y := (1 : ℝ)))).closure_subset (a := (a,x))
    (mem_closure_iff_frequently.mpr (hfreq.mono fun _ hz ↦ hz.2.2))

theorem accumulation_interior (hℓ : 1 < ℓ) (hn : 0 < n)
    (h : ∃ᶠ c in 𝓝[≠] a, c ∈ multiple ℓ n) : a ∈ interior (multiple ℓ n) := by
  obtain ⟨x, hd, hf⟩ := lift_accumulation hℓ hn h
  exact mem_interior_iff_mem_nhds.mpr (multiple_persists hℓ hn hd hf)

/-- Every accumulation point is interior. Hence the interior is closed
as well as open. A parameter above `cPlus` rules out the entire line. -/
theorem no_accumulation (hℓ : 1 < ℓ) (hn : 0 < n) (a : ℝ) :
    ¬ ∃ᶠ c in 𝓝[≠] a, c ∈ multiple ℓ n := by
  have hcl : IsClosed (interior (multiple ℓ n)) := by
    rw [isClosed_iff_frequently]
    intro c hc
    by_cases h : c ∈ interior (multiple ℓ n)
    · exact h
    exact accumulation_interior hℓ hn (frequently_nhdsWithin_iff.mpr
      (hc.mono fun t ht ↦ ⟨interior_subset ht, fun he ↦ h ((show t = c from he) ▸ ht)⟩))
  intro h
  have hco : IsClopen (interior (multiple ℓ n)) := ⟨hcl, isOpen_interior⟩
  have hall := hco.eq_univ ⟨a, accumulation_interior hℓ hn h⟩
  have hi : cPlus ℓ + 1 ∈ interior (multiple ℓ n) := by rw [hall]; exact mem_univ _
  obtain ⟨y, hy, _⟩ := interior_subset hi
  have hK := periodic_pt_mem_K _ _ hn hy
  rw [K_empty_of_gt_cPlus hℓ (lt_add_one _)] at hK
  exact hK

/-- A compact set contains only finitely many parameters admitting a
point fixed by the given iterate with multiplier one. -/
theorem multiple_finite (hℓ : 1 < ℓ) (hn : 0 < n) {L : Set ℝ} (hL : IsCompact L) :
    (multiple ℓ n ∩ L).Finite := by
  by_contra hi
  obtain ⟨a, _, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hL inter_subset_right
  have hf : ∃ᶠ c in 𝓝[≠] a, c ∈ multiple ℓ n ∩ L := frequently_iff_neBot.mpr ha
  exact no_accumulation hℓ hn a (hf.mono fun _ hc ↦ hc.1)

end Neutral

/-- A fixed point of the indicated iterate has multiplier of absolute
value one. The two signs are distinguished only until we double the
period. -/
def NeutralAt (ℓ c : ℝ) (n : ℕ) : Prop :=
  ∃ x, (family ℓ c)^[n] x = x ∧ |deriv ((family ℓ c)^[n]) x| = 1

/-- Existence of a neutral periodic orbit of some positive period. -/
def NeutralParameter (ℓ c : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ NeutralAt ℓ c n

theorem NeutralAt.multiple (h : NeutralAt ℓ c n) (hℓ : 1 < ℓ) :
    c ∈ Neutral.multiple ℓ (2*n) := by
  obtain ⟨x, hx, hd⟩ := h
  refine ⟨x, by rw [two_mul, iterate_add_apply, hx, hx], ?_⟩
  rw [two_mul, deriv_iterate_add (family_differentiable hℓ c), hx,
    ← sq, ← sq_abs, hd, one_pow]

/-- Lemma 3.3, local finiteness at fixed period, in compact-set form. -/
theorem neutral_finite_on_compact (hℓ : 1 < ℓ) (hn : 0 < n)
    {L : Set ℝ} (hL : IsCompact L) : {c ∈ L | NeutralAt ℓ c n}.Finite :=
  (Neutral.multiple_finite hℓ (show 0 < 2*n by omega) hL).subset
    (fun _ hc ↦ ⟨hc.2.multiple hℓ, hc.1⟩)

/-- Lemma 3.3, countability for all periods. We exhaust the parameter
line by compact intervals and take a second union over positive periods. -/
theorem neutral_countable (hℓ : 1 < ℓ) : {c | NeutralParameter ℓ c}.Countable := by
  let S : ℕ → ℕ → Set ℝ := fun n k ↦
    {c ∈ Icc (-(k : ℝ)) k | NeutralAt ℓ c (n+1)}
  have hc : (⋃ n, ⋃ k, S n k).Countable :=
    countable_iUnion fun n ↦ countable_iUnion fun k ↦
      (neutral_finite_on_compact hℓ (Nat.succ_pos n) isCompact_Icc).countable
  apply hc.mono
  rintro c ⟨n, hn, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt |c|
  refine mem_iUnion.mpr ⟨n-1, mem_iUnion.mpr ⟨k, abs_le.mp hk.le, ?_⟩⟩
  rwa [Nat.sub_add_cancel hn]

end RealPowers
