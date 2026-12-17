import EntropyRealPowers.DensityBasin

/-!
# Expansion outside the basin

Two cases occur in Theorem 1.2. If the critical point escapes, all bounded
orbits are uniformly expanding. If it converges to an attracting cycle,
we first remove the basin. In both cases we exhibit an open regular set
in which every periodic orbit is repelling, and apply Proposition 4.2.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- Uniform expansion as in Theorem 1.2. The initial point alone is
required to belong to the stated set. -/
def UniformExpansion (f : ℝ → ℝ) (Y : Set ℝ) : Prop :=
  ∃ A r : ℝ, 0 < A ∧ 1 < r ∧ ∀ x ∈ Y, ∀ n : ℕ, 0 < n →
    A * r ^ n ≤ |deriv (f^[n]) x|

/-- The critical orbit tends to positive infinity. -/
def EscapingParameter (ℓ c : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (family ℓ c)^[n] 0) atTop atTop

variable {ℓ c p : ℝ} {n : ℕ}

theorem ExpansionOn.uniform {f : ℝ → ℝ} {Y : Set ℝ}
    (h : ExpansionOn f Y) (hi : MapsTo f Y Y) : UniformExpansion f Y := by
  obtain ⟨A, r, hA, hr, he⟩ := h
  exact ⟨A, r, hA, hr, fun x hx n hn ↦ he x n hn (fun i _ ↦ hi.iterate i hx)⟩

theorem family_expansion {Y U : Set ℝ} (hℓ : 1 < ℓ)
    (hY : IsCompact Y) (hi : MapsTo (family ℓ c) Y Y)
    (ho : IsOpen U) (hsub : Y ⊆ U) (h₀ : 0 ∉ U) (hr : RepellingOn (family ℓ c) U) :
    UniformExpansion (family ℓ c) Y := by
  have hn (x : ℝ) (hx : x ∈ U) : x ≠ 0 := by rintro rfl; exact h₀ hx
  apply ExpansionOn.uniform _ hi
  exact expansion_on_compact (continuous_family hℓ c) ho
    (fun x hx ↦ (family_analyticAt ℓ c (hn x hx)).contDiffAt.contDiffWithinAt)
    (fun x hx ↦ family_deriv_ne hℓ c (hn x hx))
    (fun x hx ↦ family_schwarzian_neg hℓ c (hn x hx)) hr hY hsub

/-- Escape of the critical orbit excludes every nonrepelling periodic
orbit, since a subsequence would otherwise converge to a finite point. -/
theorem EscapingParameter.repelling (h : EscapingParameter ℓ c) (hℓ : 1 < ℓ) :
    Repelling (family ℓ c) := by
  intro x m hm he
  by_contra! hd
  obtain ⟨j, _, ht⟩ := critical_attraction hℓ hm he hd
  have htop : Tendsto (fun k : ℕ ↦ ((family ℓ c)^[2*m])^[k] 0) atTop atTop := by
    simpa only [comp_def, iterate_mul] using
      (show Tendsto _ _ _ from h).comp (tendsto_nat_left_mul (show 0 < 2*m by omega))
  obtain ⟨k, hk, hk'⟩ := ((htop.eventually_gt_atTop ((family ℓ c)^[j] x + 1)).and
    (ht.eventually_lt_const (lt_add_one _))).exists
  exact hk.not_ge hk'.le

/-- In the escape case every bounded orbit lies in the domain of
expansion, possibly the empty set. -/
theorem EscapingParameter.expansion (h : EscapingParameter ℓ c) (hℓ : 1 < ℓ) :
    UniformExpansion (family ℓ c) (K ℓ c) :=
  family_expansion (U := ({0} : Set ℝ)ᶜ) hℓ (K_compact hℓ c) (K_invariant ℓ c)
    isClosed_singleton.isOpen_compl
    (fun _ hx hzero ↦ not_mem_K_of_escape h ((show _ = (0 : ℝ) from hzero) ▸ hx))
    (fun hzero ↦ hzero rfl) (fun x m hm he _ ↦ h.repelling hℓ x m hm he)

/-- Two nonrepelling cycles must intersect. Applied to an orbit avoiding
the specified cycle, this forces repulsion. -/
theorem Attracting.repelling_off_cycle (h : Attracting (family ℓ c) p n)
    (hℓ : 1 < ℓ) :
    RepellingOn (family ℓ c) (({0} ∪ cycleOrbit (family ℓ c) p)ᶜ) := by
  intro x m hm he hi
  by_contra! hd
  obtain ⟨j, _, ht⟩ := critical_attraction hℓ hm he hd
  have hin := limit_mem_cycleOrbit h.pos h.periodic (h.zero_mem_basin hℓ) (by omega) ht
  have hper : IsPeriodicPt (family ℓ c) m x := he
  rw [← hper.iterate_mod_apply j] at hin
  exact hi (j % m) (Nat.mod_lt _ hm) (Or.inr hin)

/-- The complement of the basin in the compact set of bounded orbits
is itself compact and forward invariant. -/
theorem Attracting.expansion (h : Attracting (family ℓ c) p n) (hℓ : 1 < ℓ) :
    UniformExpansion (family ℓ c) (K ℓ c \ basin (family ℓ c) p) := by
  have hc := (K_compact hℓ c).diff (h.isOpen_basin (family_differentiable hℓ c))
  have hi : MapsTo (family ℓ c) (K ℓ c \ basin (family ℓ c) p)
      (K ℓ c \ basin (family ℓ c) p) := by
    intro x hx
    exact ⟨K_invariant ℓ c hx.1, fun he ↦ hx.2 ((iterate_mem_basin_iff _ _ _ 1).mp he)⟩
  have ho : IsOpen (({0} ∪ cycleOrbit (family ℓ c) p)ᶜ) :=
    (isClosed_singleton.union (cycleOrbit_finite h.pos h.periodic).isClosed).isOpen_compl
  apply family_expansion hℓ hc hi ho _ _ (h.repelling_off_cycle hℓ)
  · intro x hx hx'
    rcases hx' with hzero | hcyc
    · exact hx.2 ((show x = 0 from hzero).symm ▸ h.zero_mem_basin hℓ)
    · exact hx.2 (cycleOrbit_subset_basin _ _ hcyc)
  · exact fun he ↦ he (Or.inl rfl)

end RealPowers
