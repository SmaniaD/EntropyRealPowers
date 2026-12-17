import EntropyRealPowers.Statements
import EntropyRealPowers.CriticalPeriod
import EntropyRealPowers.Entropy
import EntropyRealPowers.Density

/-!
# Proofs of the four statements formulated using only Mathlib

The statements are the four propositions in `Statements.lean`. We give a proof
of each one, including every hypothesis in that file. Here we use the analytic
estimates directly. In particular this file is independent of the shorter
formulations in `EntropyRealPowers.Main`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Statements

/-- Theorem 1.1. Positive transversality gives the comparison of laps and entropy. -/
theorem monotonicity : Theorem1_1 := by
  intro ℓ hℓ
  obtain ⟨hm, hl, hr, hn⟩ :=
    monotonicity_of_entropy_of_transversality hℓ (RealPowers.transversality hℓ)
  exact ⟨fun _ _ h ↦ hm h.le, hl, hr, hn⟩

/-- Theorem 1.2. The speed estimate produces the periodic point in the required
parameter intervals. We then spell out the basin and the expansion constants. -/
theorem hyperbolicity : Theorem1_2 := by
  intro ℓ hℓ f K J attracts B A E expands
  -- The three conditions on a periodic point form the structure Attracting.
  have hA : A = {c : ℝ | AttractingParameter ℓ c} := by
    ext c
    constructor
    · rintro ⟨p,n,⟨hn,hp,hd⟩,hz⟩
      exact ⟨p,n,⟨hn,hp,hd⟩,hz⟩
    · rintro ⟨p,n,⟨hn,hp,hd⟩,hz⟩
      exact ⟨p,n,⟨hn,hp,hd⟩,hz⟩
  rw [hA]
  have h := density_of_hyperbolicity_of_periodicInIntervals hℓ
    ((speed_of_preimages hℓ).periodicInIntervals hℓ)
  refine ⟨h.attracting_open, h.attracting_dense, h.hyperbolic_open, h.hyperbolic_dense,
    ?_, h.expansion_escape⟩
  rintro c p n ⟨hn,hp,hd⟩
  exact h.expansion_outside_basin c p n ⟨hn,hp,hd⟩

/-- Theorem 1.3. At the least period the denominator never vanishes in the sum. -/
theorem transversality : Theorem1_3 := by
  intro ℓ hℓ c n hn f Q hp
  obtain ⟨hd, hq, he, _⟩ := transversality_at_period hℓ hn (c := c) hp
  exact ⟨hd, hq, by simpa only [Q, one_pow] using! he⟩

/-- Theorem 1.4. We choose the local analytic continuation and use uniqueness
to identify the branch through the specified point. -/
theorem speed : Theorem1_4 := by
  intro ℓ hℓ c₀ f T a η pair hc hr
  obtain ⟨hsmall,hbound⟩ := speed_of_preimages hℓ c₀ hc hr
  constructor
  · intro ε hε
    obtain ⟨s,d,hp,hs⟩ := hsmall ε hε
    exact ⟨s,d,⟨hp.pos,hp.lt,hp.time_pos,hp.hit,hp.above⟩,hs⟩
  · rintro s₀ d ⟨hs,hM,hd,he,ha⟩
    have hp : Preimage ℓ c₀ s₀ d := ⟨hs,hM,hd,he,ha⟩
    obtain ⟨x,hx,hx'⟩ := hp.exists_continuation hℓ
    refine ⟨x,hx',hx.value.trans (add_comm _ _),hx.hit,?_,hbound _ _ hp x hx⟩
    intro y hy hy₀ he'
    have hy' : Continues ℓ c₀ s₀ d y := ⟨hy₀.trans (add_comm _ _),hy,he'⟩
    exact hy'.unique hx hp hℓ

end RealPowers.Statements
