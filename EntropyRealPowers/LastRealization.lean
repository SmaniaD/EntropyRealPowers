import EntropyRealPowers.LastTurnPrefix

/-!
# The scalar quantities at the partner

Here `V` denotes the prefix up to, but excluding, the last copy of
the opposite word. The two derivative factors at their junction
are the derivative of the prefix in logarithmic coordinates and the
derivative of the logarithm of the following inverse. Their product
is the ordinary derivative of the full word at one.

All values used by the analytic argument are now defined from the
actual inverse words, including the two signed endpoints.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

namespace Last

/-- Read the quantities from the three words, using the minimum of
`C` as unit. The appearance of `G C (-1)` in both factors compensates
for the change of coordinate at their junction. -/
def measured (D : Model) (C W V : Word) (t : ℝ) : Data where
  α := D.α
  U := log t
  p := |D.Pval C 1|
  c := A D C 1
  cNeg := A D (flipLast C) 1
  ν := A D V (D.G C (-1))
  L := D.G C (-1) * D.Pval V (D.G C (-1))
  barΛ := D.Pval (flipLast C) 1 / D.G C (-1)
  τ := tau D C W

/-- The functions on the prefix and the slope of one complete turn. -/
def measuredPrefix (D : Model) (C B : Word) (n : ℕ) (t : ℝ) : Prefix where
  Y := D.G C 0
  Z := D.G C (-1)
  g := D.g (B ++ turns (flipLast C) n)
  P := D.Pval (B ++ turns (flipLast C) n)
  A := A D (B ++ turns (flipLast C) n)
  μ := D.Pval B t
  slope := D.Pval (flipLast C) t
  turns := n

end Last

namespace LastCase

variable {D : Model} {W C B N V : Word} {m j n : ℕ} {v t : ℝ}
variable (h : LastCase D m C W B N v t j)
include h

theorem Z_eq : D.G C (-1) = D.g (flipLast C) 1 := by
  simpa using D.G_neg_root h.comp.cycle.nonempty 1

theorem Z_pos : 0 < D.G C (-1) := by
  rw [h.Z_eq]
  exact zero_lt_one.trans (h.negativeCycle.flip_gt one_pos
    (h.turn_domain (left_mem_Icc.mpr h.t_gt.le)).2)

theorem Z_mem : D.G C (-1) ∈ Icc 1 t := by
  rw [h.Z_eq]
  exact h.turn.maps (left_mem_Icc.mpr h.t_gt.le)

theorem power_eq : power D.α (log t) = t ^ D.α := by
  rw [power_rpow,exp_log h.t_pos]

theorem signed_window {u : ℝ} (hu : u ∈ Icc (-power D.α (log t)) (power D.α (log t))) :
    D.SignedDomain C u := by
  rw [h.power_eq,← h.partner_eq] at hu
  exact (h.negativeCycle.signed_closed (abs_le.mpr hu)).1

/-- All tangents between the remote endpoints are valid on a single
regular signed interval. -/
theorem signed_values (V : Word) : SignedValues (measured D C W V t) (D.G C) := by
  have hn := h.negativeCycle
  have he := left_mem_Icc.mpr h.t_gt.le
  have hd := (h.turn_domain he).2
  refine ⟨D.α_pos,h.U_pos,(D.G_one hn.nonempty).trans hn.start,?_,?_,?_,
    speed_one hn.domain hn.nonempty,?_,coefficient_one hn.domain hn.nonempty,
    coefficient_neg_one hd hn.nonempty⟩
  · change D.G C (-power D.α (log t)) = exp (log t)
    rw [h.power_eq,exp_log h.t_pos,← h.partner_eq]
    exact hn.partner_left
  · exact fun _ hu _ hv huv => hn.G_decreases (h.signed_window hu) (h.signed_window hv) huv
  · exact fun _ hu _ hv => (h.signed_window hu).tangent (h.signed_window hv)
  · change speed D.α (D.G C) (-1) = D.G C (-1) * (D.Pval (flipLast C) 1 / D.G C (-1))
    rw [speed_neg_one hd hn.nonempty,abs_of_pos (h.turn_pos he),mul_div_cancel₀ _ h.Z_pos.ne']

theorem Y_mem : D.G C 0 ∈ Icc 1 t := by
  have hs := h.signed_values B
  exact ⟨hs.zero_gt.le,hs.neg_gt.le.trans h.Z_mem.2⟩

theorem slope_one : 0 < D.Pval (flipLast C) 1 := h.turn_pos (left_mem_Icc.mpr h.t_gt.le)

theorem junction_derivative (he : W = V ++ flipLast C) :
    (measured D C W V t).Λ = D.Pval W 1 := by
  have hd := h.comp.domain
  rw [he] at hd ⊢
  rw [Data.Λ,hd.P_append]
  change D.G C (-1) * D.Pval V (D.G C (-1)) *
    (D.Pval (flipLast C) 1 / D.G C (-1)) = _
  rw [← h.Z_eq]
  have hp := h.Z_pos
  field_simp

theorem measured_mass (he : W = V ++ flipLast C) :
    (measured D C W V t).m = mass D C W := by
  rw [Data.m,h.junction_derivative he]
  rfl

theorem measured_s (he : W = V ++ flipLast C) :
    (measured D C W V t).s = 1 - D.g W 1 := by
  rw [Data.s,h.measured_mass he]
  exact h.displacement

/-- The coefficient at the initial endpoint has a contribution from
the prefix and one from the last turn. -/
theorem measured_a (he : W = V ++ flipLast C) (hv : V ≠ []) :
    (measured D C W V t).a₁ = A D W 1 := by
  have hd := h.comp.domain
  rw [he] at hd ⊢
  rw [A_append hd hv (flipLast_ne_nil.mpr h.comp.cycle.nonempty),one_mul,← h.Z_eq]
  dsimp [Data.a₁,measured]
  ring

theorem measured_chain (he : W = V ++ flipLast C) : Chain (measured D C W V t) := by
  refine ⟨h.tau_ge,h.chain,?_⟩
  rw [h.measured_s he,h.measured_mass he]
  exact h.start

theorem measured_bounds (he : W = (B ++ turns (flipLast C) n) ++ flipLast C) :
    Bounds (measured D C W (B ++ turns (flipLast C) n) t) := by
  have hs := h.signed_values (B ++ turns (flipLast C) n)
  have hp := h.prefix_on n
  have hz := h.Z_mem
  refine ⟨D.α_pos,D.α_lt,h.U_pos,h.endpoints.U_le.le,h.p_pos,h.U_ge,
    mul_pos h.Z_pos (hp.P_pos hz),div_pos h.slope_one h.Z_pos,h.tau_pos,
    (hp.coeff _ hz).1,(hp.coeff _ hz).2.le,h.cycle_coeff,?_,
    hs.left_area.1,hs.right_length.1,hs.neg_ge⟩
  rw [h.measured_a he hp.nonempty]
  exact h.coeff

theorem measured_cycle (he : W = (B ++ turns (flipLast C) n) ++ flipLast C) :
    Last.Cycle (measured D C W (B ++ turns (flipLast C) n) t) :=
  cycle_of_minimum (h.measured_bounds he) h.p_lt.le (H := D.Hval C 1)
    (h₀ := D.threshold) rfl (le_max_left _ _) h.comp.bound h.hc_estimate

end LastCase

end RealPowers
