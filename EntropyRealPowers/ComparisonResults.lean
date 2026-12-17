import EntropyRealPowers.ComparisonBounds

/-!
# The conclusions at the three multiplier ranges

We work in units of the minimum of the negative cycle. The sequence of
visits, its limit and the prefix of each visit are determined by the
two realizations in the comparison. The statements here include the
choice of the visit list, so that a caller can work directly with the
two given branches.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A : Word} {v : ℝ} {m : ℕ}

/-- Lemma 11.1. We distinguish the signed argument b from the point β
of the orbit. Taking the inverse power after each negative evaluation
gives the recursion for the arguments in the manuscript. -/
theorem NegativeCycle.adjacent_minimum (h : D.NegativeCycle C 1) :
    let β := D.partner C 1
    let b := β^D.α
    D.visitArg C 0 = 1 ∧
    (∀ i, D.SignedDomain C (-(D.visitArg C i)) ∧
      D.visitArg C (i+1) = D.G C (-(D.visitArg C i)) ^ D.α) ∧
    StrictMono (D.visitArg C) ∧ Tendsto (D.visitArg C) atTop (𝓝 b) ∧
    1 < b ∧ b ^ D.ℓ = β ∧ D.G C (-b) = β ∧ D.f^[C.length] β = β ∧
    D.f^[C.length] '' Icc (D.G C b) β = Icc 0 β ∧
    (∀ x ∈ Icc (D.G C b) β, ∀ i, 0 < i → i < C.length → β ≤ D.f^[i] x) ∧
    (∀ x ∈ Icc (D.G C b) β, D.f^[C.length] x < β → D.High x C.length β) := by
  refine ⟨D.visitArg_zero C, ?_, h.arguments_increase, h.arguments_tendsto,
    h.b_gt, root_pow D.order h.partner_pos.le, h.partner_left, h.partner_periodic,
    h.return_image, fun _ hx _ hi hi' ↦ h.intermediate_ge hx hi hi',
    fun _ hx hlt ↦ h.intermediate_high hx hlt⟩
  intro i
  have hp := Real.rpow_pos_of_pos (h.turnPoint_pos i) D.α
  refine ⟨(h.stage_signed (i := i) ?_).1, ?_⟩
  · rw [abs_neg, visitArg, abs_of_pos hp]
  · rw [visitArg, visitArg, turnPoint_succ, G_neg_root D h.nonempty]

/-- Lemma 13.1 over the full range p ≤ 1/(1+α). Only the estimate at
the zeroth visit is needed after the induction on the list of visits. -/
theorem Comparison.small_multiplier (h : D.Comparison m C A v) (hs : D.SignThrough m)
    (hp : |D.Pval C 1| ≤ 1/(1+D.α)) (hC : (1+D.α)*|D.Pval C 1| ≤ D.Hval C 1) :
    D.Hval A 1 ≤ 1+D.α ∧ |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  obtain ⟨B,j,hj⟩ := h.decompose
  have hle := (le_div_iff₀' (add_pos one_pos D.α_pos)).mp hp
  have hz := hj.small_visit hs hle hC (Nat.zero_le j)
  rw [hj.visitH_zero, visitArg_zero, J_one D.α_pos] at hz
  exact small_result hj.negCycle.p_pos hC hz

/-- Lemma 13.3. The strict comparison is between the two upper
bounds, independently of whether equality is attained at the first. -/
theorem Comparison.intermediate_multiplier (h : D.Comparison m C A v) (hs : D.SignThrough m)
    (hp : 1/M₀ D.α < |D.Pval C 1|) (hp' : |D.Pval C 1| ≤ P₀)
    (hC : h₀ D.α ≤ D.Hval C 1) :
    D.Hval A 1 ≤ h₀ D.α/P₀ ∧ h₀ D.α/P₀ < 1+D.α ∧
      |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1 := by
  obtain ⟨B,j,hj⟩ := h.decompose
  have hub := hj.medium_upper hs hp hp' hC
  exact ⟨hub, (medium_result D.α_pos hp hp' hC le_rfl).1,
    (medium_result D.α_pos hp hp' hC hub).2⟩

/-- Lemma 13.5 with both realizations of the prefix. The two visits
of the signed inverse already determine the whole word. -/
theorem Comparison.large_multiplier (h : D.Comparison m C A v)
    (hp : P₀ ≤ |D.Pval C 1|) (hC : h₀ D.α ≤ D.Hval C 1) :
    D.G C (D.visitArg C 2) < 0 ∧ D.G C ((D.partner C 1)^D.α) < 0 ∧
    D.VisitList m C A C v 1 ∧ A = C ++ flipLast C ∧
    0 < D.G C (D.G C (-1)^D.α) ∧ firstTest D.α |D.Pval C 1| ≤ 0 := by
  obtain ⟨B,j,hj⟩ := h.decompose
  obtain ⟨rfl,rfl,hA,hG⟩ := hj.forced hp hC
  exact ⟨hj.negCycle.second_negative hp hC, hj.negCycle.forced_negative hp hC,
    hj,hA,hG,hj.negCycle.first_test hp hC hG.le⟩

end Model

end RealPowers
