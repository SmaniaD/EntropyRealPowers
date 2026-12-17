import EntropyRealPowers.LastAtPartner
import EntropyRealPowers.LastPrefix

/-!
# Change in the derivative on appending a positive turn

We implement the induction of Lemma 20.1 on the number of copies in
the prefix. We keep the domain with the two inequalities for the
coefficient, so each use of the chain rule is at a regular point.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

variable {D : Model} {W C B N V : Word} {m j : ℕ} {v t y : ℝ}

namespace Last

/-- The induction hypothesis for a prefix, on the whole common interval. -/
structure PrefixOn (D : Model) (V : Word) (t : ℝ) : Prop where
  nonempty : V ≠ []
  orient : orientation V = 1
  domain : ∀ y ∈ Icc 1 t, D.Domain V y
  coeff : ∀ y ∈ Icc 1 t, 0 < A D V y ∧ A D V y < 1

theorem LandingAt.initial (h : LandingAt D m B t) : PrefixOn D B t := by
  refine ⟨h.word.nonempty,h.orient,fun _ hy => h.domain (zero_lt_one.trans_le hy.1) hy.2,?_⟩
  intro y hy
  have hp := zero_lt_one.trans_le hy.1
  exact ⟨(sq_pos_of_pos D.α_pos).trans_le (h.coeff_lower hp hy.2),h.coeff_upper hp hy.2⟩

theorem PrefixOn.P_pos (h : PrefixOn D V t) (hy : y ∈ Icc 1 t) :
    0 < D.Pval V y := (h.domain _ hy).orientation_pos.mpr h.orient

theorem PrefixOn.scaled (h : PrefixOn D V t) (hy : y ∈ Icc 1 t) :
    y * D.Pval V y ≤ t * D.Pval V t := by
  have hs := Icc_subset_Icc_left (b := t) hy.1
  apply le_of_nonneg_deriv (f := fun y => y * D.Pval V y)
    (d := fun y => A D V y * D.Pval V y) hy.2
  · exact fun _ hu => derivative_yP (h.domain _ (hs hu)) h.nonempty
  · exact fun _ hu => (mul_pos (h.coeff _ (hs hu)).1 (h.P_pos (hs hu))).le

end Last

namespace LastCase

variable (h : LastCase D m C W B N v t j)
include h

theorem turn_domain (hy : y ∈ Icc 1 t) : D.Domain C y ∧ D.Domain (flipLast C) y :=
  h.negativeCycle.domain_pair (zero_lt_one.trans_le hy.1) (hy.2.trans h.partner_eq.ge)

theorem turn_pos (hy : y ∈ Icc 1 t) : 0 < D.Pval (flipLast C) y :=
  (h.turn_domain hy).2.orientation_pos.mpr h.negativeCycle.flipped

theorem turn_order (hy : y ∈ Icc 1 t) : 0 < D.g C y ∧ D.g C y < D.g (flipLast C) y := by
  have hn := h.negativeCycle
  obtain ⟨hd,hd'⟩ := h.turn_domain hy
  have hp := zero_lt_one.trans_le hy.1
  have hr := rpow_pos_of_pos hp D.α
  have hs := hn.G_decreases ((D.signedDomain_neg_root hn.nonempty hp).mpr hd')
    (hd.signed hn.nonempty) (neg_lt_self hr)
  rw [D.G_neg_root hn.nonempty,D.G_root hn.nonempty] at hs
  exact ⟨(h.pos.trans_le h.ordered).trans_le (hn.g_decreases.antitoneOn hd h.common hy.2),hs⟩

/-- The chord between the two signs controls the cost of a new turn. -/
theorem turn_chord (hy : y ∈ Icc 1 t) :
    2 * y * D.Pval (flipLast C) y / (D.g (flipLast C) y - D.g C y) ≤ A D (flipLast C) y := by
  have hw := h.comp.cycle.nonempty
  obtain ⟨hd,hd'⟩ := h.turn_domain hy
  have hp := zero_lt_one.trans_le hy.1
  have hs := (D.signedDomain_neg_root hw hp).mpr hd'
  have ht : TangentBounds (D.G C) (-(y ^ D.α)) (-(-(y ^ D.α))) := by
    rw [neg_neg]
    exact hs.tangent (hd.signed hw)
  have hg : D.G C (-(-(y ^ D.α))) < D.G C (-(y ^ D.α)) := by
    rw [neg_neg,D.G_root hw,D.G_neg_root hw]
    exact (h.turn_order hy).2
  have he := signed_opposite_at D.α_pos ht hg
  rw [abs_neg,abs_of_pos (rpow_pos_of_pos hp _),neg_neg,D.G_root hw,D.G_neg_root hw,
    negative_coefficient hd' hw] at he
  have hs' := signed_speed_neg hd' hw
  rw [abs_of_pos (h.turn_pos hy)] at hs'
  rw [mul_assoc 2 y,hs']
  simpa only [mul_assoc] using he

/-- The actual opposite branch satisfies all hypotheses of the
abstract step for the logarithmic derivative. -/
theorem turn :
    Turn t (A D (flipLast C)) (D.g (flipLast C)) (D.g C) (D.Pval (flipLast C)) := by
  have hn := h.negativeCycle
  refine ⟨?_,h.turn_fixed.start,fun _ hy => h.turn_pos hy,fun _ hy => h.turn_order hy,?_,
    fun _ hy => h.turn_chord hy⟩
  · intro y hy
    have hd := (h.turn_domain hy).2
    refine ⟨(hn.flip_gt (zero_lt_one.trans_le hy.1) hd).le,?_⟩
    exact (hn.flip_increases.monotoneOn hd h.turn_fixed.domain hy.2).trans_eq h.turn_fixed.start
  · intro y hy
    exact sub_lt_self _ (mul_pos D.δ_pos
      (h.cycle_opp_H_at (zero_lt_one.trans_le hy.1) (hy.2.trans h.partner_eq.ge)))

theorem append (a : PrefixOn D V t) : PrefixOn D (V ++ flipLast C) t := by
  have hw := flipLast_ne_nil.mpr h.comp.cycle.nonempty
  have hd (y : ℝ) (hy : y ∈ Icc 1 t) : D.Domain (V ++ flipLast C) y :=
    (D.domain_append _ _ _).mpr ⟨(h.turn_domain hy).2,a.domain _ (h.turn.maps hy)⟩
  refine ⟨by simp [a.nonempty],?_,hd,?_⟩
  · rw [orientation_append,a.orient,h.negativeCycle.flipped,one_mul]
  · intro y hy
    rw [A_append (hd y hy) a.nonempty hw]
    exact h.turn.append a.coeff y hy

theorem prefix_on (n : ℕ) : PrefixOn D (B ++ turns (flipLast C) n) t := by
  induction n with
  | zero => simpa using h.landing.initial
  | succ n ih =>
    rw [turns_succ',← List.append_assoc]
    exact h.append ih

theorem prefix_end (n : ℕ) : D.g (B ++ turns (flipLast C) n) t = D.g B t ∧
    D.Pval (B ++ turns (flipLast C) n) t = D.Pval B t * D.Pval (flipLast C) t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := (h.prefix_on (n+1)).domain t (right_mem_Icc.mpr h.t_gt.le)
    rw [turns_succ',← List.append_assoc] at hd ⊢
    rw [D.g_append,hd.P_append,h.turn_fixed.start,ih.1,ih.2,pow_succ,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem slope_half : D.Pval (flipLast C) t < 1 / 2 := h.turn.slope_half h.t_gt.le

/-- Lemma 20.1, including the number of turns and the endpoint factor. -/
theorem prefix_derivative (n : ℕ) (hy : y ∈ Icc 1 t) :
    y * D.Pval (B ++ turns (flipLast C) n) y ≤
        t * D.Pval B t * D.Pval (flipLast C) t ^ n ∧
      t * D.Pval B t * D.Pval (flipLast C) t ^ n < exp 1 * t := by
  have hs := (h.prefix_on n).scaled hy
  rw [(h.prefix_end n).2,← mul_assoc] at hs
  have hp := h.turn_pos (right_mem_Icc.mpr h.t_gt.le)
  have he := pow_le_one₀ hp.le (h.slope_half.trans_le (by norm_num)).le (n := n)
  refine ⟨hs,?_⟩
  apply lt_of_le_of_lt (mul_le_of_le_one_right
    (mul_pos h.t_pos (h.landing.P_pos h.t_pos le_rfl)).le he)
  linarith only [h.scaled_prefix,h.pos]

end LastCase

end RealPowers
