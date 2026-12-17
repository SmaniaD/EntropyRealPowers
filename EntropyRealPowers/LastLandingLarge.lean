import EntropyRealPowers.LastLandingMeet

/-!
# Continuation beyond the opposite sign

For a large derivative at one, a meeting before the cut would violate
the scalar inequality `delay`. We use the preimage of the cut as
a barrier. Continuation with this barrier also proves that the original
landing is a witness at the new opposite endpoint. This gives the
stronger lower bound on the coefficient in Lemma 19.2.
-/

noncomputable section

namespace RealPowers.Last.Landing

open Real Set Model

variable {D : Model} {W : Word} {m : ℕ} {y s q u b : ℝ}

namespace Positive

variable (h : Positive D m W)
include h

theorem cut_before (hμ : 1.85 ≤ D.Pval W 1) :
    D.Clear W (exp (cut (D.α ^ 2))) ∧ D.g W (exp (cut (D.α ^ 2))) < exp (cut (D.α ^ 2)) := by
  rcases h.reach (one_lt_exp_iff.mpr (cut_pos (sq_nonneg _))) with hd|⟨t,r,ht⟩
  · exact hd
  have hu := log_pos r.lt
  have hu' := (log_le_iff_le_exp r.pos).mpr ht
  have hd : D.Domain W (exp (log t)) := by rw [exp_log r.pos]; exact r.domain
  have hg := h.displacement hu hd (h.coeff_lower one_pos le_rfl)
  have hs := h.scaled hu (by linarith only [hu',cut_lt (D.α ^ 2)]) hd
  rw [exp_log r.pos] at hs
  exact (delay D.α_pos D.α_lt.le hμ hu hu'
    (by linarith only [hg,h.pos] :
      D.Pval W 1 * tangent D.α (log t) (D.α ^ 2) < D.g W (exp (log t)))
    (by rw [exp_log r.pos]; exact hs.trans (h.meeting r))).elim

theorem cut_value (hw : D.α ^ 2 ≤ 9 / 16) (hμ : 1.85 ≤ D.Pval W 1) :
    0.9 + 0.85 * D.α ^ 2 < log (D.g W (exp (cut (D.α ^ 2)))) := by
  have hg := h.displacement (cut_pos (sq_nonneg _)) (h.cut_before hμ).1.domain
    (h.coeff_lower one_pos le_rfl)
  exact cut_log D.α_pos D.α_lt.le hw hμ (by linarith only [hg,h.pos])

/-- We will use this continuation twice, at one and at the opposite
preimage of the new barrier. -/
theorem above_barrier (hq : D.Clear W q) (hs : 0 < D.g W q) (hl : D.g W q < q)
    (hu : |u| ≤ q ^ D.α) : D.SignedDomain W u ∧ D.High (D.G W u) W.length (D.g W q) := by
  have hw := h.landing.nonempty
  have hh : D.High (D.G W (q^D.α)) W.length (D.g W q) := by
    rw [D.G_root hw]
    exact hq.high.weaken hl.le
  apply signed_continue (hq.domain.signed hw) hh hs
  intro v hv i hi hiw
  have hp := rpow_pos_of_pos hq.pos D.α
  have hle : |v| ≤ q ^ D.α :=
    abs_le.mpr (uIcc_subset_Icc (show q ^ D.α ∈ Icc (-(q ^ D.α)) (q ^ D.α) from
      ⟨neg_le_self hp.le,le_rfl⟩) (abs_le.mp hu) hv)
  have he := rpow_le_rpow (abs_nonneg v) hle (order_pos D.order).le
  rw [root_pow D.order hq.pos.le] at he
  exact (he.trans_lt (hq.high i hi hiw)).ne'

theorem barrier_positive (hq : D.Clear W q) (hs : 1 < D.g W q) (hl : D.g W q < q) :
    D.SignedDomain W (-(D.g W q ^ D.α)) ∧ 0 < D.Hval (flipLast W) (D.g W q) := by
  have hw := h.landing.nonempty
  have hp := zero_lt_one.trans hs
  have hr := Real.rpow_pos_of_pos hp D.α
  obtain ⟨hd,hh⟩ := h.above_barrier hq hp hl (u := -(D.g W q ^ D.α))
    (by rw [abs_neg,abs_of_pos hr]; exact rpow_le_rpow hp.le hl.le D.α_pos.le)
  have hg := D.G_strictMono h.orient hd (hq.domain.signed hw)
    ((neg_neg_of_pos hr).trans (rpow_pos_of_pos hq.pos D.α))
  rw [D.G_root hw] at hg
  have hh' := (h.above_barrier hq hp hl (u := 1)
    (by rw [abs_one]; exact Real.one_le_rpow (hs.trans hl).le D.α_pos.le)).2
  rw [D.G_one hw] at hh'
  refine ⟨hd,flip_positive h.sign h.length hp hd hh hg.le (x := D.g W 1) ?_⟩
  exact ⟨h.pos.le,(h.landing.lt.trans hs).le,h.landing.iterate.le.trans hs.le,
    hh',h.landing.signs⟩

theorem strong (hw : D.α ^ 2 ≤ 9 / 16) (hμ : 1.85 ≤ D.Pval W 1)
    (hy : 0 < y) (hy' : y ≤ 1) : bLow (D.α ^ 2) ≤ A D W y := by
  let q := exp (cut (D.α ^ 2))
  let s := D.g W q
  obtain ⟨hd,hg⟩ := h.cut_before hμ
  have hs := h.cut_value hw hμ
  have hq : 1 < q := one_lt_exp_iff.mpr (cut_pos (sq_nonneg _))
  have hp : 0 < s := h.pos.trans (D.g_strictMono h.orient h.landing.domain hd.domain hq)
  have hs' : 1 < s :=
    (one_lt_exp_iff.mpr ((by positivity : (0 : ℝ) < 0.9 + 0.85 * D.α ^ 2).trans hs)).trans_eq
      (exp_log hp)
  obtain ⟨hd',hh⟩ := h.barrier_positive hd hs' hg
  have hpow : power D.α (log s) = s ^ D.α := by rw [power_rpow,exp_log hp]
  have hne := h.landing.nonempty
  have hy'' := h.domain hy hy'
  rw [← ordinary_coefficient hy'' hne]
  apply transfer_large D.α_pos D.α_lt hw hs.le (rpow_pos_of_pos hy _) (rpow_le_one hy.le hy' D.α_pos.le)
  · rw [hpow]
    exact hd'.tangent (hy''.signed hne)
  · rw [hpow, negative_coefficient ((D.signedDomain_neg_root hne hp).mp hd') hne, A]
    exact sub_le_self _ (mul_pos D.δ_pos hh).le

/-- The diagonal estimate can use the actual coefficient whenever
the initial derivative is large. -/
theorem diagonal_bound (hb : b < 1) (hb' : b ≤ A D W 1)
    (ha : b = D.α ^ 2 ∨ 1.85 ≤ D.Pval W 1) :
    D.Pval W 1 ≤ (exp 1 - D.g W 1) * (d D.α 1 - b) / 2 :=
  h.diagonal_of_meeting (fun _ r => h.meeting r) hb hb' ha

end Positive

end RealPowers.Last.Landing
