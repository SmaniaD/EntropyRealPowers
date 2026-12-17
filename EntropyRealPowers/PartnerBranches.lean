import EntropyRealPowers.PartnerPeriod

/-!
# Recognizing the two branches of a return

The signed inverse parametrizes the whole interval. A point with
positive final image must therefore be one of the two ordinary
preimages. When the final image is at least the cycle minimum,
the side of the starting point tells us which inverse to take.

This also identifies all the steps after an intermediate visit.
They are whole periods on the increasing branch. The starting point
of each of these periods is strictly larger than its endpoint.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {C A : Word} {y t u v x : ℝ} {i n : ℕ}

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

theorem branches (hx : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y))
    (he : D.f^[C.length] x = t) (ht : 0 < t) :
    D.Segment C x t ∨ D.Segment (flipLast C) x t := by
  obtain ⟨u,hu,rfl⟩ := h.signed_range hx
  have hd := h.domain_pair ht (he.symm.trans_le (h.return_mem ⟨hx.1,hx.2⟩).2)
  rw [(h.signed_closed hu).1.iterate] at he
  have hr : t^D.α = |u| := by rw [← he, pow_root D.order (abs_nonneg _)]
  rcases le_total 0 u with hp | hp
  · left
    refine ⟨hd.1, ?_⟩
    rw [← D.G_root h.nonempty, hr, abs_of_nonneg hp]
  · right
    refine ⟨hd.2, ?_⟩
    rw [← D.G_neg_root h.nonempty, hr, abs_of_nonpos hp, neg_neg]

theorem right_branch (hx : x ∈ Ioo y (D.partner C y))
    (he : D.f^[C.length] x = t) (ht : y ≤ t) :
    D.Segment (flipLast C) x t := by
  rcases h.branches ⟨h.left_lt.le.trans hx.1.le, hx.2.le⟩ he (h.pos.trans_le ht) with hs | hs
  · have hl := h.g_decreases.antitoneOn h.domain hs.domain ht
    rw [hs.start, h.start] at hl
    exact (hx.1.not_ge hl).elim
  · exact hs

theorem left_branch (hx : x ∈ Ico (D.G C ((D.partner C y)^D.α)) y)
    (he : D.f^[C.length] x = t) (ht : 0 < t) :
    D.Segment C x t := by
  rcases h.branches ⟨hx.1, (hx.2.trans h.lt_partner).le⟩ he ht with hs | hs
  · exact hs
  · have hl := h.flip_gt ht hs.domain
    rw [hs.start] at hl
    exact (hx.2.not_ge hl.le).elim

/-- A segment wholly above the partner except for its endpoints,
starting on the left branch below y and ending between the two
minima, is exactly one turn. -/
theorem one_turn (hs : D.Segment A x t)
    (hx : x ∈ Ico (D.G C ((D.partner C y)^D.α)) y) (ht : t ∈ Ico y (D.partner C y))
    (hh : D.High x A.length (D.partner C y)) : A = C := by
  have hn : 0 < A.length := by
    rw [← word_ne_iff]
    rintro rfl
    exact hx.2.not_ge (ht.1.trans_eq hs.start)
  have hx' := (hx.2.trans h.lt_partner).le
  have he : A.length = C.length := by
    apply le_antisymm
    · by_contra! hl
      exact (hh _ h.length_pos hl).not_ge (h.return_mem ⟨hx.1,hx'⟩).2
    · by_contra! hl
      have hle := h.intermediate_ge ⟨hx.1,hx'⟩ hn hl
      rw [hs.iterate] at hle
      exact ht.2.not_ge hle
  have hi := hs.iterate
  rw [he] at hi
  exact hs.unique (h.left_branch hx hi (h.pos.trans_le ht.1)) he

/-- A point at the partner cannot subsequently reach a value below
the partner. This also rules out equality at an intermediate time. -/
theorem avoids_partner (he : D.f^[n] x = t) (ht : t < D.partner C y) (hi : i ≤ n) :
    D.f^[i] x ≠ D.partner C y := by
  intro he'
  have hle := h.partner_minimum (n-i)
  rw [image_of_intermediate he hi he'] at hle
  exact ht.not_ge hle

/-- Read all the remaining signs after a visit. The strict decrease
of the points in forward time will allow us to improve every lower
bound on intermediate points from y to t. -/
theorem visits (hx : x ∈ Ioo y (D.partner C y)) (ht : t ∈ Ico y (D.partner C y))
    (hn : 0 < n) (hh : D.High x n y) (he : D.f^[n] x = t) :
    t < x ∧ ∃ j : ℕ, 0 < j ∧ D.read x n = turns (flipLast C) j := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hx' : x ∈ Ioo (D.G C ((D.partner C y)^D.α)) (D.partner C y) :=
      ⟨h.left_lt.trans hx.1,hx.2⟩
    have hq : C.length ≤ n := by
      by_contra! hlt
      have hv := h.high_inside hx' _ hn hlt
      rw [he] at hv
      exact ht.2.not_ge hv.le
    rcases hq.eq_or_lt with rfl | hlt
    · have hs := h.right_branch hx he ht.1
      refine ⟨(h.flip_larger ht.1 ht.2).trans_eq hs.start, 1, Nat.one_pos, ?_⟩
      simpa using hs.read_eq
    · let s := D.f^[C.length] x
      have hs : s ∈ Ioo y (D.partner C y) := ⟨hh _ h.length_pos hlt, h.return_lt hx'⟩
      have ha := h.right_branch hx (t := s) rfl hs.1.le
      have he' : D.f^[n-C.length] s = t := by
        unfold s
        rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
      have hq' := h.length_pos
      obtain ⟨hts,j,hj,hj'⟩ := ih (n-C.length) (by omega) hs (by omega)
        (hh.right (by omega)) he'
      refine ⟨hts.trans ((h.flip_larger hs.1.le hs.2).trans_eq ha.start),
        j+1,Nat.succ_pos _,?_⟩
      have hr := ha.read_eq
      rw [flipLast_length] at hr
      rw [turns_succ, ← hj', ← hr]
      exact (congrArg (D.read x) (Nat.add_sub_of_le hlt.le).symm).trans
        (D.read_add x C.length (n-C.length))

/-- All intermediate visits are higher than the terminal point. -/
theorem high_terminal (ht : t ∈ Ico y (D.partner C y))
    (hh : D.High x n y) (he : D.f^[n] x = t) :
    D.High x n t := by
  intro i hi hin
  rcases lt_or_ge (D.f^[i] x) (D.partner C y) with hlt | hle
  · have he' : D.f^[n-i] (D.f^[i] x) = t := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hin.le, he]
    exact (h.visits ⟨hh _ hi hin,hlt⟩ ht (by omega) (hh.right (by omega)) he').1
  · exact ht.2.trans_le hle

/-- A segment which starts on the left branch and stays above y until
it reaches the interval again must have negative orientation. -/
theorem starts_left_negative (hs : D.Segment A x t)
    (hx : x ∈ Ico (D.G C ((D.partner C y)^D.α)) y) (ht : t ∈ Ico y (D.partner C y))
    (hh : D.High x A.length y) : orientation A = -1 := by
  have hx' : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y) :=
    ⟨hx.1, (hx.2.trans h.lt_partner).le⟩
  have hn : 0 < A.length := by
    rw [← word_ne_iff]
    rintro rfl
    exact hx.2.not_ge (ht.1.trans_eq hs.start)
  have hq : C.length ≤ A.length := by
    by_contra! hlt
    have hv := h.intermediate_ge hx' hn hlt
    rw [hs.iterate] at hv
    exact ht.2.not_ge hv
  rcases hq.eq_or_lt with he | hl
  · have hi := hs.iterate
    rw [← he] at hi
    rw [hs.unique (h.left_branch hx hi (h.pos.trans_le ht.1)) he.symm]
    exact h.oriented
  · let s := D.f^[C.length] x
    have hs' : s ∈ Ioo y (D.partner C y) :=
      ⟨hh _ h.length_pos hl, (h.return_mem hx').2.lt_of_ne
        (h.avoids_partner hs.iterate ht.2 hl.le)⟩
    have ha := h.left_branch hx (t := s) rfl (h.pos.trans hs'.1)
    have he' : D.f^[A.length-C.length] s = t := by
      unfold s
      rw [← iterate_add_apply, Nat.sub_add_cancel hl.le, hs.iterate]
    obtain ⟨_,j,_,hj⟩ := h.visits hs' ht (by omega) (hh.right (by omega)) he'
    have hr := D.read_add x C.length (A.length-C.length)
    rw [Nat.add_sub_of_le hl.le, hs.read_eq, ha.read_eq, hj] at hr
    rw [hr, orientation_append, orientation_turns, h.flipped, h.oriented, one_pow, mul_one]

/-- An intermediate visit forces a full copy of the increasing
branch at the end, and leaves a nonempty word before that copy. -/
theorem suffix_of_visit (hs : D.Segment A x t) (ht : t ∈ Ico y (D.partner C y))
    (hh : D.High x A.length y) (hi : 0 < i) (hi' : i < A.length)
    (hv : D.f^[i] x ≤ D.partner C y) :
    ∃ B : Word, B ≠ [] ∧ A = B ++ flipLast C := by
  have hi'' := hv.lt_of_ne (h.avoids_partner hs.iterate ht.2 hi'.le)
  have he : D.f^[A.length-i] (D.f^[i] x) = t := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hi'.le, hs.iterate]
  obtain ⟨_,j,hj,hj'⟩ := h.visits ⟨hh _ hi hi',hi''⟩ ht
    (by omega) (hh.right (by omega)) he
  obtain _ | j := j
  · omega
  have hr := D.read_add x i (A.length-i)
  rw [Nat.add_sub_of_le hi'.le, hs.read_eq, hj', turns_succ', ← List.append_assoc] at hr
  refine ⟨_, ?_, hr⟩
  rw [word_ne_iff, List.length_append, read_length]
  omega

end NegativeCycle

end Model

end RealPowers
