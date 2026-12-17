import EntropyRealPowers.Model

/-!
# Operations on lists of signs

The orientation is the product of the signs. Here we prove the identities
needed when a segment is cut or a cycle is traversed several times. In
particular only the last copy is affected by changing the last sign.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {W U V : Word} {n : ℕ}

theorem word_ne_iff (W : Word) : W ≠ [] ↔ 0 < W.length := List.length_pos_iff.symm

/-- Separate the last sign of a nonempty word. In the signed inverse
this one sign determines the affine step, and the remaining signs specify
the ordinary inverse. -/
theorem word_decompose (h : W ≠ []) : W.dropLast ++ [lastSign W] = W := by
  simp [lastSign, List.getLast?_eq_some_getLast h, List.dropLast_append_getLast h]

@[simp] theorem lastSign_singleton (b : Bool) : lastSign [b] = b := rfl

@[simp] theorem lastSign_concat (W : Word) (b : Bool) : lastSign (W ++ [b]) = b := by
  simp [lastSign]

theorem lastSign_append (U : Word) (hv : V ≠ []) : lastSign (U ++ V) = lastSign V := by
  rw [lastSign, lastSign, List.getLast?_append_of_ne_nil U hv]

theorem flipLast_eq (h : W ≠ []) : flipLast W = W.dropLast ++ [!(lastSign W)] :=
  ite_eq_right h

@[simp] theorem flipLast_nil : flipLast [] = [] := rfl

@[simp] theorem flipLast_concat (W : Word) (b : Bool) :
    flipLast (W ++ [b]) = W ++ [!b] := by
  simp [flipLast]

@[simp] theorem flipLast_length (W : Word) : (flipLast W).length = W.length := by
  induction W using List.reverseRecOn <;> simp

@[simp] theorem flipLast_ne_nil : flipLast W ≠ [] ↔ W ≠ [] := by
  rw [word_ne_iff, flipLast_length, word_ne_iff]

@[simp] theorem flipLast_dropLast (W : Word) : (flipLast W).dropLast = W.dropLast := by
  induction W using List.reverseRecOn <;> simp

theorem lastSign_flipLast (h : W ≠ []) : lastSign (flipLast W) = !(lastSign W) := by
  rw [flipLast_eq h, lastSign_concat]

@[simp] theorem flipLast_flipLast (W : Word) : flipLast (flipLast W) = W := by
  induction W using List.reverseRecOn <;> simp

/-- If a suffix is present, changing the last sign leaves the prefix
unchanged. This is the compatibility needed when we cut a signed branch. -/
theorem flipLast_append (U : Word) (hv : V ≠ []) : flipLast (U ++ V) = U ++ flipLast V := by
  rw [flipLast_eq (by simp [hv]), flipLast_eq hv, List.dropLast_append_of_ne_nil hv,
    lastSign_append _ hv, List.append_assoc]

theorem signed_mul (b : Bool) (x y : ℝ) : signed b (x*y) = signed b x * y := by
  cases b <;> simp [signed]

theorem mul_signed (b : Bool) (x y : ℝ) : x * signed b y = signed b (x*y) := by
  cases b <;> simp [signed]

theorem signed_not (b : Bool) (x : ℝ) : signed (!b) x = signed b (-x) := by
  cases b <;> simp [signed]

/-- An inverse reverses order once for each negative letter. Cutting
the word groups the corresponding factors into two products. -/
theorem orientation_append (U V : Word) :
    orientation (U ++ V) = orientation U * orientation V := by
  induction U with
  | nil => simp [orientation]
  | cons b U ih => rw [List.cons_append, orientation, ih, orientation, mul_assoc]

theorem orientation_cases (W : Word) : orientation W = 1 ∨ orientation W = -1 := by
  induction W with
  | nil => exact Or.inl rfl
  | cons b W ih => cases b <;> rcases ih with h | h <;> simp [orientation, signed, h]

@[simp] theorem orientation_abs (W : Word) : |orientation W| = 1 := by
  rcases orientation_cases W with h | h <;> simp [h]

/-- Changing only the last side reverses the orientation, since the
product for all earlier steps stays the same. -/
theorem orientation_flipLast (h : W ≠ []) : orientation (flipLast W) = -orientation W := by
  induction W using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l b _ =>
    rw [flipLast_concat, orientation_append, orientation_append]
    cases b <;> simp [orientation, signed]

@[simp] theorem turns_zero (W : Word) : turns W 0 = [] := rfl
@[simp] theorem turns_one (W : Word) : turns W 1 = W := by simp [turns]

/-- We can isolate either the first or the last turn. The next two
identities keep both orders available for cutting a repeated word. -/
theorem turns_succ (W : Word) (n : ℕ) : turns W (n+1) = W ++ turns W n := by
  simp [turns, List.replicate_succ]

theorem turns_succ' (W : Word) (n : ℕ) : turns W (n+1) = turns W n ++ W := by
  simp [turns, List.replicate_succ']

theorem turns_add (W : Word) (n m : ℕ) : turns W (n+m) = turns W n ++ turns W m := by
  rw [turns, ← List.replicate_append_replicate, List.flatten_append]
  rfl

@[simp] theorem turns_length (W : Word) (n : ℕ) : (turns W n).length = n * W.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [turns_succ', List.length_append, ih, Nat.succ_mul]

theorem turns_ne_nil (h : W ≠ []) (hn : 0 < n) : turns W n ≠ [] := by
  rw [word_ne_iff, turns_length]
  exact Nat.mul_pos hn ((word_ne_iff W).mp h)

/-- A decreasing inverse is still decreasing after an odd number of
turns and becomes increasing after an even number. -/
theorem orientation_turns (W : Word) (n : ℕ) :
    orientation (turns W n) = orientation W ^ n := by
  induction n with
  | zero => simp [orientation]
  | succ n ih => rw [turns_succ', orientation_append, ih, pow_succ]

end RealPowers
