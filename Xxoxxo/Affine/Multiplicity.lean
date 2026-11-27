/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Mathlib.Data.Finset.Dedup

/-! # Lists of copies of finitely many increments -/

@[expose] public section

namespace Xxoxxo.Affine
variable {I : Type*}

/-- Expand multiplicities into individual copies, in the order of the given kinds. -/
def copies (kinds : List I) (m : I → ℕ) : List I :=
  kinds.flatMap fun i ↦ List.replicate (m i) i

theorem mem_copies {kinds : List I} {m : I → ℕ} {i : I} :
    i ∈ copies kinds m ↔ i ∈ kinds ∧ 0 < m i := by
  simp [copies, List.mem_replicate, Nat.pos_iff_ne_zero]

theorem count_copies [DecidableEq I] (kinds : List I) (m : I → ℕ) (i : I) :
    (copies kinds m).count i = kinds.count i * m i := by
  induction kinds with
  | nil => simp [copies]
  | cons j is ih =>
    change ((List.replicate (m j) j) ++ copies is m).count i = _
    by_cases h : j = i
    · subst j
      simp [ih, Nat.add_mul, Nat.add_comm]
    · simp [List.count_replicate, h, ih]

end Xxoxxo.Affine
end
