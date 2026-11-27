/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Mathlib.Algebra.Order.UpperLower
public import Xxoxxo.Game.Short

/-! # Composition in the lattice of lower sets

The pointwise sum of two lower sets in an ordered group is already downward
closed. Mathlib supplies the complete lattice and the additive commutative
monoid. We identify its units and its suprema of strictly increasing sequences.
-/

public section

namespace Xxoxxo.Robust

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- A game embeds as the set of all its lower bounds. -/
def principal : G ↪o LowerSet G where
  toFun := LowerSet.Iic
  inj' := LowerSet.Iic_injective
  map_rel_iff' := by intro a b; exact LowerSet.Iic_le

/-- The addition in the lower-set completion extends the group law. -/
theorem principal_add (x y : G) : principal (x + y) = principal x + principal y := by
  change LowerSet.Iic _ = LowerSet.Iic _ + LowerSet.Iic _
  simpa only [lowerClosure_singleton, Set.singleton_add_singleton] using
    (lowerClosure_add_distrib ({x} : Set G) {y})

/-- Addition distributes over arbitrary joins in either variable by commutativity. -/
theorem add_iSup_lowerSet {ι : Sort*} (I : LowerSet G) (J : ι → LowerSet G) :
    I + (⨆ i, J i) = ⨆ i, I + J i := by
  apply SetLike.ext
  intro z
  change (∃ a ∈ I, ∃ b ∈ ⨆ i, J i, a + b = z) ↔ z ∈ ⨆ i, I + J i
  simp only [LowerSet.mem_iSup_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨i, hb⟩, rfl⟩
    exact ⟨i, a, ha, b, hb, rfl⟩
  · rintro ⟨i, a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, ⟨i, hb⟩, rfl⟩

/-- Exactly the principal lower sets have additive inverses. -/
theorem lowerSet_invertible_iff (I : LowerSet G) :
    (∃ J, I + J = 0) ↔ ∃ x, I = principal x := by
  constructor
  · rintro ⟨J, hJ⟩
    have hm : (0 : G) ∈ I + J := by rw [hJ]; exact le_rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := hm
    refine ⟨x, le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ I.lower hz hx)⟩
    have hz' : z + y ∈ I + J := ⟨z, hz, y, hy, rfl⟩
    rw [hJ] at hz'
    change z + y ≤ 0 at hz'
    rwa [← hxy, add_le_add_iff_right] at hz'
  · rintro ⟨x, rfl⟩
    exact ⟨principal (-x), by rw [← principal_add, add_neg_cancel]; rfl⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The supremum of the principal lower sets of a strictly increasing sequence
has no greatest member. -/
theorem iSup_principal_not_principal {a : ℕ → G} (ha : StrictMono a) (x : G) :
    (⨆ n, principal (a n)) ≠ principal x := by
  intro h
  have hx : x ∈ ⨆ n, principal (a n) := by rw [h]; exact le_rfl
  obtain ⟨n, hn⟩ := LowerSet.mem_iSup_iff.mp hx
  have hs : a (n + 1) ∈ ⨆ n, principal (a n) :=
    LowerSet.mem_iSup_iff.mpr ⟨n + 1, le_rfl⟩
  rw [h] at hs
  exact (ha (Nat.lt_succ_self n)).not_ge (hs.trans hn)

/-- Downward-closed sets of short game values, with the pointwise sum. -/
abbrev GameLowerSet := LowerSet ShortValue

end Xxoxxo.Robust
end
