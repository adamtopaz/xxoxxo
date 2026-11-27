/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut
import Mathlib.Tactic.Abel

/-!
# Options and outcomes of finite sums

An option in a disjunctive sum replaces a single component with one of its options.
The winning conditions below use Conway order, including the two outcomes of a fuzzy game.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

/-- Whether the player `winner` wins a game of the given value when `turn` moves next. -/
def Wins (winner turn : Player) (g : Game.{0}) : Prop :=
  match winner, turn with
  | .left, .left => ¬ g ≤ 0
  | .left, .right => 0 ≤ g
  | .right, .left => g ≤ 0
  | .right, .right => ¬ 0 ≤ g

namespace Cut

/-- The current player needs a winning option. A player moving second must win against all
the opponent's options, including the case in which the opponent has no legal move. -/
theorem wins_iff (Q : Cut) (winner turn : Player) :
    Wins winner turn Q.value ↔
      if turn = winner then ∃ g ∈ Q.options turn, Wins winner (-turn) g
      else ∀ g ∈ Q.options turn, Wins winner (-turn) g := by
  classical
  have hl : (Q.value ≤ 0) ↔ ∀ l ∈ Q.left, ¬ 0 ≤ l := by
    change gameFromOptions _ _ ≤ 0 ↔ _
    rw [zero_eq_gameFromOptions, gameFromOptions_le_iff]
    simp
  have hr : (0 ≤ Q.value) ↔ ∀ r ∈ Q.right, ¬ r ≤ 0 := by
    change 0 ≤ gameFromOptions _ _ ↔ _
    rw [zero_eq_gameFromOptions, gameFromOptions_le_iff]
    simp
  cases winner <;> cases turn <;> simp [Wins, hl, hr]

/-- The sum presentation starting with a distinguished cut. -/
def withComponents (Q : Cut) : List Cut → Cut
  | [] => Q
  | K :: ks => (Q.withComponents ks).add K

@[simp] theorem value_withComponents (Q : Cut) (ks : List Cut) :
    (Q.withComponents ks).value = Q.value + total ks := by
  induction ks with
  | nil => simp [withComponents]
  | cons K ks ih => rw [withComponents, value_add, ih, total_cons]; abel

/-- The option formula marks which component was played in. It applies to repeated components. -/
theorem mem_options_withComponents (Q : Cut) (ks : List Cut) (p : Player) (g : Game.{0}) :
    g ∈ (Q.withComponents ks).options p ↔
      (∃ q ∈ Q.options p, g = q + total ks) ∨
      ∃ K ∈ ks, ∃ a ∈ K.options p, g = Q.value + total ks - K.value + a := by
  induction ks generalizing g with
  | nil => simp [withComponents]
  | cons K ks ih =>
    rw [withComponents, options_add, List.mem_append]
    simp only [List.mem_map, value_withComponents, total_cons, List.mem_cons]
    constructor
    · rintro (⟨g', hg', rfl⟩ | ⟨a, ha, rfl⟩)
      · rcases (ih g').mp hg' with ⟨q, hq, rfl⟩ | ⟨H, hH, a, ha, rfl⟩
        · exact Or.inl ⟨q, hq, by abel⟩
        · exact Or.inr ⟨H, Or.inr hH, a, ha, by abel⟩
      · exact Or.inr ⟨K, Or.inl rfl, a, ha, by abel⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨H, hH, a, ha, rfl⟩)
      · exact Or.inl ⟨_, (ih _).mpr (Or.inl ⟨q, hq, rfl⟩), by abel⟩
      · rcases hH with rfl | hH
        · exact Or.inr ⟨a, ha, by abel⟩
        · exact Or.inl ⟨_, (ih _).mpr (Or.inr ⟨H, hH, a, ha, rfl⟩), by abel⟩

end Cut
end Xxoxxo.Affine
end
