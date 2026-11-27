/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Window
public import Xxoxxo.Board

/-! # A move system for a length-indexed family of Clobber words -/

public noncomputable section

namespace Xxoxxo.Affine

/-- The literal data and capture closure of a length-indexed family. -/
structure WordFamily (Shape : Type) where
  /-- Render a word of the given length and shape. -/
  word : ℕ × Shape → Word
  /-- The first coordinate is the actual length. -/
  length_word : ∀ x, (word x).length = x.1
  /-- The two fragments of each move can be rendered at their shorter lengths. -/
  closed : ∀ x p pair, pair ∈ fragments (word x) p →
    ∃ a b, pair.1 = word (pair.1.length, a) ∧ pair.2 = word (pair.2.length, b)

namespace WordFamily

variable {Shape : Type} (F : WordFamily Shape)

/-- The finite presentation from the fragment values in a Clobber word. -/
@[expose] def moveCut (assign : Word → Game.{0}) (w : Word) : Cut :=
  ⟨optionValues assign w .x, optionValues assign w .o⟩

/-- A Conway player owns the corresponding Clobber color. -/
@[expose] def playerStone : Player → Stone
  | .left => .x
  | .right => .o

private def fragmentShapes (x : ℕ × Shape) (p : Stone)
    (pair : {f // f ∈ fragments (F.word x) p}) :
    {ab : Shape × Shape //
      pair.val.1 = F.word (pair.val.1.length, ab.1) ∧
      pair.val.2 = F.word (pair.val.2.length, ab.2)} :=
  Classical.choice <| by
    obtain ⟨a, b, ha, hb⟩ := F.closed x p pair.val pair.property
    exact ⟨⟨(a, b), ha, hb⟩⟩

private def wordMove (x : ℕ × Shape) (p : Stone)
    (pair : {f // f ∈ fragments (F.word x) p}) : Move (ℕ × Shape) :=
  let types := (fragmentShapes F x p pair).val
  ⟨[(pair.val.1.length, types.1), (pair.val.2.length, types.2)], 0⟩

/-- Interpret legal captures as the sum of the two smaller rendered fragments. -/
def system : MoveSystem (ℕ × Shape) where
  smaller y x := y.1 < x.1
  wellFounded := (measure (fun x : ℕ × Shape => x.1)).wf
  moves p x := (fragments (F.word x) (playerStone p)).attach.map
    (wordMove F x (playerStone p))
  move_smaller p x m hm y hy := by
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl, hr⟩ := fragment_lengths_lt pair.property
    rw [F.length_word] at hl hr
    simp only [wordMove, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hl
    · exact hr

theorem system_smaller (x y : ℕ × Shape) (h : F.system.smaller y x) : y.1 < x.1 := h

private theorem wordMove_eval (x : ℕ × Shape) (p : Stone)
    (pair : {f // f ∈ fragments (F.word x) p}) (assign : Word → Game.{0}) :
    (wordMove F x p pair).eval (assign ∘ F.word) = assign pair.val.1 + assign pair.val.2 := by
  obtain ⟨ha, hb⟩ := (fragmentShapes F x p pair).property
  simp [Move.eval, wordMove, ← ha, ← hb]

theorem system_options (x : ℕ × Shape) (p : Player) (assign : Word → Game.{0}) :
    (F.system.cut (assign ∘ F.word) x).options p =
      optionValues assign (F.word x) (playerStone p) := by
  rw [MoveSystem.cut_options]
  change ((fragments (F.word x) (playerStone p)).attach.map
    (wordMove F x (playerStone p))).map _ = _
  rw [List.map_map]
  calc
    _ = (fragments (F.word x) (playerStone p)).attach.map
        (fun pair => assign pair.val.1 + assign pair.val.2) := by
      apply List.map_congr_left
      intro pair _
      exact wordMove_eval F x (playerStone p) pair assign
    _ = _ := List.attach_map_val (f := fun pair : Word × Word => assign pair.1 + assign pair.2)

theorem system_cut (x : ℕ × Shape) (assign : Word → Game.{0}) :
    F.system.cut (assign ∘ F.word) x = moveCut assign (F.word x) := by
  have hL := system_options F x .left assign
  have hR := system_options F x .right assign
  change Cut.left _ = _ at hL
  change Cut.right _ = _ at hR
  cases hcut : F.system.cut (assign ∘ F.word) x with
  | mk l r =>
    rw [hcut] at hL hR
    exact congrArg₂ Cut.mk hL hR

theorem system_actual (x : ℕ × Shape) :
    (value ∘ F.word) x = (F.system.cut (value ∘ F.word) x).value := by
  rw [system_cut]
  exact value_eq_gameFromOptions _

/-- Agreement of all smaller rendered values identifies the two option lists. -/
theorem optionValues_eq (x : ℕ × Shape) (p : Stone) (assign : Word → Game.{0})
    (h : ∀ n < x.1, ∀ t, assign (F.word (n, t)) = value (F.word (n, t))) :
    optionValues assign (F.word x) p = optionValues value (F.word x) p := by
  unfold optionValues
  apply List.map_congr_left
  intro pair hp
  obtain ⟨hl, hr⟩ := fragment_lengths_lt hp
  obtain ⟨a, b, ha, hb⟩ := F.closed x p pair hp
  have he₁ := h pair.1.length (by simpa only [F.length_word] using hl) a
  have he₂ := h pair.2.length (by simpa only [F.length_word] using hr) b
  rw [← ha] at he₁
  rw [← hb] at he₂
  rw [he₁, he₂]

end WordFamily

end Xxoxxo.Affine

end
