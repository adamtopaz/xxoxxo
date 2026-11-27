/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Range

/-! # Clobber on a finite occupied graph

The ambient vertex type can be arbitrary. Only the finitely many occupied
vertices can serve as sources or targets. A move erases its source and changes
the target color to the mover's color.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

/-- The finite occupied vertices and their colors. Colors outside the set are ignored. -/
@[ext] structure Position (V : Type) where
  /-- The vertices carrying stones. -/
  occupied : Finset V
  /-- The color of each occupied vertex. -/
  color : V → Stone

variable {V : Type} [DecidableEq V]

/-- The stone at the vertex, if it is occupied. -/
def Position.site (x : Position V) (v : V) : Option Stone :=
  if v ∈ x.occupied then some (x.color v) else none

/-- A move takes a player's stone to an adjacent occupied opposite-color vertex. -/
def Legal (G : SimpleGraph V) (x : Position V) (p : Stone) (s t : V) : Prop :=
  s ∈ x.occupied ∧ t ∈ x.occupied ∧ G.Adj s t ∧ x.color s = p ∧ x.color t = p.other

/-- Vacate the source and replace the target's stone. -/
def capture (x : Position V) (p : Stone) (s t : V) : Position V :=
  ⟨x.occupied.erase s, Function.update x.color t p⟩

/-- Restrict play to the occupied vertices in a given part of the host. -/
def restrict (x : Position V) (s : Finset V) : Position V :=
  ⟨x.occupied ∩ s, x.color⟩

omit [DecidableEq V] in
/-- The two directions on an opposite-color edge give the two players corresponding moves. -/
theorem Legal.other {G : SimpleGraph V} {x : Position V} {p : Stone} {s t : V}
    (h : Legal G x p s t) : Legal G x p.other t s := by
  obtain ⟨hs, ht, hst, hsp, htp⟩ := h
  refine ⟨ht, hs, hst.symm, htp, ?_⟩
  rw [hsp]
  cases p <;> rfl

/-- The list of adjacent ordered pairs that admit captures by the player. -/
def moves (G : SimpleGraph V) (x : Position V) (p : Stone) : List (V × V) := by
  classical
  exact x.occupied.toList.flatMap fun s =>
    x.occupied.toList.filterMap fun t => if Legal G x p s t then some (s,t) else none

omit [DecidableEq V] in
@[simp] theorem mem_moves {G : SimpleGraph V} {x : Position V} {p : Stone} {m : V × V} :
    m ∈ moves G x p ↔ Legal G x p m.1 m.2 := by
  classical
  rcases m with ⟨s,t⟩
  unfold moves
  simp only [List.mem_flatMap, Finset.mem_toList, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, b, _, h⟩
    split at h
    · rename_i hLegal
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hLegal
    · contradiction
  · intro h
    exact ⟨s, h.1, t, h.2.1, by simp only [h, ite_true]⟩

theorem capture_card_lt {G : SimpleGraph V} {x : Position V} {p : Stone} {s t : V}
    (h : Legal G x p s t) : (capture x p s t).occupied.card < x.occupied.card :=
  Finset.card_erase_lt_of_mem h.1

/-- The finite partizan game with the ordinary graph Clobber moves. -/
def form (G : SimpleGraph V) (x : Position V) : IGame.{0} :=
  !{optionSet ((moves G x .x).attach.map fun m =>
      form G (capture x .x m.val.1 m.val.2)) |
    optionSet ((moves G x .o).attach.map fun m =>
      form G (capture x .o m.val.1 m.val.2))}
termination_by x.occupied.card
decreasing_by all_goals exact capture_card_lt (mem_moves.mp m.property)

/-- The Conway value of a graph Clobber position. -/
def value (G : SimpleGraph V) (x : Position V) : Game.{0} := Game.mk (form G x)

/-- The list of option values for one of the players. -/
def options (G : SimpleGraph V) (x : Position V) (p : Stone) : List Game.{0} :=
  (moves G x p).map fun m => value G (capture x p m.1 m.2)

private theorem form_eq (G : SimpleGraph V) (x : Position V) :
    form G x = !{optionSet ((moves G x .x).map fun m => form G (capture x .x m.1 m.2)) |
      optionSet ((moves G x .o).map fun m => form G (capture x .o m.1 m.2))} := by
  conv_lhs => rw [form]
  apply IGame.ofSets_inj.mpr
  exact ⟨congrArg optionSet (List.attach_map_val (f := fun m : V × V =>
      form G (capture x .x m.1 m.2))),
    congrArg optionSet (List.attach_map_val (f := fun m : V × V =>
      form G (capture x .o m.1 m.2)))⟩

/-- The value is given by the two lists of legal captures. -/
theorem value_eq_gameFromOptions (G : SimpleGraph V) (x : Position V) :
    value G x = gameFromOptions (options G x .x) (options G x .o) := by
  have h := gameFromOptions_map_mk
    ((moves G x .x).map fun m => form G (capture x .x m.1 m.2))
    ((moves G x .o).map fun m => form G (capture x .o m.1 m.2))
  unfold value
  rw [form_eq G x]
  simpa only [value, options, List.map_map, Function.comp_def] using h.symm

@[simp] theorem mem_options {G : SimpleGraph V} {x : Position V} {p : Stone} {g : Game.{0}} :
    g ∈ options G x p ↔ ∃ s t, Legal G x p s t ∧ g = value G (capture x p s t) := by
  rw [options, List.mem_map]
  constructor
  · rintro ⟨⟨s,t⟩, hm, rfl⟩
    exact ⟨s,t, mem_moves.mp hm, rfl⟩
  · rintro ⟨s,t,h,rfl⟩
    exact ⟨(s,t), mem_moves.mpr h, rfl⟩

/-- The color associated with a move in a Conway presentation. -/
def playerStone : Player → Stone
  | .left => .x
  | .right => .o

theorem mem_form_moves {G : SimpleGraph V} {x : Position V} {p : Player} {g : IGame.{0}} :
    g ∈ (form G x).moves p ↔
      ∃ s t, Legal G x (playerStone p) s t ∧ g = form G (capture x (playerStone p) s t) := by
  rw [form_eq]
  have h : (!{optionSet ((moves G x .x).map fun m => form G (capture x .x m.1 m.2)) |
      optionSet ((moves G x .o).map fun m => form G (capture x .o m.1 m.2))}).moves p =
      optionSet ((moves G x (playerStone p)).map fun m =>
        form G (capture x (playerStone p) m.1 m.2)) := by cases p <;> simp [playerStone]
  rw [h, mem_optionSet, List.mem_map]
  constructor
  · rintro ⟨⟨s,t⟩, hm, rfl⟩
    exact ⟨s,t, mem_moves.mp hm, rfl⟩
  · rintro ⟨s,t,h,rfl⟩
    exact ⟨(s,t), mem_moves.mpr h, rfl⟩

/-- Every finite graph Clobber position is a short game. -/
instance short_form (G : SimpleGraph V) (x : Position V) : IGame.Short (form G x) := by
  induction x using (measure fun x : Position V => x.occupied.card).wf.induction with
  | h x ih =>
    apply IGame.Short.mk
    intro p
    constructor
    · rw [form_eq]
      cases p <;> simp only [IGame.moves_left_ofSets, IGame.moves_right_ofSets, optionSet]
      all_goals exact Set.finite_range _
    · intro g hg
      obtain ⟨s,t,hy,rfl⟩ := mem_form_moves.mp hg
      exact ih _ (capture_card_lt hy)

/-- A capture across an opposite-color edge has a reverse move for the other player.
The same holds at every follower of a graph Clobber game. -/
instance dicotic_form (G : SimpleGraph V) (x : Position V) : IGame.Dicotic (form G x) := by
  induction x using (measure fun x : Position V => x.occupied.card).wf.induction with
  | h x ih =>
    apply IGame.Dicotic.mk
    · have he (p : Player) : ((form G x).moves p).Nonempty ↔
          ∃ s t, Legal G x (playerStone p) s t := by
        constructor
        · rintro ⟨g, hg⟩
          obtain ⟨s, t, hl, _⟩ := mem_form_moves.mp hg
          exact ⟨s, t, hl⟩
        · rintro ⟨s, t, h⟩
          exact ⟨_, mem_form_moves.mpr ⟨s, t, h, rfl⟩⟩
      rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty, he, he]
      apply not_congr
      constructor
      · rintro ⟨s, t, h⟩
        exact ⟨t, s, h.other⟩
      · rintro ⟨s, t, h⟩
        exact ⟨t, s, h.other⟩
    · intro p g hg
      obtain ⟨s, t, h, rfl⟩ := mem_form_moves.mp hg
      exact ih _ (capture_card_lt h)

/-- A position without legal captures for either player has zero value. -/
theorem value_zero_of_no_captures (G : SimpleGraph V) (x : Position V)
    (h : ∀ p s t, ¬Legal G x p s t) : value G x = 0 := by
  rw [value_eq_gameFromOptions, zero_eq_gameFromOptions]
  have hm (p) : moves G x p = [] := List.eq_nil_iff_forall_not_mem.mpr (fun m hm =>
    h p m.1 m.2 (mem_moves.mp hm))
  simp [options, hm]

end Xxoxxo.Robust

end
