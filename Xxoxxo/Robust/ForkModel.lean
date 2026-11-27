/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board
public import Xxoxxo.Decorated.CappedWords

/-! # The capture rule on a hub with uniform pendants and a path stem -/

@[expose] public section

namespace Xxoxxo.Robust

/-- A hub, uniformly colored pendant leaves, and a path called the stem. -/
structure ForkState where
  leaves : ℕ
  leaf : Stone
  hub : Stone
  stem : Word
  deriving DecidableEq

namespace ForkState

/-- The hub component, if retained, and the separated path. -/
abbrev Move := Option ForkState × Word

def rank (f : ForkState) : ℕ := f.leaves + f.stem.length

def leafMoves (f : ForkState) (p : Stone) : List Move :=
  if 0 < f.leaves ∧ f.hub ≠ f.leaf then
    if p = f.leaf then [(some {f with leaves := f.leaves - 1, hub := f.leaf}, [])]
    else if p = f.hub then [(none, f.stem)] else []
  else []

def hubMoves (f : ForkState) (p : Stone) : List Move :=
  match f.stem with
  | [] => []
  | s :: tail =>
    if f.hub ≠ s then
      if p = f.hub then [(none, f.hub :: tail)]
      else if p = s then [(some {f with hub := p, stem := []}, tail)] else []
    else []

def stemMoves (f : ForkState) (p : Stone) : List Move :=
  (fragments f.stem p).map fun pair => (some {f with stem := pair.1}, pair.2)

def moves (f : ForkState) (p : Stone) : List Move :=
  f.leafMoves p ++ f.hubMoves p ++ f.stemMoves p

theorem rank_lt_of_mem_moves {f g : ForkState} {p : Stone} {w : Word}
    (h : (some g, w) ∈ f.moves p) : g.rank < f.rank := by
  simp only [moves, List.mem_append] at h
  rcases h with (h | h) | h
  · unfold leafMoves at h
    split at h
    next hn =>
      split at h
      · obtain ⟨he, _⟩ := List.mem_singleton.mp h |> Prod.mk.inj
        have he' := Option.some.inj he
        subst g
        simp [rank]
        omega
      · split at h <;> simp at h
    · simp at h
  · unfold hubMoves at h
    cases hs : f.stem with
    | nil => simp [hs] at h
    | cons c tail =>
      simp only [hs] at h
      split at h
      · split at h
        · simp at h
        · split at h
          · obtain ⟨he, _⟩ := List.mem_singleton.mp h |> Prod.mk.inj
            have he' := Option.some.inj he
            subst g
            simp [rank, hs]
          · simp at h
      · simp at h
  · obtain ⟨pair, hp, he⟩ := List.mem_map.mp h
    have he' := Option.some.inj (Prod.mk.inj he).1
    subst g
    exact Nat.add_lt_add_left (fragment_lengths_lt hp).1 _

noncomputable def evaluateMove (assign : ForkState → Game.{0}) (m : Move) : Game.{0} :=
  (m.1.map assign).getD 0 + Xxoxxo.value m.2

noncomputable def optionValues (assign : ForkState → Game.{0}) (f : ForkState) (p : Stone) :
    List Game.{0} := (f.moves p).map (evaluateMove assign)

/-- The capture recurrence for a fork. A vacated hub leaves no live pendant component. -/
noncomputable def value (f : ForkState) : Game.{0} :=
  gameFromOptions
    ((f.moves .x).attach.map fun m =>
      (match _h : m.val.1 with | none => 0 | some g => value g) + Xxoxxo.value m.val.2)
    ((f.moves .o).attach.map fun m =>
      (match _h : m.val.1 with | none => 0 | some g => value g) + Xxoxxo.value m.val.2)
termination_by f.rank
decreasing_by
  all_goals
    apply rank_lt_of_mem_moves (w := m.val.2)
    simpa only [← _h, Prod.eta] using m.property

theorem value_eq_gameFromOptions (f : ForkState) :
    f.value = gameFromOptions (optionValues value f .x) (optionValues value f .o) := by
  conv_lhs => rw [value]
  simp only [optionValues, ← List.attach_map_val (f := evaluateMove value)]
  congr 1 <;> apply List.map_congr_left <;> intro m _
  all_goals
    rcases m with ⟨⟨part, path⟩, _⟩
    cases part <;> rfl

end ForkState

/-- The four phase-two fork shapes indexed by their total number of occupied vertices. -/
def referenceFork (n : ℕ) (hub last : Stone) : ForkState :=
  ⟨2, .x, hub, Decorated.periodic 2 (n - 4) ++ [last]⟩

/-- A black hub and black pendants, with whole oxx blocks down the stem. -/
def blockFork (k t : ℕ) : ForkState :=
  ⟨k, .x, .x, Affine.repeatWord [.o, .x, .x] t⟩

end Xxoxxo.Robust

end
