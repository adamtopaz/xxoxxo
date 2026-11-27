/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import CombinatorialGames.Game.Basic
public import CombinatorialGames.Game.Classes
public import CombinatorialGames.Game.Special
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Specifications of the three headline results

The challenge asks for proofs of the three statements at the end of this file.
These definitions use only the upstream game and graph theories. For Clobber,
a stone leaves its source vacant and captures the adjacent opposite-color stone.
Black is Left. The game value is the Conway value of the resulting finite game
tree. The network bound uses the sum of the occupied metric-ball charges.

The statements are intentionally left as proof obligations in this module.
-/

@[expose] public noncomputable section

namespace Xxoxxo.MainStatements

open scoped BigOperators

/-- The Conway value of `{0 | *}`. -/
def up : Game.{0} := Game.mk IGame.up

/-- A short game with a chosen presentation. -/
abbrev ShortForm := {g : IGame.{0} // IGame.Short g}

/-- The Conway game with the supplied Left and Right lists of options. -/
def cutValue (L R : List Game.{0}) : Game.{0} := !{Set.range L.get | Set.range R.get}

/-- Left's winning condition in each starting convention. -/
def leftWins (turn : Player) (g : Game.{0}) : Prop :=
  turn.cases (¬ g ≤ 0) (0 ≤ g)

/-- Every value in the torsion group has a short presentation with all followers in the group. -/
def ClosedShortPresentations (T : AddSubgroup Game.{0}) : Prop :=
  ∀ γ : T, ∃ g : ShortForm, Game.mk g.val = γ.val ∧
    ∀ f, IGame.WSubposition f g.val → Game.mk f ∈ T

/-- The comparison game after translating the cut and anchor by the same shift. -/
def translatedDifference (A : ShortForm) (L R : List ShortForm) (shift : Game.{0}) : Game.{0} :=
  cutValue (L.map (fun g ↦ Game.mk g.val + shift)) (R.map (fun g ↦ Game.mk g.val + shift)) -
    (Game.mk A.val + shift)

/-- Negate a short game in its chosen presentation. -/
def negative (A : ShortForm) : ShortForm :=
  ⟨-A.val, @IGame.Short.neg A.val A.property⟩

/-- The followers of the given positions, including the positions themselves. -/
abbrev Followers (seeds : List ShortForm) :=
  {g : ShortForm // ∃ s ∈ seeds, IGame.WSubposition g.val s.val}

/-- The row-width cutoff for a short cut compared with a short anchor. The first row
indexes cut-option followers and negative-anchor followers. The second row only
indexes negative-anchor followers. Both index torsion values and starting players. -/
def translationCutoff (A : ShortForm) (L R : List ShortForm) (T : AddSubgroup Game.{0}) : ℕ :=
  Nat.card ((Followers (L ++ R) × Followers [negative A]) × T × Player) +
    Nat.card (Followers [negative A] × T × Player)

/-- The two comparison flags stabilize for nonnegative increments with finite torsion options. -/
abbrev ShortTorsionTranslationStabilization : Prop :=
  ∀ (A : ShortForm) (L R : List ShortForm) (l r : List Game.{0})
    (T : AddSubgroup Game.{0}) [Finite T],
    ClosedShortPresentations T →
    (∀ q ∈ l ++ r, q ∈ T) →
    0 ≤ cutValue l r →
    let N := translationCutoff A L R T
    ∀ n ≥ N, ∀ turn,
      leftWins turn (translatedDifference A L R (n • cutValue l r)) ↔
      leftWins turn (translatedDifference A L R (N • cutValue l r))

/-- A finite occupied set and a color at each vertex. Only occupied colors matter. -/
structure Position (V : Type) where
  occupied : Finset V
  black : V → Bool

/-- The mover's stone can capture an adjacent occupied stone of the opposite color. -/
def Legal {V : Type} (G : SimpleGraph V) (x : Position V) (black : Bool) (s t : V) : Prop :=
  s ∈ x.occupied ∧ t ∈ x.occupied ∧ G.Adj s t ∧ x.black s = black ∧ x.black t = !black

/-- Vacate the source and put the mover's color on the target. -/
def capture {V : Type} [DecidableEq V] (x : Position V) (black : Bool) (s t : V) : Position V :=
  ⟨x.occupied.erase s, Function.update x.black t black⟩

/-- The finite Clobber game tree cut out by the graph and the occupied position. -/
def graphForm {V : Type} [DecidableEq V] (G : SimpleGraph V) (x : Position V) : IGame.{0} :=
  WellFounded.fix (C := fun _ : Position V ↦ IGame.{0})
    (measure (fun x : Position V ↦ x.occupied.card)).wf
    (fun y descend ↦
      !{Set.range (fun m : {m : V × V // Legal G y true m.1 m.2} ↦
          descend (capture y true m.val.1 m.val.2) (Finset.card_erase_lt_of_mem m.property.1)) |
        Set.range (fun m : {m : V × V // Legal G y false m.1 m.2} ↦
          descend (capture y false m.val.1 m.val.2) (Finset.card_erase_lt_of_mem m.property.1))})
    x

/-- The normal-play value of a graph Clobber position. -/
def graphValue {V : Type} [DecidableEq V] (G : SimpleGraph V) (x : Position V) : Game.{0} :=
  Game.mk (graphForm G x)

/-- The usual path on `n` consecutively numbered vertices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun {_ _} h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ h.elim (Nat.succ_ne_self i.val) (Nat.succ_ne_self i.val)⟩

/-- The value of a fully occupied path with the specified colors. -/
def pathValue {n : ℕ} (black : Fin n → Bool) : Game.{0} :=
  graphValue (pathGraph n) ⟨Finset.univ, black⟩

/-- The original conjecture for the word consisting of `t` copies of `xxo`. -/
abbrev OriginalXXO : Prop :=
  ∀ t : ℕ, @pathValue (3 * t) (fun i ↦ decide (i.val % 3 ≠ 2)) = ((t + 1) / 2) • up

/-- An error band measured in copies of up. -/
def Within (k : ℕ) (reference actual : Game.{0}) : Prop :=
  reference - k • up ≤ actual ∧ actual ≤ reference + k • up

/-- The graph retaining only edges with both endpoints occupied. -/
def occupiedGraph {V : Type} (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ s ∧ j ∈ s
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- A closed ball in the occupied graph, restricted to occupied vertices. -/
def editBall {V : Type} (G : SimpleGraph V) (s : Finset V) (radius : ℕ) (v : V) : Finset V := by
  classical
  exact s.filter (fun w ↦ (occupiedGraph G s).edist v w ≤ radius)

/-- A changed color charges one ball. An added edge charges the union of its endpoints' balls. -/
def editCharge {V : Type} [LinearOrder V] (G H : SimpleGraph V) (s : Finset V) (radius : ℕ)
    (actual reference : V → Bool) : ℕ := by
  classical
  exact (∑ v ∈ s.filter (fun v ↦ actual v ≠ reference v), (editBall G s radius v).card) +
    ∑ e ∈ (s ×ˢ s).filter (fun e ↦ e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬H.Adj e.1 e.2),
      (editBall G s radius e.1 ∪ editBall G s radius e.2).card

/-- The color at an index in the repeating word. -/
def periodicLetter (word : List Bool) (i : ℕ) : Bool := word[i % word.length]?.getD true

/-- Repeat a word in the interior, with freely chosen endpoint colors. -/
def periodicColor (word : List Bool) (n : ℕ) (phase : Fin word.length)
    (left right : Bool) (i : Fin n) : Bool :=
  if i.val = 0 then left
  else if n - 1 - i.val = 0 then right
  else periodicLetter word (phase.val + (i.val - 1))

/-- The periodic word and the affine residual certificate for one reference color motif. -/
structure PeriodicMotif (P E : ℕ) where
  word : List Bool
  hasBlack : true ∈ word
  hasWhite : false ∈ word
  offset : ℕ
  word_length : word.length ≤ P
  period : ℕ
  period_pos : 0 < period
  step : Game.{0}
  residual : ℕ
  drift : ℕ
  step_bound : Within drift 0 step
  residual_bound : ∀ n phase left right,
    Within residual ((n / period) • step) (pathValue (periodicColor word n phase left right))
  error_le : 3 * residual + drift ≤ E

/-- The unmodified baseline color in absolute path coordinates. -/
def PeriodicMotif.color {P E : ℕ} (motif : PeriodicMotif P E) (i : ℕ) : Bool :=
  periodicLetter motif.word (motif.offset + i)

/-- Only endpoints of occupied reference intervals may differ from the motif. -/
def InteriorColors {n : ℕ} (H : SimpleGraph (Fin n)) (color : Fin n → Bool)
    (x : Position (Fin n)) : Prop :=
  ∀ i ∈ x.occupied, ∀ l ∈ x.occupied, ∀ r ∈ x.occupied,
    l.val + 1 = i.val → i.val + 1 = r.val → H.Adj l i → H.Adj i r → x.black i = color i

/-- The edit-ball estimate for a network of periodic paths with certified affine residuals. -/
abbrev PeriodicNetworkEditBound : Prop :=
  ∀ {n P E C : ℕ} {I : Type} (motif : I → PeriodicMotif P E) (label : Fin n → I)
    {H G : SimpleGraph (Fin n)} {actual reference : Position (Fin n)},
    H ≤ pathGraph n →
    H ≤ G →
    (∀ u v, H.Adj u v → label u = label v) →
    2 * E ≤ C →
    E + 3 ≤ C →
    actual.occupied = reference.occupied →
    InteriorColors H (fun v ↦ (motif (label v)).color v.val) reference →
    Within (C * editCharge G H actual.occupied (P + 2) actual.black reference.black)
      (graphValue H reference) (graphValue G actual)

end Xxoxxo.MainStatements

end

public section

namespace Xxoxxo.MainResults

open MainStatements

theorem original_xxo : OriginalXXO := by
  sorry

theorem short_torsion_translation_stabilization : ShortTorsionTranslationStabilization := by
  sorry

theorem periodic_network_edit_bound : PeriodicNetworkEditBound := by
  sorry

end Xxoxxo.MainResults
