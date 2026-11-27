/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Stock
public import Xxoxxo.Certificate.Kernel

/-! # Finite game forms for the four-touch certificate -/

@[expose] public section

namespace Xxoxxo.Robust

open Xxoxxo.Certificate

/-- A finite game form with its two lists of options. -/
inductive ComparisonTree
  | node (left right : List ComparisonTree)

namespace ComparisonTree

/-- The game value represented by a finite game form. -/
noncomputable def value : ComparisonTree → Game.{0}
  | .node left right => gameFromOptions
      (left.attach.map fun g => value g.val)
      (right.attach.map fun g => value g.val)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem g.property
    simp_wf
    omega

theorem value_node (L R : List ComparisonTree) :
    value (.node L R) = gameFromOptions (L.map value) (R.map value) := by
  conv_lhs => rw [value]
  simp only [List.attach_map_val (f := value)]

def moves : ComparisonTree → Player → List ComparisonTree
  | .node left right => Player.cases left right

/-- Tree size bounds every sequence of moves from a chosen form. -/
noncomputable def arena : Decorated.Arena ComparisonTree where
  moves := moves
  rank := sizeOf
  decreases := by
    rintro ⟨L, R⟩ p h hm
    cases p
    · have hs := List.sizeOf_lt_of_mem (show h ∈ L from hm)
      simp
      omega
    · have hs := List.sizeOf_lt_of_mem (show h ∈ R from hm)
      simp
      omega
  value := value
  equation := by rintro ⟨L, R⟩; exact value_node L R

theorem certify_node (L R : List ComparisonTree) (ls rs : List Game.{0})
    (hL : L.map value = ls) (hR : R.map value = rs) :
    value (.node L R) = gameFromOptions ls rs := by
  rw [value_node, hL, hR]

/-- Both possible parities of the residual star are positive after four touches. -/
def FourPositive (q f : Game.{0}) : Prop :=
  0 < q + f + 4 • up ∧ 0 < q + f + 4 • up + star

theorem four_positive_mono (a b q f : Game.{0}) (ha : GameLE a q) (hb : GameLE b f)
    (h : FourPositive a b) : FourPositive q f := by
  have hq : a + b + 4 • up ≤ q + f + 4 • up := add_le_add (add_le_add ha hb) le_rfl
  exact ⟨h.1.trans_le hq, h.2.trans_le (add_le_add hq le_rfl)⟩

theorem close_positive (g : Game.{0}) (h : GameLE zeroNode g) (hn : NoGameLE g zeroNode) :
    0 < g := by
  rw [← zeroNode_eq]
  exact lt_iff_le_not_ge.mpr ⟨h, hn⟩

theorem close_four (q f four total shifted starred : Game.{0})
    (h₄ : multiples 4 = four) (h₁ : gameAdd q f = total)
    (h₂ : gameAdd total four = shifted) (h₃ : gameAdd shifted starNode = starred)
    (p₂ : 0 < shifted) (p₃ : 0 < starred) : FourPositive q f := by
  change 0 < gameAdd (gameAdd q f) (multiples 4) ∧
    0 < gameAdd (gameAdd (gameAdd q f) (multiples 4)) star
  rw [h₁, h₄, h₂, ← starNode_eq, h₃]
  exact ⟨p₂, p₃⟩

/-- Positive exits at the present form and at every descendant form. -/
inductive Good (q : Game.{0}) : ComparisonTree → Prop
  | node (L R : List ComparisonTree)
      (here : FourPositive q (value (.node L R)))
      (children : ∀ f ∈ L ++ R, Good q f) : Good q (.node L R)

theorem good_at {q : Game.{0}} {t : ComparisonTree} (h : Good q t) :
    FourPositive q (value t) := by
  cases h with | node _ _ here _ => exact here

theorem good_move {q : Game.{0}} {t f : ComparisonTree} {p : Player}
    (h : Good q t) (hf : f ∈ arena.moves t p) : Good q f := by
  cases h with
  | node L R _ children =>
    apply children
    cases p
    · exact List.mem_append_left R hf
    · exact List.mem_append_right L hf

theorem Good.of_reachable {q : Game.{0}} {t f : ComparisonTree} (h : Good q t)
    (reach : Relation.ReflTransGen (fun a b => ∃ p, b ∈ arena.moves a p) t f) :
    FourPositive q (arena.value f) := by
  suffices Good q f from good_at this
  induction reach with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨p, hp⟩ := step
    exact good_move ih hp

end ComparisonTree

theorem forall_mem_nil_certificate {α : Type*} (P : α → Prop) :
    ∀ x ∈ ([] : List α), P x := by simp

theorem forall_mem_cons_certificate {α : Type*} (P : α → Prop) (x : α) (xs : List α)
    (head : P x) (tail : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  simpa only [List.forall_mem_cons] using And.intro head tail

end Xxoxxo.Robust

end
