/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.FiniteReflection
public meta import Xxoxxo.Affine.FiniteReflection

/-! # The finite anchor comparisons for the stock example -/

namespace Xxoxxo.Decorated

open Xxoxxo.Certificate

public section

theorem close_stock_anchor (two three p₂ p₃ a shifted : Game.{0})
    (h₂ : multiples 2 = two) (h₃ : multiples 3 = three)
    (hp₂ : gameAdd two starNode = p₂) (hp₃ : gameAdd three starNode = p₃)
    (ha : gameFromOptions [p₂] [starNode, upNode] = a) (hs : gameAdd a upNode = shifted)
    (h₁ : GameLE zeroNode a) (h₂' : NoGameLE a zeroNode)
    (h₃' : GameLE a upNode) (h₄ : NoGameLE upNode a)
    (h₅ : GameLE a p₃) (h₆ : NoGameLE a p₂)
    (h₇ : GameLE starNode shifted) (h₈ : NoGameLE starNode a) :
    let A := gameFromOptions [2 • up + star] [star, up]
    0 ≤ A ∧ ¬ A ≤ 0 ∧ A ≤ up ∧ ¬ up ≤ A ∧ A ≤ 3 • up + star ∧
      ¬ A ≤ 2 • up + star ∧ star ≤ A + up ∧ ¬ star ≤ A := by
  let A := gameFromOptions [2 • up + star] [star, up]
  have htwo : 2 • up + star = p₂ := by
    rw [← starNode_eq]
    change gameAdd (multiples 2) starNode = p₂
    rwa [h₂]
  have hthree : 3 • up + star = p₃ := by
    rw [← starNode_eq]
    change gameAdd (multiples 3) starNode = p₃
    rwa [h₃]
  have hA : A = a := by
    dsimp only [A]
    rw [htwo, ← starNode_eq, ← upNode_eq, ha]
  have hshifted : a + up = shifted := by
    rw [← upNode_eq]
    exact hs
  change 0 ≤ A ∧ ¬ A ≤ 0 ∧ A ≤ up ∧ ¬ up ≤ A ∧ A ≤ 3 • up + star ∧
    ¬ A ≤ 2 • up + star ∧ star ≤ A + up ∧ ¬ star ≤ A
  rw [hA, htwo, hthree, hshifted, ← zeroNode_eq, ← starNode_eq, ← upNode_eq]
  exact ⟨h₁, h₂', h₃', h₄, h₅, h₆, h₇, h₈⟩

end

public meta section

open Lean Elab Command Xxoxxo.Affine

private def declareAnchor (offset : Nat) (line : String) : CommandElabM Unit := do
  let [raw, a] ← readIds line | throwError "expected the anchor's two game nodes"
  let g := gameNode a
  let u := gameNode (offset + 2)
  let star := gameNode (offset + 1)
  let zero := gameNode 0
  let two ← certifiedMultiple (offset + 2) 2
  let three ← certifiedMultiple (offset + 2) 3
  let p₂ ← certifiedSum two.game star
  let p₃ ← certifiedSum three.game star
  let shifted ← certifiedSum g u
  let proof := mkAppN (mkConst ``close_stock_anchor)
    #[two.game, three.game, p₂.game, p₃.game, g, shifted.game, two.proof, three.proof,
      p₂.proof, p₃.proof, nodeEquality raw a, shifted.proof, ← gamesLE zero g, ← gamesLE g zero,
      ← gamesLE g u, ← gamesLE u g, ← gamesLE g p₃.game, ← gamesLE g p₂.game,
      ← gamesLE star shifted.game, ← gamesLE star g]
  declareInferred `Xxoxxo.Decorated.AnchorData.checked proof

elab "stock_certificate " offset:num input:str : command =>
  runRows input.getString (declareAnchor offset.getNat)

end

end Xxoxxo.Decorated
