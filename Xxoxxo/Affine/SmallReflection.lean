/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.SmallRules
public import Xxoxxo.Affine.FiniteReflection
public meta import Xxoxxo.Affine.FiniteReflection

/-! # Closed certificates for exact shifts, endpoint seeds, and cycles -/

namespace Xxoxxo.Affine

open Xxoxxo.Certificate

public section

theorem cycle_target_two : cycleTarget 2 = zeroNode := by
  simp [cycleTarget, zeroNode_eq]

theorem cycle_target_multiple (t : Nat) (a : Game.{0}) (hne : decide (t = 2) = false)
    (h : multiples ((t + 1) / 2) = a) : cycleTarget t = a := by
  unfold cycleTarget
  rw [ite_eq_right (of_decide_eq_false hne)]
  exact h

end

public meta section

open Lean Elab Command

private def declareZero (offset : Nat) (ns phase left right long short : String) :
    CommandElabM Unit := do
  let n ← readNat ns
  let (p, d, kind) ← match offset with
    | 1000000 => pure (``xxoo, 4, "xxoo_zero")
    | 2000000 => pure (``xxxxoo, 6, "xxxxoo_zero")
    | _ => throwError "zero-period row belongs to a zero-period batch"
  let background := mkConst p
  let ends ← pathEndsExpr background (← readNat phase) left right
  let lhs ← certifiedValue (← readNat long)
  let rhs ← certifiedValue (← readNat short)
  let proof := mkAppN (mkConst ``equal_word_values)
    #[familyExpr background ends n, familyExpr background ends (n - d), lhs.game, rhs.game,
      lhs.proof, rhs.proof, ← gamesEqual lhs.game rhs.game]
  declareInferred (caseName kind [ns, phase, left, right]) proof

private def declareSeed (offset : Nat) (tag ts id target : String) : CommandElabM Unit := do
  let t ← readNat ts
  let a ← certifiedValue (← readNat id)
  let eq ← gamesEqual a.game (gameNode (← readNat target))
  let (kind, proof) ← match tag with
    | "l" =>
      pure ("xxoo_left_seed", mkApp4 (mkConst ``close_xxoo_left)
        (mkNatLit t) a.game a.proof eq)
    | "r" =>
      pure ("xxoo_right_seed", mkApp4 (mkConst ``close_xxoo_right)
        (mkNatLit t) a.game a.proof eq)
    | "b" =>
      pure ("xxoo_both_seed", mkApp4 (mkConst ``close_xxoo_both)
        (mkNatLit t) a.game a.proof eq)
    | "j" => do
      let sum ← certifiedSum (gameNode (offset + 2)) (gameNode (offset + 1))
      pure ("xxxxoo_left_seed", mkApp6 (mkConst ``close_xxxxoo_left)
        (mkNatLit t) a.game sum.game a.proof sum.proof eq)
    | _ => throwError "expected a seed row"
  declareInferred (caseName kind [ts]) proof

private def cycleTargetProof (offset t : Nat) : CommandElabM CertifiedGame := do
  if t == 2 then return ⟨mkConst ``cycle_target_two, gameNode 0⟩
  let m ← certifiedMultiple (offset + 2) ((t + 1) / 2)
  let falseProof := reflexivity (mkConst ``Bool) 0 (mkConst ``Bool.false)
  return ⟨mkApp4 (mkConst ``cycle_target_multiple) (mkNatLit t) m.game falseProof m.proof,
    m.game⟩

private def declareCycle (offset : Nat) (tag ts left right raw result : String) :
    CommandElabM Unit := do
  let t ← readNat ts
  let l ← certifiedValue (← readNat left)
  let r ← certifiedValue (← readNat right)
  let g := gameNode (← readNat result)
  let cut := nodeEquality (← readNat raw) (← readNat result)
  if tag == "c" then
    let target ← cycleTargetProof offset t
    let ht := mkAppN (mkConst ``Eq.trans [2])
      #[gameType, mkApp (mkConst ``cycleTarget) (mkNatLit t), target.game, g, target.proof,
        ← gamesEqual target.game g]
    let proof := mkAppN (mkConst ``close_cycle_base)
      #[mkNatLit t, l.game, r.game, g, l.proof, r.proof, cut, ht]
    declareInferred (caseName "cycle_base" [ts]) proof
  else
    let four ← certifiedMultiple (offset + 2) 4
    let three ← certifiedMultiple (offset + 2) 3
    let tail ← certifiedSum three.game (gameNode (offset + 1))
    let ls ← certifiedSum l.game four.game
    let rs ← certifiedSum r.game four.game
    let gs ← certifiedSum g tail.game
    let proof := mkAppN (mkConst ``close_cycle_witness)
      #[mkNatLit t, l.game, r.game, g, four.game, three.game, tail.game, ls.game, rs.game,
        gs.game, l.proof, r.proof, cut, four.proof, three.proof, tail.proof, ls.proof,
        rs.proof, gs.proof, ← gamesLE g ls.game, ← gamesLE rs.game gs.game]
    declareInferred (caseName "cycle_witness" [ts]) proof

private def declareFour (offset target : Nat) : CommandElabM Unit := do
  let four ← certifiedMultiple (offset + 2) 4
  let three ← certifiedMultiple (offset + 2) 3
  let tail ← certifiedSum three.game (gameNode (offset + 1))
  let proof := mkAppN (mkConst ``close_four_up)
    #[four.game, three.game, tail.game, four.proof, three.proof, tail.proof,
      ← gamesEqual four.game (gameNode target)]
  declareInferred (caseName "four_up" []) proof

private def declareSmall (offset : Nat) (line : String) : CommandElabM Unit := do
  match line.splitOn " " with
  | ["z", n, phase, left, right, long, short] =>
    declareZero offset n phase left right long short
  | [tag, t, id, target] => declareSeed offset tag t id target
  | ["p", target] => declareFour offset (← readNat target)
  | [tag, t, left, right, raw, result] =>
    declareCycle offset tag t left right raw result
  | _ => throwError "invalid closed affine certificate row"

elab "affine_certificate_small " offset:num input:str : command =>
  runRows input.getString (declareSmall offset.getNat)

end

end Xxoxxo.Affine
