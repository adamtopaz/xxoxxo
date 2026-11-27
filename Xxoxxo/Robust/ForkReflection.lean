/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ForkModel
public import Xxoxxo.Affine.FiniteReflection
public meta import Xxoxxo.Affine.FiniteReflection

/-! # Check concrete values and the finite cutoff for the fork recurrence -/

namespace Xxoxxo.Robust

open Xxoxxo.Certificate Affine

@[expose] public section

noncomputable abbrev movedForkValue (part : Option ForkState) : Game.{0} :=
  (part.map ForkState.value).getD 0

theorem fork_map_cons (part : Option ForkState) (path : Word) (tail : List ForkState.Move)
    (a b c : Game.{0}) (results : List Game.{0}) (ha : movedForkValue part = a)
    (hb : Xxoxxo.value path = b) (sum : gameAdd a b = c)
    (hs : tail.map (ForkState.evaluateMove ForkState.value) = results) :
    ((part, path) :: tail).map (ForkState.evaluateMove ForkState.value) = c :: results := by
  change gameAdd (movedForkValue part) (Xxoxxo.value path) ::
    tail.map (ForkState.evaluateMove ForkState.value) = c :: results
  rw [ha, hb, sum, hs]

theorem close_fork_options (f : ForkState) (p : Stone) (moves : List ForkState.Move)
    (results : List Game.{0}) (h : f.moves p = moves)
    (hs : moves.map (ForkState.evaluateMove ForkState.value) = results) :
    f.optionValues ForkState.value p = results := by
  rwa [ForkState.optionValues, h]

theorem close_fork_value (f : ForkState) (L R : List Game.{0}) (a : Game.{0})
    (hl : f.optionValues ForkState.value .x = L) (hr : f.optionValues ForkState.value .o = R)
    (he : gameFromOptions L R = a) : f.value = a := by
  rwa [ForkState.value_eq_gameFromOptions, hl, hr]

theorem close_fork_shift (f g : ForkState) (a b c : Game.{0}) (hf : f.value = a)
    (hg : g.value = b) (sum : gameAdd b upNode = c) (he : a = c) :
    f.value = g.value + up := by
  rw [hf, hg, ← upNode_eq]
  change a = gameAdd b upNode
  rwa [sum]

abbrev ForkWitnesses (f : ForkState) : Prop :=
  (∃ l ∈ f.optionValues ForkState.value .x, f.value ≤ l + 2 • up) ∧
  (∃ r ∈ f.optionValues ForkState.value .o, r + up ≤ f.value + star)

theorem close_fork_witnesses (f : ForkState) (L R : List Game.{0})
    (g l r two ls rs gs : Game.{0}) (i j : ℕ) (hf : f.value = g)
    (hl : f.optionValues ForkState.value .x = L) (hr : f.optionValues ForkState.value .o = R)
    (hi : L[i]? = some l) (hj : R[j]? = some r) (hm : multiples 2 = two)
    (hls : gameAdd l two = ls) (hrs : gameAdd r upNode = rs) (hgs : gameAdd g starNode = gs)
    (hle : GameLE g ls) (hre : GameLE rs gs) : ForkWitnesses f := by
  change (∃ l ∈ f.optionValues ForkState.value .x, f.value ≤ l + 2 • up) ∧
    (∃ r ∈ f.optionValues ForkState.value .o, r + up ≤ f.value + star)
  rw [hf, hl, hr]
  refine ⟨⟨l, List.mem_of_getElem? hi, ?_⟩, ⟨r, List.mem_of_getElem? hj, ?_⟩⟩
  · change g ≤ gameAdd l (multiples 2)
    rwa [hm, hls]
  · rw [← upNode_eq, ← starNode_eq]
    change gameAdd r upNode ≤ gameAdd g starNode
    rwa [hrs, hgs]

theorem close_fork_base (t : ℕ) (a b : Game.{0})
    (hf : (blockFork 2 t).value = a) (hm : multiples ((t + 1) / 2) = b) (he : a = b) :
    (blockFork 2 t).value = ((t + 1) / 2) • up :=
  hf.trans (he.trans hm.symm)

/-- Flatten the fork when it has a single pendant. -/
def forkPath (t : ℕ) : Word := [.x, .x] ++ repeatWord [.o, .x, .x] t

theorem close_fork_path_base (t : ℕ) (a b : Game.{0})
    (hw : Xxoxxo.value (forkPath t) = a) (hm : multiples ((t + 1) / 2) = b) (he : a = b) :
    Xxoxxo.value (forkPath t) = ((t + 1) / 2) • up :=
  hw.trans (he.trans hm.symm)

end

public meta section

open Lean Elab Command

private def forkType := mkConst ``ForkState
private def optForkType := mkApp (mkConst ``Option [0]) forkType
private def moveType := mkApp2 (mkConst ``Prod [0, 0]) optForkType wordType
private def forkName (id : Nat) : Name := .num `Xxoxxo.Robust.Data.fork id
private def forkExpr (id : Nat) : Expr := mkConst (forkName id)
private def forkValueName (id : Nat) : Name := .num `Xxoxxo.Robust.Data.forkValue id
private def forkOptionsName (id : Nat) (left : Bool) : Name :=
  .num (if left then `Xxoxxo.Robust.Data.forkLeft else `Xxoxxo.Robust.Data.forkRight) id

private def forkFact (kind : String) (args : List String) : Name :=
  .str `Xxoxxo.Robust.Data (String.intercalate "_" (("fork_" ++ kind) :: args))

private def stone (letter : String) : CommandElabM Expr :=
  match letter with
  | "x" => pure (stoneExpr true)
  | "o" => pure (stoneExpr false)
  | _ => throwError "expected color x or o"

private def forkValueProof (id : Nat) : CommandElabM CertifiedGame := do
  let (proof, result) ← proofAndRhs (forkValueName id)
  return ⟨proof, result⟩

private def optionForkProof (id : Nat) : CommandElabM (Expr × CertifiedGame) := do
  if id == 0 then
    let none := mkApp (mkConst ``Option.none [0]) forkType
    let proof := mkAppN (mkConst ``Eq.symm [2])
      #[gameType, gameNode 0, mkApp (mkConst ``movedForkValue) none, mkConst ``zeroNode_eq]
    return (none, ⟨proof, gameNode 0⟩)
  else
    let some := mkApp2 (mkConst ``Option.some [0]) forkType (forkExpr id)
    return (some, ← forkValueProof id)

private def evaluateOptions : List Nat → CommandElabM (Expr × Expr × Expr)
  | [] =>
    let nil := gameList []
    return (listExpr moveType 0 [], nil, reflexivity (listType gameType gameLevel) gameLevel nil)
  | part :: path :: rest => do
    let (left, a) ← optionForkProof part
    let right := wordNode path
    let b ← certifiedValue path
    let s ← certifiedSum a.game b.game
    let (tail, values, proof) ← evaluateOptions rest
    let pair := mkAppN (mkConst ``Prod.mk [0, 0]) #[optForkType, wordType, left, right]
    return (listCons moveType 0 pair tail, listCons gameType gameLevel s.game values,
      mkAppN (mkConst ``fork_map_cons)
        #[left, right, tail, a.game, b.game, s.game, values, a.proof, b.proof, s.proof, proof])
  | _ => throwError "expected a fork and path ID for each move"

private def declareOptions (id : Nat) (left : Bool) (moves : String) :
    CommandElabM (Expr × Expr) := do
  let (pairs, values, proof) ← evaluateOptions (← readIds moves)
  let p := stoneExpr left
  let f := forkExpr id
  let moveEq := reflexivity (listType moveType 0) 0 pairs
  let h := mkApp6 (mkConst ``close_fork_options) f p pairs values moveEq proof
  let name := forkOptionsName id left
  declareInferred name h
  return (mkConst name, values)

private def declareFork (line : String) : CommandElabM Unit := do
  let [id, k, leaf, hub, stem, raw, result, left, right] := line.splitOn ";"
    | throwError "invalid fork node"
  let id ← readNat id
  let letters ← stem.toList.mapM fun c => stone (String.singleton c)
  let expr := mkApp4 (mkConst ``ForkState.mk) (mkNatLit (← readNat k))
    (← stone leaf) (← stone hub) (listExpr (mkConst ``Stone) 0 letters)
  liftCoreM <| Lean.addDecl (.defnDecl {
    name := forkName id, type := forkType, value := expr, levelParams := [],
    hints := .abbrev, safety := .safe
  }) (forceExpose := true)
  let (hl, L) ← declareOptions id true left
  let (hr, R) ← declareOptions id false right
  let result ← readNat result
  let h := mkAppN (mkConst ``close_fork_value)
    #[forkExpr id, L, R, gameNode result, hl, hr, nodeEquality (← readNat raw) result]
  declareInferred (forkValueName id) h

private def referenceExpr (n : Nat) (hub last : Expr) : Expr :=
  mkApp3 (mkConst ``referenceFork) (mkNatLit n) hub last

private def declareForkCase (offset : Nat) (line : String) : CommandElabM Unit := do
  match line.splitOn " " with
  | ["s", n, hub, last, fst, snd] =>
    let a ← forkValueProof (← readNat fst)
    let b ← forkValueProof (← readNat snd)
    let sum ← certifiedSum b.game (gameNode (offset + 2))
    let hub' ← stone hub
    let last' ← stone last
    let len ← readNat n
    let proof := mkAppN (mkConst ``close_fork_shift)
      #[referenceExpr len hub' last', referenceExpr (len - 6) hub' last', a.game, b.game, sum.game,
        a.proof, b.proof, sum.proof, ← gamesEqual a.game sum.game]
    declareInferred (forkFact "shift" [n, "0", hub, last]) proof
  | ["w", n, hub, last, id, i, j] =>
    let f := referenceExpr (← readNat n) (← stone hub) (← stone last)
    let id ← readNat id
    let g ← forkValueProof id
    let (hl, L) ← proofAndRhs (forkOptionsName id true)
    let (hr, R) ← proofAndRhs (forkOptionsName id false)
    let i ← readNat i
    let j ← readNat j
    let (hi, l) ← optionAt L i
    let (hj, r) ← optionAt R j
    let two ← certifiedMultiple (offset + 2) 2
    let ls ← certifiedSum l two.game
    let rs ← certifiedSum r (gameNode (offset + 2))
    let gs ← certifiedSum g.game (gameNode (offset + 1))
    let proof := mkAppN (mkConst ``close_fork_witnesses)
      #[f, L, R, g.game, l, r, two.game, ls.game, rs.game, gs.game, mkNatLit i, mkNatLit j,
        g.proof, hl, hr, hi, hj, two.proof, ls.proof, rs.proof, gs.proof, ← gamesLE g.game ls.game,
        ← gamesLE rs.game gs.game]
    declareInferred (forkFact "witness" [n, "0", hub, last]) proof
  | ["b", t, id] =>
    let a ← forkValueProof (← readNat id)
    let t' ← readNat t
    let m ← certifiedMultiple (offset + 2) ((t' + 1) / 2)
    let proof := mkApp6 (mkConst ``close_fork_base)
      (mkNatLit t') a.game m.game a.proof m.proof (← gamesEqual a.game m.game)
    declareInferred (forkFact "base" [t]) proof
  | ["p", t, id] =>
    let a ← certifiedValue (← readNat id)
    let t' ← readNat t
    let m ← certifiedMultiple (offset + 2) ((t' + 1) / 2)
    let proof := mkApp6 (mkConst ``close_fork_path_base)
      (mkNatLit t') a.game m.game a.proof m.proof (← gamesEqual a.game m.game)
    declareInferred (forkFact "path_base" [t]) proof
  | _ => throwError "invalid bounded fork assertion"

elab "robust_certificate_forks " input:str : command => runRows input.getString declareFork
elab "robust_certificate_fork " offset:num input:str : command =>
  runRows input.getString (declareForkCase offset.getNat)

end

end Xxoxxo.Robust
