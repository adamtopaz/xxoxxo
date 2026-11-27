/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Path
public import Xxoxxo.Affine.FiniteReflection
public meta import Xxoxxo.Affine.FiniteReflection

/-! # Proof rules and row checking for the one-sided Clobber certificate -/

namespace Xxoxxo.Affine

open Xxoxxo.Certificate

public section

noncomputable abbrev xxxoIncrement : Game.{0} := 2 • up + star
noncomputable abbrev xxxoProposal : Word → Game.{0} := pathProposal 49 8 xxxoIncrement
noncomputable abbrev xxxoCut : Word → Game.{0} := pathCut 49 8 xxxoIncrement

noncomputable abbrev xxxoTranslation (n : Nat) : Game.{0} := n • xxxoIncrement

theorem close_xxxo_increment (a d : Game.{0}) (ha : multiples 2 = a)
    (hs : gameAdd a starNode = d) : xxxoIncrement = d := by
  change 2 • up + star = d
  rw [← starNode_eq]
  change gameAdd (multiples 2) starNode = d
  rwa [ha]

theorem close_xxxo_translation_zero : xxxoTranslation 0 = zeroNode := by
  simp [zeroNode_eq]

theorem close_xxxo_translation_succ (n : Nat) (a b d : Game.{0})
    (ha : xxxoTranslation n = a) (hd : xxxoIncrement = d)
    (hs : gameAdd a d = b) : xxxoTranslation (n + 1) = b := by
  change (n + 1) • xxxoIncrement = b
  rw [succ_nsmul]
  change gameAdd (xxxoTranslation n) xxxoIncrement = b
  rwa [ha, hd]

theorem close_xxxo_proposal_short (w : Word) (a : Game.{0})
    (hshort : decide (w.length < 57) = true) (ha : value w = a) : xxxoProposal w = a :=
  (pathProposal_short (of_decide_eq_true hshort)).trans ha

theorem close_xxxo_proposal_long (w s : Word) (n : Nat) (a b c : Game.{0})
    (hlong : decide (w.length < 57) = false) (hseed : seedWord 49 8 w = s)
    (hsteps : (w.length - 49) / 8 = n) (ha : value s = a) (hb : xxxoTranslation n = b)
    (hs : gameAdd a b = c) : xxxoProposal w = c := by
  change pathProposal 49 8 xxxoIncrement w = c
  unfold pathProposal
  rw [ite_eq_right (of_decide_eq_false hlong), hseed, hsteps]
  change gameAdd (value s) (xxxoTranslation n) = c
  rwa [ha, hb]

theorem close_xxxo_initial (w : Word) (c g : Game.{0}) (hc : xxxoProposal w = c)
    (hg : value w = g) (hle : GameLE c g) : xxxoProposal w ≤ value w := by
  rwa [hc, hg]

theorem close_xxxo_reference (w : Word) (L R : List Game.{0})
    (c g l d shifted : Game.{0}) (i : Nat)
    (hc : xxxoProposal w = c) (hl : optionValues xxxoProposal w .x = L)
    (hr : optionValues xxxoProposal w .o = R) (hg : gameFromOptions L R = g)
    (hi : L[i]? = some l) (hd : xxxoIncrement = d) (hs : gameAdd l d = shifted)
    (hle : GameLE c g) (hmove : GameLE g shifted) :
    xxxoProposal w ≤ xxxoCut w ∧
      ∃ l ∈ optionValues xxxoProposal w .x, xxxoCut w ≤ l + xxxoIncrement := by
  have hcut : xxxoCut w = g := by
    change gameFromOptions (optionValues xxxoProposal w .x) (optionValues xxxoProposal w .o) = g
    rwa [hl, hr]
  rw [hc, hcut, hl]
  refine ⟨hle, l, List.mem_of_getElem? hi, ?_⟩
  change g ≤ gameAdd l xxxoIncrement
  rwa [hd, hs]

theorem close_xxxo_whole (t : Nat) (a b c : Game.{0})
    (ha : multiples (if t % 2 = 1 then t else t - 1) = a)
    (hs : gameAdd a (if t % 4 = 1 ∨ t % 4 = 2 then starNode else zeroNode) = b)
    (hc : value (repeatWord xxxo t) = c) (hle : GameLE b c) :
    xxxoBound t ≤ value (repeatWord xxxo t) := by
  rw [xxxoBound, hc, ← starNode_eq, ← zeroNode_eq]
  change gameAdd (multiples (if t % 2 = 1 then t else t - 1)) _ ≤ c
  rwa [ha, hs]

end

public meta section

open Lean Elab Command

private def incrementProof (offset : Nat) : CommandElabM CertifiedGame := do
  let two ← certifiedMultiple (offset + 2) 2
  let sum ← certifiedSum two.game (gameNode (offset + 1))
  return ⟨mkApp4 (mkConst ``close_xxxo_increment)
    two.game sum.game two.proof sum.proof, sum.game⟩

private def translationProof (drift : CertifiedGame) : Nat → CommandElabM CertifiedGame
  | 0 => return ⟨mkConst ``close_xxxo_translation_zero, gameNode 0⟩
  | n + 1 => do
    let prev ← translationProof drift n
    let sum ← certifiedSum prev.game drift.game
    return ⟨mkAppN (mkConst ``close_xxxo_translation_succ)
      #[mkNatLit n, prev.game, sum.game, drift.game, prev.proof, drift.proof, sum.proof], sum.game⟩

private def proposalName (n : Nat) : Name := .num `Xxoxxo.Affine.Data.proposal n

private def boolRfl (b : Bool) : Expr :=
  reflexivity (mkConst ``Bool) 0 (mkConst (if b then ``Bool.true else ``Bool.false))

private def declareProposal (offset : Nat) (line : String) : CommandElabM Unit := do
  let [id, letters, seed, steps] := line.splitOn ";"
    | throwError "expected proposal word, seed, and step count"
  let n ← readNat id
  let seed ← readNat seed
  let steps ← readNat steps
  let w := wordNode n
  unless (← getEnv).find? w.constName! |>.isSome do
    declareWordLiteral n letters
  let a ← certifiedValue seed
  if steps == 0 then
    declareInferred (proposalName n) (mkApp4 (mkConst ``close_xxxo_proposal_short)
      w a.game (boolRfl true) a.proof)
  else
    let drift ← incrementProof offset
    let b ← translationProof drift steps
    let sum ← certifiedSum a.game b.game
    let stepCount := mkNatLit steps
    let s := wordNode seed
    let proof := mkAppN (mkConst ``close_xxxo_proposal_long)
      #[w, s, stepCount, a.game, b.game, sum.game, boolRfl false,
        reflexivity wordType 0 s, reflexivity (mkConst ``Nat) 0 stepCount,
        a.proof, b.proof, sum.proof]
    declareInferred (proposalName n) proof

private def proposalValue (n : Nat) : CommandElabM CertifiedGame := do
  let (proof, game) ← proofAndRhs (proposalName n)
  return ⟨proof, game⟩

private def declareInitial (n phase left right board : String) : CommandElabM Unit := do
  let p := mkConst ``xxxo
  let ends ← pathEndsExpr p (← readNat phase) left right
  let w := familyExpr p ends (← readNat n)
  let id ← readNat board
  let c ← proposalValue id
  let g ← certifiedValue id
  let proof := mkApp6 (mkConst ``close_xxxo_initial)
    w c.game g.game c.proof g.proof (← gamesLE c.game g.game)
  declareInferred (caseName "xxxo_initial" [n, phase, left, right]) proof

private def declareReference (offset : Nat) (row leftPairs rightPairs : String) :
    CommandElabM Unit := do
  let ["h", n, phase, left, right, board, raw, result, index] := row.splitOn " "
    | throwError "invalid reference header"
  let p := mkConst ``xxxo
  let ends ← pathEndsExpr p (← readNat phase) left right
  let w := familyExpr p ends (← readNat n)
  let id ← readNat board
  let c ← proposalValue id
  let g := gameNode (← readNat result)
  let getValue (index : Nat) := do
    let v ← proposalValue index
    pure (v.proof, v.game)
  let assign := mkConst ``xxxoProposal
  let (hl, L) ← assignedOptionsProof assign getValue id true (← readIds leftPairs)
  let (hr, R) ← assignedOptionsProof assign getValue id false (← readIds rightPairs)
  let i ← readNat index
  let (hi, l) ← optionAt L i
  let drift ← incrementProof offset
  let shifted ← certifiedSum l drift.game
  let proof := mkAppN (mkConst ``close_xxxo_reference)
    #[w, L, R, c.game, g, l, drift.game, shifted.game, mkNatLit i, c.proof, hl, hr,
      nodeEquality (← readNat raw) (← readNat result), hi, drift.proof, shifted.proof,
      ← gamesLE c.game g, ← gamesLE g shifted.game]
  declareInferred (caseName "xxxo_reference" [n, phase, left, right]) proof

private def declareWhole (offset : Nat) (t board count extra : String) : CommandElabM Unit := do
  let multiple ← certifiedMultiple (offset + 2) (← readNat count)
  let target ← certifiedSum multiple.game (gameNode (if extra == "1" then offset + 1 else 0))
  let g ← certifiedValue (← readNat board)
  let proof := mkAppN (mkConst ``close_xxxo_whole)
    #[mkNatLit (← readNat t), multiple.game, target.game, g.game, multiple.proof, target.proof,
      g.proof, ← gamesLE target.game g.game]
  declareInferred (caseName "xxxo_whole" [t]) proof

private def declareXxxo (offset : Nat) (line : String) : CommandElabM Unit := do
  match line.splitOn ";" with
  | [row, left, right] => declareReference offset row left right
  | [row] =>
    match row.splitOn " " with
    | ["i", n, phase, left, right, board] => declareInitial n phase left right board
    | ["t", t, board, count, extra] => declareWhole offset t board count extra
    | _ => throwError "invalid one-sided affine certificate row"
  | _ => throwError "invalid reference row"

elab "affine_certificate_proposals " offset:num input:str : command =>
  runRows input.getString (declareProposal offset.getNat)

elab "affine_certificate_xxxo " offset:num input:str : command =>
  runRows input.getString (declareXxxo offset.getNat)

end

end Xxoxxo.Affine
