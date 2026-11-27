/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ComparisonTree
public import Xxoxxo.Robust.Clipping
public import Xxoxxo.Affine.FiniteReflection
public import Xxoxxo.Certificate.Cases
public import Xxoxxo.Game.Negation
public meta import Xxoxxo.Affine.FiniteReflection
meta import Xxoxxo.Certificate.Cases
import all Xxoxxo.Certificate.Reflection
import all Xxoxxo.Certificate.Cases
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! # Proof-producing rules for the length-67 Clobber calculation -/

namespace Xxoxxo.Robust

open Xxoxxo.Certificate Affine

@[expose] public section

noncomputable def actualWordCut (w : Word) : Cut :=
  ⟨optionValues Xxoxxo.value w .x, optionValues Xxoxxo.value w .o⟩

theorem actualWordCut_value (w : Word) : (actualWordCut w).value = Xxoxxo.value w :=
  (value_eq_gameFromOptions _).symm

noncomputable def gameNeg (a : Game.{0}) : Game.{0} := -a

theorem neg_certificate (L R L' R' : List Game.{0})
    (hL : R.map gameNeg = L') (hR : L.map gameNeg = R') :
    gameNeg (gameFromOptions L R) = gameFromOptions L' R' := by
  change -gameFromOptions L R = _
  rw [neg_gameFromOptions]
  change gameFromOptions (R.map gameNeg) (L.map gameNeg) = _
  rw [hL, hR]

theorem touch_at_tree (q g : Game.{0}) (f : ComparisonTree)
    (hv : f.value = g) (h : ComparisonTree.FourPositive q g) :
    ComparisonTree.FourPositive q f.value :=
  hv.symm ▸ h

theorem close_four_touch (w : Word) (L R : List Game.{0}) (a neg : Game.{0})
    (main : ComparisonTree) (hw : Xxoxxo.value w = a) (hn : gameNeg a = neg)
    (htree : main.value = neg) (hL : optionValues Xxoxxo.value w .x = L)
    (hR : optionValues Xxoxxo.value w .o = R) (hne : L.isEmpty = false)
    (good : ∀ q ∈ L ++ R, ComparisonTree.Good q main) :
    ∃ f : ComparisonTree, ComparisonTree.arena.value f = -Xxoxxo.value w ∧
      (actualWordCut w).left ≠ [] ∧
      ∀ F, ArenaReachable ComparisonTree.arena f F → ∀ q ∈ (actualWordCut w).left ++
        (actualWordCut w).right, ComparisonTree.FourPositive q (ComparisonTree.arena.value F) := by
  refine ⟨main, ?_, ?_, ?_⟩
  · rw [hw]
    exact htree.trans hn.symm
  · intro he
    have h : L = [] := hL.symm.trans he
    rw [h] at hne
    contradiction
  · intro F reach q hq
    change q ∈ optionValues Xxoxxo.value w .x ++ optionValues Xxoxxo.value w .o at hq
    rw [hL, hR] at hq
    exact (good q hq).of_reachable reach

theorem close_word_translation (w : Word) (n : ℕ) (L R L' R' : List Game.{0})
    (a shift cut g : Game.{0}) (hw : Xxoxxo.value w = a)
    (hL : optionValues Xxoxxo.value w .x = L) (hR : optionValues Xxoxxo.value w .o = R)
    (hm : multiples n = shift) (hl : L.map (· + shift) = L') (hr : R.map (· + shift) = R')
    (hc : gameFromOptions L' R' = cut) (hs : gameAdd a shift = g) (he : cut = g) :
    ((actualWordCut w).translate (n • up)).value = Xxoxxo.value w + n • up := by
  change gameFromOptions ((optionValues Xxoxxo.value w .x).map (· + multiples n))
    ((optionValues Xxoxxo.value w .o).map (· + multiples n)) =
    gameAdd (Xxoxxo.value w) (multiples n)
  rwa [hw, hL, hR, hm, hl, hr, hc, hs]

theorem close_residual (n : ℕ) (w : Word) (a c four shifted upper : Game.{0})
    (hw : Xxoxxo.value w = a) (hc : multiples (n / 6) = c) (hfour : multiples 4 = four)
    (hshifted : gameAdd a four = shifted) (hupper : gameAdd c four = upper)
    (hlo : GameLE c shifted) (hhi : GameLE a upper) :
    (n / 6) • up - 4 • up ≤ Xxoxxo.value w ∧ Xxoxxo.value w ≤ (n / 6) • up + 4 • up := by
  change multiples (n / 6) - multiples 4 ≤ Xxoxxo.value w ∧
    Xxoxxo.value w ≤ gameAdd (multiples (n / 6)) (multiples 4)
  rw [hw, hc, hfour, sub_le_iff_le_add, hupper]
  change c ≤ gameAdd a four ∧ a ≤ upper
  rw [hshifted]
  exact ⟨hlo, hhi⟩

end

public meta section

open Lean Elab Command

private def treeType := mkConst ``ComparisonTree
private def treeName (n : Nat) : Name := .num `Xxoxxo.Robust.Data.tree n
private def treeExpr (n : Nat) : Expr := mkConst (treeName n)
private def treeIndex (tree : Expr) : CommandElabM Nat := do
  let some (.num `Xxoxxo.Robust.Data.tree n) := tree.constName?
    | throwError "expected a comparison tree"
  return n
private def treeValueName (n : Nat) : Name := .num `Xxoxxo.Robust.Data.treeValue n
private def negName (n : Nat) : Name := .num `Xxoxxo.Robust.Data.negative n

private def pairName (base : Name) (q f : Nat) : Name := .num (.num base q) f
private def posName := pairName `Xxoxxo.Robust.Data.fourPositive
private def goodName := pairName `Xxoxxo.Robust.Data.good

private def factName (kind : String) (args : List String) : Name :=
  .str `Xxoxxo.Robust.Data (String.intercalate "_" (kind :: args))

private def mapProof (f : Expr) (rhs : Expr → CommandElabM (Expr × Expr)) :
    List Expr → CommandElabM (Expr × Expr × Expr)
  | [] =>
    let nil := gameList []
    return (nil, nil, reflexivity (listType gameType gameLevel) gameLevel nil)
  | x :: xs => do
    let (oldTail, newTail, proofTail) ← mapProof f rhs xs
    let (proofHead, y) ← rhs x
    let old := mkApp f x
    return (listCons gameType gameLevel old oldTail, listCons gameType gameLevel y newTail,
      mkApp6 (mkConst ``game_list_cons) old y oldTail newTail proofHead proofTail)

private def eachProof (type : Expr) (level : Level) (predicate : Expr)
    (proof : Expr → CommandElabM Expr) : List Expr → CommandElabM (Expr × Expr)
  | [] =>
    return (listExpr type level [], mkApp2 (mkConst ``forall_mem_nil_certificate [level])
      type predicate)
  | x :: xs => do
    let (tail, htail) ← eachProof type level predicate proof xs
    return (listCons type level x tail,
      mkAppN (mkConst ``forall_mem_cons_certificate [level])
        #[type, predicate, x, tail, ← proof x, htail])

private def declareNegative (a b : Nat) : CommandElabM Unit := do
  let shape ← Xxoxxo.Certificate.shape a
  let neg := mkConst ``gameNeg
  let getNeg (x : Expr) := do proofAndRhs (negName (← nodeIndex x))
  let (_, l, hl) ← mapProof neg getNeg (← entries shape.right)
  let (_, r, hr) ← mapProof neg getNeg (← entries shape.left)
  let proof := mkApp6 (mkConst ``neg_certificate) shape.left shape.right l r hl hr
  declareTheorem (negName a)
    (equality gameType gameLevel (mkApp neg (gameNode a)) (gameNode b)) proof

private def declareTree (n : Nat) : CommandElabM Unit := do
  let s ← Xxoxxo.Certificate.shape n
  let left ← (← entries s.left).mapM fun g => return treeExpr (← nodeIndex g)
  let right ← (← entries s.right).mapM fun g => return treeExpr (← nodeIndex g)
  let L := listExpr treeType 0 left
  let R := listExpr treeType 0 right
  let tree := mkApp2 (mkConst ``ComparisonTree.node) L R
  liftCoreM <| Lean.addDecl (.defnDecl {
    name := treeName n, type := treeType, value := tree, levelParams := [],
    hints := .abbrev, safety := .safe
  }) (forceExpose := true)
  let f := mkConst ``ComparisonTree.value
  let mapped (t : Expr) := do
    let id ← treeIndex t
    return (mkConst (treeValueName id), gameNode id)
  let (_, l, hl) ← mapProof f mapped left
  let (_, r, hr) ← mapProof f mapped right
  let proof := mkApp6 (mkConst ``ComparisonTree.certify_node) L R l r hl hr
  declareTheorem (treeValueName n)
    (equality gameType gameLevel (mkApp f (treeExpr n)) (gameNode n)) proof

private def positiveProof (g : Expr) : CommandElabM Expr :=
  return mkApp3 (mkConst ``ComparisonTree.close_positive) g
    (← gamesLE (gameNode 0) g) (← gamesLE g (gameNode 0))

private def declarePositive (offset q f : Nat) : CommandElabM Unit := do
  let a := gameNode q
  let b := gameNode f
  let four ← certifiedMultiple (offset + 2) 4
  let sum ← certifiedSum a b
  let shifted ← certifiedSum sum.game four.game
  let starred ← certifiedSum shifted.game (gameNode (offset + 1))
  let proof := mkAppN (mkConst ``ComparisonTree.close_four)
    #[a, b, four.game, sum.game, shifted.game, starred.game, four.proof, sum.proof,
      shifted.proof, starred.proof, ← positiveProof shifted.game, ← positiveProof starred.game]
  declareInferred (posName q f) proof

private def declareGood (q f minQ minF : Nat) : CommandElabM Unit := do
  let a := gameNode q
  let b := gameNode f
  let lowerQ := gameNode minQ
  let lowerF := gameNode minF
  let mono := mkAppN (mkConst ``ComparisonTree.four_positive_mono)
    #[lowerQ, lowerF, a, b, ← gamesLE lowerQ a, ← gamesLE lowerF b, mkConst (posName minQ minF)]
  let here := mkApp5 (mkConst ``touch_at_tree) a b (treeExpr f) (mkConst (treeValueName f)) mono
  let shape ← Xxoxxo.Certificate.shape f
  let ls ← (← entries shape.left).mapM nodeIndex
  let rs ← (← entries shape.right).mapM nodeIndex
  let L := listExpr treeType 0 (ls.map treeExpr)
  let R := listExpr treeType 0 (rs.map treeExpr)
  let (_, children) ← eachProof treeType 0 (mkApp (mkConst ``ComparisonTree.Good) a)
    (fun t => return mkConst (goodName q (← treeIndex t))) ((ls ++ rs).map treeExpr)
  let good := mkApp5 (mkConst ``ComparisonTree.Good.node) a L R here children
  declareTheorem (goodName q f)
    (mkApp2 (mkConst ``ComparisonTree.Good) a (treeExpr f)) good

private def declareFollower (offset : Nat) (line : String) : CommandElabM Unit := do
  let tag :: ids := line.splitOn " " | throwError "expected a follower row"
  match tag, ← ids.mapM readNat with
  | "n", [a, b] => declareNegative a b
  | "g", [n] => declareTree n
  | "p", [q, f] => declarePositive offset q f
  | "w", [q, f, l, r] => declareGood q f l r
  | _, _ => throwError "invalid follower row"

private def boardExpr (n phase left right : String) : CommandElabM Expr :=
  return Xxoxxo.Certificate.familyExpr (← readNat n) (← endsExpr phase left right)

private def declareShift (offset : Nat) (w v : Expr) (name : Name) (a b : Nat) :
    CommandElabM Unit := do
  let u ← certifiedValue a
  let v' ← certifiedValue b
  let s ← certifiedSum v'.game (gameNode (offset + 2))
  let proof := mkAppN (mkConst ``certify_shift)
    #[w, v, u.game, v'.game, s.game, u.proof, v'.proof, s.proof, ← gamesEqual u.game s.game]
  declareInferred name proof

private def declareTouch (w : Expr) (name : Name) (id neg : Nat) : CommandElabM Unit := do
  let a ← certifiedValue id
  let (hl, L) ← wordOptionsProof id true
  let (hr, R) ← wordOptionsProof id false
  let main := treeExpr neg
  let predicate := mkLambda `q .default gameType
    (mkApp2 (mkConst ``ComparisonTree.Good) (mkBVar 0) main)
  let (_, good) ← eachProof gameType gameLevel predicate
    (fun q => return mkConst (goodName (← nodeIndex q) neg)) ((← entries L) ++ (← entries R))
  let proof := mkAppN (mkConst ``close_four_touch)
    #[w, L, R, a.game, gameNode neg, main, a.proof, mkConst (negName (← nodeIndex a.game)),
      mkConst (treeValueName neg), hl, hr, reflexivity (mkConst ``Bool) 0 (mkConst ``Bool.false),
      good]
  declareInferred name proof

private def declareTranslation (offset : Nat) (w : Expr) (name : Name) (id n raw cut : Nat) :
    CommandElabM Unit := do
  let a ← certifiedValue id
  let (hl, L) ← wordOptionsProof id true
  let (hr, R) ← wordOptionsProof id false
  let s ← certifiedMultiple (offset + 2) n
  let (_, L', hL') ← addOptionProof ((← entries L).map (·, s.game))
  let (_, R', hR') ← addOptionProof ((← entries R).map (·, s.game))
  let sum ← certifiedSum a.game s.game
  let proof := mkAppN (mkConst ``close_word_translation)
    #[w, mkNatLit n, L, R, L', R', a.game, s.game, gameNode cut, sum.game, a.proof, hl, hr,
      s.proof, hL', hR', nodeEquality raw cut, sum.proof, ← gamesEqual (gameNode cut) sum.game]
  declareInferred name proof

private def declareBase (offset t id : Nat) : CommandElabM Unit := do
  let a ← certifiedValue id
  let m ← certifiedMultiple (offset + 2) ((t + 1) / 2)
  let proof := mkApp6 (mkConst ``certify_main) (mkNatLit t) a.game m.game a.proof m.proof
    (← gamesEqual a.game m.game)
  declareInferred (factName "base" [toString t]) proof

private def declareResidual (offset n id : Nat) (w : Expr) (name : Name) :
    CommandElabM Unit := do
  let a ← certifiedValue id
  let c ← certifiedMultiple (offset + 2) (n / 6)
  let four ← certifiedMultiple (offset + 2) 4
  let lo ← certifiedSum a.game four.game
  let hi ← certifiedSum c.game four.game
  let proof := mkAppN (mkConst ``close_residual)
    #[mkNatLit n, w, a.game, c.game, four.game, lo.game, hi.game, a.proof, c.proof, four.proof,
      lo.proof, hi.proof, ← gamesLE c.game lo.game, ← gamesLE a.game hi.game]
  declareInferred name proof

private def declareOriginal (offset : Nat) (line : String) : CommandElabM Unit := do
  match line.splitOn " " with
  | ["s", n, s, l, r, a, b] =>
    let w ← boardExpr n s l r
    let v ← boardExpr (toString ((← readNat n) - 6)) s l r
    declareShift offset w v (factName "shift" [n, s, l, r]) (← readNat a) (← readNat b)
  | ["h", n, s, l, r, id, neg] =>
    declareTouch (← boardExpr n s l r) (factName "touch" [n, s, l, r])
      (← readNat id) (← readNat neg)
  | ["t", n, s, l, r, id, m, raw, cut] =>
    declareTranslation offset (← boardExpr n s l r) (factName ("translate" ++ m) [n, s, l, r])
      (← readNat id) (← readNat m) (← readNat raw) (← readNat cut)
  | ["b", t, id] => declareBase offset (← readNat t) (← readNat id)
  | ["r", n, s, l, r, id] =>
    declareResidual offset (← readNat n) (← readNat id) (← boardExpr n s l r)
      (factName "residual" [n, s, l, r])
  | _ => throwError "invalid length-67 certificate case"

elab "robust_certificate_followers " offset:num input:str : command =>
  runRows input.getString (declareFollower offset.getNat)

elab "robust_certificate_original " offset:num input:str : command =>
  runRows input.getString (declareOriginal offset.getNat)

end

end Xxoxxo.Robust
