/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Rows

/-!
# Computing a stock row from a predecessor and cut-exit bits

The row evaluator reads only finite move lists and Boolean flags. Moves in the
anchor and the torsion representative decrease a rank within the same row.
Moves in an untouched copy read the preceding row.
-/

@[expose] public section

namespace Xxoxxo.Robust

open Affine Decorated

universe u v
variable {F : Type u} {Γ : Type v}

/-- One Left-winning bit for each follower, torsion representative and starting player. -/
abbrev OutcomeRow (F : Type u) (Γ : Type v) := F → Γ → Player → Bool

/-- Bits for all possible cut exits from a row state. -/
abbrev ExitFlags (F : Type u) (Γ : Type v) := F → Γ → Player → List Bool

/-- For a Left turn use an existential choice. For a Right turn require every reply. -/
def chooseFlag (turn : Player) (bits : List Bool) : Bool :=
  turn.cases (bits.any id) (bits.all id)

/-- Evaluate one row using recursive ordinary moves and the supplied previous row. -/
def evaluateRow (A : Arena F) (T : Arena Γ) {K : Cut} (J : Jumps K T)
    (exit : ExitFlags F Γ) (previous : Option (OutcomeRow F Γ))
    (f : F) (γ : Γ) (turn : Player) : Bool :=
  chooseFlag turn (exit f γ turn ++
    (A.moves f turn).attach.map
      (fun g ↦ evaluateRow A T J exit previous g.val γ (-turn)) ++
    (T.moves γ turn).attach.map
      (fun δ ↦ evaluateRow A T J exit previous f δ.val (-turn)) ++
    match previous with
    | none => []
    | some row => (J.next turn γ).map (fun δ ↦ row f δ (-turn)))
termination_by (A.rank f, T.rank γ)
decreasing_by
  · apply Prod.Lex.left
    exact A.decreases f turn g.val g.property
  · apply Prod.Lex.right
    exact T.decreases γ turn δ.val δ.property

/-- The semantic flag encoded as a Boolean. Evaluation uses `evaluateRow` below. -/
noncomputable def leftFlag (turn : Player) (g : Game.{0}) : Bool := by
  classical
  exact decide (Wins .left turn g)

@[simp] theorem leftFlag_true (turn : Player) (g : Game.{0}) :
    leftFlag turn g = true ↔ Wins .left turn g := by
  classical
  simp [leftFlag]

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem leftFlag_options (Q : Cut) (turn : Player) : leftFlag turn Q.value =
    chooseFlag turn ((Q.options turn).map (leftFlag (-turn))) := by
  apply bool_eq_of_true_iff
  rw [leftFlag_true, Cut.wins_iff]
  cases turn <;> simp [chooseFlag, List.any_eq_true, List.all_eq_true]

private noncomputable def explicitMoves (Q K : Cut) (A : Arena F) (T : Arena Γ)
    (J : Jumps K T) (j : ℕ) (f : F) (γ : Γ) (p : Player) : List Game.{0} :=
  (Q.options p).map (fun q ↦ q + A.value f + T.value γ + j • K.value) ++
    (A.moves f p).map (fun f' ↦ (rowCut Q K A f' T γ j).value) ++
    (T.moves γ p).map (fun γ' ↦ (rowCut Q K A f T γ' j).value) ++
    if 0 < j then (J.next p γ).map (fun γ' ↦ (rowCut Q K A f T γ' (j - 1)).value) else []

private theorem explicitMoves_eq (Q K : Cut) (A : Arena F) (T : Arena Γ)
    (J : Jumps K T) (j : ℕ) (f : F) (γ : Γ) (p : Player) (x : Game.{0}) :
    x ∈ explicitMoves Q K A T J j f γ p ↔ x ∈ (rowCut Q K A f T γ j).options p := by
  rw [rowCut_options_withJumps (J := J)]
  by_cases hj : 0 < j <;> simp [explicitMoves, hj, eq_comm]

private theorem flag_explicit (Q K : Cut) (A : Arena F) (T : Arena Γ)
    (J : Jumps K T) (j : ℕ) (f : F) (γ : Γ) (p : Player) :
    leftFlag p (rowCut Q K A f T γ j).value = chooseFlag p
      ((explicitMoves Q K A T J j f γ p).map (leftFlag (-p))) := by
  let Q' : Cut := ⟨explicitMoves Q K A T J j f γ .left, explicitMoves Q K A T J j f γ .right⟩
  have he : Q'.SameOptions (rowCut Q K A f T γ j) := by
    intro turn g
    cases turn <;> exact explicitMoves_eq Q K A T J j f γ _ g
  rw [← he.value_eq]
  cases p <;> exact leftFlag_options Q' _

/-- Correctness of a computed row given genuine exit bits and the preceding row. -/
theorem evaluateRow_correct (Q K : Cut) (A : Arena F) (T : Arena Γ) (J : Jumps K T)
    (j : ℕ) (exit : ExitFlags F Γ) (previous : OutcomeRow F Γ)
    (exit_correct : ∀ f γ p, exit f γ p = (Q.options p).map
      (fun q ↦ leftFlag (-p) (q + A.value f + T.value γ + j • K.value)))
    (prev_correct : 0 < j → ∀ f γ p,
      previous f γ p = leftFlag p (rowCut Q K A f T γ (j - 1)).value)
    (f : F) (γ : Γ) (turn : Player) :
    evaluateRow A T J exit (if 0 < j then some previous else none) f γ turn =
      leftFlag turn (rowCut Q K A f T γ j).value := by
  rw [evaluateRow.eq_def, flag_explicit Q K A T J]
  let prev := if 0 < j then some previous else none
  have hF : (A.moves f turn).attach.map
        (fun g ↦ evaluateRow A T J exit prev g.val γ (-turn)) =
      (A.moves f turn).map (fun f' ↦ leftFlag (-turn) (rowCut Q K A f' T γ j).value) := by
    rw [← List.attach_map_val (f := fun f' ↦ leftFlag (-turn) (rowCut Q K A f' T γ j).value)]
    apply List.map_congr_left
    intro g _
    exact evaluateRow_correct Q K A T J j exit previous exit_correct prev_correct
      g.val γ (-turn)
  have hT : (T.moves γ turn).attach.map
        (fun δ ↦ evaluateRow A T J exit prev f δ.val (-turn)) =
      (T.moves γ turn).map (fun γ' ↦ leftFlag (-turn) (rowCut Q K A f T γ' j).value) := by
    rw [← List.attach_map_val (f := fun γ' ↦ leftFlag (-turn) (rowCut Q K A f T γ' j).value)]
    apply List.map_congr_left
    intro δ _
    exact evaluateRow_correct Q K A T J j exit previous exit_correct prev_correct
      f δ.val (-turn)
  change chooseFlag turn (exit f γ turn ++ _ ++ _ ++ (match prev with
    | none => []
    | some row => (J.next turn γ).map (fun δ ↦ row f δ (-turn)))) = _
  rw [exit_correct, hF, hT]
  simp only [explicitMoves, List.map_append, List.map_map, Function.comp_def]
  by_cases hj : 0 < j
  · simp only [prev, hj, ite_true, List.map_map, Function.comp_def]
    congr 5
    funext δ
    exact prev_correct hj f δ (-turn)
  · simp [prev, hj]
termination_by (A.rank f, T.rank γ)
decreasing_by
  · apply Prod.Lex.left
    exact A.decreases f turn g.val g.property
  · apply Prod.Lex.right
    exact T.decreases γ turn δ.val δ.property

end Xxoxxo.Robust

end
