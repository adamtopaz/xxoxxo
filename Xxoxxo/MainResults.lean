/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.MainStatements
import Xxoxxo.Conjecture
import Xxoxxo.Robust.PathNetworks
import Xxoxxo.Robust.TorsionSubgroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Main results

The three statements here use the challenge's independently specified game
rules and error measures. The bridges identify those rules with the graph,
word, and cut presentations used in the library proofs.
-/

public noncomputable section

namespace Xxoxxo.MainResults

open MainStatements
open scoped BigOperators

private def stone : Bool → Stone := fun b ↦ if b then .x else .o

private theorem stone_injective : Function.Injective stone := by
  intro b c h
  cases b <;> cases c <;> simp_all [stone]

private theorem stone_not (b : Bool) : stone (!b) = (stone b).other := by
  cases b <;> rfl

private def convert {V : Type} (x : MainStatements.Position V) : Robust.Position V :=
  ⟨x.occupied, stone ∘ x.black⟩

private theorem legal_iff {V : Type} (G : SimpleGraph V) (x : MainStatements.Position V)
    (b : Bool) (s t : V) : Robust.Legal G (convert x) (stone b) s t ↔
      MainStatements.Legal G x b s t := by
  simp only [Robust.Legal, MainStatements.Legal, convert, Function.comp_apply,
    ← stone_not, stone_injective.eq_iff]

private theorem capture_eq {V : Type} [DecidableEq V] (x : MainStatements.Position V)
    (b : Bool) (s t : V) :
    convert (MainStatements.capture x b s t) = Robust.capture (convert x) (stone b) s t := by
  apply Robust.Position.ext
  · rfl
  · funext v
    by_cases h : v = t
    · subst v
      simp [convert, MainStatements.capture, Robust.capture]
    · simp [convert, MainStatements.capture, Robust.capture, Function.update_of_ne h]

private theorem graphForm_option {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (x : MainStatements.Position V) (p : Player) (f : IGame.{0}) :
    f ∈ (graphForm G x).moves p ↔
      ∃ s t, MainStatements.Legal G x (p.cases true false) s t ∧
        f = graphForm G (MainStatements.capture x (p.cases true false) s t) := by
  have he : graphForm G x =
      !{Set.range (fun m : {m : V × V // MainStatements.Legal G x true m.1 m.2} ↦
          graphForm G (MainStatements.capture x true m.val.1 m.val.2)) |
        Set.range (fun m : {m : V × V // MainStatements.Legal G x false m.1 m.2} ↦
          graphForm G (MainStatements.capture x false m.val.1 m.val.2))} := by
    unfold graphForm
    conv_lhs => rw [WellFounded.fix_eq]
  rw [he]
  cases p
  · rw [IGame.moves_left_ofSets]
    constructor
    · rintro ⟨⟨⟨s,t⟩, hl⟩, rfl⟩
      exact ⟨s, t, hl, rfl⟩
    · rintro ⟨s, t, hl, rfl⟩
      exact ⟨⟨(s,t), hl⟩, rfl⟩
  · rw [IGame.moves_right_ofSets]
    constructor
    · rintro ⟨⟨⟨s,t⟩, hl⟩, rfl⟩
      exact ⟨s, t, hl, rfl⟩
    · rintro ⟨s, t, hl, rfl⟩
      exact ⟨⟨(s,t), hl⟩, rfl⟩

private theorem graphForm_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (x : MainStatements.Position V) : graphForm G x = Robust.form G (convert x) := by
  induction x using (measure fun x : MainStatements.Position V ↦ x.occupied.card).wf.induction with
  | h x ih =>
    apply IGame.ext
    intro p
    ext f
    rw [graphForm_option, Robust.mem_form_moves]
    have hcol : Robust.playerStone p = stone (p.cases true false) := by cases p <;> rfl
    rw [hcol]
    simp only [legal_iff]
    apply exists_congr
    intro s
    apply exists_congr
    intro t
    apply and_congr_right
    intro h
    have hc := ih (MainStatements.capture x (p.cases true false) s t)
      (Finset.card_erase_lt_of_mem h.1)
    rw [hc, capture_eq]

private theorem graphValue_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (x : MainStatements.Position V) : graphValue G x = Robust.value G (convert x) :=
  congrArg Game.mk (graphForm_eq G x)

private theorem pathGraph_eq (n : ℕ) : pathGraph n = Robust.pathGraph n := rfl

private theorem pathValue_eq {n : ℕ} (black : Fin n → Bool) :
    pathValue black = Xxoxxo.value (List.ofFn (stone ∘ black)) := by
  let w : Word := List.ofFn (stone ∘ black)
  let x : Robust.Position (Fin n) :=
    convert (⟨Finset.univ, black⟩ : MainStatements.Position (Fin n))
  have hw : w.length = n := List.length_ofFn
  unfold pathValue
  rw [graphValue_eq, pathGraph_eq]
  change Robust.value (Robust.pathGraph n) x = Xxoxxo.value w
  rw [Robust.value_path_interval x w 0 (by omega) ?_ ?_, Robust.value_path]
  · intro i
    simp [x, convert, hw, i.isLt]
  · intro j hj
    simp only [x, convert, Function.comp_apply, Nat.zero_add, w, List.getElem_ofFn]

private theorem xxo_word (t : ℕ) :
    List.ofFn (fun i : Fin (3 * t) ↦ stone (decide (i.val % 3 ≠ 2))) = repeatXXO t := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < 3 * t
  · rw [List.getElem?_ofFn, dite_eq_left h, repeatXXO_getElem? h]
    by_cases hi : i % 3 = 2 <;> simp [pattern, stone, hi]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h),
      List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]

/-- The independent graph rules give the original whole-block `xxo` value. -/
theorem original_xxo : OriginalXXO := by
  intro t
  rw [pathValue_eq]
  change Xxoxxo.value (List.ofFn (fun i : Fin (3 * t) ↦ stone (decide (i.val % 3 ≠ 2)))) = _
  rw [xxo_word]
  exact xxoxxo_conjecture t

private theorem comparison_flag (p : Player) (g : Game.{0}) :
    MainStatements.leftWins p g ↔ Robust.leftFlag p g = true := by
  rw [Robust.leftFlag_true]
  cases p <;> rfl

/-- The comparison flags of a translated short cut stabilize under finite torsion. -/
theorem short_torsion_translation_stabilization : ShortTorsionTranslationStabilization := by
  intro A L R l r T _ closed hopt hpos
  let D : Affine.Cut := ⟨l, r⟩
  have hop (p : Player) (q : Game.{0}) (hq : q ∈ D.options p) : q ∈ T := by
    cases p
    · exact hopt q (List.mem_append_left _ hq)
    · exact hopt q (List.mem_append_right _ hq)
  have hc : Robust.HasShortTorsionForms T := by
    unfold Robust.HasShortTorsionForms
    exact closed
  let N := translationCutoff A L R T
  change ∀ n ≥ N, ∀ p, _
  intro n hn p
  rw [comparison_flag, comparison_flag]
  have hd : D.value = cutValue l r := rfl
  have equalDifference (s : Game.{0}) :
      ((Robust.shortCut L R).translate s).value - (Xxoxxo.ShortForm.value A + s) =
        translatedDifference A L R s := by
    unfold Robust.shortCut Affine.Cut.translate Affine.Cut.value
    rw [translatedDifference]
    simp only [List.map_map, Function.comp_def, Xxoxxo.ShortForm.value]
    rfl
  have hN : N = Robust.shortTranslationCutoff (Γ := T) A L R := rfl
  have he := Robust.short_torsion_translation_stable_from_cutoff A L R D hpos T hc hop
    n (hN ▸ hn) p
  rw [equalDifference, equalDifference, hd, ← hN] at he
  rw [he]

private theorem editBall_eq {V : Type} (G : SimpleGraph V) (s : Finset V)
    (radius : ℕ) (v : V) : editBall G s radius v = Robust.markBall G s radius v := rfl

private theorem editCharge_eq {V : Type} [LinearOrder V] (G H : SimpleGraph V) (s : Finset V)
    (radius : ℕ) (actual reference : V → Bool) :
    MainStatements.editCharge G H s radius actual reference =
      Robust.editCharge G H s radius (stone ∘ actual) (stone ∘ reference) := by
  classical
  have hmarks : s.filter (fun v ↦ actual v ≠ reference v) =
      Robust.colorMarks s (stone ∘ actual) (stone ∘ reference) := by
    ext v
    simp only [Finset.mem_filter, Robust.mem_colorMarks, Function.comp_apply,
      stone_injective.eq_iff, ne_eq]
  unfold MainStatements.editCharge Robust.editCharge Robust.editMarks
  rw [Finset.sum_disjSum, hmarks]
  simp only [editBall_eq, Robust.edgeMarks, Robust.markRegion]
  congr 1
  apply Finset.sum_congr
  · ext e
    simp
  · intro e _
    congr 1
    ext v
    simp

private theorem periodicLetter_eq (word : List Bool) (i : ℕ) :
    stone (periodicLetter word i) = Affine.backgroundLetter (word.map stone) i := by
  simp only [periodicLetter, Affine.backgroundLetter, List.length_map, List.getElem?_map]
  cases word[i % word.length]? <;> rfl

private theorem motifWord_eq (word : List Bool) (n : ℕ) (e : Affine.PathEnds (word.map stone))
    {p : Fin word.length} {left right : Bool}
    (hp : p.val = e.phase.val) (hl : stone left = e.left) (hr : stone right = e.right) :
    List.ofFn (stone ∘ periodicColor word n p left right) =
      Affine.pathFamily (word.map stone) n e := by
  unfold Affine.pathFamily
  congr 1
  funext i
  simp only [Function.comp_apply, periodicColor, Affine.PathEnds.color]
  split
  · exact hl
  split
  · exact hr
  rw [periodicLetter_eq, hp]

private def convertMotif {P E : ℕ} (m : PeriodicMotif P E) : Robust.PathMotif P E where
  word := m.word.map stone
  black := List.mem_map_of_mem m.hasBlack
  white := List.mem_map_of_mem m.hasWhite
  offset := m.offset
  period_le := by simpa using m.word_length
  period := m.period
  period_pos := m.period_pos
  step := m.step
  residual := m.residual
  drift := m.drift
  step_bound := m.step_bound
  residual_bound n e := by
    let phase : Fin m.word.length := ⟨e.phase.val, by simpa using e.phase.isLt⟩
    have cs (s : Stone) : ∃ b, stone b = s := by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨l, hl⟩ := cs e.left
    obtain ⟨r, hr⟩ := cs e.right
    have h := m.residual_bound n phase l r
    rw [pathValue_eq, motifWord_eq m.word n e rfl hl hr] at h
    exact h
  error_le := m.error_le

private theorem color_eq {P E : ℕ} (m : PeriodicMotif P E) (i : ℕ) :
    stone (m.color i) = (convertMotif m).color i :=
  periodicLetter_eq m.word (m.offset + i)

/-- The network edit bound for the independently specified colors and metric-ball charges. -/
theorem periodic_network_edit_bound : PeriodicNetworkEditBound := by
  intro n P E C I motif label H G actual reference hH hG hlabel hE hC hocc hclean
  have hc : Robust.InteriorColors H
      (fun v ↦ (convertMotif (motif (label v))).color v.val) (convert reference) := by
    intro i hi l hl r hr hli hir heL heR
    change stone (reference.black i) = (convertMotif (motif (label i))).color i.val
    rw [← color_eq]
    exact congrArg stone (hclean i hi l hl r hr hli hir heL heR)
  have hH' : H ≤ Robust.pathGraph n := by rwa [← pathGraph_eq]
  have hocc' : (convert actual).occupied = (convert reference).occupied := hocc
  have h := Robust.periodic_network_stability (convertMotif ∘ motif) label hH' hG hlabel
    hE hC hocc' hc
  rw [graphValue_eq, graphValue_eq, editCharge_eq]
  exact h

end Xxoxxo.MainResults

end
