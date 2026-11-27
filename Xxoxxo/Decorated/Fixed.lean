/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Proposal
public import Xxoxxo.Affine.WordSystem
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Fixed decorations of a repeated block -/

public section

namespace Xxoxxo.Decorated

open Affine

private theorem repeatWord_add (background : Word) (n m : ℕ) :
    repeatWord background (n + m) = repeatWord background n ++ repeatWord background m := by
  simp only [repeatWord, List.replicate_add, List.flatten_append]

/-- Once the repeated core is long enough, the decorated type depends on the
fixed prefix, suffix and background alone. -/
theorem exists_fixed_edges_repeat (background A B : Word) {width : ℕ}
    (hp : 0 < background.length) (hA : A.length ≤ width) (hB : B.length ≤ width) :
    ∃ e : Edges background width width, ∀ t, width ≤ t →
      A ++ repeatWord background t ++ B =
        decoratedPath (A.length + background.length * t + B.length) e := by
  let w (t : ℕ) : Word := A ++ repeatWord background t ++ B
  have hw (t : ℕ) : (w t).length = A.length + background.length * t + B.length := by
    simp [w, Nat.add_assoc]
  have hmin : width ≤ background.length * width := by
    simpa using Nat.mul_le_mul_right width hp
  let e : Edges background width width :=
    ⟨⟨(width - A.length) % background.length, Nat.mod_lt _ hp⟩,
      fun i => ((w width)[i.val]?).getD .x,
      fun i => ((w width).reverse[i.val]?).getD .x⟩
  refine ⟨e, ?_⟩
  intro t ht
  change w t = _
  rw [← hw t]
  have hleft (i : ℕ) (hi : i < width) : (w t)[i]? = (w width)[i]? := by
    have hx : i < (A ++ repeatWord background width).length := by
      simp only [List.length_append, repeatWord_length]
      omega
    have he : w t = (A ++ repeatWord background width) ++
        (repeatWord background (t - width) ++ B) := by
      conv_lhs => unfold w; rw [show t = width + (t - width) by omega]
      simp [repeatWord_add, List.append_assoc]
    rw [he, List.getElem?_append_left hx]
    exact (List.getElem?_append_left hx).symm
  have hright (j : ℕ) (hj : j < width) : (w t).reverse[j]? = (w width).reverse[j]? := by
    have hx : j < (repeatWord background width ++ B).reverse.length := by
      simp only [List.length_reverse, List.length_append, repeatWord_length]
      omega
    have he : w t = (A ++ repeatWord background (t - width)) ++
        (repeatWord background width ++ B) := by
      conv_lhs => unfold w; rw [show t = (t - width) + width by omega]
      simp [repeatWord_add, List.append_assoc]
    rw [he, List.reverse_append, List.getElem?_append_left hx]
    have hrev : (w width).reverse = (repeatWord background width ++ B).reverse ++ A.reverse := by
      unfold w
      rw [List.append_assoc, List.reverse_append]
    rw [hrev, List.getElem?_append_left hx]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (w t).length
  · rw [decoratedPath_getElem? e hi]
    by_cases hl : i < width
    · rw [hleft i hl]
      unfold Edges.color
      rw [dite_eq_left hl]
      change (w width)[i]? = some (((w width)[i]?).getD .x)
      rw [List.getElem?_eq_getElem (by rw [hw]; omega)]
      rfl
    by_cases hr : (w t).length - 1 - i < width
    · let j := (w t).length - 1 - i
      have he : (w t).reverse[j]? = (w t)[i]? :=
        List.getElem?_reverse' (by dsimp [j]; omega)
      rw [← he, hright j hr]
      unfold Edges.color
      rw [dite_eq_right hl, dite_eq_left hr]
      change (w width).reverse[j]? = some (((w width).reverse[j]?).getD .x)
      rw [List.getElem?_eq_getElem (by rw [List.length_reverse, hw]; dsimp [j]; omega)]
      rfl
    · have ha : A.length ≤ i := by omega
      have hcore : i - A.length < background.length * t := by
        rw [hw] at hi hr
        omega
      have he : (w t)[i]? = some (backgroundLetter background (i - A.length)) := by
        unfold w
        rw [List.append_assoc, List.getElem?_append_right ha,
          List.getElem?_append_left (by simpa using hcore), repeatWord_getElem? hcore]
      rw [he]
      simp only [Edges.color, dite_eq_right hl, dite_eq_right hr, e, backgroundLetter,
        Nat.mod_add_mod]
      rw [show width - A.length + (i - width) = i - A.length by omega]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hi)]

/-- Below the combined decoration widths, every word is represented using
only the two ends. -/
theorem short_word_has_edges (background w : Word) {L R : ℕ}
    (hp : 0 < background.length) (hw : w.length ≤ L + R) :
    ∃ e : Edges background L R, w = decoratedPath w.length e := by
  let e : Edges background L R := ⟨⟨0, hp⟩, fun i => w[i.val]?.getD .x,
    fun j => w.reverse[j.val]?.getD .x⟩
  refine ⟨e, List.ext_getElem? ?_⟩
  intro i
  by_cases hi : i < w.length
  · rw [decoratedPath_getElem? e hi]
    by_cases hL : i < L
    · unfold Edges.color
      rw [dite_eq_left hL]
      change w[i]? = some (w[i]?.getD .x)
      rw [List.getElem?_eq_getElem hi]
      rfl
    · let j := w.length - 1 - i
      have hR : j < R := by dsimp [j]; omega
      have hj : w.reverse[j]? = w[i]? := List.getElem?_reverse' (by dsimp [j]; omega)
      unfold Edges.color
      rw [dite_eq_right hL, dite_eq_left hR]
      change w[i]? = some (w.reverse[j]?.getD .x)
      rw [hj, List.getElem?_eq_getElem hi]
      rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hi)]

private def stoneEquiv : Stone ≃ Fin 2 where
  toFun
    | .x => 0
    | .o => 1
  invFun i := if i.val = 0 then .x else .o
  left_inv a := by cases a <;> rfl
  right_inv i := by
    have hi := i.isLt
    have he : i = 0 ∨ i = 1 := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases he with rfl | rfl <;> rfl

private def edgesEquiv (background : Word) (L R : ℕ) : Edges background L R ≃
    Fin background.length × (Fin L → Stone) × (Fin R → Stone) :=
  ⟨fun e => (e.phase, e.left, e.right), fun x => ⟨x.1, x.2.1, x.2.2⟩,
    by intro e; cases e; rfl, by intro x; cases x; rfl⟩

/-- There are finitely many phases and decorations of fixed widths. -/
instance (background : Word) (L R : ℕ) : Finite (Edges background L R) := by
  have : Finite Stone := Finite.of_equiv _ stoneEquiv.symm
  exact Finite.of_equiv _ (edgesEquiv background L R).symm

/-- There are exactly a * 2^(2*width) labels, where a is the background
length. Some labels can describe the same word. -/
theorem fixed_edges_card (background : Word) (width : ℕ) :
    Nat.card (Edges background width width) = background.length * 2 ^ (2 * width) := by
  rw [Nat.card_congr (edgesEquiv background width width)]
  simp [Nat.card_prod, Nat.card_fun, Nat.card_congr stoneEquiv, two_mul, pow_add]

/-- The fixed-width endpoint family interpreted as a finite-branching move system. -/
@[expose] def fixedWidthFamily (background : Word) {width : ℕ} (hwidth : 0 < width) :
    WordFamily (Edges background width width) where
  word x := decoratedPath x.1 x.2
  length_word x := decoratedPath_length x.1 x.2
  closed x _ _ hp := decorated_fragments x.2 hwidth hwidth hp

/-- The abstract finite-window tests apply to the fixed-width decorations with
reference threshold twice the seed threshold plus one period. -/
@[expose] noncomputable def fixedWidthWindow (background : Word) {width T d : ℕ}
    (hwidth : 0 < width) (hT : 2 * width + 2 ≤ T) (hd : 0 < d)
    (hperiod : background.length ∣ d) (D : Game.{0}) :
    Window (fixedWidthFamily background hwidth).system
      (decoratedProposal width T d D ∘ (fixedWidthFamily background hwidth).word) where
  threshold := 2 * T + d
  period := d
  period_pos := hd
  step := D
  label_shift n e hn :=
    decoratedProposal_step e (by omega) le_rfl hd hperiod (by omega) D
  option_shift n e hn := by
    intro p g
    rw [Cut.options_translate, WordFamily.system_options, WordFamily.system_options, List.mem_map]
    exact (decorated_options_shift (T := T) (d := d) hwidth hwidth (by omega) hperiod hn
      _ D (fun _ f hm => decoratedProposal_step f (by omega) le_rfl hd hperiod hm D)
      e (WordFamily.playerStone p) g).trans <| by
        simp only [eq_comm (a := g)]
        rfl

end Xxoxxo.Decorated

end
