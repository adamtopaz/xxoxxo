/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board

/-!
# Adjacent captures and symmetries of a word

A word can be split at the two adjacent captured cells without referring to
their numerical indices. This makes the reflection and color-swap bijections
on legal moves explicit.
-/

public section

namespace Xxoxxo

universe u

@[simp] theorem Stone.other_other (p : Stone) : p.other.other = p := by cases p <;> rfl

private theorem adjacent_decompose {w : Word} {i : ℕ} {a b : Stone}
    (ha : w[i]? = some a) (hb : w[i + 1]? = some b) :
    w = w.take i ++ a :: b :: w.drop (i + 2) := by
  obtain ⟨hia, hea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hib, heb⟩ := List.getElem?_eq_some_iff.mp hb
  conv_lhs => rw [← List.take_append_drop i w]
  rw [List.drop_eq_getElem_cons hia, hea, List.drop_eq_getElem_cons hib, heb]

private theorem split_append_right (a b : Word) (p q : Stone) :
    split (a ++ p :: q :: b) p a.length .right = (a, p :: b) := by
  simp [split, List.drop_append]

private theorem split_append_left (a b : Word) (p q : Stone) :
    split (a ++ q :: p :: b) p (a.length + 1) .left = (a ++ [p], b) := by
  simp [split, List.take_append, List.drop_append, List.take_of_length_le,
    List.drop_of_length_le, Nat.add_assoc]

/-- A legal rightward capture at the join of the two displayed colors. -/
theorem adjacent_right_mem_fragments (a b : Word) (p : Stone) :
    (a, p :: b) ∈ fragments (a ++ p :: p.other :: b) p := by
  refine mem_fragments.mpr ⟨a.length, by simp, .right, ?_, split_append_right ..⟩
  simp [Legal, Direction.target]

/-- A legal leftward capture at the join of the two displayed colors. -/
theorem adjacent_left_mem_fragments (a b : Word) (p : Stone) :
    (a ++ [p], b) ∈ fragments (a ++ p.other :: p :: b) p := by
  refine mem_fragments.mpr ⟨a.length + 1, by simp, .left, ?_, split_append_left ..⟩
  simp [Legal, Direction.target]

/-- Describe every legal capture by its ordered adjacent colors and the words around them. -/
theorem mem_fragments_iff_adjacent {w : Word} {p : Stone} {pair : Word × Word} :
    pair ∈ fragments w p ↔ ∃ a b : Word,
      (w = a ++ p :: p.other :: b ∧ pair = (a, p :: b)) ∨
      (w = a ++ p.other :: p :: b ∧ pair = (a ++ [p], b)) := by
  constructor
  · intro h
    obtain ⟨i, _, d, hlegal, rfl⟩ := mem_fragments.mp h
    rcases d with _ | _
    · obtain ⟨hp, hi, hq⟩ := hlegal
      have hi : 0 < i := hi rfl
      have hei : i - 1 + 1 = i := by omega
      have hp' : w[i - 1 + 1]? = some p := by rwa [hei]
      have hq' : w[i - 1]? = some p.other := hq
      let a := w.take (i - 1)
      let b := w.drop (i - 1 + 2)
      have hw : w = a ++ p.other :: p :: b := adjacent_decompose hq' hp'
      have ha : a.length = i - 1 := by
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hq'
        exact List.length_take_of_le hlt.le
      refine ⟨a, b, Or.inr ⟨hw, ?_⟩⟩
      rw [show i = a.length + 1 by omega, hw]
      exact split_append_left ..
    · obtain ⟨hp, _, hq⟩ := hlegal
      let a := w.take i
      let b := w.drop (i + 2)
      have hw : w = a ++ p :: p.other :: b := adjacent_decompose hp hq
      have ha : a.length = i := by
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hp
        exact List.length_take_of_le hlt.le
      refine ⟨a, b, Or.inl ⟨hw, ?_⟩⟩
      rw [← ha, hw]
      exact split_append_right ..
  · rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adjacent_right_mem_fragments a b p
    · exact adjacent_left_mem_fragments a b p

/-- A reflected capture reverses the two fragments and interchanges their sides. -/
theorem reverse_mem_fragments {w : Word} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments w p) :
    (pair.2.reverse, pair.1.reverse) ∈ fragments w.reverse p := by
  obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_fragments_iff_adjacent.mp h
  · exact mem_fragments_iff_adjacent.mpr ⟨b.reverse, a.reverse, Or.inr
      ⟨by simp [List.reverse_append, List.append_assoc], by simp⟩⟩
  · exact mem_fragments_iff_adjacent.mpr ⟨b.reverse, a.reverse, Or.inl
      ⟨by simp [List.reverse_append, List.append_assoc], by simp⟩⟩

@[simp] theorem map_other_twice (w : Word) : (w.map Stone.other).map Stone.other = w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Exchanging both colors commutes with each capture. -/
theorem map_other_mem_fragments {w : Word} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments w p) :
    (pair.1.map Stone.other, pair.2.map Stone.other) ∈ fragments (w.map Stone.other) p.other := by
  obtain ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_fragments_iff_adjacent.mp h
  · exact mem_fragments_iff_adjacent.mpr ⟨a.map Stone.other, b.map Stone.other, Or.inl
      ⟨by simp, by simp⟩⟩
  · exact mem_fragments_iff_adjacent.mpr ⟨a.map Stone.other, b.map Stone.other, Or.inr
      ⟨by simp, by simp⟩⟩

/-- Reading the path in the opposite direction preserves its game value. -/
theorem value_reverse (w : Word) : value w.reverse = value w := by
  induction w using (measure (List.length : Word → ℕ)).wf.induction with
  | h w ih =>
    rw [value_eq_gameFromOptions w.reverse, value_eq_gameFromOptions w]
    have moves (p : Stone) (g : Game.{0}) :
        g ∈ optionValues value w.reverse p ↔ g ∈ optionValues value w p := by
      simp only [optionValues, List.mem_map]
      constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        have hsmall := fragment_lengths_lt hab
        refine ⟨(b.reverse, a.reverse), by simpa using reverse_mem_fragments hab, ?_⟩
        have ha : a.length < w.length := by simpa using hsmall.1
        have hb : b.length < w.length := by simpa using hsmall.2
        rw [ih a ha, ih b hb, add_comm]
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        obtain ⟨ha, hb⟩ := fragment_lengths_lt hab
        refine ⟨(b.reverse, a.reverse), reverse_mem_fragments hab, ?_⟩
        rw [ih a ha, ih b hb, add_comm]
    exact gameFromOptions_eq_of_mem_iff (moves .x) (moves .o)

/-- Negate each option and exchange the Left and Right lists. -/
theorem neg_gameFromOptions (L R : List Game.{u}) :
    -gameFromOptions L R = gameFromOptions (R.map (- ·)) (L.map (- ·)) := by
  unfold gameFromOptions
  conv_lhs => rw [Game.ofSets_eq_mk, ← Game.mk_neg, IGame.neg_ofSets, Game.mk_ofSets]
  simp only [← Set.image_neg_eq_neg, Set.image_image, Game.mk_neg, Game.out_eq, optionSet_map]

/-- Exchanging the players' colors negates the value. -/
theorem value_map_other (w : Word) : value (w.map Stone.other) = -value w := by
  induction w using (measure (List.length : Word → ℕ)).wf.induction with
  | h w ih =>
    rw [value_eq_gameFromOptions (w.map Stone.other), value_eq_gameFromOptions w,
      neg_gameFromOptions]
    have moves (p : Stone) (g : Game.{0}) :
        g ∈ optionValues value (w.map Stone.other) p ↔
          g ∈ (optionValues value w p.other).map (- ·) := by
      simp only [optionValues, List.map_map, List.mem_map, Function.comp_apply]
      constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        have hsmall := fragment_lengths_lt hab
        refine ⟨(a.map Stone.other, b.map Stone.other), ?_, ?_⟩
        · simpa only [map_other_twice] using map_other_mem_fragments hab
        · have ha : a.length < w.length := by simpa using hsmall.1
          have hb : b.length < w.length := by simpa using hsmall.2
          rw [ih a ha, ih b hb]
          simp [add_comm]
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        obtain ⟨ha, hb⟩ := fragment_lengths_lt hab
        refine ⟨(a.map Stone.other, b.map Stone.other), ?_, ?_⟩
        · simpa using map_other_mem_fragments hab
        · rw [ih a ha, ih b hb]
          simp [add_comm]
    exact gameFromOptions_eq_of_mem_iff (moves .x) (moves .o)

end Xxoxxo

end
