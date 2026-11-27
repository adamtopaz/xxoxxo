/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Words

/-! # Path Clobber on an arbitrary periodic background -/

@[expose] public section

namespace Xxoxxo.Affine

/-- The phase of the periodic interior and the two prescribed endpoint colors. -/
@[ext] structure PathEnds (background : Word) where
  /-- The index of the first interior stone in the background. -/
  phase : Fin background.length
  /-- The color of the first stone. -/
  left : Stone
  /-- The color of the last stone. -/
  right : Stone
  deriving DecidableEq, Repr

/-- The color in the infinite repetition of a nonempty background. -/
def backgroundLetter (background : Word) (i : ℕ) : Stone :=
  background[i % background.length]?.getD .x

/-- The color specified by the two distances from the path endpoints. -/
def PathEnds.color {background : Word} (ends : PathEnds background) (l r : ℕ) : Stone :=
  if l = 0 then ends.left
  else if r = 0 then ends.right
  else backgroundLetter background (ends.phase.val + (l - 1))

/-- The path with a periodic interior and prescribed endpoints. A singleton uses the left color. -/
def pathFamily (background : Word) (n : ℕ) (ends : PathEnds background) : Word :=
  List.ofFn fun i : Fin n => ends.color i (n - 1 - i)

@[simp] theorem pathFamily_length (background : Word) (n : ℕ) (ends : PathEnds background) :
    (pathFamily background n ends).length = n := by
  simp [pathFamily]

variable {background : Word}

theorem pathFamily_getElem? {n i : ℕ} (ends : PathEnds background) (hi : i < n) :
    (pathFamily background n ends)[i]? = some (ends.color i (n - 1 - i)) := by
  simp [pathFamily, hi]

theorem pathFamily_getElem?_cut (ends : PathEnds background) (l r : ℕ) :
    (pathFamily background (l + 1 + r) ends)[l]? = some (ends.color l r) := by
  rw [pathFamily_getElem? ends (by omega)]
  congr 2
  omega

/-- The concatenation of t copies of the background. -/
def repeatWord (background : Word) (t : ℕ) : Word :=
  (List.replicate t background).flatten

@[simp] theorem repeatWord_zero (background : Word) : repeatWord background 0 = [] := rfl

theorem repeatWord_succ (background : Word) (t : ℕ) :
    repeatWord background (t + 1) = background ++ repeatWord background t := by
  simp [repeatWord, List.replicate_succ]

@[simp] theorem repeatWord_length (background : Word) (t : ℕ) :
    (repeatWord background t).length = background.length * t := by
  induction t with
  | zero => simp
  | succ t ih => simp [repeatWord_succ, ih, Nat.mul_succ, Nat.add_comm]

private theorem background_mod_add_period {d i : ℕ} (hd : background.length ∣ d) :
    (i + d) % background.length = i % background.length := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- A position in the concatenation agrees with the periodic background. -/
theorem repeatWord_getElem? {t i : ℕ} (hi : i < background.length * t) :
    (repeatWord background t)[i]? = some (backgroundLetter background i) := by
  induction t generalizing i with
  | zero => simp at hi
  | succ t ih =>
    rw [repeatWord_succ]
    by_cases h : i < background.length
    · rw [List.getElem?_append_left h]
      simp [backgroundLetter, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]
    · rw [List.getElem?_append_right (by omega)]
      rw [ih (by rw [Nat.mul_succ] at hi; omega)]
      have hmod : i % background.length = (i - background.length) % background.length := by
        conv_lhs => rw [show i = (i - background.length) + background.length by omega]
        exact background_mod_add_period (Nat.dvd_refl _)
      simp only [backgroundLetter, hmod]

/-- The last color of a path of length at least two is its prescribed right endpoint. -/
theorem pathFamily_getLastD (ends : PathEnds background) {n : ℕ} (hn : 2 ≤ n) (default : Stone) :
    (pathFamily background n ends).getLastD default = ends.right := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, pathFamily_length,
    pathFamily_getElem? ends (by omega)]
  simp [PathEnds.color, show n - 1 ≠ 0 by omega]

/-- Shortening a path while keeping its right endpoint preserves its type. -/
theorem pathFamily_take_end (ends : PathEnds background) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (pathFamily background n ends).take (m - 1) ++ [ends.right] =
      pathFamily background m ends := by
  have hlen : ((pathFamily background n ends).take (m - 1)).length = m - 1 := by
    rw [List.length_take_of_le (by simp; omega)]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m - 1
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi,
      pathFamily_getElem? ends (by omega), pathFamily_getElem? ends (by omega)]
    simp [PathEnds.color, show n - 1 - i ≠ 0 by omega, show m - 1 - i ≠ 0 by omega]
  · rw [List.getElem?_append_right (by omega), hlen, List.getElem?_singleton]
    by_cases hi' : i = m - 1
    · subst i
      rw [pathFamily_getElem? ends (by omega)]
      simp [PathEnds.color, show m - 1 ≠ 0 by omega]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [show i - (m - 1) ≠ 0 by omega]

private theorem take_pathFamily_cut (ends : PathEnds background) (l r : ℕ) :
    (pathFamily background (l + 1 + r) ends).take l =
      pathFamily background l ⟨ends.phase, ends.left, ends.color (l - 1) (r + 1)⟩ := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l
  · rw [List.getElem?_take_of_lt hj, pathFamily_getElem? ends (by omega), pathFamily_getElem? _ hj]
    by_cases hfirst : j = 0
    · simp [PathEnds.color, hfirst]
    by_cases hlast : l - 1 - j = 0
    · have hj' : j = l - 1 := by omega
      rw [show l + 1 + r - 1 - j = r + 1 by omega]
      simp [PathEnds.color, hfirst, ← hj']
    · simp only [PathEnds.color, ite_eq_right hfirst, ite_eq_right hlast,
        ite_eq_right (show l + 1 + r - 1 - j ≠ 0 by omega)]
  · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]

/-- The phase inside a right fragment whose deleted source has index l. -/
def PathEnds.rightPhase (ends : PathEnds background) (l : ℕ) : Fin background.length :=
  ⟨(ends.phase.val + l + 1) % background.length, Nat.mod_lt _ (Nat.zero_lt_of_lt ends.phase.isLt)⟩

private theorem drop_pathFamily_cut (ends : PathEnds background) (l r : ℕ) :
    (pathFamily background (l + 1 + r) ends).drop (l + 1) =
      pathFamily background r ⟨ends.rightPhase l, ends.color (l + 1) (r - 1), ends.right⟩ := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop]
  by_cases hj : j < r
  · rw [pathFamily_getElem? ends (by omega), pathFamily_getElem? _ hj]
    by_cases hfirst : j = 0
    · subst j
      rw [show l + 1 + r - 1 - (l + 1 + 0) = r - 1 by omega]
      rfl
    by_cases hlast : r - 1 - j = 0
    · rw [show l + 1 + r - 1 - (l + 1 + j) = 0 by omega]
      simp [PathEnds.color, hfirst, hlast]
    · have hmod : (ends.phase.val + (l + 1 + j - 1)) % background.length =
          ((ends.phase.val + l + 1) % background.length + (j - 1)) % background.length := by
        rw [Nat.mod_add_mod, show ends.phase.val + (l + 1 + j - 1) =
          ends.phase.val + l + 1 + (j - 1) by omega]
      simp only [PathEnds.color, ite_eq_right (show l + 1 + j ≠ 0 by omega),
        ite_eq_right (show l + 1 + r - 1 - (l + 1 + j) ≠ 0 by omega), ite_eq_right hfirst,
        ite_eq_right hlast, backgroundLetter, PathEnds.rightPhase, hmod]
  · rw [List.getElem?_eq_none (by simpa using (show l + 1 + r ≤ l + 1 + j by omega)),
      List.getElem?_eq_none (by simpa using hj)]

private theorem pathFamily_set_last (ends : PathEnds background) (p : Stone) {l : ℕ} (hl : 0 < l) :
    (pathFamily background l ends).set (l - 1) p =
      pathFamily background l { ends with left := if l = 1 then p else ends.left, right := p } := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l
  · rw [pathFamily_getElem? _ hj]
    by_cases he : l - 1 = j
    · subst j
      rw [List.getElem?_set_self (by simpa using hj)]
      by_cases hsingle : l = 1
      · simp [PathEnds.color, hsingle]
      · simp [PathEnds.color, show l - 1 ≠ 0 by omega]
    · rw [List.getElem?_set_ne he, pathFamily_getElem? _ hj]
      have hsingle : l ≠ 1 := by omega
      simp [PathEnds.color, hsingle, show l - 1 - j ≠ 0 by omega]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]

private theorem pathFamily_set_first (ends : PathEnds background) (p : Stone) {r : ℕ} (hr : 0 < r) :
    (pathFamily background r ends).set 0 p = pathFamily background r { ends with left := p } := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < r
  · rw [pathFamily_getElem? _ hj]
    by_cases he : j = 0
    · subst j
      rw [List.getElem?_set_self (by simpa using hr)]
      simp [PathEnds.color]
    · rw [List.getElem?_set_ne (Ne.symm he), pathFamily_getElem? _ hj]
      simp [PathEnds.color, he]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]

/-- The type of the left fragment after a capture at distances l and r from the endpoints. -/
def PathEnds.leftFragment (ends : PathEnds background) (p : Stone) (l r : ℕ) :
    Direction → PathEnds background
  | .left => ⟨ends.phase, if l = 1 then p else ends.left, p⟩
  | .right => ⟨ends.phase, ends.left, ends.color (l - 1) (r + 1)⟩

/-- The type of the right fragment after a capture at distances l and r from the endpoints. -/
def PathEnds.rightFragment (ends : PathEnds background) (p : Stone) (l r : ℕ) :
    Direction → PathEnds background
  | .left => ⟨ends.rightPhase l, ends.color (l + 1) (r - 1), ends.right⟩
  | .right => ⟨ends.rightPhase l, p, ends.right⟩

/-- At a cut with l cells on the left and r on the right, legality depends only
on the two directions and the colors of the source and target. -/
def PathLegal (ends : PathEnds background) (p : Stone) (l r : ℕ) : Direction → Prop
  | .left => 0 < l ∧ ends.color l r = p ∧ ends.color (l - 1) (r + 1) = p.other
  | .right => 0 < r ∧ ends.color l r = p ∧ ends.color (l + 1) (r - 1) = p.other

theorem legal_pathFamily_iff (ends : PathEnds background) (p : Stone) (l r : ℕ) (d : Direction) :
    Legal (pathFamily background (l + 1 + r) ends) p l d ↔ PathLegal ends p l r d := by
  cases d with
  | left =>
    by_cases hl : 0 < l
    · rw [Legal, pathFamily_getElem?_cut]
      change some (ends.color l r) = some p ∧ (_ → _) ∧
        (pathFamily background (l + 1 + r) ends)[l-1]? = some p.other ↔ _
      rw [pathFamily_getElem? ends (by omega)]
      rw [show l + 1 + r - 1 - (l - 1) = r + 1 by omega]
      simp [PathLegal, hl]
    · simp [Legal, PathLegal, hl]
  | right =>
    by_cases hr : 0 < r
    · rw [Legal, pathFamily_getElem?_cut]
      change some (ends.color l r) = some p ∧ (_ → _) ∧
        (pathFamily background (l + 1 + r) ends)[l+1]? = some p.other ↔ _
      rw [pathFamily_getElem? ends (by omega)]
      rw [show l + 1 + r - 1 - (l + 1) = r - 1 by omega]
      simp [PathLegal, hr]
    · simp [Legal, PathLegal, hr, Direction.target]

theorem split_pathFamily {ends : PathEnds background} {p : Stone} {l r : ℕ} {d : Direction}
    (h : PathLegal ends p l r d) :
    split (pathFamily background (l + 1 + r) ends) p l d =
      (pathFamily background l (ends.leftFragment p l r d),
      pathFamily background r (ends.rightFragment p l r d)) := by
  cases d with
  | left =>
    simp only [split, take_pathFamily_cut, drop_pathFamily_cut, PathEnds.leftFragment,
      PathEnds.rightFragment]
    rw [pathFamily_set_last _ _ h.1]
  | right =>
    simp only [split, take_pathFamily_cut, drop_pathFamily_cut, PathEnds.leftFragment,
      PathEnds.rightFragment]
    rw [pathFamily_set_first _ _ h.1]

/-- Moves of a periodic path indexed by the two lengths remaining after the cut. -/
theorem mem_pathFamily_fragments {n : ℕ} {ends : PathEnds background}
    {p : Stone} {pair : Word × Word} :
    pair ∈ fragments (pathFamily background n ends) p ↔
      ∃ l r d, l + 1 + r = n ∧ PathLegal ends p l r d ∧
        pair = (pathFamily background l (ends.leftFragment p l r d),
          pathFamily background r (ends.rightFragment p l r d)) := by
  constructor
  · rintro h
    obtain ⟨l, hl, d, hlegal, rfl⟩ := mem_fragments.mp h
    have hn : l + 1 + (n - (l + 1)) = n := by simp at hl; omega
    generalize n - (l + 1) = r at hn
    subst n
    exact ⟨l, r, d, rfl, (legal_pathFamily_iff ends p l r d).mp hlegal,
      split_pathFamily ((legal_pathFamily_iff ends p l r d).mp hlegal)⟩
  · rintro ⟨l, r, d, rfl, hlegal, rfl⟩
    refine mem_fragments.mpr ⟨l, ?_, d, (legal_pathFamily_iff ends p l r d).mpr hlegal,
      split_pathFamily hlegal⟩
    simp only [pathFamily_length]
    omega

/-- Both fragments of any capture remain in the endpoint family. -/
theorem pathFamily_fragments {n : ℕ} {ends : PathEnds background} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments (pathFamily background n ends) p) :
    ∃ a b, pair.1 = pathFamily background pair.1.length a ∧
      pair.2 = pathFamily background pair.2.length b := by
  obtain ⟨l, r, d, _, _, rfl⟩ := mem_pathFamily_fragments.mp h
  exact ⟨ends.leftFragment p l r d, ends.rightFragment p l r d, by simp, by simp⟩

private theorem PathEnds.color_grow_left (ends : PathEnds background) {l r d : ℕ}
    (hd : background.length ∣ d) (hl : 0 < l) : ends.color (l + d) r = ends.color l r := by
  have hindex : ends.phase.val + (l + d - 1) = ends.phase.val + (l - 1) + d := by omega
  simp [PathEnds.color, show l ≠ 0 by omega,
    backgroundLetter, hindex, background_mod_add_period hd]

private theorem PathEnds.color_grow_right (ends : PathEnds background) {l r d : ℕ} (hr : 0 < r) :
    ends.color l (r + d) = ends.color l r := by
  simp [PathEnds.color, show r ≠ 0 by omega]

private theorem PathEnds.rightPhase_grow_left (ends : PathEnds background) (l : ℕ) {d : ℕ}
    (hd : background.length ∣ d) : ends.rightPhase (l + d) = ends.rightPhase l := by
  apply Fin.ext
  change (ends.phase.val + (l + d) + 1) % background.length = _
  rw [show ends.phase.val + (l + d) + 1 = ends.phase.val + l + 1 + d by omega,
    background_mod_add_period hd]
  rfl

/-- Extending the left fragment by a multiple of the background length preserves
legality and the two fragment types. -/
theorem pathFamily_grow_left (ends : PathEnds background) (p : Stone) {l r d : ℕ}
    (hd : background.length ∣ d) (hl : 2 ≤ l) (dir : Direction) :
    (PathLegal ends p (l + d) r dir ↔ PathLegal ends p l r dir) ∧
      ends.leftFragment p (l + d) r dir = ends.leftFragment p l r dir ∧
      ends.rightFragment p (l + d) r dir = ends.rightFragment p l r dir := by
  have hsource := ends.color_grow_left (r := r) hd (show 0 < l by omega)
  have hleft : ends.color (l + d - 1) (r + 1) = ends.color (l - 1) (r + 1) := by
    rw [show l + d - 1 = (l - 1) + d by omega, PathEnds.color_grow_left _ hd (by omega)]
  have hright : ends.color (l + d + 1) (r - 1) = ends.color (l + 1) (r - 1) := by
    rw [show l + d + 1 = (l + 1) + d by omega, PathEnds.color_grow_left _ hd (by omega)]
  cases dir <;> simp [PathLegal, PathEnds.leftFragment, PathEnds.rightFragment, hsource, hleft,
    hright, PathEnds.rightPhase_grow_left _ _ hd, show l ≠ 1 by omega,
    show l + d ≠ 1 by omega, show 0 < l by omega, show 0 < l + d by omega]

/-- Extending the right fragment preserves legality and the two fragment types. -/
theorem pathFamily_grow_right (ends : PathEnds background) (p : Stone) {l r d : ℕ}
    (hr : 2 ≤ r) (dir : Direction) :
    (PathLegal ends p l (r + d) dir ↔ PathLegal ends p l r dir) ∧
      ends.leftFragment p l (r + d) dir = ends.leftFragment p l r dir ∧
      ends.rightFragment p l (r + d) dir = ends.rightFragment p l r dir := by
  have hsource := ends.color_grow_right (l := l) (d := d) (show 0 < r by omega)
  have hleft : ends.color (l - 1) (r + d + 1) = ends.color (l - 1) (r + 1) := by
    rw [show r + d + 1 = (r + 1) + d by omega, PathEnds.color_grow_right _ (by omega)]
  have hright : ends.color (l + 1) (r + d - 1) = ends.color (l + 1) (r - 1) := by
    rw [show r + d - 1 = (r - 1) + d by omega, PathEnds.color_grow_right _ (by omega)]
  cases dir <;> simp [PathLegal, PathEnds.leftFragment, PathEnds.rightFragment, hsource, hleft,
    hright, show 0 < r by omega, show 0 < r + d by omega]

end Xxoxxo.Affine
