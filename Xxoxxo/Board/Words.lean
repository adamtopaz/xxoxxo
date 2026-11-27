/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Mathlib.Data.List.OfFn

/-! # Linear Clobber words

A move deletes its source, changes the color at the target, and splits the word
at the source. The empty word is allowed on either side of the cut.
-/

@[expose] public section

namespace Xxoxxo

/-- Black stones belong to Left, and white stones belong to Right. -/
inductive Stone
  | x
  | o
  deriving DecidableEq, Repr

/-- A contiguous, fully occupied segment of the path. -/
abbrev Word := List Stone

/-- The opponent's color. -/
def Stone.other : Stone → Stone
  | .x => .o
  | .o => .x

@[simp] theorem Stone.other_ne_self (p : Stone) : p.other ≠ p := by cases p <;> decide

/-- The two possible directions of a capture along the path. -/
inductive Direction
  | left
  | right
  deriving DecidableEq, Repr

/-- The neighboring index for a capture in this direction. Leftward captures
require a positive source index. -/
def Direction.target (d : Direction) (i : ℕ) : ℕ :=
  match d with
  | .left => i - 1
  | .right => i + 1

/-- A stone belonging to the moving player can capture an adjacent enemy stone. -/
def Legal (w : Word) (p : Stone) (i : ℕ) (d : Direction) : Prop :=
  w[i]? = some p ∧ (d = .left → 0 < i) ∧ w[d.target i]? = some p.other

instance (w : Word) (p : Stone) (i : ℕ) (d : Direction) : Decidable (Legal w p i d) := by
  unfold Legal
  infer_instance

/-- The two words on either side of the newly vacated source. -/
def split (w : Word) (p : Stone) (i : ℕ) (d : Direction) : Word × Word :=
  match d with
  | .left => ((w.take i).set (i - 1) p, w.drop (i + 1))
  | .right => (w.take i, (w.drop (i + 1)).set 0 p)

/-- The fragment pairs of all legal moves for a player. -/
def fragments (w : Word) (p : Stone) : List (Word × Word) :=
  (List.range w.length).flatMap fun i =>
    [Direction.left, Direction.right].filterMap fun d =>
      if Legal w p i d then some (split w p i d) else none

/-- Every enumerated result comes from a legal adjacent capture, and every legal
adjacent capture contributes its fragment pair. -/
theorem mem_fragments {w : Word} {p : Stone} {pair : Word × Word} :
    pair ∈ fragments w p ↔
      ∃ i < w.length, ∃ d, Legal w p i d ∧ split w p i d = pair := by
  simp only [fragments, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, d, _, hd⟩
    by_cases h : Legal w p i d
    · exact ⟨i, hi, d, h, by simpa [h] using hd⟩
    · simp [h] at hd
  · rintro ⟨i, hi, d, hd, rfl⟩
    exact ⟨i, hi, d, by cases d <;> simp, by simp [hd]⟩

/-- The fragment lengths are the distances from the source to the endpoints. -/
theorem split_lengths {w : Word} {p : Stone} {i : ℕ} {d : Direction} (hi : i < w.length) :
    (split w p i d).1.length = i ∧ (split w p i d).2.length = w.length - (i + 1) := by
  cases d <;> simp [split, List.length_take_of_le hi.le]

/-- A capture removes exactly one stone. -/
theorem fragment_total_length {w : Word} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments w p) : pair.1.length + 1 + pair.2.length = w.length := by
  obtain ⟨i, hi, d, _, rfl⟩ := mem_fragments.mp h
  obtain ⟨hl, hr⟩ := split_lengths (w := w) (p := p) (d := d) hi
  omega

theorem fragment_lengths_lt {w : Word} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments w p) : pair.1.length < w.length ∧ pair.2.length < w.length := by
  have hlen := fragment_total_length h
  omega

theorem fragments_eq_nil_of_length_le_one {w : Word} (h : w.length ≤ 1) (p : Stone) :
    fragments w p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro pair hmem
  obtain ⟨i, hi, d, hl, _⟩ := mem_fragments.mp hmem
  have hi0 : i = 0 := by omega
  subst i
  rcases hl with ⟨_, hleft, htarget⟩
  cases d with
  | left => exact (Nat.lt_irrefl 0) (hleft rfl)
  | right =>
    obtain ⟨hh, _⟩ := List.getElem?_eq_some_iff.mp htarget
    change 1 < w.length at hh
    omega

/-- The phase of the interior and the freely chosen endpoint colors. -/
@[ext] structure Ends where
  /-- The index in the period xxo at the first interior cell. -/
  phase : Fin 3
  /-- The color of the left endpoint. -/
  left : Stone
  /-- The color of the right endpoint. -/
  right : Stone
  deriving DecidableEq, Repr

/-- The letter at the given index in the infinite repetition of xxo. -/
def pattern (i : ℕ) : Stone :=
  if i % 3 = 2 then .o else .x

/-- Color at a cell, specified by its distances from both endpoints. -/
def Ends.color (ends : Ends) (l r : ℕ) : Stone :=
  if l = 0 then ends.left
  else if r = 0 then ends.right
  else pattern (ends.phase.val + (l - 1))

/-- The endpoint family, with the left color used for a word of length one. -/
def family (n : ℕ) (ends : Ends) : Word :=
  List.ofFn fun i : Fin n => ends.color i (n - 1 - i)

@[simp] theorem family_length (n : ℕ) (ends : Ends) : (family n ends).length = n := by
  simp [family]

theorem family_getElem? {n i : ℕ} (ends : Ends) (hi : i < n) :
    (family n ends)[i]? = some (ends.color i (n - 1 - i)) := by
  simp [family, hi]

theorem family_getElem?_cut (ends : Ends) (l r : ℕ) :
    (family (l + 1 + r) ends)[l]? = some (ends.color l r) := by
  rw [family_getElem? ends (by omega)]
  congr 2
  omega

/-- A word with three interior letters determines its phase and endpoints. -/
theorem family_ends_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (family n) := by
  intro a b hab
  ext
  · have h (i : ℕ) (hpos : 0 < i) (hi : i < n - 1) :
        pattern (a.phase.val + (i - 1)) = pattern (b.phase.val + (i - 1)) := by
      have he := congrArg (fun w : Word => w[i]?) hab
      rw [family_getElem? a (by omega), family_getElem? b (by omega)] at he
      simpa [Ends.color, show i ≠ 0 by omega, show n - 1 - i ≠ 0 by omega] using he
    have h₁ := h 1 (by omega) (by omega)
    have h₂ := h 2 (by omega) (by omega)
    have h₃ := h 3 (by omega) (by omega)
    have ha := a.phase.isLt
    have hb := b.phase.isLt
    have ha' : a.phase.val = 0 ∨ a.phase.val = 1 ∨ a.phase.val = 2 := by omega
    have hb' : b.phase.val = 0 ∨ b.phase.val = 1 ∨ b.phase.val = 2 := by omega
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
      simp [pattern, ha', hb'] at h₁ h₂ h₃ ⊢
  · have he := congrArg (fun w : Word => w[0]?) hab
    rw [family_getElem? a (by omega), family_getElem? b (by omega)] at he
    simpa [Ends.color] using he
  · have he := congrArg (fun w : Word => w[n-1]?) hab
    rw [family_getElem? a (by omega), family_getElem? b (by omega)] at he
    simpa [Ends.color, show n - 1 ≠ 0 by omega] using he

/-- The word formed by concatenating t copies of xxo. -/
def repeatXXO (t : ℕ) : Word :=
  (List.replicate t [Stone.x, .x, .o]).flatten

@[simp] theorem repeatXXO_zero : repeatXXO 0 = [] := rfl

theorem repeatXXO_succ (t : ℕ) : repeatXXO (t + 1) = [.x, .x, .o] ++ repeatXXO t := by
  simp [repeatXXO, List.replicate_succ]

@[simp] theorem repeatXXO_length (t : ℕ) : (repeatXXO t).length = 3 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [repeatXXO_succ]
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Indexing a repeated block agrees with the periodic background. -/
theorem repeatXXO_getElem? {t i : ℕ} (hi : i < 3 * t) :
    (repeatXXO t)[i]? = some (pattern i) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [repeatXXO_succ]
    by_cases h : i < 3
    · rw [List.getElem?_append_left (by simpa using h)]
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> rfl
    · rw [List.getElem?_append_right (by simpa using h)]
      change (repeatXXO t)[i-3]? = some (pattern i)
      rw [ih (by omega)]
      simp only [pattern, show (i - 3) % 3 = i % 3 by omega]

/-- A nonempty repetition has interior phase one and endpoints x and o. -/
theorem repeatXXO_eq_family {t : ℕ} (ht : 0 < t) :
    repeatXXO t = family (3 * t) ⟨1, .x, .o⟩ := by
  have hlast : (3 * t - 1) % 3 = 2 := by omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 3 * t
  · rw [repeatXXO_getElem? hi, family_getElem? _ hi]
    by_cases hleft : i = 0
    · subst i
      rfl
    by_cases hright : 3 * t - 1 - i = 0
    · have hiLast : i = 3 * t - 1 := by omega
      rw [show pattern i = .o by simp [pattern, hiLast, hlast]]
      simp [Ends.color, hleft, hright]
    · simp [Ends.color, hleft, hright, show 1 + (i - 1) = i by omega]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]

end Xxoxxo
