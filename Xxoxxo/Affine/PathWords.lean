/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background

/-! # Concatenated blocks in the periodic path family -/

public section

namespace Xxoxxo.Affine

variable {background : Word}

/-- Every nonempty repetition has the first stone of its background. -/
@[simp] theorem repeatWord_head?_succ (t : ℕ) :
    (repeatWord background (t + 1)).head? = background.head? := by
  cases background with
  | nil => induction t <;> simp_all [repeatWord_succ]
  | cons a tail => simp [repeatWord_succ]

/-- Every nonempty repetition has the last stone of its background. -/
@[simp] theorem repeatWord_getLast?_succ (t : ℕ) :
    (repeatWord background (t + 1)).getLast? = background.getLast? := by
  induction t with
  | zero => simp [repeatWord_succ]
  | succ t ih =>
    rw [repeatWord_succ, List.getLast?_append, ih]
    cases background.getLast? <;> rfl

/-- A repetition with at most one extra stone at each end has the corresponding
periodic interior and the actual endpoint colors. -/
theorem padded_repeatWord_eq_pathFamily (t : ℕ) (before after : Word)
    (hB : before.length ≤ 1) (hA : after.length ≤ 1) (e : PathEnds background)
    (hphase : e.phase.val = (1 - before.length) % background.length)
    (hleft : (before ++ repeatWord background t ++ after).head? = some e.left)
    (hright : (before ++ repeatWord background t ++ after).getLast? = some e.right) :
    before ++ repeatWord background t ++ after =
      pathFamily background (before.length + background.length * t + after.length) e := by
  let w := before ++ repeatWord background t ++ after
  have hw : w = before ++ repeatWord background t ++ after := rfl
  have hlen : w.length = before.length + background.length * t + after.length := by
    simp [w, Nat.add_assoc]
  rw [← hlen]
  change w = pathFamily background w.length e
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · rw [pathFamily_getElem? e hi]
    by_cases hfirst : i = 0
    · subst i
      rw [← hw, List.head?_eq_getElem?] at hleft
      simpa [PathEnds.color] using hleft
    by_cases hlast : w.length - 1 - i = 0
    · have he : w.length - 1 = i := by omega
      rw [← hw, List.getLast?_eq_getElem?, he] at hright
      simpa [PathEnds.color, hfirst, hlast] using hright
    · have hbefore : before.length ≤ i := by omega
      have hinterior : i - before.length < background.length * t := by omega
      conv_lhs => rw [hw, List.append_assoc]
      rw [List.getElem?_append_right hbefore,
        List.getElem?_append_left (by simpa using hinterior), repeatWord_getElem? hinterior]
      have hmod : (i - before.length) % background.length =
          (e.phase.val + (i - 1)) % background.length := by
        rw [hphase, Nat.mod_add_mod]
        congr 1
        omega
      simp [PathEnds.color, hfirst, hlast, backgroundLetter, hmod]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hi)]

end Xxoxxo.Affine

end
