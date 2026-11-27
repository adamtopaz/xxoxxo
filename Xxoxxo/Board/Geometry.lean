/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Words

/-! # Cuts in the endpoint family -/

@[expose] public section

namespace Xxoxxo

private theorem take_family (ends : Ends) (l r : ℕ) :
    (family (l + 1 + r) ends).take l =
      family l ⟨ends.phase, ends.left, ends.color (l - 1) (r + 1)⟩ := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l
  · rw [List.getElem?_take_of_lt hj, family_getElem? ends (by omega), family_getElem? _ hj]
    by_cases hfirst : j = 0
    · simp [Ends.color, hfirst]
    by_cases hlast : l - 1 - j = 0
    · have hj' : j = l - 1 := by omega
      rw [show l + 1 + r - 1 - j = r + 1 by omega]
      simp [Ends.color, hfirst, ← hj']
    · simp only [Ends.color, ite_eq_right hfirst, ite_eq_right hlast,
        ite_eq_right (show l + 1 + r - 1 - j ≠ 0 by omega)]
  · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]

/-- The phase inside a right fragment whose deleted source has index l. -/
def Ends.rightPhase (ends : Ends) (l : ℕ) : Fin 3 :=
  ⟨(ends.phase.val + l + 1) % 3, Nat.mod_lt _ (by decide)⟩

private theorem drop_family (ends : Ends) (l r : ℕ) :
    (family (l + 1 + r) ends).drop (l + 1) =
      family r ⟨ends.rightPhase l, ends.color (l + 1) (r - 1), ends.right⟩ := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop]
  by_cases hj : j < r
  · rw [family_getElem? ends (by omega), family_getElem? _ hj]
    by_cases hfirst : j = 0
    · subst j
      rw [show l + 1 + r - 1 - (l + 1 + 0) = r - 1 by omega]
      rfl
    by_cases hlast : r - 1 - j = 0
    · rw [show l + 1 + r - 1 - (l + 1 + j) = 0 by omega]
      simp [Ends.color, hfirst, hlast]
    · have hmod : (ends.phase.val + (l + 1 + j - 1)) % 3 =
          ((ends.phase.val + l + 1) % 3 + (j - 1)) % 3 := by omega
      simp only [Ends.color, ite_eq_right (show l + 1 + j ≠ 0 by omega),
        ite_eq_right (show l + 1 + r - 1 - (l + 1 + j) ≠ 0 by omega), ite_eq_right hfirst,
        ite_eq_right hlast, pattern, Ends.rightPhase, hmod]
      rfl
  · rw [List.getElem?_eq_none (by simpa using (show l + 1 + r ≤ l + 1 + j by omega)),
      List.getElem?_eq_none (by simpa using hj)]

private theorem family_set_last (ends : Ends) (p : Stone) {l : ℕ} (hl : 0 < l) :
    (family l ends).set (l - 1) p =
      family l { ends with left := if l = 1 then p else ends.left, right := p } := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l
  · rw [family_getElem? _ hj]
    by_cases he : l - 1 = j
    · subst j
      rw [List.getElem?_set_self (by simpa using hj)]
      by_cases hsingle : l = 1
      · simp [Ends.color, hsingle]
      · simp [Ends.color, show l - 1 ≠ 0 by omega]
    · rw [List.getElem?_set_ne he, family_getElem? _ hj]
      have hsingle : l ≠ 1 := by omega
      simp [Ends.color, hsingle, show l - 1 - j ≠ 0 by omega]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]

private theorem family_set_first (ends : Ends) (p : Stone) {r : ℕ} (hr : 0 < r) :
    (family r ends).set 0 p = family r { ends with left := p } := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < r
  · rw [family_getElem? _ hj]
    by_cases he : j = 0
    · subst j
      rw [List.getElem?_set_self (by simpa using hr)]
      simp [Ends.color]
    · rw [List.getElem?_set_ne (Ne.symm he), family_getElem? _ hj]
      simp [Ends.color, he]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]

/-- The type of the left fragment after a capture at distances l and r from the endpoints. -/
def Ends.leftFragment (ends : Ends) (p : Stone) (l r : ℕ) : Direction → Ends
  | .left => ⟨ends.phase, if l = 1 then p else ends.left, p⟩
  | .right => ⟨ends.phase, ends.left, ends.color (l - 1) (r + 1)⟩

/-- The type of the right fragment after a capture at distances l and r from the endpoints. -/
def Ends.rightFragment (ends : Ends) (p : Stone) (l r : ℕ) : Direction → Ends
  | .left => ⟨ends.rightPhase l, ends.color (l + 1) (r - 1), ends.right⟩
  | .right => ⟨ends.rightPhase l, p, ends.right⟩

/-- At a cut with l cells on the left and r on the right, legality depends only
on the two directions and the colors of the source and target. -/
def FamilyLegal (ends : Ends) (p : Stone) (l r : ℕ) : Direction → Prop
  | .left => 0 < l ∧ ends.color l r = p ∧ ends.color (l - 1) (r + 1) = p.other
  | .right => 0 < r ∧ ends.color l r = p ∧ ends.color (l + 1) (r - 1) = p.other

theorem legal_family_iff (ends : Ends) (p : Stone) (l r : ℕ) (d : Direction) :
    Legal (family (l + 1 + r) ends) p l d ↔ FamilyLegal ends p l r d := by
  cases d with
  | left =>
    by_cases hl : 0 < l
    · rw [Legal, family_getElem?_cut]
      change some (ends.color l r) = some p ∧ (_ → _) ∧
        (family (l + 1 + r) ends)[l-1]? = some p.other ↔ _
      rw [family_getElem? ends (by omega)]
      rw [show l + 1 + r - 1 - (l - 1) = r + 1 by omega]
      simp [FamilyLegal, hl]
    · simp [Legal, FamilyLegal, hl]
  | right =>
    by_cases hr : 0 < r
    · rw [Legal, family_getElem?_cut]
      change some (ends.color l r) = some p ∧ (_ → _) ∧
        (family (l + 1 + r) ends)[l+1]? = some p.other ↔ _
      rw [family_getElem? ends (by omega)]
      rw [show l + 1 + r - 1 - (l + 1) = r - 1 by omega]
      simp [FamilyLegal, hr]
    · simp [Legal, FamilyLegal, hr, Direction.target]

theorem split_family {ends : Ends} {p : Stone} {l r : ℕ} {d : Direction}
    (h : FamilyLegal ends p l r d) :
    split (family (l + 1 + r) ends) p l d =
      (family l (ends.leftFragment p l r d), family r (ends.rightFragment p l r d)) := by
  cases d with
  | left =>
    simp only [split, take_family, drop_family, Ends.leftFragment, Ends.rightFragment]
    rw [family_set_last _ _ h.1]
  | right =>
    simp only [split, take_family, drop_family, Ends.leftFragment, Ends.rightFragment]
    rw [family_set_first _ _ h.1]

/-- Moves of a family word indexed by the two lengths remaining after the cut. -/
theorem mem_family_fragments {n : ℕ} {ends : Ends} {p : Stone} {pair : Word × Word} :
    pair ∈ fragments (family n ends) p ↔
      ∃ l r d, l + 1 + r = n ∧ FamilyLegal ends p l r d ∧
        pair = (family l (ends.leftFragment p l r d), family r (ends.rightFragment p l r d)) := by
  constructor
  · rintro h
    obtain ⟨l, hl, d, hlegal, rfl⟩ := mem_fragments.mp h
    have hn : l + 1 + (n - (l + 1)) = n := by simp at hl; omega
    generalize n - (l + 1) = r at hn
    subst n
    exact ⟨l, r, d, rfl, (legal_family_iff ends p l r d).mp hlegal,
      split_family ((legal_family_iff ends p l r d).mp hlegal)⟩
  · rintro ⟨l, r, d, rfl, hlegal, rfl⟩
    refine mem_fragments.mpr ⟨l, ?_, d, (legal_family_iff ends p l r d).mpr hlegal,
      split_family hlegal⟩
    simp only [family_length]
    omega

/-- Both fragments of any capture remain in the endpoint family. -/
theorem family_fragments {n : ℕ} {ends : Ends} {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments (family n ends) p) :
    ∃ a b, pair.1 = family pair.1.length a ∧ pair.2 = family pair.2.length b := by
  obtain ⟨l, r, d, _, _, rfl⟩ := mem_family_fragments.mp h
  exact ⟨ends.leftFragment p l r d, ends.rightFragment p l r d, by simp, by simp⟩

private theorem Ends.color_grow_left (ends : Ends) {l r : ℕ} (hl : 0 < l) :
    ends.color (l + 6) r = ends.color l r := by
  have hmod : (ends.phase.val + (l + 5)) % 3 = (ends.phase.val + (l - 1)) % 3 := by omega
  simp [Ends.color, show l ≠ 0 by omega, pattern, hmod]

private theorem Ends.color_grow_right (ends : Ends) {l r : ℕ} (hr : 0 < r) :
    ends.color l (r + 6) = ends.color l r := by
  simp [Ends.color, show r ≠ 0 by omega]

private theorem Ends.rightPhase_grow_left (ends : Ends) (l : ℕ) :
    ends.rightPhase (l + 6) = ends.rightPhase l := by
  apply Fin.ext
  simp only [Ends.rightPhase]
  omega

/-- Extending the left fragment by one six-cell period preserves the colors at
the cut and the endpoint types of the two fragments. -/
theorem family_grow_left (ends : Ends) (p : Stone) {l r : ℕ} (hl : 2 ≤ l) (d : Direction) :
    (FamilyLegal ends p (l + 6) r d ↔ FamilyLegal ends p l r d) ∧
      ends.leftFragment p (l + 6) r d = ends.leftFragment p l r d ∧
      ends.rightFragment p (l + 6) r d = ends.rightFragment p l r d := by
  have hsource := ends.color_grow_left (r := r) (show 0 < l by omega)
  have hleft : ends.color (l + 5) (r + 1) = ends.color (l - 1) (r + 1) := by
    rw [show l + 5 = (l - 1) + 6 by omega, Ends.color_grow_left _ (by omega)]
  have hright : ends.color (l + 6 + 1) (r - 1) = ends.color (l + 1) (r - 1) := by
    rw [show l + 6 + 1 = (l + 1) + 6 by omega, Ends.color_grow_left _ (by omega)]
  cases d <;> simp [FamilyLegal, Ends.leftFragment, Ends.rightFragment, hsource, hleft, hright,
    Ends.rightPhase_grow_left, show ¬ l = 1 by omega, show 0 < l by omega]

/-- Extending the right fragment by one six-cell period preserves the colors at
the cut and the endpoint types of the two fragments. -/
theorem family_grow_right (ends : Ends) (p : Stone) {l r : ℕ} (hr : 2 ≤ r) (d : Direction) :
    (FamilyLegal ends p l (r + 6) d ↔ FamilyLegal ends p l r d) ∧
      ends.leftFragment p l (r + 6) d = ends.leftFragment p l r d ∧
      ends.rightFragment p l (r + 6) d = ends.rightFragment p l r d := by
  have hsource := ends.color_grow_right (l := l) (show 0 < r by omega)
  have hleft : ends.color (l - 1) (r + 6 + 1) = ends.color (l - 1) (r + 1) := by
    rw [show r + 6 + 1 = (r + 1) + 6 by omega, Ends.color_grow_right _ (by omega)]
  have hright : ends.color (l + 1) (r + 5) = ends.color (l + 1) (r - 1) := by
    rw [show r + 5 = (r - 1) + 6 by omega, Ends.color_grow_right _ (by omega)]
  cases d <;> simp [FamilyLegal, Ends.leftFragment, Ends.rightFragment, hsource, hleft, hright,
    show 0 < r by omega]

end Xxoxxo
