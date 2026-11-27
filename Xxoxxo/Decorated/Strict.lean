/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut

/-!
# Strict value change under translation

The cuts `Jₙ = {n • up | n • up, n • up + star}` translate by `up` on both sides.
Their values satisfy a strict inequality because the extra Right move in the
increment has value at most the translated cut.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated

open Affine

/-- The cut with one Left option and two Right options used in the strict example. -/
def jCut (n : ℕ) : Cut := ⟨[n • up], [n • up, n • up + star]⟩

/-- The value of `Jₙ`. -/
def jValue (n : ℕ) : Game.{0} := (jCut n).value

/-- The designated presentations translate exactly from one index to the next. -/
theorem jCut_translate (n : ℕ) : (jCut n).translate up = jCut (n + 1) := by
  simp [jCut, Cut.translate, succ_nsmul, add_left_comm, add_comm]

private theorem compare {Q K : Cut} : Q.value ≤ K.value ↔
    (∀ l ∈ Q.left, ¬K.value ≤ l) ∧ (∀ r ∈ K.right, ¬r ≤ Q.value) :=
  gameFromOptions_le_iff

private theorem not_ge_left {Q : Cut} {l : Game.{0}} (h : l ∈ Q.left) : ¬Q.value ≤ l :=
  (compare.mp (le_refl Q.value)).1 l h

private theorem not_le_right {Q : Cut} {r : Game.{0}} (h : r ∈ Q.right) : ¬r ≤ Q.value :=
  (compare.mp (le_refl Q.value)).2 r h

private def upCopiesCut : ℕ → Cut
  | 0 => ⟨[], []⟩
  | n + 1 => ⟨[n • up], [n • up + star]⟩

@[simp] private theorem upCopiesCut_value (n : ℕ) : (upCopiesCut n).value = n • up := by
  cases n with
  | zero =>
    change gameFromOptions [] [] = 0 • up
    rw [zero_nsmul, ← zero_eq_gameFromOptions]
  | succ n =>
    have h : (n + 1) • IGame.up.{0} =
        !{{n • IGame.up} | {n • IGame.up + IGame.star}} := by
      rw [← IGame.ofSets_moves' ((n + 1) • IGame.up.{0})]
      simp [IGame.moves_succ_nsmul]
    simpa [upCopiesCut, Cut.value, gameFromOptions, up, star] using (congrArg Game.mk h).symm

private def starCut : Cut := ⟨[0], [0]⟩
private def upCut : Cut := ⟨[0], [star]⟩

@[simp] private theorem starCut_value : starCut.value = star := star_eq_gameFromOptions.symm
@[simp] private theorem upCut_value : upCut.value = up := up_eq_gameFromOptions.symm

private theorem up_pos : 0 < up := Game.mk_lt_mk.mpr IGame.up_pos

private theorem up_star_not_le_zero : ¬up + star ≤ 0 := by
  exact fun h ↦ IGame.zero_fuzzy_up_add_star.2 (Game.mk_le_mk.mp h)

private theorem no_add_le (x y : Game.{0}) (h : ¬y ≤ 0) : ¬x + y ≤ x := by
  intro hle
  apply h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using add_le_add (le_refl (-x)) hle

private theorem up_le_succ (n : ℕ) : n • up ≤ (n + 1) • up := by
  rw [succ_nsmul]
  simpa only [add_zero] using add_le_add (le_refl (n • up)) up_pos.le

private theorem nsmul_up_le_j_succ (n : ℕ) : n • up ≤ jValue (n + 1) := by
  rw [jValue, ← upCopiesCut_value n]
  apply compare.mpr
  constructor
  · intro l hl
    cases n with
    | zero => simp [upCopiesCut] at hl
    | succ n =>
      have he : l = n • up := by simpa [upCopiesCut] using hl
      subst l
      intro h
      have ha : (n + 1 + 1) • up ∈ (jCut (n + 1 + 1)).left := by simp [jCut]
      have hc : (jCut (n + 1 + 1)).value ≤ (upCopiesCut n).value := by
        simpa only [upCopiesCut_value] using h
      exact (compare.mp hc).1 _ ha (by
        simpa only [upCopiesCut_value] using (up_le_succ n).trans (up_le_succ (n + 1)))
  · intro r hr
    rw [upCopiesCut_value]
    change r ∈ [(n + 1) • up, (n + 1) • up + star] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simpa only [succ_nsmul] using no_add_le (n • up) up (not_le_of_gt up_pos)
    · simpa only [succ_nsmul, add_assoc] using no_add_le (n • up) (up + star) up_star_not_le_zero

private theorem not_j_succ_le_j (n : ℕ) : ¬jValue (n + 1) ≤ jValue n := by
  intro h
  exact (compare.mp h).2 (n • up) (by simp [jCut]) (nsmul_up_le_j_succ n)

private theorem not_j_succ_le_nsmul_add_star (n : ℕ) : ¬jValue (n + 1) ≤ n • up + star := by
  rw [← upCopiesCut_value n, ← starCut_value, ← Cut.value_add]
  intro h
  apply (compare.mp h).2 (n • up) ?_ (nsmul_up_le_j_succ n)
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨0, by simp [starCut], by simp⟩

private theorem j_add_star_le_succ (n : ℕ) : jValue n + star ≤ jValue (n + 1) := by
  rw [jValue, jValue, ← starCut_value, ← Cut.value_add]
  have hs : star + star = 0 := IGame.Impartial.mk_add_self IGame.star
  let Q := (jCut n).add starCut
  change Q.value ≤ (jCut (n + 1)).value
  apply compare.mpr
  constructor
  · intro l hl
    have hlist : Q.left = [n • up + star, jValue n] := by
      simp [Q, Cut.add, jCut, starCut, ← starCut_value, jValue]
    rw [hlist] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact not_j_succ_le_nsmul_add_star n
    · exact not_j_succ_le_j n
  · intro r hr
    have ha : n • up ∈ Q.right := by
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨n • up + star, by simp [jCut], by simp [add_assoc, hs]⟩
    have hb : n • up + star ∈ Q.right := by
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨n • up, by simp [jCut], by simp⟩
    change r ∈ [(n + 1) • up, (n + 1) • up + star] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun h ↦ not_le_right ha ((up_le_succ n).trans h)
    · exact fun h ↦ not_le_right hb ((add_le_add (up_le_succ n) le_rfl).trans h)

/-- The translated options do not determine an additive shift of the value in the strict example. -/
theorem jValue_add_up_lt_succ (n : ℕ) : jValue n + up < jValue (n + 1) := by
  rw [jValue, jValue, ← upCut_value, ← Cut.value_add]
  let Q := (jCut n).add upCut
  have hL : Q.left = [(n + 1) • up, jValue n] := by
    simp [Q, Cut.add, jCut, upCut, ← upCut_value, succ_nsmul, jValue]
  have hR : Q.right = [(n + 1) • up, (n + 1) • up + star, jValue n + star] := by
    simp [Q, Cut.add, jCut, upCut, ← upCut_value, succ_nsmul, jValue,
      add_comm, add_left_comm]
  change Q.value < (jCut (n + 1)).value
  rw [lt_iff_le_not_ge]
  constructor
  · apply compare.mpr
    constructor
    · intro l hl
      rw [hL] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact not_ge_left (by simp [jCut])
      · exact not_j_succ_le_j n
    · intro r hr
      apply not_le_right (Q := Q)
      rw [hR]
      change r ∈ [(n + 1) • up, (n + 1) • up + star] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  · intro h
    exact (compare.mp h).2 _ (by simp [hR]) (j_add_star_le_succ n)

end Xxoxxo.Decorated

end
