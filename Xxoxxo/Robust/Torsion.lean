/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Stabilization
public import CombinatorialGames.Game.Impartial.Grundy
import Xxoxxo.Board.Symmetry

/-!
# Finite nimber torsion for translated cuts

Nimbers below a power of two are closed under sums and under moves.
A stock move adds its nimber value by exclusive-or, for either sign of
the stock. This supplies both signed jumps for the positive increment
with Left option zero and Right option a fixed nonzero finite nimber.
-/

@[expose] public section

namespace Xxoxxo.Robust

open Affine Decorated Nimber

/-- The normal-play value of a finite nim heap. -/
noncomputable def nimValue (m : ℕ) : Game.{0} := Game.mk (IGame.nim (∗m))

@[simp] theorem nimValue_zero : nimValue 0 = 0 := by simp [nimValue]

@[simp] theorem nimValue_one : nimValue 1 = star := by simp [nimValue, star]

@[simp] theorem nimValue_neg (m : ℕ) : -nimValue m = nimValue m := by
  rw [nimValue, ← Game.mk_neg, IGame.neg_nim]

theorem nimValue_xor (a b : ℕ) : nimValue (a ^^^ b) = nimValue a + nimValue b := by
  unfold nimValue
  rw [← Nimber.add_nat, ← Game.mk_add, Game.mk_eq_mk]
  exact (IGame.nim_add_equiv _ _).symm

/-- All smaller heaps are available, with the same move list for both players. -/
def nimArenaMoves {k : ℕ} (m : Fin (2 ^ k)) : List (Fin (2 ^ k)) :=
  (List.finRange m.val).map (Fin.castLE m.isLt.le)

theorem mem_nimArenaMoves {k : ℕ} (m q : Fin (2 ^ k)) :
    q ∈ nimArenaMoves m ↔ q.val < m.val := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact i.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨q.val, h⟩, by simp, Fin.ext rfl⟩

private theorem nimArenaMoves_eq_options {k : ℕ} (m : Fin (2 ^ k)) (p : Player) :
    optionSet ((nimArenaMoves m).map (fun q ↦ IGame.nim (∗q.val))) =
      (IGame.nim (∗m.val)).moves p := by
  ext g
  rw [mem_optionSet, List.mem_map]
  conv_rhs => rw [show g ∈ (IGame.nim (∗m.val)).moves p ↔
      ∃ h ∈ (IGame.nim (∗m.val)).moves p, h = g by simp, IGame.exists_moves_nim_natCast]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.val, (mem_nimArenaMoves m q).mp hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq.trans m.isLt⟩, (mem_nimArenaMoves m _).mpr hq, rfl⟩

/-- A finite ranked arena for the subgroup of nimbers below `2 ^ k`. -/
noncomputable def nimArena (k : ℕ) : Arena (Fin (2 ^ k)) where
  moves m _ := nimArenaMoves m
  rank := Fin.val
  decreases m _ q := (mem_nimArenaMoves m q).mp
  value m := nimValue m.val
  equation m := by
    have h := gameFromOptions_map_mk
      ((nimArenaMoves m).map (fun q ↦ IGame.nim (∗q.val)))
      ((nimArenaMoves m).map (fun q ↦ IGame.nim (∗q.val)))
    have hr : !{optionSet ((nimArenaMoves m).map (fun q ↦ IGame.nim (∗q.val))) |
          optionSet ((nimArenaMoves m).map (fun q ↦ IGame.nim (∗q.val)))} = IGame.nim (∗m.val) := by
      apply IGame.ext
      intro p
      cases p with
      | left => rw [IGame.moves_left_ofSets]; exact nimArenaMoves_eq_options m .left
      | right => rw [IGame.moves_right_ofSets]; exact nimArenaMoves_eq_options m .right
    rw [hr] at h
    simpa only [List.map_map, Function.comp_def, nimValue] using h.symm

/-- The positive stock with Left option zero and Right option the chosen nimber. -/
noncomputable def nimberIncrement (m : ℕ) : Cut := ⟨[0], [nimValue m]⟩

/-- The negated stock has the exchanged options because finite nimbers are self-inverse. -/
noncomputable def negativeNimberIncrement (m : ℕ) : Cut := ⟨[nimValue m], [0]⟩

@[simp] theorem negativeNimberIncrement_value (m : ℕ) :
    (negativeNimberIncrement m).value = -(nimberIncrement m).value := by
  simp [negativeNimberIncrement, nimberIncrement, Cut.value, neg_gameFromOptions]

theorem nimberIncrement_positive {m : ℕ} (hm : m ≠ 0) : 0 < (nimberIncrement m).value := by
  have nonzero : ¬ nimValue m ≤ 0 := by
    intro h
    rw [nimValue, ← Game.mk_zero, Game.mk_le_mk, IGame.Impartial.le_iff_equiv,
      ← IGame.nim_zero, IGame.nim_equiv_iff] at h
    exact hm (by simpa using h)
  have leftWins := (Cut.wins_iff (nimberIncrement m) .left .left).mpr
    ⟨0, by simp [nimberIncrement, Cut.options], le_rfl⟩
  have rightWins := (Cut.wins_iff (nimberIncrement m) .left .right).mpr (by
    intro q h
    have hq : q = nimValue m := by simpa [nimberIncrement, Cut.options] using h
    exact hq.symm ▸ nonzero)
  exact lt_iff_le_not_ge.mpr ⟨rightWins, leftWins⟩

@[simp] theorem nimberIncrement_one : (nimberIncrement 1).value = up := by
  rw [up_eq_gameFromOptions, nimberIncrement, Cut.value, nimValue_one]

/-- Add the stock's Right-option nimber in the torsion state. -/
def positiveNimberJumps {m k : ℕ} (hm : m < 2 ^ k) :
    Jumps (nimberIncrement m) (nimArena k) where
  next p γ := [p.cases γ ⟨γ.val ^^^ m, Nat.xor_lt_two_pow γ.isLt hm⟩]
  specification := by
    intro p γ g
    cases p <;> simp [nimberIncrement, nimArena, Cut.options, nimValue_xor]

/-- Add the negated stock's Left-option nimber in the torsion state. -/
def negativeNimberJumps {m k : ℕ} (hm : m < 2 ^ k) :
    Jumps (negativeNimberIncrement m) (nimArena k) where
  next p γ := [p.cases ⟨γ.val ^^^ m, Nat.xor_lt_two_pow γ.isLt hm⟩ γ]
  specification := by
    intro p γ g
    cases p <;> simp [negativeNimberIncrement, nimArena, Cut.options, nimValue_xor]

/-- Prepare translated-cut rows for any increment of the form `{0 | *m}`. -/
noncomputable def nimberTranslationRows {F H : Type*} (followers : Arena F)
    (exits : Arena H) (Q : Cut)
    {m k : ℕ} (hm : m < 2 ^ k) (indices : F → Player → List H)
    (equation : ∀ f p, (indices f p).map exits.value =
      (Q.options p).map (fun q ↦ q + followers.value f)) :
    TranslationRows F H (Fin (2 ^ k)) where
  followers := followers
  exitFollowers := exits
  torsion := nimArena k
  cut := Q
  increment := nimberIncrement m
  negative := negativeNimberIncrement m
  negative_value := negativeNimberIncrement_value m
  positiveJumps := positiveNimberJumps hm
  negativeJumps := negativeNimberJumps hm
  exitIndices := indices
  exit_equation := equation

end Xxoxxo.Robust

end
