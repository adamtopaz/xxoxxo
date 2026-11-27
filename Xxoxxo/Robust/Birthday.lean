/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.CutPlay
public import CombinatorialGames.Game.Impartial.Grundy
public import CombinatorialGames.Game.Birthday
import Mathlib.Tactic.Abel

/-!
# Positive stock dominates a dicot by birthday

Moving in a stock leaves a nimber. Two copies of a positive stock suffice when
the dicot is terminal. Otherwise Left can move in the dicot after a turn in
another component. The birthday bound allows one additional copy at each level.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open IGame

private theorem left_starts (G : IGame.{0}) : ¬Game.mk G ≤ 0 ↔
    ∃ l ∈ G.moves .left, 0 ≤ Game.mk l := by
  rw [← Game.mk_zero]
  simp only [Game.mk_le_mk, IGame.zero_lf]

private theorem left_second (G : IGame.{0}) : 0 ≤ Game.mk G ↔
    ∀ r ∈ G.moves .right, ¬Game.mk r ≤ 0 := by
  rw [← Game.mk_zero]
  simp only [Game.mk_le_mk, IGame.zero_le]

private theorem stock_nonnegative (D : Game.{0}) (hD : 0 ≤ D) (n : ℕ) : 0 ≤ n • D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    simpa only [zero_add] using add_le_add ih hD

/-- A positive game with nimber options has a Left option of value zero. -/
theorem zero_option_of_positive_nim_moves (D : IGame.{0}) (positive : 0 < Game.mk D)
    (nim_moves : ∀ p x, x ∈ D.moves p → ∃ η : Nimber.{0}, Game.mk x = Game.mk (nim η)) :
    ∃ l ∈ D.moves .left, Game.mk l = 0 := by
  obtain ⟨l, hl, h0⟩ := (left_starts D).mp positive.not_ge
  obtain ⟨η, he⟩ := nim_moves .left l hl
  rw [he, ← Game.mk_zero, Game.mk_le_mk] at h0
  have hnim : Game.mk (nim η) = 0 :=
    Game.mk_eq ((Impartial.le_iff_equiv.mp h0).symm)
  exact ⟨l, hl, he.trans hnim⟩

private theorem nim_value_add (a b : Nimber.{0}) :
    Game.mk (nim a) + Game.mk (nim b) = Game.mk (nim (a + b)) := by
  rw [← Game.mk_add]
  exact Game.mk_eq (nim_add_equiv _ _)

private theorem terminal_left_first (D : IGame.{0}) (positive : 0 < Game.mk D)
    (zero_move : ∃ l ∈ D.moves .left, Game.mk l = 0)
    (n : ℕ) (hn : 0 < n) (η : Nimber.{0}) : ¬Game.mk (n • D + nim η) ≤ 0 := by
  apply (left_starts _).mpr
  by_cases he : η = 0
  · subst η
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨l, hl, hl0⟩ := zero_move
    have hm : j • D + l ∈ ((j + 1) • D).moves .left := by
      rw [moves_succ_nsmul]
      exact ⟨l, hl, rfl⟩
    refine ⟨(j • D + l) + nim 0, add_right_mem_moves_add hm _, ?_⟩
    simp only [Game.mk_add, Game.mk_nsmul, nim_zero, hl0, add_zero]
    exact stock_nonnegative (Game.mk D) positive.le j
  · have hpos : 0 < η := by simpa only [pos_iff_ne_zero] using he
    refine ⟨n • D + nim 0, add_left_mem_moves_add (mem_moves_nim_of_lt .left hpos) _, ?_⟩
    simp only [Game.mk_nsmul, nim_zero, add_zero]
    exact stock_nonnegative (Game.mk D) positive.le n

private theorem terminal_positive (D : IGame.{0}) (positive : 0 < Game.mk D)
    (nim_moves : ∀ p x, x ∈ D.moves p → ∃ η : Nimber.{0}, Game.mk x = Game.mk (nim η))
    (n : ℕ) (hn : 2 ≤ n) (η : Nimber.{0}) : 0 < Game.mk (n • D + nim η) := by
  have zero_move := zero_option_of_positive_nim_moves D positive nim_moves
  rw [lt_iff_le_not_ge]
  refine ⟨(left_second _).mpr ?_, terminal_left_first D positive zero_move n (by omega) η⟩
  rw [forall_moves_add]
  constructor
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [moves_succ_nsmul, Set.forall_mem_image]
    intro x hx
    obtain ⟨ζ, he⟩ := nim_moves .right x hx
    simp only [Game.mk_add, he, Game.mk_nsmul, add_assoc, nim_value_add]
    simpa only [Game.mk_add, Game.mk_nsmul] using
      terminal_left_first D positive zero_move j (by omega) (ζ + η)
  · rw [moves_nim, Set.forall_mem_image]
    intro ζ _
    exact terminal_left_first D positive zero_move n (by omega) ζ

private theorem lower_birthday {G g : IGame.{0}} {p : Player} {b : ℕ}
    (hb : G.birthday ≤ ((b + 1 : ℕ) : NatOrdinal.{0})) (hg : g ∈ G.moves p) :
    g.birthday ≤ (b : NatOrdinal.{0}) := by
  have hlt := (birthday_lt_of_mem_moves hg).trans_le hb
  obtain ⟨m, hm, he⟩ := (NatOrdinal.exists_lt_natCast (P := fun a ↦ g.birthday = a)).mp
    ⟨g.birthday, hlt, rfl⟩
  have hm' : m ≤ b := by omega
  rw [he]
  exact_mod_cast hm'

private theorem dicot_stock_pos_aux (D : IGame.{0}) (positive : 0 < Game.mk D)
    (nim_moves : ∀ p x, x ∈ D.moves p → ∃ η : Nimber.{0}, Game.mk x = Game.mk (nim η))
    (b n : ℕ) (hn : b + 2 ≤ n) (G : IGame.{0}) (dicot : Dicotic G)
    (birthday : G.birthday ≤ (b : NatOrdinal.{0})) (η : Nimber.{0}) :
    0 < Game.mk (n • D + G + nim η) := by
  induction b generalizing n G η with
  | zero =>
    have hb : G.birthday = 0 := le_antisymm (by simpa using birthday) (by simp)
    obtain rfl := birthday_eq_zero.mp hb
    simpa only [add_zero] using terminal_positive D positive nim_moves n hn η
  | succ b ih =>
    by_cases hG : G = 0
    · subst G
      simpa only [add_zero] using terminal_positive D positive nim_moves n (by omega) η
    obtain ⟨l, hl⟩ := (Dicotic.ne_zero_iff'.mp hG) .left
    have lBirthday := lower_birthday birthday hl
    have lDicot := Dicotic.of_mem_moves hl
    have opening (j : ℕ) (hj : b + 2 ≤ j) (ζ : Nimber.{0}) :
        ¬Game.mk (j • D + G + nim ζ) ≤ 0 := by
      apply (left_starts _).mpr
      exact ⟨j • D + l + nim ζ,
        add_right_mem_moves_add (add_left_mem_moves_add hl _) _,
        (ih j hj l lDicot lBirthday ζ).le⟩
    rw [lt_iff_le_not_ge]
    refine ⟨(left_second _).mpr ?_, opening n (by omega) η⟩
    simp only [forall_moves_add]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [moves_succ_nsmul, Set.forall_mem_image]
      intro x hx
      obtain ⟨ζ, he⟩ := nim_moves .right x hx
      have heq : Game.mk (j • D + x + G + nim η) = Game.mk (j • D + G + nim (ζ + η)) := by
        simp only [Game.mk_add, he, Game.mk_nsmul, ← nim_value_add]
        abel
      rw [heq]
      exact opening j (by omega) (ζ + η)
    · intro r hr
      exact (ih n (by omega) r (Dicotic.of_mem_moves hr) (lower_birthday birthday hr) η).not_ge
    · rw [moves_nim, Set.forall_mem_image]
      intro ζ _
      exact opening n (by omega) ζ

/-- A dicot of birthday at most `b`, with any nimber, is positive after adding `b + 2`
copies of a positive game whose options all have nimber values. -/
theorem dicot_nimber_stock_pos (D G : IGame.{0}) (positive : 0 < Game.mk D)
    (nim_moves : ∀ p x, x ∈ D.moves p → ∃ η : Nimber.{0}, Game.mk x = Game.mk (nim η))
    (dicot : Dicotic G) (b : ℕ) (birthday : G.birthday ≤ (b : NatOrdinal.{0}))
    (η : Nimber.{0}) : 0 < (b + 2) • Game.mk D + Game.mk G + Game.mk (nim η) := by
  simpa only [Game.mk_add, Game.mk_nsmul] using
    dicot_stock_pos_aux D positive nim_moves b (b + 2) le_rfl G dicot birthday η

end Xxoxxo.Robust

end
