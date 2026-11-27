/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Rows
import Xxoxxo.Board.Symmetry
import Mathlib.Tactic.Abel

/-!
# Clipping touched stock when all cut exits are positive

Once the used stock makes every cut exit positive, Left wins from either starting
turn. Before that point, stocks at least as large as the cutoff offer exactly the
same kinds of moves. The comparison therefore depends only on the clipped stock.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

universe u v
variable {N : Type u} {Γ : Type v}

private theorem nsmul_monotone (D : Game.{0}) (hD : 0 ≤ D) {a b : ℕ} (h : a ≤ b) :
    a • D ≤ b • D := by
  have hnonneg (m : ℕ) : 0 ≤ m • D := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul]
      simpa only [zero_add] using add_le_add ih hD
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_nsmul]
  simpa only [add_zero] using add_le_add (le_refl (a • D)) (hnonneg c)

private theorem mem_append_options (Q : Cut) {p : Player} {q : Game.{0}}
    (hq : q ∈ Q.options p) : q ∈ Q.left ++ Q.right := by
  cases p with
  | left => exact List.mem_append_left _ hq
  | right => exact List.mem_append_right _ hq

private theorem nsmul_of_neg (j : ℕ) (D : Game.{0}) : j • (-D) = -(j • D) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    abel

private def clippedCut (Q K : Cut) (D : Game.{0}) (A : Arena N) (f : N)
    (T : Arena Γ) (γ : Γ) (h j : ℕ) : Cut :=
  rowCut (Q.translate ((j + h) • D)) K A f T γ j

private theorem clipped_value (Q K : Cut) (D : Game.{0}) (A : Arena N) (f : N)
    (T : Arena Γ) (γ : Γ) (h j : ℕ) (hK : K.value = -D) :
    (clippedCut Q K D A f T γ h j).value =
      (Q.translate ((j + h) • D)).value + A.value f + T.value γ - j • D := by
  rw [clippedCut, rowCut_value, hK, nsmul_of_neg, sub_eq_add_neg]

private theorem clipped_options (Q K : Cut) (D : Game.{0}) (A : Arena N) (f : N)
    (T : Arena Γ) (γ : Γ) (J : Jumps K T) (h j : ℕ) (hK : K.value = -D)
    (p : Player) (g : Game.{0}) :
    g ∈ (clippedCut Q K D A f T γ h j).options p ↔
      (∃ q ∈ Q.options p, g = q + A.value f + h • D + T.value γ) ∨
      (∃ f' ∈ A.moves f p, g = (clippedCut Q K D A f' T γ h j).value) ∨
      (∃ γ' ∈ T.moves γ p, g = (clippedCut Q K D A f T γ' h j).value) ∨
      (0 < j ∧ ∃ γ' ∈ J.next p γ,
        g = (clippedCut Q K D A f T γ' (h + 1) (j - 1)).value) := by
  have hexit (q : Game.{0}) : (q + (j + h) • D) + A.value f + T.value γ + j • K.value =
      q + A.value f + h • D + T.value γ := by
    rw [hK, add_nsmul, nsmul_of_neg]
    abel
  rw [clippedCut, rowCut_options_withJumps (J := J)]
  simp only [Cut.options_translate, List.mem_map]
  constructor
  · rintro (⟨_, ⟨q, hq, rfl⟩, he⟩ | ⟨f', hf', he⟩ | ⟨γ', hγ', he⟩ | ⟨hj, γ', hγ', he⟩)
    · exact Or.inl ⟨q, hq, he.trans (hexit q)⟩
    · exact Or.inr (Or.inl ⟨f', hf', he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨γ', hγ', he⟩))
    · have hs : j - 1 + (h + 1) = j + h := by omega
      exact Or.inr (Or.inr (Or.inr ⟨hj, γ', hγ', by simpa only [clippedCut, hs] using he⟩))
  · rintro (⟨q, hq, he⟩ | ⟨f', hf', he⟩ | ⟨γ', hγ', he⟩ | ⟨hj, γ', hγ', he⟩)
    · exact Or.inl ⟨_, ⟨q, hq, rfl⟩, he.trans (hexit q).symm⟩
    · exact Or.inr (Or.inl ⟨f', hf', he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨γ', hγ', he⟩))
    · have hs : j - 1 + (h + 1) = j + h := by omega
      exact Or.inr (Or.inr (Or.inr ⟨hj, γ', hγ', by simpa only [clippedCut, hs] using he⟩))

private def PositiveExits (Q : Cut) (D : Game.{0}) (A : Arena N) (main : N)
    (T : Arena Γ) (b : ℕ) : Prop :=
  ∀ f, ArenaReachable A main f → ∀ q ∈ Q.left ++ Q.right, ∀ γ,
    0 < q + A.value f + b • D + T.value γ

private theorem positive_after_cutoff {Q : Cut} {D : Game.{0}} {A : Arena N} {main : N}
    {T : Arena Γ} {b h : ℕ} (hD : 0 ≤ D) (touch : PositiveExits Q D A main T b)
    (hb : b ≤ h) {f : N} (hf : ArenaReachable A main f) {q : Game.{0}}
    (hq : q ∈ Q.left ++ Q.right) (γ : Γ) : 0 < q + A.value f + h • D + T.value γ :=
  (touch f hf q hq γ).trans_le (add_le_add
    (add_le_add le_rfl (nsmul_monotone D hD hb)) le_rfl)

private theorem left_first_after_cutoff {Q K : Cut} {D : Game.{0}} {A : Arena N} {main : N}
    {T : Arena Γ} (J : Jumps K T) (hK : K.value = -D) (hD : 0 ≤ D)
    (hQ : Q.left ≠ []) {b h : ℕ} (touch : PositiveExits Q D A main T b) (hb : b ≤ h)
    {f : N} (hf : ArenaReachable A main f) (γ : Γ) (j : ℕ) :
    Wins .left .left (clippedCut Q K D A f T γ h j).value := by
  rw [Cut.wins_iff]
  simp only [Player.neg_left]
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil Q.left hQ
  refine ⟨q + A.value f + h • D + T.value γ, ?_, ?_⟩
  · exact (clipped_options Q K D A f T γ J h j hK .left _).mpr (Or.inl ⟨q, hq, rfl⟩)
  · exact (positive_after_cutoff hD touch hb hf (mem_append_options Q (p := .left) hq) γ).le

private theorem left_after_cutoff {Q K : Cut} {D : Game.{0}} {A : Arena N} {main : N}
    {T : Arena Γ} (J : Jumps K T) (hK : K.value = -D) (hD : 0 ≤ D)
    (hQ : Q.left ≠ []) {b h : ℕ} (touch : PositiveExits Q D A main T b) (hb : b ≤ h)
    {f : N} (hf : ArenaReachable A main f) (γ : Γ) (j : ℕ) (turn : Player) :
    Wins .left turn (clippedCut Q K D A f T γ h j).value := by
  cases turn with
  | left => exact left_first_after_cutoff J hK hD hQ touch hb hf γ j
  | right =>
    rw [Cut.wins_iff]
    simp only [Player.right_ne_left, ite_false, Player.neg_right]
    intro g hg
    rcases (clipped_options Q K D A f T γ J h j hK .right g).mp hg with
      ⟨q, hq, rfl⟩ | ⟨f', hf', rfl⟩ | ⟨γ', _, rfl⟩ | ⟨_, γ', _, rfl⟩
    · exact (positive_after_cutoff hD touch hb hf (mem_append_options Q (p := .right) hq) γ).not_ge
    · exact left_first_after_cutoff J hK hD hQ touch hb (hf.move hf') γ j
    · exact left_first_after_cutoff J hK hD hQ touch hb hf γ' j
    · exact left_first_after_cutoff J hK hD hQ touch (by omega) hf γ' (j - 1)

private theorem flags_clip {Q K : Cut} {D : Game.{0}} {A : Arena N} {main : N}
    {T : Arena Γ} (J : Jumps K T) (hK : K.value = -D) (hD : 0 ≤ D) (hQ : Q.left ≠ [])
    {b : ℕ} (touch : PositiveExits Q D A main T b) (h j j' : ℕ) (f : N)
    (hf : ArenaReachable A main f) (γ : Γ) (turn : Player) (hbj : b ≤ h + j)
    (hbj' : b ≤ h + j') :
    Wins .left turn (clippedCut Q K D A f T γ h j).value ↔
      Wins .left turn (clippedCut Q K D A f T γ h j').value := by
  by_cases hb : b ≤ h
  · exact iff_of_true (left_after_cutoff J hK hD hQ touch hb hf γ j turn)
      (left_after_cutoff J hK hD hQ touch hb hf γ j' turn)
  have forward (i i' : ℕ) (hi : b ≤ h + i) (hi' : b ≤ h + i') (g : Game.{0})
      (hg : g ∈ (clippedCut Q K D A f T γ h i).options turn) :
      ∃ g' ∈ (clippedCut Q K D A f T γ h i').options turn,
        Wins .left (-turn) g ↔ Wins .left (-turn) g' := by
    rcases (clipped_options Q K D A f T γ J h i hK turn g).mp hg with
      ⟨q, hq, rfl⟩ | ⟨f', hf', rfl⟩ | ⟨γ', hγ', rfl⟩ | ⟨_, γ', hγ', rfl⟩
    · exact ⟨_, (clipped_options Q K D A f T γ J h i' hK turn _).mpr
        (Or.inl ⟨q, hq, rfl⟩), Iff.rfl⟩
    · have rank_lt := A.decreases f turn f' hf'
      exact ⟨_, (clipped_options Q K D A f T γ J h i' hK turn _).mpr
          (Or.inr (Or.inl ⟨f', hf', rfl⟩)),
        flags_clip J hK hD hQ touch h i i' f' (hf.move hf') γ (-turn) hi hi'⟩
    · have rank_lt := T.decreases γ turn γ' hγ'
      exact ⟨_, (clipped_options Q K D A f T γ J h i' hK turn _).mpr
          (Or.inr (Or.inr (Or.inl ⟨γ', hγ', rfl⟩))),
        flags_clip J hK hD hQ touch h i i' f hf γ' (-turn) hi hi'⟩
    · exact ⟨_, (clipped_options Q K D A f T γ J h i' hK turn _).mpr
          (Or.inr (Or.inr (Or.inr ⟨by omega, γ', hγ', rfl⟩))),
        flags_clip J hK hD hQ touch (h + 1) (i - 1) (i' - 1) f hf γ' (-turn)
          (by omega) (by omega)⟩
  exact wins_congr_options _ _ .left turn (forward j j' hbj hbj') (forward j' j hbj' hbj)
termination_by (b - h, A.rank f, T.rank γ)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | apply Prod.Lex.right; apply Prod.Lex.left; assumption
    | apply Prod.Lex.right; apply Prod.Lex.right; assumption

/-- Once all translated exits are positive, any two stocks above the cutoff give the same
comparison in both starting conventions. The arena node presents the negative anchor. -/
theorem translated_wins_iff_of_positive_exits {Q K : Cut} {D : Game.{0}}
    {A : Arena N} {main : N} {T : Arena Γ} (J : Jumps K T) (hK : K.value = -D)
    (nonnegative : 0 ≤ D) (left_options : Q.left ≠ []) (zero : Γ) (hzero : T.value zero = 0)
    {b : ℕ} (touch : ∀ f, ArenaReachable A main f → ∀ q ∈ Q.left ++ Q.right, ∀ γ,
      0 < q + A.value f + b • D + T.value γ)
    {n n' : ℕ} (hn : b ≤ n) (hn' : b ≤ n') (turn : Player) :
    Wins .left turn ((Q.translate (n • D)).value + A.value main - n • D) ↔
      Wins .left turn ((Q.translate (n' • D)).value + A.value main - n' • D) := by
  have h := flags_clip J hK nonnegative left_options touch 0 n n' main
    (ArenaReachable.refl A main) zero turn (by simpa using hn) (by simpa using hn')
  simpa only [clipped_value Q K D A main T zero 0 n hK,
    clipped_value Q K D A main T zero 0 n' hK, Nat.add_zero, hzero, add_zero] using h

private def parityArena : Arena Bool where
  moves := fun e _ ↦ if e then [false] else []
  rank := Bool.toNat
  value := fun e ↦ if e then star else 0
  decreases := by intro e p q h; cases e <;> simp_all
  equation := by
    intro e
    cases e
    · exact zero_eq_gameFromOptions
    · exact star_eq_gameFromOptions

private def negUpCut : Cut := ⟨[star], [0]⟩

private theorem negUpCut_value : negUpCut.value = -up := by
  have hs : -star = star := by rw [star, ← Game.mk_neg, IGame.neg_star]
  rw [up_eq_gameFromOptions, neg_gameFromOptions]
  simp [negUpCut, Cut.value, hs]

private def negUpJumps : Jumps negUpCut parityArena where
  next := fun p e ↦ [p.cases (!e) e]
  specification := by
    intro p e g
    have hs : star + star = 0 := IGame.Impartial.mk_add_self IGame.star
    cases p <;> cases e <;> simp [negUpCut, Cut.options, parityArena, hs]

/-- Positive exits at touch count `b` extend the checks at `0, …, b` to every translated cut.
The chosen arena node `main` represents the negative of the anchor. -/
theorem translated_up_eq_of_positive_exits (arena : Arena N) (main : N) (Q : Cut) (b : ℕ)
    (left_options : Q.left ≠ [])
    (touch : ∀ F, ArenaReachable arena main F → ∀ q ∈ Q.left ++ Q.right,
      0 < q + arena.value F + b • up ∧ 0 < q + arena.value F + b • up + star)
    (checked : ∀ n ≤ b, (Q.translate (n • up)).value = -arena.value main + n • up)
    (n : ℕ) : (Q.translate (n • up)).value = -arena.value main + n • up := by
  by_cases hn : n ≤ b
  · exact checked n hn
  have hpos : PositiveExits Q up arena main parityArena b := by
    intro f hf q hq e
    cases e
    · simpa [parityArena] using (touch f hf q hq).1
    · simpa [parityArena] using (touch f hf q hq).2
  have hflag (turn : Player) := flags_clip negUpJumps negUpCut_value
    ((Game.mk_lt_mk.mpr IGame.up_pos).le) left_options hpos 0 n b main
    (ArenaReachable.refl arena main) false turn (by omega) (by omega)
  have hvalue (j : ℕ) : (clippedCut Q negUpCut up arena main parityArena false 0 j).value =
      (Q.translate (j • up)).value - (-arena.value main + j • up) := by
    rw [clipped_value Q negUpCut up arena main parityArena false 0 j negUpCut_value]
    simp only [parityArena, Bool.false_eq_true, ite_false, add_zero]
    abel
  have hzero : (clippedCut Q negUpCut up arena main parityArena false 0 b).value = 0 := by
    rw [hvalue, checked b le_rfl, sub_self]
  have hle : (clippedCut Q negUpCut up arena main parityArena false 0 n).value ≤ 0 := by
    by_contra hbad
    have hW : Wins .left .left (clippedCut Q negUpCut up arena main parityArena false 0 n).value :=
      hbad
    have hc := (hflag .left).mp hW
    rw [hzero] at hc
    exact hc le_rfl
  have hge : 0 ≤ (clippedCut Q negUpCut up arena main parityArena false 0 n).value := by
    apply (hflag .right).mpr
    rw [hzero]
    exact le_rfl
  have he := le_antisymm hle hge
  rw [hvalue] at he
  exact sub_eq_zero.mp he

end Xxoxxo.Robust

end
