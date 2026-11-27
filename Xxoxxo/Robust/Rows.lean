/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Stock
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

/-!
# Option equations for stock rows

A row state consists of a presented cut, one ordinary follower, one torsion
representative, and a number of identical untouched stocks. The option theorem
distinguishes a cut exit from a move in one of these three components.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

universe u v

/-- A follower can be reached by finitely many moves, including no move. -/
def ArenaReachable {N : Type u} (A : Arena N) (main f : N) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ p, b ∈ A.moves a p) main f

theorem ArenaReachable.refl {N : Type u} (A : Arena N) (f : N) : ArenaReachable A f f :=
  Relation.ReflTransGen.refl

theorem ArenaReachable.move {N : Type u} {A : Arena N} {main f f' : N} {p : Player}
    (h : ArenaReachable A main f) (hm : f' ∈ A.moves f p) : ArenaReachable A main f' :=
  h.tail ⟨p, hm⟩

/-- The cut presented by a node of an arena. -/
def arenaCut {N : Type u} (A : Arena N) (f : N) : Cut :=
  ⟨(A.moves f .left).map A.value, (A.moves f .right).map A.value⟩

@[simp] theorem arenaCut_value {N : Type u} (A : Arena N) (f : N) :
    (arenaCut A f).value = A.value f := (A.equation f).symm

@[simp] theorem arenaCut_options {N : Type u} (A : Arena N) (f : N) (p : Player) :
    (arenaCut A f).options p = (A.moves f p).map A.value := by cases p <;> rfl

variable {F : Type u} {Γ : Type v}

/-- A cut plus its ordinary follower and torsion representative, and `j` untouched copies. -/
def rowCut (Q K : Cut) (A : Arena F) (f : F) (T : Arena Γ) (γ : Γ) (j : ℕ) : Cut :=
  Q.withComponents (arenaCut A f :: arenaCut T γ :: List.replicate j K)

theorem rowCut_value (Q K : Cut) (A : Arena F) (f : F) (T : Arena Γ) (γ : Γ) (j : ℕ) :
    (rowCut Q K A f T γ j).value = Q.value + A.value f + T.value γ + j • K.value := by
  simp [rowCut, add_assoc]

private theorem nsmul_sub_one (K : Cut) {j : ℕ} (hj : 0 < j) :
    j • K.value - K.value = (j - 1) • K.value := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [succ_nsmul]

/-- The actual option values are precisely the exits and the three kinds of ordinary moves. -/
theorem rowCut_options (Q K : Cut) (A : Arena F) (f : F) (T : Arena Γ) (γ : Γ)
    (j : ℕ) (p : Player) (g : Game.{0}) :
    g ∈ (rowCut Q K A f T γ j).options p ↔
      (∃ q ∈ Q.options p, g = q + A.value f + T.value γ + j • K.value) ∨
      (∃ f' ∈ A.moves f p, g = (rowCut Q K A f' T γ j).value) ∨
      (∃ γ' ∈ T.moves γ p, g = (rowCut Q K A f T γ' j).value) ∨
      (0 < j ∧ ∃ a ∈ K.options p, g = (rowCut Q K A f T γ (j - 1)).value + a) := by
  rw [rowCut, Cut.mem_options_withComponents]
  simp only [Cut.total_cons, arenaCut_value, Cut.total_replicate, List.mem_cons]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨C, (rfl | rfl | hC), a, ha, rfl⟩)
    · exact Or.inl ⟨q, hq, by abel⟩
    · rw [arenaCut_options, List.mem_map] at ha
      obtain ⟨f', hf', rfl⟩ := ha
      exact Or.inr <| Or.inl ⟨f', hf', by rw [rowCut_value, arenaCut_value]; abel⟩
    · rw [arenaCut_options, List.mem_map] at ha
      obtain ⟨γ', hγ', rfl⟩ := ha
      exact Or.inr <| Or.inr <| Or.inl ⟨γ', hγ', by rw [rowCut_value, arenaCut_value]; abel⟩
    · have he := List.eq_of_mem_replicate hC
      have hj : 0 < j := by cases j <;> simp_all
      subst C
      refine Or.inr <| Or.inr <| Or.inr ⟨hj, a, ha, ?_⟩
      rw [rowCut_value, ← nsmul_sub_one K hj]
      abel
  · rintro (⟨q, hq, rfl⟩ | ⟨f', hf', rfl⟩ | ⟨γ', hγ', rfl⟩ | ⟨hj, a, ha, rfl⟩)
    · exact Or.inl ⟨q, hq, by abel⟩
    · refine Or.inr ⟨arenaCut A f, Or.inl rfl, A.value f', ?_, ?_⟩
      · rw [arenaCut_options]
        exact List.mem_map_of_mem hf'
      · rw [rowCut_value, arenaCut_value]
        abel
    · refine Or.inr ⟨arenaCut T γ, Or.inr (Or.inl rfl), T.value γ', ?_, ?_⟩
      · rw [arenaCut_options]
        exact List.mem_map_of_mem hγ'
      · rw [rowCut_value, arenaCut_value]
        abel
    · refine Or.inr ⟨K, Or.inr (Or.inr (List.mem_replicate.mpr ⟨Nat.ne_of_gt hj, rfl⟩)), a, ha, ?_⟩
      rw [rowCut_value, ← nsmul_sub_one K hj]
      abel

/-- Replace a move in a stock by its update of the torsion coordinate. -/
structure Jumps (K : Cut) (T : Arena Γ) where
  next : Player → Γ → List Γ
  specification : ∀ p γ g,
    g ∈ (next p γ).map T.value ↔ ∃ a ∈ K.options p, g = T.value γ + a

theorem rowCut_options_withJumps (Q K : Cut) (A : Arena F) (f : F) (T : Arena Γ) (γ : Γ)
    (J : Jumps K T) (j : ℕ) (p : Player) (g : Game.{0}) :
    g ∈ (rowCut Q K A f T γ j).options p ↔
      (∃ q ∈ Q.options p, g = q + A.value f + T.value γ + j • K.value) ∨
      (∃ f' ∈ A.moves f p, g = (rowCut Q K A f' T γ j).value) ∨
      (∃ γ' ∈ T.moves γ p, g = (rowCut Q K A f T γ' j).value) ∨
      (0 < j ∧ ∃ γ' ∈ J.next p γ, g = (rowCut Q K A f T γ' (j - 1)).value) := by
  rw [rowCut_options]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right ?_)))
  intro _
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h := (J.specification p γ (T.value γ + a)).mpr ⟨a, ha, rfl⟩
    obtain ⟨γ', hγ', he⟩ := List.mem_map.mp h
    exact ⟨γ', hγ', by rw [rowCut_value, rowCut_value, he]; abel⟩
  · rintro ⟨γ', hγ', rfl⟩
    have h := (J.specification p γ (T.value γ')).mp (List.mem_map_of_mem hγ')
    obtain ⟨a, ha, he⟩ := h
    exact ⟨a, ha, by rw [rowCut_value, rowCut_value, he]; abel⟩

/-- Matching options with the same outcomes in each direction preserves the starting flag. -/
theorem wins_congr_options (Q Q' : Cut) (winner turn : Player)
    (forward : ∀ g ∈ Q.options turn, ∃ g' ∈ Q'.options turn,
      Wins winner (-turn) g ↔ Wins winner (-turn) g')
    (backward : ∀ g ∈ Q'.options turn, ∃ g' ∈ Q.options turn,
      Wins winner (-turn) g ↔ Wins winner (-turn) g') :
    Wins winner turn Q.value ↔ Wins winner turn Q'.value := by
  rw [Cut.wins_iff, Cut.wins_iff]
  by_cases ht : turn = winner
  · subst turn
    simp only [eq_self, ite_true]
    constructor
    · rintro ⟨g, hg, hwin⟩
      obtain ⟨g', hg', he⟩ := forward g hg
      exact ⟨g', hg', he.mp hwin⟩
    · rintro ⟨g, hg, hwin⟩
      obtain ⟨g', hg', he⟩ := backward g hg
      exact ⟨g', hg', he.mp hwin⟩
  · simp only [ht, ite_false]
    constructor
    · intro h g hg
      obtain ⟨g', hg', he⟩ := backward g hg
      exact he.mpr (h g' hg')
    · intro h g hg
      obtain ⟨g', hg', he⟩ := forward g hg
      exact he.mpr (h g' hg')

end Xxoxxo.Robust

end
