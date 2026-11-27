/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game

/-!
# Proof rules for the finite game certificates

The certificate describes games by ordered option lists and reuses already proved comparisons
and sums. These lemmas are the rules used to build the resulting proof terms.
-/

@[expose] public section

namespace Xxoxxo.Certificate

def GameLE (a b : Game.{0}) : Prop := a ≤ b

def NoGameLE (a b : Game.{0}) : Prop := ¬ a ≤ b

noncomputable def gameAdd (a b : Game.{0}) : Game.{0} := a + b

noncomputable def zeroNode : Game.{0} := gameFromOptions [] []
noncomputable def starNode : Game.{0} := gameFromOptions [zeroNode] [zeroNode]
noncomputable def upNode : Game.{0} := gameFromOptions [zeroNode] [starNode]

theorem zeroNode_eq : zeroNode = 0 := zero_eq_gameFromOptions.symm

theorem starNode_eq : starNode = star := by
  rw [starNode, zeroNode_eq, star_eq_gameFromOptions]

theorem upNode_eq : upNode = up := by
  rw [upNode, zeroNode_eq, starNode_eq, up_eq_gameFromOptions]

theorem reflexive (a : Game.{0}) : GameLE a a := le_rfl

theorem equal_of_mutual (a b : Game.{0}) (hab : GameLE a b) (hba : GameLE b a) : a = b :=
  le_antisymm hab hba

def AgainstLeft (g l : Game.{0}) : Prop := NoGameLE g l
def AgainstRight (g r : Game.{0}) : Prop := NoGameLE r g

inductive Every (p : Game.{0} → Prop) : List Game.{0} → Prop
  | nil : Every p []
  | cons {x xs} : p x → Every p xs → Every p (x :: xs)

theorem Every.of_mem {p : Game.{0} → Prop} {xs : List Game.{0}} (h : Every p xs) :
    ∀ x ∈ xs, p x := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact ih y hy

theorem compare_yes (L R L' R' : List Game.{0})
    (hl : Every (AgainstLeft (gameFromOptions L' R')) L)
    (hr : Every (AgainstRight (gameFromOptions L R)) R') :
    GameLE (gameFromOptions L R) (gameFromOptions L' R') :=
  gameFromOptions_le_iff.mpr ⟨hl.of_mem, hr.of_mem⟩

theorem compare_no_left (L R L' R' : List Game.{0}) (i : Nat) (x : Game.{0})
    (hi : L[i]? = some x) (h : GameLE (gameFromOptions L' R') x) :
    NoGameLE (gameFromOptions L R) (gameFromOptions L' R') :=
  fun hle ↦ (gameFromOptions_le_iff.mp hle).1 x (List.mem_of_getElem? hi) h

theorem compare_no_right (L R L' R' : List Game.{0}) (i : Nat) (x : Game.{0})
    (hi : R'[i]? = some x) (h : GameLE x (gameFromOptions L R)) :
    NoGameLE (gameFromOptions L R) (gameFromOptions L' R') :=
  fun hle ↦ (gameFromOptions_le_iff.mp hle).2 x (List.mem_of_getElem? hi) h

theorem add_zeroNode (x : Game.{0}) : gameAdd zeroNode x = x := by
  simp [gameAdd, zeroNode_eq]

theorem add_flip (a b c : Game.{0}) (h : gameAdd a b = c) : gameAdd b a = c := by
  simpa only [gameAdd, add_comm b a] using h

theorem game_list_cons (a b : Game.{0}) (l r : List Game.{0})
    (ha : a = b) (ht : l = r) : a :: l = b :: r := by
  rw [ha, ht]

theorem add_certificate (L R L' R' l r : List Game.{0}) (a : Game.{0})
    (hl : (L.map (· + gameFromOptions L' R') ++ L'.map (gameFromOptions L R + ·)) = l)
    (hr : (R.map (· + gameFromOptions L' R') ++ R'.map (gameFromOptions L R + ·)) = r)
    (h : gameFromOptions l r = a) :
    gameAdd (gameFromOptions L R) (gameFromOptions L' R') = a := by
  rw [gameAdd, gameFromOptions_add, hl, hr, h]

noncomputable def multiples (n : Nat) : Game.{0} := n • up

theorem multiple_zero : multiples 0 = zeroNode := by simp [multiples, zeroNode_eq]

theorem multiple_succ (n : Nat) (a b : Game.{0}) (ha : multiples n = a)
    (h : gameAdd a upNode = b) : multiples (n + 1) = b := by
  rw [multiples, succ_nsmul, ← multiples, ha, ← upNode_eq]
  exact h

end Xxoxxo.Certificate
