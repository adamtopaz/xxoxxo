/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Translating finite game presentations

Translating the options of a cut by a game accounts for moves in the original component.
The witness conditions account for moves in the added component. They are imposed separately
for the two players, so either one alone gives the corresponding inequality.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

/-- A finite presentation of a game, with one list of options for each player. -/
structure Cut where
  left : List Game.{0}
  right : List Game.{0}

namespace Cut

/-- Read either the Left or the Right options. -/
def options (Q : Cut) : Player → List Game.{0} := Player.cases Q.left Q.right

/-- The normal-play value of a cut. -/
def value (Q : Cut) : Game.{0} := gameFromOptions Q.left Q.right

/-- Conway comparison for two finite cuts. -/
theorem le_iff {Q K : Cut} : Q.value ≤ K.value ↔
    (∀ l ∈ Q.left, ¬K.value ≤ l) ∧ (∀ r ∈ K.right, ¬r ≤ Q.value) :=
  gameFromOptions_le_iff

theorem not_ge_left {Q : Cut} {l : Game.{0}} (h : l ∈ Q.left) : ¬Q.value ≤ l :=
  (le_iff.mp (le_refl Q.value)).1 l h

theorem not_le_right {Q : Cut} {r : Game.{0}} (h : r ∈ Q.right) : ¬r ≤ Q.value :=
  (le_iff.mp (le_refl Q.value)).2 r h

/-- Translate each option by the same game. -/
def translate (Q : Cut) (D : Game.{0}) : Cut :=
  ⟨Q.left.map (· + D), Q.right.map (· + D)⟩

/-- The disjunctive sum presentation has moves in either component. -/
def add (Q K : Cut) : Cut :=
  ⟨Q.left.map (· + K.value) ++ K.left.map (Q.value + ·),
    Q.right.map (· + K.value) ++ K.right.map (Q.value + ·)⟩

@[simp] theorem options_left (Q : Cut) : Q.options .left = Q.left := rfl

@[simp] theorem options_right (Q : Cut) : Q.options .right = Q.right := rfl

@[simp] theorem options_translate (Q : Cut) (D : Game.{0}) (p : Player) :
    (Q.translate D).options p = (Q.options p).map (· + D) := by
  cases p <;> rfl

@[simp] theorem options_add (Q K : Cut) (p : Player) :
    (Q.add K).options p =
      (Q.options p).map (· + K.value) ++ (K.options p).map (Q.value + ·) := by
  cases p <;> rfl

@[simp] theorem value_add (Q K : Cut) : (Q.add K).value = Q.value + K.value :=
  (gameFromOptions_add Q.left Q.right K.left K.right).symm

@[simp] theorem translate_zero (Q : Cut) : Q.translate 0 = Q := by
  cases Q
  simp [translate]

theorem translate_add (Q : Cut) (D E : Game.{0}) :
    (Q.translate D).translate E = Q.translate (D + E) := by
  cases Q
  simp [translate, List.map_map, Function.comp_def, add_assoc]

/-- Option equality permits reordering and repeated entries in the presentation. -/
def SameOptions (Q Q' : Cut) : Prop :=
  ∀ p g, g ∈ Q.options p ↔ g ∈ Q'.options p

theorem SameOptions.refl (Q : Cut) : Q.SameOptions Q := fun _ _ ↦ Iff.rfl

theorem SameOptions.trans {Q Q' Q'' : Cut} (h : Q.SameOptions Q') (h' : Q'.SameOptions Q'') :
    Q.SameOptions Q'' := fun p g ↦ (h p g).trans (h' p g)

theorem SameOptions.translate {Q Q' : Cut} (h : Q.SameOptions Q') (D : Game.{0}) :
    (Q.translate D).SameOptions (Q'.translate D) := by
  intro p g
  simp only [options_translate, List.mem_map, h p]

theorem SameOptions.value_eq {Q Q' : Cut} (h : Q.SameOptions Q') : Q.value = Q'.value :=
  gameFromOptions_eq_of_mem_iff (h .left) (h .right)

/-- Every added Left move is dominated by a move in the original component. -/
def LowerWitness (Q K : Cut) : Prop :=
  ∀ a ∈ K.left, ∃ l ∈ Q.left, Q.value + a ≤ l + K.value

/-- Every added Right move is dominated by a move in the original component. -/
def UpperWitness (Q K : Cut) : Prop :=
  ∀ a ∈ K.right, ∃ r ∈ Q.right, r + K.value ≤ Q.value + a

/-- The total value of a list of increment copies. Copies may repeat. -/
def total (ks : List Cut) : Game.{0} := (ks.map value).sum

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (K : Cut) (ks : List Cut) : total (K :: ks) = K.value + total ks := rfl

@[simp] theorem total_replicate (n : ℕ) (K : Cut) : total (List.replicate n K) = n • K.value := by
  simp [total, List.sum_replicate]

/-- The sum presentation starting with a distinguished cut. -/
def withComponents (Q : Cut) : List Cut → Cut
  | [] => Q
  | K :: ks => (withComponents Q ks).add K

@[simp] theorem value_withComponents (Q : Cut) (ks : List Cut) :
    (withComponents Q ks).value = Q.value + total ks := by
  induction ks with
  | nil => simp [withComponents]
  | cons K ks ih =>
    rw [withComponents, value_add, ih, total_cons]
    ac_rfl

private theorem mem_base_options (Q : Cut) (ks : List Cut) (p : Player)
    {g : Game.{0}} (h : g ∈ Q.options p) : g + total ks ∈ (withComponents Q ks).options p := by
  induction ks with
  | nil => simpa [withComponents] using h
  | cons K ks ih =>
    rw [withComponents, options_add, total_cons, add_comm K.value (total ks), ← add_assoc]
    exact List.mem_append_left _ (List.mem_map_of_mem ih)

private theorem left_dominated (Q : Cut) (ks : List Cut)
    (witnesses : ∀ K ∈ ks, Q.LowerWitness K) :
    ∀ g ∈ (withComponents Q ks).left, ∃ l ∈ Q.left, g ≤ l + total ks := by
  induction ks with
  | nil =>
    intro g hg
    exact ⟨g, hg, by simp⟩
  | cons K ks ih =>
    intro g hg
    change g ∈ (withComponents Q ks).left.map (· + K.value) ++
      K.left.map ((withComponents Q ks).value + ·) at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨l, hl, hle⟩ := ih (fun K hK ↦ witnesses K (List.mem_cons_of_mem _ hK)) g' hg'
      refine ⟨l, hl, ?_⟩
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hle K.value
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      obtain ⟨l, hl, hle⟩ := witnesses K (List.mem_cons_self ..) a ha
      refine ⟨l, hl, ?_⟩
      simpa [value_withComponents, add_assoc, add_left_comm, add_comm] using
        add_le_add_right hle (total ks)

private theorem right_dominated (Q : Cut) (ks : List Cut)
    (witnesses : ∀ K ∈ ks, Q.UpperWitness K) :
    ∀ g ∈ (withComponents Q ks).right, ∃ r ∈ Q.right, r + total ks ≤ g := by
  induction ks with
  | nil =>
    intro g hg
    exact ⟨g, hg, by simp⟩
  | cons K ks ih =>
    intro g hg
    change g ∈ (withComponents Q ks).right.map (· + K.value) ++
      K.right.map ((withComponents Q ks).value + ·) at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, hle⟩ := ih (fun K hK ↦ witnesses K (List.mem_cons_of_mem _ hK)) g' hg'
      refine ⟨r, hr, ?_⟩
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hle K.value
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, hle⟩ := witnesses K (List.mem_cons_self ..) a ha
      refine ⟨r, hr, ?_⟩
      simpa [value_withComponents, add_assoc, add_left_comm, add_comm] using
        add_le_add_right hle (total ks)

/-- Left witnesses give a lower bound on the value of the translated cut. -/
theorem value_add_le_translate (Q : Cut) (ks : List Cut)
    (witnesses : ∀ K ∈ ks, Q.LowerWitness K) :
    Q.value + total ks ≤ (Q.translate (total ks)).value := by
  rw [← value_withComponents]
  apply gameFromOptions_le_of_domination
  · intro g hg
    obtain ⟨l, hl, hle⟩ := left_dominated Q ks witnesses g hg
    exact ⟨l + total ks, List.mem_map_of_mem hl, hle⟩
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact ⟨r + total ks, mem_base_options Q ks .right hr, le_rfl⟩

/-- Right witnesses give an upper bound on the value of the translated cut. -/
theorem translate_le_value_add (Q : Cut) (ks : List Cut)
    (witnesses : ∀ K ∈ ks, Q.UpperWitness K) :
    (Q.translate (total ks)).value ≤ Q.value + total ks := by
  rw [← value_withComponents]
  apply gameFromOptions_le_of_domination
  · intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
    exact ⟨l + total ks, mem_base_options Q ks .left hl, le_rfl⟩
  · intro g hg
    obtain ⟨r, hr, hle⟩ := right_dominated Q ks witnesses g hg
    exact ⟨r + total ks, List.mem_map_of_mem hr, hle⟩

/-- Witnesses for both players identify the translated cut with the disjunctive sum. -/
theorem translate_value_eq_add (Q : Cut) (ks : List Cut)
    (lower : ∀ K ∈ ks, Q.LowerWitness K) (upper : ∀ K ∈ ks, Q.UpperWitness K) :
    (Q.translate (total ks)).value = Q.value + total ks :=
  le_antisymm (Q.translate_le_value_add ks upper) (Q.value_add_le_translate ks lower)

/-- Translate by any number of copies of one increment with witnesses for both players. -/
theorem translate_value_eq_nsmul (Q K : Cut) (n : ℕ)
    (lower : Q.LowerWitness K) (upper : Q.UpperWitness K) :
    (Q.translate (n • K.value)).value = Q.value + n • K.value := by
  simpa using Q.translate_value_eq_add (List.replicate n K)
    (fun A hA ↦ (List.eq_of_mem_replicate hA).symm ▸ lower)
    (fun A hA ↦ (List.eq_of_mem_replicate hA).symm ▸ upper)

end Cut
end Xxoxxo.Affine

end
