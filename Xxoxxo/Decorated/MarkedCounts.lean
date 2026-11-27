/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.MarkedLayout
public import Xxoxxo.Affine.Background

/-! # Marked layouts as ordinary decorated words and conservation of retained counts -/

public section

namespace Xxoxxo.Decorated.Marked

open Affine

variable {k : ℕ} {L : Layout k}

private theorem erase_original_append (a b : List (Tag L)) :
    erase (original L (a ++ b)) = erase (original L a) ++ erase (original L b) := by
  simp [erase, original]

private theorem erase_fixed (i : Fin (k + 1)) :
    erase (original L (fixedTags L i)) = L.fixed i := by
  unfold erase original fixedTags
  rw [List.map_map]
  simpa only [List.map_ofFn, Function.comp_def, originalColor, Fin.getElem_fin] using
    (List.ofFn_getElem (xs := L.fixed i))

private theorem erase_repeat (i : Fin k) (t : ℕ) :
    erase (original L (periodTags L i 0 ((L.background i).length * t))) =
      repeatWord (L.background i) t := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < (L.background i).length * t
  · rw [repeatWord_getElem? h]
    simp only [erase, original, periodTags, Function.comp_def, List.map_ofFn,
      List.getElem?_ofFn, dite_eq_left h, Nat.zero_add]
    unfold originalColor periodTag backgroundLetter
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (L.positive i))]
    rfl
  · have hh : (repeatWord (L.background i) t).length ≤ j := by simp; omega
    rw [List.getElem?_eq_none hh]
    simp [erase, original, periodTags, List.map_ofFn, h]

/-- At whole repetition lengths, forgetting the tags gives the interleaving of the
actual fixed words and the requested numbers of periodic blocks. -/
theorem erase_layout_repetitions (L : Layout k) (t : Fin k → ℕ) :
    erase (original L (layoutTags L (fun i => (L.background i).length * t i))) =
      (List.ofFn fun i : Fin k =>
        L.fixed i.castSucc ++ repeatWord (L.background i) (t i)).flatten ++
      L.fixed (Fin.last k) := by
  have flatten (ys : List (List (Tag L))) :
      erase (original L ys.flatten) = (ys.map (erase ∘ original L)).flatten := by
    induction ys with
    | nil => rfl
    | cons a ys ih => simp [erase_original_append, ih]
  unfold layoutTags
  rw [erase_original_append, erase_fixed, flatten, List.map_ofFn]
  congr 3
  funext i
  simp [Function.comp_def, erase_original_append, erase_fixed, erase_repeat]

private theorem blockCounts_append (i : Fin k) (a b : Segment L) :
    blockCounts (a ++ b) i = blockCounts a i + blockCounts b i := by
  simp [blockCounts, blockPhases]

private theorem blockCounts_singleton (i : Fin k) (c : Cell L) :
    blockCounts [c] i = if (phaseFor i c.1).isSome then 1 else 0 := by
  unfold blockCounts blockPhases
  simp only [List.map_cons, List.map_nil]
  cases he : phaseFor i c.1 <;> simp [he]

/-- A capture distributes each block's surviving cells over its two fragments.
The only possible loss at a given coordinate is its source cell. -/
theorem Capture.blockCounts_split {w : Segment L} {pair : Segment L × Segment L} {p : Stone}
    (h : Capture p w pair) (i : Fin k) :
    ∃ lost ≤ 1, blockCounts pair.1 i + blockCounts pair.2 i + lost = blockCounts w i := by
  cases h with
  | right a b s t hs ht =>
    let lost := if (phaseFor i s.1).isSome then 1 else 0
    refine ⟨lost, by dsimp [lost]; split <;> omega, ?_⟩
    change blockCounts a i + blockCounts ([paint p t] ++ b) i + lost =
      blockCounts (a ++ ([s] ++ ([t] ++ b))) i
    simp only [blockCounts_append, blockCounts_singleton, paint]
    dsimp [lost]
    omega
  | left a b s t hs ht =>
    let lost := if (phaseFor i s.1).isSome then 1 else 0
    refine ⟨lost, by dsimp [lost]; split <;> omega, ?_⟩
    change blockCounts (a ++ [paint p t]) i + blockCounts b i + lost =
      blockCounts (a ++ ([t] ++ ([s] ++ b))) i
    simp only [blockCounts_append, blockCounts_singleton, paint]
    dsimp [lost]
    omega

end Xxoxxo.Decorated.Marked

end
