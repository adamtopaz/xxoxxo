/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.MarkedOptions
public import Xxoxxo.Decorated.MarkedProfile

/-!
# Independent resizing in an interleaved layout

The explicit list of fixed decorations and marked periodic words factors at
any block. Changing its length leaves both surrounding tag lists identical.
Thus the option covariance theorem applies to the actual layout with the
other block lengths and the fixed words held arbitrary.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated.Marked

variable {k : ℕ} (L : Layout k)

private def layoutPieces (n : Fin k → ℕ) : List (List (Tag L)) :=
  List.ofFn fun i : Fin k ↦ fixedTags L i.castSucc ++ periodTags L i 0 (n i)

private def layoutPrefix (n : Fin k → ℕ) (i : Fin k) : List (Tag L) :=
  ((layoutPieces L n).take i.val).flatten ++ fixedTags L i.castSucc

private def layoutSuffix (n : Fin k → ℕ) (i : Fin k) : List (Tag L) :=
  ((layoutPieces L n).drop (i.val + 1)).flatten ++ fixedTags L (Fin.last k)

private theorem layout_factor (n : Fin k → ℕ) (i : Fin k) :
    layoutTags L n = layoutPrefix L n i ++ periodTags L i 0 (n i) ++ layoutSuffix L n i := by
  have hi : i.val < (layoutPieces L n).length := by simp [layoutPieces]
  have hpart : (layoutPieces L n)[i.val] = fixedTags L i.castSucc ++ periodTags L i 0 (n i) := by
    simp [layoutPieces]
  have he : layoutPieces L n = (layoutPieces L n).take i.val ++
      (fixedTags L i.castSucc ++ periodTags L i 0 (n i)) ::
        (layoutPieces L n).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (layoutPieces L n)]
    rw [List.drop_eq_getElem_cons hi, hpart]
  change (layoutPieces L n).flatten ++ fixedTags L (Fin.last k) = _
  conv_lhs => rw [he]
  simp [layoutPrefix, layoutSuffix, List.append_assoc]

private theorem prefix_update (n : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    layoutPrefix L (Function.update n i m) i = layoutPrefix L n i := by
  suffices h : (layoutPieces L (Function.update n i m)).take i.val =
      (layoutPieces L n).take i.val by simp [layoutPrefix, h]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < i.val
  · have hk : j < k := hj.trans i.isLt
    have hne : (⟨j, hk⟩ : Fin k) ≠ i := fun h ↦ (Nat.ne_of_lt hj) (congrArg Fin.val h)
    simp [layoutPieces, hj, Function.update_of_ne hne]
  · simp [hj]

private theorem suffix_update (n : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    layoutSuffix L (Function.update n i m) i = layoutSuffix L n i := by
  suffices h : (layoutPieces L (Function.update n i m)).drop (i.val + 1) =
      (layoutPieces L n).drop (i.val + 1) by simp [layoutSuffix, h]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop, List.getElem?_drop]
  by_cases hj : i.val + 1 + j < k
  · have hne : (⟨i.val + 1 + j, hj⟩ : Fin k) ≠ i := by
      intro h
      have : i.val + 1 + j = i.val := congrArg Fin.val h
      omega
    simp [layoutPieces, hj, Function.update_of_ne hne]
  · simp [layoutPieces, hj]

/-- In a full interleaved layout, changing any selected block acts only on that block. -/
theorem layout_factor_update (n : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    ∃ a b, layoutTags L n = a ++ periodTags L i 0 (n i) ++ b ∧
      layoutTags L (Function.update n i m) = a ++ periodTags L i 0 m ++ b := by
  refine ⟨layoutPrefix L n i, layoutSuffix L n i, layout_factor L n i, ?_⟩
  rw [layout_factor L (Function.update n i m) i, prefix_update, suffix_update, Function.update_self]

private theorem original_period_block (i : Fin k) (s m : ℕ) :
    original L (periodTags L i s (m + 2)) = block L i s m
      (originalColor L (periodTag L i s)) (originalColor L (periodTag L i (s + 1 + m))) := by
  rw [show m + 2 = 1 + m + 1 by omega, periodTags_add _ _ _ (1 + m) 1,
    periodTags_add _ _ _ 1 m]
  have one (r : ℕ) : periodTags L i r 1 = [periodTag L i r] := by simp [periodTags]
  simp [one, block, original, List.map_append, Nat.add_assoc]

/-- A proposed assignment can depend on the finite interval type and the retained block lengths. -/
def profileAssignment (C : IntervalType L → (Fin k → ℕ) → Game.{0}) (w : Segment L) : Game.{0} :=
  C (intervalType w) (blockCounts w)

theorem profileAssignment_shift (C : IntervalType L → (Fin k → ℕ) → Game.{0})
    (i : Fin k) (T d : ℕ) (D : Game.{0})
    (h : ∀ τ n, T ≤ n i → C τ (Function.update n i (n i + d)) = C τ n + D) :
    BlockShift (profileAssignment L C) i T d D := by
  intro w z ins ht
  rw [profileAssignment, profileAssignment, ins.intervalType_eq, ins.blockCounts_eq]
  exact h _ _ ht

/-- The option shift for the actual interleaved layout, with exactly one coordinate increased. -/
theorem layout_options_shift (C : Segment L → Game.{0}) (p : Stone) (i : Fin k)
    {T d : ℕ} (hT : 2 ≤ T) (hd : (L.background i).length ∣ d)
    (n : Fin k → ℕ) (hn : 2 * T + d ≤ n i) (D : Game.{0})
    (shift : BlockShift C i T d D) (g : Game.{0}) :
    IsOption C (original L (layoutTags L (Function.update n i (n i + d)))) p g ↔
      ∃ old, IsOption C (original L (layoutTags L n)) p old ∧ g = old + D := by
  obtain ⟨a, b, hshort, hlong⟩ := layout_factor_update L n i (n i + d)
  let m := n i - 2
  have hsm : m + 2 = n i := by dsimp [m]; omega
  have hm : m + d + 2 = n i + d := by omega
  have he : periodTag L i (0 + 1 + (m + d)) = periodTag L i (0 + 1 + m) := by
    rw [← Nat.add_assoc, periodTag_add_period i _ hd]
  rw [hshort, hlong]
  simp only [original, List.map_append]
  change IsOption C (original L a ++ original L (periodTags L i 0 (n i + d)) ++ original L b) p g ↔
    ∃ old, IsOption C (original L a ++ original L (periodTags L i 0 (n i)) ++ original L b) p old ∧
      g = old + D
  rw [← hm, ← hsm, original_period_block, original_period_block, he]
  exact block_options_shift C p i hT hd _ _ 0 m _ _ (by omega) D shift g

end Xxoxxo.Decorated.Marked

end
