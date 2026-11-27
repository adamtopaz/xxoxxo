/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.MarkedResize

/-! # The finite profile and counts under insertion in a marked block -/

public section

namespace Xxoxxo.Decorated.Marked

variable {k : ℕ} {L : Layout k}

private theorem blockPhases_append (i : Fin k) (a b : Segment L) :
    blockPhases i (a ++ b) = blockPhases i a ++ blockPhases i b := by
  simp [blockPhases]

private theorem inserted_tag (i : Fin k) (s d : ℕ) {cell : Cell L}
    (hc : cell ∈ original L (periodTags L i s d)) :
    ∃ j : Fin (L.background i).length, cell.1 = .inr ⟨i, j⟩ := by
  obtain ⟨tag, ht, rfl⟩ := List.mem_map.mp hc
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨_, rfl⟩

private theorem no_fixed_inserted (i : Fin k) (s d : ℕ) (t : FixedTag L) :
    (original L (periodTags L i s d)).any (fun c => decide (c.1 = .inl t)) = false := by
  cases he : (original L (periodTags L i s d)).any (fun c => decide (c.1 = .inl t))
  · rfl
  · obtain ⟨c, hc, htag⟩ := List.any_eq_true.mp he
    obtain ⟨j, hj⟩ := inserted_tag i s d hc
    simp [hj] at htag

private theorem blockPhases_insert_other (i j : Fin k) (hij : i ≠ j) (s d : ℕ) :
    blockPhases j (original L (periodTags L i s d)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro phase hphase
  obtain ⟨tag, hmem, htag⟩ := List.mem_filterMap.mp hphase
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨u, hu⟩ := inserted_tag i s d hc
  simp [phaseFor, hu, hij] at htag

private theorem blockPhases_insert_length (i : Fin k) (s d : ℕ) :
    (blockPhases i (original L (periodTags L i s d))).length = d := by
  simp [blockPhases, original, List.map_map, Function.comp_def]

private theorem blockPhases_ne_nil {w : Segment L} (i : Fin k) (s q : ℕ)
    (h : (w.map Prod.fst)[q]? = some (periodTag L i s)) : blockPhases i w ≠ [] := by
  let ph : PeriodTag L := ⟨i, ⟨s % (L.background i).length, Nat.mod_lt _ (L.positive i)⟩⟩
  apply List.ne_nil_of_mem (a := ph)
  apply List.mem_filterMap.mpr
  exact ⟨_, List.mem_of_getElem? h, by simp [phaseFor, periodTag, ph]⟩

private theorem insertion_parts {i : Fin k} {d : ℕ} {w z : Segment L}
    (h : BlockInsertion i d w z) :
    ∃ a b : Segment L, ∃ s : ℕ, w = a ++ b ∧
      z = a ++ original L (periodTags L i s d) ++ b ∧
      blockPhases i a ≠ [] ∧ blockPhases i b ≠ [] := by
  obtain ⟨q, s, hq, hleft, hright, rfl⟩ := h
  refine ⟨w.take q, w.drop q, s + 1, (List.take_append_drop q w).symm,
    by simp [splice], ?_, ?_⟩
  · apply blockPhases_ne_nil i s (q - 1)
    rw [List.map_take, List.getElem?_take_of_lt (by omega)]
    exact hleft
  · apply blockPhases_ne_nil i (s + 1) 0
    rw [List.map_drop, List.getElem?_drop, Nat.add_zero]
    exact hright

private theorem inserted_ends {α : Type*} (a mid b : List α) (ha : a ≠ []) (hb : b ≠ []) :
    ((a ++ mid ++ b).head?, (a ++ mid ++ b).getLast?) =
      ((a ++ b).head?, (a ++ b).getLast?) := by
  apply Prod.ext
  · have h : a.head? ≠ none := fun h => ha (List.head?_eq_none_iff.mp h)
    cases he : a.head? <;> simp_all
  · have h : b.getLast? ≠ none := fun h => hb (List.getLast?_eq_none_iff.mp h)
    cases he : b.getLast? <;> simp_all

/-- Adding cells inside one block preserves the retained fixed tags, the
painted endpoints, and the first and last phase of every retained block. -/
theorem BlockInsertion.intervalType_eq {i : Fin k} {d : ℕ} {w z : Segment L}
    (h : BlockInsertion i d w z) : intervalType z = intervalType w := by
  obtain ⟨a, b, s, rfl, rfl, hleft, hright⟩ := insertion_parts h
  unfold intervalType
  apply Prod.ext
  · funext t
    simp [List.any_append, no_fixed_inserted]
  · apply Prod.ext
    · exact inserted_ends _ _ _ (by rintro rfl; exact hleft rfl)
        (by rintro rfl; exact hright rfl)
    · funext j
      simp only [blockPhases_append]
      by_cases hj : i = j
      · subst j
        exact inserted_ends _ _ _ hleft hright
      · rw [blockPhases_insert_other i j hj, List.append_nil]

/-- The only changed coordinate is the count of the marked block that grew. -/
theorem BlockInsertion.blockCounts_eq {i : Fin k} {d : ℕ} {w z : Segment L}
    (h : BlockInsertion i d w z) :
    blockCounts z = Function.update (blockCounts w) i (blockCounts w i + d) := by
  obtain ⟨a, b, s, rfl, rfl, _, _⟩ := insertion_parts h
  funext j
  by_cases hj : j = i
  · subst j
    simp [blockCounts, blockPhases_append, blockPhases_insert_length,
      Nat.add_right_comm, Nat.add_assoc]
  · simp [Function.update_of_ne hj, blockCounts, blockPhases_append,
      blockPhases_insert_other i j (Ne.symm hj)]

end Xxoxxo.Decorated.Marked

end
