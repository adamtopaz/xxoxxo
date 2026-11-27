/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.MarkedResize

/-!
# Option covariance for one marked coordinate

Only the chosen marked block is lengthened. The segments before and after it
can contain any fixed decorations and any number of other marked blocks.
The proof chooses one of the two ends of the marked block separately for each
capture. The marked geometry identifies the resulting paired capture on the
other board, so the labeling hypothesis is applied to an actual follower.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated.Marked

variable {k : ℕ} {L : Layout k}

/-- An evaluated option obtained by an actual marked capture. -/
def IsOption (C : Segment L → Game.{0}) (w : Segment L) (p : Stone) (g : Game.{0}) : Prop :=
  ∃ rs, Capture p w rs ∧ g = C rs.1 + C rs.2

theorem isOption_erase_iff (C : Word → Game.{0}) (w : Segment L) (p : Stone) (g : Game.{0}) :
    IsOption (C ∘ erase) w p g ↔ g ∈ optionValues C (erase w) p := by
  rw [optionValues, List.mem_map]
  constructor
  · rintro ⟨pair, hm, rfl⟩
    exact ⟨_, hm.erase_mem_fragments, rfl⟩
  · rintro ⟨pair, hm, rfl⟩
    obtain ⟨rs, hmarked, heq⟩ := lift_capture hm
    exact ⟨rs, hmarked, by rw [← heq]; rfl⟩

/-- The affine labeling rule for actual insertions in this coordinate. -/
def BlockShift (C : Segment L → Game.{0}) (i : Fin k) (T d : ℕ) (D : Game.{0}) : Prop :=
  ∀ w z, BlockInsertion i d w z → T ≤ blockCounts w i → C z = C w + D

private theorem get_tag_in_block {w : Segment L} {a b : List (Tag L)} {i : Fin k}
    {s n j : ℕ} (hw : w.map Prod.fst = a ++ periodTags L i s n ++ b) (hj : j < n) :
    (w.map Prod.fst)[a.length + j]? = some (periodTag L i (s + j)) := by
  rw [hw, List.append_assoc, List.getElem?_append_right (by omega)]
  rw [show a.length + j - a.length = j by omega, List.getElem?_append_left (by simpa using hj)]
  simp [periodTags, hj]

private theorem first_block_retained {w : Segment L} {a b : List (Tag L)} {i : Fin k}
    {s n T j : ℕ} (hw : w.map Prod.fst = a ++ periodTags L i s n ++ b)
    (hn : T ≤ n) (hj : a.length + T ≤ j) :
    T ≤ (((w.map Prod.fst).take j).filterMap (phaseFor i)).length := by
  let pre := a ++ periodTags L i s T
  let post := periodTags L i (s + T) (n - T) ++ b
  have hp : periodTags L i s n = periodTags L i s T ++ periodTags L i (s + T) (n - T) := by
    simpa only [show T + (n - T) = n by omega] using periodTags_add L i s T (n - T)
  have he : w.map Prod.fst = pre ++ post := by
    rw [hw, hp]
    simp [pre, post, List.append_assoc]
  have hpre : pre.length ≤ j := by simpa [pre] using hj
  rw [he, List.take_append, List.take_of_length_le hpre]
  simp only [pre, List.filterMap_append, List.length_append, periodTags_filterLength]
  omega

private theorem last_block_retained {w : Segment L} {a b : List (Tag L)} {i : Fin k}
    {s n T j : ℕ} (hw : w.map Prod.fst = a ++ periodTags L i s n ++ b)
    (hn : T ≤ n) (hj : j + T ≤ a.length + n) :
    T ≤ (((w.map Prod.fst).drop j).filterMap (phaseFor i)).length := by
  let pre := a ++ periodTags L i s (n - T)
  let post := periodTags L i (s + (n - T)) T ++ b
  have hp : periodTags L i s n = periodTags L i s (n - T) ++ periodTags L i (s + (n - T)) T := by
    simpa only [Nat.sub_add_cancel hn] using periodTags_add L i s (n - T) T
  have he : w.map Prod.fst = pre ++ post := by
    rw [hw, hp]
    simp [pre, post, List.append_assoc]
  have hpre : j ≤ pre.length := by simp [pre]; omega
  rw [he, List.drop_append_of_le_length hpre]
  simp only [post, List.filterMap_append, List.length_append, periodTags_filterLength]
  omega

private theorem shift_left {C : Segment L → Game.{0}} {i : Fin k} {T d : ℕ} {D : Game.{0}}
    (shift : BlockShift C i T d D) (hT : 2 ≤ T)
    {w : Segment L} {a b : List (Tag L)} {s n : ℕ}
    (hw : w.map Prod.fst = a ++ periodTags L i s n ++ b) (hn : T ≤ n)
    {p : Stone} {dir : Direction} {j : ℕ} {rs : Segment L × Segment L}
    (hm : CaptureAt p dir j w rs) (hj : a.length + T ≤ j) :
    C (splice rs.1 (a.length + 1) 0 (original L (periodTags L i (s + 1) d))) = C rs.1 + D := by
  apply shift
  · refine ⟨a.length + 1, s, by omega, ?_, ?_, rfl⟩
    · rw [hm.fragment_tags.1, List.getElem?_take_of_lt (by omega)]
      simpa using get_tag_in_block hw (j := 0) (by omega)
    · rw [hm.fragment_tags.1, List.getElem?_take_of_lt (by omega)]
      exact get_tag_in_block hw (j := 1) (by omega)
  · simpa only [blockCounts, blockPhases, hm.fragment_tags.1] using first_block_retained hw hn hj

private theorem shift_right {C : Segment L → Game.{0}} {i : Fin k} {T d : ℕ} {D : Game.{0}}
    (shift : BlockShift C i T d D) (hT : 2 ≤ T)
    {w : Segment L} {a b : List (Tag L)} {s m : ℕ}
    (hw : w.map Prod.fst = a ++ periodTags L i s (m + 2) ++ b) (hn : T ≤ m + 2)
    {p : Stone} {dir : Direction} {j : ℕ} {rs : Segment L × Segment L}
    (hm : CaptureAt p dir j w rs) (hj : j + 1 + T ≤ a.length + (m + 2)) :
    C (splice rs.2 ((a.length + 1 + m) - (j + 1)) 0
      (original L (periodTags L i (s + 1 + m) d))) = C rs.2 + D := by
  have hr : j + 2 ≤ a.length + 1 + m := by omega
  apply shift
  · refine ⟨a.length + 1 + m - (j + 1), s + m, by omega, ?_, ?_, ?_⟩
    · rw [hm.fragment_tags.2, List.getElem?_drop,
        show j + 1 + (a.length + 1 + m - (j + 1) - 1) = a.length + m by omega]
      exact get_tag_in_block hw (j := m) (by omega)
    · rw [hm.fragment_tags.2, List.getElem?_drop,
        show j + 1 + (a.length + 1 + m - (j + 1)) = a.length + (m + 1) by omega,
        show s + m + 1 = s + (m + 1) by omega]
      exact get_tag_in_block hw (j := m + 1) (by omega)
    · rw [show s + m + 1 = s + 1 + m by omega]
  · simpa only [blockCounts, blockPhases, hm.fragment_tags.2] using last_block_retained hw hn hj

/-- Resizing a selected periodic block by a multiple of its period translates both option sets.

The starting length bound is `2 * T + d` on the selected block. The contexts can be arbitrary
including other periodic blocks of unrelated lengths. Only the selected block changes. -/
theorem block_options_shift (C : Segment L → Game.{0}) (p : Stone) (i : Fin k)
    {T d : ℕ} (hT : 2 ≤ T) (hd : (L.background i).length ∣ d)
    (a b : Segment L) (s m : ℕ) (first last : Stone) (hn : 2 * T + d ≤ m + 2)
    (D : Game.{0}) (shift : BlockShift C i T d D) (g : Game.{0}) :
    IsOption C (a ++ block L i s (m + d) first last ++ b) p g ↔
      ∃ old, IsOption C (a ++ block L i s m first last ++ b) p old ∧ g = old + D := by
  let w := a ++ block L i s m first last ++ b
  let z := a ++ block L i s (m + d) first last ++ b
  let qL := a.length + 1
  let qR := a.length + 1 + m
  let sL := original L (periodTags L i (s + 1) d)
  let sR := original L (periodTags L i (s + 1 + m) d)
  have hlenL : sL.length = d := by simp [sL, original]
  have hlenR : sR.length = d := by simp [sR, original]
  have hL : z = splice w qL 0 sL := block_insert_start L i s m first last hd a b
  have hR : z = splice w qR 0 sR := block_insert_end L i s m first last hd a b
  have erL : splice z qL d [] = w := by
    rw [hL, ← hlenL, splice_erase_insert _ sL]
    simp [w, qL, block_length]; omega
  have erR : splice z qR d [] = w := by
    rw [hR, ← hlenR, splice_erase_insert _ sR]
    simp [w, qR, block_length]; omega
  have hw : w.map Prod.fst = a.map Prod.fst ++ periodTags L i s (m + 2) ++ b.map Prod.fst := by
    simp [w, block_tags]
  have left_value {dir : Direction} {j : ℕ} {rs : Segment L × Segment L}
      (hm : CaptureAt p dir j w rs) (hj : a.length + T ≤ j) :
      C (splice rs.1 qL 0 sL) = C rs.1 + D := by
    simpa only [List.length_map, qL, sL] using shift_left shift hT hw (by omega) hm
      (by simpa only [List.length_map] using hj)
  have right_value {dir : Direction} {j : ℕ} {rs : Segment L × Segment L}
      (hm : CaptureAt p dir j w rs) (hj : j + 1 + T ≤ a.length + (m + 2)) :
      C (splice rs.2 (qR - (j + 1)) 0 sR) = C rs.2 + D := by
    simpa only [List.length_map, qR, sR] using shift_right shift hT hw (by omega) hm
      (by simpa only [List.length_map] using hj)
  change IsOption C z p g ↔ ∃ old, IsOption C w p old ∧ g = old + D
  constructor
  · rintro ⟨rs, hm, rfl⟩
    obtain ⟨dir, j, atLong⟩ := hm.exists_at
    by_cases hj : a.length + T + d ≤ j
    · have hdel : qL + d ≤ j - 1 := by dsimp [qL]; omega
      let smaller := (splice rs.1 qL d [], rs.2)
      have atShort : CaptureAt p dir (j - d) w smaller := by
        simpa only [List.length_nil, add_zero, erL] using atLong.splice_left [] hdel
      have hin : qL + 0 ≤ j - d - 1 := by dsimp [qL]; omega
      have atAgain : CaptureAt p dir j z (splice smaller.1 qL 0 sL, smaller.2) := by
        simpa only [Nat.sub_zero, hlenL, Nat.sub_add_cancel (by omega : d ≤ j), ← hL] using
          atShort.splice_left sL hin
      refine ⟨_, ⟨smaller, atShort.capture, rfl⟩, ?_⟩
      rw [← atAgain.deterministic atLong]
      change C (splice smaller.1 qL 0 sL) + C smaller.2 = C smaller.1 + C smaller.2 + D
      rw [left_value atShort (by omega)]
      ac_rfl
    · have hin : j + 2 ≤ qR := by dsimp [qR]; omega
      let smaller := (rs.1, splice rs.2 (qR - (j + 1)) d [])
      have atShort : CaptureAt p dir j w smaller := by
        simpa only [erR] using atLong.splice_right [] (n := d) hin
      have atAgain : CaptureAt p dir j z (smaller.1, splice smaller.2 (qR - (j + 1)) 0 sR) := by
        simpa only [← hR] using atShort.splice_right sR (n := 0) hin
      refine ⟨_, ⟨smaller, atShort.capture, rfl⟩, ?_⟩
      rw [← atAgain.deterministic atLong]
      change C smaller.1 + C (splice smaller.2 (qR - (j + 1)) 0 sR) =
        C smaller.1 + C smaller.2 + D
      rw [right_value atShort (by omega), add_assoc]
  · rintro ⟨old, ⟨rs, hm, rfl⟩, rfl⟩
    obtain ⟨dir, j, atShort⟩ := hm.exists_at
    by_cases hj : a.length + T ≤ j
    · have hin : qL + 0 ≤ j - 1 := by dsimp [qL]; omega
      have atLong : CaptureAt p dir (j + sL.length) z (splice rs.1 qL 0 sL, rs.2) := by
        simpa only [Nat.sub_zero, ← hL] using atShort.splice_left sL hin
      refine ⟨_, atLong.capture, ?_⟩
      change C rs.1 + C rs.2 + D = C (splice rs.1 qL 0 sL) + C rs.2
      rw [left_value atShort hj]
      ac_rfl
    · have hin : j + 2 ≤ qR := by dsimp [qR]; omega
      have atLong : CaptureAt p dir j z (rs.1, splice rs.2 (qR - (j + 1)) 0 sR) := by
        simpa only [← hR] using atShort.splice_right sR (n := 0) hin
      refine ⟨_, atLong.capture, ?_⟩
      change C rs.1 + C rs.2 + D = C rs.1 + C (splice rs.2 (qR - (j + 1)) 0 sR)
      rw [right_value atShort (by omega), add_assoc]

end Xxoxxo.Decorated.Marked

end
