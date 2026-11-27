/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.MarkedWords

/-!
# Inserting and deleting inside a marked block

We track the position of the vacated source. Inserting or deleting a subword
strictly to its left or right commutes with the capture, provided it does
not touch the adjacent target. A period can be inserted at either end of
the interior of a marked block, giving the same extended parent word.
-/

@[expose] public section

namespace Xxoxxo.Decorated.Marked

universe u

variable {k : ℕ} {L : Layout k}

/-- Replace the `n` entries at index `q` of a list by `s`. -/
def splice {α : Type u} (w : List α) (q n : ℕ) (s : List α) : List α :=
  w.take q ++ s ++ w.drop (q + n)

/-- Insert the periodic continuation between two retained phases of one marked block. -/
def BlockInsertion (i : Fin k) (d : ℕ) (w z : Segment L) : Prop :=
  ∃ q s : ℕ, 0 < q ∧
    (w.map Prod.fst)[q - 1]? = some (periodTag L i s) ∧
    (w.map Prod.fst)[q]? = some (periodTag L i (s + 1)) ∧
    z = splice w q 0 (original L (periodTags L i (s + 1) d))

theorem splice_prefix {α : Type u} (a b s : List α) {q n : ℕ} (h : q + n ≤ a.length) :
    splice (a ++ b) q n s = splice a q n s ++ b := by
  simp [splice, List.take_append_of_le_length (show q ≤ a.length by omega),
    List.drop_append_of_le_length h, List.append_assoc]

theorem splice_suffix {α : Type u} (a b s : List α) {q n : ℕ} (h : a.length ≤ q) :
    splice (a ++ b) q n s = a ++ splice b (q - a.length) n s := by
  have he : q + n - a.length = q - a.length + n := by omega
  simp [splice, List.take_append, List.drop_append, List.take_of_length_le h,
    List.drop_of_length_le (show a.length ≤ q + n by omega), he, List.append_assoc]

theorem splice_length {α : Type u} (w s : List α) {q n : ℕ} (h : q + n ≤ w.length) :
    (splice w q n s).length = w.length - n + s.length := by
  simp only [splice, List.length_append, List.length_drop,
    List.length_take_of_le (show q ≤ w.length by omega)]
  omega

/-- Inserting a word and deleting the same interval restores the original list. -/
theorem splice_erase_insert {α : Type u} (w s : List α) {q : ℕ} (h : q ≤ w.length) :
    splice (splice w q 0 s) q s.length [] = w := by
  let a := w.take q
  let b := w.drop q
  have ha : a.length = q := List.length_take_of_le h
  change splice (a ++ s ++ b) q s.length [] = w
  rw [← ha]
  simp only [splice, List.append_nil, List.append_assoc, List.take_append_length]
  rw [← List.drop_drop, List.drop_append_length, List.drop_append_length]
  simp [a, b]

/-- A marked capture together with its zero-based source index. -/
inductive CaptureAt (p : Stone) : Direction → ℕ → Segment L → Segment L × Segment L → Prop
  | right (a b : Segment L) (s t : Cell L) (source : s.2 = p) (target : t.2 = p.other) :
      CaptureAt p .right a.length (a ++ s :: t :: b) (a, paint p t :: b)
  | left (a b : Segment L) (s t : Cell L) (source : s.2 = p) (target : t.2 = p.other) :
      CaptureAt p .left (a.length + 1) (a ++ t :: s :: b) (a ++ [paint p t], b)

theorem CaptureAt.capture {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {rs : Segment L × Segment L} (h : CaptureAt p dir j w rs) : Capture p w rs := by
  cases h with
  | right a b s t hs ht => exact .right a b s t hs ht
  | left a b s t hs ht => exact .left a b s t hs ht

theorem Capture.exists_at {p : Stone} {w : Segment L} {rs : Segment L × Segment L}
    (h : Capture p w rs) : ∃ dir j, CaptureAt p dir j w rs := by
  cases h with
  | right a b s t hs ht => exact ⟨_, _, .right a b s t hs ht⟩
  | left a b s t hs ht => exact ⟨_, _, .left a b s t hs ht⟩

private def paintFirst (p : Stone) : Segment L → Segment L
  | [] => []
  | c :: cs => paint p c :: cs

private def paintLast (p : Stone) (w : Segment L) : Segment L :=
  w.dropLast ++ (w.getLast?.map (paint p)).toList

private def resultAt (p : Stone) (w : Segment L) (j : ℕ) : Direction → Segment L × Segment L
  | .left => (paintLast p (w.take j), w.drop (j + 1))
  | .right => (w.take j, paintFirst p (w.drop (j + 1)))

private theorem CaptureAt.eq_result {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {rs : Segment L × Segment L} (h : CaptureAt p dir j w rs) : rs = resultAt p w j dir := by
  cases h with
  | right _ _ _ _ _ _ => simp [resultAt, paintFirst, List.drop_append, List.drop_of_length_le]
  | left _ _ _ _ _ _ =>
    simp [resultAt, paintLast, List.take_append, List.drop_append, List.take_of_length_le,
      List.drop_of_length_le, Nat.add_assoc]

theorem CaptureAt.deterministic {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {r₁ r₂ : Segment L × Segment L} (h₁ : CaptureAt p dir j w r₁) (h₂ : CaptureAt p dir j w r₂) :
    r₁ = r₂ := h₁.eq_result.trans h₂.eq_result.symm

/-- The survivor tags are the two intervals before and after the vacated source. -/
theorem CaptureAt.fragment_tags {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {rs : Segment L × Segment L} (h : CaptureAt p dir j w rs) :
    rs.1.map Prod.fst = (w.map Prod.fst).take j ∧
      rs.2.map Prod.fst = (w.map Prod.fst).drop (j + 1) := by
  cases h with
  | right a b s t _ _ =>
    simp [paint, List.drop_append]
  | left a b s t _ _ =>
    simp [paint, List.take_append, List.drop_append, List.take_of_length_le,
      List.drop_of_length_le, Nat.add_assoc]

/-- A replacement before both source and target changes only the left fragment. -/
theorem CaptureAt.splice_left {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {rs : Segment L × Segment L} (hm : CaptureAt p dir j w rs) (s : Segment L) {q n : ℕ}
    (h : q + n ≤ j - 1) :
    CaptureAt p dir (j - n + s.length) (splice w q n s) (splice rs.1 q n s, rs.2) := by
  cases hm with
  | right a b c t hc ht =>
    have ha : q + n ≤ a.length := by omega
    rw [splice_prefix _ _ _ ha, ← splice_length a s ha]
    exact .right (splice a q n s) b c t hc ht
  | left a b c t hc ht =>
    have ha : q + n ≤ a.length := by omega
    have hnew : a.length + 1 - n + s.length = (splice a q n s).length + 1 := by
      rw [splice_length a s ha]
      omega
    rw [hnew, splice_prefix _ _ _ ha, splice_prefix _ _ _ ha]
    exact .left (splice a q n s) b c t hc ht

/-- A replacement after both source and target changes only the right fragment. -/
theorem CaptureAt.splice_right {p : Stone} {dir : Direction} {j : ℕ} {w : Segment L}
    {rs : Segment L × Segment L} (hm : CaptureAt p dir j w rs) (s : Segment L) {q n : ℕ}
    (h : j + 2 ≤ q) :
    CaptureAt p dir j (splice w q n s) (rs.1, splice rs.2 (q - (j + 1)) n s) := by
  cases hm with
  | right a b c t hc ht =>
    have he : a ++ c :: t :: b = (a ++ [c, t]) ++ b := by simp [List.append_assoc]
    have hpre : (a ++ [c, t]).length ≤ q := by simp; omega
    have ht' : ([paint p t] : Segment L).length ≤ q - (a.length + 1) := by simp; omega
    have hoff : q - (a.length + 1) - 1 = q - (a.length + 2) := by omega
    change CaptureAt p .right a.length (splice (a ++ c :: t :: b) q n s)
      (a, splice ([paint p t] ++ b) (q - (a.length + 1)) n s)
    rw [he, splice_suffix _ _ _ hpre, splice_suffix _ _ _ ht']
    simp only [List.length_append, List.length_cons, List.length_nil, hoff, List.append_assoc,
      List.cons_append, List.nil_append]
    exact .right a _ c t hc ht
  | left a b c t hc ht =>
    have he : a ++ t :: c :: b = (a ++ [t, c]) ++ b := by simp [List.append_assoc]
    have hpre : (a ++ [t, c]).length ≤ q := by simp; omega
    change CaptureAt p .left (a.length + 1) (splice (a ++ t :: c :: b) q n s)
      (a ++ [paint p t], splice b (q - (a.length + 1 + 1)) n s)
    rw [he, splice_suffix _ _ _ hpre]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc,
      List.append_assoc, List.cons_append, List.nil_append]
    exact .left a _ c t hc ht

/-- Adding a full period does not change the tag at a later phase. -/
theorem periodTag_add_period (i : Fin k) (s : ℕ) {d : ℕ}
    (hd : (L.background i).length ∣ d) : periodTag L i (s + d) = periodTag L i s := by
  simp [periodTag, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

/-- A periodic interval splits into its first `a` cells and a shifted interval of `b` cells. -/
theorem periodTags_add (L : Layout k) (i : Fin k) (s a b : ℕ) :
    periodTags L i s (a + b) = periodTags L i s a ++ periodTags L i (s + a) b := by
  simp [periodTags, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

private theorem periodTags_add_period (i : Fin k) {d : ℕ} (hd : (L.background i).length ∣ d)
    (s n : ℕ) : periodTags L i (s + d) n = periodTags L i s n := by
  unfold periodTags
  congr 1
  funext j
  rw [Nat.add_right_comm, periodTag_add_period i _ hd]

private theorem periodTags_one (L : Layout k) (i : Fin k) (s : ℕ) :
    periodTags L i s 1 = [periodTag L i s] := by
  simp [periodTags]

/-- A marked block with two usually original end colors and `m` interior cells.
The end colors may instead have been repainted by an earlier capture. -/
def block (L : Layout k) (i : Fin k) (s m : ℕ) (first last : Stone) : Segment L :=
  (periodTag L i s, first) :: original L (periodTags L i (s + 1) m) ++
    [(periodTag L i (s + 1 + m), last)]

@[simp] theorem block_length (L : Layout k) (i : Fin k) (s m : ℕ) (first last : Stone) :
    (block L i s m first last).length = m + 2 := by
  simp [block, original, periodTags]

/-- The tags in a painted block are still the original consecutive phases. -/
theorem block_tags (L : Layout k) (i : Fin k) (s m : ℕ) (first last : Stone) :
    (block L i s m first last).map Prod.fst = periodTags L i s (m + 2) := by
  rw [show m + 2 = 1 + m + 1 by omega, periodTags_add _ _ _ (1 + m) 1,
    periodTags_add _ _ _ 1 m, periodTags_one, periodTags_one]
  simp [block, original, List.map_map, Function.comp_def, Nat.add_assoc]

theorem block_insert_start (L : Layout k) (i : Fin k) (s m : ℕ) (first last : Stone)
    {d : ℕ} (hd : (L.background i).length ∣ d) (a b : Segment L) :
    a ++ block L i s (m + d) first last ++ b =
      splice (a ++ block L i s m first last ++ b) (a.length + 1) 0
        (original L (periodTags L i (s + 1) d)) := by
  have hs : periodTag L i (s + 1 + (m + d)) = periodTag L i (s + 1 + m) := by
    rw [← Nat.add_assoc, periodTag_add_period i _ hd]
  conv_lhs =>
    rw [block, hs, Nat.add_comm m d, periodTags_add, periodTags_add_period i hd]
  have hpre : (a ++ [(periodTag L i s, first)]).length = a.length + 1 := by simp
  rw [← hpre]
  simp [block, original, List.map_append, splice, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_of_length_le, List.append_assoc, Nat.add_assoc]

theorem block_insert_end (L : Layout k) (i : Fin k) (s m : ℕ) (first last : Stone)
    {d : ℕ} (hd : (L.background i).length ∣ d) (a b : Segment L) :
    a ++ block L i s (m + d) first last ++ b =
      splice (a ++ block L i s m first last ++ b) (a.length + 1 + m) 0
        (original L (periodTags L i (s + 1 + m) d)) := by
  have hs : periodTag L i (s + 1 + (m + d)) = periodTag L i (s + 1 + m) := by
    rw [← Nat.add_assoc, periodTag_add_period i _ hd]
  let pre := a ++ [(periodTag L i s, first)] ++ original L (periodTags L i (s + 1) m)
  let post := (periodTag L i (s + 1 + m), last) :: b
  let extra := original L (periodTags L i (s + 1 + m) d)
  have hpre : pre.length = a.length + 1 + m := by simp [pre, original]; omega
  have hshort : a ++ block L i s m first last ++ b = pre ++ post := by
    simp [pre, post, block, List.append_assoc]
  have hlong : a ++ block L i s (m + d) first last ++ b = pre ++ extra ++ post := by
    rw [block, hs, periodTags_add]
    simp [pre, post, extra, original, List.map_append, List.append_assoc]
  rw [hshort, hlong, ← hpre]
  simp [splice, extra]

end Xxoxxo.Decorated.Marked

end
