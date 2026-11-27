/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Symmetry
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Marked words with several periodic blocks

A fixed cell records its decoration and its position in that decoration. A periodic
cell records its block and its phase. Clobber preserves the mark of the target and
changes its color. The tags of each new fragment therefore trace an interval of
the original layout, and only its end colors can differ from the template.
-/

@[expose] public section

namespace Xxoxxo.Decorated.Marked

/-- The fixed decorations before, between, and after the nonempty period words. -/
structure Layout (k : ℕ) where
  fixed : Fin (k + 1) → Word
  background : Fin k → Word
  positive : ∀ i, 0 < (background i).length

variable {k : ℕ}

/-- One position in one fixed decoration. -/
abbrev FixedTag (L : Layout k) := Σ i : Fin (k + 1), Fin (L.fixed i).length

/-- One phase of one marked period. -/
abbrev PeriodTag (L : Layout k) := Σ i : Fin k, Fin (L.background i).length

/-- A cell's provenance in the original layout. -/
abbrev Tag (L : Layout k) := FixedTag L ⊕ PeriodTag L

/-- A cell records both its original tag and its current color. -/
abbrev Cell (L : Layout k) := Tag L × Stone

/-- A contiguous word of marked cells. -/
abbrev Segment (L : Layout k) := List (Cell L)

variable {L : Layout k}

/-- The color specified by the original layout at a tag. -/
def originalColor (L : Layout k) : Tag L → Stone
  | .inl ⟨i, j⟩ => (L.fixed i)[j]
  | .inr ⟨i, j⟩ => (L.background i)[j]

/-- The letter and block mark at a specified phase of a periodic block. -/
def periodTag (L : Layout k) (i : Fin k) (s : ℕ) : Tag L :=
  .inr ⟨i, ⟨s % (L.background i).length, Nat.mod_lt _ (L.positive i)⟩⟩

/-- The `n` consecutive tags beginning at phase `s` of block `i`. -/
def periodTags (L : Layout k) (i : Fin k) (s n : ℕ) : List (Tag L) :=
  List.ofFn fun j : Fin n ↦ periodTag L i (s + j.val)

@[simp] theorem periodTags_length (L : Layout k) (i : Fin k) (s n : ℕ) :
    (periodTags L i s n).length = n := by simp [periodTags]

/-- The ordered tags in one fixed decoration. -/
def fixedTags (L : Layout k) (i : Fin (k + 1)) : List (Tag L) :=
  List.ofFn fun j : Fin (L.fixed i).length ↦ Sum.inl ⟨i, j⟩

/-- Interleave the fixed decorations and the variable-length period blocks. -/
def layoutTags (L : Layout k) (n : Fin k → ℕ) : List (Tag L) :=
  (List.ofFn fun i : Fin k ↦ fixedTags L i.castSucc ++ periodTags L i 0 (n i)).flatten ++
    fixedTags L (Fin.last k)

/-- Give each tag its original color. -/
def original (L : Layout k) (tags : List (Tag L)) : Segment L :=
  tags.map fun tag ↦ (tag, originalColor L tag)

/-- Forget the marks of a segment. -/
def erase (w : Segment L) : Word := w.map Prod.snd

/-- All interior cells have the color prescribed by their tags. -/
def OriginalInterior (w : Segment L) : Prop :=
  ∀ (a b : Segment L) (c : Cell L), a ≠ [] → b ≠ [] →
    w = a ++ c :: b → c.2 = originalColor L c.1

/-- A follower's tags trace an interval of a legal instance of the marked layout. -/
def IsInterval (w : Segment L) : Prop :=
  (∃ n a b, layoutTags L n = a ++ w.map Prod.fst ++ b) ∧ OriginalInterior w

theorem layout_isInterval (L : Layout k) (n : Fin k → ℕ) :
    IsInterval (original L (layoutTags L n)) := by
  constructor
  · exact ⟨n, [], [], by simp [original, List.map_map, Function.comp_def]⟩
  · intro a b c _ _ he
    have hc : c ∈ original L (layoutTags L n) := he.symm ▸ List.mem_append_right _ (by simp)
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hc
    rfl

theorem IsInterval.left {a b : Segment L} (h : IsInterval (a ++ b)) : IsInterval a := by
  obtain ⟨⟨n, pre, post, he⟩, hc⟩ := h
  refine ⟨⟨n, pre, b.map Prod.fst ++ post, ?_⟩, ?_⟩
  · simpa only [List.map_append, List.append_assoc] using he
  · intro l r cell hl hr e
    exact hc l (r ++ b) cell hl (by simp [hr]) (by simp [e, List.append_assoc])

theorem IsInterval.right {a b : Segment L} (h : IsInterval (a ++ b)) : IsInterval b := by
  obtain ⟨⟨n, pre, post, he⟩, hc⟩ := h
  refine ⟨⟨n, pre ++ a.map Prod.fst, post, ?_⟩, ?_⟩
  · simpa only [List.map_append, List.append_assoc] using he
  · intro l r cell hl hr e
    exact hc (a ++ l) r cell (by simp [hl]) hr (by simp [e, List.append_assoc])

/-- Repaint a cell without changing its original tag. -/
def paint (p : Stone) (c : Cell L) : Cell L := (c.1, p)

theorem IsInterval.paint_first {c : Cell L} {rest : Segment L} (h : IsInterval (c :: rest))
    (p : Stone) : IsInterval (paint p c :: rest) := by
  refine ⟨h.1, ?_⟩
  intro a b cell ha hb he
  cases a with
  | nil => contradiction
  | cons d a =>
    have ht : rest = a ++ cell :: b := (List.cons.inj he).2
    exact h.2 (c :: a) b cell (by simp) hb (by simp only [List.cons_append, ht])

theorem IsInterval.paint_last {c : Cell L} {rest : Segment L} (h : IsInterval (rest ++ [c]))
    (p : Stone) : IsInterval (rest ++ [paint p c]) := by
  refine ⟨by simpa only [List.map_append, List.map_cons, List.map_nil, paint] using h.1, ?_⟩
  intro a b cell ha hb he
  have ht : rest = a ++ cell :: b.dropLast := by
    have hh := congrArg List.dropLast he
    rwa [List.dropLast_concat, List.dropLast_append_cons, List.dropLast_cons_of_ne_nil hb] at hh
  exact h.2 a (b.dropLast ++ [c]) cell ha (by simp) (by simp [ht, List.append_assoc])

/-- A marked move is an actual adjacent capture with the source removed and the target repainted. -/
inductive Capture (p : Stone) : Segment L → Segment L × Segment L → Prop
  | right (a b : Segment L) (s t : Cell L) (source : s.2 = p) (target : t.2 = p.other) :
      Capture p (a ++ s :: t :: b) (a, paint p t :: b)
  | left (a b : Segment L) (s t : Cell L) (source : s.2 = p) (target : t.2 = p.other) :
      Capture p (a ++ t :: s :: b) (a ++ [paint p t], b)

/-- Both fragments still trace intervals of the original tagged layout. -/
theorem Capture.interval {p : Stone} {w : Segment L} {pair : Segment L × Segment L}
    (hm : Capture p w pair) (h : IsInterval w) : IsInterval pair.1 ∧ IsInterval pair.2 := by
  cases hm with
  | right a b s t _ _ =>
    have hr : IsInterval ([s] ++ t :: b) := h.right
    exact ⟨h.left, hr.right.paint_first p⟩
  | left a b s t _ _ =>
    have hl : IsInterval ((a ++ [t]) ++ s :: b) := by simpa [List.append_assoc] using h
    have hr : IsInterval ([s] ++ b) := hl.right
    exact ⟨hl.left.paint_last p, hr.right⟩

/-- Erasing the tags of a marked capture gives an ordinary Clobber move. -/
theorem Capture.erase_mem_fragments {p : Stone} {w : Segment L} {pair : Segment L × Segment L}
    (hm : Capture p w pair) : (erase pair.1, erase pair.2) ∈ fragments (erase w) p := by
  cases hm with
  | right a b s t hs ht =>
    simpa [erase, hs, ht, paint] using adjacent_right_mem_fragments (erase a) (erase b) p
  | left a b s t hs ht =>
    simpa [erase, hs, ht, paint] using adjacent_left_mem_fragments (erase a) (erase b) p

private theorem erase_decompose {w : Segment L} {a b : Word} {p q : Stone}
    (h : erase w = a ++ p :: q :: b) :
    ∃ a' b' : Segment L, ∃ s t : Cell L,
      w = a' ++ s :: t :: b' ∧ erase a' = a ∧ erase b' = b ∧ s.2 = p ∧ t.2 = q := by
  obtain ⟨a', tail, rfl, ha, ht⟩ := List.map_eq_append_iff.mp h
  cases tail with
  | nil => simp at ht
  | cons s tail =>
    cases tail with
    | nil => simp at ht
    | cons t b' =>
      have hh := List.cons.inj (show s.2 :: t.2 :: erase b' = p :: q :: b from ht)
      exact ⟨a', b', s, t, rfl, ha, (List.cons.inj hh.2).2, hh.1, (List.cons.inj hh.2).1⟩

/-- Every ordinary move of the erased segment lifts to a marked capture. -/
theorem lift_capture {w : Segment L} {p : Stone} {pair : Word × Word}
    (hm : pair ∈ fragments (erase w) p) :
    ∃ pair' : Segment L × Segment L, Capture p w pair' ∧
      (erase pair'.1, erase pair'.2) = pair := by
  obtain ⟨a, b, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ := mem_fragments_iff_adjacent.mp hm
  · obtain ⟨a', b', s, t, rfl, ha, hb, hs, ht⟩ := erase_decompose hw
    exact ⟨(a', paint p t :: b'), .right a' b' s t hs ht,
      by simp [erase, paint, ← ha, ← hb]⟩
  · obtain ⟨a', b', t, s, rfl, ha, hb, ht, hs⟩ := erase_decompose hw
    exact ⟨(a' ++ [paint p t], b'), .left a' b' s t hs ht,
      by simp [erase, paint, ← ha, ← hb]⟩

/-- A finite interval type records the fixed cells retained, the two painted endpoints,
and the first and last phase in each marked block that is present. -/
abbrev IntervalType (L : Layout k) := (FixedTag L → Bool) × (Option (Cell L) × Option (Cell L)) ×
  (Fin k → Option (PeriodTag L) × Option (PeriodTag L))

theorem finite_intervalType (L : Layout k) : Finite (IntervalType L) := by
  let : Fintype Stone := Fintype.ofList [.x, .o] (by intro p; cases p <;> simp)
  infer_instance

/-- Extract the phase of a tag belonging to the designated block. -/
def phaseFor (i : Fin k) : Tag L → Option (PeriodTag L)
  | .inl _ => none
  | .inr phase => if phase.1 = i then some phase else none

/-- The period phases present in a segment, in the order they appear. -/
def blockPhases (i : Fin k) (w : Segment L) : List (PeriodTag L) :=
  (w.map Prod.fst).filterMap (phaseFor i)

/-- The retained lengths of all variable blocks. -/
def blockCounts (w : Segment L) (i : Fin k) : ℕ := (blockPhases i w).length

@[simp] theorem periodTags_filterLength (L : Layout k) (i : Fin k) (s n : ℕ) :
    ((periodTags L i s n).filterMap (phaseFor i)).length = n := by
  calc
    _ = (periodTags L i s n).length := by
      rw [List.length_filterMap_eq_countP, List.countP_eq_length]
      intro tag ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      simp [phaseFor, periodTag]
    _ = n := periodTags_length L i s n

/-- The intersection profile and the current endpoint colors of the marked interval. -/
def intervalType (w : Segment L) : IntervalType L :=
  ⟨fun t ↦ w.any (fun c ↦ decide (c.1 = Sum.inl t)), (w.head?, w.getLast?),
    fun i ↦ ((blockPhases i w).head?, (blockPhases i w).getLast?)⟩

end Xxoxxo.Decorated.Marked

end
