/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.CapsGeometry
public import Xxoxxo.Affine.WordSystem
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-! # A finite type of shapes for the capped family

A two-cap label represents a two-cap word at the lengths where it can occur.
At other lengths it represents an ordinary endpoint word. The same convention
gives a word of the stated length for single-cap labels at lengths below three.
The six-cell shift preserves every active length class.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Decorated

open Affine

/-- Ordinary, single-cap, and double-cap labels in their normalized orientations. -/
abbrev CapLabel := (Fin 3 × Stone × Stone) ⊕ ((Bool × Stone × Stone) ⊕ (Stone × Stone))

/-- Orientation together with a normalized cap label. -/
abbrev CapShape := Bool × CapLabel

private def stoneCode : Stone → Bool
  | .x => false
  | .o => true

private local instance : Finite Stone :=
  Finite.of_injective stoneCode (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

instance : Finite CapShape := inferInstanceAs (Finite (Bool × CapLabel))

/-- Render a length and normalized cap label. -/
def normalWord (n : ℕ) : CapLabel → Word
  | .inl (s, a, b) => family n ⟨s, a, b⟩
  | .inr (.inl (s, a, b)) =>
    if 3 ≤ n then oneCapped n s a b else family n ⟨0, a, b⟩
  | .inr (.inr (a, b)) =>
    if 4 ≤ n ∧ n % 3 = 1 then twoCapped n a b else family n ⟨0, a, b⟩

/-- Render the requested orientation of a labeled word. -/
def cappedWord (x : ℕ × CapShape) : Word :=
  if x.2.1 then (normalWord x.1 x.2.2).reverse else normalWord x.1 x.2.2

@[simp] theorem normalWord_length (n : ℕ) (tag : CapLabel) : (normalWord n tag).length = n := by
  rcases tag with ⟨s, a, b⟩ | (⟨s, a, b⟩ | ⟨a, b⟩)
  · simp [normalWord]
  · by_cases h : 3 ≤ n <;> simp [normalWord, h]
  · by_cases h : 4 ≤ n ∧ n % 3 = 1
    · simp [normalWord, h]
    · simp [normalWord, h]

@[simp] theorem cappedWord_length (x : ℕ × CapShape) : (cappedWord x).length = x.1 := by
  rcases x with ⟨n, flip, tag⟩
  cases flip <;> simp [cappedWord]

private theorem normalWord_normal (n : ℕ) (tag : CapLabel) : NormalCap (normalWord n tag) := by
  rcases tag with ⟨s, a, b⟩ | (⟨s, a, b⟩ | ⟨a, b⟩)
  · exact .ordinary _ _
  · by_cases h : 3 ≤ n
    · simpa [normalWord, h] using NormalCap.one n s a b h
    · simpa [normalWord, h] using NormalCap.ordinary n ⟨0, a, b⟩
  · by_cases h : 4 ≤ n ∧ n % 3 = 1
    · simpa [normalWord, h] using NormalCap.two n a b h.1 h.2
    · simpa [normalWord, h] using NormalCap.ordinary n ⟨0, a, b⟩

private theorem normal_exists_label {w : Word} (h : NormalCap w) :
    ∃ tag, w = normalWord w.length tag := by
  cases h with
  | ordinary n e => exact ⟨.inl (e.phase, e.left, e.right), by cases e; simp [normalWord]⟩
  | one n ph a b h => exact ⟨.inr (.inl (ph, a, b)), by simp [normalWord, h]⟩
  | two n a b hn hm => exact ⟨.inr (.inr (a, b)), by simp [normalWord, hn, hm]⟩

private theorem cappedWord_reachable (x : ℕ × CapShape) : ReachableCap (cappedWord x) := by
  rcases x with ⟨n, flip, tag⟩
  cases flip
  · exact Or.inl (normalWord_normal n tag)
  · exact ReachableCap.reverse (Or.inl (normalWord_normal n tag))

private theorem reachable_exists_shape {w : Word} (h : ReachableCap w) :
    ∃ shape, w = cappedWord (w.length, shape) := by
  rcases h with h | h
  · obtain ⟨tag, h⟩ := normal_exists_label h
    exact ⟨(false, tag), h⟩
  · obtain ⟨tag, h⟩ := normal_exists_label h
    exact ⟨(true, tag), by simpa [cappedWord] using congrArg List.reverse h⟩

/-- The capped example has a finite shape family closed under all captures. -/
def cappedFamily : WordFamily CapShape where
  word := cappedWord
  length_word := cappedWord_length
  closed x p pair hp := by
    obtain ⟨ha, hb⟩ := reachableCap_fragments (cappedWord_reachable x) p hp
    obtain ⟨a, he₁⟩ := reachable_exists_shape ha
    obtain ⟨b, he₂⟩ := reachable_exists_shape hb
    exact ⟨a, b, he₁, he₂⟩

private theorem normalWord_step_edges (n : ℕ) (tag : CapLabel) (hn : 4 ≤ n) :
    ∃ L R : ℕ, ∃ e : Edges q L R, 1 ≤ L ∧ L ≤ 2 ∧ 1 ≤ R ∧ R ≤ 2 ∧
      normalWord n tag = decoratedPath n e ∧ normalWord (n + 6) tag = decoratedPath (n + 6) e := by
  rcases tag with ⟨s, a, b⟩ | (⟨s, a, b⟩ | ⟨a, b⟩)
  · exact ⟨1, 1, ordinaryEdges ⟨s, a, b⟩, by decide, by decide, by decide, by decide,
      (decoratedPath_ordinary _ _).symm, (decoratedPath_ordinary _ _).symm⟩
  · refine ⟨2, 1, oneEdges s a b, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · simpa [normalWord, show 3 ≤ n by omega] using (decoratedPath_one n s a b (by omega)).symm
    · simpa [normalWord, show 3 ≤ n + 6 by omega] using
        (decoratedPath_one (n + 6) s a b (by omega)).symm
  · by_cases h : n % 3 = 1
    · refine ⟨2, 2, twoEdges a b, by decide, by decide, by decide, by decide, ?_, ?_⟩
      · simpa [normalWord, hn, h] using (decoratedPath_two n a b hn).symm
      · simpa [normalWord, show 4 ≤ n + 6 by omega, show (n + 6) % 3 = 1 by omega] using
          (decoratedPath_two (n + 6) a b (by omega)).symm
    · refine ⟨1, 1, ordinaryEdges ⟨0, a, b⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
      · simpa [normalWord, h] using (decoratedPath_ordinary n ⟨0, a, b⟩).symm
      · simpa [normalWord, show ¬(n + 6) % 3 = 1 by omega] using
          (decoratedPath_ordinary (n + 6) ⟨0, a, b⟩).symm

private theorem reflectEdges_step {n L R : ℕ} (e : Edges q L R) (hn : L + R ≤ n) :
    reflectEdges (n + 6) e = reflectEdges n e := by
  have h : (e.phase.val + (n + 6 - L - R)) % 3 = (e.phase.val + (n - L - R)) % 3 := by omega
  simp [reflectEdges, h]

private theorem cappedWord_step_edges (n : ℕ) (shape : CapShape) (hn : 4 ≤ n) :
    ∃ L R : ℕ, ∃ e : Edges q L R, 1 ≤ L ∧ L ≤ 2 ∧ 1 ≤ R ∧ R ≤ 2 ∧
      cappedWord (n, shape) = decoratedPath n e ∧
      cappedWord (n + 6, shape) = decoratedPath (n + 6) e := by
  rcases shape with ⟨orientation, tag⟩
  obtain ⟨L, R, e, h₁, h₂, h₃, h₄, hword, hshift⟩ := normalWord_step_edges n tag hn
  cases orientation
  · exact ⟨L, R, e, h₁, h₂, h₃, h₄, hword, hshift⟩
  · refine ⟨R, L, reflectEdges n e, h₃, h₄, h₁, h₂, ?_, ?_⟩
    · change (normalWord n tag).reverse = _
      rw [hword, decoratedPath_reverse _ (by omega)]
    · change (normalWord (n + 6) tag).reverse = _
      rw [hshift, decoratedPath_reverse _ (by omega), reflectEdges_step _ (by omega)]

/-- The proposal that keeps two stones at each end and adds one up per six cells. -/
abbrev cappedProposal := decoratedProposal 2 28 6 up

/-- The capped model has an affine window starting at length 62. -/
def cappedWindow : Window cappedFamily.system (cappedProposal ∘ cappedFamily.word) where
  threshold := 62
  period := 6
  period_pos := by decide
  step := up
  label_shift n shape hn := by
    obtain ⟨L, R, e, h₁, h₂, h₃, h₄, hword, hshift⟩ := cappedWord_step_edges n shape (by omega)
    change cappedProposal (cappedWord (n + 6, shape)) = cappedProposal (cappedWord (n, shape)) + up
    rw [hword, hshift]
    exact decoratedProposal_step _ (by omega) h₄ (by decide) (by decide) (by omega) up
  option_shift n shape hn := by
    intro p g
    rw [Cut.options_translate, WordFamily.system_options, WordFamily.system_options, List.mem_map]
    obtain ⟨L, R, e, h₁, h₂, h₃, h₄, hword, hshift⟩ := cappedWord_step_edges n shape (by omega)
    change g ∈ optionValues cappedProposal (cappedWord (n + 6, shape)) _ ↔
      ∃ z ∈ optionValues cappedProposal (cappedWord (n, shape)) _, z + up = g
    rw [hword, hshift]
    rw [decorated_options_shift (T := 28) (d := 6) h₁ h₃ (by omega) (by decide) hn
      cappedProposal up (fun m f hm =>
        decoratedProposal_step f (by omega) h₄ (by decide) (by decide) hm up)]
    simp only [eq_comm (a := g)]

/-- The affine proposal gains up from length 28 throughout the family. -/
theorem cappedProposal_step (n : ℕ) (shape : CapShape) (hn : 28 ≤ n) :
    cappedProposal (cappedWord (n + 6, shape)) = cappedProposal (cappedWord (n, shape)) + up := by
  obtain ⟨L, R, e, h₁, h₂, h₃, h₄, hword, hshift⟩ := cappedWord_step_edges n shape (by omega)
  rw [hword, hshift]
  exact decoratedProposal_step _ (by omega) h₄ (by decide) (by decide) hn up

end Xxoxxo.Decorated

end
