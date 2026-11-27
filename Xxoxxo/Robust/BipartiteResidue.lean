/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # A conserved residue on bipartite Clobber boards

A capture changes the black-minus-white total by one in the mover's direction.
Weighting the two sides with opposite signs makes this change a multiple of three.
Completeness is needed only to deduce the shape of a terminal position.
-/

@[expose] public section

namespace Xxoxxo.Robust

open Finset

variable {V : Type} [DecidableEq V]

/-- Signed contribution of one board color. -/
def stoneSign : Stone → ℤ
  | .x => 1
  | .o => -1

/-- Weight the first and second parts of the bipartition with opposite signs. -/
def sideSign (a : Bool) : ℤ := if a then 1 else -1

/-- Total black stones minus white stones. -/
def imbalance (x : Position V) : ℤ := ∑ v ∈ x.occupied, stoneSign (x.color v)

/-- Signed difference of black-minus-white between the two parts. -/
def sideDifference (side : V → Bool) (x : Position V) : ℤ :=
  ∑ v ∈ x.occupied, sideSign (side v) * stoneSign (x.color v)

private theorem capture_weight (x : Position V) (w : V → ℤ) (p : Stone) (s t : V)
    (hs : s ∈ x.occupied) (ht : t ∈ x.occupied) (hne : s ≠ t) :
    (∑ v ∈ (capture x p s t).occupied, w v * stoneSign ((capture x p s t).color v)) =
      (∑ v ∈ x.occupied, w v * stoneSign (x.color v)) -
        w s * stoneSign (x.color s) + w t * (stoneSign p - stoneSign (x.color t)) := by
  let f (v : V) := w v * stoneSign (x.color v)
  let g (v : V) := w v * stoneSign ((capture x p s t).color v)
  have ht' : t ∈ x.occupied.erase s := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
  have he : (∑ v ∈ (x.occupied.erase s).erase t, g v) =
      ∑ v ∈ (x.occupied.erase s).erase t, f v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [f, g, capture, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have h₁ := Finset.sum_erase_add _ g ht'
  have h₂ := Finset.sum_erase_add _ f ht'
  have h₃ := Finset.sum_erase_add _ f hs
  rw [he] at h₁
  change ∑ v ∈ x.occupied.erase s, g v = _
  rw [← h₁, ← h₃, ← h₂]
  simp only [g, f, capture, Function.update_self]
  ring

theorem imbalance_capture {G : SimpleGraph V} {x : Position V} {p : Stone} {s t : V}
    (h : Legal G x p s t) : imbalance (capture x p s t) = imbalance x + stoneSign p := by
  obtain ⟨hs, ht, ha, hp, hq⟩ := h
  have he := capture_weight x (fun _ ↦ 1) p s t hs ht ha.ne
  simp only [one_mul] at he
  unfold imbalance
  rw [he, hp, hq]
  cases p <;> simp [Stone.other, stoneSign] <;> omega

/-- The signed side difference is conserved modulo three on every bipartite host. -/
theorem residue_capture {G : SimpleGraph V} (side : V → Bool)
    (bipartite : ∀ ⦃s t⦄, G.Adj s t → side s ≠ side t)
    {x : Position V} {p : Stone} {s t : V} (h : Legal G x p s t) :
    sideDifference side (capture x p s t) % 3 = sideDifference side x % 3 := by
  obtain ⟨hs, ht, ha, hp, hq⟩ := h
  have he := capture_weight x (sideSign ∘ side) p s t hs ht ha.ne
  have hd := bipartite ha
  change sideDifference side (capture x p s t) = sideDifference side x - _ + _ at he
  rw [he, hp, hq]
  cases h₁ : side s <;> cases h₂ : side t <;> cases p <;>
    simp [sideSign, stoneSign, Stone.other, h₁, h₂] at hd ⊢ <;> omega

/-- All possible cross-part adjacencies, for an arbitrary labeling of the vertices. -/
def completeBipartite (side : V → Bool) : SimpleGraph V where
  Adj s t := side s ≠ side t
  symm := ⟨fun _ _ h ↦ Ne.symm h⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Either player can capture precisely when a black-to-white capture exists. -/
def Playable (G : SimpleGraph V) (x : Position V) : Prop := ∃ s t, Legal G x .x s t

omit [DecidableEq V] in
theorem playable_iff {G : SimpleGraph V} {x : Position V} (p : Stone) :
    Playable G x ↔ ∃ s t, Legal G x p s t := by
  cases p with
  | x => rfl
  | o =>
    constructor <;> rintro ⟨s, t, h⟩ <;> exact ⟨t, s, h.other⟩

omit [DecidableEq V] in
/-- A terminal complete bipartite position with imbalance at most one has all
stones on one side, so its signed side difference agrees up to sign with its total. -/
theorem terminal_sideDifference (side : V → Bool) (x : Position V)
    (ht : ¬Playable (completeBipartite side) x) (hl : -1 ≤ imbalance x) (hu : imbalance x ≤ 1) :
    sideDifference side x = imbalance x ∨ sideDifference side x = -imbalance x := by
  classical
  have eq_color {a b : V} (ha : a ∈ x.occupied) (hb : b ∈ x.occupied) (hs : side a ≠ side b) :
      x.color a = x.color b := by
    by_contra hn
    apply ht
    cases h₁ : x.color a <;> cases h₂ : x.color b
    · exact (hn (h₁.trans h₂.symm)).elim
    · exact ⟨a, b, ha, hb, hs, h₁, h₂⟩
    · exact ⟨b, a, hb, ha, Ne.symm hs, h₂, h₁⟩
    · exact (hn (h₁.trans h₂.symm)).elim
  by_cases hs : ∀ a ∈ x.occupied, ∀ b ∈ x.occupied, side a = side b
  · by_cases ht' : ∀ a ∈ x.occupied, side a = true
    · left
      exact Finset.sum_congr rfl fun a ha ↦ by simp [sideSign, ht' a ha]
    · right
      push Not at ht'
      obtain ⟨a, ha, hfalse⟩ := ht'
      change _ = -∑ v ∈ x.occupied, stoneSign (x.color v)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [sideSign, hs b hb a ha, hfalse]
  · push Not at hs
    obtain ⟨a, ha, b, hb, hne⟩ := hs
    have heq := eq_color ha hb hne
    have hall (v : V) (hv : v ∈ x.occupied) : x.color v = x.color a := by
      by_cases h : side v = side a
      · exact (eq_color hv hb (h.symm ▸ hne)).trans heq.symm
      · exact eq_color hv ha h
    have hn : 1 < x.occupied.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h ↦ hne (h ▸ rfl)⟩
    have hm : imbalance x = (x.occupied.card : ℤ) * stoneSign (x.color a) := by
      unfold imbalance
      calc
        _ = ∑ _ ∈ x.occupied, stoneSign (x.color a) :=
          Finset.sum_congr rfl fun v hv ↦ congrArg stoneSign (hall v hv)
        _ = _ := by simp
    cases h : x.color a <;> simp [h, stoneSign] at hm <;> omega

end Xxoxxo.Robust
end
