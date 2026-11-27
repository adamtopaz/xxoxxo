/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Graph
public import Mathlib.Data.Finset.Preimage

/-! # Saturation of indistinguishable pendant leaves -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

variable {V U W : Type}

/-- Attach a set of pendant vertices to one vertex of the base graph. -/
def pendantGraph (G : SimpleGraph V) (hub : V) (U : Type) : SimpleGraph (V ⊕ U) where
  Adj
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr _ => i = hub
    | .inr _, .inl j => j = hub
    | .inr _, .inr _ => False
  symm := ⟨by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

/-- The occupied vertices of the base, with the pendant vertices filtered out. -/
def baseOccupied (x : Position (V ⊕ U)) : Finset V :=
  x.occupied.preimage Sum.inl Sum.inl_injective.injOn

@[simp] theorem mem_baseOccupied (x : Position (V ⊕ U)) (v : V) :
    v ∈ baseOccupied x ↔ Sum.inl v ∈ x.occupied :=
  Finset.mem_preimage

/-- Occupied pendant vertices of one color. -/
def leafSet (x : Position (V ⊕ U)) (c : Stone) : Finset (V ⊕ U) := by
  classical
  exact x.occupied.filter fun v => match v with | .inl _ => False | .inr _ => x.color v = c

@[simp] theorem inl_notMem_leafSet (x : Position (V ⊕ U)) (c : Stone) (v : V) :
    Sum.inl v ∉ leafSet x c := by simp [leafSet]

@[simp] theorem inr_mem_leafSet (x : Position (V ⊕ U)) (c : Stone) (u : U) :
    Sum.inr u ∈ leafSet x c ↔ Sum.inr u ∈ x.occupied ∧ x.color (.inr u) = c := by
  simp [leafSet]

/-- The number of occupied leaves of color c. -/
def leafCount (x : Position (V ⊕ U)) (c : Stone) : ℕ := (leafSet x c).card

/-- Count just the occupied base neighbors of the hub. -/
def externalDegree (G : SimpleGraph V) (hub : V) (x : Position (V ⊕ U)) : ℕ := by
  classical
  exact ((baseOccupied x).filter (G.Adj hub)).card

/-- A differing hub color costs one additional representative. -/
def extraLeaf (x : Position (V ⊕ U)) (hub : V) (c : Stone) : ℕ :=
  if x.color (.inl hub) = c then 0 else 1

/-- Enough same-color leaves to couple all captures at an occupied hub. -/
def Saturated (G : SimpleGraph V) (hub : V) (c : Stone) (x : Position (V ⊕ U)) : Prop :=
  hub ∈ baseOccupied x →
    leafCount x c.other + externalDegree G hub x + extraLeaf x hub c ≤ leafCount x c

/-- The base position agrees, and the two pendant stocks agree up to saturation. -/
structure PendantAgreement (G : SimpleGraph V) (hub : V) (c : Stone)
    (x : Position (V ⊕ U)) (y : Position (V ⊕ W)) : Prop where
  base : baseOccupied x = baseOccupied y
  color : ∀ v : V, x.color (.inl v) = y.color (.inl v)
  opposite : hub ∈ baseOccupied x → leafCount x c.other = leafCount y c.other
  saturated_left : Saturated G hub c x
  saturated_right : Saturated G hub c y

namespace PendantAgreement

variable {G : SimpleGraph V} {hub : V} {c : Stone}
variable {x : Position (V ⊕ U)} {y : Position (V ⊕ W)}

theorem symm (h : PendantAgreement G hub c x y) : PendantAgreement G hub c y x :=
  ⟨h.base.symm, fun v => (h.color v).symm, fun hv => (h.opposite (h.base.symm ▸ hv)).symm,
    h.saturated_right, h.saturated_left⟩

private theorem other_of_ne (p c : Stone) (h : p ≠ c) : p = c.other := by
  cases p <;> cases c <;> simp_all [Stone.other]

private theorem match_leaf (h : PendantAgreement G hub c x y) (u : U)
    (hh : hub ∈ baseOccupied x) (hu : Sum.inr u ∈ x.occupied)
    (hne : x.color (.inr u) ≠ x.color (.inl hub)) :
    ∃ v : W, Sum.inr v ∈ y.occupied ∧ y.color (.inr v) = x.color (.inr u) := by
  let p := x.color (.inr u)
  have hpos : 0 < leafCount x p :=
    Finset.card_pos.mpr ⟨.inr u, (inr_mem_leafSet ..).mpr ⟨hu, rfl⟩⟩
  have hy : hub ∈ baseOccupied y := h.base ▸ hh
  have hp : 0 < leafCount y p := by
    by_cases he : p = c
    · have hx : y.color (.inl hub) ≠ c := by
        rw [← h.color hub, ← he]
        exact Ne.symm hne
      have hs := h.saturated_right hy
      simp only [extraLeaf, hx, ite_false] at hs
      rw [he]
      omega
    · have he' := other_of_ne p c he
      rw [he', ← h.opposite hh, ← he']
      exact hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
  rcases v with v | v
  · exact (inl_notMem_leafSet _ _ _ hv).elim
  · exact ⟨v, (inr_mem_leafSet ..).mp hv⟩

end PendantAgreement

variable [DecidableEq V] [DecidableEq U] [DecidableEq W]

private theorem base_capture_base (x : Position (V ⊕ U)) (p : Stone) (s : V) (t : V ⊕ U) :
    baseOccupied (capture x p (.inl s) t) = (baseOccupied x).erase s := by
  ext v
  simp [capture]

private theorem base_capture_leaf (x : Position (V ⊕ U)) (p : Stone) (s : U) (t : V ⊕ U) :
    baseOccupied (capture x p (.inr s) t) = baseOccupied x := by
  ext v
  simp [capture]

private theorem base_color_capture_base (x : Position (V ⊕ U)) (p : Stone) (s : V ⊕ U)
    (t v : V) :
    (capture x p s (.inl t)).color (.inl v) =
      Function.update (fun j : V => x.color (.inl j)) t p v := by
  by_cases h : v = t <;> simp [capture, Function.update, h]

private theorem base_color_capture_leaf (x : Position (V ⊕ U)) (p : Stone) (s : V ⊕ U)
    (t : U) (v : V) :
    (capture x p s (.inr t)).color (.inl v) = x.color (.inl v) := by
  simp [capture, Function.update]

private theorem leafSet_capture_base_target (x : Position (V ⊕ U)) (p c : Stone)
    (s : V ⊕ U) (t : V) :
    leafSet (capture x p s (.inl t)) c = (leafSet x c).erase s := by
  ext v
  rcases v with v | v
  · simp
  · simp [capture, Function.update, and_assoc]

private theorem leafCount_capture_base (x : Position (V ⊕ U)) (p c : Stone) (s t : V) :
    leafCount (capture x p (.inl s) (.inl t)) c = leafCount x c := by
  unfold leafCount
  rw [leafSet_capture_base_target, Finset.erase_eq_of_notMem (inl_notMem_leafSet x c s)]

private theorem leafCount_capture_leaf (x : Position (V ⊕ U)) (p c : Stone)
    (s : U) (t : V) (hs : Sum.inr s ∈ x.occupied) :
    leafCount (capture x p (.inr s) (.inl t)) c =
      leafCount x c - if x.color (.inr s) = c then 1 else 0 := by
  unfold leafCount
  rw [leafSet_capture_base_target]
  by_cases h : x.color (.inr s) = c
  · rw [ite_eq_left h, Finset.card_erase_of_mem ((inr_mem_leafSet ..).mpr ⟨hs, h⟩)]
  · rw [ite_eq_right h, Nat.sub_zero, Finset.erase_eq_of_notMem]
    simpa [hs] using h

open scoped Classical in
private theorem degree_capture_base (G : SimpleGraph V) (hub : V) (x : Position (V ⊕ U))
    (p : Stone) (s t : V) :
    externalDegree G hub (capture x p (.inl s) (.inl t)) =
      externalDegree G hub x - if s ∈ baseOccupied x ∧ G.Adj hub s then 1 else 0 := by
  classical
  unfold externalDegree
  rw [base_capture_base, Finset.filter_erase]
  by_cases h : s ∈ baseOccupied x ∧ G.Adj hub s
  · rw [ite_eq_left h, Finset.card_erase_of_mem (Finset.mem_filter.mpr h)]
  · rw [ite_eq_right h, Nat.sub_zero, Finset.erase_eq_of_notMem]
    simpa only [Finset.mem_filter] using h

private theorem degree_capture_leaf (G : SimpleGraph V) (hub : V) (x : Position (V ⊕ U))
    (p : Stone) (s : U) (t : V) :
    externalDegree G hub (capture x p (.inr s) (.inl t)) = externalDegree G hub x := by
  unfold externalDegree
  rw [base_capture_leaf]

private theorem saturated_after_base {G : SimpleGraph V} {hub s t : V} {c p : Stone}
    {x : Position (V ⊕ U)} (hc : Saturated G hub c x)
    (h : Legal (pendantGraph G hub U) x p (.inl s) (.inl t)) :
    Saturated G hub c (capture x p (.inl s) (.inl t)) := by
  classical
  intro hl
  rw [base_capture_base] at hl
  have hb := hc (Finset.mem_of_mem_erase hl)
  have hp : s ∈ baseOccupied x := (mem_baseOccupied ..).mpr h.1
  unfold extraLeaf at hb
  unfold extraLeaf
  rw [base_color_capture_base, leafCount_capture_base, leafCount_capture_base,
    degree_capture_base]
  by_cases ht : hub = t
  · subst t
    have hst : G.Adj s hub := h.2.2.1
    have hpos : 0 < externalDegree G hub x := by
      unfold externalDegree
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hp, hst.symm⟩⟩
    simp only [Function.update_self, hp, hst.symm, true_and, ite_true]
    split <;> split at hb <;> omega
  · rw [Function.update_of_ne ht]
    have hd (n : ℕ) : externalDegree G hub x - n ≤ externalDegree G hub x := Nat.sub_le _ _
    have ha := hd (if s ∈ baseOccupied x ∧ G.Adj hub s then 1 else 0)
    omega

private theorem saturated_after_leaf {G : SimpleGraph V} {hub : V} {s : U} {c p : Stone}
    {x : Position (V ⊕ U)} (hc : Saturated G hub c x)
    (h : Legal (pendantGraph G hub U) x p (.inr s) (.inl hub)) :
    Saturated G hub c (capture x p (.inr s) (.inl hub)) := by
  intro hl
  rw [base_capture_leaf] at hl
  have hb := hc hl
  have hpos : 0 < leafCount x p :=
    Finset.card_pos.mpr ⟨.inr s, (inr_mem_leafSet ..).mpr ⟨h.1, h.2.2.2.1⟩⟩
  unfold extraLeaf at hb
  unfold extraLeaf
  rw [base_color_capture_base, Function.update_self, leafCount_capture_leaf _ _ _ _ _ h.1,
    leafCount_capture_leaf _ _ _ _ _ h.1, degree_capture_leaf, h.2.2.2.1]
  have hh : x.color (Sum.inl hub) = p.other := h.2.2.2.2
  cases p <;> cases c <;> simp [hh, Stone.other] at hb ⊢ <;> omega

namespace PendantAgreement

variable {G : SimpleGraph V} {hub : V} {c : Stone}
variable {x : Position (V ⊕ U)} {y : Position (V ⊕ W)}

private theorem after_base (h : PendantAgreement G hub c x y) {p : Stone} {s t : V}
    (hx : Legal (pendantGraph G hub U) x p (.inl s) (.inl t))
    (hy : Legal (pendantGraph G hub W) y p (.inl s) (.inl t)) :
    PendantAgreement G hub c (capture x p (.inl s) (.inl t)) (capture y p (.inl s) (.inl t)) := by
  refine ⟨?_, ?_, ?_, saturated_after_base h.saturated_left hx,
    saturated_after_base h.saturated_right hy⟩
  · rw [base_capture_base, base_capture_base, h.base]
  · intro v
    rw [base_color_capture_base, base_color_capture_base, funext h.color]
  · intro hl
    rw [base_capture_base] at hl
    rw [leafCount_capture_base, leafCount_capture_base,
      h.opposite (Finset.mem_of_mem_erase hl)]

private theorem after_leaf (h : PendantAgreement G hub c x y) {p : Stone} {s : U} {t : W}
    (hx : Legal (pendantGraph G hub U) x p (.inr s) (.inl hub))
    (hy : Legal (pendantGraph G hub W) y p (.inr t) (.inl hub)) :
    PendantAgreement G hub c (capture x p (.inr s) (.inl hub))
      (capture y p (.inr t) (.inl hub)) := by
  refine ⟨?_, ?_, ?_, saturated_after_leaf h.saturated_left hx,
    saturated_after_leaf h.saturated_right hy⟩
  · rw [base_capture_leaf, base_capture_leaf, h.base]
  · intro v
    rw [base_color_capture_base, base_color_capture_base, funext h.color]
  · intro hl
    rw [base_capture_leaf] at hl
    rw [leafCount_capture_leaf _ _ _ _ _ hx.1, leafCount_capture_leaf _ _ _ _ _ hy.1,
      hx.2.2.2.1, hy.2.2.2.1, h.opposite hl]

/-- A capture has a counterpart with the same base effect and compatible stocks. -/
theorem match_capture (h : PendantAgreement G hub c x y) {p : Stone} {s t : V ⊕ U}
    (hx : Legal (pendantGraph G hub U) x p s t) :
    ∃ s' t', Legal (pendantGraph G hub W) y p s' t' ∧
      PendantAgreement G hub c (capture x p s t) (capture y p s' t') := by
  have hocc (v : V) : Sum.inl v ∈ x.occupied ↔ Sum.inl v ∈ y.occupied := by
    rw [← mem_baseOccupied, h.base, mem_baseOccupied]
  rcases s with s | s <;> rcases t with t | t
  · have hy : Legal (pendantGraph G hub W) y p (.inl s) (.inl t) :=
      ⟨(hocc s).mp hx.1, (hocc t).mp hx.2.1, hx.2.2.1,
        (h.color s).symm.trans hx.2.2.2.1, (h.color t).symm.trans hx.2.2.2.2⟩
    exact ⟨_, _, hy, h.after_base hx hy⟩
  · have he : s = hub := hx.2.2.1
    subst s
    have hne : x.color (.inr t) ≠ x.color (.inl hub) := by
      rw [hx.2.2.2.1, hx.2.2.2.2]
      exact Stone.other_ne_self p
    obtain ⟨t', ht', hc⟩ := h.match_leaf t ((mem_baseOccupied ..).mpr hx.1) hx.2.1 hne
    have hy : Legal (pendantGraph G hub W) y p (.inl hub) (.inr t') :=
      ⟨(hocc hub).mp hx.1, ht', rfl, (h.color hub).symm.trans hx.2.2.2.1,
        hc.trans hx.2.2.2.2⟩
    refine ⟨_, _, hy, ?_, ?_, ?_, ?_, ?_⟩
    · rw [base_capture_base, base_capture_base, h.base]
    · intro v
      rw [base_color_capture_leaf, base_color_capture_leaf, h.color]
    · intro hl
      rw [base_capture_base] at hl
      exact (Finset.notMem_erase _ _ hl).elim
    · intro hl
      rw [base_capture_base] at hl
      exact (Finset.notMem_erase _ _ hl).elim
    · intro hl
      rw [base_capture_base] at hl
      exact (Finset.notMem_erase _ _ hl).elim
  · have he : t = hub := hx.2.2.1
    subst t
    have hne : x.color (.inr s) ≠ x.color (.inl hub) := by
      rw [hx.2.2.2.1, hx.2.2.2.2]
      exact (Stone.other_ne_self p).symm
    obtain ⟨s', hs', hc⟩ := h.match_leaf s ((mem_baseOccupied ..).mpr hx.2.1) hx.1 hne
    have hy : Legal (pendantGraph G hub W) y p (.inr s') (.inl hub) :=
      ⟨hs', (hocc hub).mp hx.2.1, rfl, hc.trans hx.2.2.2.1,
        (h.color hub).symm.trans hx.2.2.2.2⟩
    exact ⟨_, _, hy, h.after_leaf hx hy⟩
  · exact hx.2.2.1.elim

end PendantAgreement

/-- The value is unchanged when the number of equal-color leaves changes above saturation. -/
theorem pendant_saturation {G : SimpleGraph V} {hub : V} {c : Stone}
    {x : Position (V ⊕ U)} {y : Position (V ⊕ W)}
    (h : PendantAgreement G hub c x y) :
    value (pendantGraph G hub U) x = value (pendantGraph G hub W) y := by
  let measurePair (p : Position (V ⊕ U) × Position (V ⊕ W)) :=
    p.1.occupied.card + p.2.occupied.card
  suffices ∀ pair : Position (V ⊕ U) × Position (V ⊕ W),
      PendantAgreement G hub c pair.1 pair.2 →
        value (pendantGraph G hub U) pair.1 = value (pendantGraph G hub W) pair.2 from
    this (x, y) h
  intro pair
  induction pair using (measure measurePair).wf.induction with
  | h pair ih =>
    intro h
    rw [value_eq_gameFromOptions, value_eq_gameFromOptions]
    have ho (p : Stone) (g : Game.{0}) :
        g ∈ options (pendantGraph G hub U) pair.1 p ↔
          g ∈ options (pendantGraph G hub W) pair.2 p := by
      simp only [mem_options]
      constructor
      · rintro ⟨s, t, hs, rfl⟩
        obtain ⟨s', t', ht, hc⟩ := h.match_capture hs
        refine ⟨s', t', ht, ?_⟩
        exact ih (capture pair.1 p s t, capture pair.2 p s' t')
          (Nat.add_lt_add (capture_card_lt hs) (capture_card_lt ht)) hc
      · rintro ⟨s', t', ht, rfl⟩
        obtain ⟨s, t, hs, hc⟩ := h.symm.match_capture ht
        refine ⟨s, t, hs, ?_⟩
        exact (ih (capture pair.1 p s t, capture pair.2 p s' t')
          (Nat.add_lt_add (capture_card_lt hs) (capture_card_lt ht)) hc.symm).symm
    exact gameFromOptions_eq_of_mem_iff (ho .x) (ho .o)

end Xxoxxo.Robust

end
