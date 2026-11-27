/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ForkGraph
import Mathlib.Data.Fintype.EquivFin
import all Xxoxxo.Robust.GraphPath

/-! # Interpreting the symbolic fork captures on the actual graph -/

@[expose] public section

namespace Xxoxxo.Robust.ForkState

private noncomputable def leafOccupied {n k : ℕ} (x : Position (Fin n ⊕ Fin k)) : Finset (Fin k) :=
  x.occupied.preimage Sum.inr Sum.inr_injective.injOn

@[simp] private theorem mem_leafOccupied {n k : ℕ} (x : Position (Fin n ⊕ Fin k)) (j : Fin k) :
    j ∈ leafOccupied x ↔ Sum.inr j ∈ x.occupied :=
  Finset.mem_preimage

private theorem value_is_fork {n k : ℕ} (hn : 0 < n) (x : Position (Fin n ⊕ Fin k))
    (g : ForkState) (hbound : g.trunk.length ≤ n)
    (hocc : ∀ i : Fin n, Sum.inl i ∈ x.occupied ↔ i.val < g.trunk.length)
    (hcolor : ∀ (i : ℕ) (hi : i < g.trunk.length), x.color (.inl ⟨i, by omega⟩) = g.trunk[i])
    (hleaves : (leafOccupied x).card = g.leaves)
    (hcolors : ∀ i ∈ leafOccupied x, x.color (Sum.inr i) = g.leaf) :
    Robust.value (pendantGraph (pathGraph n) ⟨0, hn⟩ (Fin k)) x = g.graphValue := by
  classical
  let leaves : ↥(leafOccupied x) ≃ Fin g.leaves :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hleaves)
  let forward (i : ↥x.occupied) : g.Vertex :=
    match i with
    | ⟨.inl i, hi⟩ => .inl ⟨i.val, (hocc i).mp hi⟩
    | ⟨.inr i, hi⟩ => .inr (leaves ⟨i, (mem_leafOccupied x i).mpr hi⟩)
  let backward (v : g.Vertex) : ↥x.occupied :=
    match v with
    | .inl i => ⟨.inl ⟨i.val, i.isLt.trans_le hbound⟩, (hocc _).mpr i.isLt⟩
    | .inr i => ⟨.inr (leaves.symm i).val, (mem_leafOccupied x _).mp (leaves.symm i).property⟩
  let e : ↥x.occupied ≃ ↥g.position.occupied :=
    { toFun := fun i => ⟨forward i, Finset.mem_univ _⟩
      invFun := fun j => backward j.val
      left_inv := by
        rintro ⟨i | i, _⟩
        · rfl
        · simp only [forward, backward, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i | i, _⟩
        · rfl
        · apply Subtype.ext
          change Sum.inr (leaves (leaves.symm i)) = Sum.inr i
          rw [Equiv.apply_symm_apply] }
  apply value_congr e
  · rintro ⟨i | i, hi⟩
    · exact hcolor i.val ((hocc i).mp hi)
    · exact hcolors i ((mem_leafOccupied x _).mpr hi)
  · rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩
    · rfl
    · change (i = ⟨0, hn⟩) ↔ (⟨i.val, (hocc i).mp hi⟩ : Fin g.trunk.length) = g.hubVertex
      simp only [Fin.ext_iff, hubVertex]
    · change (j = ⟨0, hn⟩) ↔ (⟨j.val, (hocc j).mp hj⟩ : Fin g.trunk.length) = g.hubVertex
      simp only [Fin.ext_iff, hubVertex]
    · rfl

private theorem value_is_path {n k : ℕ} (hn : 0 < n) (x : Position (Fin n ⊕ Fin k))
    (w : Word) (a : ℕ) (hbound : a + w.length ≤ n)
    (hocc : ∀ i : Fin n, Sum.inl i ∈ x.occupied ↔ a ≤ i.val ∧ i.val < a + w.length)
    (hcolor : ∀ (j : ℕ) (hj : j < w.length), x.color (.inl ⟨a+j, by omega⟩) = w[j])
    (hno : ∀ i : Fin k, Sum.inr i ∉ x.occupied) :
    Robust.value (pendantGraph (pathGraph n) ⟨0, hn⟩ (Fin k)) x = Xxoxxo.value w := by
  let y : Position (Fin n) := ⟨baseOccupied x, fun i => x.color (.inl i)⟩
  have hy (i : Fin n) := (mem_baseOccupied x i).trans (hocc i)
  rw [← value_path w, ← value_path_interval y w a hbound hy hcolor]
  let e : ↥x.occupied ≃ ↥y.occupied :=
    { toFun := fun i => match i with
      | ⟨.inl i, hi⟩ => ⟨i, (mem_baseOccupied x i).mpr hi⟩
      | ⟨.inr i, hi⟩ => False.elim (hno i hi)
      invFun := fun i => ⟨.inl i.val, (mem_baseOccupied x i.val).mp i.property⟩
      left_inv := by rintro ⟨i | i, hi⟩; exacts [rfl, (hno i hi).elim]
      right_inv := fun _ => rfl }
  apply value_congr e
  · rintro ⟨i | i, hi⟩
    · rfl
    · exact (hno i hi).elim
  · rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩
    · rfl
    · exact (hno j hj).elim
    · exact (hno i hi).elim
    · exact (hno i hi).elim

private theorem value_is_zero {n k : ℕ} (hn : 0 < n) (x : Position (Fin n ⊕ Fin k))
    (hno : ∀ i : Fin n, Sum.inl i ∉ x.occupied) :
    Robust.value (pendantGraph (pathGraph n) ⟨0, hn⟩ (Fin k)) x = 0 := by
  apply value_zero_of_no_captures
  rintro p (s | s) (t | t) h
  · exact hno s h.1
  · exact hno s h.1
  · exact hno t h.2.1
  · exact h.2.2.1

private theorem left_color {w : Word} {p : Stone} {s : Fin w.length} {d : Direction}
    (ht : d.target s.val < w.length)
    (j : ℕ) (hj : j < (split w p s.val d).1.length) :
    (capture (pathPosition w) p s ⟨d.target s.val, ht⟩).color
      ⟨j, by have := (split_lengths (p := p) (d := d) s.isLt).1; omega⟩ =
    (split w p s.val d).1[j] := by
  have hj' : j < s.val := by rwa [(split_lengths (p := p) (d := d) s.isLt).1] at hj
  cases d
  · change Function.update (pathPosition w).color (⟨s.val-1, ht⟩ : Fin w.length) p ⟨j, _⟩ =
      ((w.take s.val).set (s.val-1) p)[j]
    rw [List.getElem_set hj]
    by_cases he : s.val-1 = j
    · rw [ite_eq_left he, show (⟨j, hj'.trans s.isLt⟩ : Fin w.length) = ⟨s.val-1, ht⟩
        from Fin.ext he.symm, Function.update_self]
    · rw [ite_eq_right he, Function.update_of_ne (fun h => he (congrArg Fin.val h).symm),
        List.getElem_take]
      rfl
  · change Function.update (pathPosition w).color (⟨s.val+1, ht⟩ : Fin w.length) p ⟨j, _⟩ =
      (w.take s.val)[j]
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact List.getElem_take.symm

private theorem right_color {w : Word} {p : Stone} {s : Fin w.length} {d : Direction}
    (ht : d.target s.val < w.length) (j : ℕ) (hj : j < (split w p s.val d).2.length) :
    (capture (pathPosition w) p s ⟨d.target s.val, ht⟩).color
      ⟨s.val+1+j, by have := (split_lengths (p := p) (d := d) s.isLt).2; omega⟩ =
    (split w p s.val d).2[j] := by
  cases d
  · change Function.update (pathPosition w).color (⟨s.val-1, ht⟩ : Fin w.length) p ⟨_, _⟩ =
      (w.drop (s.val+1))[j]
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact List.getElem_drop.symm
  · change Function.update (pathPosition w).color (⟨s.val+1, ht⟩ : Fin w.length) p ⟨_, _⟩ =
      ((w.drop (s.val+1)).set 0 p)[j]
    rw [List.getElem_set hj]
    by_cases he : j = 0
    · subst j
      rw [ite_eq_left rfl]
      exact Function.update_self ..
    · rw [ite_eq_right (Ne.symm he),
        Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
        List.getElem_drop]
      rfl

private theorem capture_trunk (f : ForkState) (p : Stone) (s : Fin f.trunk.length) (d : Direction)
    (ht : d.target s.val < f.trunk.length)
    (part : Option ForkState) (hA : match part with
      | none => (split f.trunk p s.val d).1 = []
      | some g => (split f.trunk p s.val d).1 = g.trunk ∧ g.leaves = f.leaves ∧ g.leaf = f.leaf) :
    Robust.value f.graph (capture f.position p (.inl s) (.inl ⟨d.target s.val, ht⟩)) =
      evaluateMove graphValue (part, (split f.trunk p s.val d).2) := by
  classical
  let t : Fin f.trunk.length := ⟨d.target s.val, ht⟩
  let x := capture f.position p (.inl s) (.inl t)
  let A := (Finset.univ : Finset f.Vertex).filter fun i => match i with
    | .inl i => i.val < s.val
    | .inr _ => True
  let B := (Finset.univ : Finset f.Vertex).filter fun i => match i with
    | .inl i => s.val < i.val
    | .inr _ => False
  have ho (i : Fin f.trunk.length) : Sum.inl i ∈ x.occupied ↔ i ≠ s := by
    simp [x, capture, position]
  have hal (i : Fin f.trunk.length) : Sum.inl i ∈ A ↔ i.val < s.val := by simp [A]
  have hbl (i : Fin f.trunk.length) : Sum.inl i ∈ B ↔ s.val < i.val := by simp [B]
  have har (i : Fin f.leaves) : Sum.inr i ∈ A := by simp [A]
  have hbr (i : Fin f.leaves) : Sum.inr i ∉ B := by simp [B]
  have hx (i : Fin f.leaves) : Sum.inr i ∈ x.occupied := by simp [x, capture, position]
  have hlc (j : Fin f.trunk.length) :
      x.color (.inl j) = (capture (pathPosition f.trunk) p s t).color j := by
    by_cases h : j = t <;> simp [x, capture, position, pathPosition, Function.update, h]
  have hrc (j : Fin f.leaves) : x.color (.inr j) = f.leaf := by
    simp [x, capture, position]
  change Robust.value f.graph x = _
  have hcover : A ∪ B = x.occupied := by
    ext i
    rcases i with i | i
    · simp only [Finset.mem_union, hal, hbl, ho, ne_eq, Fin.ext_iff]
      omega
    · simp [har, hx]
  have hdisj : Disjoint A B := by
    simp only [Finset.disjoint_left]
    rintro (i | i) hi hj
    · have := (hal i).mp hi
      have := (hbl i).mp hj
      omega
    · exact hbr i hj
  have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ f.graph.Adj a b := by
    rintro (i | i) hi (j | j) hj h
    · have := (hal i).mp hi
      have := (hbl j).mp hj
      change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
      omega
    · exact hbr j hj
    · have := (hbl j).mp hj
      change j = f.hubVertex at h
      rw [h] at this
      exact (Nat.not_lt_zero _ this)
    · exact hbr j hj
  obtain ⟨hlenA, hlenB⟩ := split_lengths (p := p) (d := d) s.isLt
  have hAocc (i : Fin f.trunk.length) : Sum.inl i ∈ (restrict x A).occupied ↔ i.val < s.val := by
    simp only [restrict, Finset.mem_inter, ho, hal, ne_eq, Fin.ext_iff]
    omega
  have hpath : Robust.value f.graph (restrict x B) = Xxoxxo.value (split f.trunk p s.val d).2 := by
    apply value_is_path (a := s.val+1) (hbound := by have := s.isLt; omega)
    · intro i
      simp only [restrict, Finset.mem_inter, ho, hbl, ne_eq, Fin.ext_iff, hlenB]
      have := i.isLt
      have := s.isLt
      omega
    · intro j hj
      exact (hlc _).trans (right_color ht j hj)
    · intro i
      simp [restrict, hbr]
  rw [value_eq_add_restrict _ x A B hcover hdisj hsep, hpath]
  cases part with
  | none =>
    have hs : s.val = 0 := by rw [← hlenA, hA]; rfl
    have hz : Robust.value f.graph (restrict x A) = 0 :=
      value_is_zero _ _ (fun i hi => Nat.not_lt_zero _ (hs ▸ (hAocc i).mp hi))
    rw [hz]
    rfl
  | some g =>
    obtain ⟨hw, hcount, hleaf⟩ := hA
    have hlen : g.trunk.length = s.val := hw ▸ hlenA
    have hv : Robust.value f.graph (restrict x A) = g.graphValue := by
      apply value_is_fork (hbound := hlen ▸ s.isLt.le)
      · intro i
        rw [hAocc, hlen]
      · intro j hj
        have hj' : j < (split f.trunk p s.val d).1.length := by simpa only [hw] using hj
        apply (hlc _).trans
        apply Option.some.inj
        calc
          _ = some ((split f.trunk p s.val d).1[j]'hj') := congrArg some (left_color ht j hj')
          _ = (split f.trunk p s.val d).1[j]? := (List.getElem?_eq_getElem hj').symm
          _ = g.trunk[j]? := by rw [hw]
          _ = _ := List.getElem?_eq_getElem hj
      · have he : leafOccupied (restrict x A) = Finset.univ := by
          ext i
          simp [restrict, hx, har]
        rw [he, Finset.card_univ, Fintype.card_fin, hcount]
      · intro i _
        exact (hrc i).trans hleaf.symm
    rw [hv]
    rfl

private theorem capture_leaf_source (f : ForkState) (i : Fin f.leaves) :
    Robust.value f.graph (capture f.position f.leaf (.inr i) (.inl f.hubVertex)) =
      ({f with leaves := f.leaves - 1, hub := f.leaf} : ForkState).graphValue := by
  classical
  let g : ForkState := {f with leaves := f.leaves-1, hub := f.leaf}
  let x := capture f.position f.leaf (.inr i) (.inl f.hubVertex)
  have hlen : g.trunk.length = f.trunk.length := rfl
  apply value_is_fork (g := g) (hbound := hlen.le)
  · intro j
    simp [capture, position, hlen, j.isLt]
  · intro j hj
    change Function.update f.position.color (.inl f.hubVertex) f.leaf (.inl ⟨j, _⟩) =
      (f.leaf :: f.stem)[j]
    cases j with
    | zero =>
      rw [show (⟨0, _⟩ : Fin f.trunk.length) = f.hubVertex from rfl, Function.update_self]
      rfl
    | succ j =>
      have h : (⟨j+1, hj⟩ : Fin f.trunk.length) ≠ f.hubVertex := fun he => by
        have := congrArg Fin.val he
        change j+1 = 0 at this
        omega
      rw [Function.update_of_ne (fun he => h (Sum.inl_injective he))]
      rfl
  · have he : leafOccupied x = (Finset.univ : Finset (Fin f.leaves)).erase i := by
      ext j
      simp [x, capture, position]
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro j _
    simp [capture, position, g]

private theorem capture_leaf_target (f : ForkState) (i : Fin f.leaves) :
    Robust.value f.graph (capture f.position f.hub (.inl f.hubVertex) (.inr i)) =
      Xxoxxo.value f.stem := by
  classical
  let x := capture f.position f.hub (.inl f.hubVertex) (.inr i)
  let A := (Finset.univ : Finset f.Vertex).filter fun v => match v with
    | .inl _ => False
    | .inr _ => True
  let B := (Finset.univ : Finset f.Vertex).filter fun v => match v with
    | .inl j => 0 < j.val
    | .inr _ => False
  have ho (j : Fin f.trunk.length) : Sum.inl j ∈ x.occupied ↔ 0 < j.val := by
    simp [x, capture, position, Fin.ext_iff, hubVertex, Nat.pos_iff_ne_zero]
  have hxr (j : Fin f.leaves) : Sum.inr j ∈ x.occupied := by simp [x, capture, position]
  have hcover : A ∪ B = x.occupied := by
    ext j
    rcases j with j | j <;> simp [A, B, ho, hxr]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro (j | j) hj h
    · simp [A] at hj
    · simp [B] at h
  have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ f.graph.Adj a b := by
    rintro (a | a) ha (b | b) hb h
    · simp [A] at ha
    · simp [A] at ha
    · change b = f.hubVertex at h
      subst b
      simp [B, hubVertex] at hb
    · exact h
  change Robust.value f.graph x = _
  rw [value_eq_add_restrict _ x A B hcover hdisj hsep]
  have hz : Robust.value f.graph (restrict x A) = 0 :=
    value_is_zero _ _ (by intro j; simp [restrict, A])
  rw [hz, zero_add]
  apply value_is_path (a := 1) (hbound := by simp [trunk, Nat.add_comm])
  · intro j
    have hj := j.isLt
    simp only [trunk, List.length_cons] at hj
    simp only [restrict, Finset.mem_inter, ho, B, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j hj
    change Function.update f.position.color (.inr i) f.hub (.inl ⟨1+j, _⟩) = f.stem[j]
    rw [Function.update_of_ne (Sum.inl_ne_inr)]
    have hj' : 1+j < f.trunk.length := by simpa [trunk, Nat.add_comm] using Nat.succ_lt_succ hj
    change f.trunk[1+j]'hj' = f.stem[j]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    rw [Nat.add_comm]
    rfl
  · intro j
    simp [restrict, B]

private theorem stone_ne_of_other {p a : Stone} (h : a = p.other) : a ≠ p :=
  h ▸ Stone.other_ne_self p

private theorem stone_other_of_ne {p a : Stone} (h : a ≠ p) : a = p.other := by
  cases a <;> cases p <;> simp_all [Stone.other]

private theorem trunk_legal_stem {f : ForkState} {p : Stone} {i : ℕ} {d : Direction}
    (h : d = .left → 0 < i) :
    Xxoxxo.Legal f.trunk p (i+1) d ↔ Xxoxxo.Legal f.stem p i d := by
  have he : d.target (i+1) = d.target i + 1 := by
    cases d
    · have := h rfl
      simp [Direction.target]
      omega
    · rfl
  rw [Xxoxxo.Legal, Xxoxxo.Legal, he]
  simp only [trunk, List.getElem?_cons_succ]
  exact ⟨fun ⟨ha, _, hc⟩ => ⟨ha, h, hc⟩, fun ⟨ha, _, hc⟩ => ⟨ha, fun _ => by omega, hc⟩⟩

private theorem trunk_split_stem {f : ForkState} {p : Stone} {i : ℕ} {d : Direction}
    (h : d = .left → 0 < i) :
    split f.trunk p (i+1) d =
      (f.hub :: (split f.stem p i d).1, (split f.stem p i d).2) := by
  cases d
  · have hf : i - 1 + 1 = i := by have := h rfl; omega
    simp only [trunk, split, Nat.add_sub_cancel, List.take_succ_cons, List.drop_succ_cons]
    rw [show ∀ l : Word, (f.hub :: l).set i p = f.hub :: l.set (i-1) p from
      fun l => calc
        (f.hub :: l).set i p = (f.hub :: l).set (i-1+1) p := by rw [hf]
        _ = _ := rfl]
  · rfl

private theorem trunk_capture_stem (f : ForkState) (p : Stone) (i : Fin f.stem.length)
    (d : Direction) (h : Xxoxxo.Legal f.stem p i.val d) :
    ∃ (s t : Fin f.trunk.length), s.val = i.val+1 ∧ t.val = d.target s.val ∧
      Robust.Legal f.graph f.position p (.inl s) (.inl t) ∧
      Robust.value f.graph (capture f.position p (.inl s) (.inl t)) =
        evaluateMove graphValue (some {f with stem := (split f.stem p i.val d).1},
          (split f.stem p i.val d).2) := by
  let s : Fin f.trunk.length := ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
  have hlegal : Xxoxxo.Legal f.trunk p s.val d := (trunk_legal_stem h.2.1).mpr h
  have ht : d.target s.val < f.trunk.length := by
    by_contra! hh
    have he := hlegal.2.2
    rw [List.getElem?_eq_none hh] at he
    cases he
  let t : Fin f.trunk.length := ⟨d.target s.val, ht⟩
  refine ⟨s, t, rfl, rfl, ?_, ?_⟩
  · exact ⟨Finset.mem_univ _, Finset.mem_univ _, ((path_legal s d ht).mpr hlegal).2.2⟩
  · have he := trunk_split_stem (f := f) (p := p) h.2.1
    have ha := capture_trunk f p s d ht (some {f with stem := (split f.stem p i.val d).1})
      ⟨congrArg Prod.fst he, rfl, rfl⟩
    have hright := congrArg Prod.snd he
    exact ha.trans (congrArg (fun w => evaluateMove graphValue
      (some {f with stem := (split f.stem p i.val d).1}, w)) hright)

private theorem capture_hub_source (leaves : ℕ) (leaf hub c : Stone) (tail : Word) :
    let f : ForkState := ⟨leaves, leaf, hub, c :: tail⟩
    Robust.value f.graph (capture f.position hub (.inl f.hubVertex)
      (.inl ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)) =
      evaluateMove graphValue (none, hub :: tail) := by
  intro f
  exact capture_trunk f hub f.hubVertex .right
    (Nat.succ_lt_succ (Nat.zero_lt_succ _)) none rfl

private theorem capture_hub_target (leaves : ℕ) (leaf hub c : Stone) (tail : Word) :
    let f : ForkState := ⟨leaves, leaf, hub, c :: tail⟩
    Robust.value f.graph (capture f.position c (.inl ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)
      (.inl f.hubVertex)) =
      evaluateMove graphValue (some {f with hub := c, stem := []}, tail) := by
  intro f
  exact capture_trunk f c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ .left
    (Nat.zero_lt_succ _) (some {f with hub := c, stem := []}) ⟨rfl, rfl, rfl⟩

private theorem graph_of_hub_source {f : ForkState} {p : Stone} {t : Fin f.trunk.length}
    (h : Robust.Legal f.graph f.position p (.inl f.hubVertex) (.inl t)) :
    ∃ m ∈ f.hubMoves p, Robust.value f.graph (capture f.position p (.inl f.hubVertex) (.inl t)) =
      evaluateMove graphValue m := by
  have ht : t.val = 1 := by
    have he := h.2.2.1
    change 0 + 1 = t.val ∨ t.val + 1 = 0 at he
    omega
  have hp : f.hub = p := h.2.2.2.1
  subst p
  rcases f with ⟨leaves, leaf, hub, stem⟩
  cases stem with
  | nil =>
    have hlt := t.isLt
    change t.val < 1 at hlt
    omega
  | cons c tail =>
    have he : t = ⟨1, by simp [trunk]⟩ := Fin.ext ht
    subst t
    have hc : c = hub.other := h.2.2.2.2
    refine ⟨(none, hub::tail), ?_, capture_hub_source leaves leaf hub c tail⟩
    simp [hubMoves, Ne.symm (stone_ne_of_other hc)]

private theorem graph_of_hub_target {f : ForkState} {p : Stone} {s : Fin f.trunk.length}
    (h : Robust.Legal f.graph f.position p (.inl s) (.inl f.hubVertex)) :
    ∃ m ∈ f.hubMoves p, Robust.value f.graph (capture f.position p (.inl s) (.inl f.hubVertex)) =
      evaluateMove graphValue m := by
  have hs : s.val = 1 := by
    have he := h.2.2.1
    change s.val + 1 = 0 ∨ 0 + 1 = s.val at he
    omega
  rcases f with ⟨leaves, leaf, hub, stem⟩
  cases stem with
  | nil =>
    have hlt := s.isLt
    change s.val < 1 at hlt
    omega
  | cons c tail =>
    have he : s = ⟨1, by simp [trunk]⟩ := Fin.ext hs
    subst s
    have hp : c = p := h.2.2.2.1
    subst p
    have hc : hub = c.other := h.2.2.2.2
    refine ⟨(some ⟨leaves, leaf, c, []⟩, tail), ?_, capture_hub_target leaves leaf hub c tail⟩
    simp [hubMoves, stone_ne_of_other hc, Ne.symm (stone_ne_of_other hc)]

private theorem graph_of_stem_capture {f : ForkState} {p : Stone} {s t : Fin f.trunk.length}
    (hs : s ≠ f.hubVertex) (ht : t ≠ f.hubVertex)
    (h : Robust.Legal f.graph f.position p (.inl s) (.inl t)) :
    ∃ m ∈ f.stemMoves p, Robust.value f.graph (capture f.position p (.inl s) (.inl t)) =
      evaluateMove graphValue m := by
  have hp : Legal (pathGraph f.trunk.length) (pathPosition f.trunk) p s t :=
    ⟨Finset.mem_univ _, Finset.mem_univ _, h.2.2⟩
  obtain ⟨d, hd, hdt⟩ := path_legal_target hp
  have hs0 : s.val ≠ 0 := fun he => hs (Fin.ext he)
  have ht0 : t.val ≠ 0 := fun he => ht (Fin.ext he)
  let i : Fin f.stem.length := ⟨s.val-1, by
    have hlt : s.val < f.stem.length + 1 := s.isLt
    omega⟩
  have hi : s.val = i.val+1 := by dsimp [i]; omega
  have hn : d = .left → 0 < i.val := by
    intro he
    subst d
    have he' : t.val = s.val-1 := hdt
    omega
  have hl : Xxoxxo.Legal f.stem p i.val d := (trunk_legal_stem hn).mp (hi ▸ hd)
  obtain ⟨s', t', hs', ht', _, he⟩ := trunk_capture_stem f p i d hl
  have hss : s' = s := Fin.ext (hs'.trans hi.symm)
  have htt : t' = t := Fin.ext (ht'.trans (by rw [hss, ← hdt]))
  subst s'
  subst t'
  refine ⟨(some {f with stem := (split f.stem p i.val d).1}, (split f.stem p i.val d).2), ?_, he⟩
  exact List.mem_map.mpr ⟨_, Xxoxxo.mem_fragments.mpr ⟨i.val, i.isLt, d, hl, rfl⟩, rfl⟩

private theorem value_empty : Xxoxxo.value [] = 0 :=
  Xxoxxo.value_eq_zero_of_length_le_one (by decide)

private theorem graph_capture_matches {f : ForkState} {p : Stone} {s t : f.Vertex}
    (h : Robust.Legal f.graph f.position p s t) :
    ∃ m ∈ f.moves p, Robust.value f.graph (capture f.position p s t) =
      evaluateMove graphValue m := by
  simp only [moves, List.mem_append]
  rcases s with s | s <;> rcases t with t | t
  · by_cases hs : s = f.hubVertex
    · subst s
      obtain ⟨m, hm, he⟩ := graph_of_hub_source h
      exact ⟨m, Or.inl (Or.inr hm), he⟩
    by_cases ht : t = f.hubVertex
    · subst t
      obtain ⟨m, hm, he⟩ := graph_of_hub_target h
      exact ⟨m, Or.inl (Or.inr hm), he⟩
    obtain ⟨m, hm, he⟩ := graph_of_stem_capture hs ht h
    exact ⟨m, Or.inr hm, he⟩
  · have hs : s = f.hubVertex := h.2.2.1
    subst s
    have hp : f.hub = p := h.2.2.2.1
    subst p
    have ht : f.leaf = f.hub.other := h.2.2.2.2
    have hn : 0 < f.leaves := Nat.zero_lt_of_lt t.isLt
    refine ⟨(none, f.stem), Or.inl (Or.inl ?_), ?_⟩
    · simp [leafMoves, hn, Ne.symm (stone_ne_of_other ht)]
    · simpa [evaluateMove] using capture_leaf_target f t
  · have ht : t = f.hubVertex := h.2.2.1
    subst t
    have hp : f.leaf = p := h.2.2.2.1
    subst p
    have hs : f.hub = f.leaf.other := h.2.2.2.2
    have hn : 0 < f.leaves := Nat.zero_lt_of_lt s.isLt
    refine ⟨(some {f with leaves := f.leaves-1, hub := f.leaf}, []), Or.inl (Or.inl ?_), ?_⟩
    · simp [leafMoves, hn, stone_ne_of_other hs]
    · simpa [evaluateMove, value_empty] using capture_leaf_source f s
  · exact h.2.2.1.elim

private theorem move_matches_graph {f : ForkState} {p : Stone} {m : Move}
    (hm : m ∈ f.moves p) :
    ∃ s t, Robust.Legal f.graph f.position p s t ∧ Robust.value f.graph (capture f.position p s t) =
      evaluateMove graphValue m := by
  simp only [moves, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · unfold leafMoves at hm
    split at hm
    next he =>
      obtain ⟨hpos, hc⟩ := he
      let i : Fin f.leaves := ⟨0, hpos⟩
      split at hm
      next hp =>
        subst p
        rcases List.mem_singleton.mp hm with rfl
        refine ⟨.inr i, .inl f.hubVertex,
          ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, rfl, stone_other_of_ne hc⟩, ?_⟩
        simpa [evaluateMove, value_empty] using capture_leaf_source f i
      next hp =>
        split at hm
        next he =>
          subst p
          rcases List.mem_singleton.mp hm with rfl
          refine ⟨.inl f.hubVertex, .inr i,
            ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, rfl, stone_other_of_ne hc.symm⟩, ?_⟩
          simpa [evaluateMove] using capture_leaf_target f i
        next => simp at hm
    next => simp at hm
  · rcases f with ⟨leaves, leaf, hub, stem⟩
    cases stem with
    | nil => simp [hubMoves] at hm
    | cons c tail =>
      let f : ForkState := ⟨leaves, leaf, hub, c :: tail⟩
      simp only [hubMoves] at hm
      split at hm
      next hc =>
        split at hm
        next hp =>
          subst p
          rcases List.mem_singleton.mp hm with rfl
          refine ⟨.inl f.hubVertex, .inl ⟨1, by simp [trunk]⟩,
            ⟨Finset.mem_univ _, Finset.mem_univ _, Or.inl rfl, rfl, stone_other_of_ne hc.symm⟩,
            capture_hub_source leaves leaf hub c tail⟩
        next hp =>
          split at hm
          next he =>
            subst p
            rcases List.mem_singleton.mp hm with rfl
            refine ⟨.inl ⟨1, by simp [trunk]⟩, .inl f.hubVertex,
              ⟨Finset.mem_univ _, Finset.mem_univ _, Or.inr rfl, rfl, stone_other_of_ne hc⟩,
              capture_hub_target leaves leaf hub c tail⟩
          next => simp at hm
      next => simp at hm
  · unfold stemMoves at hm
    obtain ⟨_, hfrag, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, d, hd, rfl⟩ := Xxoxxo.mem_fragments.mp hfrag
    obtain ⟨s, t, _, _, hlegal, he⟩ := trunk_capture_stem f p ⟨i, hi⟩ d hd
    exact ⟨.inl s, .inl t, hlegal, he⟩

private theorem mem_graph_options_iff {f : ForkState} {p : Stone} {a : Game.{0}} :
    a ∈ Robust.options f.graph f.position p ↔ a ∈ f.optionValues graphValue p := by
  rw [mem_options, optionValues, List.mem_map]
  constructor
  · rintro ⟨s, t, h, rfl⟩
    obtain ⟨m, hm, he⟩ := graph_capture_matches h
    exact ⟨m, hm, he.symm⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨s, t, h, he⟩ := move_matches_graph hm
    exact ⟨s, t, h, he.symm⟩

/-- The symbolic capture evaluator agrees with graph Clobber on the fully occupied fork. -/
theorem graphValue_eq_value (f : ForkState) : f.graphValue = f.value := by
  induction f using (measure rank).wf.induction with
  | h f ih =>
    unfold graphValue
    rw [Robust.value_eq_gameFromOptions, ForkState.value_eq_gameFromOptions]
    apply gameFromOptions_eq_of_mem_iff
    all_goals
      intro a
      rw [mem_graph_options_iff]
      have equalLists (p : Stone) : f.optionValues graphValue p = f.optionValues value p := by
        unfold optionValues
        apply List.map_congr_left
        rintro ⟨part, w⟩ hm
        cases part with
        | none => rfl
        | some g =>
          have he := ih g (rank_lt_of_mem_moves hm)
          simp only [evaluateMove, Option.map_some, Option.getD_some, he]
      rw [equalLists]

/-- The metadata for each proof-producing symbolic move is sound for actual graph options. -/
theorem mem_options_iff (f : ForkState) (p : Stone) (a : Game.{0}) :
    a ∈ Robust.options f.graph f.position p ↔ a ∈ f.optionValues value p := by
  rw [mem_graph_options_iff]
  simp only [optionValues, funext graphValue_eq_value]

end Xxoxxo.Robust.ForkState

namespace Xxoxxo.Robust

/-- The checked shift instances refer to actual graph Clobber values. -/
theorem fork_graph_shift_checks (n : ℕ) (hub last : Stone) (h₁ : 34 ≤ n) (h₂ : n < 74) :
    (referenceFork n hub last).graphValue = (referenceFork (n - 6) hub last).graphValue + up := by
  simpa only [ForkState.graphValue_eq_value] using fork_shift_checks n hub last h₁ h₂

/-- The two checked witnesses at each reference fork are actual legal graph options. -/
theorem fork_graph_witness_checks (n : ℕ) (hub last : Stone) (h₁ : 62 ≤ n) (h₂ : n < 68) :
    let f := referenceFork n hub last
    (∃ l ∈ Robust.options f.graph f.position .x, f.graphValue ≤ l + 2 • up) ∧
    (∃ r ∈ Robust.options f.graph f.position .o, r + up ≤ f.graphValue + star) := by
  simpa only [ForkState.graphValue_eq_value, ForkState.mem_options_iff]
    using fork_witness_checks n hub last h₁ h₂

/-- The finite block sweep for the two-leaf fork uses its actual graph value. -/
theorem fork_graph_base_checks (t : ℕ) (ht : t < 24) :
    (blockFork 2 t).graphValue = ((t + 1) / 2) • up := by
  simpa only [ForkState.graphValue_eq_value] using fork_base_checks t ht

end Xxoxxo.Robust

end
