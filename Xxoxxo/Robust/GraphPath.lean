/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphSum

/-! # Embedding linear Clobber in graph Clobber -/

@[expose] public section

namespace Xxoxxo.Robust

/-- The ordinary path on the first `n` vertices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The fully occupied path colored by the given word. -/
def pathPosition (w : Word) : Position (Fin w.length) :=
  ⟨Finset.univ, fun i => w[i.val]⟩

/-- An occupied interval has the value of the word read along it. -/
theorem value_path_interval {n : ℕ} (x : Position (Fin n)) (w : Word) (a : ℕ)
    (hbound : a + w.length ≤ n)
    (hocc : ∀ i : Fin n, i ∈ x.occupied ↔ a ≤ i.val ∧ i.val < a + w.length)
    (hcolor : ∀ (j : ℕ) (hj : j < w.length), x.color ⟨a+j, by omega⟩ = w[j]) :
    value (pathGraph n) x = value (pathGraph w.length) (pathPosition w) := by
  let f (i : ↥x.occupied) : Fin w.length :=
    ⟨i.val.val - a, by have := (hocc i).mp i.property; omega⟩
  let e : ↥x.occupied ≃ ↥(pathPosition w).occupied :=
    { toFun := fun i => ⟨f i, Finset.mem_univ _⟩
      invFun := fun j => ⟨⟨a+j.val.val, by have := j.val.isLt; omega⟩,
        (hocc _).mpr (by have := j.val.isLt; dsimp; omega)⟩
      left_inv := fun i => by
        have := ((hocc i).mp i.property).1
        apply Subtype.ext
        apply Fin.ext
        dsimp [f]
        omega
      right_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        dsimp [f]
        omega }
  apply value_congr e
  · intro i
    have hi := ((hocc i).mp i.property).1
    have hval : (⟨a+(f i).val, by have := (f i).isLt; omega⟩ : Fin n) = i.val := by
      apply Fin.ext
      dsimp [f]
      omega
    change x.color i.val = w[(f i).val]
    simpa only [hval] using hcolor (f i).val (f i).isLt
  · intro i j
    have hi := ((hocc i).mp i.property).1
    have hj := ((hocc j).mp j.property).1
    change (_ + 1 = _ ∨ _ + 1 = _) ↔
      (i.val.val - a + 1 = j.val.val - a ∨ j.val.val - a + 1 = i.val.val - a)
    omega

private theorem path_legal {w : Word} {p : Stone} (s : Fin w.length) (d : Direction)
    (ht : d.target s.val < w.length) :
    Legal (pathGraph w.length) (pathPosition w) p s ⟨d.target s.val, ht⟩ ↔
      Xxoxxo.Legal w p s.val d := by
  simp only [Legal, pathPosition, Finset.mem_univ, true_and, pathGraph, Xxoxxo.Legal,
    List.getElem?_eq_getElem s.isLt, List.getElem?_eq_getElem ht, Option.some.injEq]
  cases d with
  | left =>
    simp only [Direction.target, forall_const]
    constructor
    · rintro ⟨hedge, hs, ht⟩
      exact ⟨hs, by omega, ht⟩
    · rintro ⟨hs, he, ht⟩
      exact ⟨Or.inr (by omega), hs, ht⟩
  | right => simp [Direction.target]

private theorem path_legal_target {w : Word} {p : Stone} {s t : Fin w.length}
    (h : Legal (pathGraph w.length) (pathPosition w) p s t) :
    ∃ d, Xxoxxo.Legal w p s.val d ∧ t.val = d.target s.val := by
  have ha : s.val + 1 = t.val ∨ t.val + 1 = s.val := h.2.2.1
  obtain ha | ha := ha
  · have ht : t.val = Direction.right.target s.val := ha.symm
    refine ⟨.right, (path_legal s _ (ht ▸ t.isLt)).mp ?_, ht⟩
    simpa only [← ht] using h
  · have ht : t.val = Direction.left.target s.val := by simp [Direction.target]; omega
    refine ⟨.left, (path_legal s _ (ht ▸ t.isLt)).mp ?_, ht⟩
    simpa only [← ht] using h

/-- Vacating a path source splits play into its two contiguous fragments. -/
theorem path_capture {w : Word} {p : Stone} (s : Fin w.length) (d : Direction)
    (ht : d.target s.val < w.length) :
    value (pathGraph w.length) (capture (pathPosition w) p s ⟨d.target s.val, ht⟩) =
      value (pathGraph (split w p s.val d).1.length) (pathPosition (split w p s.val d).1) +
      value (pathGraph (split w p s.val d).2.length) (pathPosition (split w p s.val d).2) := by
  let t : Fin w.length := ⟨d.target s.val, ht⟩
  let x := capture (pathPosition w) p s t
  let A : Finset (Fin w.length) := Finset.univ.filter (fun i => i.val < s.val)
  let B : Finset (Fin w.length) := Finset.univ.filter (fun i => s.val < i.val)
  have hA (i : Fin w.length) : i ∈ A ↔ i.val < s.val := by simp [A]
  have hB (i : Fin w.length) : i ∈ B ↔ s.val < i.val := by simp [B]
  have hocc (i : Fin w.length) : i ∈ x.occupied ↔ i.val ≠ s.val := by
    simp only [x, capture, pathPosition, Finset.mem_erase, Finset.mem_univ, and_true,
      ne_eq, Fin.ext_iff]
  rw [show capture (pathPosition w) p s ⟨d.target s.val, ht⟩ = x by rfl]
  rw [value_eq_add_restrict _ x A B]
  · obtain ⟨hleft, hright⟩ := split_lengths (p := p) (d := d) s.isLt
    congr 1
    · have hb : 0 + (split w p s.val d).1.length ≤ w.length := by omega
      apply value_path_interval (hbound := hb)
      · intro i
        simp only [restrict, Finset.mem_inter, hocc, hA, Nat.zero_le, true_and,
          Nat.zero_add, hleft]
        omega
      · intro j hj
        have hj' : j < s.val := by omega
        have hjw : j < w.length := hj'.trans s.isLt
        change (Function.update (pathPosition w).color t p) ⟨0+j, _⟩ = _
        simp only [Nat.zero_add]
        cases d with
        | left =>
          have hjset : j < ((w.take s.val).set (s.val-1) p).length := by
            simpa [List.length_take_of_le s.isLt.le] using hj'
          change Function.update (pathPosition w).color ⟨s.val-1, ht⟩ p ⟨j, hjw⟩ =
            ((w.take s.val).set (s.val-1) p)[j]'hjset
          by_cases he : j = s.val - 1
          · have eq : (⟨j, hjw⟩ : Fin w.length) = ⟨s.val-1, ht⟩ := Fin.ext he
            rw [eq, Function.update_self]
            simpa only [he] using (List.getElem_set_self (l := w.take s.val)
              (a := p) (i := s.val-1) (by simpa [List.length_take_of_le s.isLt.le] using
                (show s.val-1 < s.val by omega))).symm
          · have ne : (⟨j, hjw⟩ : Fin w.length) ≠ ⟨s.val-1, ht⟩ :=
              fun h => he (congrArg Fin.val h)
            rw [Function.update_of_ne ne, List.getElem_set_of_ne (Ne.symm he), List.getElem_take]
            rfl
        | right =>
          have ne : (⟨j, hjw⟩ : Fin w.length) ≠ t := fun h => by
            have hval : j = s.val + 1 := congrArg Fin.val h
            omega
          rw [Function.update_of_ne ne]
          simp [pathPosition, split, List.getElem_take]
    · have hb : s.val + 1 + (split w p s.val d).2.length ≤ w.length := by
        have := s.isLt
        omega
      apply value_path_interval (hbound := hb)
      · intro i
        simp only [restrict, Finset.mem_inter, hocc, hB, hright]
        have := i.isLt
        omega
      · intro j hj
        have hj' : j < w.length - (s.val+1) := by omega
        have hjw : s.val + 1 + j < w.length := by omega
        change (Function.update (pathPosition w).color t p) ⟨s.val+1+j, _⟩ = _
        cases d with
        | left =>
          have ne : (⟨s.val+1+j, hjw⟩ : Fin w.length) ≠ t := fun h => by
            have hval : s.val+1+j = s.val-1 := congrArg Fin.val h
            omega
          rw [Function.update_of_ne ne]
          simp [pathPosition, split, List.getElem_drop]
        | right =>
          have hjset : j < ((w.drop (s.val+1)).set 0 p).length := by simpa using hj'
          change Function.update (pathPosition w).color ⟨s.val+1, ht⟩ p ⟨s.val+1+j, hjw⟩ =
            ((w.drop (s.val+1)).set 0 p)[j]'hjset
          by_cases he : j = 0
          · subst j
            simp only [Nat.add_zero, Function.update_self]
            exact (List.getElem_set_self _).symm
          · have ne : (⟨s.val+1+j, hjw⟩ : Fin w.length) ≠ ⟨s.val+1, ht⟩ := fun h => by
              have hval := congrArg Fin.val h
              dsimp at hval
              omega
            rw [Function.update_of_ne ne, List.getElem_set_of_ne (Ne.symm he), List.getElem_drop]
            rfl
  · ext i
    simp only [Finset.mem_union, hocc, hA, hB]
    omega
  · rw [Finset.disjoint_left]
    intro i hi hj
    have := (hA i).mp hi
    have := (hB i).mp hj
    omega
  · intro i hi j hj ha
    have hi' := (hA i).mp hi
    have hj' := (hB j).mp hj
    change i.val+1=j.val ∨ j.val+1=i.val at ha
    omega

private theorem mem_word_options {w : Word} {p : Stone} {g : Game.{0}} :
    g ∈ Xxoxxo.optionValues Xxoxxo.value w p ↔
      ∃ (i : ℕ) (_hi : i < w.length) (d : Direction), Xxoxxo.Legal w p i d ∧
        g = Xxoxxo.value (split w p i d).1 + Xxoxxo.value (split w p i d).2 := by
  simp only [Xxoxxo.optionValues, List.mem_map, Xxoxxo.mem_fragments]
  constructor
  · rintro ⟨_, ⟨i, hi, d, hl, rfl⟩, rfl⟩
    exact ⟨i, hi, d, hl, rfl⟩
  · rintro ⟨i, hi, d, hl, rfl⟩
    exact ⟨_, ⟨i, hi, d, hl, rfl⟩, rfl⟩

/-- The graph value of a fully occupied path equals its ordinary linear Clobber value. -/
theorem value_path (w : Word) : value (pathGraph w.length) (pathPosition w) = Xxoxxo.value w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    rw [value_eq_gameFromOptions, Xxoxxo.value_eq_gameFromOptions]
    have hoptions (p : Stone) (g : Game.{0}) :
        g ∈ options (pathGraph w.length) (pathPosition w) p ↔
          g ∈ Xxoxxo.optionValues Xxoxxo.value w p := by
      simp only [mem_options, mem_word_options]
      have heq (s : Fin w.length) (d : Direction) (hl : Xxoxxo.Legal w p s.val d)
          (ht : d.target s.val < w.length) :
          value (pathGraph w.length) (capture (pathPosition w) p s ⟨d.target s.val, ht⟩) =
            Xxoxxo.value (split w p s.val d).1 + Xxoxxo.value (split w p s.val d).2 := by
        have hmem := Xxoxxo.mem_fragments.mpr ⟨s.val, s.isLt, d, hl, rfl⟩
        obtain ⟨h₁, h₂⟩ := fragment_lengths_lt hmem
        rw [path_capture s d ht, ih _ h₁, ih _ h₂]
      constructor
      · rintro ⟨s, t, hl, rfl⟩
        obtain ⟨d, hlegal, ht⟩ := path_legal_target hl
        refine ⟨s.val, s.isLt, d, hlegal, ?_⟩
        simpa only [← ht] using heq s d hlegal (ht ▸ t.isLt)
      · rintro ⟨i, hi, d, hl, rfl⟩
        have ht : d.target i < w.length := by
          by_contra! h
          have he := hl.2.2
          rw [List.getElem?_eq_none h] at he
          simp at he
        exact ⟨⟨i, hi⟩, ⟨d.target i, ht⟩, (path_legal ⟨i, hi⟩ d ht).mpr hl,
          (heq ⟨i, hi⟩ d hl ht).symm⟩
    exact gameFromOptions_eq_of_mem_iff (hoptions .x) (hoptions .o)

end Xxoxxo.Robust
