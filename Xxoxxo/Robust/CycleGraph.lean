/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphPath
public import Xxoxxo.Affine.CycleValue
import all Xxoxxo.Affine.Cycle
import Mathlib.Data.Fintype.EquivFin

/-! # Cycle Clobber as an instance of graph Clobber -/

@[expose] public section

namespace Xxoxxo.Robust

open Affine

/-- Adjacency on the cyclic word, including the edge across the seam. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val+1)%n = j.val ∨ (j.val+1)%n = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem mod_of_lt_twice {a n : ℕ} (h : a < n + n) :
    a % n = if a < n then a else a-n := by
  split
  next hm => exact Nat.mod_eq_of_lt hm
  next hm => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem cycleGraph_adj {n : ℕ} (h : 2 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔
      (a.val+1=b.val ∨ b.val+1=a.val) ∨
      (a.val+1=n ∧ b.val=0) ∨ (b.val+1=n ∧ a.val=0) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold cycleGraph
  simp only [ne_eq, Fin.ext_iff, mod_of_lt_twice (by omega : a.val+1<n+n),
    mod_of_lt_twice (by omega : b.val+1<n+n)]
  split <;> split <;> omega

private def cycleIndex {n : ℕ} (s : Fin n) (d : Direction) (k : ℕ) : Fin n :=
  ⟨cycleOffset d n s.val k % n, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

private theorem cycleIndex_zero {n : ℕ} (s : Fin n) (d : Direction) :
    cycleIndex s d 0 = s := by
  apply Fin.ext
  cases d <;> simp [cycleIndex, cycleOffset, Nat.mod_eq_of_lt s.isLt]

private theorem cycleIndex_right {n : ℕ} (s : Fin n) {k : ℕ} (hk : k < n) :
    (cycleIndex s .right k).val = if s.val+k<n then s.val+k else s.val+k-n := by
  change (s.val+k)%n = _
  exact mod_of_lt_twice (by have := s.isLt; omega)

private theorem cycleIndex_left {n : ℕ} (s : Fin n) {k : ℕ} (hk : k < n) :
    (cycleIndex s .left k).val = if s.val+n-k<n then s.val+n-k else s.val+n-k-n := by
  change (s.val+n-k)%n = _
  exact mod_of_lt_twice (by have := s.isLt; omega)

private theorem cycleIndex_injective {n : ℕ} (s : Fin n) (d : Direction)
    {k j : ℕ} (hk : k < n) (hj : j < n) (he : cycleIndex s d k = cycleIndex s d j) :
    k = j := by
  have hs := s.isLt
  have he' := congrArg Fin.val he
  cases d
  · rw [cycleIndex_left s hk, cycleIndex_left s hj] at he'
    split at he' <;> split at he' <;> omega
  · rw [cycleIndex_right s hk, cycleIndex_right s hj] at he'
    split at he' <;> split at he' <;> omega

private theorem cycleIndex_path_adj {n : ℕ} (hn : 3 ≤ n) (s : Fin n) (d : Direction)
    {k i : ℕ} (hk : 0 < k) (hi : 0 < i) (hkn : k < n) (hin : i < n) :
    (cycleGraph n).Adj (cycleIndex s d k) (cycleIndex s d i) ↔ k+1=i ∨ i+1=k := by
  have hs := s.isLt
  rw [cycleGraph_adj (by omega)]
  cases d
  · rw [cycleIndex_left s hkn, cycleIndex_left s hin]
    split <;> split <;> omega
  · rw [cycleIndex_right s hkn, cycleIndex_right s hin]
    split <;> split <;> omega

private theorem cycleIndex_adj_one {n : ℕ} (hn : 3 ≤ n) (s : Fin n) (d : Direction) :
    (cycleGraph n).Adj s (cycleIndex s d 1) := by
  have hs := s.isLt
  rw [cycleGraph_adj (by omega)]
  cases d
  · rw [cycleIndex_left s (by omega)]
    split <;> omega
  · rw [cycleIndex_right s (by omega)]
    split <;> omega

private theorem adj_cycleIndex_one {n : ℕ} (hn : 3 ≤ n) {s t : Fin n}
    (h : (cycleGraph n).Adj s t) :
    ∃ d, t = cycleIndex s d 1 := by
  have hs := s.isLt
  have ht := t.isLt
  obtain (h | h) | h | h := (cycleGraph_adj (by omega) s t).mp h
  · refine ⟨.right, Fin.ext ?_⟩
    rw [cycleIndex_right s (by omega)]
    split <;> omega
  · refine ⟨.left, Fin.ext ?_⟩
    rw [cycleIndex_left s (by omega)]
    split <;> omega
  · refine ⟨.right, Fin.ext ?_⟩
    rw [cycleIndex_right s (by omega)]
    split <;> omega
  · refine ⟨.left, Fin.ext ?_⟩
    rw [cycleIndex_left s (by omega)]
    split <;> omega

private theorem cycleStone_color (w : Word) (s : Fin w.length) (d : Direction) (j : ℕ) :
    cycleStone w s.val d j = (pathPosition w).color (cycleIndex s d j) := by
  change w[(cycleIndex s d j).val]?.getD .x = _
  rw [List.getElem?_eq_getElem (cycleIndex s d j).isLt]
  rfl

private theorem value_cycle_capture (w : Word) (hn : 3 ≤ w.length)
    (p : Stone) (s : Fin w.length) (d : Direction) :
    value (cycleGraph w.length) (capture (pathPosition w) p s (cycleIndex s d 1)) =
      Xxoxxo.value (cutCycle w p s.val d) := by
  classical
  let v := cutCycle w p s.val d
  let x := capture (pathPosition w) p s (cycleIndex s d 1)
  have hlen : v.length = w.length-1 := by simp [v, cutCycle]
  have hbound (j : Fin v.length) : j.val + 1 < w.length := by
    have := j.isLt
    omega
  let index (j : Fin v.length) : ↥x.occupied :=
    ⟨cycleIndex s d (j.val+1), by
      simp only [x, capture, pathPosition, Finset.mem_erase, Finset.mem_univ, and_true]
      intro e
      have h := cycleIndex_injective s d (hbound j) (by omega : 0 < w.length)
        (e.trans (cycleIndex_zero s d).symm)
      omega⟩
  have bij : Function.Bijective index := by
    apply (Fintype.bijective_iff_injective_and_card index).mpr
    constructor
    · intro a b e
      have he := congrArg Subtype.val e
      apply Fin.ext
      have := cycleIndex_injective s d (hbound a) (hbound b) he
      omega
    · simp only [Fintype.card_fin, Fintype.card_coe, x, capture, pathPosition,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hlen]
  let e : ↥x.occupied ≃ ↥(pathPosition v).occupied :=
    (Equiv.ofBijective index bij).symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have he (j : Fin v.length) : (e (index j)).val = j := by
    change ((Equiv.ofBijective index bij).symm (index j)) = j
    exact Equiv.symm_apply_apply (Equiv.ofBijective index bij) j
  rw [← value_path v]
  change value (cycleGraph w.length) x = value (pathGraph v.length) (pathPosition v)
  apply value_congr e
  · intro a
    obtain ⟨j,rfl⟩ := bij.surjective a
    rw [he]
    change Function.update (pathPosition w).color (cycleIndex s d 1) p
      (cycleIndex s d (j.val+1)) = v[j.val]
    have hword : v[j.val] =
        if j.val = 0 then p else cycleStone w s.val d (j.val+1) := by
      exact List.getElem_ofFn ..
    rw [hword, cycleStone_color]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj, show j.val+1 = 1 by omega, Function.update_self]
    · rw [ite_eq_right hj, Function.update_of_ne]
      intro h
      have := cycleIndex_injective s d (hbound j) (by omega : 1 < w.length) h
      omega
  · intro a b
    obtain ⟨j,rfl⟩ := bij.surjective a
    obtain ⟨k,rfl⟩ := bij.surjective b
    rw [he, he]
    change (cycleGraph w.length).Adj (cycleIndex s d (j.val+1)) (cycleIndex s d (k.val+1)) ↔
      j.val+1=k.val ∨ k.val+1=j.val
    rw [cycleIndex_path_adj hn s d (by omega) (by omega) (hbound j) (hbound k)]
    omega

private theorem mem_cycle_options {w : Word} (hn : 3 ≤ w.length) (p : Stone) (g : Game.{0}) :
    g ∈ options (cycleGraph w.length) (pathPosition w) p ↔
      g ∈ (cyclePaths w p).map Xxoxxo.value := by
  simp only [mem_options, List.mem_map, mem_cyclePaths]
  constructor
  · rintro ⟨s,t,h,rfl⟩
    obtain ⟨d,rfl⟩ := adj_cycleIndex_one hn h.2.2.1
    refine ⟨cutCycle w p s.val d, ⟨s.val,s.isLt,d,?_,?_,rfl⟩,
      (value_cycle_capture w hn p s d).symm⟩
    · rw [cycleStone_color, cycleIndex_zero]
      exact h.2.2.2.1
    · rw [cycleStone_color]
      exact h.2.2.2.2
  · rintro ⟨_,⟨i,hi,d,hs,ht,rfl⟩,rfl⟩
    let s : Fin w.length := ⟨i,hi⟩
    refine ⟨s, cycleIndex s d 1,
      ⟨Finset.mem_univ _, Finset.mem_univ _, cycleIndex_adj_one hn s d, ?_, ?_⟩,
      (value_cycle_capture w hn p s d).symm⟩
    · exact (cycleStone_color w s d 0 |>.trans (congrArg (pathPosition w).color
        (cycleIndex_zero s d))).symm.trans hs
    · exact (cycleStone_color w s d 1).symm.trans ht

/-- The cycle evaluator agrees with the usual capture rule on the actual cycle graph. -/
theorem value_cycle (w : Word) (hn : 3 ≤ w.length) :
    value (cycleGraph w.length) (pathPosition w) = cycleValue w := by
  rw [value_eq_gameFromOptions, cycleValue]
  exact gameFromOptions_eq_of_mem_iff (mem_cycle_options hn .x) (mem_cycle_options hn .o)

/-- The exact periodic cycle formula in the common graph Clobber model. -/
theorem xxo_graph_cycle_value (t : ℕ) (ht : 1 ≤ t) :
    value (cycleGraph (repeatXXO t).length) (pathPosition (repeatXXO t)) =
      if t = 2 then 0 else ((t+1)/2) • up := by
  rw [value_cycle _ (by rw [repeatXXO_length]; omega), xxo_cycle_value _ ht]

end Xxoxxo.Robust

end
