/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphStability
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! # Intervals in a disjoint union of paths -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open SimpleGraph

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- All vertices and path edges in the half-open interval are present. -/
structure PathInterval (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a b : ℕ) : Prop where
  /-- The right boundary lies in the host or immediately after it. -/
  bound : b ≤ n
  /-- The occupied vertices are exactly the vertices of the interval. -/
  vertices : ∀ i : Fin n, i ∈ S ↔ a ≤ i.val ∧ i.val < b
  /-- Consecutive vertices in the interval are joined in the reference graph. -/
  edges : ∀ i ∈ S, ∀ j ∈ S, (pathGraph n).Adj i j → H.Adj i j

private theorem walks_cross {S : Finset (Fin n)} (hH : H ≤ pathGraph n)
    {root u v : Fin n} (w : (occupiedGraph H S).Walk u v) (q : ℕ)
    (hroot : (occupiedGraph H S).Reachable root u) (hu : u.val ≤ q) (hv : q < v.val) :
    ∃ i j, (occupiedGraph H S).Reachable root i ∧
      i.val = q ∧ j.val = q+1 ∧ (occupiedGraph H S).Adj i j := by
  induction w with
  | nil => omega
  | @cons u t v he w ih =>
    by_cases ht : t.val ≤ q
    · exact ih (hroot.trans he.reachable) ht hv
    · have he' : u.val+1=t.val ∨ t.val+1=u.val := hH he.1
      exact ⟨u,t,hroot,by omega,by omega,he⟩

/-- Every occupied component of a subgraph of a path is an interval. -/
theorem path_component (hH : H ≤ pathGraph n) (x : Position (Fin n)) {s : Fin n}
    (hs : s ∈ x.occupied) :
    ∃ A B a b, Separation H x A B ∧ s ∈ A ∧ PathInterval H A a b := by
  classical
  let D := occupiedGraph H x.occupied
  let A := x.occupied.filter (D.Reachable s)
  let B := x.occupied.filter (fun j => ¬D.Reachable s j)
  have hA (i : Fin n) : i ∈ A ↔ i ∈ x.occupied ∧ D.Reachable s i := Finset.mem_filter
  have hB (i : Fin n) : i ∈ B ↔ i ∈ x.occupied ∧ ¬D.Reachable s i := Finset.mem_filter
  have hsA := (hA s).mpr ⟨hs, Reachable.rfl⟩
  let amin := A.min' ⟨s,hsA⟩
  let amax := A.max' ⟨s,hsA⟩
  have hmin : amin ∈ A := Finset.min'_mem _ _
  have hmax : amax ∈ A := Finset.max'_mem _ _
  have hminle (i : Fin n) (hi : i ∈ A) : amin.val ≤ i.val := Finset.min'_le _ _ hi
  have hmaxge (i : Fin n) (hi : i ∈ A) : i.val ≤ amax.val := Finset.le_max' _ _ hi
  obtain ⟨w⟩ := ((hA amin).mp hmin).2.symm.trans ((hA amax).mp hmax).2
  have hcross (j : ℕ) (ha : amin.val ≤ j) (hb : j < amax.val) :
      ∃ i k, D.Reachable s i ∧ i.val = j ∧ k.val = j+1 ∧ D.Adj i k :=
    walks_cross hH w _ ((hA amin).mp hmin).2 ha hb
  refine ⟨A,B,amin.val,amax.val+1,⟨?_,?_,?_⟩,hsA,⟨amax.isLt,?_,?_⟩⟩
  · ext i
    simp only [Finset.mem_union, hA, hB]
    by_cases h : D.Reachable s i <;> simp [h]
  · rw [Finset.disjoint_left]
    exact fun i ha hb => ((hB i).mp hb).2 ((hA i).mp ha).2
  · intro i hi j hj hedge
    obtain ⟨hi, hreach⟩ := (hA i).mp hi
    obtain ⟨hj, hn⟩ := (hB j).mp hj
    exact hn (hreach.trans (Adj.reachable (show D.Adj i j from ⟨hedge,hi,hj⟩)))
  · intro i
    constructor
    · exact fun hi => ⟨hminle i hi, Nat.lt_succ_of_le (hmaxge i hi)⟩
    · rintro ⟨hlo,hhi⟩
      by_cases he : i.val = amax.val
      · obtain rfl : i = amax := Fin.ext he
        exact hmax
      obtain ⟨j,k,hroot,hj,_,he'⟩ := hcross i.val hlo (by omega)
      exact (Fin.ext hj : j = i) ▸ (hA j).mpr ⟨he'.2.1,hroot⟩
  · intro i hi j hj he
    have he' : i.val+1=j.val ∨ j.val+1=i.val := he
    rcases he' with he' | he'
    · obtain ⟨u,v,_,hu,hv,hedge⟩ := hcross i.val (hminle i hi) (by have := hmaxge j hj; omega)
      obtain rfl : u = i := Fin.ext hu
      obtain rfl : v = j := Fin.ext (hv.trans he')
      exact hedge.1
    · obtain ⟨u,v,_,hu,hv,hedge⟩ := hcross j.val (hminle j hj) (by have := hmaxge i hi; omega)
      obtain rfl : u = j := Fin.ext hu
      obtain rfl : v = i := Fin.ext (hv.trans he')
      exact hedge.1.symm

/-- An occupied path interval has as many vertices as its length. -/
theorem PathInterval.card {S : Finset (Fin n)} {a b : ℕ} (hI : PathInterval H S a b) :
    S.card = b-a := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : S.map e = Finset.Ico a b := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_Ico.mpr ((hI.vertices j).mp hj)
    · intro hi
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
      let j : Fin n := ⟨i,hr.trans_le hI.bound⟩
      exact Finset.mem_map.mpr ⟨j,(hI.vertices j).mpr ⟨hl,hr⟩,rfl⟩
  have hc := congrArg Finset.card he
  rwa [Finset.card_map, Nat.card_Ico] at hc

/-- The word read in increasing order on a reference interval. -/
def intervalWord (x : Position (Fin n)) (a b : ℕ) (hb : b ≤ n) : Word :=
  List.ofFn fun i : Fin (b-a) => x.color ⟨a+i.val, by have := i.isLt; omega⟩

@[simp] theorem intervalWord_length (x : Position (Fin n)) (a b : ℕ) (hb : b ≤ n) :
    (intervalWord x a b hb).length = b-a := by simp [intervalWord]

theorem intervalWord_getElem (x : Position (Fin n)) (a b : ℕ) (hb : b ≤ n) (i : ℕ)
    (hi : i < (intervalWord x a b hb).length) :
    (intervalWord x a b hb)[i] = x.color ⟨a+i, by rw [intervalWord_length] at hi; omega⟩ := by
  simp [intervalWord]

/-- The graph value of a path interval is its ordinary word value. -/
theorem PathInterval.value_word {x : Position (Fin n)} {a b : ℕ}
    (hI : PathInterval H x.occupied a b) (hH : H ≤ pathGraph n) (hab : a ≤ b) :
    value H x = Xxoxxo.value (intervalWord x a b hI.bound) := by
  have hgraph : value H x = value (pathGraph n) x :=
    value_congr_occupied rfl (fun _ _ => rfl) (fun i hi j hj =>
      ⟨fun h => hH h, hI.edges i hi j hj⟩)
  rw [hgraph, ← value_path]
  have hbound : a + (intervalWord x a b hI.bound).length ≤ n := by
    rw [intervalWord_length]
    have := hI.bound
    omega
  apply value_path_interval (hbound := hbound)
  · intro i
    rw [hI.vertices i, intervalWord_length]
    omega
  · intro j hj
    exact (intervalWord_getElem x a b _ j hj).symm

end Xxoxxo.Robust
end
