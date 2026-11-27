/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Locality

/-! # Joining two clean paths uses at most one additional edge -/

@[expose] public section

namespace Xxoxxo.Robust

/-- A path with no edge across the specified cut. -/
def cutPath (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (pathGraph n).Adj i j ∧ (i.val < k ↔ j.val < k)
  symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => (pathGraph n).loopless.irrefl _ h.1⟩

theorem cutPath_le (n k : ℕ) : cutPath n k ≤ pathGraph n := fun _ _ h => h.1

/-- A graph with the cut closed has at most one added edge over the cut path. -/
theorem cutPath_edgeMarks_card (n k : ℕ) (S : Finset (Fin n)) :
    (edgeMarks (pathGraph n) (cutPath n k) S).card ≤ 1 := by
  have hpair (e : Fin n × Fin n) (he : e ∈ edgeMarks (pathGraph n) (cutPath n k) S) :
      e.1.val = k-1 ∧ e.2.val = k := by
    obtain ⟨_,hLt,hAdj,hCut⟩ := mem_edgeMarks.mp he
    have hlt : e.1.val < e.2.val := hLt
    have hstep : e.1.val+1=e.2.val ∨ e.2.val+1=e.1.val := hAdj
    have hc : ¬ (e.1.val < k ↔ e.2.val < k) := fun h => hCut ⟨hAdj,h⟩
    by_cases h : e.1.val < k
    · have h' : ¬ e.2.val < k := fun hh => hc ⟨fun _ => hh,fun _ => h⟩
      omega
    · have h' : ¬ e.2.val < k := by omega
      exact (hc ⟨fun hh => (h hh).elim,fun hh => (h' hh).elim⟩).elim
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he₁,he₂⟩ := hpair e he
  obtain ⟨hf₁,hf₂⟩ := hpair f hf
  exact Prod.ext (Fin.ext (he₁.trans hf₁.symm)) (Fin.ext (he₂.trans hf₂.symm))

/-- The graph cut at a word boundary is the disjunctive sum of the two words. -/
theorem value_cutPath_append (a b : Word) :
    value (cutPath (a++b).length a.length) (pathPosition (a++b)) =
      Xxoxxo.value a + Xxoxxo.value b := by
  let w := a++b
  let x := pathPosition w
  let H := cutPath w.length a.length
  let A := (Finset.univ : Finset (Fin w.length)).filter fun i => i.val < a.length
  let B := (Finset.univ : Finset (Fin w.length)).filter fun i => a.length ≤ i.val
  have hA (i : Fin w.length) : i ∈ A ↔ i.val < a.length := by simp [A]
  have hB (i : Fin w.length) : i ∈ B ↔ a.length ≤ i.val := by simp [B]
  have hcover : A ∪ B = x.occupied := by
    ext i
    simp only [Finset.mem_union, hA, hB, x, pathPosition, Finset.mem_univ, iff_true]
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have := (hA i).mp hi
    have := (hB i).mp hj
    omega
  have hsep (i : Fin w.length) (hi : i ∈ A) (j : Fin w.length) (hj : j ∈ B) : ¬ H.Adj i j := by
    intro h
    exact Nat.not_lt_of_ge ((hB j).mp hj) (h.2.mp ((hA i).mp hi))
  change value H x = _
  rw [value_eq_add_restrict H x A B hcover hdisj hsep]
  have hxA : (restrict x A).occupied = A := by simp [x, restrict, pathPosition]
  have hxB : (restrict x B).occupied = B := by simp [x, restrict, pathPosition]
  have hA' : PathInterval H (restrict x A).occupied 0 a.length := by
    rw [hxA]
    refine ⟨by simp [w],fun i => by simp [hA],?_⟩
    exact fun i hi j hj he => ⟨he,iff_of_true ((hA i).mp hi) ((hA j).mp hj)⟩
  have hB' : PathInterval H (restrict x B).occupied a.length w.length := by
    rw [hxB]
    refine ⟨Nat.le_refl _,fun i => by simp [hB,i.isLt],?_⟩
    exact fun i hi j hj he => ⟨he,iff_of_false
      (Nat.not_lt_of_ge ((hB i).mp hi)) (Nat.not_lt_of_ge ((hB j).mp hj))⟩
  rw [hA'.value_word (cutPath_le _ _) (Nat.zero_le _),
    hB'.value_word (cutPath_le _ _) (by simp [w])]
  have hl : intervalWord (restrict x A) 0 a.length hA'.bound = a := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<a.length
    · have hi' : i < (intervalWord (restrict x A) 0 a.length hA'.bound).length := by
        simpa using hi
      rw [List.getElem?_eq_getElem hi', intervalWord_getElem, List.getElem?_eq_getElem hi]
      have hw : i < w.length := by simp [w]; omega
      simp only [Nat.zero_add]
      change some w[i] = some a[i]
      rw [← List.getElem?_eq_getElem hw, ← List.getElem?_eq_getElem hi]
      exact List.getElem?_append_left hi
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
        List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  have hr : intervalWord (restrict x B) a.length w.length hB'.bound = b := by
    apply List.ext_getElem?
    intro i
    have hlen : w.length = a.length+b.length := by simp [w]
    by_cases hi : i<b.length
    · have hi' : i < (intervalWord (restrict x B) a.length w.length hB'.bound).length := by
        rw [intervalWord_length]
        omega
      rw [List.getElem?_eq_getElem hi', intervalWord_getElem, List.getElem?_eq_getElem hi]
      have hw : a.length+i < w.length := by omega
      change some w[a.length+i] = some b[i]
      rw [← List.getElem?_eq_getElem hw, ← List.getElem?_eq_getElem hi]
      change (a++b)[a.length+i]? = b[i]?
      rw [List.getElem?_append_right (by omega), show a.length+i-a.length=i by omega]
    · rw [List.getElem?_eq_none (by rw [intervalWord_length]; omega),
        List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  rw [hl,hr]

end Xxoxxo.Robust
end
