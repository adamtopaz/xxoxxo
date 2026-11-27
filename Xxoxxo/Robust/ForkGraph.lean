/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Pendants
public import Xxoxxo.Robust.GraphPath
public import Xxoxxo.Robust.ForkModel
import Xxoxxo.Robust.Data.Fork.Instances
import Xxoxxo.Robust.Original
import Xxoxxo.Affine.PathWords
public import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
meta import Xxoxxo.Certificate.CaseTactic

/-! # The exact value of the branching fork for every positive pendant stock -/

@[expose] public section

namespace Xxoxxo.Robust

open Affine

namespace ForkState

/-- The part of the fork other than its pendant leaves. -/
def trunk (f : ForkState) : Word := f.hub :: f.stem

abbrev Vertex (f : ForkState) := Fin f.trunk.length ⊕ Fin f.leaves

/-- The hub is the first vertex of the trunk. -/
def hubVertex (f : ForkState) : Fin f.trunk.length := ⟨0, Nat.zero_lt_succ _⟩

/-- The actual graph of the fork. -/
def graph (f : ForkState) : SimpleGraph f.Vertex :=
  pendantGraph (pathGraph f.trunk.length) f.hubVertex (Fin f.leaves)

/-- Every fork vertex is occupied by the specified color. -/
def position (f : ForkState) : Position f.Vertex :=
  ⟨Finset.univ, fun v => match v with
    | .inl i => f.trunk[i.val]
    | .inr _ => f.leaf⟩

noncomputable def graphValue (f : ForkState) : Game.{0} := Robust.value f.graph f.position

@[simp] theorem graph_baseOccupied (f : ForkState) : baseOccupied f.position = Finset.univ := by
  ext i
  simp [position]

theorem graph_leafCount (f : ForkState) (c : Stone) :
    leafCount f.position c = if f.leaf = c then f.leaves else 0 := by
  let e : Fin f.leaves ↪ f.Vertex := ⟨Sum.inr, Sum.inr_injective⟩
  by_cases h : f.leaf = c
  · have hs : leafSet f.position c = (Finset.univ : Finset (Fin f.leaves)).map e := by
      ext v
      cases v <;> simp [position, e, h]
    rw [leafCount, hs, Finset.card_map, Finset.card_univ, Fintype.card_fin, ite_eq_left h]
  · have hs : leafSet f.position c = ∅ := by
      ext v
      cases v <;> simp [position, h]
    rw [leafCount, hs, Finset.card_empty, ite_eq_right h]

theorem graph_externalDegree_le (f : ForkState) :
    externalDegree (pathGraph f.trunk.length) f.hubVertex f.position ≤ 1 := by
  classical
  unfold externalDegree
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ea := (Finset.mem_filter.mp ha).2
  have eb := (Finset.mem_filter.mp hb).2
  change 0 + 1 = a.val ∨ a.val + 1 = 0 at ea
  change 0 + 1 = b.val ∨ b.val + 1 = 0 at eb
  exact Fin.ext (by omega)

theorem graph_same_saturated (f : ForkState) (h : f.hub = f.leaf) (k : 1 ≤ f.leaves) :
    Saturated (pathGraph f.trunk.length) f.hubVertex f.leaf f.position := by
  intro _
  have hh : f.position.color (.inl f.hubVertex) = f.leaf := h
  have hzero : f.leaf ≠ f.leaf.other := Ne.symm (Stone.other_ne_self _)
  rw [graph_leafCount f f.leaf.other, graph_leafCount f f.leaf, ite_eq_right hzero,
    ite_eq_left rfl]
  simp only [extraLeaf, hh, ite_true, Nat.zero_add, Nat.add_zero]
  exact (graph_externalDegree_le f).trans k

/-- For a monochromatic hub and its leaves, one leaf reaches the saturation threshold. -/
theorem graphValue_same_leaf_count (f : ForkState) (hh : f.hub = f.leaf) (hk : 1 ≤ f.leaves) :
    f.graphValue = ({f with leaves := 1} : ForkState).graphValue := by
  let g : ForkState := {f with leaves := 1}
  change Robust.value (pendantGraph (pathGraph f.trunk.length) f.hubVertex (Fin f.leaves))
    f.position =
      Robust.value (pendantGraph (pathGraph f.trunk.length) f.hubVertex (Fin 1)) g.position
  apply pendant_saturation (c := f.leaf)
  refine ⟨?_, fun _ => rfl, ?_, graph_same_saturated f hh hk,
    graph_same_saturated g hh (show 1 ≤ 1 from le_rfl)⟩
  · exact (graph_baseOccupied f).trans (graph_baseOccupied g).symm
  · intro _
    have hf := graph_leafCount f f.leaf.other
    have hg := graph_leafCount g f.leaf.other
    apply hf.trans
    apply Eq.trans _ hg.symm
    · change (if f.leaf = f.leaf.other then f.leaves else 0) =
        if f.leaf = f.leaf.other then 1 else 0
      simp [Ne.symm (Stone.other_ne_self f.leaf)]

private def univEquiv (α : Type) [Fintype α] : ↥(Finset.univ : Finset α) ≃ α :=
  Equiv.subtypeUnivEquiv Finset.mem_univ

/-- With one pendant, the actual graph is the ordinary path starting at that pendant. -/
theorem graphValue_one_leaf (leaf hub : Stone) (stem : Word) :
    (⟨1, leaf, hub, stem⟩ : ForkState).graphValue = Xxoxxo.value (leaf :: hub :: stem) := by
  let f : ForkState := ⟨1, leaf, hub, stem⟩
  let w := leaf :: hub :: stem
  let v : f.Vertex ≃ Fin w.length :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 f.trunk.length)))
  let e : ↥f.position.occupied ≃ ↥(pathPosition w).occupied :=
    (univEquiv _).trans (v.trans (univEquiv _).symm)
  have inl_val (i : Fin f.trunk.length) : (v (.inl i)).val = 1 + i.val := by
    simp [v, finSumFinEquiv_apply_right, f, Fin.natAdd, finCongr]
    rfl
  have inr_val (i : Fin 1) : (v (.inr i)).val = 0 := by
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [← value_path w]
  change Robust.value f.graph f.position = Robust.value (pathGraph w.length) (pathPosition w)
  apply value_congr e
  · rintro ⟨i | i, _⟩
    · change f.trunk[i.val] = w[(v (.inl i)).val]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, inl_val]
      rw [Nat.add_comm]
      rfl
    · change leaf = w[(v (.inr i)).val]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, inr_val]
      rfl
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩
    · change (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
        (v (.inl i)).val + 1 = (v (.inl j)).val ∨ (v (.inl j)).val + 1 = (v (.inl i)).val
      rw [inl_val, inl_val]
      omega
    · change (i = f.hubVertex) ↔ (v (.inl i)).val + 1 = (v (.inr j)).val ∨
        (v (.inr j)).val + 1 = (v (.inl i)).val
      rw [inl_val, inr_val, Fin.ext_iff]
      change i.val = 0 ↔ 1 + i.val + 1 = 0 ∨ 0 + 1 = 1 + i.val
      omega
    · change (j = f.hubVertex) ↔ (v (.inr i)).val + 1 = (v (.inl j)).val ∨
        (v (.inl j)).val + 1 = (v (.inr i)).val
      rw [inr_val, inl_val, Fin.ext_iff]
      change j.val = 0 ↔ 0 + 1 = 1 + j.val ∨ 1 + j.val + 1 = 0
      omega
    · change False ↔ (v (.inr i)).val + 1 = (v (.inr j)).val ∨
        (v (.inr j)).val + 1 = (v (.inr i)).val
      rw [inr_val, inr_val]
      decide

end ForkState

/-- The finite shift range in the phase-two, two-leaf fork family. -/
theorem fork_shift_checks (n : ℕ) (hub last : Stone) (h₁ : 34 ≤ n) (h₂ : n < 74) :
    (referenceFork n hub last).value = (referenceFork (n - 6) hub last).value + up := by
  interval_cases n <;> cases hub <;> cases last
  apply_finite_rows Xxoxxo.Robust.Data fork_shift 34 74 1 1

/-- The two move witnesses at each reference fork. -/
theorem fork_witness_checks (n : ℕ) (hub last : Stone) (h₁ : 62 ≤ n) (h₂ : n < 68) :
    (∃ l ∈ (referenceFork n hub last).optionValues ForkState.value .x,
      (referenceFork n hub last).value ≤ l + 2 • up) ∧
    (∃ r ∈ (referenceFork n hub last).optionValues ForkState.value .o,
      r + up ≤ (referenceFork n hub last).value + star) := by
  interval_cases n <;> cases hub <;> cases last
  apply_finite_rows Xxoxxo.Robust.Data fork_witness 62 68 1 1

/-- The block values of the finite two-leaf fork recurrence. -/
theorem fork_base_checks (t : ℕ) (ht : t < 24) :
    (blockFork 2 t).value = ((t + 1) / 2) • up := by
  interval_cases t
  apply_finite_rows Xxoxxo.Robust.Data fork_base 0 24 0 1

private theorem conjugate_repeat (t : ℕ) :
    .x :: repeatWord [.o, .x, .x] t = repeatWord [.x, .o, .x] t ++ [.x] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [repeatWord_succ [.o, .x, .x], repeatWord_succ [.x, .o, .x]]
    change .x :: .o :: .x :: (.x :: repeatWord [.o, .x, .x] t) =
      .x :: .o :: .x :: (repeatWord [.x, .o, .x] t ++ [.x])
    rw [ih]

private theorem rotated_letter (i : ℕ) :
    backgroundLetter [.x, .o, .x] i = pattern (i + 1) := by
  have hm : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold backgroundLetter pattern
  change ((([.x, .o, .x] : Word)[i % 3]?).getD .x) = _
  rw [hm]
  rcases hc with h | h | h <;> rw [h] <;> decide

private theorem forkPath_eq_family (t : ℕ) :
    forkPath t = family (3 * t + 2) ⟨1, .x, .x⟩ := by
  let e : PathEnds [.x, .o, .x] := ⟨0, .x, .x⟩
  have h := padded_repeatWord_eq_pathFamily t [.x] [.x] (by decide) (by decide) e
    (by decide) (by rfl) (by
      change (Stone.x :: (repeatWord [.x, .o, .x] t ++ [.x])).getLast? = some Stone.x
      simp [List.getLast?_cons])
  have hw : forkPath t = [.x] ++ repeatWord [.x, .o, .x] t ++ [.x] := by
    change .x :: (.x :: repeatWord [.o, .x, .x] t) = _
    rw [conjugate_repeat]
    rfl
  rw [hw, h]
  have hn : ([Stone.x] : Word).length + ([.x, .o, .x] : Word).length * t +
      ([Stone.x] : Word).length = 3 * t + 2 := by simp; omega
  rw [hn]
  unfold pathFamily family
  congr 1
  funext i
  simp [PathEnds.color, Ends.color, e, rotated_letter, Nat.add_comm]

private theorem forkPath_value (t : ℕ) : Xxoxxo.value (forkPath t) = ((t + 1) / 2) • up := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 12
    · interval_cases t
      apply_finite_rows Xxoxxo.Robust.Data fork_path_base 0 12 0 1
    have h := endpoint_periodicity_four_touch (3 * (t - 2) + 2) ⟨1, .x, .x⟩ (by omega)
    rw [show 3 * (t - 2) + 2 + 6 = 3 * t + 2 by omega, ← forkPath_eq_family,
      ← forkPath_eq_family] at h
    rw [h, ih (t - 2) (by omega), show (t + 1) / 2 = ((t - 2 + 1) / 2) + 1 by omega,
      add_nsmul, one_nsmul]

/-- The branching fork has value ceiling(t/2) ups for every positive number of pendants. -/
theorem fork_value_via_path (k t : ℕ) (hk : 1 ≤ k) :
    (blockFork k t).graphValue = ((t + 1) / 2) • up := by
  rw [ForkState.graphValue_same_leaf_count (blockFork k t) rfl hk]
  exact (ForkState.graphValue_one_leaf .x .x _).trans (forkPath_value t)

end Xxoxxo.Robust

end
