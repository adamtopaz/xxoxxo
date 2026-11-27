/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.ShortArena
public import Xxoxxo.Decorated.Direct
public import Xxoxxo.Decorated.StockStrategies
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Range

/-! # The direct comparison test inside the bounded strategy game -/

public noncomputable section

namespace Xxoxxo.Decorated

open Affine StockGame
open scoped IGame

/-- The actual short form of a cut with specified short option presentations. -/
def shortFormOfCut (L R : List ShortForm) : ShortForm := by
  let raw (K : List ShortForm) := optionSet (K.map Subtype.val)
  refine ⟨!{raw L | raw R}, IGame.Short.mk ?_⟩
  have finite (K : List ShortForm) : (raw K).Finite := Set.finite_range _
  have short (K : List ShortForm) (y) (hy : y ∈ raw K) : IGame.Short y := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (mem_optionSet.mp hy)
    exact g.property
  rintro (_ | _) <;> simp only [IGame.moves_left_ofSets, IGame.moves_right_ofSets]
  · exact ⟨finite L, short L⟩
  · exact ⟨finite R, short R⟩

theorem shortFormOfCut_value (L R : List ShortForm) :
    (shortFormOfCut L R).value =
      gameFromOptions (L.map ShortForm.value) (R.map ShortForm.value) := by
  change Game.mk !{optionSet (L.map Subtype.val) | optionSet (R.map Subtype.val)} =
    gameFromOptions (L.map ShortForm.value) (R.map ShortForm.value)
  rw [← gameFromOptions_map_mk]
  simp only [List.map_map]
  rfl

private theorem mem_cut_form_moves (L R : List ShortForm) (h : ShortForm) (p : Player) :
    h ∈ (shortFormOfCut L R).moves p ↔ h ∈ p.cases L R := by
  rw [ShortForm.mem_moves]
  change h.val ∈ (!{optionSet (L.map Subtype.val) | optionSet (R.map Subtype.val)} : IGame).moves
    p ↔ _
  cases p <;> simp [h.property]

private theorem neg_mirrors {x y : ShortForm} {p : Player} (h : y ∈ x.neg.moves (-p)) :
    y.neg ∈ x.moves p := by
  rw [ShortForm.mem_moves] at h ⊢
  change y.val ∈ (-x.val).moves (-p) at h
  rw [IGame.moves_neg, Set.mem_neg, neg_neg] at h
  exact h

/-- At cutoff two, the direct witnesses give all the bounded comparison tests for the
cut whose anchor is its untranslated value. This applies to both inequalities. -/
theorem short_stock_direct_tests {I : Type*} [DecidableEq I] [Fintype I]
    (K : I → ShortForm) (L R : List ShortForm) (winner : Player)
    (witness : ∀ i, let Q : Cut := ⟨L.map ShortForm.value, R.map ShortForm.value⟩
      let D : Cut :=
        ⟨((K i).moves .left).map ShortForm.value, ((K i).moves .right).map ShortForm.value⟩
      winner.cases (Q.LowerWitness D) (Q.UpperWitness D)) :
    let P := shortStock K L R
    letI : DecidableEq ShortForm := Classical.decEq _
    ∀ c : I → Fin 3,
      let stock := copies Finset.univ.toList (fun i => (c i).val)
      let wild := Finset.univ.filter (fun i => (c i).val = 2)
      let s := Slot.active (shortFormOfCut L R).neg :: stock.map Slot.fresh
      P.Passes (P.stockValue stock) wild winner ((s.map (P.arena.rank ∘ P.node)).sum + 1)
        (-winner) s := by
  dsimp only
  let : DecidableEq ShortForm := Classical.decEq _
  let P := shortStock K L R
  intro c
  let stock := copies (Finset.univ : Finset I).toList (fun i => (c i).val)
  let wild := (Finset.univ : Finset I).filter (fun i => (c i).val = 2)
  let main := (shortFormOfCut L R).neg
  let s := Slot.active main :: stock.map Slot.fresh
  change P.Passes (P.stockValue stock) wild winner _ (-winner) s
  apply (P.passes_rank_iff _ _ _ _ _ _ (Nat.lt_succ_self _)).mpr
  refine ⟨2, ?_⟩
  refine P.passes_of_direct_witness winner main
    (fun i => ⟨((K i).moves .left).map ShortForm.value, ((K i).moves .right).map ShortForm.value⟩)
    stock wild ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hc : (c i).val = 2 := (Finset.mem_filter.mp hi).2
    have hu : ((Finset.univ : Finset I).toList).count i = 1 :=
      List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)
    have hcount : stock.count i = 2 := by simpa only [stock, count_copies, hu, one_mul] using hc
    change 2 ≤ s.count (.fresh i)
    have hmap := List.count_map_of_injective stock (Slot.fresh (N := ShortForm))
      (fun _ _ h => Slot.fresh.inj h) i
    have hm : 2 ≤ (stock.map (Slot.fresh (N := ShortForm))).count (.fresh i) := by
      rw [hmap, hcount]
    simpa [s] using hm
  · change (shortFormOfCut L R).neg.value =
      -gameFromOptions (L.map ShortForm.value) (R.map ShortForm.value)
    rw [ShortForm.value_neg, shortFormOfCut_value]
  · intro i
    change (K i).neg.value = -gameFromOptions (((K i).moves .left).map ShortForm.value)
      (((K i).moves .right).map ShortForm.value)
    rw [ShortForm.value_neg, ← ShortForm.value_eq_options]
  · intro h hh
    have hmove := neg_mirrors (x := shortFormOfCut L R) hh
    refine ⟨h.neg, (mem_cut_form_moves L R _ _).mp hmove, ?_⟩
    change h.value = -h.neg.value
    rw [ShortForm.value_neg, neg_neg]
  · intro i h hh
    have hmove := neg_mirrors (x := K i) hh
    refine ⟨h.neg.value, ?_, ?_⟩
    · cases winner <;> exact List.mem_map_of_mem hmove
    · change h.value = -h.neg.value
      rw [ShortForm.value_neg, neg_neg]
  · exact witness

end Xxoxxo.Decorated

end
