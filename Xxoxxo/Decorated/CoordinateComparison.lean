/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.Coordinates
public import Xxoxxo.Decorated.Induction
public import Mathlib.Data.Fintype.Sigma

/-! # Turning a finite coordinate box into comparison references -/

public noncomputable section

namespace Xxoxxo.Decorated

open Affine StockGame

/-- Direct domination at a cut supplies a verified reference in either direction,
also when the proposed anchor bounds the unshifted cut in that direction. -/
theorem Reference.verified_of_direct {d : ℕ} (Q : Cut) (A : Game.{0}) (K : Fin d → Cut)
    (p : Player) (base : ComparisonFor p A Q.value)
    (h : ∀ i, p.cases (Q.LowerWitness (K i)) (Q.UpperWitness (K i))) :
    (⟨d, A, Q, fun i => (K i).value⟩ : Reference).Verified p := by
  intro m
  let ks := copies (Finset.univ : Finset (Fin d)).toList m
  have htotal : ((⟨d, A, Q, fun i => (K i).value⟩ : Reference).shift m) =
      Cut.total (ks.map K) := by simp only [Reference.shift, Cut.total, List.map_map]; rfl
  change ComparisonFor p (A + (⟨d, A, Q, fun i => (K i).value⟩ : Reference).shift m)
    (Q.translate ((⟨d, A, Q, fun i => (K i).value⟩ : Reference).shift m)).value
  rw [htotal]
  cases p with
  | left =>
    exact (add_le_add base le_rfl).trans (Q.value_add_le_translate _ fun k hk => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
      exact h i)
  | right =>
    exact (Q.translate_le_value_add _ fun k hk => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
      exact h i).trans (add_le_add base le_rfl)

namespace CoordinateWindow

variable {d : ℕ} {Tag : Type*} [Finite Tag]
  {C G : Tag × (Fin d → ℕ) → Game.{0}} {M : MoveSystem (Tag × (Fin d → ℕ))}

/-- Each type has a finite coordinate box of references. A verified strategy
at each reference and the exceptional comparisons settle the whole assignment. -/
theorem comparison_of_typed_box
    (W : (a : Tag) → CoordinateWindow (Fin d) (fun x => C (a, x)) (fun x => M.cut C (a, x)))
    (actual : ∀ x, G x = (M.cut G x).value) (p : Player)
    (exceptions : Finset (Tag × (Fin d → ℕ)))
    (base : ∀ x ∈ exceptions, ComparisonFor p (C x) (G x))
    (checked : ∀ a (b : (i : Fin d) → Fin ((W a).threshold i + (W a).width i)),
      let x := (a, fun i => (b i).val)
      (⟨d, C x, M.cut C x, (W a).step⟩ : Reference).Verified p)
    (x : Tag × (Fin d → ℕ)) : ComparisonFor p (C x) (G x) := by
  let Box := Σ a : Tag, (i : Fin d) → Fin ((W a).threshold i + (W a).width i)
  let R (b : Box) : Reference :=
    ⟨d, C (b.1, fun i => (b.2 i).val), M.cut C (b.1, fun i => (b.2 i).val), (W b.1).step⟩
  let : Fintype Tag := Fintype.ofFinite Tag
  let : Fintype Box := inferInstanceAs (Fintype (Σ a : Tag, (i : Fin d) →
    Fin ((W a).threshold i + (W a).width i)))
  apply comparison_of_references M actual p exceptions Finset.univ R base
    (fun b _ => checked b.1 b.2)
  rintro ⟨a, y⟩ _
  obtain ⟨hC, hQ⟩ := (W a).compress y
  refine ⟨⟨a, (W a).reference y⟩, Finset.mem_univ _, (W a).multiplicity y, ?_, ?_⟩
  · rw [hC]
    cases p <;> exact le_rfl
  · rw [hQ.value_eq]
    cases p <;> exact le_rfl

end CoordinateWindow
end Xxoxxo.Decorated

end
