/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut
public import Mathlib.Data.Finset.Basic

/-!
# Affine comparison from finite data

Each move is a finite sum of smaller states and a fixed game. Evaluating a move at a proposal
instead of the actual values gives a proposed cut. It is enough to compare the proposal with
its cut at finitely many reference states, and to verify that the corresponding moves in the
increment games are dominated. A well-founded induction transfers the resulting comparison
with proposed cuts to a comparison with actual values.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine

universe u

/-- A move replaces a state by the disjunctive sum of its fragments and a fixed game. -/
structure Move (State : Type u) where
  fragments : List State
  fixed : Game.{0}

/-- Evaluate a move using an assignment of values to states. -/
def Move.eval {State : Type u} (C : State → Game.{0}) (m : Move State) : Game.{0} :=
  (m.fragments.map C).sum + m.fixed

theorem Move.eval_mono {State : Type u} {C G : State → Game.{0}} (m : Move State)
    (h : ∀ y ∈ m.fragments, C y ≤ G y) : m.eval C ≤ m.eval G := by
  have hSum (ys : List State) :
      (∀ y ∈ ys, C y ≤ G y) → (ys.map C).sum ≤ (ys.map G).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h y (List.mem_cons_self ..))
        (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
  exact add_le_add (hSum m.fragments h) le_rfl

/-- A finite list of moves at each state, with a well-founded order on their fragments. -/
structure MoveSystem (State : Type u) where
  smaller : State → State → Prop
  wellFounded : WellFounded smaller
  moves : Player → State → List (Move State)
  move_smaller : ∀ p x m, m ∈ moves p x → ∀ y, y ∈ m.fragments → smaller y x

namespace MoveSystem

variable {State : Type u}

/-- The cut at a state obtained by evaluating all its moves with the given assignment. -/
def cut (M : MoveSystem State) (C : State → Game.{0}) (x : State) : Cut :=
  ⟨(M.moves .left x).map (Move.eval C), (M.moves .right x).map (Move.eval C)⟩

@[simp] theorem cut_options (M : MoveSystem State) (C : State → Game.{0}) (x : State)
    (p : Player) : (M.cut C x).options p = (M.moves p x).map (Move.eval C) := by
  cases p <;> rfl

private def cutBelow (M : MoveSystem State) (x : State)
    (next : ∀ y, M.smaller y x → Game.{0}) : Cut :=
  let opts (p : Player) := (M.moves p x).attach.map fun m ↦
    (m.val.fragments.attach.map fun y ↦ next y.val (M.move_smaller p x m.val m.property
      y.val y.property)).sum + m.val.fixed
  ⟨opts .left, opts .right⟩

/-- The normal-play value of a move system by well-founded recursion. -/
@[no_expose] def value (M : MoveSystem State) : State → Game.{0} :=
  M.wellFounded.fix fun x next ↦ (M.cutBelow x next).value

/-- The recursively constructed value satisfies the actual-value cut equation. -/
theorem value_eq_cut (M : MoveSystem State) (x : State) :
    M.value x = (M.cut M.value x).value := by
  conv_lhs =>
    unfold value
    rw [WellFounded.fix_eq]
  change (M.cutBelow x fun y _ ↦ M.value y).value = _
  have h (p : Player) : (M.cutBelow x fun y _ ↦ M.value y).options p =
      (M.moves p x).map (Move.eval M.value) := by
    have hp : (M.cutBelow x fun y _ ↦ M.value y).options p =
        (M.moves p x).attach.map (fun m ↦
          (m.val.fragments.attach.map fun y ↦ M.value y.val).sum + m.val.fixed) := by
      cases p <;> rfl
    rw [hp]
    simp only [List.attach_map_val]
    exact List.attach_map_val (f := Move.eval M.value)
  exact Cut.SameOptions.value_eq fun p g ↦ by rw [h, cut_options]

/-- The proposed cut comparison follows from comparisons at all smaller states. -/
theorem cut_value_mono (M : MoveSystem State) {C G : State → Game.{0}} (x : State)
    (h : ∀ y, M.smaller y x → C y ≤ G y) : (M.cut C x).value ≤ (M.cut G x).value := by
  have move_le (p : Player) (m : Move State) (hm : m ∈ M.moves p x) : m.eval C ≤ m.eval G :=
    m.eval_mono fun y hy ↦ h y (M.move_smaller p x m hm y hy)
  apply gameFromOptions_le_of_domination
  · intro g hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    exact ⟨m.eval G, List.mem_map_of_mem hm, move_le .left m hm⟩
  · intro g hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    exact ⟨m.eval C, List.mem_map_of_mem hm, move_le .right m hm⟩

end MoveSystem

/-- The finite exceptions and reference states for an affine comparison.

The copies chosen for a state can be any list whose entries occur in its reference's increment
list. Each increment therefore occurs with an arbitrary nonnegative multiplicity.
-/
structure ReferenceCover {State : Type u} (C : State → Game.{0}) (Q : State → Cut) where
  exceptions : Finset State
  references : Finset State
  increments : State → List Cut
  covariant : ∀ x, x ∉ exceptions → ∃ b ∈ references, ∃ ks : List Cut,
    (∀ K ∈ ks, K ∈ increments b) ∧
    C x = C b + Cut.total ks ∧ (Q x).SameOptions ((Q b).translate (Cut.total ks))

/-- The lower comparison follows from the exceptions, reference cuts and Left witnesses. -/
theorem lower {State : Type u} (M : MoveSystem State) {C G : State → Game.{0}}
    (actual : ∀ x, G x = (M.cut G x).value) (cover : ReferenceCover C (M.cut C))
    (exceptional : ∀ x ∈ cover.exceptions, C x ≤ G x)
    (reference : ∀ b ∈ cover.references, C b ≤ (M.cut C b).value)
    (witnesses : ∀ b ∈ cover.references, ∀ K ∈ cover.increments b, (M.cut C b).LowerWitness K)
    (x : State) : C x ≤ G x := by
  classical
  induction x using M.wellFounded.induction with
  | h x ih =>
    by_cases hx : x ∈ cover.exceptions
    · exact exceptional x hx
    obtain ⟨b, hb, ks, hks, hC, hQ⟩ := cover.covariant x hx
    calc
      C x = C b + Cut.total ks := hC
      _ ≤ (M.cut C b).value + Cut.total ks := add_le_add (reference b hb) le_rfl
      _ ≤ ((M.cut C b).translate (Cut.total ks)).value :=
        (M.cut C b).value_add_le_translate ks fun K hK ↦ witnesses b hb K (hks K hK)
      _ = (M.cut C x).value := hQ.value_eq.symm
      _ ≤ (M.cut G x).value := M.cut_value_mono x ih
      _ = G x := (actual x).symm

/-- The upper comparison follows from the exceptions, reference cuts and Right witnesses. -/
theorem upper {State : Type u} (M : MoveSystem State) {C G : State → Game.{0}}
    (actual : ∀ x, G x = (M.cut G x).value) (cover : ReferenceCover C (M.cut C))
    (exceptional : ∀ x ∈ cover.exceptions, G x ≤ C x)
    (reference : ∀ b ∈ cover.references, (M.cut C b).value ≤ C b)
    (witnesses : ∀ b ∈ cover.references, ∀ K ∈ cover.increments b, (M.cut C b).UpperWitness K)
    (x : State) : G x ≤ C x := by
  classical
  induction x using M.wellFounded.induction with
  | h x ih =>
    by_cases hx : x ∈ cover.exceptions
    · exact exceptional x hx
    obtain ⟨b, hb, ks, hks, hC, hQ⟩ := cover.covariant x hx
    calc
      G x = (M.cut G x).value := actual x
      _ ≤ (M.cut C x).value := M.cut_value_mono x ih
      _ = ((M.cut C b).translate (Cut.total ks)).value := hQ.value_eq
      _ ≤ (M.cut C b).value + Cut.total ks :=
        (M.cut C b).translate_le_value_add ks fun K hK ↦ witnesses b hb K (hks K hK)
      _ ≤ C b + Cut.total ks := add_le_add (reference b hb) le_rfl
      _ = C x := hC.symm

/-- Matching comparisons on the same proposal prove its exact value at every state. -/
theorem exact_value {State : Type u} (M : MoveSystem State) {C G : State → Game.{0}}
    (actual : ∀ x, G x = (M.cut G x).value) (cover : ReferenceCover C (M.cut C))
    (exceptional : ∀ x ∈ cover.exceptions, C x = G x)
    (reference : ∀ b ∈ cover.references, C b = (M.cut C b).value)
    (witnesses : ∀ b ∈ cover.references, ∀ K ∈ cover.increments b,
      (M.cut C b).LowerWitness K ∧ (M.cut C b).UpperWitness K)
    (x : State) : C x = G x := by
  refine le_antisymm (lower M actual cover ?_ ?_ ?_ x) (upper M actual cover ?_ ?_ ?_ x)
  · exact fun x hx ↦ (exceptional x hx).le
  · exact fun b hb ↦ (reference b hb).le
  · exact fun b hb K hK ↦ (witnesses b hb K hK).1
  · exact fun x hx ↦ (exceptional x hx).ge
  · exact fun b hb ↦ (reference b hb).ge
  · exact fun b hb K hK ↦ (witnesses b hb K hK).2

end Xxoxxo.Affine

end
