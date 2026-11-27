/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ShortTranslation
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Nat.Find
import Xxoxxo.Board.Symmetry

/-!
# From short torsion representatives to a ranked arena

Each subgroup value has a chosen short form whose descendants stay in the
subgroup. Choosing a form of minimal rank among those presentations makes
every induced edge on the subgroup strictly decrease rank.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

/-- Every element has a short representative whose followers have values in the subgroup. -/
@[expose] def HasShortTorsionForms (T : AddSubgroup Game.{0}) : Prop :=
  ∀ γ : T, ∃ G : ShortForm, G.value = γ.val ∧
    ∀ f, IGame.WSubposition f G.val → Game.mk f ∈ T

private theorem minimal_forms (T : AddSubgroup Game.{0}) (h : HasShortTorsionForms T) :
    ∃ form : T → ShortForm,
      (∀ γ, (form γ).value = γ.val) ∧
      (∀ γ f, IGame.WSubposition f (form γ).val → Game.mk f ∈ T) ∧
      ∀ (γ : T) (G : ShortForm), G.value = γ.val →
        (∀ f, IGame.WSubposition f G.val → Game.mk f ∈ T) → (form γ).rank ≤ G.rank := by
  classical
  have ex (γ : T) : ∃ r : ℕ, ∃ G : ShortForm, G.rank = r ∧ G.value = γ.val ∧
      ∀ f, IGame.WSubposition f G.val → Game.mk f ∈ T := by
    obtain ⟨G, hG, hmem⟩ := h γ
    exact ⟨G.rank, G, rfl, hG, hmem⟩
  choose G hRank hValue hMem using fun γ : T ↦ Nat.find_spec (ex γ)
  refine ⟨G, hValue, hMem, fun γ H hH hm ↦ ?_⟩
  rw [hRank γ]
  exact Nat.find_min' (ex γ) ⟨H, rfl, hH, hm⟩

/-- The subgroup as a ranked arena, with the group element itself as its game value. -/
def torsionArena (T : AddSubgroup Game.{0}) (short : HasShortTorsionForms T) : Arena T := by
  classical
  let form := (minimal_forms T short).choose
  obtain ⟨hv, hm, hr⟩ := (minimal_forms T short).choose_spec
  let moves (γ : T) (p : Player) : List T :=
    ((form γ).moves p).attach.map (fun x ↦
      ⟨x.val.value, hm γ x.val.val
        (IGame.WSubposition.of_mem_moves ((ShortForm.mem_moves _ _ _).mp x.property))⟩)
  refine ⟨moves, fun γ ↦ (form γ).rank, ?_, Subtype.val, ?_⟩
  · intro γ p x hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    have hf := ShortForm.rank_lt_of_move f.property
    apply (hr _ f.val rfl ?_).trans_lt hf
    intro q hq
    exact hm γ q (hq.trans
      (IGame.WSubposition.of_mem_moves ((ShortForm.mem_moves _ _ _).mp f.property)))
  · intro γ
    have values (p : Player) :
        (moves γ p).map Subtype.val = ((form γ).moves p).map ShortForm.value := by
      unfold moves
      rw [List.map_map]
      exact List.attach_map_val (f := ShortForm.value)
    rw [values, values, ← (form γ).value_eq_options, hv γ]

@[simp] theorem torsionArena_value (T : AddSubgroup Game.{0}) (short : HasShortTorsionForms T)
    (γ : T) : (torsionArena T short).value γ = γ.val := by
  unfold torsionArena
  rfl

private def subgroupJumps (T : AddSubgroup Game.{0}) (short : HasShortTorsionForms T)
    (D : Cut) (options : ∀ p q, q ∈ D.options p → q ∈ T) : Jumps D (torsionArena T short) where
  next p γ := (D.options p).attach.map (fun q ↦
    ⟨γ.val + q.val, T.add_mem γ.property (options p q.val q.property)⟩)
  specification p γ g := by
    rw [List.map_map, List.mem_map]
    constructor
    · rintro ⟨q, _, he⟩
      refine ⟨q.val, q.property, ?_⟩
      simpa only [Function.comp_def, torsionArena_value] using he.symm
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, List.mem_attach _ _, by simp⟩

private def negativeCut (D : Cut) : Cut := ⟨D.right.map Neg.neg, D.left.map Neg.neg⟩

private theorem negativeCut_value (D : Cut) : (negativeCut D).value = -D.value := by
  exact (neg_gameFromOptions D.left D.right).symm

private theorem negativeCut_subgroup (T : AddSubgroup Game.{0}) (D : Cut)
    (options : ∀ p q, q ∈ D.options p → q ∈ T) :
    ∀ p q, q ∈ (negativeCut D).options p → q ∈ T := by
  intro p q hq
  have h : q ∈ (D.options (-p)).map Neg.neg := by
    cases p <;> exact hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
  exact T.neg_mem (options (-p) g hg)

/-- Translating a short cut by a nonnegative increment with finite torsion options
stabilizes both comparison flags by the explicit row-width cutoff. -/
theorem short_torsion_translation_stable_from_cutoff (A : ShortForm) (L R : List ShortForm)
    (D : Cut) (hD : 0 ≤ D.value) (T : AddSubgroup Game.{0}) [Finite T]
    (short : HasShortTorsionForms T) (options : ∀ p q, q ∈ D.options p → q ∈ T) :
    let cutoff := shortTranslationCutoff (Γ := T) A L R
    ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) =
      leftFlag p (((shortCut L R).translate (cutoff • D.value)).value -
        (A.value + cutoff • D.value)) :=
  short_translation_stable_from_cutoff A L R (torsionArena T short) D (negativeCut D)
    (negativeCut_value D) (subgroupJumps T short D options)
    (subgroupJumps T short (negativeCut D) (negativeCut_subgroup T D options))
    (⟨0, T.zero_mem⟩ : T) (by simp) hD

/-- The actual comparison flags eventually stabilize under the finite torsion hypotheses. -/
theorem short_torsion_translation_stable (A : ShortForm) (L R : List ShortForm)
    (D : Cut) (hD : 0 ≤ D.value) (T : AddSubgroup Game.{0}) [Finite T]
    (short : HasShortTorsionForms T) (options : ∀ p q, q ∈ D.options p → q ∈ T) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) =
      leftFlag p (((shortCut L R).translate (cutoff • D.value)).value -
        (A.value + cutoff • D.value)) :=
  ⟨_, short_torsion_translation_stable_from_cutoff A L R D hD T short options⟩

/-- Without a sign restriction, the same finite torsion hypotheses give periodic flags. -/
theorem short_torsion_translation_eventually_periodic (A : ShortForm) (L R : List ShortForm)
    (D : Cut) (T : AddSubgroup Game.{0}) [Finite T]
    (short : HasShortTorsionForms T) (options : ∀ p q, q ∈ D.options p → q ∈ T) :
    ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, ∀ p,
      leftFlag p (((shortCut L R).translate ((n + period) • D.value)).value -
        (A.value + (n + period) • D.value)) =
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) :=
  short_translation_eventually_periodic A L R (torsionArena T short) D (negativeCut D)
    (negativeCut_value D) (subgroupJumps T short D options)
    (subgroupJumps T short (negativeCut D) (negativeCut_subgroup T D options))
    (⟨0, T.zero_mem⟩ : T) (by simp)

end Xxoxxo.Robust

end
