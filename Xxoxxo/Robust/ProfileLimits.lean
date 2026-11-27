/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Profiles
public import Xxoxxo.Robust.Ideals
public import Xxoxxo.Robust.ShortTranslation
public import Xxoxxo.Decorated.Strict
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Abel

/-! # Stabilization gives genuinely new outcome profiles

For every probe, the finite comparison theorem eventually fixes both flags
of the normalized cut. In the example J the normalized values increase
strictly, which distinguishes the limit from every short value.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated Filter Topology

private def shortListForm (L R : List ShortForm) : ShortForm := by
  let raw (K : List ShortForm) := optionSet (K.map Subtype.val)
  refine ⟨!{raw L | raw R}, IGame.Short.mk ?_⟩
  have finite (K : List ShortForm) : (raw K).Finite := Set.finite_range _
  have short (K : List ShortForm) (y) (hy : y ∈ raw K) : IGame.Short y := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (mem_optionSet.mp hy)
    exact g.property
  rintro (_ | _) <;> simp only [IGame.moves_left_ofSets, IGame.moves_right_ofSets]
  · exact ⟨finite L, short L⟩
  · exact ⟨finite R, short R⟩

private theorem shortListForm_value (L R : List ShortForm) :
    (shortListForm L R).value = (shortCut L R).value := by
  change Game.mk !{optionSet (L.map Subtype.val) | optionSet (R.map Subtype.val)} = _
  rw [← gameFromOptions_map_mk]
  simp only [shortCut, Cut.value, List.map_map]
  rfl

/-- Subtract the total increment from a translated short cut. -/
def normalizedCut (L R : List ShortForm) (d : ShortValue) (n : ℕ) : ShortValue :=
  let shift (f : ShortForm) := ShortValue.presentation (f.toShortValue + n • d)
  (shortListForm (L.map shift) (R.map shift)).toShortValue - n • d

theorem normalizedCut_value (L R : List ShortForm) (d : ShortValue) (n : ℕ) :
    (normalizedCut L R d n).val = ((shortCut L R).translate (n • d.val)).value - n • d.val := by
  change (shortListForm _ _).value - n • d.val = _
  rw [shortListForm_value]
  simp only [shortCut, Cut.translate, List.map_map, Function.comp_def,
    ShortValue.presentation_value]
  rfl

private theorem profile_normalized (L R : List ShortForm) (d a : ShortValue) (n : ℕ) :
    profile (normalizedCut L R d n) a =
      let g := ((shortCut L R).translate (n • d.val)).value - (a.val + n • d.val)
      (leftFlag .left g, leftFlag .right g) := by
  classical
  have he : ((normalizedCut L R d n) - a).val =
      ((shortCut L R).translate (n • d.val)).value - (a.val + n • d.val) := by
    change (normalizedCut L R d n).val - a.val = _
    rw [normalizedCut_value]; abel
  change (decide (¬((normalizedCut L R d n) - a).val ≤ 0),
      decide (0 ≤ ((normalizedCut L R d n) - a).val)) = _
  rw [he]
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> simp [Wins]

/-- The normalized translated cuts have a limit in the outcome completion. -/
theorem normalizedCut_tendsto {Γ : Type*} [Finite Γ] (L R : List ShortForm)
    (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value) (d : ShortValue) (hd : d.val = D.value)
    (J : Jumps D T) (J' : Jumps D' T) (γ : Γ) (hγ : T.value γ = 0) (hD : 0 ≤ D.value) :
    ∃ x : ProfileCompletion, Tendsto (fun n ↦ toProfile (normalizedCut L R d n)) atTop (𝓝 x) := by
  apply exists_profile_limit
  intro a
  obtain ⟨c, hc⟩ := short_translation_stable a.presentation L R T D D' hneg J J' γ hγ hD
  refine ⟨profile (normalizedCut L R d c) a, eventually_atTop.mpr ⟨c, fun n hn ↦ ?_⟩⟩
  simpa only [profile_normalized, ShortValue.presentation_value, hd] using
    congrArg₂ Prod.mk (hc n hn .left) (hc n hn .right)

private def zeroForm : ShortForm := ⟨0, inferInstance⟩
private def starForm : ShortForm := ⟨IGame.star, inferInstance⟩
private def shortUp : ShortValue := ⟨up, ⟨⟨IGame.up, inferInstance⟩, rfl⟩⟩

/-- The normalized example Jₙ − n up, as a sequence of short values. -/
def normalizedJ : ℕ → ShortValue := normalizedCut [zeroForm] [zeroForm, starForm] shortUp

theorem normalizedJ_value (n : ℕ) : (normalizedJ n).val = jValue n - n • up := by
  rw [normalizedJ, normalizedCut_value]
  simp [shortCut, zeroForm, starForm, shortUp, Cut.translate, jValue, jCut, ShortForm.value,
    star, add_comm]

theorem strictMono_normalizedJ : StrictMono normalizedJ := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (normalizedJ n).val < (normalizedJ (n+1)).val
  rw [normalizedJ_value, normalizedJ_value, succ_nsmul, sub_lt_sub_iff]
  simpa only [add_assoc, add_left_comm, add_comm] using
    add_lt_add_left (jValue_add_up_lt_succ n) (n • up)

/-- The strictly increasing normalized example converges, with no short representative. -/
theorem exists_nonshort_profile :
    ∃ x : ProfileCompletion, Tendsto (fun n ↦ toProfile (normalizedJ n)) atTop (𝓝 x) ∧
      ∀ a, x ≠ toProfile a := by
  have h : ∀ a, ∃ v, ∀ᶠ n in atTop, profile (normalizedJ n) a = v := by
    intro a
    obtain ⟨c, hc⟩ := short_up_translation_stable a.presentation [zeroForm] [zeroForm, starForm]
    refine ⟨profile (normalizedJ c) a, eventually_atTop.mpr ⟨c, fun n hn ↦ ?_⟩⟩
    simpa only [normalizedJ, profile_normalized, ShortValue.presentation_value, shortUp] using
      congrArg₂ Prod.mk (hc n hn .left) (hc n hn .right)
  obtain ⟨x, hx⟩ := exists_profile_limit h
  refine ⟨x, hx, ?_⟩
  rintro a rfl
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_toProfile_iff a).mp hx)
  exact (strictMono_normalizedJ (Nat.lt_succ_self n)).ne
    ((hn n le_rfl).trans (hn (n+1) (Nat.le_succ _)).symm)

/-- No jointly continuous addition extends disjunctive sum in the outcome completion. -/
theorem no_continuous_add :
    ¬∃ add : ProfileCompletion × ProfileCompletion → ProfileCompletion,
      Continuous add ∧ ∀ g h, add (toProfile g, toProfile h) = toProfile (g + h) := by
  obtain ⟨_, ht, _⟩ := exists_nonshort_profile
  exact no_continuous_add_of_strict_limit strictMono_normalizedJ ht

/-- The same sequence has a nonprincipal supremum in the additive lower-set completion. -/
theorem normalizedJ_sup_nonprincipal (a : ShortValue) :
    (⨆ n, principal (normalizedJ n)) ≠ principal a :=
  iSup_principal_not_principal strictMono_normalizedJ a

end Xxoxxo.Robust
end
