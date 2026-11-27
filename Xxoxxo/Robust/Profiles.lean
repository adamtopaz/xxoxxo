/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game.Short
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-! # Outcome profiles of short game values

A probe subtracts a known short game and records Left's two winning flags.
The topology of pointwise convergence records eventual agreement at each probe.
The obstruction to continuous addition only needs a strictly increasing sequence
whose profiles converge.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Filter Topology

/-- Left wins moving first, and Left wins moving second, respectively. -/
@[expose] def outcome (g : ShortValue) : Bool × Bool := by
  classical exact (decide (¬g ≤ 0), decide (0 ≤ g))

/-- The product of four-point discrete outcome spaces, one for each probe. -/
abbrev ProfileSpace := ShortValue → Bool × Bool

/-- All outcomes of a game in differences against short probes. -/
@[expose] def profile (g : ShortValue) : ProfileSpace := fun a ↦ outcome (g - a)

/-- At the probe itself the second player wins, which characterizes equality. -/
theorem outcome_sub_second_iff {g a : ShortValue} :
    profile g a = (false, true) ↔ g = a := by
  classical
  change (decide (¬g - a ≤ 0), decide (0 ≤ g - a)) = (false, true) ↔ _
  rw [Prod.ext_iff]
  simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq, sub_nonpos, sub_nonneg]
  exact le_antisymm_iff.symm

theorem profile_injective : Function.Injective profile := by
  intro g h e
  exact outcome_sub_second_iff.mp ((congrFun e h).trans (outcome_sub_second_iff.mpr rfl))

/-- The closure of short values in the full product. -/
abbrev ProfileCompletion := ↥(closure (Set.range profile))

/-- The image of a short value in the completion. -/
def toProfile (g : ShortValue) : ProfileCompletion :=
  ⟨profile g, subset_closure ⟨g, rfl⟩⟩

private def translateProfile (h : ShortValue) (f : ProfileSpace) : ProfileSpace :=
  fun a ↦ f (a - h)

private theorem translate_profile (g h : ShortValue) :
    translateProfile h (profile g) = profile (g + h) := by
  funext a
  exact congrArg outcome (show g - (a - h) = g + h - a by abel)

private theorem continuous_translate (h : ShortValue) : Continuous (translateProfile h) :=
  continuous_pi fun a ↦ continuous_apply (a - h)

/-- Translate by a fixed short value, using subtraction on the probe index. -/
def translate (h : ShortValue) (f : ProfileCompletion) : ProfileCompletion :=
  ⟨translateProfile h f.val, (Set.MapsTo.closure (t := Set.range profile) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨g + h, (translate_profile g h).symm⟩) (continuous_translate h)) f.property⟩

@[simp] theorem translate_toProfile (g h : ShortValue) :
    translate h (toProfile g) = toProfile (g + h) := Subtype.ext (translate_profile g h)

theorem continuous_translate_completion (h : ShortValue) : Continuous (translate h) :=
  ((continuous_translate h).comp continuous_subtype_val).subtype_mk _

private def negateProfile (f : ProfileSpace) : ProfileSpace :=
  fun a ↦ (!(f (-a)).2, !(f (-a)).1)

private theorem negate_profile (g : ShortValue) : negateProfile (profile g) = profile (-g) := by
  classical
  funext a
  change (!(outcome (g - -a)).2, !(outcome (g - -a)).1) = outcome (-g - a)
  rw [show -g - a = -(g - -a) by abel]
  simp only [outcome, neg_nonpos, neg_nonneg, decide_not, Bool.not_not]

private theorem continuous_negate : Continuous negateProfile := by
  apply continuous_pi
  intro a
  apply Continuous.prodMk
  · exact continuous_of_discreteTopology.comp (continuous_snd.comp (continuous_apply (-a)))
  · exact continuous_of_discreteTopology.comp (continuous_fst.comp (continuous_apply (-a)))

/-- Conjugation exchanges the players and negates the probe. -/
def negate (f : ProfileCompletion) : ProfileCompletion :=
  ⟨negateProfile f.val, (Set.MapsTo.closure (t := Set.range profile) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨-g, (negate_profile g).symm⟩) continuous_negate) f.property⟩

@[simp] theorem negate_toProfile (g : ShortValue) : negate (toProfile g) = toProfile (-g) :=
  Subtype.ext (negate_profile g)

theorem continuous_negate_completion : Continuous negate :=
  (continuous_negate.comp continuous_subtype_val).subtype_mk _

/-- Stabilization at every probe gives convergence to an element of the closure. -/
theorem exists_profile_limit {s : ℕ → ShortValue}
    (h : ∀ a, ∃ v, ∀ᶠ n in atTop, profile (s n) a = v) :
    ∃ x : ProfileCompletion, Tendsto (fun n ↦ toProfile (s n)) atTop (𝓝 x) := by
  choose f hf using h
  have ht : Tendsto (fun n ↦ profile (s n)) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_nhds_of_eventually_eq (hf a)
  refine ⟨⟨f, mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨s n, rfl⟩)⟩, ?_⟩
  exact tendsto_subtype_rng.mpr ht

/-- A sequence tends to a short value precisely when it is eventually that value. -/
theorem tendsto_toProfile_iff {s : ℕ → ShortValue} (a : ShortValue) :
    Tendsto (fun n ↦ toProfile (s n)) atTop (𝓝 (toProfile a)) ↔ ∀ᶠ n in atTop, s n = a := by
  constructor
  · intro h
    have ht := ((continuous_apply a).comp continuous_subtype_val).continuousAt.tendsto.comp h
    have ht' : Tendsto (fun n ↦ profile (s n) a) atTop (𝓝 (profile a a)) := ht
    rw [nhds_discrete, tendsto_pure] at ht'
    exact ht'.mono fun n hn ↦ outcome_sub_second_iff.mp (hn.trans (outcome_sub_second_iff.mpr rfl))
  · intro h
    exact tendsto_nhds_of_eventually_eq (h.mono fun n hn ↦ congrArg toProfile hn)

/-- A convergent strictly increasing sequence obstructs joint continuity of any
extension of addition to the completion. -/
theorem no_continuous_add_of_strict_limit {s : ℕ → ShortValue} {x : ProfileCompletion}
    (hs : StrictMono s) (ht : Tendsto (fun n ↦ toProfile (s n)) atTop (𝓝 x)) :
    ¬∃ add : ProfileCompletion × ProfileCompletion → ProfileCompletion,
      Continuous add ∧ ∀ g h, add (toProfile g, toProfile h) = toProfile (g + h) := by
  rintro ⟨add, hc, he⟩
  have hneg := continuous_negate_completion.continuousAt.tendsto.comp ht
  have hsum := hc.continuousAt.tendsto.comp (ht.prodMk_nhds hneg)
  have hdiff := hc.continuousAt.tendsto.comp
    ((ht.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hneg)
  let y := add (x, negate x)
  have hz : Tendsto (fun _ : ℕ ↦ toProfile 0) atTop (𝓝 y) := by
    simpa only [Function.comp_def, negate_toProfile, he, add_neg_cancel, y] using hsum
  have hy : y = toProfile 0 := tendsto_nhds_unique hz tendsto_const_nhds
  have hd : Tendsto (fun n ↦ toProfile (s (n + 1) + -s n)) atTop (𝓝 y) := by
    simpa only [Function.comp_def, negate_toProfile, he, y] using hdiff
  rw [hy, tendsto_toProfile_iff] at hd
  obtain ⟨n, hn⟩ := hd.exists
  exact (hs (Nat.lt_succ_self n)).ne' (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hn))

end Xxoxxo.Robust
end
