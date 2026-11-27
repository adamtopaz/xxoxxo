/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Torsion
public import Xxoxxo.Decorated.ShortArena
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel

/-!
# Translated cuts with short anchor and options

Use the finite closure of the supplied forms under taking followers. A cut exit
pairs one cut option with an anchor follower. The pair arena represents their
disjunctive sum, so both row dimensions have explicit finite widths.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

/-- The finite collection of followers of the seeds, including the seeds themselves. -/
abbrev ShortFollowers (seeds : List ShortForm) :=
  {g : ShortForm // ∃ s ∈ seeds, IGame.WSubposition g.val s.val}

theorem finite_short_followers (seeds : List ShortForm) :
    {g : IGame.{0} | ∃ s ∈ seeds, IGame.WSubposition g s.val}.Finite := by
  induction seeds with
  | nil => simp
  | cons s seeds ih =>
    have hs := @IGame.Short.finite_setOfPred_subposition s.val s.property
    refine (((Set.finite_singleton s.val).union hs).union ih).subset ?_
    rintro g ⟨x, hx, hg⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl (IGame.wsubposition_iff_eq_or_subposition.mp hg)
    · exact Or.inr ⟨x, hx, hg⟩

instance (seeds : List ShortForm) : Fintype (ShortFollowers seeds) := by
  let f : ShortFollowers seeds → {g : IGame.{0} | ∃ s ∈ seeds, IGame.WSubposition g s.val} :=
    fun g ↦ ⟨g.val.val, g.property⟩
  letI := (finite_short_followers seeds).fintype
  apply Fintype.ofInjective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : {g : IGame.{0} | ∃ s ∈ seeds, IGame.WSubposition g s.val} ↦ z.val) h

/-- The seed's own node in its follower closure. -/
def ShortFollowers.seed {seeds : List ShortForm} (s : ShortForm) (hs : s ∈ seeds) :
    ShortFollowers seeds := ⟨s, s, hs, .rfl⟩

private theorem move_closed {seeds : List ShortForm} (g : ShortFollowers seeds) (p : Player)
    (h : ShortForm) (hh : h ∈ g.val.moves p) : ∃ s ∈ seeds, IGame.WSubposition h.val s.val := by
  obtain ⟨s, hs, hg⟩ := g.property
  exact ⟨s, hs, (IGame.WSubposition.of_mem_moves ((ShortForm.mem_moves _ _ _).mp hh)).trans hg⟩

private def followerMoves {seeds : List ShortForm} (g : ShortFollowers seeds) (p : Player) :
    List (ShortFollowers seeds) :=
  (g.val.moves p).attach.map (fun h ↦ ⟨h.val, move_closed g p h.val h.property⟩)

private theorem followerMoves_forget {seeds : List ShortForm} (g : ShortFollowers seeds)
    (p : Player) :
    (followerMoves g p).map Subtype.val = g.val.moves p := by
  rw [followerMoves, List.map_map]
  exact List.attach_map_subtype_val _

/-- Restrict the short-game arena to descendants of the chosen seed positions. -/
def shortFollowerArena (seeds : List ShortForm) : Arena (ShortFollowers seeds) where
  moves := followerMoves
  rank g := g.val.rank
  decreases g p h hh := by
    apply ShortForm.rank_lt_of_move (p := p)
    rw [← followerMoves_forget g p]
    exact List.mem_map_of_mem hh
  value g := g.val.value
  equation g := by
    change g.val.value = gameFromOptions
      ((followerMoves g .left).map (ShortForm.value ∘ Subtype.val))
      ((followerMoves g .right).map (ShortForm.value ∘ Subtype.val))
    rw [← List.map_map, ← List.map_map, followerMoves_forget, followerMoves_forget]
    exact g.val.value_eq_options

private def sumMoves {U V : Type*} (X : Arena U) (Y : Arena V) (h : U × V) (p : Player) :
    List (U × V) :=
  (X.moves h.1 p).map (·, h.2) ++ (Y.moves h.2 p).map (h.1, ·)

/-- The disjunctive sum arena, with a move in either coordinate. -/
def sumArena {U V : Type*} (X : Arena U) (Y : Arena V) : Arena (U × V) where
  moves := sumMoves X Y
  rank h := X.rank h.1 + Y.rank h.2
  decreases h p q hq := by
    rcases List.mem_append.mp hq with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact Nat.add_lt_add_right (X.decreases h.1 p x hx) _
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.add_lt_add_left (Y.decreases h.2 p y hy) _
  value h := X.value h.1 + Y.value h.2
  equation h := by
    have hh := gameFromOptions_add
      ((X.moves h.1 .left).map X.value) ((X.moves h.1 .right).map X.value)
      ((Y.moves h.2 .left).map Y.value) ((Y.moves h.2 .right).map Y.value)
    rw [← X.equation h.1, ← Y.equation h.2] at hh
    simpa only [sumMoves, List.map_append, List.map_map, Function.comp_def] using hh

/-- The cut with the stated short forms as its options. -/
@[expose] def shortCut (L R : List ShortForm) : Cut :=
  ⟨L.map ShortForm.value, R.map ShortForm.value⟩

/-- Build cut rows from a short anchor and options, and a prepared finite torsion arena. -/
def shortTranslationRows {Γ : Type*} (A : ShortForm) (L R : List ShortForm)
    (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value)
    (J : Jumps D T) (J' : Jumps D' T) :
    TranslationRows (ShortFollowers [A.neg])
      (ShortFollowers (L ++ R) × ShortFollowers [A.neg]) Γ where
  followers := shortFollowerArena [A.neg]
  exitFollowers := sumArena (shortFollowerArena (L ++ R)) (shortFollowerArena [A.neg])
  torsion := T
  cut := shortCut L R
  increment := D
  negative := D'
  negative_value := hneg
  positiveJumps := J
  negativeJumps := J'
  exitIndices f p := p.cases
    (L.attach.map (fun q ↦ (ShortFollowers.seed q.val (List.mem_append_left _ q.property), f)))
    (R.attach.map (fun q ↦ (ShortFollowers.seed q.val (List.mem_append_right _ q.property), f)))
  exit_equation f p := by
    cases p <;>
      simp only [Player.cases, sumArena, shortFollowerArena, ShortFollowers.seed, shortCut,
        Cut.options, List.map_map, Function.comp_def] <;>
      exact List.attach_map_val (f := fun q : ShortForm ↦ q.value + f.val.value)

private theorem shortRows_specification {Γ : Type*} (A : ShortForm) (L R : List ShortForm)
    (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value)
    (J : Jumps D T) (J' : Jumps D' T) (γ : Γ) (hγ : T.value γ = 0)
    (n : ℕ) (p : Player) :
    (shortTranslationRows A L R T D D' hneg J J').computed n
      (ShortFollowers.seed A.neg (by simp)) γ p =
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) := by
  rw [TranslationRows.computed_correct]
  change leftFlag p (((shortCut L R).translate (n • D.value)).value +
    A.neg.value + T.value γ - n • D.value) = _
  rw [ShortForm.value_neg, hγ, add_zero]
  congr 1
  abel

/-- The sum of the pure-stock row width and the comparison row width.
The pure row pairs a cut-option follower with a negative-anchor follower.
Both rows include the torsion coordinate and both starting conventions. -/
@[expose] def shortTranslationCutoff {Γ : Type*} (A : ShortForm) (L R : List ShortForm) : ℕ :=
  Nat.card ((ShortFollowers (L ++ R) × ShortFollowers [A.neg]) × Γ × Player) +
    Nat.card (ShortFollowers [A.neg] × Γ × Player)

/-- Both comparison flags agree with their cutoff values from the explicit row-width bound on. -/
theorem short_translation_stable_from_cutoff {Γ : Type*} [Finite Γ]
    (A : ShortForm) (L R : List ShortForm)
    (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value)
    (J : Jumps D T) (J' : Jumps D' T) (γ : Γ) (hγ : T.value γ = 0) (hD : 0 ≤ D.value) :
    let cutoff := shortTranslationCutoff (Γ := Γ) A L R
    ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) =
      leftFlag p (((shortCut L R).translate (cutoff • D.value)).value -
        (A.value + cutoff • D.value)) := by
  let := Fintype.ofFinite Γ
  let X := shortTranslationRows A L R T D D' hneg J J'
  let cutoff := TranslationRows.cutoff (F := ShortFollowers [A.neg])
    (H := ShortFollowers (L ++ R) × ShortFollowers [A.neg]) (Γ := Γ)
  have he : shortTranslationCutoff (Γ := Γ) A L R = cutoff := by
    simp only [shortTranslationCutoff, cutoff, TranslationRows.cutoff, Nat.card_eq_fintype_card]
  dsimp only
  rw [he]
  intro n hn p
  have h := congrFun (congrFun (congrFun (X.computed_stable hD n hn)
    (ShortFollowers.seed A.neg (by simp))) γ) p
  exact (shortRows_specification A L R T D D' hneg J J' γ hγ n p).symm.trans
    (h.trans (shortRows_specification A L R T D D' hneg J J' γ hγ cutoff p))

/-- For short cut options and anchor, both comparison flags eventually stabilize. -/
theorem short_translation_stable {Γ : Type*} [Finite Γ] (A : ShortForm) (L R : List ShortForm)
    (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value)
    (J : Jumps D T) (J' : Jumps D' T) (γ : Γ) (hγ : T.value γ = 0) (hD : 0 ≤ D.value) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) =
      leftFlag p (((shortCut L R).translate (cutoff • D.value)).value -
        (A.value + cutoff • D.value)) :=
  ⟨_, short_translation_stable_from_cutoff A L R T D D' hneg J J' γ hγ hD⟩

/-- For short cut options and anchor, arbitrary signed increments with finite torsion data
give eventually periodic comparison flags. -/
theorem short_translation_eventually_periodic {Γ : Type*} [Finite Γ]
    (A : ShortForm) (L R : List ShortForm) (T : Arena Γ) (D D' : Cut) (hneg : D'.value = -D.value)
    (J : Jumps D T) (J' : Jumps D' T) (γ : Γ) (hγ : T.value γ = 0) :
    ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, ∀ p,
      leftFlag p (((shortCut L R).translate ((n + period) • D.value)).value -
        (A.value + (n + period) • D.value)) =
      leftFlag p (((shortCut L R).translate (n • D.value)).value - (A.value + n • D.value)) := by
  classical
  let := Fintype.ofFinite Γ
  let X := shortTranslationRows A L R T D D' hneg J J'
  obtain ⟨start, period, hp, _, he⟩ := X.computed_eventually_periodic
  refine ⟨start, period, hp, ?_⟩
  intro n hn p
  have h := congrFun (congrFun (congrFun (he n hn) (ShortFollowers.seed A.neg (by simp))) γ) p
  exact (shortRows_specification A L R T D D' hneg J J' γ hγ _ p).symm.trans
    (h.trans (shortRows_specification A L R T D D' hneg J J' γ hγ _ p))

/-- Stabilization for any nonzero finite nimber as the Right option of the increment. -/
theorem short_nimber_translation_stable (A : ShortForm) (L R : List ShortForm)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • (nimberIncrement m).value)).value -
        (A.value + n • (nimberIncrement m).value)) =
      leftFlag p (((shortCut L R).translate (cutoff • (nimberIncrement m).value)).value -
        (A.value + cutoff • (nimberIncrement m).value)) := by
  have hm' : m < 2 ^ m := Nat.lt_two_pow_self
  let γ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos _⟩
  exact short_translation_stable A L R (nimArena m) (nimberIncrement m)
    (negativeNimberIncrement m) (negativeNimberIncrement_value m)
    (positiveNimberJumps hm') (negativeNimberJumps hm') γ nimValue_zero
    (nimberIncrement_positive hm).le

/-- Stabilization with the usual positive infinitesimal up as the increment. -/
theorem short_up_translation_stable (A : ShortForm) (L R : List ShortForm) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∀ p,
      leftFlag p (((shortCut L R).translate (n • up)).value - (A.value + n • up)) =
      leftFlag p (((shortCut L R).translate (cutoff • up)).value - (A.value + cutoff • up)) := by
  simpa only [nimberIncrement_one] using short_nimber_translation_stable A L R (m := 1) (by decide)

end Xxoxxo.Robust

end
