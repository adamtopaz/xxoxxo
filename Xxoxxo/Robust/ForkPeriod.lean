/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.ForkGraphMoves
import Xxoxxo.Affine.Window
import Xxoxxo.Robust.Original
import Xxoxxo.Decorated.Caps
import Xxoxxo.Decorated.CapsGeometry

/-! # Six-cell periodicity of the four reference fork types -/

noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated

private def forkActual (x : ℕ × (Stone × Stone)) : Game.{0} :=
  (referenceFork x.1 x.2.1 x.2.2).value

private def forkProposal (n : ℕ) (hub last : Stone) : Game.{0} :=
  proposal forkActual 28 6 up (n, hub, last)

private def forkAssign (f : ForkState) : Game.{0} :=
  let n := f.stem.length + 3
  let last := f.stem.getLastD .x
  if f = referenceFork n f.hub last then forkProposal n f.hub last else f.value

private theorem reference_stem_length {n : ℕ} (h : 4 ≤ n) (hub last : Stone) :
    (referenceFork n hub last).stem.length = n - 3 := by
  simp [referenceFork]
  omega

private theorem reference_rank {n : ℕ} (h : 4 ≤ n) (hub last : Stone) :
    (referenceFork n hub last).rank = n - 1 := by
  unfold ForkState.rank
  rw [reference_stem_length h]
  change 2 + (n-3) = n-1
  omega

private theorem forkAssign_reference {n : ℕ} (h : 4 ≤ n) (hub last : Stone) :
    forkAssign (referenceFork n hub last) = forkProposal n hub last := by
  unfold forkAssign
  rw [reference_stem_length h, Nat.sub_add_cancel (by omega : 3 ≤ n)]
  change (if referenceFork n hub last = referenceFork n hub
    ((periodic 2 (n-4) ++ [last]).getLastD .x) then
    forkProposal n hub ((periodic 2 (n-4) ++ [last]).getLastD .x) else _) = _
  simp

private theorem forkAssign_small_leaf {f : ForkState} (h : f.leaves ≠ 2) :
    forkAssign f = f.value := by
  unfold forkAssign
  exact ite_eq_right (fun he => h (congrArg ForkState.leaves he))

private theorem forkAssign_short (f : ForkState) {n : ℕ}
    (hsmall : f.rank + 1 < n)
    (h : ∀ m < n, ∀ hub last, forkProposal m hub last = (referenceFork m hub last).value) :
    forkAssign f = f.value := by
  unfold forkAssign
  dsimp only
  split
  next hf =>
    have htwo : f.leaves = 2 := congrArg ForkState.leaves hf
    have hlen : f.stem.length + 3 < n := by
      unfold ForkState.rank at hsmall
      omega
    exact (h _ hlen _ _).trans (congrArg ForkState.value hf.symm)
  next => rfl

private theorem forkProposal_shift (n : ℕ) (hub last : Stone) (h : 28 ≤ n) :
    forkProposal (n+6) hub last = forkProposal n hub last + up :=
  proposal_shift (by decide) up n (hub, last) h

private theorem forkProposal_checked (n : ℕ) (hub last : Stone) (h : n < 74) :
    forkProposal n hub last = (referenceFork n hub last).value := by
  apply proposal_eq_of_finite_shifts (B := 68) (by decide) up ?_ n (hub,last) h
  rintro m ⟨a,b⟩ hm hhi
  simpa [forkActual] using fork_shift_checks (m+6) a b (by omega) (by omega)

private theorem periodic_getElem? {phase length i : ℕ} (hi : i < length) :
    (periodic phase length)[i]? = some (pattern (phase+i)) := by
  simp [periodic, hi, backgroundLetter_q]

private theorem periodic_tail {phase length : ℕ} (h : 0 < length) :
    (periodic phase length).tail = periodic (phase+1) (length-1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_tail]
  by_cases hi : i + 1 < length
  · rw [periodic_getElem? hi, periodic_getElem? (by omega : i < length-1)]
    rw [show phase+(i+1) = phase+1+i by omega]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem periodic_cons {phase length : ℕ} (h : 0 < length) :
    periodic phase length = pattern phase :: periodic (phase+1) (length-1) := by
  have he : (periodic phase length)[0]? = some (pattern phase) := by
    simpa using (periodic_getElem? (phase := phase) h)
  have ht := periodic_tail (phase := phase) h
  generalize hs : periodic phase length = w at he ht ⊢
  cases w with
  | nil => simp at he
  | cons a w =>
    have hhead : a = pattern phase := Option.some.inj he
    rw [hhead]
    exact congrArg (List.cons (pattern phase)) ht

private theorem periodic_three (phase length : ℕ) :
    periodic (phase+3) length = periodic phase length := by
  unfold periodic
  congr 1
  funext i
  simp only [backgroundLetter_q, pattern, show (phase+3+i.val)%3=(phase+i.val)%3 by omega]

private theorem periodic_append_last (phase length : ℕ) (first last : Stone) (h : 2 ≤ length) :
    first :: (periodic phase (length-2) ++ [last]) =
      family length ⟨⟨phase%3, Nat.mod_lt _ (by decide)⟩, first, last⟩ := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < length
  · rw [family_getElem? _ hj]
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getElem?_cons_succ]
      by_cases hlast : j = length-2
      · rw [List.getElem?_append_right (by simp [hlast])]
        have he : j - (periodic phase (length-2)).length = 0 := by simp [hlast]
        rw [he]
        simp [Ends.color, show length - 1 - (j+1) = 0 by omega]
      · rw [List.getElem?_append_left (by simp; omega)]
        rw [periodic_getElem? (by omega : j < length-2)]
        simp [Ends.color, show length - 1 - (j+1) ≠ 0 by omega, pattern,
          show (phase % 3 + j) % 3 = (phase+j)%3 by omega]
  · have hx : (first :: (periodic phase (length-2) ++ [last])).length = length := by simp; omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]

private def stemEnds (last : Stone) : Ends := ⟨0, .o, last⟩

private theorem stem_family {n : ℕ} (hn : 5 ≤ n) (hub last : Stone) :
    (referenceFork n hub last).stem = family (n-3) (stemEnds last) := by
  unfold referenceFork
  rw [periodic_cons (phase := 2) (by omega : 0 < n-4)]
  change .o :: (periodic (0+3) (n-4-1) ++ [last]) = _
  rw [periodic_three, show n-4-1 = n-3-2 by omega]
  exact periodic_append_last 0 (n-3) .o last (by omega)

private theorem ref_stem_cons {n : ℕ} (h : 5 ≤ n) (hub last : Stone) :
    (referenceFork n hub last).stem =
      .o :: (periodic 0 (n-5) ++ [last]) := by
  unfold referenceFork
  rw [periodic_cons (phase := 2) (by omega : 0 < n-4)]
  change .o :: (periodic (0+3) (n-4-1) ++ [last]) = _
  rw [periodic_three, show n-4-1 = n-5 by omega]

private theorem ref_stem_tail {n : ℕ} (h : 6 ≤ n) (hub last : Stone) :
    ((referenceFork n hub last).stem).tail = family (n-4) ⟨1, .x, last⟩ := by
  rw [ref_stem_cons (by omega) hub last]
  change periodic 0 (n-5) ++ [last] = _
  rw [periodic_cons (phase := 0) (by omega : 0 < n-5)]
  change .x :: (periodic 1 (n-5-1) ++ [last]) = _
  rw [show n-5-1 = n-4-2 by omega]
  exact periodic_append_last 1 (n-4) .x last (by omega)

private theorem prefix_as_ref {l : ℕ} (hl : 2 ≤ l) (r : ℕ) (hub last p : Stone)
    (d : Direction) :
    ({leaves := 2, leaf := .x, hub := hub,
      stem := family l ((stemEnds last).leftFragment p l r d)} : ForkState) =
      referenceFork (l+3) hub ((stemEnds last).leftFragment p l r d).right := by
  have he : (stemEnds last).leftFragment p l r d =
      stemEnds ((stemEnds last).leftFragment p l r d).right := by
    cases d <;> simp [Ends.leftFragment, stemEnds, show l ≠ 1 by omega]
  let far := ((stemEnds last).leftFragment p l r d).right
  change (⟨2, .x, hub, _⟩ : ForkState) = ⟨2, .x, hub, (referenceFork (l+3) hub far).stem⟩
  rw [stem_family (by omega), he, show l+3-3 = l by omega]

private def stemEval (hub last p : Stone) (l r : ℕ) (d : Direction) : Game.{0} :=
  forkAssign ⟨2, .x, hub, family l ((stemEnds last).leftFragment p l r d)⟩ +
  Xxoxxo.value (family r ((stemEnds last).rightFragment p l r d))

private theorem stem_eval_grow_left (hub last p : Stone) (l r : ℕ) (d : Direction)
    (h : 25 ≤ l) :
    (FamilyLegal (stemEnds last) p (l+6) r d ↔ FamilyLegal (stemEnds last) p l r d) ∧
    stemEval hub last p (l+6) r d = stemEval hub last p l r d + up := by
  obtain ⟨he, ha, hb⟩ := family_grow_left (stemEnds last) p (l := l) (r := r) (by omega) d
  refine ⟨he, ?_⟩
  have hg (j : ℕ) (hj : 2 ≤ j) :
      forkAssign ⟨2, .x, hub, family j ((stemEnds last).leftFragment p j r d)⟩ =
        forkProposal (j+3) hub ((stemEnds last).leftFragment p j r d).right := by
    rw [prefix_as_ref hj, forkAssign_reference (by omega)]
  unfold stemEval
  rw [hg (l+6) (by omega), hg l (by omega), hb, ha, show l+6+3 = l+3+6 by omega,
    forkProposal_shift _ _ _ (by omega)]
  ac_rfl

private theorem stem_eval_grow_right (hub last p : Stone) (l r : ℕ) (d : Direction)
    (h : 28 ≤ r) :
    (FamilyLegal (stemEnds last) p l (r+6) d ↔ FamilyLegal (stemEnds last) p l r d) ∧
    stemEval hub last p l (r+6) d = stemEval hub last p l r d + up := by
  obtain ⟨he, ha, hb⟩ := family_grow_right (stemEnds last) p (l := l) (r := r) (by omega) d
  refine ⟨he, ?_⟩
  unfold stemEval
  rw [ha, hb, endpoint_periodicity_four_touch _ _ h, add_assoc]

private def stemOptions (n : ℕ) (hub last p : Stone) : List Game.{0} :=
  ((referenceFork n hub last).stemMoves p).map (ForkState.evaluateMove forkAssign)

private theorem stem_options_mem {n : ℕ} {hub last p : Stone} {g : Game.{0}} (hn : 5 ≤ n) :
    g ∈ stemOptions n hub last p ↔ ∃ l r d, l+1+r = n-3 ∧ FamilyLegal (stemEnds last) p l r d ∧
      stemEval hub last p l r d = g := by
  unfold stemOptions ForkState.stemMoves
  rw [stem_family hn, List.map_map]
  simp only [List.mem_map, mem_family_fragments]
  constructor
  · rintro ⟨_, ⟨l, r, d, he, hlegal, rfl⟩, rfl⟩
    exact ⟨l,r,d,he,hlegal,rfl⟩
  · rintro ⟨l,r,d,he,hlegal,rfl⟩
    exact ⟨_, ⟨l,r,d,he,hlegal,rfl⟩, rfl⟩

private theorem stem_options_shift {n : ℕ} (hn : 62 ≤ n) (hub last p : Stone) (g : Game.{0}) :
    g ∈ stemOptions (n+6) hub last p ↔
      g ∈ (stemOptions n hub last p).map (· + up) := by
  rw [stem_options_mem (by omega), List.mem_map]
  constructor
  · rintro ⟨l,r,d,hlen,hm,rfl⟩
    by_cases hl : 31 ≤ l
    · let a := l-6
      have he : a+6 = l := by dsimp [a]; omega
      obtain ⟨hlegal,eq⟩ := stem_eval_grow_left hub last p a r d (by dsimp [a]; omega)
      rw [he] at hlegal eq
      exact ⟨_, (stem_options_mem (by omega)).mpr
        ⟨a,r,d,by omega,hlegal.mp hm,rfl⟩, eq.symm⟩
    · let b := r-6
      have he : b+6 = r := by dsimp [b]; omega
      obtain ⟨hlegal,eq⟩ := stem_eval_grow_right hub last p l b d (by dsimp [b]; omega)
      rw [he] at hlegal eq
      exact ⟨_, (stem_options_mem (by omega)).mpr
        ⟨l,b,d,by omega,hlegal.mp hm,rfl⟩, eq.symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨l,r,d,hlen,hm,rfl⟩ := (stem_options_mem (by omega)).mp hs
    by_cases hl : 25 ≤ l
    · obtain ⟨hlegal,eq⟩ := stem_eval_grow_left hub last p l r d hl
      exact ⟨l+6,r,d,by omega,hlegal.mpr hm,eq⟩
    · obtain ⟨hlegal,eq⟩ := stem_eval_grow_right hub last p l r d (by omega)
      exact ⟨l,r+6,d,by omega,hlegal.mpr hm,eq⟩

private theorem forkAssign_empty (f : ForkState) :
    forkAssign {f with stem := []} = ({f with stem := []} : ForkState).value := by
  unfold forkAssign
  dsimp only
  apply ite_eq_right
  intro h
  have he := congrArg (fun g : ForkState => g.stem.length) h
  simp [referenceFork] at he

private theorem empty_stem_reference (n : ℕ) (hub last : Stone) :
    ({referenceFork n hub last with hub := .o, stem := []} : ForkState) = ⟨2,.x,.o,[]⟩ := rfl

private theorem evaluate_leaf_into_hub (n : ℕ) (last : Stone) :
    ForkState.evaluateMove forkAssign
      (some {referenceFork n .o last with leaves := 1, hub := .x}, []) =
      Xxoxxo.value (oneCapped (n-1) true .x last) := by
  rw [ForkState.evaluateMove, Option.map_some, Option.getD_some,
    forkAssign_small_leaf (show 1 ≠ 2 by decide),
    Xxoxxo.value_eq_zero_of_length_le_one (show ([] : Word).length ≤ 1 by decide), add_zero,
    ← ForkState.graphValue_eq_value, ForkState.graphValue_one_leaf]
  unfold oneCapped
  rw [show n-1-3 = n-4 by omega]
  rfl

private def leafOptions (n : ℕ) (hub last p : Stone) : List Game.{0} :=
  ((referenceFork n hub last).leafMoves p).map (ForkState.evaluateMove forkAssign)

private def hubOptions (n : ℕ) (hub last p : Stone) : List Game.{0} :=
  ((referenceFork n hub last).hubMoves p).map (ForkState.evaluateMove forkAssign)

private theorem leaf_options_shift {n : ℕ} (hn : 62 ≤ n) (hub last p : Stone) :
    leafOptions (n+6) hub last p = (leafOptions n hub last p).map (· + up) := by
  cases hub <;> cases p
  · rfl
  · rfl
  · change [ForkState.evaluateMove forkAssign
      (some {referenceFork (n+6) .o last with leaves := 1, hub := .x}, [])] =
      [ForkState.evaluateMove forkAssign
        (some {referenceFork n .o last with leaves := 1, hub := .x}, []) + up]
    rw [evaluate_leaf_into_hub (n+6) last, evaluate_leaf_into_hub n last,
      show n+6-1 = n-1+6 by omega, one_capped_periodicity _ true _ _ (by omega)]
  · change [ForkState.evaluateMove forkAssign (none, (referenceFork (n+6) .o last).stem)] =
      [ForkState.evaluateMove forkAssign (none, (referenceFork n .o last).stem) + up]
    simp only [ForkState.evaluateMove, Option.map_none, Option.getD_none, zero_add]
    rw [stem_family (by omega), stem_family (by omega), show n+6-3 = n-3+6 by omega,
      endpoint_periodicity_four_touch _ _ (by omega)]

private theorem eval_hub_into_stem {n : ℕ} (hn : 5 ≤ n) (last : Stone) :
    ForkState.evaluateMove forkAssign (none, .x :: (referenceFork n .x last).stem.tail) =
      Xxoxxo.value (family (n-3) ⟨0,.x,last⟩) := by
  simp only [ForkState.evaluateMove, Option.map_none, Option.getD_none, zero_add,
    ref_stem_cons hn, List.tail_cons]
  rw [show n-5 = n-3-2 by omega]
  exact congrArg Xxoxxo.value (periodic_append_last 0 (n-3) .x last (by omega))

private theorem eval_stem_into_hub {n : ℕ} (hn : 6 ≤ n) (last : Stone) :
    ForkState.evaluateMove forkAssign
      (some {referenceFork n .x last with hub := .o, stem := []},
        (referenceFork n .x last).stem.tail) =
    (⟨2,.x,.o,[]⟩ : ForkState).value + Xxoxxo.value (family (n-4) ⟨1,.x,last⟩) := by
  have he : forkAssign (⟨2,.x,.o,[]⟩ : ForkState) = (⟨2,.x,.o,[]⟩ : ForkState).value :=
    forkAssign_empty ⟨2,.x,.o,[]⟩
  simp only [ForkState.evaluateMove, Option.map_some, Option.getD_some, empty_stem_reference,
    he, ref_stem_tail hn]

private theorem hub_options_shift {n : ℕ} (hn : 62 ≤ n) (hub last p : Stone) :
    hubOptions (n+6) hub last p = (hubOptions n hub last p).map (· + up) := by
  have first {m : ℕ} (hm : 5 ≤ m) (hub : Stone) :
      (referenceFork m hub last).stem = .o :: (referenceFork m hub last).stem.tail := by
    conv_lhs => rw [ref_stem_cons hm]
    congr 1
    rw [ref_stem_cons hm]
    rfl
  have unfolded (m : ℕ) (hm : 5 ≤ m) :
      (referenceFork m hub last).hubMoves p =
        if hub ≠ .o then
          if p = hub then [(none, hub :: (referenceFork m hub last).stem.tail)]
          else if p = .o then
            [(some {referenceFork m hub last with hub := p, stem := []},
              (referenceFork m hub last).stem.tail)]
          else []
        else [] := by
    unfold ForkState.hubMoves
    conv_lhs => rw [first hm hub]
    rfl
  unfold hubOptions
  rw [unfolded (n+6) (by omega), unfolded n (by omega)]
  cases hub <;> cases p
  · change [_] = [_ + up]
    rw [eval_hub_into_stem (by omega), eval_hub_into_stem (by omega),
      show n+6-3 = n-3+6 by omega, endpoint_periodicity_four_touch _ _ (by omega)]
  · change [_] = [_ + up]
    rw [eval_stem_into_hub (by omega), eval_stem_into_hub (by omega),
      show n+6-4 = n-4+6 by omega, endpoint_periodicity_four_touch _ _ (by omega),
      add_assoc]
  · rfl
  · rfl

private def forkCut (n : ℕ) (hub last : Stone) : Cut :=
  ⟨(referenceFork n hub last).optionValues forkAssign .x,
    (referenceFork n hub last).optionValues forkAssign .o⟩

private theorem fork_cut_shift {n : ℕ} (hn : 62 ≤ n) (hub last : Stone) :
    (forkCut (n+6) hub last).SameOptions ((forkCut n hub last).translate up) := by
  intro turn g
  let p : Stone := if turn = .left then .x else .o
  have cmp :
      g ∈ leafOptions (n+6) hub last p ++ hubOptions (n+6) hub last p ++
        stemOptions (n+6) hub last p ↔
      g ∈ (leafOptions n hub last p ++ hubOptions n hub last p ++
        stemOptions n hub last p).map (· + up) := by
    rw [List.map_append, List.map_append, ← leaf_options_shift hn, ← hub_options_shift hn]
    simp only [List.mem_append, stem_options_shift hn]
  cases turn <;>
    simpa [Cut.options, forkCut, Cut.translate, ForkState.optionValues, ForkState.moves,
      List.map_append, leafOptions, hubOptions, stemOptions, p] using cmp

private theorem fork_cut_actual {n : ℕ} (hn : 4 ≤ n) (hub last : Stone)
    (h : ∀ m < n, ∀ a b, forkProposal m a b = (referenceFork m a b).value) :
    forkCut n hub last =
      ⟨(referenceFork n hub last).optionValues ForkState.value .x,
        (referenceFork n hub last).optionValues ForkState.value .o⟩ := by
  have hc (p : Stone) : (referenceFork n hub last).optionValues forkAssign p =
      (referenceFork n hub last).optionValues ForkState.value p := by
    apply List.map_congr_left
    rintro ⟨v, w⟩ hv
    cases v with
    | none => rfl
    | some a =>
      have hs := ForkState.rank_lt_of_mem_moves hv
      rw [reference_rank hn] at hs
      simp only [ForkState.evaluateMove, Option.map_some, Option.getD_some,
        forkAssign_short a (by omega) h]
  simp only [forkCut, hc]

private theorem fork_cut_actual_value {n : ℕ} (hn : 4 ≤ n) (hub last : Stone)
    (h : ∀ m < n, ∀ a b, forkProposal m a b = (referenceFork m a b).value) :
    (forkCut n hub last).value = (referenceFork n hub last).value := by
  rw [fork_cut_actual hn hub last h, ForkState.value_eq_gameFromOptions]
  rfl

private def twoUp : Cut := ⟨[0], [up + star]⟩

private theorem twoUp_value : twoUp.value = 2 • up := two_up_presentation.symm

private theorem fork_cut_first_witnesses {n : ℕ} (hn : 62 ≤ n) (hhi : n < 68) (hub last : Stone) :
    (forkCut n hub last).LowerWitness twoUp ∧ (forkCut n hub last).UpperWitness twoUp := by
  have ih (m : ℕ) (hm : m < n) (a b : Stone) :
      forkProposal m a b = (referenceFork m a b).value :=
    forkProposal_checked m a b (by omega)
  have he := fork_cut_actual (by omega : 4 ≤ n) hub last ih
  have hv := fork_cut_actual_value (by omega : 4 ≤ n) hub last ih
  obtain ⟨⟨l, hl, ha⟩, ⟨r, hr, hb⟩⟩ := fork_witness_checks n hub last hn hhi
  constructor
  · intro x hx
    have hx' : x = 0 := by simpa [twoUp] using hx
    subst x
    refine ⟨l, by rw [he]; exact hl, ?_⟩
    rw [hv, twoUp_value, add_zero]
    exact ha
  · intro x hx
    have hx' : x = up + star := by simpa [twoUp] using hx
    subst x
    refine ⟨r, by rw [he]; exact hr, ?_⟩
    rw [hv, twoUp_value]
    simpa [two_nsmul, add_assoc, add_left_comm, add_comm] using add_le_add_right hb up

private theorem fork_cut_reference_witnesses {n : ℕ} (hn : 62 ≤ n) (hhi : n < 74)
    (hub last : Stone) :
    (forkCut n hub last).LowerWitness twoUp ∧ (forkCut n hub last).UpperWitness twoUp := by
  by_cases h₀ : n < 68
  · exact fork_cut_first_witnesses hn h₀ hub last
  let m := n-6
  have hm : 62 ≤ m := by dsimp [m]; omega
  have hmn : m+6 = n := by dsimp [m]; omega
  have hc := fork_cut_shift hm hub last
  rw [hmn] at hc
  have hvalue {j : ℕ} (hj : 62 ≤ j) (hhi : j < 74) :
      (forkCut j hub last).value = (referenceFork j hub last).value :=
    fork_cut_actual_value (by omega) hub last
      (fun i hi a b => forkProposal_checked i a b (by omega))
  have hv : (forkCut n hub last).value = (forkCut m hub last).value + up := by
    rw [hvalue hn hhi, hvalue hm (by dsimp [m]; omega)]
    exact fork_shift_checks n hub last (by omega) hhi
  obtain ⟨lower, upper⟩ := fork_cut_first_witnesses hm (by dsimp [m]; omega) hub last
  constructor
  · intro a ha
    obtain ⟨l, hl, hle⟩ := lower a ha
    refine ⟨l+up, (hc .left _).mpr (List.mem_map_of_mem hl), ?_⟩
    rw [hv]
    simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right hle up
  · intro a ha
    obtain ⟨r, hr, hre⟩ := upper a ha
    refine ⟨r+up, (hc .right _).mpr (List.mem_map_of_mem hr), ?_⟩
    rw [hv]
    simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right hre up

private theorem fork_cut_shift_mul {n : ℕ} (hn : 62 ≤ n) (hub last : Stone) (j : ℕ) :
    (forkCut (n+6*j) hub last).SameOptions ((forkCut n hub last).translate (j • up)) := by
  induction j with
  | zero => simpa using Cut.SameOptions.refl (forkCut n hub last)
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, succ_nsmul, ← Cut.translate_add]
    exact (fork_cut_shift (by omega) hub last).trans (ih.translate up)

private theorem forkProposal_shift_mul {n : ℕ} (hn : 28 ≤ n) (hub last : Stone) (j : ℕ) :
    forkProposal (n+6*j) hub last = forkProposal n hub last + j • up := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, forkProposal_shift _ _ _ (by omega),
      ih, succ_nsmul, add_assoc]

private theorem forkProposal_exact (n : ℕ) (hub last : Stone) :
    forkProposal n hub last = (referenceFork n hub last).value := by
  induction n using Nat.strong_induction_on generalizing hub last with
  | ind n ih =>
    by_cases hshort : n < 74
    · exact forkProposal_checked n hub last hshort
    let h := 62 + (n-62)%12
    let j := (n-62)/12
    have hh : 62 ≤ h := by dsimp [h]; omega
    have hh' : h < 74 := by dsimp [h]; omega
    have hn : h + 6*(2*j) = n := by dsimp [h,j]; omega
    have hexpand := forkProposal_shift_mul (n := h) (by omega) hub last (2*j)
    have hcut := (fork_cut_shift_mul hh hub last (2*j)).value_eq
    rw [hn] at hexpand hcut
    have hf : (forkCut h hub last).value = (referenceFork h hub last).value :=
      fork_cut_actual_value (by omega) hub last
        (fun i hi a b => forkProposal_checked i a b (by omega))
    obtain ⟨hl,hr⟩ := fork_cut_reference_witnesses hh hh' hub last
    have ht := (forkCut h hub last).translate_value_eq_nsmul twoUp j hl hr
    rw [twoUp_value, ← mul_nsmul, hf] at ht
    rw [hexpand, forkProposal_checked h hub last hh', ← ht, ← hcut]
    exact fork_cut_actual_value (by omega) hub last ih

/-- Each of the four two-leaf fork types gains one up under a six-vertex extension. -/
public theorem fork_periodicity (n : ℕ) (hub last : Stone) (hn : 28 ≤ n) :
    (referenceFork (n+6) hub last).value = (referenceFork n hub last).value + up := by
  simpa only [forkProposal_exact] using forkProposal_shift n hub last hn

/-- Six-cell periodicity holds for the actual graph Clobber values of the four fork types. -/
public theorem fork_graph_periodicity (n : ℕ) (hub last : Stone) (hn : 28 ≤ n) :
    (referenceFork (n+6) hub last).graphValue = (referenceFork n hub last).graphValue + up := by
  simpa only [ForkState.graphValue_eq_value] using fork_periodicity n hub last hn

private theorem rotated_background (i : ℕ) :
    backgroundLetter [.o,.x,.x] i = pattern (2+i) := by
  have hc : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  unfold backgroundLetter pattern
  change (([.o,.x,.x] : Word)[i%3]?).getD .x =
    (if (2+i)%3 = 2 then .o else .x)
  rw [show (2+i)%3 = (2+i%3)%3 by omega]
  rcases hc with h | h | h <;> rw [h] <;> decide

private theorem block_reference {t : ℕ} (ht : 0 < t) :
    blockFork 2 t = referenceFork (3*t+3) .x .x := by
  have hs : (blockFork 2 t).stem = (referenceFork (3*t+3) .x .x).stem := by
    change repeatWord [.o,.x,.x] t = periodic 2 (3*t+3-4) ++ [.x]
    rw [show 3*t+3-4 = 3*t-1 by omega]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 3*t
    · rw [repeatWord_getElem? (background := [.o,.x,.x]) (by simpa using hj), rotated_background]
      by_cases hk : j < 3*t-1
      · rw [List.getElem?_append_left (by simpa using hk), periodic_getElem? hk]
      · have hk' : j = 3*t-1 := by omega
        rw [List.getElem?_append_right (by simp [hk']), periodic_length, hk', Nat.sub_self]
        simp [pattern, show (2+(3*t-1))%3 = 1 by omega]
    · rw [List.getElem?_eq_none (by simpa using (show 3*t ≤ j by omega)),
        List.getElem?_eq_none (by simp; omega)]
  change (⟨2,.x,.x,(blockFork 2 t).stem⟩ : ForkState) =
    ⟨2,.x,.x,(referenceFork (3*t+3) .x .x).stem⟩
  rw [hs]

/-- The checked bases and the six-cell shift give the two-leaf block formula. -/
public theorem two_leaf_fork_value (t : ℕ) :
    (blockFork 2 t).graphValue = ((t+1)/2) • up := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 24
    · exact fork_graph_base_checks t ht
    let s := t-2
    have hs : 0 < s := by dsimp [s]; omega
    have hshift := fork_graph_periodicity (3*s+3) .x .x (by dsimp [s]; omega)
    rw [show 3*s+3+6 = 3*t+3 by dsimp [s]; omega, ← block_reference (by omega : 0 < t),
      ← block_reference hs] at hshift
    rw [hshift, ih s (by dsimp [s]; omega), show (t+1)/2 = (s+1)/2+1 by dsimp [s]; omega,
      add_nsmul, one_nsmul]

/-- The branching fork has value ceiling t/2 ups for every positive pendant stock. -/
public theorem fork_value (k t : ℕ) (hk : 1 ≤ k) :
    (blockFork k t).graphValue = ((t+1)/2) • up := by
  calc
    _ = (blockFork 1 t).graphValue := ForkState.graphValue_same_leaf_count (blockFork k t) rfl hk
    _ = (blockFork 2 t).graphValue :=
      (ForkState.graphValue_same_leaf_count (blockFork 2 t) rfl (show 1 ≤ 2 by decide)).symm
    _ = _ := two_leaf_fork_value t

end Xxoxxo.Robust

end
