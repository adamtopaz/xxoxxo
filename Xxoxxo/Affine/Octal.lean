/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Splitting
public import CombinatorialGames.Game.Impartial.Grundy
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Guy–Smith periodicity for finite octal rules

An octal digit has three bits permitting respectively zero, one, or two nonempty
remaining heaps. Zero-length padding fixes the arity at two. Resizing a positive
remaining heap preserves both the digit used and the number of nonempty heaps.
The zero-increment comparison therefore extends a finite window of Grundy identities
to all later lengths.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Affine.Octal

/-- Entry `q - 1` is the digit for removing `q` cells. -/
abbrev Code := List (Fin 8)

/-- Number of nonempty heaps among the two retained portions. -/
def remainingHeaps (a b : ℕ) : ℕ := (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)

/-- The deleted length selects the digit and the number of nonempty heaps selects its bit. -/
def LegalSplit (code : Code) (n a b : ℕ) : Prop :=
  a + b < n ∧ n - (a + b) ≤ code.length ∧
    (((code[n - (a + b) - 1]?).getD 0).val.testBit (remainingHeaps a b)) = true

private instance (code : Code) (n a b : ℕ) : Decidable (LegalSplit code n a b) := by
  unfold LegalSplit
  infer_instance

private def heapSplit (a b : ℕ) : SplitMove Unit 2 :=
  ⟨fun i ↦ (if i = 0 then a else b, ()), 0⟩

@[simp] private theorem heapSplit_zero (a b : ℕ) : (heapSplit a b).fragments 0 = (a, ()) := rfl

@[simp] private theorem heapSplit_one (a b : ℕ) : (heapSplit a b).fragments 1 = (b, ()) := rfl

@[simp] private theorem heapSplit_length (a b : ℕ) : (heapSplit a b).length = a + b := by
  simp [SplitMove.length, Fin.sum_univ_two]

private def splits (code : Code) (n : ℕ) : List (SplitMove Unit 2) :=
  (List.range n).flatMap fun a ↦ (List.range n).filterMap fun b ↦
    if LegalSplit code n a b then some (heapSplit a b) else none

private theorem mem_splits {code : Code} {n : ℕ} {m : SplitMove Unit 2} :
    m ∈ splits code n ↔ ∃ a b, LegalSplit code n a b ∧ m = heapSplit a b := by
  simp only [splits, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, b, _, h⟩
    by_cases hl : LegalSplit code n a b
    · exact ⟨a, b, hl, by simpa [hl, eq_comm] using h⟩
    · simp [hl] at h
  · rintro ⟨a, b, hl, rfl⟩
    have hlt := hl.1
    exact ⟨a, by omega, b, by omega, by simp [hl]⟩

private theorem splits_smaller {code : Code} {n : ℕ} {m : SplitMove Unit 2}
    (hm : m ∈ splits code n) (i : Fin 2) : (m.fragments i).1 < n := by
  obtain ⟨a, b, hl, rfl⟩ := mem_splits.mp hm
  have hlt := hl.1
  fin_cases i <;> simp <;> omega

private def system (code : Code) : MoveSystem (ℕ × Unit) where
  smaller := fun a b ↦ a.1 < b.1
  wellFounded := (measure (Prod.fst : ℕ × Unit → ℕ)).wf
  moves := fun _ x ↦ (splits code x.1).map SplitMove.toMove
  move_smaller := by
    intro _ x m hm y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact splits_smaller hs i

private theorem legal_grow_left {code : Code} {n a b d : ℕ} (ha : 0 < a) :
    LegalSplit code (n + d) (a + d) b ↔ LegalSplit code n a b := by
  have hq : n + d - (a + d + b) = n - (a + b) := by omega
  have hlt : a + d + b < n + d ↔ a + b < n := by omega
  simp [LegalSplit, remainingHeaps, hq, hlt, Nat.ne_of_gt ha]

private theorem legal_grow_right {code : Code} {n a b d : ℕ} (hb : 0 < b) :
    LegalSplit code (n + d) a (b + d) ↔ LegalSplit code n a b := by
  have hq : n + d - (a + (b + d)) = n - (a + b) := by omega
  have hlt : a + (b + d) < n + d ↔ a + b < n := by omega
  simp [LegalSplit, remainingHeaps, hq, hlt, Nat.ne_of_gt hb]

@[simp] private theorem grow_zero (a b d : ℕ) :
    (heapSplit a b).grow 0 d = heapSplit (a + d) b := by
  unfold heapSplit SplitMove.grow
  congr 1
  funext i
  fin_cases i <;> simp

@[simp] private theorem grow_one (a b d : ℕ) :
    (heapSplit a b).grow 1 d = heapSplit a (b + d) := by
  unfold heapSplit SplitMove.grow
  congr 1
  funext i
  fin_cases i <;> simp [Function.update_of_ne]

private theorem options (code : Code) (C : (ℕ × Unit) → Game.{0}) (n : ℕ) (p : Player) :
    ((system code).cut C (n, ())).options p = (splits code n).map (SplitMove.eval C) := by
  rw [MoveSystem.cut_options, system, List.map_map]
  apply List.map_congr_left
  intro m _
  exact SplitMove.toMove_eval C m

private theorem option_shift (code : Code) (hc : 0 < code.length) {T d : ℕ}
    (hT : 0 < T) (hd : 0 < d) (C : (ℕ × Unit) → Game.{0})
    (hcShift : ∀ n τ, T ≤ n → C (n + d, τ) = C (n, τ))
    (n : ℕ) (hn : splittingThreshold 2 T d code.length ≤ n) :
    ((system code).cut C (n + d, ())).SameOptions ((system code).cut C (n, ())) := by
  intro p g
  rw [options, options]
  have h := split_options_shift hd hc (splits code) C 0 (by simpa using hcShift) ?_ ?_ ?_ hn g
  · simpa using h
  · intro n m hm
    obtain ⟨a, b, h, rfl⟩ := mem_splits.mp hm
    have hl := h.1
    refine ⟨n - (a + b), by omega, h.2.1, ?_⟩
    simp only [heapSplit_length]
    omega
  · intro n m hm i hi
    obtain ⟨a, b, h, rfl⟩ := mem_splits.mp hm
    fin_cases i
    · change T ≤ a at hi
      exact mem_splits.mpr ⟨a + d, b, (legal_grow_left (by omega)).mpr h, by simp⟩
    · change T ≤ b at hi
      exact mem_splits.mpr ⟨a, b + d, (legal_grow_right (by omega)).mpr h, by simp⟩
  · intro n m hm i hi
    obtain ⟨a, b, h, rfl⟩ := mem_splits.mp hm
    fin_cases i
    · change T + d ≤ a at hi
      have he : a - d + d = a := by omega
      have hl : LegalSplit code (n + d) ((a - d) + d) b := by simpa [he] using h
      exact ⟨heapSplit (a - d) b, mem_splits.mpr
        ⟨a - d, b, (legal_grow_left (by omega)).mp hl, rfl⟩, by simp [he]⟩
    · change T + d ≤ b at hi
      have he : b - d + d = b := by omega
      have hl : LegalSplit code (n + d) a ((b - d) + d) := by simpa [he] using h
      exact ⟨heapSplit a (b - d), mem_splits.mpr
        ⟨a, b - d, (legal_grow_right (by omega)).mp hl, rfl⟩, by simp [he]⟩

/-- The impartial game of a single heap under a finite octal rule. -/
@[no_expose] def heap (code : Code) (n : ℕ) : IGame.{0} :=
  let moves := (splits code n).attach.map fun m ↦
    heap code (m.val.fragments 0).1 + heap code (m.val.fragments 1).1
  !{optionSet moves | optionSet moves}
termination_by n
decreasing_by all_goals exact splits_smaller m.property _

private def heapOptions (code : Code) (n : ℕ) : List IGame.{0} :=
  (splits code n).map fun m ↦ heap code (m.fragments 0).1 + heap code (m.fragments 1).1

private theorem heap_eq (code : Code) (n : ℕ) :
    heap code n = !{optionSet (heapOptions code n) | optionSet (heapOptions code n)} := by
  conv_lhs => rw [heap]
  simp only [heapOptions, List.attach_map_val (f := fun m : SplitMove Unit 2 ↦
    heap code (m.fragments 0).1 + heap code (m.fragments 1).1)]

private theorem heap_moves (code : Code) (n : ℕ) (p : Player) :
    (heap code n).moves p = optionSet (heapOptions code n) := by
  rw [heap_eq]
  cases p <;> simp

/-- The options are precisely the disjunctive sums allowed by the appropriate octal digit. -/
theorem mem_heap_moves {code : Code} {n : ℕ} {p : Player} {g : IGame.{0}} :
    g ∈ (heap code n).moves p ↔
      ∃ a b, LegalSplit code n a b ∧ g = heap code a + heap code b := by
  rw [heap_moves, mem_optionSet, heapOptions, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, b, h, rfl⟩ := mem_splits.mp hm
    exact ⟨a, b, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨heapSplit a b, mem_splits.mpr ⟨a, b, h, rfl⟩, rfl⟩

instance heap_short (code : Code) (n : ℕ) : IGame.Short (heap code n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply IGame.Short.mk
    intro p
    constructor
    · rw [heap_moves, optionSet]
      exact Set.finite_range _
    · rintro g hg
      obtain ⟨a, b, h, rfl⟩ := mem_heap_moves.mp hg
      have hlt := h.1
      have := ih a (by omega)
      have := ih b (by omega)
      infer_instance

instance heap_impartial (code : Code) (n : ℕ) : IGame.Impartial (heap code n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hopt (g : IGame.{0}) (hg : g ∈ optionSet (heapOptions code n)) : IGame.Impartial g := by
      rw [mem_optionSet, heapOptions, List.mem_map] at hg
      obtain ⟨m, hm, rfl⟩ := hg
      have := ih (m.fragments 0).1 (splits_smaller hm 0)
      have := ih (m.fragments 1).1 (splits_smaller hm 1)
      infer_instance
    apply IGame.Impartial.of_grundyAux_left_eq_grundyAux_right
    · intro p y hy
      exact hopt y (by simpa only [heap_moves] using hy)
    · rw [IGame.grundyAux_def, IGame.grundyAux_def, heap_moves, heap_moves]
      congr 2
      refine Set.image_congr fun y hy ↦ ?_
      have := hopt y hy
      simp

private def gameValue (code : Code) (x : ℕ × Unit) : Game.{0} := Game.mk (heap code x.1)

private theorem gameValue_eq_cut (code : Code) (x : ℕ × Unit) :
    gameValue code x = ((system code).cut (gameValue code) x).value := by
  obtain ⟨n, ⟨⟩⟩ := x
  have hl : (heapOptions code n).map Game.mk =
      (splits code n).map (SplitMove.eval (gameValue code)) := by
    rw [heapOptions, List.map_map]
    apply List.map_congr_left
    intro m hm
    obtain ⟨a, b, _, rfl⟩ := mem_splits.mp hm
    simp [gameValue, SplitMove.eval, heapSplit, Fin.sum_univ_two]
  rw [gameValue, heap_eq, ← gameFromOptions_map_mk, hl]
  exact gameFromOptions_eq_of_mem_iff
    (fun g ↦ by rw [← options code (gameValue code) n .left]; rfl)
    (fun g ↦ by rw [← options code (gameValue code) n .right]; rfl)

/-- The Grundy value computed from the impartial heap game. -/
def grundy (code : Code) (n : ℕ) : Nimber.{0} := IGame.Impartial.grundy (heap code n)

private theorem grundy_iff_value_eq (code : Code) (a b : ℕ) :
    grundy code a = grundy code b ↔ gameValue code (a, ()) = gameValue code (b, ()) := by
  rw [grundy, grundy, IGame.Impartial.grundy_eq_iff_equiv, gameValue, gameValue, Game.mk_eq_mk]

/-- Guy–Smith periodicity with a window ending just before the local splitting threshold.
The entries of `code` start with the digit for deleting one cell. -/
theorem guy_smith (code : Code) (hc : 0 < code.length) {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    (checked : ∀ n, T ≤ n → n < 2 * T + d + code.length - 1 →
      grundy code (n + d) = grundy code n)
    (n : ℕ) (hn : T ≤ n) : grundy code (n + d) = grundy code n := by
  let G := gameValue code
  let B := splittingThreshold 2 T d code.length
  let C := proposal G T d 0
  have hB : B = 2 * T + d + code.length - 1 := by
    unfold B splittingThreshold
    omega
  have hTB : T ≤ B := by rw [hB]; omega
  let W : Window (system code) C :=
    { threshold := B
      period := d
      period_pos := hd
      step := 0
      label_shift := fun m τ hm ↦ proposal_shift hd 0 m τ (hTB.trans hm)
      option_shift := by
        rintro m ⟨⟩ hm
        simpa using option_shift code hc hT hd C
          (fun a τ ha ↦ by simpa using proposal_shift hd 0 a τ ha) m hm }
  have hchecked (m : ℕ) (τ : Unit) (hm : m < B + d) : C (m, τ) = G (m, τ) := by
    apply proposal_eq_of_finite_shifts hd 0 ?_ m τ hm
    rintro j ⟨⟩ hj hjB
    simpa only [add_zero] using (grundy_iff_value_eq code (j + d) j).mp
      (checked j hj (by rwa [← hB]))
  have he (x : ℕ × Unit) : C x = G x :=
    W.exact_of_zero rfl (gameValue_eq_cut code) (fun _ _ h ↦ h) hchecked x
  apply (grundy_iff_value_eq code (n + d) n).mpr
  change G (n + d, ()) = G (n, ())
  rw [← he (n + d, ()), ← he (n, ())]
  simpa using proposal_shift (G := G) hd 0 n () hn

/-- Guy–Smith periodicity with the customary window from
[Siegel, Theorem 2.4](https://library.slmath.org/books/Book70/files/1006.pdf).
The code can end at its last nonzero digit. -/
theorem guy_smith_of_classical_window (code : Code) (hc : 0 < code.length) {T d : ℕ}
    (hT : 0 < T) (hd : 0 < d)
    (checked : ∀ n, T ≤ n → n < 2 * T + d + code.length →
      grundy code (n + d) = grundy code n)
    (n : ℕ) (hn : T ≤ n) : grundy code (n + d) = grundy code n :=
  guy_smith code hc hT hd (fun m hm hm' ↦ checked m hm (by omega)) n hn

end Xxoxxo.Affine.Octal

end
