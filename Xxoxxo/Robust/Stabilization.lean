/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.EvaluateRows
public import Xxoxxo.Robust.FiniteRows
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-!
# Effective stabilization of translated cuts

The positive-stock rows supply exit bits. To handle arbitrary increments,
keep the composition of the negative-stock row updates as part of the finite
state. The resulting autonomous process is eventually periodic. For a
nonnegative increment, pure rows increase and runs with fixed cut decrease.
Their two row widths therefore bound the stabilization threshold.
-/

@[expose] public section

namespace Xxoxxo.Robust

open Affine Decorated

universe u v w

/-- Finite ranked presentations used to evaluate a translated-cut comparison.

`followers` presents the followers of the negative anchor. `exitFollowers` presents the
games reachable from a cut option plus a negative-anchor follower. The torsion arena has
jump rules for moves in both signs of the increment. -/
structure TranslationRows (F : Type u) (H : Type v) (Γ : Type w) where
  followers : Arena F
  exitFollowers : Arena H
  torsion : Arena Γ
  cut : Cut
  increment : Cut
  negative : Cut
  negative_value : negative.value = -increment.value
  positiveJumps : Jumps increment torsion
  negativeJumps : Jumps negative torsion
  exitIndices : F → Player → List H
  exit_equation : ∀ f p, (exitIndices f p).map exitFollowers.value =
    (cut.options p).map (fun q ↦ q + followers.value f)

namespace TranslationRows

variable {F : Type u} {H : Type v} {Γ : Type w} (X : TranslationRows F H Γ)

private noncomputable def emptyCut : Cut := ⟨[], []⟩

private theorem emptyCut_value : emptyCut.value = 0 := zero_eq_gameFromOptions.symm

private theorem nsmul_of_neg (n : ℕ) (D : Game.{0}) : n • (-D) = -(n • D) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih]; abel

/-- Row zero of the stock that only supplies cut exits. -/
def pureInitial : OutcomeRow H Γ :=
  evaluateRow X.exitFollowers X.torsion X.positiveJumps (fun _ _ _ ↦ []) none

/-- The autonomous pure-stock update. -/
def pureStep (row : OutcomeRow H Γ) : OutcomeRow H Γ :=
  evaluateRow X.exitFollowers X.torsion X.positiveJumps (fun _ _ _ ↦ []) (some row)

/-- The bits of the pure stock after `n` copies. -/
def pureRow (n : ℕ) : OutcomeRow H Γ := orbit X.pureStep X.pureInitial n

private theorem pureRow_eq_cut (n : ℕ) (f : H) (γ : Γ) (turn : Player) :
    X.pureRow n f γ turn =
    leftFlag turn (rowCut emptyCut X.increment X.exitFollowers f X.torsion γ n).value := by
  induction n generalizing f γ turn with
  | zero =>
    simpa only [pureRow, orbit_zero, pureInitial, Nat.lt_irrefl, ite_false] using
      evaluateRow_correct emptyCut X.increment X.exitFollowers X.torsion X.positiveJumps
        0 (fun _ _ _ ↦ []) (fun _ _ _ ↦ false) (by intro f γ p; cases p <;> rfl)
        (by omega) f γ turn
  | succ n ih =>
    simpa only [pureRow, orbit_succ, pureStep, Nat.succ_pos, ite_true, Nat.succ_sub_one] using
      evaluateRow_correct emptyCut X.increment X.exitFollowers X.torsion X.positiveJumps
        (n + 1) (fun _ _ _ ↦ []) (X.pureRow n) (by intro f γ p; cases p <;> rfl)
        (fun _ f γ p ↦ ih f γ p) f γ turn

theorem pureRow_value (n : ℕ) (f : H) (γ : Γ) (turn : Player) :
    X.pureRow n f γ turn = leftFlag turn (X.exitFollowers.value f + X.torsion.value γ +
      n • X.increment.value) := by
  rw [pureRow_eq_cut, rowCut_value, emptyCut_value, zero_add]

/-- Read all possible exits from the relevant pure-stock row. -/
def exits (pure : OutcomeRow H Γ) : ExitFlags F Γ :=
  fun f γ turn ↦ (X.exitIndices f turn).map (fun idx ↦ pure idx γ (-turn))

private theorem exits_correct (n j : ℕ) (hj : j ≤ n) (f : F) (γ : Γ) (p : Player) :
    X.exits (X.pureRow (n - j)) f γ p =
      ((X.cut.translate (n • X.increment.value)).options p).map (fun q ↦
        leftFlag (-p) (q + X.followers.value f + X.torsion.value γ + j • X.negative.value)) := by
  unfold exits
  simp only [pureRow_value]
  let flag := fun g : Game.{0} ↦ leftFlag (-p) (g + X.torsion.value γ + (n - j) • X.increment.value)
  change (X.exitIndices f p).map (flag ∘ X.exitFollowers.value) = _
  rw [← List.map_map, X.exit_equation, Cut.options_translate]
  simp only [List.map_map, Function.comp_def, flag]
  apply List.map_congr_left
  intro q _
  congr 1
  rw [X.negative_value, nsmul_of_neg]
  have he : (n - j) • X.increment.value + j • X.increment.value = n • X.increment.value := by
    rw [← add_nsmul, Nat.sub_add_cancel hj]
  rw [← he]
  abel

/-- Initialize a cut row with no ordinary-stock moves yet. -/
def cutInitial (pure : OutcomeRow H Γ) : OutcomeRow F Γ :=
  evaluateRow X.followers X.torsion X.negativeJumps (X.exits pure) none

/-- Advance a cut row using the given exit bits and one more copy of the negative stock. -/
def cutStep (pure : OutcomeRow H Γ) (row : OutcomeRow F Γ) : OutcomeRow F Γ :=
  evaluateRow X.followers X.torsion X.negativeJumps (X.exits pure) (some row)

/-- For total positive shift `n`, process an increasing number of negative stocks. -/
def run (n : ℕ) : ℕ → OutcomeRow F Γ
  | 0 => X.cutInitial (X.pureRow n)
  | j + 1 => X.cutStep (X.pureRow (n - (j + 1))) (run n j)

theorem run_eq_cut (n j : ℕ) (hj : j ≤ n) (f : F) (γ : Γ) (turn : Player) :
    X.run n j f γ turn = leftFlag turn
      (rowCut (X.cut.translate (n • X.increment.value)) X.negative
        X.followers f X.torsion γ j).value := by
  induction j generalizing f γ turn with
  | zero =>
    simpa only [run, cutInitial, Nat.sub_zero, Nat.lt_irrefl, ite_false] using
      evaluateRow_correct (X.cut.translate (n • X.increment.value)) X.negative
        X.followers X.torsion X.negativeJumps 0 (X.exits (X.pureRow (n - 0)))
        (fun _ _ _ ↦ false) (X.exits_correct n 0 (by omega)) (by omega) f γ turn
  | succ j ih =>
    simpa only [run, cutStep, Nat.succ_pos, ite_true, Nat.succ_sub_one] using
      evaluateRow_correct (X.cut.translate (n • X.increment.value)) X.negative
        X.followers X.torsion X.negativeJumps (j + 1) (X.exits (X.pureRow (n - (j + 1))))
        (X.run n j) (X.exits_correct n (j + 1) hj)
        (fun _ f γ turn ↦ ih (by omega) f γ turn) f γ turn

/-- The composed row update for the final `m` exit indices, read in decreasing order. -/
def finish : ℕ → OutcomeRow F Γ → OutcomeRow F Γ
  | 0 => id
  | m + 1 => fun row ↦ finish m (X.cutStep (X.pureRow m) row)

private theorem finish_run (n j m : ℕ) (he : n = j + m) :
    X.finish m (X.run n j) = X.run n n := by
  induction m generalizing j with
  | zero =>
    have heq : n = j := by omega
    simp only [finish, id_eq, heq]
  | succ m ih =>
    have hs : X.run n (j + 1) = X.cutStep (X.pureRow m) (X.run n j) := by
      rw [run, show n - (j + 1) = m by omega]
    rw [finish]
    change X.finish m (X.cutStep (X.pureRow m) (X.run n j)) = _
    rw [← hs]
    exact ih _ (by omega)

/-- Evaluated flags for the translated cut minus its anchor and all increment copies. -/
def computed (n : ℕ) : OutcomeRow F Γ := X.finish n (X.cutInitial (X.pureRow n))

theorem computed_run (n : ℕ) : X.computed n = X.run n n := X.finish_run n 0 n (by simp)

/-- The computed result is the actual game flag, in either starting convention. -/
theorem computed_correct (n : ℕ) (f : F) (γ : Γ) (p : Player) :
    X.computed n f γ p = leftFlag p ((X.cut.translate (n • X.increment.value)).value +
      X.followers.value f + X.torsion.value γ - n • X.increment.value) := by
  rw [computed_run, run_eq_cut _ n n le_rfl, rowCut_value, X.negative_value,
    nsmul_of_neg, sub_eq_add_neg]

/-- The autonomous state retains the pure row and the full composed cut update. -/
abbrev ProcessState (F : Type u) (H : Type v) (Γ : Type w) :=
  OutcomeRow H Γ × (OutcomeRow F Γ → OutcomeRow F Γ)

def processStep (x : ProcessState F H Γ) : ProcessState F H Γ :=
  (X.pureStep x.1, fun row ↦ x.2 (X.cutStep x.1 row))

private theorem process_orbit (n : ℕ) :
    orbit X.processStep (X.pureInitial, id) n = (X.pureRow n, X.finish n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, ih]; rfl

/-- With no sign restriction, the computed comparisons are eventually periodic.
The cutoff and period together are bounded by the size of the autonomous state space. -/
theorem computed_eventually_periodic [Fintype F] [Fintype H] [Fintype Γ]
    [DecidableEq F] [DecidableEq H] [DecidableEq Γ] :
    ∃ start period, 0 < period ∧ start + period ≤ Fintype.card (ProcessState F H Γ) ∧
      ∀ n, start ≤ n → X.computed (n + period) = X.computed n := by
  obtain ⟨s, p, hp, hb, he⟩ := orbit_eventually_periodic X.processStep (X.pureInitial, id)
  refine ⟨s, p, hp, hb, ?_⟩
  intro n hn
  have hr := he n hn
  rw [X.process_orbit, X.process_orbit] at hr
  exact congrArg (fun x : ProcessState F H Γ ↦ x.2 (X.cutInitial x.1)) hr

private theorem flag_mono {g g' : Game.{0}} (h : g ≤ g') (p : Player) :
    leftFlag p g = true → leftFlag p g' = true := by
  rw [leftFlag_true, leftFlag_true]
  cases p with
  | left => exact fun ha hb ↦ ha (h.trans hb)
  | right => exact fun ha ↦ ha.trans h

private theorem flag_antitone_false {g g' : Game.{0}} (h : g ≤ g') (p : Player)
    (hf : leftFlag p g' = false) : leftFlag p g = false := by
  cases he : leftFlag p g with
  | false => rfl
  | true => rw [flag_mono h p he] at hf; exact hf

private theorem extend_nonnegative (A D : Game.{0}) (hD : 0 ≤ D) : A ≤ A + D := by
  simpa only [add_zero] using add_le_add (le_refl A) hD

private theorem reducing_negative (D : Game.{0}) (hD : 0 ≤ D) : -D ≤ 0 := by
  simpa using add_le_add (le_refl (-D)) hD

private theorem curried_stabilizes {U : Type u} [Fintype U] [Fintype Γ]
    (update : OutcomeRow U Γ → OutcomeRow U Γ) (initial : OutcomeRow U Γ) (chosen : Bool)
    (monotone : ∀ n f γ p, orbit update initial n f γ p = chosen →
      orbit update initial (n + 1) f γ p = chosen)
    (n : ℕ) (hn : Fintype.card (U × Γ × Player) ≤ n) :
    orbit update initial n = orbit update initial (Fintype.card (U × Γ × Player)) := by
  let step (r : U × Γ × Player → Bool) (i : U × Γ × Player) :=
    update (fun f γ p ↦ r (f, γ, p)) i.1 i.2.1 i.2.2
  let base (i : U × Γ × Player) := initial i.1 i.2.1 i.2.2
  have he (m : ℕ) : orbit step base m = fun (i : U × Γ × Player) ↦
      orbit update initial m i.1 i.2.1 i.2.2 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [orbit_succ, orbit_succ, ih]
  have h := orbit_row_stabilizes step base chosen (by
    intro m i hi
    rw [he] at hi ⊢
    exact monotone m i.1 i.2.1 i.2.2 hi) n hn
  rw [he, he] at h
  funext f γ p
  exact congrFun h (f, γ, p)

private theorem pureRow_stable [Fintype H] [Fintype Γ] (hD : 0 ≤ X.increment.value)
    (n : ℕ) (hn : Fintype.card (H × Γ × Player) ≤ n) :
    X.pureRow n = X.pureRow (Fintype.card (H × Γ × Player)) := by
  apply curried_stabilizes X.pureStep X.pureInitial true ?_ n hn
  intro j f γ p h
  change X.pureRow j f γ p = true at h
  change X.pureRow (j + 1) f γ p = true
  rw [pureRow_value] at h ⊢
  rw [succ_nsmul, ← add_assoc]
  exact flag_mono (extend_nonnegative _ _ hD) p h

private theorem early_run [Fintype H] [Fintype Γ] (hD : 0 ≤ X.increment.value)
    (n j : ℕ) (hn : Fintype.card (H × Γ × Player) + j ≤ n) :
    X.run n j = orbit (X.cutStep (X.pureRow (Fintype.card (H × Γ × Player))))
      (X.cutInitial (X.pureRow (Fintype.card (H × Γ × Player)))) j := by
  induction j with
  | zero => rw [run, orbit_zero, X.pureRow_stable hD n (by omega)]
  | succ j ih =>
    rw [run, orbit_succ, X.pureRow_stable hD (n - (j + 1)) (by omega), ih (by omega)]

/-- An explicit stabilization cutoff for nonnegative increments. -/
def cutoff [Fintype F] [Fintype H] [Fintype Γ] : ℕ :=
  Fintype.card (H × Γ × Player) + Fintype.card (F × Γ × Player)

/-- Beyond the sum of the two row widths, both starting flags are constant. -/
theorem computed_stable [Fintype F] [Fintype H] [Fintype Γ] (hD : 0 ≤ X.increment.value)
    (n : ℕ) (hn : cutoff (F := F) (H := H) (Γ := Γ) ≤ n) :
    X.computed n = X.computed (cutoff (F := F) (H := H) (Γ := Γ)) := by
  let c := Fintype.card (H × Γ × Player)
  let width := Fintype.card (F × Γ × Player)
  let update := X.cutStep (X.pureRow c)
  let base := X.cutInitial (X.pureRow c)
  have hstable (j : ℕ) (hj : width ≤ j) : orbit update base j = orbit update base width := by
    apply curried_stabilizes update base false ?_ j hj
    intro k f γ p h
    let total := c + k + 1
    have h₁ := X.early_run hD total k (by dsimp [total]; omega)
    have h₂ := X.early_run hD total (k + 1) (by dsimp [total]; omega)
    change X.run total k = orbit update base k at h₁
    change X.run total (k + 1) = orbit update base (k + 1) at h₂
    rw [← h₁, run_eq_cut _ _ _ (by dsimp [total]; omega), rowCut_value] at h
    rw [← h₂, run_eq_cut _ _ _ (by dsimp [total]; omega), rowCut_value]
    rw [show (k + 1) • X.negative.value = k • X.negative.value + X.negative.value from
      succ_nsmul X.negative.value k, ← add_assoc]
    apply flag_antitone_false _ p h
    apply (le_of_le_of_eq (add_le_add (le_refl _) ?_) (add_zero _))
    rw [X.negative_value]
    exact reducing_negative _ hD
  change c + width ≤ n at hn
  have eq_finish (m : ℕ) (hm : c + width ≤ m) :
      X.computed m = X.finish c (orbit update base width) := by
    rw [computed_run, ← X.finish_run m (m - c) c (by omega),
      X.early_run hD m (m - c) (by omega)]
    exact congrArg (X.finish c) (hstable (m - c) (by omega))
  exact (eq_finish n hn).trans (eq_finish (c + width) le_rfl).symm

section Decision

variable [Fintype F] [Fintype H] [Fintype Γ]

/-- Evaluate a Boolean condition on the complete range of relevant rows. -/
def testRows (test : OutcomeRow F Γ → Bool) : Bool :=
  (List.range (cutoff (F := F) (H := H) (Γ := Γ) + 1)).all (fun n ↦ test (X.computed n))

theorem testRows_iff (hD : 0 ≤ X.increment.value) (test : OutcomeRow F Γ → Bool) :
    X.testRows test = true ↔ ∀ n, test (X.computed n) = true := by
  simp only [testRows, List.all_eq_true, List.mem_range]
  refine ⟨?_, fun h n _ ↦ h n⟩
  intro h n
  by_cases hn : n < cutoff (F := F) (H := H) (Γ := Γ) + 1
  · exact h n hn
  · rw [X.computed_stable hD n (by omega)]
    exact h _ (by omega)

/-- Test whether the shifted anchor is below every shifted cut. -/
def testLower (f : F) (γ : Γ) : Bool := X.testRows (fun row ↦ row f γ .right)

/-- Test whether the shifted anchor is above every shifted cut. -/
def testUpper (f : F) (γ : Γ) : Bool := X.testRows (fun row ↦ !(row f γ .left))

/-- Test equality of the shifted anchor and cut at every shift. -/
def testEquality (f : F) (γ : Γ) : Bool := X.testLower f γ && X.testUpper f γ

omit [Fintype F] [Fintype H] [Fintype Γ] in
private theorem computed_anchor (f : F) (γ : Γ) (hγ : X.torsion.value γ = 0)
    (n : ℕ) (p : Player) : X.computed n f γ p =
      leftFlag p ((X.cut.translate (n • X.increment.value)).value -
        (-X.followers.value f + n • X.increment.value)) := by
  rw [computed_correct, hγ, add_zero]
  congr 1
  abel

/-- The lower comparison test is equivalent to the game inequality for every shift. -/
theorem testLower_iff (hD : 0 ≤ X.increment.value) (f : F) (γ : Γ)
    (hγ : X.torsion.value γ = 0) : X.testLower f γ = true ↔
      ∀ n : ℕ, -X.followers.value f + n • X.increment.value ≤
        (X.cut.translate (n • X.increment.value)).value := by
  rw [testLower, X.testRows_iff hD]
  simp only [X.computed_anchor f γ hγ, leftFlag_true, Wins, sub_nonneg]

/-- The upper comparison test is equivalent to the reverse game inequality for every shift. -/
theorem testUpper_iff (hD : 0 ≤ X.increment.value) (f : F) (γ : Γ)
    (hγ : X.torsion.value γ = 0) : X.testUpper f γ = true ↔
      ∀ n : ℕ, (X.cut.translate (n • X.increment.value)).value ≤
        -X.followers.value f + n • X.increment.value := by
  classical
  rw [testUpper, X.testRows_iff hD]
  simp only [X.computed_anchor f γ hγ, Bool.not_eq_true', ← Bool.not_eq_true,
    leftFlag_true, Wins, not_not, sub_nonpos]

/-- The equality test is equivalent to equality of actual game values for every shift. -/
theorem testEquality_iff (hD : 0 ≤ X.increment.value) (f : F) (γ : Γ)
    (hγ : X.torsion.value γ = 0) : X.testEquality f γ = true ↔
      ∀ n : ℕ, (X.cut.translate (n • X.increment.value)).value =
        -X.followers.value f + n • X.increment.value := by
  rw [testEquality, Bool.and_eq_true, X.testLower_iff hD f γ hγ, X.testUpper_iff hD f γ hγ]
  exact ⟨fun ⟨lower, upper⟩ n ↦ le_antisymm (upper n) (lower n),
    fun h ↦ ⟨fun n ↦ (h n).ge, fun n ↦ (h n).le⟩⟩

end Decision

end TranslationRows
end Xxoxxo.Robust

end
