/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Cut
public import Xxoxxo.Affine.Cycle
import Xxoxxo.Conjecture

/-!
# From path periodicity to the value of a cycle

Each surviving path gains one up per two blocks. Four such steps give an increment with
a single option on each side, whose moves can be absorbed at eight reference cycles.
-/

public section

namespace Xxoxxo.Affine

/-- Every surviving path gains one up per two extra blocks, from ten blocks onward. -/
theorem cycle_path_shift (e : Ends) {t : ℕ} (ht : 10 ≤ t) (j : ℕ) :
    value (family (3 * (t + 2 * j) - 1) e) = value (family (3 * t - 1) e) + j • up := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3 * (t + 2 * (j + 1)) - 1 = (3 * (t + 2 * j) - 1) + 6 by omega,
      endpoint_periodicity _ e (by omega), ih, succ_nsmul, add_assoc]

private noncomputable def cycleCut (t : ℕ) : Cut :=
  ⟨[value (cycleLeftPath t)], [value (cycleRightPath t)]⟩

private theorem cut_shift {t : ℕ} (ht : 10 ≤ t) (j : ℕ) :
    cycleCut (t + 8 * j) = (cycleCut t).translate ((4 * j) • up) := by
  have h : 8 * j = 2 * (4 * j) := by omega
  simp [cycleCut, Cut.translate, cycleLeftPath, cycleRightPath, h, cycle_path_shift _ ht]

/-- The eight reference cycles and the small cases determine every nonempty repeated cycle. -/
theorem cycle_value_of_checks
    (four : 4 • up = gameFromOptions [0] [3 • up + star])
    (base : ∀ t, 1 ≤ t → t < 18 → cycleCutValue t = cycleTarget t)
    (witness : ∀ t, 10 ≤ t → t < 18 →
      cycleCutValue t ≤ value (cycleLeftPath t) + 4 • up ∧
      value (cycleRightPath t) + 4 • up ≤ cycleCutValue t + (3 • up + star))
    (t : ℕ) (ht : 1 ≤ t) : cycleValue (repeatXXO t) = cycleTarget t := by
  rw [cycleValue_repeat_eq_cut ht]
  by_cases hsmall : t < 18
  · exact base t ht hsmall
  let b := 10 + (t - 10) % 8
  let j := (t - 10) / 8
  have hb : 10 ≤ b := by dsimp [b]; omega
  have hb' : b < 18 := by dsimp [b]; omega
  have ht' : t = b + 8 * j := by dsimp [b, j]; omega
  let K : Cut := ⟨[0], [3 • up + star]⟩
  have hK : K.value = 4 • up := four.symm
  obtain ⟨hL, hR⟩ := witness b hb hb'
  have lower : (cycleCut b).LowerWitness K := by
    simpa [Cut.LowerWitness, K, cycleCut, Cut.value, ← four, cycleCutValue] using hL
  have upper : (cycleCut b).UpperWitness K := by
    simpa [Cut.UpperWitness, K, cycleCut, Cut.value, ← four, cycleCutValue] using hR
  have hmul : j • K.value = (4 * j) • up := by rw [hK, ← mul_nsmul, Nat.mul_comm]
  have hcut := (cycleCut b).translate_value_eq_nsmul K j lower upper
  rw [hmul, ← cut_shift hb j] at hcut
  change cycleCutValue (b + 8 * j) = cycleCutValue b + (4 * j) • up at hcut
  rw [← ht', base b (by omega) hb'] at hcut
  rw [hcut, cycleTarget, ite_eq_right (by omega), cycleTarget, ite_eq_right (by omega), ← add_nsmul]
  congr 1
  omega

end Xxoxxo.Affine
end
