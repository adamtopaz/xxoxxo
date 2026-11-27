/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.PathTest
import Xxoxxo.Certificate
import Xxoxxo.Conjecture

/-! # Recovering the original Clobber conjecture by affine comparison -/

public section

namespace Xxoxxo.Affine

private abbrev xxo : Word := [.x, .x, .o]

private theorem backgroundLetter_xxo (i : ℕ) : backgroundLetter xxo i = pattern i := by
  have h := Nat.mod_lt i (by decide : 0 < 3)
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold backgroundLetter pattern
  change (xxo[i % 3]?).getD .x = _
  rcases hi with hi | hi | hi <;> rw [hi] <;> decide

private theorem pathFamily_xxo (n : ℕ) (e : PathEnds xxo) :
    pathFamily xxo n e = family n ⟨e.phase, e.left, e.right⟩ := by
  unfold pathFamily family
  congr 1
  funext i
  simp only [PathEnds.color, Ends.color, backgroundLetter_xxo]

private theorem xxo_shift (n : ℕ) (e : PathEnds xxo) (hlo : 34 ≤ n) (hhi : n < 74) :
    value (pathFamily xxo n e) = value (pathFamily xxo (n - 6) e) + up := by
  simpa only [pathFamily_xxo] using bounded_shift n ⟨e.phase, e.left, e.right⟩ hlo (by omega)

private theorem xxo_actual_witnesses (n : ℕ) (e : PathEnds xxo) (hlo : 62 ≤ n) (hhi : n < 74) :
    let w := pathFamily xxo n e
    (∃ l ∈ optionValues value w .x, value w ≤ l + 2 • up) ∧
    (∃ r ∈ optionValues value w .o, r + up ≤ value w + star) := by
  dsimp only
  by_cases hsmall : n ≤ 67
  · simpa only [pathFamily_xxo] using bounded_witnesses n ⟨e.phase, e.left, e.right⟩ hlo hsmall
  let m := n - 6
  have hm : 62 ≤ m := by dsimp [m]; omega
  have hsum : m + 6 = n := by dsimp [m]; omega
  have hfinite := pathProposal_eq_of_finite_shifts (T := 28) (d := 6) (B := 74)
    (D := up) (background := xxo) (by decide) (by decide) xxo_shift
  have hopt (s : ℕ) (hs : s < 74) (p : Stone) :
      optionValues (pathProposal 28 6 up) (pathFamily xxo s e) p =
        optionValues value (pathFamily xxo s e) p :=
    pathOptionValues_eq_value e p _ fun i hi tau => hfinite i tau (hi.trans hs)
  have hmem (p : Stone) (g : Game.{0}) :
      g ∈ optionValues value (pathFamily xxo n e) p ↔
        ∃ x ∈ optionValues value (pathFamily xxo m e) p, g = x + up := by
    have h := pathOptions_family_shift (T := 28) (d := 6) (n := m) (by decide)
      (by decide : xxo.length ∣ 6) hm (pathProposal 28 6 up) up
      (fun _ tau hi => pathProposal_step (by decide) (by decide) hi tau up) e p g
    rwa [hsum, hopt n hhi, hopt m (by omega)] at h
  have href : (∃ l ∈ optionValues value (pathFamily xxo m e) .x,
      value (pathFamily xxo m e) ≤ l + 2 • up) ∧
    (∃ r ∈ optionValues value (pathFamily xxo m e) .o,
      r + up ≤ value (pathFamily xxo m e) + star) := by
    simpa only [pathFamily_xxo] using
      bounded_witnesses m ⟨e.phase, e.left, e.right⟩ hm (by dsimp [m]; omega)
  obtain ⟨⟨l, hl, hL⟩, ⟨r, hr, hR⟩⟩ := href
  have hval := xxo_shift n e (by omega) hhi
  refine ⟨⟨l + up, (hmem .x _).mpr ⟨l, hl, rfl⟩, ?_⟩,
    ⟨r + up, (hmem .o _).mpr ⟨r, hr, rfl⟩, ?_⟩⟩
  · simpa [hval, m, add_assoc, add_left_comm, add_comm] using add_le_add_right hL up
  · simpa [hval, m, add_assoc, add_left_comm, add_comm] using add_le_add_right hR up

private theorem xxo_witnesses (n : ℕ) (e : PathEnds xxo) (hlo : 62 ≤ n) (hhi : n < 74) :
    let Q := pathMoveCut value (pathFamily xxo n e)
    let K : Cut := ⟨[0], [up + star]⟩
    Q.LowerWitness K ∧ Q.UpperWitness K := by
  have hval : (pathMoveCut value (pathFamily xxo n e)).value = value (pathFamily xxo n e) :=
    (value_eq_gameFromOptions _).symm
  obtain ⟨⟨l, hl, hL⟩, ⟨r, hr, hR⟩⟩ := xxo_actual_witnesses n e hlo hhi
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain rfl : a = 0 := by simpa using ha
    refine ⟨l, hl, ?_⟩
    change (pathMoveCut value (pathFamily xxo n e)).value + 0 ≤
      l + gameFromOptions [0] [up + star]
    rw [hval, ← two_up_presentation, add_zero]
    exact hL
  · intro a ha
    obtain rfl : a = up + star := by simpa using ha
    refine ⟨r, hr, ?_⟩
    change r + gameFromOptions [0] [up + star] ≤
      (pathMoveCut value (pathFamily xxo n e)).value + (up + star)
    rw [← two_up_presentation, hval]
    simpa [two_nsmul, add_assoc, add_left_comm, add_comm] using add_le_add_right hR up

/-- The original endpoint periodicity is an instance of the affine comparison theorem. -/
theorem xxo_endpoint_periodicity_via_affine (n : ℕ) (ends : Ends) (hn : 28 ≤ n) :
    value (family (n + 6) ends) = value (family n ends) + up := by
  have h := path_period_of_checks (T := 28) (d := 6) (k := 2) (D := up)
    (background := xxo) (by decide) (by decide) (by decide) ⟨[0], [up + star]⟩
    (by decide) two_up_presentation.symm xxo_shift xxo_witnesses n
    ⟨ends.phase, ends.left, ends.right⟩ hn
  cases ends
  simpa only [pathFamily_xxo] using h

/-- The repeated-block conjecture also follows from the affine comparison theorem. -/
theorem xxoxxo_conjecture_via_affine (t : ℕ) :
    value (repeatXXO t) = ((t + 1) / 2) • up :=
  repeats_of_endpoint_periodicity xxo_endpoint_periodicity_via_affine t

end Xxoxxo.Affine

end
