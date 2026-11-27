/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.OneWhite
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-! # The two-arm family with fixed star parity

The white stone can enter either arm. The resulting right options differ by
one up and a change in star parity. Translating their fixed-parity cut makes
its successive differences strictly decrease.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

/-- An arm with a stock of ups and an optional star. -/
def arm (n : ℕ) (e : Bool) : Game.{0} := n • up + if e then star else 0

@[simp] theorem arm_false (n : ℕ) : arm n false = n • up := by simp [arm]
@[simp] theorem arm_true (n : ℕ) : arm n true = n • up + star := by simp [arm]

theorem arm_succ (n : ℕ) (e : Bool) : arm (n + 1) e = arm n e + up := by
  simp only [arm, succ_nsmul]
  abel

theorem arm_add_star (n : ℕ) (e : Bool) : arm n e + star = arm n (!e) := by
  cases e <;> simp [arm, add_assoc, star_add_star]

private theorem arm_mono (e : Bool) : Monotone (fun n ↦ arm n e) :=
  fun _ _ h ↦ add_le_add (nsmul_up_strictMono.monotone h) le_rfl

private theorem arm_not_le_pure {n m : ℕ} (h : n < m) (e : Bool) : ¬arm m e ≤ n • up := by
  intro he
  have h' := (arm_mono e (show n + 1 ≤ m by omega)).trans he
  cases e with
  | false => exact (nsmul_up_strictMono (Nat.lt_succ_self n)).not_ge (by simpa using h')
  | true =>
    have h'' : n • up + (up + star) ≤ n • up + 0 := by
      simpa [arm, succ_nsmul, add_assoc] using h'
    exact up_star_not_le_zero (le_of_add_le_add_left h'')

private theorem arm_lt_extra (n : ℕ) (e : Bool) : arm n e < (n + 2) • up := by
  cases e with
  | false => rw [arm_false]; exact nsmul_up_strictMono (by omega : n < n + 2)
  | true =>
    rw [arm_true, add_nsmul]
    exact add_lt_add_right star_lt_two_up _

/-- The fixed-parity cut; the actual path uses the parity of its shorter end follower. -/
def armCut (m : ℕ) (e : Bool) : Cut := ⟨[0], [arm m e, arm (m + 1) (!e)]⟩

private theorem armCut_not_nonpos (m : ℕ) (e : Bool) : ¬(armCut m e).value ≤ 0 :=
  Cut.not_ge_left (by simp [armCut])

private theorem pure_le_armCut {k m : ℕ} {e : Bool}
    (h₁ : ¬arm m e ≤ (k + 1) • up) (h₂ : ¬arm (m + 1) (!e) ≤ (k + 1) • up) :
    (k + 1) • up ≤ (armCut m e).value := by
  rw [nsmul_up_presentation]
  apply Cut.le_iff.mpr
  constructor
  · simpa [upCutTo] using armCut_not_nonpos m e
  · intro r hr
    rw [← nsmul_up_presentation]
    rcases (show r = arm m e ∨ r = arm (m + 1) (!e) by simpa [armCut] using hr) with rfl | rfl
    · exact h₁
    · exact h₂

/-- The lower comparison uses the single Left option of the pure stock. -/
theorem pure_le_armCut_succ (m : ℕ) (hm : 1 ≤ m) (e : Bool) :
    m • up ≤ (armCut (m + 1) e).value := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  apply pure_le_armCut <;> apply arm_not_le_pure <;> omega

private theorem pure_option_le_succ (m : ℕ) (hm : 1 ≤ m) (e : Bool) :
    ∃ r ∈ (armCut m e).right, r ≤ (armCut (m + 1) e).value := by
  cases e with
  | false => exact ⟨m • up, by simp [armCut], pure_le_armCut_succ m hm false⟩
  | true =>
    refine ⟨(m + 1) • up, by simp [armCut], pure_le_armCut ?_ ?_⟩
    · rw [arm_true]
      intro h
      have : (m + 1) • up + star ≤ (m + 1) • up + 0 := by simpa using h
      exact IGame.star_fuzzy_zero.not_le (le_of_add_le_add_left this : star ≤ 0)
    · exact arm_not_le_pure (by omega) _

/-- An upper comparison for the two-arm cut, valid at either star parity. -/
theorem armCut_le_pure (m : ℕ) (e : Bool) : (armCut m e).value ≤ (m + 2) • up := by
  rw [show m + 2 = (m + 1) + 1 by omega, nsmul_up_presentation]
  apply Cut.le_iff.mpr
  constructor
  · intro l hl
    obtain rfl : l = 0 := by simpa [armCut] using hl
    rw [← nsmul_up_presentation]
    simpa using (nsmul_up_strictMono (show 0 < m + 1 + 1 by omega)).not_ge
  · intro r hr
    obtain rfl : r = (m + 1) • up + star := by simpa [upCutTo] using hr
    cases e with
    | false => exact Cut.not_le_right (by simp [armCut])
    | true =>
      intro h
      exact (Cut.not_le_right (Q := armCut m true) (r := arm m true) (by simp [armCut]))
        ((arm_mono true (Nat.le_succ m)).trans h)

private theorem not_succ_le (m : ℕ) (hm : 1 ≤ m) (e : Bool) :
    ¬(armCut (m + 1) e).value ≤ (armCut m e).value := by
  obtain ⟨r, hr, hle⟩ := pure_option_le_succ m hm e
  exact fun h ↦ Cut.not_le_right hr (hle.trans h)

private theorem armCut_add_star_le_succ (m : ℕ) (hm : 2 ≤ m) (e : Bool) :
    (armCut m e).value + star ≤ (armCut (m + 1) e).value := by
  rw [← starCut_value, ← Cut.value_add]
  apply Cut.le_iff.mpr
  constructor
  · intro l hl
    have hh : l = star ∨ l = (armCut m e).value := by
      change l ∈ ([0].map (· + starCut.value) ++ [0].map ((armCut m e).value + ·)) at hl
      simpa using hl
    rcases hh with rfl | rfl
    · exact (star_lt_two_up.trans_le ((nsmul_up_strictMono.monotone hm).trans
        (pure_le_armCut_succ m (by omega) e))).not_ge
    · exact not_succ_le m (by omega) e
  · intro r hr
    have hopt (x) (hx : x ∈ (armCut m e).right) :
        x + star ∈ ((armCut m e).add starCut).right := by
      change x + star ∈ ((armCut m e).right.map (· + starCut.value) ++ _)
      simp [hx]
    rcases (show r = arm (m + 1) e ∨ r = arm (m + 2) (!e) by simpa [armCut] using hr) with rfl | rfl
    · have hp := hopt _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [arm_add_star, Bool.not_not] at hp
      exact Cut.not_le_right hp
    · have hp := hopt _ (List.mem_cons_self ..)
      rw [arm_add_star] at hp
      exact fun h ↦ Cut.not_le_right hp ((arm_mono (!e) (by omega : m ≤ m + 2)).trans h)

/-- One additional up is a strict lower bound for the next fixed-parity cut. -/
theorem armCut_add_up_lt_succ (m : ℕ) (hm : 2 ≤ m) (e : Bool) :
    (armCut m e).value + up < (armCut (m + 1) e).value := by
  rw [← upCut_value, ← Cut.value_add]
  apply lt_of_le_not_ge
  · apply Cut.le_iff.mpr
    constructor
    · intro l hl
      have hh : l = up ∨ l = (armCut m e).value := by
        change l ∈ ([0].map (· + upCut.value) ++ [0].map ((armCut m e).value + ·)) at hl
        simpa using hl
      rcases hh with rfl | rfl
      · have h : 1 • up < m • up := nsmul_up_strictMono (by omega)
        simpa only [one_nsmul] using (h.trans_le (pure_le_armCut_succ m (by omega) e)).not_ge
      · exact not_succ_le m (by omega) e
    · intro r hr
      apply Cut.not_le_right
      change r ∈ ((armCut m e).right.map (· + upCut.value) ++ _)
      apply List.mem_append_left
      rw [upCut_value]
      simpa [armCut, ← arm_succ] using hr
  · intro h
    have hr : (armCut m e).value + star ∈ ((armCut m e).add upCut).right := by
      apply List.mem_append_right
      exact List.mem_singleton_self _
    exact (Cut.le_iff.mp h).2 _ hr (armCut_add_star_le_succ m hm e)

private theorem twice_right {Q : Cut} (g : Game.{0}) :
    g ∈ (Q.add Q).right ↔ ∃ r ∈ Q.right, g = r + Q.value := by
  simp only [Cut.add, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, hr, rfl⟩
    · exact ⟨r, hr, add_comm ..⟩
  · rintro ⟨r, hr, rfl⟩
    exact Or.inl ⟨r, hr, rfl⟩

private def armOptionCut (n : ℕ) (e : Bool) : Cut := upCutTo (arm (n + 1) (!e))

private theorem armOptionCut_value (n : ℕ) (e : Bool) :
    (armOptionCut n e).value = arm (n + 2) e := by
  cases e
  · simpa [armOptionCut] using (nsmul_up_presentation (n + 1)).symm
  · simpa [armOptionCut] using (nsmul_up_add_star_presentation n).symm

/-- Midpoint strict concavity of the values at fixed star parity. -/
theorem armCut_strict_midpoint (m : ℕ) (hm : 5 ≤ m) (e : Bool) :
    (armCut m e).value + (armCut (m + 2) e).value <
      (armCut (m + 1) e).value + (armCut (m + 1) e).value := by
  let A := armCut m e
  let B := armCut (m + 1) e
  let C := armCut (m + 2) e
  let V := B.add B
  let W := A.add C
  have hlo : (m + 4) • up < V.value := by
    have h := pure_le_armCut_succ m (by omega) e
    have h' : (m + m) • up ≤ V.value := by
      rw [add_nsmul, show V.value = B.value + B.value from Cut.value_add ..]
      exact add_le_add h h
    exact (nsmul_up_strictMono (show m + 4 < m + m by omega)).trans_le h'
  have hA : A.value < V.value :=
    (armCut_le_pure m e).trans_lt ((nsmul_up_strictMono.monotone (by omega)).trans_lt hlo)
  have hC : C.value < V.value := (armCut_le_pure (m + 2) e).trans_lt hlo
  have hstep : A.value + up < B.value := armCut_add_up_lt_succ m (by omega) e
  have hright (r) (hr : r ∈ B.right) : r + up ∈ C.right := by
    rcases (show r = arm (m + 1) e ∨ r = arm (m + 2) (!e) by simpa [B, armCut] using hr)
      with rfl | rfl <;> simp [C, armCut, ← arm_succ]
  change A.value + C.value < B.value + B.value
  rw [← Cut.value_add, ← Cut.value_add]
  change W.value < V.value
  apply lt_of_le_not_ge
  · apply Cut.le_iff.mpr
    constructor
    · intro l hl
      change l ∈ ([0].map (· + C.value) ++ [0].map (A.value + ·)) at hl
      rcases (show l = C.value ∨ l = A.value by simpa using hl) with rfl | rfl
      · exact hC.not_ge
      · exact hA.not_ge
    · intro v hv
      obtain ⟨r, hr, rfl⟩ := (twice_right _).mp hv
      have hw : A.value + (r + up) ∈ W.right :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, hright r hr, rfl⟩)
      exact fun h ↦ Cut.not_le_right hw ((show A.value + (r + up) < r + B.value by
        simpa only [add_comm, add_left_comm, add_assoc] using add_lt_add_right hstep r).le.trans h)
  · let R := armOptionCut m e
    have hR : R.value = arm (m + 2) e := armOptionCut_value m e
    have hw : (R.add A).value ∈ W.right := by
      rw [Cut.value_add, add_comm, hR]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩)
    have hX : (R.add A).value ≤ V.value := by
      apply Cut.le_iff.mpr
      constructor
      · intro l hl
        change l ∈ ([0].map (· + A.value) ++ [0].map (R.value + ·)) at hl
        rcases (show l = A.value ∨ l = R.value by simpa using hl) with rfl | rfl
        · exact hA.not_ge
        · rw [hR]
          exact ((arm_lt_extra (m + 2) e).trans hlo).not_ge
      · intro v hv
        obtain ⟨r, hr, rfl⟩ := (twice_right _).mp hv
        rw [Cut.value_add, hR]
        rcases (show r = arm (m + 1) e ∨ r = arm (m + 2) (!e) by simpa [B, armCut] using hr)
          with rfl | rfl
        · rw [arm_succ (m + 1)]
          exact (show arm (m + 1) e + up + A.value < arm (m + 1) e + B.value by
            simpa only [add_assoc, add_comm, add_left_comm] using
              add_lt_add_right hstep (arm (m + 1) e)).not_ge
        · intro h
          rw [← arm_add_star] at h
          have h' : arm (m + 2) e + A.value + (up + star) ≤ arm (m + 2) e + A.value := by
            refine le_trans ?_ h
            simpa only [add_assoc, add_comm, add_left_comm] using
              add_le_add_right hstep.le (arm (m + 2) e + star)
          apply up_star_not_le_zero
          exact le_of_add_le_add_left (show arm (m + 2) e + A.value + (up + star) ≤
            arm (m + 2) e + A.value + 0 by simpa using h')
    exact fun h ↦ (Cut.le_iff.mp h).2 _ hw hX

end Xxoxxo.Robust
end
