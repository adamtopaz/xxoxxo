/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board

/-!
# Endpoint periodicity from finite checks

The provisional assignment repeats its six reference values with a gain of one `up`.
The induction identifies this assignment with the true value by lifting the option lists
from a board twelve cells shorter.
-/

namespace Xxoxxo

public noncomputable section

private def assignedFamily (n : ℕ) (ends : Ends) : Game.{0} :=
  if n < 28 then value (family n ends)
  else value (family (28 + (n - 28) % 6) ends) + ((n - 28) / 6) • up

private def assigned (w : Word) : Game.{0} := by
  classical
  exact if h : 28 ≤ w.length ∧ ∃ ends, family w.length ends = w then
    assignedFamily w.length (Classical.choose h.2)
  else value w

private theorem assigned_family (n : ℕ) (ends : Ends) :
    assigned (family n ends) = assignedFamily n ends := by
  classical
  unfold assigned
  split
  · rename_i h
    have hn : 28 ≤ n := by simpa only [family_length] using h.1
    have he : family n (Classical.choose h.2) = family n ends := by
      simpa only [family_length] using Classical.choose_spec h.2
    rw [family_ends_injective (by omega) he, family_length]
  · rename_i h
    have hn : n < 28 := by
      by_contra! hn
      exact h ⟨by simpa only [family_length], ends, by simp only [family_length]⟩
    simp [assignedFamily, hn]

private theorem assigned_step (n : ℕ) (ends : Ends) (hn : 28 ≤ n) :
    assigned (family (n + 6) ends) = assigned (family n ends) + up := by
  have hrem : (n + 6 - 28) % 6 = (n - 28) % 6 := by omega
  have hquot : (n + 6 - 28) / 6 = (n - 28) / 6 + 1 := by omega
  have hShort : ¬ n < 28 := by omega
  have hLong : ¬ n + 6 < 28 := by omega
  simp only [assigned_family, assignedFamily, hShort, hLong, ↓reduceIte, hrem, hquot,
    add_nsmul, one_nsmul, add_assoc]

private theorem assigned_iterate (base j : ℕ) (ends : Ends) (hb : 28 ≤ base) :
    assigned (family (base + 6 * j) ends) = assigned (family base ends) + j • up := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, assigned_step _ ends (by omega), ih]
    simp [succ_nsmul, add_assoc]

private theorem optionValues_assigned_iterate (base j : ℕ) (ends : Ends) (p : Stone)
    (hb : 62 ≤ base) (g : Game.{0}) :
    g ∈ optionValues assigned (family (base + 6 * j) ends) p ↔
      ∃ x ∈ optionValues assigned (family base ends) p, g = x + j • up := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc,
      optionValues_family_shift (T := 28) (by decide) (by omega) assigned up assigned_step]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (ih y).mp hy
      exact ⟨x, hx, by simp [succ_nsmul, add_assoc]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x + j • up, (ih _).mpr ⟨x, hx, rfl⟩, ?_⟩
      simp [succ_nsmul, add_assoc]

private theorem assigned_agrees_on_smaller_words {n : ℕ}
    (ih : ∀ m < n, ∀ ends, assigned (family m ends) = value (family m ends))
    (w : Word) (hw : w.length < n) : assigned w = value w := by
  classical
  by_cases h : 28 ≤ w.length ∧ ∃ ends, family w.length ends = w
  · obtain ⟨ends, he⟩ := h.2
    exact (congrArg assigned he.symm).trans ((ih _ hw ends).trans (congrArg value he))
  · simp only [assigned, h, ↓reduceDIte]

private theorem optionValues_assigned_eq {n : ℕ}
    (ih : ∀ m < n, ∀ ends, assigned (family m ends) = value (family m ends))
    (w : Word) (hw : w.length ≤ n) (p : Stone) :
    optionValues assigned w p = optionValues value w p := by
  unfold optionValues
  apply List.map_congr_left
  intro f hf
  obtain ⟨hl, hr⟩ := fragment_lengths_lt hf
  rw [assigned_agrees_on_smaller_words ih f.1 (hl.trans_le hw),
    assigned_agrees_on_smaller_words ih f.2 (hr.trans_le hw)]

private theorem assigned_eq_value
    (shifts : ∀ n ends, 34 ≤ n → n ≤ 73 →
      value (family n ends) = value (family (n - 6) ends) + up)
    (witnesses : ∀ n ends, 62 ≤ n → n ≤ 67 →
      (∃ l ∈ optionValues value (family n ends) .x, value (family n ends) ≤ l + 2 • up) ∧
      (∃ r ∈ optionValues value (family n ends) .o, r + up ≤ value (family n ends) + star))
    (n : ℕ) (ends : Ends) : assigned (family n ends) = value (family n ends) := by
  induction n using Nat.strong_induction_on generalizing ends with
  | ind n ih =>
    by_cases hsmall : n < 34
    · rw [assigned_family]
      by_cases hshort : n < 28
      · simp [assignedFamily, hshort]
      · have hrem : 28 + (n - 28) % 6 = n := by omega
        have hquot : (n - 28) / 6 = 0 := by omega
        simp [assignedFamily, hshort, hrem, hquot]
    by_cases hbounded : n ≤ 73
    · calc
        assigned (family n ends) = assigned (family (n - 6) ends) + up := by
          simpa only [Nat.sub_add_cancel (by omega : 6 ≤ n)] using
            assigned_step (n - 6) ends (by omega)
        _ = value (family n ends) := by
          rw [ih (n - 6) (by omega), shifts n ends (by omega) hbounded]
    let m := n - 12
    -- Use the reference length in `[62, 67]` with the same residue modulo six as `m`.
    let base := 62 + (m - 62) % 6
    let j := (m - 62) / 6
    have hm : 62 ≤ m := by dsimp [m]; omega
    have hb : 62 ≤ base := by dsimp [base]; omega
    have hb' : base ≤ 67 := by dsimp [base]; omega
    have hmn : m + 12 = n := by dsimp [m]; omega
    have hj : base + 6 * j = m := by dsimp [base, j]; omega
    -- Every option on any of these boards splits into words shorter than `n`.
    have hoption (k : ℕ) (hk : k ≤ n) (p : Stone) :
        optionValues assigned (family k ends) p = optionValues value (family k ends) p :=
      optionValues_assigned_eq ih _ (by simpa only [family_length] using hk) p
    have hval : value (family m ends) = value (family base ends) + j • up := by
      simpa only [hj, ih m (by omega) ends, ih base (by omega) ends] using
        assigned_iterate base j ends (by omega)
    have htranslate (p : Stone) (g : Game.{0}) :
        g ∈ optionValues value (family m ends) p ↔
          ∃ x ∈ optionValues value (family base ends) p, g = x + j • up := by
      simpa only [hj, hoption m (by omega), hoption base (by omega)] using
        optionValues_assigned_iterate base j ends p hb g
    have htranslate₂ (p : Stone) (g : Game.{0}) :
        g ∈ optionValues value (family n ends) p ↔
          g ∈ (optionValues value (family m ends) p).map (· + 2 • up) := by
      simpa only [show m + 6 * 2 = n by omega, hoption n le_rfl, hoption m (by omega),
        List.mem_map, eq_comm (a := g)] using optionValues_assigned_iterate m 2 ends p hm g
    -- Translation preserves each witness comparison in the ordered additive group of games.
    obtain ⟨⟨l, hl, hle⟩, ⟨r, hr, hre⟩⟩ := witnesses base ends hb hb'
    have hL : ∃ x ∈ optionValues value (family m ends) .x,
        value (family m ends) ≤ x + 2 • up := by
      refine ⟨l + j • up, (htranslate .x _).mpr ⟨l, hl, rfl⟩, ?_⟩
      simpa [hval, add_assoc, add_left_comm, add_comm] using add_le_add_right hle (j • up)
    have hR : ∃ x ∈ optionValues value (family m ends) .o,
        x + up ≤ value (family m ends) + star := by
      refine ⟨r + j • up, (htranslate .o _).mpr ⟨r, hr, rfl⟩, ?_⟩
      simpa [hval, add_assoc, add_left_comm, add_comm] using add_le_add_right hre (j • up)
    have hvalue := value_eq_gameFromOptions (family m ends)
    rw [hvalue] at hL hR
    have hLift : value (family n ends) = value (family m ends) + 2 • up := by
      calc
        value (family n ends) = gameFromOptions
            ((optionValues value (family m ends) .x).map (· + 2 • up))
            ((optionValues value (family m ends) .o).map (· + 2 • up)) :=
          (value_eq_gameFromOptions _).trans
            (gameFromOptions_eq_of_mem_iff (htranslate₂ .x) (htranslate₂ .o))
        _ = value (family m ends) + 2 • up := by
          rw [gameFromOptions_translate_two_up hL hR, ← hvalue]
    simpa only [show m + 6 * 2 = n by omega, ih m (by omega) ends, ← hLift] using
      assigned_iterate m 2 ends (by omega)

/-- The finite shifts and witnesses imply periodicity for all three phases and both endpoints. -/
theorem endpoint_periodicity_of_finite_checks
    (shifts : ∀ n ends, 34 ≤ n → n ≤ 73 →
      value (family n ends) = value (family (n - 6) ends) + up)
    (witnesses : ∀ n ends, 62 ≤ n → n ≤ 67 →
      (∃ l ∈ optionValues value (family n ends) .x, value (family n ends) ≤ l + 2 • up) ∧
      (∃ r ∈ optionValues value (family n ends) .o, r + up ≤ value (family n ends) + star))
    (n : ℕ) (ends : Ends) (hn : 28 ≤ n) :
    value (family (n + 6) ends) = value (family n ends) + up := by
  simpa only [assigned_eq_value shifts witnesses] using assigned_step n ends hn

end

end Xxoxxo
