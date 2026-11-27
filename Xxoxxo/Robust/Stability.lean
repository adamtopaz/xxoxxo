/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game.Up
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-! # Stability by repairing unmatched options

A charge controls the difference between an actual cut and a reference cut.
Matched options keep the charge from increasing. Unmatched options are bounded
using a change in reference value and a decrease in charge. The two raw options
in a stock of ups determine the numerical conditions on the charge coefficient.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open Affine

/-- The possible error from a reference value, measured in copies of up. -/
def Within (k : ℕ) (reference actual : Game.{0}) : Prop :=
  reference - k • up ≤ actual ∧ actual ≤ reference + k • up

namespace Within

theorem refl (g : Game.{0}) : Within 0 g g := by simp [Within]

theorem mono {k l : ℕ} {g h : Game.{0}} (hkl : k ≤ l) (h₁ : Within k g h) : Within l g h := by
  have hc := nsmul_up_strictMono.monotone hkl
  exact ⟨(sub_le_sub_left hc g).trans h₁.1, h₁.2.trans (add_le_add_right hc g)⟩

theorem add {k l : ℕ} {g h g' h' : Game.{0}} (h₁ : Within k g h) (h₂ : Within l g' h') :
    Within (k+l) (g+g') (h+h') := by
  unfold Within
  rw [add_nsmul, ← sub_add_sub_comm, ← add_add_add_comm]
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

theorem trans {k l : ℕ} {g h j : Game.{0}} (h₁ : Within k g h) (h₂ : Within l h j) :
    Within (k+l) g j := by
  unfold Within
  rw [add_nsmul, ← sub_sub, ← add_assoc]
  exact ⟨(sub_le_sub_right h₁.1 _).trans h₂.1, h₂.2.trans (add_le_add_left h₁.2 _)⟩

theorem neg {k : ℕ} {g h : Game.{0}} (hh : Within k g h) : Within k (-g) (-h) := by
  unfold Within
  constructor
  · simpa [sub_eq_add_neg, neg_add_rev, add_comm] using neg_le_neg_iff.mpr hh.2
  · simpa [sub_eq_add_neg, neg_add_rev, add_comm] using neg_le_neg_iff.mpr hh.1

end Within

/-- Actual and reference cuts, a charge, and the legal transitions before evaluating them. -/
structure StabilityData (State : Type*) where
  /-- The actual position and its options. -/
  actual : State → Cut
  /-- The reference position and its options. -/
  reference : State → Cut
  /-- The size of a state, decreasing on captures and proper component restrictions. -/
  size : State → ℕ
  /-- The charge of the discrepancies. -/
  charge : State → ℕ
  /-- The actual successor relation for each player. -/
  move : Player → State → State → Prop

namespace StabilityData

variable {State : Type*} (S : StabilityData State)

/-- Two smaller parts whose actual values, reference values and charges add. -/
def Split (x a b : State) : Prop :=
  S.size a < S.size x ∧ S.size b < S.size x ∧
    (S.actual x).value = (S.actual a).value + (S.actual b).value ∧
    (S.reference x).value = (S.reference a).value + (S.reference b).value ∧
    S.charge a + S.charge b = S.charge x

/-- A move that repairs a discrepancy, with a bounded change in reference value. -/
def Repair (E : ℕ) (p : Player) (x y : State) : Prop :=
  S.move p x y ∧ S.charge y < S.charge x ∧
    Within E (S.reference x).value (S.reference y).value

/-- The local assumptions at a state which is handled by comparing its moves. -/
structure Active (E : ℕ) (x : State) : Prop where
  /-- There is a charge-decreasing repair for either player. -/
  repair : ∀ p, ∃ y, S.Repair E p x y
  /-- A move either gives a reference option or repairs a discrepancy. -/
  actual_match : ∀ p y, S.move p x y →
    (S.reference y).value ∈ (S.reference x).options p ∨ S.Repair E p x y
  /-- Each reference option has a matching actual move or is close to its parent. -/
  reference_match : ∀ p g, g ∈ (S.reference x).options p →
    (∃ y, S.move p x y ∧ (S.reference y).value = g) ∨ Within E (S.reference x).value g

/-- The induction hypotheses needed for the comparison, including terminal and split cases. -/
structure Laws (E C : ℕ) : Prop where
  /-- The actual options are the values at legal successors. -/
  actual_options : ∀ p x g, g ∈ (S.actual x).options p ↔
    ∃ y, S.move p x y ∧ g = (S.actual y).value
  /-- Each legal move reduces size and does not increase the charge. -/
  smaller : ∀ p x y, S.move p x y → S.size y < S.size x ∧ S.charge y ≤ S.charge x
  /-- The state is directly bounded, splits into independent parts, or admits repair. -/
  local_cases : ∀ x, Within (C * S.charge x) (S.reference x).value (S.actual x).value ∨
    (∃ a b, S.Split x a b) ∨ S.Active E x

private theorem two_up_add_star_pos : 0 < 2 • up + star := by
  have h := add_lt_add_left star_lt_two_up star
  simpa only [star_add_star] using h

private theorem upper {E C : ℕ} (hEC : 2 * E ≤ C) (hC : E + 3 ≤ C)
    (law : S.Laws E C) (x : State) :
    (S.actual x).value ≤ (S.reference x).value + (C * S.charge x) • up := by
  induction x using (measure S.size).wf.induction with
  | h x ih =>
    rcases law.local_cases x with hbase | ⟨a,b,hs⟩ | hx
    · exact hbase.2
    · rw [hs.2.2.1, hs.2.2.2.1, ← hs.2.2.2.2, Nat.mul_add, add_nsmul, ← add_add_add_comm]
      exact add_le_add (ih a hs.1) (ih b hs.2.1)
    let H := S.reference x
    obtain ⟨z, hz⟩ := hx.repair .right
    have hstock : 0 < C * S.charge x :=
      Nat.mul_pos (by omega) (Nat.zero_lt_of_lt hz.2.1)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hstock)
    change C * S.charge x = k + 1 at hk
    have hrepair (p : Player) (y : State) (hy : S.Repair E p x y) :
        (S.actual y).value ≤ H.value + (E + C * S.charge y) • up := by
      rw [add_nsmul, ← add_assoc]
      exact (ih y (law.smaller p x y hy.1).1).trans (add_le_add_left hy.2.2.2 _)
    have hgap (p : Player) (y : State) (hy : S.Repair E p x y) :
        C * S.charge y + C ≤ k+1 := by
      rw [← Nat.mul_succ, ← hk]
      exact Nat.mul_le_mul_left C hy.2.1
    have hzopt : (S.actual z).value ∈ (S.actual x).right :=
      (law.actual_options .right x _).mpr ⟨z, hz.1, rfl⟩
    change (S.actual x).value ≤ H.value + (C * S.charge x) • up
    rw [← upCopiesCut_value, ← Cut.value_add]
    apply gameFromOptions_le_of_domination
    · intro g hg
      obtain ⟨y, hy, rfl⟩ := (law.actual_options .left x g).mp hg
      rcases hx.actual_match .left y hy with hm | hr
      · refine ⟨(S.reference y).value + (C * S.charge x) • up, ?_, ?_⟩
        · change _ ∈ (H.add (upCopiesCut (C * S.charge x))).options .left
          rw [Cut.options_add, upCopiesCut_value]
          exact List.mem_append_left _ (List.mem_map_of_mem hm)
        · exact (ih y (law.smaller .left x y hy).1).trans <| add_le_add_right
            (nsmul_up_strictMono.monotone (Nat.mul_le_mul_left C (law.smaller .left x y hy).2)) _
      · refine ⟨H.value + k • up, ?_, ?_⟩
        · change _ ∈ (H.add (upCopiesCut (C * S.charge x))).options .left
          rw [hk, Cut.options_add]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_singleton_self _))
        · exact (hrepair .left y hr).trans <| add_le_add_right
            (nsmul_up_strictMono.monotone (by have := hgap .left y hr; omega)) _
    · intro g hg
      change g ∈ (H.add (upCopiesCut (C * S.charge x))).options .right at hg
      rw [Cut.options_add, upCopiesCut_value, List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
        rcases hx.reference_match .right r hr with ⟨y, hy, he⟩ | hnear
        · refine ⟨(S.actual y).value, (law.actual_options .right x _).mpr ⟨y, hy, rfl⟩, ?_⟩
          rw [← he]
          exact (ih y (law.smaller .right x y hy).1).trans <| add_le_add_right
            (nsmul_up_strictMono.monotone (Nat.mul_le_mul_left C (law.smaller .right x y hy).2)) _
        · refine ⟨(S.actual z).value, hzopt, (hrepair .right z hz).trans ?_⟩
          have hCoeff : E + C * S.charge z + E ≤ C * S.charge x := by
            have := hgap .right z hz
            omega
          calc
            H.value + (E + C * S.charge z) • up ≤
                (H.value + (C * S.charge x) • up) - E • up := by
              apply le_sub_iff_add_le.mpr
              rw [add_assoc, ← add_nsmul]
              exact add_le_add_right (nsmul_up_strictMono.monotone hCoeff) _
            _ = H.value - E • up + (C * S.charge x) • up := by abel
            _ ≤ r + (C * S.charge x) • up := add_le_add_left hnear.1 _
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
        obtain rfl : r = k • up + star := by simpa [hk, upCopiesCut] using hr
        refine ⟨(S.actual z).value, hzopt, (hrepair .right z hz).trans ?_⟩
        have hCoeff : E + C * S.charge z + 2 ≤ k := by
          have := hgap .right z hz
          omega
        have h₁ := add_le_add_right (nsmul_up_strictMono.monotone hCoeff) H.value
        have h₂ := add_le_add_left h₁ star
        have h₃ : H.value + (E + C * S.charge z) • up ≤
            H.value + (E + C * S.charge z + 2) • up + star := by
          rw [show E + C * S.charge z + 2 = (E + C * S.charge z) + 2 by rfl,
            add_nsmul up (E + C * S.charge z) 2, ← add_assoc, add_assoc _ (2 • up) star]
          exact le_add_of_nonneg_right two_up_add_star_pos.le
        exact h₃.trans (by simpa only [add_assoc] using h₂)

private def reverseCut (Q : Cut) : Cut := ⟨Q.right.map (- ·), Q.left.map (- ·)⟩

private theorem reverseCut_value (Q : Cut) : (reverseCut Q).value = -Q.value :=
  (neg_gameFromOptions Q.left Q.right).symm

private theorem reverseCut_mem (Q : Cut) (p : Player) (g : Game.{0}) :
    g ∈ (reverseCut Q).options p ↔ -g ∈ Q.options (-p) := by
  cases p <;> change g ∈ List.map (- ·) _ ↔ -g ∈ _ <;>
    simp [List.mem_map]

private def reverse : StabilityData State :=
  { S with
    actual := fun x => reverseCut (S.actual x)
    reference := fun x => reverseCut (S.reference x)
    move := fun p => S.move (-p) }

private theorem reverseLaws {E C : ℕ} (law : S.Laws E C) : (S.reverse).Laws E C := by
  have hrepair {p : Player} {x y : State} (h : S.Repair E (-p) x y) :
      S.reverse.Repair E p x y := by
    refine ⟨h.1, h.2.1, ?_⟩
    simpa only [reverse, reverseCut_value] using h.2.2.neg
  refine ⟨?_, fun p x y h => law.smaller (-p) x y h, ?_⟩
  · intro p x g
    change g ∈ (reverseCut (S.actual x)).options p ↔
      ∃ y, S.move (-p) x y ∧ g = (reverseCut (S.actual y)).value
    simp only [reverseCut_mem, law.actual_options, reverseCut_value, neg_eq_iff_eq_neg]
  · intro x
    rcases law.local_cases x with hh | ⟨a,b,hs⟩ | hh
    · exact Or.inl (by simpa only [reverse, reverseCut_value] using hh.neg)
    · exact Or.inr (Or.inl ⟨a,b,hs.1,hs.2.1,
        by simp only [reverse, reverseCut_value, hs.2.2.1, neg_add],
        by simp only [reverse, reverseCut_value, hs.2.2.2.1, neg_add], hs.2.2.2.2⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · intro p
        obtain ⟨y, hy⟩ := hh.repair (-p)
        exact ⟨y, hrepair hy⟩
      · intro p y hy
        rcases hh.actual_match (-p) y hy with hmatch | hr
        · left
          simpa only [reverse, reverseCut_mem, reverseCut_value, neg_neg] using hmatch
        · exact Or.inr (hrepair hr)
      · intro p g hg
        have hg' := (reverseCut_mem _ _ _).mp hg
        rcases hh.reference_match (-p) (-g) hg' with ⟨y, hy, he⟩ | hh
        · exact Or.inl ⟨y, hy, by simp only [reverse, reverseCut_value, he, neg_neg]⟩
        · exact Or.inr (by simpa only [reverse, reverseCut_value, neg_neg] using hh.neg)

/-- Local matching and repair give a two-sided uniform bound at every state. -/
theorem stability {E C : ℕ} (hEC : 2 * E ≤ C) (hC : E + 3 ≤ C)
    (law : S.Laws E C) (x : State) :
    Within (C * S.charge x) (S.reference x).value (S.actual x).value := by
  refine ⟨?_, S.upper hEC hC law x⟩
  have h := S.reverse.upper hEC hC (S.reverseLaws law) x
  simpa only [reverse, reverseCut_value, neg_add, neg_neg, sub_eq_add_neg, add_comm] using
    neg_le_neg_iff.mpr h

end StabilityData
end Xxoxxo.Robust
