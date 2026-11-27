/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphBound
public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! # The order-unit seminorm measured in ups

A rational witness compares a positive integer multiple of a game with a
symmetric stock of ups. The infimum is taken in the extended nonnegative
reals, so it is infinite when there are no rational witnesses.
-/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

open scoped ENNReal

/-- The rational order-unit bounds for a game, viewed in the extended nonnegative reals. -/
def upBounds (g : Game.{0}) : Set ℝ≥0∞ :=
  {q | ∃ m n : ℕ, 0 < n ∧ Within m 0 (n • g) ∧ q = (m : ℝ≥0∞) / n}

/-- The infimum of all bounds obtained by comparing with stocks of up. -/
def upSeminorm (g : Game.{0}) : ℝ≥0∞ := sInf (upBounds g)

theorem upSeminorm_le_ratio {g : Game.{0}} {m n : ℕ} (hn : 0 < n)
    (h : Within m 0 (n • g)) : upSeminorm g ≤ (m : ℝ≥0∞) / n :=
  sInf_le ⟨m,n,hn,h,rfl⟩

/-- An integer order bound gives the same bound on the seminorm. -/
theorem upSeminorm_le_of_within {g : Game.{0}} {m : ℕ} (h : Within m 0 g) :
    upSeminorm g ≤ m := by
  simpa only [Nat.cast_one, div_one] using
    upSeminorm_le_ratio (n := 1) (by decide) (by simpa only [one_nsmul] using h)

@[simp] theorem upSeminorm_zero : upSeminorm 0 = 0 := by
  apply le_antisymm
  · simpa only [Nat.cast_zero] using upSeminorm_le_of_within (Within.refl 0)
  · exact zero_le

/-- Translating an order bound into a bound on the seminorm of an error. -/
theorem Within.upSeminorm_sub_le {k : ℕ} {g h : Game.{0}} (hh : Within k g h) :
    upSeminorm (h - g) ≤ k := by
  apply upSeminorm_le_of_within
  unfold Within
  constructor
  · rw [zero_sub, le_sub_iff_add_le]
    simpa only [sub_eq_add_neg, add_comm] using hh.1
  · rw [zero_add, sub_le_iff_le_add]
    simpa only [add_comm] using hh.2

/-- Finite seminorm is exactly the existence of a rational order bound. -/
theorem upSeminorm_lt_top_iff {g : Game.{0}} :
    upSeminorm g < ∞ ↔ ∃ m n : ℕ, 0 < n ∧ Within m 0 (n • g) := by
  constructor
  · intro hh
    by_contra h
    have he : upBounds g = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨m,n,hn,hb,_⟩
      exact h ⟨m,n,hn,hb⟩
    simp [upSeminorm, he] at hh
  · rintro ⟨m,n,hn,hb⟩
    have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    exact (upSeminorm_le_ratio hn hb).trans_lt (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hne)

@[simp] theorem upSeminorm_neg (g : Game.{0}) : upSeminorm (-g) = upSeminorm g := by
  have h {g : Game.{0}} {m n : ℕ} (hh : Within m 0 (n • g)) : Within m 0 (n • -g) := by
    simpa only [neg_zero, neg_nsmul] using hh.neg
  have he : upBounds (-g) = upBounds g := by
    ext q
    constructor
    · rintro ⟨m,n,hn,hb,rfl⟩
      exact ⟨m,n,hn,by simpa only [neg_neg] using h hb,rfl⟩
    · rintro ⟨m,n,hn,hb,rfl⟩
      exact ⟨m,n,hn,h hb,rfl⟩
  simp only [upSeminorm, he]

theorem Within.nsmul {k : ℕ} {g h : Game.{0}} (hh : Within k g h) (n : ℕ) :
    Within (n*k) (n • g) (n • h) := by
  induction n with
  | zero => simpa only [Nat.zero_mul, zero_nsmul] using Within.refl 0
  | succ n ih =>
    simpa only [Nat.succ_mul, succ_nsmul] using ih.add hh

private theorem combined_order_bound {g h : Game.{0}} {m n u v : ℕ}
    (hg : Within m 0 (n • g)) (hh : Within u 0 (v • h)) :
    Within (m*v+u*n) 0 ((n*v) • (g+h)) := by
  have hcombined := (hg.nsmul v).add (hh.nsmul n)
  rw [← mul_nsmul g n v, ← mul_nsmul h v n, nsmul_zero, nsmul_zero, zero_add, Nat.mul_comm v n,
    Nat.mul_comm v m, Nat.mul_comm n u] at hcombined
  simpa only [nsmul_add] using hcombined

private theorem ratio_add (m n u v : ℕ) (hn : 0 < n) (hv : 0 < v) :
    ((m*v+u*n : ℕ) : ℝ≥0∞) / (n*v : ℕ) = (m : ℝ≥0∞)/n + (u : ℝ≥0∞)/v := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hv' : (v : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hv' (ENNReal.natCast_ne_top _),
    mul_comm (n : ℝ≥0∞) (v : ℝ≥0∞),
    ENNReal.mul_div_mul_right _ _ hn' (ENNReal.natCast_ne_top _)]

/-- The triangle inequality follows by putting rational witnesses over a common denominator. -/
theorem upSeminorm_add_le (g h : Game.{0}) :
    upSeminorm (g+h) ≤ upSeminorm g + upSeminorm h := by
  unfold upSeminorm
  rw [ENNReal.sInf_add]
  apply le_iInf₂
  rintro _ ⟨m,n,hn,hg,rfl⟩
  rw [ENNReal.add_sInf]
  apply le_iInf₂
  rintro _ ⟨u,v,hv,hh,rfl⟩
  rw [← ratio_add m n u v hn hv]
  exact upSeminorm_le_ratio (Nat.mul_pos hn hv) (combined_order_bound hg hh)

/-- The seminorm is homogeneous under multiplication by a natural number. -/
theorem upSeminorm_nsmul (g : Game.{0}) (k : ℕ) :
    upSeminorm (k • g) = (k : ℝ≥0∞) * upSeminorm g := by
  apply le_antisymm
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (upSeminorm_add_le _ _).trans (add_le_add ih le_rfl)
  · by_cases hk : k = 0
    · simp [hk]
    change (k : ℝ≥0∞) * upSeminorm g ≤ sInf _
    apply le_sInf
    rintro _ ⟨m,n,hn,hg,rfl⟩
    have hb : Within m 0 ((n*k) • g) := by simpa only [mul_nsmul, Nat.mul_comm n k] using hg
    refine (mul_le_mul_right (upSeminorm_le_ratio (Nat.mul_pos hn (Nat.pos_of_ne_zero hk)) hb) _)
      |>.trans_eq ?_
    have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
    rw [Nat.cast_mul, ← mul_div_assoc, mul_comm (k : ℝ≥0∞) (m : ℝ≥0∞),
      ENNReal.mul_div_mul_right _ _ hk' (ENNReal.natCast_ne_top _)]

/-- The seminorm is normalized by the order unit. -/
@[simp] theorem upSeminorm_up : upSeminorm up = 1 := by
  apply le_antisymm
  · have h : Within 1 0 up := by
      simp only [Within, zero_sub, zero_add, one_nsmul]
      exact ⟨(neg_nonpos.mpr up_pos.le).trans up_pos.le, le_rfl⟩
    simpa only [Nat.cast_one] using upSeminorm_le_of_within h
  · apply le_sInf
    rintro _ ⟨m,n,hn,h,rfl⟩
    have hstock : n • up ≤ m • up := by simpa only [zero_add] using h.2
    have hm := nsmul_up_strictMono.le_iff_le.mp hstock
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn') (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hm

/-- Every torsion game has seminorm zero. -/
theorem upSeminorm_eq_zero_of_torsion {g : Game.{0}} {n : ℕ} (hn : 0 < n) (h : n • g = 0) :
    upSeminorm g = 0 := by
  apply le_antisymm _ zero_le
  have hb : Within 0 0 (n • g) := h.symm ▸ Within.refl 0
  simpa only [Nat.cast_zero, ENNReal.zero_div] using upSeminorm_le_ratio hn hb

@[simp] theorem upSeminorm_star : upSeminorm star = 0 :=
  upSeminorm_eq_zero_of_torsion (by decide : 0 < (2 : ℕ)) (by rw [two_nsmul, star_add_star])

private theorem dicot_lt_one (g : IGame.{0}) : IGame.Dicotic g → g < 1 := by
  induction g using IGame.moveRecOn with
  | ind g ih =>
    intro hd
    let _ : IGame.Dicotic g := hd
    by_cases hg : g = 0
    · simpa only [hg] using IGame.zero_lt_one
    rw [lt_iff_le_not_ge]
    constructor
    · apply IGame.le_iff_forall_lf.mpr
      exact ⟨fun l hl => (ih _ l hl (IGame.Dicotic.of_mem_moves hl)).not_ge,
        by simp⟩
    · intro h
      obtain ⟨r, hr⟩ := (IGame.Dicotic.ne_zero_iff'.mp hg) .right
      exact (IGame.le_iff_forall_lf.mp h).2 r hr (ih _ r hr (IGame.Dicotic.of_mem_moves hr)).le

/-- One has no rational bound by ups, so its extended seminorm is infinite. -/
@[simp] theorem upSeminorm_one : upSeminorm 1 = ∞ := by
  by_contra hn
  obtain ⟨m,n,hn',hb⟩ := upSeminorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hn)
  have hsmall : m • up < (1 : Game.{0}) := by
    rw [up, ← Game.mk_nsmul, ← Game.mk_one, Game.mk_lt_mk]
    exact dicot_lt_one _ inferInstance
  have hlarge : (1 : Game.{0}) ≤ n • (1 : Game.{0}) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    have hpos : (0 : Game.{0}) ≤ 1 := (Game.mk_lt_mk.mpr IGame.zero_lt_one).le
    rw [succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos k)
  have hh : n • (1 : Game.{0}) ≤ m • up := by simpa only [zero_add] using hb.2
  exact hsmall.not_ge (hlarge.trans hh)

/-- A short dicot always has a finite up-seminorm. -/
theorem upSeminorm_short_dicot_lt_top (g : IGame.{0}) [IGame.Short g] [IGame.Dicotic g] :
    upSeminorm (Game.mk g) < ∞ := by
  obtain ⟨b,hb⟩ := NatOrdinal.lt_omega0.mp (IGame.Short.birthday_lt_omega0 g)
  exact upSeminorm_lt_top_iff.mpr ⟨b+2,1,by decide,by
    simpa only [one_nsmul] using dicot_birthday_up_bound g b hb.le inferInstance⟩

/-- An occupied graph position has seminorm at most three times its occupied count. -/
theorem graph_upSeminorm_le {V : Type} [DecidableEq V] (G : SimpleGraph V) (a : Position V) :
    upSeminorm (value G a) ≤ (3*a.occupied.card : ℕ) :=
  upSeminorm_le_of_within (graph_value_bound G a)

end Xxoxxo.Robust
end
