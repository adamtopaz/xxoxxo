/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Graph
public import Xxoxxo.Robust.Birthday
public import Xxoxxo.Robust.Stability
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! # Uniform comparison for finite graph positions -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

variable {V : Type} [DecidableEq V]

/-- A graph position with no captures has value zero. -/
theorem value_eq_zero_of_no_capture {G : SimpleGraph V} {a : Position V}
    (h : ∀ p s t, ¬ Legal G a p s t) : value G a = 0 := by
  rw [value_eq_gameFromOptions, zero_eq_gameFromOptions]
  apply gameFromOptions_eq_of_mem_iff
  all_goals
    intro g
    simp only [mem_options, List.not_mem_nil, iff_false]
    rintro ⟨s,t,hm,_⟩
    exact h _ s t hm

/-- Each capture removes a stone, so the occupied count bounds the birthday. -/
theorem birthday_form_le_card (G : SimpleGraph V) (a : Position V) :
    (form G a).birthday ≤ (a.occupied.card : NatOrdinal.{0}) := by
  induction a using (measure fun a : Position V => a.occupied.card).wf.induction with
  | h a ih =>
    apply IGame.birthday_le_iff.mpr
    intro p y hy
    obtain ⟨s,t,hm,rfl⟩ := mem_form_moves.mp hy
    exact (ih _ (capture_card_lt hm)).trans_lt (by exact_mod_cast capture_card_lt hm)

private theorem stock_bounds (g : IGame.{0}) (n : ℕ) (h : g.birthday ≤ (n : NatOrdinal.{0}))
    (hg : IGame.Dicotic g) : -((n + 2) • up) ≤ Game.mk g := by
  have himp (p : Player) (z : IGame.{0}) (hz : z ∈ IGame.up.moves p) :
      ∃ η : Nimber.{0}, Game.mk z = Game.mk (IGame.nim η) := by
    cases p
    · simp only [IGame.moves_left_up, Set.mem_singleton_iff] at hz
      exact ⟨0, by simp [hz]⟩
    · simp only [IGame.moves_right_up, Set.mem_singleton_iff] at hz
      exact ⟨1, by simp [hz]⟩
  have hstock := (dicot_nimber_stock_pos IGame.up g IGame.up_pos himp hg n h 0).le
  simp only [IGame.nim_zero, Game.mk_zero, add_zero] at hstock
  rw [neg_le_iff_add_nonneg]
  simpa only [up, add_comm] using hstock

/-- A dicot with birthday at most b is bounded by b+2 copies of up in either direction. -/
theorem dicot_birthday_up_bound (g : IGame.{0}) (b : ℕ) (h : g.birthday ≤ (b : NatOrdinal.{0}))
    (hg : IGame.Dicotic g) :
    Within (b+2) 0 (Game.mk g) := by
  constructor
  · simpa only [zero_sub] using stock_bounds g b h hg
  · simp only [zero_add]
    let _ : IGame.Dicotic g := hg
    have h' := stock_bounds (-g) b (by simpa only [IGame.birthday_neg] using h)
      (IGame.Dicotic.neg g)
    simpa only [Game.mk_neg, neg_le_neg_iff] using h'

/-- A graph position with n occupied vertices is bounded in both directions by 3n ups. -/
theorem graph_value_bound (G : SimpleGraph V) (a : Position V) :
    Within (3 * a.occupied.card) 0 (value G a) := by
  by_cases h : a.occupied.card = 0
  · have hh := value_eq_zero_of_no_capture (G := G) (a := a) (fun p s t hm =>
      (Finset.card_pos.mpr ⟨s,hm.1⟩).ne' h)
    simp [h, hh, Within]
  have hb := dicot_birthday_up_bound (form G a) a.occupied.card
    (birthday_form_le_card G a) (dicotic_form G a)
  exact hb.mono (by omega)

end Xxoxxo.Robust
end
