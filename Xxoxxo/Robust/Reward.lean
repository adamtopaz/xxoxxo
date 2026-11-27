/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Game.Short
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Abel

/-! # Game-valued rewards on captures

Each move chooses a bonus from a menu. The moving player's sign is applied once.
The bonus then plays as an ordinary disjunctive summand. The recursion is on
well-founded game forms and permits an arbitrary small index type for the menu.
-/

public noncomputable section

namespace Xxoxxo.Robust.Reward

universe u

variable {ι : Type u} (B : ι → IGame.{u})

/-- The same choice of bonus has opposite signs for the two players. -/
@[expose] def signed (p : Player) (b : IGame.{u}) : IGame.{u} := p.cases b (-b)

private def moveSet (x : IGame.{u})
    (ih : ∀ p, (y : IGame.{u}) → y ∈ x.moves p → IGame.{u}) (p : Player) : Set IGame.{u} :=
  Set.range fun z : ↥(x.moves p) × ι ↦ ih p z.1 z.1.property + signed p (B z.2)

private instance (x : IGame.{u}) (ih) (p : Player) : Small.{u} (moveSet B x ih p) :=
  inferInstanceAs (Small.{u} (Set.range _))

open scoped IGame in
/-- Heat a well-founded presentation by paying one of the listed rewards on each move. -/
def form (x : IGame.{u}) : IGame.{u} :=
  x.moveRecOn fun g ih ↦ !{moveSet B g ih}

open scoped IGame in
theorem mem_form_moves {p : Player} {x z : IGame.{u}} :
    z ∈ (form B x).moves p ↔
      ∃ y ∈ x.moves p, ∃ i, z = form B y + signed p (B i) := by
  unfold form
  rw [IGame.moveRecOn_eq, IGame.moves_ofSets]
  constructor
  · rintro ⟨⟨⟨y, hy⟩, i⟩, rfl⟩
    exact ⟨y, hy, i, rfl⟩
  · rintro ⟨y, hy, i, rfl⟩
    exact ⟨⟨⟨y, hy⟩, i⟩, rfl⟩

@[simp] theorem form_zero : form B 0 = 0 := by
  apply IGame.ext
  intro p
  ext z
  simp [mem_form_moves]

theorem form_add (x y : IGame.{u}) : form B (x + y) = form B x + form B y := by
  induction x using IGame.moveRecOn generalizing y with
  | ind x ih =>
    induction y using IGame.moveRecOn with
    | ind y jh =>
      apply IGame.ext
      intro p
      ext z
      rw [mem_form_moves, IGame.moves_add, IGame.moves_add]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, i, rfl⟩
        · exact Or.inl ⟨_, (mem_form_moves B).mpr ⟨a, ha, i, rfl⟩, by
            dsimp only; rw [ih p a ha]; ac_rfl⟩
        · exact Or.inr ⟨_, (mem_form_moves B).mpr ⟨b, hb, i, rfl⟩, by
            dsimp only; rw [jh p b hb]; ac_rfl⟩
      · rintro (⟨_, ha₁, rfl⟩ | ⟨_, hb₁, rfl⟩)
        · obtain ⟨a, ha, i, rfl⟩ := (mem_form_moves B).mp ha₁
          exact ⟨a + y, Or.inl ⟨a, ha, rfl⟩, i, by dsimp only; rw [ih p a ha]; ac_rfl⟩
        · obtain ⟨b, hb, i, rfl⟩ := (mem_form_moves B).mp hb₁
          exact ⟨x + b, Or.inr ⟨b, hb, rfl⟩, i, by dsimp only; rw [jh p b hb]; ac_rfl⟩

private theorem signed_neg (p : Player) (b : IGame.{u}) : signed (-p) b = -signed p b := by
  cases p <;> simp [signed]

theorem form_neg (x : IGame.{u}) : form B (-x) = -form B x := by
  induction x using IGame.moveRecOn with
  | ind x ih =>
    apply IGame.ext
    intro p
    ext z
    rw [mem_form_moves, IGame.moves_neg, IGame.moves_neg]
    change (∃ y, -y ∈ x.moves (-p) ∧ ∃ i, z = form B y + signed p (B i)) ↔ _
    rw [Set.mem_neg, mem_form_moves]
    constructor
    · rintro ⟨y, hy, i, rfl⟩
      have e := ih (-p) (-y) hy
      rw [neg_neg] at e
      exact ⟨-y, hy, i, by rw [e, signed_neg]; simp [add_comm]⟩
    · rintro ⟨y, hy, i, hz⟩
      refine ⟨-y, by simpa using hy, i, ?_⟩
      rw [← neg_neg z, hz, ih (-p) y hy, signed_neg]
      simp [add_comm]

/-- Reply to a rewarded Right move with the same reward on a winning Left reply. -/
theorem form_nonneg (x : IGame.{u}) (hx : 0 ≤ x) : 0 ≤ form B x := by
  apply IGame.zero_le.mpr
  intro r hr
  obtain ⟨y, hy, i, rfl⟩ := (mem_form_moves B).mp hr
  obtain ⟨z, hz, hpos⟩ := IGame.zero_lf.mp (IGame.zero_le.mp hx y hy)
  apply IGame.zero_lf.mpr
  refine ⟨(form B z + B i) + -B i, IGame.add_right_mem_moves_add
    ((mem_form_moves B).mpr ⟨z, hz, i, rfl⟩) _, ?_⟩
  change (0 : Game) ≤ Game.mk ((form B z + B i) + -B i)
  simpa using (show (0 : Game) ≤ Game.mk (form B z) from form_nonneg z hpos)
termination_by x
decreasing_by exact (IGame.Subposition.of_mem_moves hz).trans (.of_mem_moves hy)

theorem monotone_form : Monotone (form B) := by
  intro x y h
  have ht := form_nonneg B (y + -x) (by
    change (0 : Game) ≤ Game.mk y + -Game.mk x
    exact sub_nonneg.mpr (Game.mk_le_mk.mpr h))
  rw [form_add, form_neg] at ht
  exact Game.mk_le_mk.mp (sub_nonneg.mp (show (0 : Game) ≤ Game.mk (form B y) - Game.mk (form B x)
    from ht))

/-- The rewarded rule on values, independent of every choice of game representative. -/
def hom : Game.{u} →+ Game.{u} where
  toFun g := Game.mk (form B g.out)
  map_zero' := by
    let h := Game.mk_out_equiv (0 : IGame)
    calc
      _ = Game.mk (form B 0) := Game.mk_eq ⟨monotone_form B h.1, monotone_form B h.2⟩
      _ = 0 := by simp
  map_add' := by
    intro g h
    have e : Game.mk (g + h).out = Game.mk (g.out + h.out) := by simp
    have he := Game.mk_eq_mk.mp e
    rw [← Game.mk_add, ← form_add]
    exact Game.mk_eq (And.intro (monotone_form B he.1) (monotone_form B he.2))

@[simp] theorem hom_mk (x : IGame.{u}) : hom B (Game.mk x) = Game.mk (form B x) := by
  have he := Game.mk_out_equiv x
  exact Game.mk_eq ⟨monotone_form B he.1, monotone_form B he.2⟩

theorem monotone_hom : Monotone (hom B) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact (hom_mk B x) ▸ (hom_mk B y) ▸ Game.mk_le_mk.mpr (monotone_form B h)

/-- A finite menu of short bonuses sends short forms to short forms. -/
theorem short_form [Finite ι] (hb : ∀ i, IGame.Short (B i)) (x : IGame.{u}) (hx : IGame.Short x) :
    IGame.Short (form B x) := by
  revert hx
  induction x using IGame.moveRecOn with
  | ind x ih =>
    intro hx
    apply IGame.Short.mk
    intro p
    constructor
    · have e : (form B x).moves p = Set.range
          (fun z : ↥(x.moves p) × ι ↦ form B z.1 + signed p (B z.2)) := by
        ext z
        rw [mem_form_moves]
        constructor
        · rintro ⟨y, hy, i, rfl⟩
          exact ⟨⟨⟨y, hy⟩, i⟩, rfl⟩
        · rintro ⟨⟨⟨y, hy⟩, i⟩, rfl⟩
          exact ⟨y, hy, i, rfl⟩
      rw [e]
      let : Finite ↥(x.moves p) := (@IGame.Short.finite_moves p x hx).to_subtype
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite ↥(x.moves p)
      exact Set.finite_range _
    · intro z hz
      obtain ⟨y, hy, i, rfl⟩ := (mem_form_moves B).mp hz
      let := ih p y hy (IGame.Short.of_mem_moves hy)
      let := hb i
      cases p <;> dsimp [signed] <;> infer_instance

private theorem nonpos_of_form_nonpos {i : ι} (hi : 0 ≤ B i) (x : IGame.{u})
    (hx : form B x ≤ 0) : x ≤ 0 := by
  by_contra h
  obtain ⟨y, hy, hpos⟩ := IGame.zero_lf.mp h
  have hm := (IGame.le_zero.mp hx) _ ((mem_form_moves B).mpr ⟨y, hy, i, rfl⟩)
  exact hm (show 0 ≤ Game.mk (form B y) + Game.mk (B i) from
    add_nonneg (show (0 : Game) ≤ _ from form_nonneg B y hpos) hi)

/-- A nonnegative menu entry permits a winning opening in the underlying board.
Together with monotonicity this reflects every comparison. -/
theorem hom_le_hom_iff {i : ι} (hi : 0 ≤ B i) (x y : Game.{u}) :
    hom B x ≤ hom B y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ monotone_hom B h⟩
  have hd : hom B (x - y) ≤ 0 := by rw [map_sub]; exact sub_nonpos.mpr h
  have he := hom_mk B (x - y).out
  rw [Game.out_eq] at he
  rw [he] at hd
  have hn := nonpos_of_form_nonpos B hi _ hd
  apply sub_nonpos.mp
  simpa only [Game.out_eq] using (show Game.mk (x - y).out ≤ 0 from hn)

/-- Heating embeds the ordered game group whenever a nonnegative bonus is available. -/
def orderEmbedding {i : ι} (hi : 0 ≤ B i) : Game.{u} ↪o Game.{u} :=
  OrderEmbedding.ofMapLEIff (hom B) (hom_le_hom_iff B hi)

theorem form_zero_bonus [Nonempty ι] (x : IGame.{u}) :
    form (fun _ : ι ↦ (0 : IGame.{u})) x = x := by
  induction x using IGame.moveRecOn with
  | ind x ih =>
    apply IGame.ext
    intro p
    ext z
    rw [mem_form_moves]
    have hz : signed p 0 = (0 : IGame.{u}) := by cases p <;> simp [signed]
    constructor
    · rintro ⟨y, hy, i, rfl⟩
      rwa [ih p y hy, hz, add_zero]
    · intro h
      exact ⟨z, h, Classical.choice ‹Nonempty ι›, by rw [ih p z h, hz, add_zero]⟩

end Xxoxxo.Robust.Reward
end
