/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Graph

/-! # Relabeling occupied Clobber positions -/

public section

namespace Xxoxxo.Robust

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- An isomorphism of the occupied colored subgraphs. -/
structure PositionIso (G : SimpleGraph V) (H : SimpleGraph W)
    (x : Position V) (y : Position W) where
  /-- The bijection of occupied vertices. -/
  vertices : ↥x.occupied ≃ ↥y.occupied
  /-- The stone on each occupied vertex is unchanged. -/
  color : ∀ a : ↥x.occupied, x.color a = y.color (vertices a)
  /-- The original and relabeled adjacent pairs coincide. -/
  edge : ∀ a b : ↥x.occupied, G.Adj a b ↔ H.Adj (vertices a) (vertices b)

namespace PositionIso

variable {G : SimpleGraph V} {H : SimpleGraph W} {x : Position V} {y : Position W}
variable (e : PositionIso G H x y)

omit [DecidableEq V] [DecidableEq W] in
/-- A legal capture has a legal image under relabeling, and conversely. -/
theorem legal (p : Stone) (s t : ↥x.occupied) :
    Legal G x p s t ↔ Legal H y p (e.vertices s) (e.vertices t) := by
  unfold Legal
  simp only [s.property, t.property, (e.vertices s).property, (e.vertices t).property,
    true_and, e.color, e.edge]

private def eraseEquiv (x : Position V) (s : ↥x.occupied) :
    ↥(x.occupied.erase s) ≃ {a : ↥x.occupied // a ≠ s} where
  toFun a :=
    let h := Finset.mem_erase.mp a.property
    ⟨⟨a, h.2⟩, fun eq => h.1 (congrArg Subtype.val eq)⟩
  invFun a :=
    ⟨a.val, Finset.mem_erase.mpr ⟨fun eq => a.property (Subtype.ext eq), a.val.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The same map restricts to an isomorphism after the corresponding captures. -/
def afterCapture (p : Stone) (s t : ↥x.occupied) :
    PositionIso G H (capture x p s t) (capture y p (e.vertices s) (e.vertices t)) := by
  let ex := eraseEquiv x s
  let ey := eraseEquiv y (e.vertices s)
  let f := ex.trans ((e.vertices.subtypeEquiv (fun _ => by simp)).trans ey.symm)
  refine ⟨f, ?_, ?_⟩
  · intro a
    let a₀ : ↥x.occupied := (ex a).val
    change Function.update x.color t p a₀ =
      Function.update y.color (e.vertices t) p (e.vertices a₀)
    by_cases ht : a₀ = t
    · simp [ht]
    · have ht₁ : (a₀ : V) ≠ t := fun h => ht (Subtype.ext h)
      have ht₂ : ((e.vertices a₀ : ↥y.occupied) : W) ≠ e.vertices t :=
        fun h => ht (e.vertices.injective (Subtype.ext h))
      rw [Function.update_of_ne ht₁, Function.update_of_ne ht₂, e.color]
  · intro a b
    exact e.edge (ex a).val (ex b).val

end PositionIso

private theorem value_iso (G : SimpleGraph V) (H : SimpleGraph W) (x : Position V) :
    ∀ y : Position W, PositionIso G H x y → value G x = value H y := by
  induction x using (measure fun w : Position V => w.occupied.card).wf.induction with
  | h x ih =>
    intro y hIso
    rw [value_eq_gameFromOptions, value_eq_gameFromOptions]
    have h (p : Stone) (g : Game.{0}) : g ∈ options G x p ↔ g ∈ options H y p := by
      rw [mem_options, mem_options]
      constructor
      · rintro ⟨s,t, hm, rfl⟩
        let s₀ : ↥x.occupied := ⟨s, hm.1⟩
        let t₀ : ↥x.occupied := ⟨t, hm.2.1⟩
        let hNext := hIso.afterCapture p s₀ t₀
        exact ⟨hIso.vertices s₀, hIso.vertices t₀, (hIso.legal p s₀ t₀).mp hm,
          ih _ (capture_card_lt hm) _ hNext⟩
      · rintro ⟨s,t, hm, rfl⟩
        let s₀ : ↥y.occupied := ⟨s, hm.1⟩
        let t₀ : ↥y.occupied := ⟨t, hm.2.1⟩
        let s₁ := hIso.vertices.symm s₀
        let t₁ := hIso.vertices.symm t₀
        have hs : hIso.vertices s₁ = s₀ := hIso.vertices.apply_symm_apply s₀
        have ht : hIso.vertices t₁ = t₀ := hIso.vertices.apply_symm_apply t₀
        have hm' : Legal G x p s₁ t₁ := (hIso.legal p s₁ t₁).mpr (by simpa only [hs, ht])
        let hNext := hIso.afterCapture p s₁ t₁
        have hval := ih _ (capture_card_lt hm') _ hNext
        exact ⟨s₁, t₁, hm', by simpa only [hs, ht] using hval.symm⟩
    exact gameFromOptions_eq_of_mem_iff (h .x) (h .o)

/-- Only the induced graph and colors of the occupied vertices affect the value. -/
theorem value_congr {G : SimpleGraph V} {H : SimpleGraph W} {x : Position V} {y : Position W}
    (e : ↥x.occupied ≃ ↥y.occupied)
    (hcolor : ∀ a : ↥x.occupied, x.color a = y.color (e a))
    (hedge : ∀ a b : ↥x.occupied, G.Adj a b ↔ H.Adj (e a) (e b)) :
    value G x = value H y :=
  value_iso G H x y ⟨e, hcolor, hedge⟩

/-- Colors and edges outside the occupied set do not affect the value. -/
theorem value_congr_occupied {G H : SimpleGraph V} {x y : Position V}
    (hset : x.occupied = y.occupied)
    (hcolor : ∀ i ∈ x.occupied, x.color i = y.color i)
    (hedge : ∀ i ∈ x.occupied, ∀ j ∈ x.occupied, G.Adj i j ↔ H.Adj i j) :
    value G x = value H y := by
  let e : ↥x.occupied ≃ ↥y.occupied :=
    { toFun := fun v => ⟨v, hset ▸ v.property⟩
      invFun := fun v => ⟨v, hset.symm ▸ v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact value_congr e (fun i => hcolor i i.property) (fun i j => hedge i i.property j j.property)

end Xxoxxo.Robust

end
