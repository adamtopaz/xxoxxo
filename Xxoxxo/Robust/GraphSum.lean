/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.GraphEquiv

/-! # The value of disjoint occupied components -/

public section

namespace Xxoxxo.Robust

variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} {x : Position V} {A B : Finset V} {p : Stone} {s t : V}

/-- A move in a restriction is legal exactly when it is legal in the original and
both vertices belong to the chosen part. -/
theorem legal_restrict : Legal G (restrict x A) p s t ↔
    Legal G x p s t ∧ s ∈ A ∧ t ∈ A := by
  simp only [Legal, restrict, Finset.mem_inter]
  tauto

private theorem capture_restrict :
    capture (restrict x A) p s t = restrict (capture x p s t) (A.erase s) := by
  apply Position.ext
  · ext v
    simp only [capture, restrict, Finset.mem_inter, Finset.mem_erase]
    tauto
  · rfl

private theorem untouched_part (hs : s ∉ B) (ht : t ∉ B) :
    value G (restrict (capture x p s t) B) = value G (restrict x B) := by
  apply value_congr_occupied
  · ext v
    by_cases h : v = s
    · subst v
      simp [restrict, capture, hs]
    · simp [restrict, capture, h]
  · intro v hv
    have hB : v ∈ B := (Finset.mem_inter.mp hv).2
    have hne : v ≠ t := fun eq => ht (eq ▸ hB)
    exact Function.update_of_ne hne _ _
  · intros
    rfl

/-- A separation of the occupied graph into two parts. -/
structure Separation (G : SimpleGraph V) (x : Position V) (A B : Finset V) : Prop where
  /-- Every occupied vertex belongs to one of the two parts. -/
  cover : A ∪ B = x.occupied
  /-- The two parts do not share vertices. -/
  disjoint : Disjoint A B
  /-- No edge crosses between the two parts. -/
  no_edges : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

namespace Separation

theorem symm (h : Separation G x A B) : Separation G x B A :=
  ⟨(Finset.union_comm B A).trans h.cover, h.disjoint.symm,
    fun b hb a ha hedge => h.no_edges a ha b hb hedge.symm⟩

theorem mem_or_mem (h : Separation G x A B) {v : V} (hv : v ∈ x.occupied) : v ∈ A ∨ v ∈ B :=
  Finset.mem_union.mp (h.cover.symm ▸ hv)

theorem legal_stays (h : Separation G x A B) (hm : Legal G x p s t) (hs : s ∈ A) :
    t ∈ A := by
  rcases h.mem_or_mem hm.2.1 with ht | ht
  · exact ht
  · exact (h.no_edges s hs t ht hm.2.2.1).elim

theorem after_left (h : Separation G x A B) (hs : s ∈ A) :
    Separation G (capture x p s t) (A.erase s) B := by
  have hsB : s ∉ B := fun hb => Finset.disjoint_left.mp h.disjoint hs hb
  refine ⟨?_, h.disjoint.mono_left (Finset.erase_subset s A), ?_⟩
  · ext v
    rw [show (capture x p s t).occupied = x.occupied.erase s by rfl, ← h.cover]
    by_cases he : v = s
    · subst v
      simp [hsB]
    · simp [he]
  · intro a ha b hb
    exact h.no_edges a (Finset.mem_of_mem_erase ha) b hb

end Separation

private theorem value_separation (G : SimpleGraph V) (x : Position V) :
    ∀ A B, Separation G x A B →
      value G x = value G (restrict x A) + value G (restrict x B) := by
  induction x using (measure fun w : Position V => w.occupied.card).wf.induction with
  | h x ih =>
    intro A B sep
    have in_part (S T : Finset V) (hsep : Separation G x S T) (p : Stone) (s t : V)
        (hs : s ∈ S) (ht : t ∈ S) (hm : Legal G x p s t) :
        value G (capture x p s t) =
          value G (capture (restrict x S) p s t) + value G (restrict x T) := by
      rw [ih _ (capture_card_lt hm) (S.erase s) T (hsep.after_left hs)]
      rw [← capture_restrict]
      rw [untouched_part
        (fun hsT => Finset.disjoint_left.mp hsep.disjoint hs hsT)
        (fun htT => Finset.disjoint_left.mp hsep.disjoint ht htT)]
    have hOptions (p : Stone) (g : Game.{0}) :
        g ∈ options G x p ↔
          g ∈ (options G (restrict x A) p).map (· + value G (restrict x B)) ++
            (options G (restrict x B) p).map (value G (restrict x A) + ·) := by
      simp only [List.mem_append, List.mem_map, mem_options]
      constructor
      · rintro ⟨s, t, hm, rfl⟩
        rcases sep.mem_or_mem hm.1 with hs | hs
        · have ht := sep.legal_stays hm hs
          exact Or.inl ⟨_, ⟨s, t, legal_restrict.mpr ⟨hm, hs, ht⟩, rfl⟩,
            (in_part A B sep p s t hs ht hm).symm⟩
        · have ht := sep.symm.legal_stays hm hs
          refine Or.inr ⟨_, ⟨s, t, legal_restrict.mpr ⟨hm, hs, ht⟩, rfl⟩, ?_⟩
          rw [in_part B A sep.symm p s t hs ht hm, add_comm]
      · rintro (⟨_, ⟨s, t, hm, rfl⟩, rfl⟩ | ⟨_, ⟨s, t, hm, rfl⟩, rfl⟩)
        · obtain ⟨hm, hs, ht⟩ := legal_restrict.mp hm
          exact ⟨s, t, hm, (in_part A B sep p s t hs ht hm).symm⟩
        · obtain ⟨hm, hs, ht⟩ := legal_restrict.mp hm
          refine ⟨s, t, hm, ?_⟩
          rw [in_part B A sep.symm p s t hs ht hm, add_comm]
    rw [value_eq_gameFromOptions G x, value_eq_gameFromOptions G (restrict x A),
      value_eq_gameFromOptions G (restrict x B), gameFromOptions_add]
    simp only [← value_eq_gameFromOptions]
    rw [value_eq_gameFromOptions G x]
    exact gameFromOptions_eq_of_mem_iff (hOptions .x) (hOptions .o)

/-- The value on disconnected parts is their disjunctive sum. -/
theorem value_eq_add_restrict (G : SimpleGraph V) (x : Position V) (A B : Finset V)
    (hcover : A ∪ B = x.occupied) (hdisj : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    value G x = value G (restrict x A) + value G (restrict x B) :=
  value_separation G x A B ⟨hcover, hdisj, hsep⟩

end Xxoxxo.Robust

end
