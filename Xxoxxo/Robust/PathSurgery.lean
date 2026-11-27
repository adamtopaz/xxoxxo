/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.PathIntervals
public import Xxoxxo.Robust.Residual

/-! # A reference surgery affects one interval -/

@[expose] public noncomputable section

namespace Xxoxxo.Robust

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- The three intervals and the unaffected value in a reference surgery. -/
structure PathSurgery (H : SimpleGraph (Fin n)) (x : Position (Fin n))
    (p : Stone) (s t : Fin n) where
  /-- Left boundary of the affected component. -/
  lo : ℕ
  /-- Right boundary of the affected component. -/
  hi : ℕ
  /-- The source lies in the affected component. -/
  source : lo ≤ s.val ∧ s.val < hi
  /-- The component containing the source before the surgery. -/
  before : Position (Fin n)
  /-- The left fragment after the surgery. -/
  left : Position (Fin n)
  /-- The right fragment after the surgery. -/
  right : Position (Fin n)
  /-- The value of the unaffected components. -/
  other : Game.{0}
  /-- The component before the surgery is a path interval. -/
  before_interval : PathInterval H before.occupied lo hi
  /-- The left fragment is a path interval. -/
  left_interval : PathInterval H left.occupied lo s.val
  /-- The right fragment is a path interval. -/
  right_interval : PathInterval H right.occupied (s.val+1) hi
  /-- The component is a restriction of the original position. -/
  part_before : ∃ S, before = restrict x S
  /-- The left fragment is a restriction of the new position. -/
  part_left : ∃ S, left = restrict (referenceSurgery H x p s t) S
  /-- The right fragment is a restriction of the new position. -/
  part_right : ∃ S, right = restrict (referenceSurgery H x p s t) S
  /-- The component and the unaffected sum give the original value. -/
  value_before : value H x = value H before + other
  /-- The fragments and the unaffected sum give the new value. -/
  value_after : value H (referenceSurgery H x p s t) = (value H left + value H right) + other

private theorem untouched (x : Position (Fin n)) {A B : Finset (Fin n)}
    (h : Separation H x A B) (p : Stone) (s t : Fin n) (hs : s ∈ A) :
    value H (restrict (referenceSurgery H x p s t) B) = value H (restrict x B) := by
  classical
  have hsB : s ∉ B := fun hb => Finset.disjoint_left.mp h.disjoint hs hb
  have he : ∀ v ∈ B, (referenceSurgery H x p s t).color v = x.color v := by
    intro v hv
    by_cases ha : H.Adj s t
    · have hv' : v ≠ t := by
        intro he
        exact h.no_edges s hs t (he ▸ hv) ha
      simp [referenceSurgery, ha, Function.update_of_ne hv']
    · simp [referenceSurgery, ha]
  apply value_congr_occupied
  · ext v
    simp only [restrict, referenceSurgery, Finset.mem_inter, Finset.mem_erase]
    by_cases he : v = s
    · subst v
      simp [hsB]
    · simp [he]
  · intro v hv
    exact he v (Finset.mem_inter.mp hv).2
  · intros
    rfl

/-- Erasing a vertex of a reference path leaves its two intervals and leaves
all other components unchanged. -/
theorem path_surgery_intervals (hH : H ≤ pathGraph n) (x : Position (Fin n))
    (p : Stone) (s t : Fin n) (hs : s ∈ x.occupied) :
    Nonempty (PathSurgery H x p s t) := by
  classical
  obtain ⟨A,B,lo,hi,sep,hsA,hA⟩ := path_component hH x hs
  have hs := (hA.vertices s).mp hsA
  let y := referenceSurgery H x p s t
  have hy : y.occupied = x.occupied.erase s := rfl
  have hyA : Separation H y (A.erase s) B := by
    refine ⟨?_, sep.disjoint.mono_left (Finset.erase_subset _ _), ?_⟩
    · ext v
      rw [hy, ← sep.cover]
      by_cases he : v = s
      · subst v
        have hsB := fun hb => Finset.disjoint_left.mp sep.disjoint hsA hb
        simpa using hsB
      · simp [he]
    · intro u hu v hv
      exact sep.no_edges u (Finset.mem_of_mem_erase hu) v hv
  let Al := A.filter fun i => i.val < s.val
  let Ar := A.filter fun i => s.val < i.val
  have hl (i : Fin n) : i ∈ Al ↔ lo ≤ i.val ∧ i.val < s.val := by
    simp only [Al, Finset.mem_filter, hA.vertices i]
    omega
  have hr (i : Fin n) : i ∈ Ar ↔ s.val + 1 ≤ i.val ∧ i.val < hi := by
    simp only [Ar, Finset.mem_filter, hA.vertices i]
    omega
  have hAocc : A ⊆ x.occupied := fun i hi => sep.cover ▸ Finset.mem_union_left _ hi
  have hAl : Al ⊆ y.occupied := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, hAocc (Finset.mem_filter.mp hi).1⟩
    exact fun he => (Nat.lt_irrefl _ (he ▸ (hl i).mp hi |>.2))
  have hAr : Ar ⊆ y.occupied := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, hAocc (Finset.mem_filter.mp hi).1⟩
    exact fun he => (Nat.not_succ_le_self _ (he ▸ (hr i).mp hi |>.1))
  have hAl' : (restrict y Al).occupied = Al := Finset.inter_eq_right.mpr hAl
  have hAr' : (restrict y Ar).occupied = Ar := Finset.inter_eq_right.mpr hAr
  have hbefore : (restrict x A).occupied = A := Finset.inter_eq_right.mpr hAocc
  have hA' : (restrict y (A.erase s)).occupied = A.erase s :=
    Finset.inter_eq_right.mpr fun i h => hyA.cover ▸ Finset.mem_union_left _ h
  have hAlA : Al ⊆ A.erase s := fun i h =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hAl h)).1,(Finset.mem_filter.mp h).1⟩
  have hArA : Ar ⊆ A.erase s := fun i h =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hAr h)).1,(Finset.mem_filter.mp h).1⟩
  refine ⟨⟨lo,hi,hs,restrict x A,restrict y Al,restrict y Ar,value H (restrict x B),
    hbefore.symm ▸ hA, ?_,?_,⟨A,rfl⟩,⟨Al,rfl⟩,⟨Ar,rfl⟩,?_,?_⟩⟩
  · rw [hAl']
    refine ⟨s.isLt.le,hl,?_⟩
    exact fun i hi j hj h => hA.edges i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h
  · rw [hAr']
    refine ⟨hA.bound,hr,?_⟩
    exact fun i hi j hj h => hA.edges i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h
  · exact value_eq_add_restrict H x A B sep.cover sep.disjoint sep.no_edges
  · have hsplit := value_eq_add_restrict H y (A.erase s) B hyA.cover hyA.disjoint hyA.no_edges
    change value H y = value H (restrict y Al) + value H (restrict y Ar) + value H (restrict x B)
    rw [hsplit, untouched x sep p s t hsA]
    congr 1
    have he₁ : restrict (restrict y (A.erase s)) Al = restrict y Al := by
      apply Position.ext
      · change (restrict y (A.erase s)).occupied ∩ Al = (restrict y Al).occupied
        rw [hA', hAl', Finset.inter_eq_right.mpr hAlA]
      · rfl
    have he₂ : restrict (restrict y (A.erase s)) Ar = restrict y Ar := by
      apply Position.ext
      · change (restrict y (A.erase s)).occupied ∩ Ar = (restrict y Ar).occupied
        rw [hA', hAr', Finset.inter_eq_right.mpr hArA]
      · rfl
    rw [← he₁, ← he₂]
    apply value_eq_add_restrict H (restrict y (A.erase s)) Al Ar
    · ext i
      rw [hA', Finset.mem_union, hl i, hr i, Finset.mem_erase, hA.vertices i, ne_eq, Fin.ext_iff]
      omega
    · rw [Finset.disjoint_left]
      intro i hi hj
      have := (hl i).mp hi
      have := (hr i).mp hj
      omega
    · intro i hi j hj he
      have h₁ := ((hl i).mp hi).2
      have h₂ := ((hr j).mp hj).1
      have h₃ : i.val+1=j.val ∨ j.val+1=i.val := hH he
      omega

/-- A bound on a surgery's affected interval is also a bound on the whole reference position. -/
theorem PathSurgery.within {x : Position (Fin n)} {p : Stone} {s t : Fin n}
    (S : PathSurgery H x p s t) {E : ℕ}
    (h : Within E (value H S.before) (value H S.left + value H S.right)) :
    Within E (value H x) (value H (referenceSurgery H x p s t)) := by
  rw [S.value_before, S.value_after]
  simpa only [Nat.add_zero] using h.add (Within.refl S.other)

end Xxoxxo.Robust
end
