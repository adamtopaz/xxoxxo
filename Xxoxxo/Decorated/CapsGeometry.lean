/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Decorated.CappedWords
public import Xxoxxo.Decorated.Proposal
public import Xxoxxo.Board.Symmetry

/-! # The reachable types of the capped Clobber positions -/

@[expose] public section

namespace Xxoxxo.Decorated

open Affine

/-- In this background the white stone occupies precisely phase two. -/
theorem backgroundLetter_q (i : ℕ) : backgroundLetter q i = pattern i := by
  have h := Nat.mod_lt i (by decide : 0 < 3)
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold backgroundLetter pattern
  change (q[i % 3]?).getD .x = _
  rcases hi with hi | hi | hi <;> rw [hi] <;> decide

private theorem periodic_getElem? {s m i : ℕ} (hi : i < m) :
    (periodic s m)[i]? = some (pattern (s + i)) := by
  simp [periodic, hi, backgroundLetter_q]

private theorem periodic_reverse (s m : ℕ) :
    (periodic s m).reverse = periodic (5 - (s + m) % 3) m := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · rw [List.getElem?_reverse (by simpa using hi), periodic_length,
      periodic_getElem? (by omega), periodic_getElem? hi]
    have h : (s + (m - 1 - i)) % 3 = 2 ↔ (5 - (s + m) % 3 + i) % 3 = 2 := by omega
    simp only [pattern, h]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]

/-- A whole number of blocks starts at phase zero. -/
theorem periodic_repeatXXO (t : ℕ) : periodic 0 (3 * t) = repeatXXO t := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 3 * t
  · rw [periodic_getElem? hi, repeatXXO_getElem? hi, Nat.zero_add]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]

/-- The type of the reflected path, at the same total length. -/
def reflectEdges {L R : ℕ} (n : ℕ) (e : Edges q L R) : Edges q R L :=
  ⟨⟨(5 - (e.phase.val + (n - L - R)) % 3) % 3, Nat.mod_lt _ (by decide)⟩, e.right, e.left⟩

theorem decoratedPath_reverse {L R : ℕ} {n : ℕ} (e : Edges q L R) (hn : L + R ≤ n) :
    (decoratedPath n e).reverse = decoratedPath n (reflectEdges n e) := by
  rw [decoratedPath_eq_layout _ e hn, decoratedPath_eq_layout _ _ (by omega)]
  have hr : n - L - R = n - R - L := by omega
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
  change _ ++ ((periodic e.phase.val (n - L - R)).reverse ++ _) =
    _ ++ (periodic ((5 - (e.phase.val + (n - L - R)) % 3) % 3) (n - R - L) ++ _)
  rw [periodic_reverse, ← hr]
  congr 2
  unfold periodic
  congr 1
  funext i
  simp [backgroundLetter, Nat.mod_add_mod]

/-- The width-one description of a board from the original endpoint family. -/
def ordinaryEdges (e : Ends) : Edges q 1 1 :=
  ⟨e.phase, fun _ => e.left, fun _ => e.right⟩

theorem decoratedPath_ordinary (n : ℕ) (e : Ends) :
    decoratedPath n (ordinaryEdges e) = family n e := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [decoratedPath_getElem? _ hi, family_getElem? _ hi]
    simp [Edges.color, ordinaryEdges, Ends.color, backgroundLetter_q, Nat.lt_one_iff]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]

/-- The width-two left decoration used by the single-cap family. -/
def oneEdges (ph : Bool) (cap far : Stone) : Edges q 2 1 :=
  ⟨if ph then 2 else 0, fun _ => cap, fun _ => far⟩

theorem decoratedPath_one (n : ℕ) (ph : Bool) (cap far : Stone) (hn : 3 ≤ n) :
    decoratedPath n (oneEdges ph cap far) = oneCapped n ph cap far := by
  rw [decoratedPath_eq_layout _ _ (by omega)]
  have h : n - 2 - 1 = n - 3 := by omega
  cases ph <;> simp only [oneEdges, oneCapped, h] <;> rfl

/-- The widths and interior phase of the two retained caps. -/
def twoEdges (a b : Stone) : Edges q 2 2 :=
  ⟨0, fun _ => a, fun _ => b⟩

theorem decoratedPath_two (n : ℕ) (a b : Stone) (hn : 4 ≤ n) :
    decoratedPath n (twoEdges a b) = twoCapped n a b := by
  rw [decoratedPath_eq_layout _ _ (by omega)]
  have h : n - 2 - 2 = n - 4 := by omega
  simp only [twoEdges, twoCapped, h]
  rfl

@[simp] theorem oneCapped_length {n : ℕ} (hn : 3 ≤ n) (ph : Bool) (cap far : Stone) :
    (oneCapped n ph cap far).length = n := by
  simp [oneCapped]
  omega

@[simp] theorem twoCapped_length {n : ℕ} (hn : 4 ≤ n) (a b : Stone) :
    (twoCapped n a b).length = n := by
  simp [twoCapped]
  omega

theorem cappedRepeat_eq_twoCapped (t : ℕ) (a b : Stone) :
    cappedRepeat t a b = twoCapped (3 * t + 4) a b := by
  simp [cappedRepeat, twoCapped, periodic_repeatXXO]

/-- The normalized descriptions needed for the certificate. -/
inductive NormalCap : Word → Prop
  | ordinary (n : ℕ) (e : Ends) : NormalCap (family n e)
  | one (n : ℕ) (ph : Bool) (cap far : Stone) (hn : 3 ≤ n) : NormalCap (oneCapped n ph cap far)
  | two (n : ℕ) (a b : Stone) (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    NormalCap (twoCapped n a b)

/-- A follower can use a normalized description after reversing its reading direction. -/
def ReachableCap (w : Word) : Prop := NormalCap w ∨ NormalCap w.reverse

theorem ReachableCap.reverse {w : Word} (h : ReachableCap w) : ReachableCap w.reverse := by
  unfold ReachableCap at *
  simpa only [List.reverse_reverse, or_comm] using h

private theorem normalCap_short (w : Word) (hw : w.length ≤ 2) : NormalCap w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact NormalCap.ordinary 0 ⟨0, .x, .x⟩
  · exact NormalCap.ordinary 1 ⟨0, a, .x⟩
  · exact NormalCap.ordinary 2 ⟨0, a, b⟩
  · simp at hw

private theorem ordinary_any_width_one (n : ℕ) (e : Edges q 1 1) :
    NormalCap (decoratedPath n e) := by
  have h : e = ordinaryEdges ⟨e.phase, e.left 0, e.right 0⟩ := by
    apply Edges.ext
    · rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      rfl
  rw [h, decoratedPath_ordinary]
  exact NormalCap.ordinary _ _

private theorem one_any_width_two {n : ℕ} (e : Edges q 2 1)
    (ph : Bool) (cap : Stone) (hph : e.phase = if ph then 2 else 0)
    (hcap : ∀ i, e.left i = cap) (hn : 3 ≤ n) : NormalCap (decoratedPath n e) := by
  have h : e = oneEdges ph cap (e.right 0) := by
    apply Edges.ext hph
    · funext i
      exact hcap i
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      rfl
  rw [h, decoratedPath_one _ _ _ _ hn]
  exact NormalCap.one _ _ _ _ hn

private theorem child_cap_left {R r l : ℕ} (e : Edges q 2 R) (p : Stone) (dir : Direction)
    (cap : Stone) (hcap : ∀ i, e.left i = cap) (hl : 3 ≤ l) :
    ∀ i, (e.leftChild 1 p l r dir).left i = cap := by
  intro i
  have hi := i.isLt
  simp only [Edges.leftChild, Edges.leftCell, ite_eq_right
    (show ¬ (dir = .left ∧ i.val = l - 1) by omega), Edges.color, dite_eq_left hi]
  exact hcap _

private theorem child_cap_right {L l r : ℕ} (e : Edges q L 2) (p : Stone) (dir : Direction)
    (cap : Stone) (hcap : ∀ j, e.right j = cap) (hr : 3 ≤ r) (hl : L ≤ l + r - 1) :
    ∀ j, (e.rightChild 1 p l r dir).right j = cap := by
  intro j
  have hj := j.isLt
  simp only [Edges.rightChild, Edges.rightCell,
    ite_eq_right (show ¬ (dir = .right ∧ r - 1 - j.val = 0) by omega), Edges.color,
    dite_eq_right (show ¬ l + 1 + (r - 1 - j.val) < L by omega),
    show r - 1 - (r - 1 - j.val) = j.val by omega, dite_eq_left hj]
  exact hcap _

private theorem normalCap_fragments {w : Word} (hw : NormalCap w) (p : Stone)
    {pair : Word × Word} (h : pair ∈ fragments w p) :
    ReachableCap pair.1 ∧ ReachableCap pair.2 := by
  cases hw with
  | ordinary n e =>
    obtain ⟨a, b, ha, hb⟩ := family_fragments h
    exact ⟨Or.inl (ha ▸ NormalCap.ordinary _ a), Or.inl (hb ▸ NormalCap.ordinary _ b)⟩
  | one n ph cap far hn =>
    rw [← decoratedPath_one _ _ _ _ hn] at h
    obtain ⟨l, hl, dir, _, rfl⟩ := mem_fragments.mp h
    have he : n = l + 1 + (n - (l + 1)) := by simpa using (show n = l + 1 + (n - (l + 1)) by
      simp at hl; omega)
    generalize n - (l + 1) = r at he
    subst n
    rw [decorated_split _ _ _ _ _ (leftNear := 1) (rightNear := 1) (by decide) (by decide)
      (by decide) (by decide)]
    refine ⟨Or.inl ?_, Or.inl (ordinary_any_width_one _ _)⟩
    by_cases h : 3 ≤ l
    · exact one_any_width_two _ ph cap rfl (child_cap_left _ _ _ cap (fun _ => rfl) h) h
    · exact normalCap_short _ (by simpa using (show l ≤ 2 by omega))
  | two n a b hn hmod =>
    rw [← decoratedPath_two _ _ _ hn] at h
    obtain ⟨l, hl, dir, _, rfl⟩ := mem_fragments.mp h
    have he : n = l + 1 + (n - (l + 1)) := by simp at hl; omega
    generalize n - (l + 1) = r at he
    subst n
    rw [decorated_split _ _ _ _ _ (leftNear := 1) (rightNear := 1) (by decide) (by decide)
      (by decide) (by decide)]
    constructor
    · apply Or.inl
      by_cases h : 3 ≤ l
      · exact one_any_width_two _ false a rfl (child_cap_left _ _ _ a (fun _ => rfl) h) h
      · exact normalCap_short _ (by simpa using (show l ≤ 2 by omega))
    · by_cases h : 3 ≤ r
      · apply Or.inr
        rw [decoratedPath_reverse _ h]
        apply one_any_width_two _ true b ?_ (child_cap_right _ _ _ b (fun _ => rfl) h (by omega)) h
        apply Fin.ext
        change (5 - (((0 + (l + 1 + 1 - 2)) % 3) + (r - 1 - 2)) % 3) % 3 = 2
        omega
      · exact Or.inl (normalCap_short _ (by simpa using (show r ≤ 2 by omega)))

/-- Every move in the reachable capped family yields two reachable fragments. -/
theorem reachableCap_fragments {w : Word} (hw : ReachableCap w) (p : Stone)
    {pair : Word × Word} (h : pair ∈ fragments w p) :
    ReachableCap pair.1 ∧ ReachableCap pair.2 := by
  rcases hw with hw | hw
  · exact normalCap_fragments hw p h
  · obtain ⟨h₂, h₁⟩ := normalCap_fragments hw p (reverse_mem_fragments h)
    exact ⟨by simpa using h₁.reverse, by simpa using h₂.reverse⟩

end Xxoxxo.Decorated

end
