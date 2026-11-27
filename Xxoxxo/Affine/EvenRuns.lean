/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Board.Symmetry
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Even color runs in linear Clobber

After Left attacks a white run, Right can reply from that run. The two vacated
cells leave an isolated white stone and two active fragments. A condition on
white runs alone is preserved in the active fragments, giving the one-sided
result by induction.
-/

public section

namespace Xxoxxo

/-- Every nonempty interior run bounded by color `p` has even length. -/
def EvenOpponentRuns (p : Stone) (w : Word) : Prop :=
  ∀ (a b : Word) (n : ℕ), 0 < n →
    w = a ++ [p] ++ List.replicate n p.other ++ [p] ++ b → Even n

/-- Every interior monochromatic run has even length. -/
def EvenInteriorRuns (w : Word) : Prop := ∀ p, EvenOpponentRuns p w

/-- An end run of color `p` adjacent to another run contains at least two stones.
A monochromatic position is inert, including a word consisting of a single stone. -/
def NoSingletonEndRunsOf (p : Stone) (w : Word) : Prop :=
  (∀ tail : Word, w ≠ [p, p.other] ++ tail) ∧
    (∀ pre : Word, w ≠ pre ++ [p.other, p])

private structure RunSafe (p : Stone) (w : Word) : Prop where
  even : EvenOpponentRuns p w
  ends : NoSingletonEndRunsOf p.other w

private theorem RunSafe.reverse {p : Stone} {w : Word} (h : RunSafe p w) :
    RunSafe p w.reverse := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b n hn hw
    exact h.even b.reverse a.reverse n hn (by
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hw)
  · intro tail hw
    exact h.ends.2 tail.reverse (by
      simpa [List.reverse_append] using congrArg List.reverse hw)
  · intro pre hw
    exact h.ends.1 pre.reverse (by
      simpa [List.reverse_append] using congrArg List.reverse hw)

private theorem RunSafe.map_other {p : Stone} {w : Word} (h : RunSafe p w) :
    RunSafe p.other (w.map Stone.other) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b n hn hw
    exact h.even (a.map Stone.other) (b.map Stone.other) n hn (by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
        Stone.other_other, map_other_twice] using congrArg (List.map Stone.other) hw)
  · intro tail hw
    exact h.ends.1 (tail.map Stone.other) (by
      simpa only [List.map_append, List.map_cons, List.map_nil, Stone.other_other,
        map_other_twice] using congrArg (List.map Stone.other) hw)
  · intro pre hw
    exact h.ends.2 (pre.map Stone.other) (by
      simpa only [List.map_append, List.map_cons, List.map_nil, Stone.other_other,
        map_other_twice] using congrArg (List.map Stone.other) hw)

private theorem split_initial_opponent (p : Stone) (w : Word) :
    ∃ n tail, w = List.replicate n p.other ++ tail ∧
      (tail = [] ∨ ∃ rest, tail = p :: rest) := by
  induction w with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons q w ih =>
    by_cases h : q = p
    · subst q
      exact ⟨0, p :: w, rfl, Or.inr ⟨w, rfl⟩⟩
    · have hq : q = p.other := by cases p <;> cases q <;> simp_all [Stone.other]
      obtain ⟨n, tail, hw, ht⟩ := ih
      exact ⟨n + 1, tail, by simp [hq, hw, List.replicate_succ], ht⟩

/-- The fragment on the attacker's side ends just before the source cell. -/
private theorem safe_before_source {p : Stone} {a tail : Word}
    (h : RunSafe p (a ++ p :: tail)) : RunSafe p a := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post n hn he
    exact h.even pre (post ++ p :: tail) n hn (by simp [he, List.append_assoc])
  · intro rest he
    exact h.ends.1 (rest ++ p :: tail) (by simp [he])
  · intro pre he
    have heven := h.even pre tail 1 (by decide) (by simp [he, List.append_assoc])
    exact (by decide : ¬Even 1) heven

/-- After the reply from the second stone of the run, the active fragment on that side remains
safe. A remainder of length one can occur only when the original run was at the end. -/
private theorem safe_after_reply {p : Stone} (a tail : Word) (n : ℕ)
    (ht : tail = [] ∨ ∃ more, tail = p :: more)
    (h : RunSafe p (a ++ [p, p.other, p.other] ++ List.replicate n p.other ++ tail)) :
    RunSafe p (List.replicate n p.other ++ tail) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post len hlen he
    exact h.even (a ++ [p, p.other, p.other] ++ pre) post len hlen
      (by simpa only [List.append_assoc] using
        congrArg (fun z : Word ↦ (a ++ [p, p.other, p.other]) ++ z) he)
  · intro rest bad
    cases n with
    | zero =>
      rcases ht with rfl | ⟨more, rfl⟩
      · simp at bad
      · have hbad : p :: more = p.other :: p :: rest := by
          simpa using bad
        exact (Stone.other_ne_self p) (List.cons.inj hbad).1.symm
    | succ n =>
      cases n with
      | zero =>
        have he : tail = p :: rest := by simpa using bad
        have hodd := h.even a rest 3 (by decide) (by simp [he])
        exact (by decide : ¬Even 3) hodd
      | succ n => simp [List.replicate_succ, Stone.other_ne_self] at bad
  · intro pre bad
    exact h.ends.2 (a ++ [p, p.other, p.other] ++ pre) (by
      simpa only [List.append_assoc] using
        congrArg (fun z : Word ↦ (a ++ [p, p.other, p.other]) ++ z) bad)

private theorem rightward_reply {p : Stone} (a b : Word)
    (h : RunSafe p (a ++ p :: p.other :: b)) :
    ∃ rest, ([p.other], rest) ∈ fragments (p :: b) p.other ∧
      RunSafe p a ∧ RunSafe p rest := by
  obtain ⟨n, tail, he, ht⟩ := split_initial_opponent p b
  cases n with
  | zero =>
    have he' : b = tail := by simpa using he
    rw [he'] at h ⊢
    rcases ht with rfl | ⟨more, rfl⟩
    · exact (h.ends.2 a (by simp)).elim
    · exact ((by decide : ¬Even 1) (h.even a more 1 (by decide) (by simp))).elim
  | succ n =>
    have he' : b = p.other :: (List.replicate n p.other ++ tail) := by
      simpa [List.replicate_succ] using he
    rw [he'] at h ⊢
    refine ⟨List.replicate n p.other ++ tail, ?_, safe_before_source h, ?_⟩
    · simpa using adjacent_left_mem_fragments [] (List.replicate n p.other ++ tail) p.other
    · exact safe_after_reply a tail n ht (by simpa [List.append_assoc] using h)

private theorem not_nonneg_after_reply {a b rest : Word}
    (reply : ([Stone.o], rest) ∈ fragments b .o)
    (ha : value a ≤ 0) (hr : value rest ≤ 0) : ¬0 ≤ value a + value b := by
  have ho : value [Stone.o] = 0 := value_eq_zero_of_length_le_one (by decide)
  have hopt : value [Stone.o] + value rest ∈ optionValues value b .o :=
    List.mem_map_of_mem reply
  have ht : value a + (value [Stone.o] + value rest) ≤ 0 := by
    simpa [ho] using add_le_add ha hr
  intro h
  rw [value_eq_gameFromOptions a, value_eq_gameFromOptions b, gameFromOptions_add,
    zero_eq_gameFromOptions] at h
  refine (gameFromOptions_le_iff.mp h).2 _ (List.mem_append_right _ (List.mem_map_of_mem
    (f := fun g ↦ gameFromOptions (optionValues value a .x) (optionValues value a .o) + g)
    hopt)) ?_
  simpa only [← value_eq_gameFromOptions a, ← zero_eq_gameFromOptions] using ht

private theorem value_le_zero_of_safe (w : Word) (safe : RunSafe .x w) : value w ≤ 0 := by
  induction w using (measure (List.length : Word → ℕ)).wf.induction with
  | h w ih =>
    rw [value_eq_gameFromOptions w, zero_eq_gameFromOptions, gameFromOptions_le_iff]
    refine ⟨?_, by simp⟩
    have attack (a b : Word) (hs : RunSafe .x (a ++ .x :: .o :: b))
        (hlen : (a ++ Stone.x :: Stone.o :: b).length = w.length) :
        ¬0 ≤ value a + value (.x :: b) := by
      obtain ⟨rest, reply, ha, hr⟩ := rightward_reply a b hs
      have hrest := (fragment_lengths_lt reply).2
      have ha' : a.length < w.length := by simp at hlen; omega
      have hr' : rest.length < w.length := by simp at hlen hrest; omega
      exact not_nonneg_after_reply reply (ih a ha' ha) (ih rest hr' hr)
    intro g hg
    rw [optionValues, List.mem_map] at hg
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hg
    obtain ⟨pre, post, ⟨he, hp⟩ | ⟨he, hp⟩⟩ := mem_fragments_iff_adjacent.mp hab
    · have ha : a = pre := congrArg Prod.fst hp
      have hb : b = .x :: post := congrArg Prod.snd hp
      change ¬ gameFromOptions [] [] ≤ value a + value b
      rw [ha, hb, ← zero_eq_gameFromOptions]
      exact attack pre post (he ▸ safe) (congrArg List.length he).symm
    · have ha : a = pre ++ [.x] := congrArg Prod.fst hp
      have hb : b = post := congrArg Prod.snd hp
      have hrev : w.reverse = post.reverse ++ .x :: .o :: pre.reverse := by
        simp [he, List.reverse_append, List.append_assoc, Stone.other]
      change ¬ gameFromOptions [] [] ≤ value a + value b
      rw [ha, hb, ← zero_eq_gameFromOptions]
      have hlen : (post.reverse ++ Stone.x :: Stone.o :: pre.reverse).length = w.length := by
        rw [← hrev, List.length_reverse]
      have hnot := attack post.reverse pre.reverse (hrev ▸ safe.reverse) hlen
      rw [← show (pre ++ [Stone.x]).reverse = .x :: pre.reverse by simp,
        value_reverse, value_reverse, add_comm] at hnot
      exact hnot

/-- Even interior white runs and black singleton end runs give a value at most zero. -/
theorem value_le_zero_of_even_white_runs (w : Word) (even : EvenOpponentRuns .x w)
    (ends : NoSingletonEndRunsOf .o w) : value w ≤ 0 :=
  value_le_zero_of_safe w ⟨even, ends⟩

/-- The color-dual one-sided criterion gives a value at least zero. -/
theorem zero_le_value_of_even_black_runs (w : Word) (even : EvenOpponentRuns .o w)
    (ends : NoSingletonEndRunsOf .x w) : 0 ≤ value w := by
  have hs : RunSafe .o w := ⟨even, ends⟩
  have h := value_le_zero_of_safe (w.map Stone.other) hs.map_other
  rw [value_map_other] at h
  simpa using add_le_add (le_refl (value w)) h

/-- Even interior runs and nonsingleton end runs give a zero-valued position. -/
theorem value_eq_zero_of_even_runs (w : Word) (even : EvenInteriorRuns w)
    (ends : ∀ p, NoSingletonEndRunsOf p w) : value w = 0 :=
  le_antisymm (value_le_zero_of_even_white_runs w (even .x) (ends .o))
    (zero_le_value_of_even_black_runs w (even .o) (ends .x))

private def doubleStones : Word → Word
  | [] => []
  | p :: w => p :: p :: doubleStones w

private theorem doubleStones_append (a b : Word) :
    doubleStones (a ++ b) = doubleStones a ++ doubleStones b := by
  induction a with
  | nil => rfl
  | cons _ a ih => simp [doubleStones, ih]

private theorem doubleStones_length (w : Word) : (doubleStones w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ w ih => simp [doubleStones, ih, Nat.mul_succ]

private theorem doubleStones_pair (w : Word) (i : ℕ) :
    (doubleStones w)[2 * i]? = (doubleStones w)[2 * i + 1]? := by
  induction w generalizing i with
  | nil => simp [doubleStones]
  | cons p w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.mul_succ]
      exact ih i

private theorem adjacent_indices (a b : Word) (p q : Stone) :
    (a ++ p :: q :: b)[a.length]? = some p ∧
      (a ++ p :: q :: b)[a.length + 1]? = some q := by simp

private theorem even_boundary_in_double (w a b : Word) {p q : Stone}
    (he : doubleStones w = a ++ p :: q :: b) (hpq : p ≠ q) : Even (a.length + 1) := by
  rw [Nat.even_iff]
  by_contra h
  have ha : 2 * (a.length / 2) = a.length := by omega
  have hsame := doubleStones_pair w (a.length / 2)
  obtain ⟨hp, hq⟩ := adjacent_indices a b p q
  rw [ha, he, hp, hq] at hsame
  exact hpq (Option.some.inj hsame)

private theorem even_interior_double (w : Word) : EvenInteriorRuns (doubleStones w) := by
  intro p a b n hn he
  let m := n - 1
  have hn' : n = m + 1 := by dsimp [m]; omega
  have hfirst : doubleStones w = a ++ p :: p.other :: (List.replicate m p.other ++ p :: b) := by
    rw [he, hn', List.replicate_succ]
    simp [List.append_assoc]
  let pre := a ++ [p] ++ List.replicate m p.other
  have hend : doubleStones w = pre ++ p.other :: p :: b := by
    rw [he, hn', List.replicate_add]
    simp [pre, List.append_assoc]
  have h₁ := even_boundary_in_double w a _ hfirst (Ne.symm (Stone.other_ne_self p))
  have h₂ := even_boundary_in_double w pre b hend (Stone.other_ne_self p)
  have hlen : pre.length = a.length + n := by simp [pre, hn']
  simp only [Nat.even_iff, hlen] at h₁ h₂ ⊢
  omega

private theorem no_singleton_double (w : Word) (p : Stone) :
    NoSingletonEndRunsOf p (doubleStones w) := by
  constructor
  · intro tail he
    have h := doubleStones_pair w 0
    rw [he] at h
    exact Stone.other_ne_self p (Option.some.inj h.symm)
  · intro pre he
    have hl : 2 * w.length = pre.length + 2 := by
      simpa only [doubleStones_length, List.length_append, List.length_cons, List.length_nil]
        using congrArg List.length he
    have hpar : 2 * (pre.length / 2) = pre.length := by omega
    have h := doubleStones_pair w (pre.length / 2)
    have h' : doubleStones w = pre ++ p.other :: p :: [] := he
    obtain ⟨hp, hq⟩ := adjacent_indices pre [] p.other p
    rw [hpar, h', hp, hq] at h
    exact Stone.other_ne_self p (Option.some.inj h)

private theorem doubleStones_replicate (n : ℕ) (p : Stone) :
    doubleStones (List.replicate n p) = List.replicate (2 * n) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.mul_succ]
    exact congrArg (fun w ↦ p :: p :: w) ih

private theorem doubleStones_repeat (t : ℕ) (w : Word) :
    doubleStones (List.replicate t w).flatten = (List.replicate t (doubleStones w)).flatten := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, doubleStones_append, ih]

/-- The word `(x^(2a) o^(2b))^t`, with powers interpreted as concatenation. -/
@[expose] def evenRunWord (a b t : ℕ) : Word :=
  (List.replicate t (List.replicate (2 * a) .x ++ List.replicate (2 * b) .o)).flatten

/-- Every repetition of a block of two even runs is zero-valued. -/
theorem value_evenRunWord (a b t : ℕ) : value (evenRunWord a b t) = 0 := by
  let w : Word := (List.replicate t (List.replicate a .x ++ List.replicate b .o)).flatten
  have hdouble : doubleStones w = evenRunWord a b t := by
    simp [w, evenRunWord, doubleStones_repeat, doubleStones_append, doubleStones_replicate]
  rw [← hdouble]
  exact value_eq_zero_of_even_runs _ (even_interior_double w) (no_singleton_double w)

end Xxoxxo

end
