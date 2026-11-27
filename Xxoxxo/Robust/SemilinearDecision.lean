/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union

/-!
# Finite tests for signed weights on semilinear sets

Read a linear piece's parameters in binary, in parallel, most significant
digits first. Once the weighted sum lies beyond a sufficiently large signed
bound, no further digit can move it back into the interval. The last digit
vector determines all multiplicity parities. This gives a finite-state test
of any Boolean predicate of the clipped signed weight and parities on the
whole piece.
-/

public section

namespace Xxoxxo.Robust

open scoped BigOperators

/-- One linear piece of a semilinear set of nonnegative count vectors. -/
structure SemilinearPiece (I : Type*) where
  base : I → ℕ
  generators : List (I → ℕ)

namespace SemilinearPiece

/-- The vector reached using one nonnegative coefficient per generator. -/
@[expose] def multiplicity {I : Type*} (P : SemilinearPiece I)
    (coeff : Fin P.generators.length → ℕ) (i : I) : ℕ :=
  P.base i + ∑ j, coeff j * P.generators.get j i

/-- Membership in a linear piece. -/
@[expose] def Contains {I : Type*} (P : SemilinearPiece I) (count : I → ℕ) : Prop :=
  ∃ coeff, P.multiplicity coeff = count

end SemilinearPiece

/-- The signed weighted total of the coordinates. -/
@[expose] def signedWeight {I : Type*} [Fintype I] (weight : I → ℤ) (count : I → ℕ) : ℤ :=
  ∑ i, (count i : ℤ) * weight i

/-- The actual coordinate parities of a multiplicity vector. -/
@[expose] def countParity {I : Type*} (count : I → ℕ) (i : I) : Bool := decide (count i % 2 = 1)

/-- Retain the integer exactly through `bound`, and use the two boundary values for the tails. -/
@[expose] def clipSigned (bound : ℕ) (z : ℤ) : ℤ :=
  max (-(bound : ℤ)) (min (bound : ℤ) z)

theorem clipSigned_eq_of_mem {bound : ℕ} {z : ℤ}
    (h₁ : -(bound : ℤ) ≤ z) (h₂ : z ≤ (bound : ℤ)) : clipSigned bound z = z := by
  rw [clipSigned, min_eq_right h₂, max_eq_right h₁]

theorem clipSigned_eq_lower {bound : ℕ} {z : ℤ}
    (h : z ≤ -(bound : ℤ)) : clipSigned bound z = -(bound : ℤ) := by
  rw [clipSigned, min_eq_right (by omega : z ≤ (bound : ℤ)), max_eq_left h]

theorem clipSigned_eq_upper {bound : ℕ} {z : ℤ}
    (h : (bound : ℤ) ≤ z) : clipSigned bound z = bound := by
  rw [clipSigned, min_eq_left h, max_eq_right (by omega)]

private theorem clip_doubling {bound : ℕ} {z δ : ℤ}
    (h₁ : -(bound : ℤ) ≤ δ) (h₂ : δ ≤ (bound : ℤ)) :
    clipSigned bound (2 * clipSigned bound z + δ) = clipSigned bound (2 * z + δ) := by
  by_cases lo : z < -(bound : ℤ)
  · rw [clipSigned_eq_lower lo.le, clipSigned_eq_lower (by omega : 2 * -(bound : ℤ) + δ ≤ _),
      clipSigned_eq_lower (by omega)]
  by_cases hi : (bound : ℤ) < z
  · rw [clipSigned_eq_upper hi.le, clipSigned_eq_upper (by omega : (bound : ℤ) ≤ 2 * bound + δ),
      clipSigned_eq_upper (by omega)]
  rw [clipSigned_eq_of_mem (by omega : -(bound : ℤ) ≤ z) (by omega)]

private theorem clip_add_base {bound work : ℕ} {z base : ℤ}
    (h₁ : (bound : ℤ) - (work : ℤ) ≤ base)
    (h₂ : base ≤ (work : ℤ) - (bound : ℤ)) :
    clipSigned bound (base + clipSigned work z) = clipSigned bound (base + z) := by
  by_cases lo : z < -(work : ℤ)
  · rw [clipSigned_eq_lower lo.le, clipSigned_eq_lower (by omega : base + -(work : ℤ) ≤ _),
      clipSigned_eq_lower (by omega)]
  by_cases hi : (work : ℤ) < z
  · rw [clipSigned_eq_upper hi.le, clipSigned_eq_upper (by omega : (bound : ℤ) ≤ base + work),
      clipSigned_eq_upper (by omega)]
  rw [clipSigned_eq_of_mem (by omega : -(work : ℤ) ≤ z) (by omega)]

private def encodeWeight (K : ℕ) (z : ℤ) : Fin (2 * K + 1) :=
  ⟨(clipSigned K z + K).toNat, by
    have h₁ : -(K : ℤ) ≤ clipSigned K z := le_max_left _ _
    have h₂ : clipSigned K z ≤ (K : ℤ) := max_le (by omega) (min_le_left _ _)
    omega⟩

private def decodeWeight (K : ℕ) (s : Fin (2 * K + 1)) : ℤ := (s.val : ℤ) - K

private theorem weight_roundtrip (K : ℕ) (z : ℤ) :
    decodeWeight K (encodeWeight K z) = clipSigned K z := by
  have h : -(K : ℤ) ≤ clipSigned K z := le_max_left _ _
  unfold decodeWeight encodeWeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private abbrev Digit (k : ℕ) := Fin k → Bool

private def binaryCounts {k : ℕ} (digits : List (Digit k)) : Fin k → ℕ :=
  digits.foldl (fun counts digit j ↦ 2 * counts j + (digit j).toNat) (fun _ ↦ 0)

private theorem binaryCounts_append {k : ℕ} (digits : List (Digit k)) (digit : Digit k) :
    binaryCounts (digits ++ [digit]) = fun j ↦ 2 * binaryCounts digits j + (digit j).toNat := by
  simp [binaryCounts, List.foldl_append]

private theorem binaryCounts_surjective (k : ℕ) :
    Function.Surjective (@binaryCounts k) := by
  intro c
  generalize ht : (∑ j, c j) = n
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hz : ∀ j, c j = 0
    · exact ⟨[], funext (fun j ↦ (hz j).symm)⟩
    let half (j : Fin k) := c j / 2
    have hlt : (∑ j, half j) < n := by
      rw [← ht]
      apply Finset.sum_lt_sum (fun j _ ↦ Nat.div_le_self (c j) 2)
      push Not at hz
      obtain ⟨j, hj⟩ := hz
      exact ⟨j, Finset.mem_univ j, by omega⟩
    obtain ⟨w, hw⟩ := ih _ hlt half rfl
    let digit (j : Fin k) := decide (c j % 2 = 1)
    refine ⟨w ++ [digit], ?_⟩
    rw [binaryCounts_append, hw]
    funext j
    rcases Nat.mod_two_eq_zero_or_one (c j) with e | e <;>
      simp [digit, half, e] <;> omega

private def digitWeight {k : ℕ} (w : Fin k → ℤ) (d : Digit k) : ℤ :=
  ∑ j, (d j).toNat * w j

private def weightBudget {k : ℕ} (w : Fin k → ℤ) : ℕ := ∑ j, (w j).natAbs

private theorem digitWeight_bound {k : ℕ} (w : Fin k → ℤ) (d : Digit k) :
    (digitWeight w d).natAbs ≤ weightBudget w := by
  unfold digitWeight weightBudget
  refine (Int.natAbs_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  cases h : d j <;> simp_all

private theorem natAbs_bounds (z : ℤ) : -(z.natAbs : ℤ) ≤ z ∧ z ≤ (z.natAbs : ℤ) := by
  by_cases hi : 0 ≤ z
  · rw [Int.ofNat_natAbs_of_nonneg hi]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    omega

private def parameterWeight {k : ℕ} (weight : Fin k → ℤ) (coeff : Fin k → ℕ) : ℤ :=
  ∑ j, (coeff j : ℤ) * weight j

private theorem parameterWeight_append {k : ℕ} (weight : Fin k → ℤ)
    (digits : List (Digit k)) (digit : Digit k) :
    parameterWeight weight (binaryCounts (digits ++ [digit])) =
      2 * parameterWeight weight (binaryCounts digits) + digitWeight weight digit := by
  rw [binaryCounts_append]
  simp only [parameterWeight, digitWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private abbrev SignedState (k cap : ℕ) := Fin (2 * cap + 1) × Digit k

private def signedDFA {k : ℕ} (weight : Fin k → ℤ) (cap : ℕ) :
    DFA (Digit k) (SignedState k cap) where
  start := (encodeWeight cap 0, fun _ ↦ false)
  step s digit := (encodeWeight cap (2 * decodeWeight cap s.1 + digitWeight weight digit), digit)
  accept := ∅

private theorem signedDFA_weight {k cap : ℕ} (weight : Fin k → ℤ)
    (hcap : weightBudget weight ≤ cap) (digits : List (Digit k)) :
    decodeWeight cap ((signedDFA weight cap).eval digits).1 =
      clipSigned cap (parameterWeight weight (binaryCounts digits)) := by
  induction digits using List.reverseRecOn with
  | nil => simp [signedDFA, weight_roundtrip, parameterWeight, binaryCounts]
  | append_singleton digits digit ih =>
    rw [DFA.eval_append_singleton, parameterWeight_append]
    change decodeWeight cap (encodeWeight cap
      (2 * decodeWeight cap ((signedDFA weight cap).eval digits).1 + digitWeight weight digit)) = _
    rw [weight_roundtrip, ih]
    have hd := (digitWeight_bound weight digit).trans hcap
    obtain ⟨lo, hi⟩ := natAbs_bounds (digitWeight weight digit)
    exact clip_doubling (by omega) (by omega)

private theorem signedDFA_parity {k cap : ℕ} (weight : Fin k → ℤ)
    (digits : List (Digit k)) (j : Fin k) :
    binaryCounts digits j % 2 = (((signedDFA weight cap).eval digits).2 j).toNat := by
  induction digits using List.reverseRecOn with
  | nil => rfl
  | append_singleton digits digit _ =>
    rw [DFA.eval_append_singleton, binaryCounts_append]
    change (2 * binaryCounts digits j + (digit j).toNat) % 2 = (digit j).toNat
    cases digit j <;> simp

private theorem short_word {α σ : Type*} [Fintype σ] (M : DFA α σ) (x : List α) :
    ∃ y : List α, y.length < Fintype.card σ ∧ M.eval y = M.eval x := by
  by_cases h : x.length < Fintype.card σ
  · exact ⟨x, h, rfl⟩
  obtain ⟨q, a, b, c, he, _, hb, ha, _, hc⟩ :=
    M.evalFrom_split (Nat.le_of_not_gt h) (rfl : M.evalFrom M.start x = M.eval x)
  have hs : (a ++ c).length < x.length := by
    have hp := List.length_pos_iff.mpr hb
    rw [he]
    simp only [List.length_append]
    omega
  obtain ⟨y, hy, hw⟩ := short_word M (a ++ c)
  refine ⟨y, hy, hw.trans ?_⟩
  rw [DFA.eval, DFA.evalFrom_of_append, ha, hc]
termination_by x.length
decreasing_by simpa only [List.length_append] using hs

private def reachableBy {α σ : Type*} [Fintype α] [DecidableEq σ] (M : DFA α σ) :
    ℕ → Finset σ
  | 0 => {M.start}
  | n + 1 =>
    let prev := reachableBy M n
    prev ∪ prev.biUnion (fun s ↦ Finset.univ.image (M.step s))

private theorem reachableBy_iff {α σ : Type*} [Fintype α] [DecidableEq σ]
    (M : DFA α σ) (depth : ℕ) (s : σ) : s ∈ reachableBy M depth ↔
      ∃ x : List α, x.length ≤ depth ∧ M.eval x = s := by
  induction depth generalizing s with
  | zero => simp [reachableBy, eq_comm]
  | succ n ih =>
    simp only [reachableBy, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and, ih]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨q, ⟨x, hx, rfl⟩, a, rfl⟩)
      · exact ⟨x, by omega, rfl⟩
      · exact ⟨x ++ [a], by simpa using hx, M.eval_append_singleton _ _⟩
    · rintro ⟨x, hx, rfl⟩
      cases x using List.reverseRecOn with
      | nil => exact Or.inl ⟨[], by simp, rfl⟩
      | append_singleton x a =>
        exact Or.inr ⟨M.eval x, ⟨x, by simpa using hx, rfl⟩, a,
          (M.eval_append_singleton _ _).symm⟩

private def testReachable {α σ : Type*} [Fintype α] [DecidableEq σ]
    (M : DFA α σ) (test : σ → Bool) (depth : ℕ) : Bool :=
  decide (∀ s ∈ reachableBy M depth, test s = true)

private theorem testDFA_iff {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (test : σ → Bool) :
    testReachable M test (Fintype.card σ) = true ↔ ∀ x, test (M.eval x) = true := by
  simp only [testReachable, decide_eq_true_eq, reachableBy_iff]
  constructor
  · intro h x
    obtain ⟨y, hy, he⟩ := short_word M x
    exact h (M.eval x) ⟨y, hy.le, he⟩
  · rintro h _ ⟨x, _, rfl⟩
    exact h x

private theorem signedWeight_piece {I : Type*} [Fintype I] (P : SemilinearPiece I)
    (weight : I → ℤ) (coeff : Fin P.generators.length → ℕ) :
    signedWeight weight (P.multiplicity coeff) =
      signedWeight weight P.base +
        parameterWeight (fun j ↦ signedWeight weight (P.generators.get j)) coeff := by
  calc
    _ = signedWeight weight P.base +
        ∑ i, ∑ j, (coeff j : ℤ) * ((P.generators.get j i : ℤ) * weight i) := by
      simp [signedWeight, SemilinearPiece.multiplicity, Nat.cast_sum, Finset.sum_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp [parameterWeight, signedWeight, Finset.mul_sum]

private def pieceCap {I : Type*} [Fintype I] (P : SemilinearPiece I)
    (weight : I → ℤ) (bound : ℕ) : ℕ :=
  bound + (signedWeight weight P.base).natAbs +
    weightBudget (fun j ↦ signedWeight weight (P.generators.get j))

private def pieceFlag {I : Type*} [Fintype I] (P : SemilinearPiece I)
    (weight : I → ℤ) (bound : ℕ) (accept : ℤ → (I → Bool) → Bool)
    (s : SignedState P.generators.length (pieceCap P weight bound)) : Bool :=
  accept (clipSigned bound (signedWeight weight P.base +
    decodeWeight (pieceCap P weight bound) s.1))
    (countParity (P.multiplicity (fun j ↦ (s.2 j).toNat)))

private theorem pieceFlag_correct {I : Type*} [Fintype I] (P : SemilinearPiece I)
    (weight : I → ℤ) (bound : ℕ) (accept : ℤ → (I → Bool) → Bool)
    (x : List (Digit P.generators.length)) :
    pieceFlag P weight bound accept
      ((signedDFA (fun j ↦ signedWeight weight (P.generators.get j))
        (pieceCap P weight bound)).eval x) =
      accept (clipSigned bound (signedWeight weight (P.multiplicity (binaryCounts x))))
        (countParity (P.multiplicity (binaryCounts x))) := by
  let w (j : Fin P.generators.length) := signedWeight weight (P.generators.get j)
  let K := pieceCap P weight bound
  have hK : weightBudget w ≤ K := by
    simp only [K, pieceCap, w]
    omega
  let s := (signedDFA w K).eval x
  have hw := signedDFA_weight w hK x
  have hp (j : Fin P.generators.length) := signedDFA_parity (cap := K) w x j
  have he (j : Fin P.generators.length) : binaryCounts x j ≡ (s.2 j).toNat [MOD 2] := by
    change binaryCounts x j % 2 = (s.2 j).toNat % 2
    rw [hp]
    cases s.2 j <;> rfl
  have hparity : countParity (P.multiplicity (fun j ↦ (s.2 j).toNat)) =
      countParity (P.multiplicity (binaryCounts x)) := by
    funext i
    have hmod : P.multiplicity (binaryCounts x) i ≡
        P.multiplicity (fun j ↦ (s.2 j).toNat) i [MOD 2] := by
      unfold SemilinearPiece.multiplicity
      exact (Nat.ModEq.refl _).add
        (Nat.ModEq.sum (fun j _ ↦ (he j).mul_right (P.generators.get j i)))
    unfold countParity
    change P.multiplicity (binaryCounts x) i % 2 =
      P.multiplicity (fun j ↦ (s.2 j).toNat) i % 2 at hmod
    rw [hmod]
  have hb := natAbs_bounds (signedWeight weight P.base)
  unfold pieceFlag
  change accept (clipSigned bound (signedWeight weight P.base + decodeWeight K s.1)) _ = _
  rw [hparity, hw, signedWeight_piece]
  congr 1
  exact clip_add_base (by dsimp [K, pieceCap]; omega) (by dsimp [K, pieceCap]; omega)

private def testSignedPiece {I : Type*} [Fintype I] (weight : I → ℤ) (bound : ℕ)
    (accept : ℤ → (I → Bool) → Bool) (P : SemilinearPiece I) : Bool :=
  let M := signedDFA (fun j ↦ signedWeight weight (P.generators.get j)) (pieceCap P weight bound)
  testReachable M (pieceFlag P weight bound accept)
    (Fintype.card (SignedState P.generators.length (pieceCap P weight bound)))

private theorem testSignedPiece_iff {I : Type*} [Fintype I] (weight : I → ℤ) (bound : ℕ)
    (accept : ℤ → (I → Bool) → Bool) (P : SemilinearPiece I) :
    testSignedPiece weight bound accept P = true ↔ ∀ coeff,
      accept (clipSigned bound (signedWeight weight (P.multiplicity coeff)))
        (countParity (P.multiplicity coeff)) = true := by
  unfold testSignedPiece
  rw [testDFA_iff]
  simp only [pieceFlag_correct]
  refine ⟨fun h coeff ↦ ?_, fun h x ↦ h (binaryCounts x)⟩
  obtain ⟨x, rfl⟩ := binaryCounts_surjective _ coeff
  exact h x

/-- Exhaustive finite test of a clipped signed-weight and parity predicate on a semilinear set. -/
def testSignedSemilinear {I : Type*} [Fintype I] (weight : I → ℤ) (bound : ℕ)
    (accept : ℤ → (I → Bool) → Bool) (pieces : List (SemilinearPiece I)) : Bool :=
  pieces.all (testSignedPiece weight bound accept)

/-- The executable test accepts exactly when the predicate holds at every multiplicity vector
in the union of the listed linear pieces. -/
theorem testSignedSemilinear_iff {I : Type*} [Fintype I] (weight : I → ℤ) (bound : ℕ)
    (accept : ℤ → (I → Bool) → Bool) (pieces : List (SemilinearPiece I)) :
    testSignedSemilinear weight bound accept pieces = true ↔
      ∀ count : I → ℕ, (∃ P ∈ pieces, P.Contains count) →
        accept (clipSigned bound (signedWeight weight count)) (countParity count) = true := by
  simp only [testSignedSemilinear, List.all_eq_true, testSignedPiece_iff]
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨P, hP, coeff, rfl⟩
    exact h P hP coeff
  · intro h P hP coeff
    exact h (P.multiplicity coeff) ⟨P, hP, coeff, rfl⟩

end Xxoxxo.Robust

end
