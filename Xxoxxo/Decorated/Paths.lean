/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Affine.Background
public import Xxoxxo.Board

/-! # Fixed-width periodic path decorations

The two widths may be chosen independently. Each right decoration is indexed
by distance from the right endpoint. In lengths where the two decorations
overlap, the left one takes precedence.
-/

@[expose] public section

namespace Xxoxxo.Decorated

open Affine

/-- Periodic interior with a finite decoration at each end. -/
@[ext] structure Edges (background : Word) (L R : ℕ) where
  /-- The phase at which the periodic interior begins. -/
  phase : Fin background.length
  /-- The left decoration in reading order. -/
  left : Fin L → Stone
  /-- The right decoration indexed from the right endpoint inwards. -/
  right : Fin R → Stone

variable {background : Word} {L R : ℕ}

/-- The color at the two given distances from the ends. -/
def Edges.color (e : Edges background L R) (l r : ℕ) : Stone :=
  if hl : l < L then e.left ⟨l, hl⟩
  else if hr : r < R then e.right ⟨r, hr⟩
  else backgroundLetter background (e.phase.val + (l - L))

/-- The word with these decorations and this periodic interior. -/
def decoratedPath (n : ℕ) (e : Edges background L R) : Word :=
  List.ofFn fun i : Fin n => e.color i (n - 1 - i)

@[simp] theorem decoratedPath_length (n : ℕ) (e : Edges background L R) :
    (decoratedPath n e).length = n := by simp [decoratedPath]

theorem decoratedPath_getElem? {n i : ℕ} (e : Edges background L R) (hi : i < n) :
    (decoratedPath n e)[i]? = some (e.color i (n - 1 - i)) := by
  simp [decoratedPath, hi]

/-- A sufficiently long decorated word is the concatenation of the two
decorations and a periodic interval between them. -/
theorem decoratedPath_eq_layout (n : ℕ) (e : Edges background L R) (hn : L + R ≤ n) :
    decoratedPath n e = List.ofFn e.left ++
      (List.ofFn fun i : Fin (n - L - R) => backgroundLetter background (e.phase.val + i.val)) ++
      (List.ofFn e.right).reverse := by
  rw [List.append_assoc]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [decoratedPath_getElem? e hi]
    by_cases hL : i < L
    · rw [List.getElem?_append_left (by simpa using hL)]
      simp [Edges.color, hL]
    · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
      by_cases hR : n - 1 - i < R
      · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
        rw [List.getElem?_reverse' (j := n - 1 - i) (by simp; omega)]
        simp [Edges.color, hL, hR]
      · rw [List.getElem?_append_left (by simp; omega)]
        simp [Edges.color, hL, hR, show i - L < n - L - R by omega]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simp; omega)]

/-- The color in the left fragment, including a possible recoloring at its end. -/
def Edges.leftCell (e : Edges background L R) (p : Stone) (l r : ℕ) (dir : Direction)
    (i : ℕ) : Stone :=
  if dir = .left ∧ i = l - 1 then p else e.color i (l + r - i)

/-- The color in the right fragment, including a possible recoloring at its start. -/
def Edges.rightCell (e : Edges background L R) (p : Stone) (l r : ℕ) (dir : Direction)
    (j : ℕ) : Stone :=
  if dir = .right ∧ j = 0 then p else e.color (l + 1 + j) (r - 1 - j)

/-- The left fragment retains the parent's left width. A new right decoration
of positive width records the letters nearest the cut. -/
def Edges.leftChild (e : Edges background L R) (width : ℕ) (p : Stone) (l r : ℕ)
    (dir : Direction) : Edges background L width :=
  ⟨e.phase, fun i => e.leftCell p l r dir i, fun j => e.leftCell p l r dir (l - 1 - j)⟩

/-- The right fragment retains the parent's right width and advances the phase. -/
def Edges.rightChild (e : Edges background L R) (width : ℕ) (p : Stone) (l r : ℕ)
    (dir : Direction) : Edges background width R :=
  ⟨⟨(e.phase.val + (l + 1 + width - L)) % background.length,
      Nat.mod_lt _ (Nat.zero_lt_of_lt e.phase.isLt)⟩,
    fun j => e.rightCell p l r dir j, fun j => e.rightCell p l r dir (r - 1 - j)⟩

private theorem leftChild_color (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r j width : ℕ} (hw : 0 < width) (hwidth : R ≤ width + 1) (hj : j < l) :
    (e.leftChild width p l r dir).color j (l - 1 - j) = e.leftCell p l r dir j := by
  unfold Edges.color
  split
  · rfl
  split
  · change e.leftCell p l r dir (l - 1 - (l - 1 - j)) = _
    rw [show l - 1 - (l - 1 - j) = j by omega]
  · rename_i hL hR
    simp only [Edges.leftChild, Edges.leftCell, Edges.color, dite_eq_right hL,
      dite_eq_right (show ¬ l + r - j < R by omega),
      ite_eq_right (show ¬ (dir = .left ∧ j = l - 1) by omega)]

private theorem rightChild_color (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r j width : ℕ} (hw : 0 < width) (hwidth : L ≤ width + 1) (hj : j < r) :
    (e.rightChild width p l r dir).color j (r - 1 - j) = e.rightCell p l r dir j := by
  unfold Edges.color
  split
  · rfl
  split
  · change e.rightCell p l r dir (r - 1 - (r - 1 - j)) = _
    rw [show r - 1 - (r - 1 - j) = j by omega]
  · rename_i hL hR
    have hindex : e.phase.val + (l + 1 + width - L) + (j - width) =
        e.phase.val + (l + 1 + j - L) := by omega
    simp only [Edges.rightChild, Edges.rightCell, Edges.color, dite_eq_right hR,
      dite_eq_right (show ¬ l + 1 + j < L by omega),
      ite_eq_right (show ¬ (dir = .right ∧ j = 0) by omega),
      backgroundLetter, Nat.mod_add_mod, hindex]

/-- The source indices and the enemy target for a capture in these coordinates. -/
def DecoratedLegal (e : Edges background L R) (p : Stone) (l r : ℕ) : Direction → Prop
  | .left => 0 < l ∧ e.color l r = p ∧ e.color (l - 1) (r + 1) = p.other
  | .right => 0 < r ∧ e.color l r = p ∧ e.color (l + 1) (r - 1) = p.other

theorem decorated_legal_iff (e : Edges background L R) (p : Stone) (l r : ℕ) (dir : Direction) :
    Legal (decoratedPath (l + 1 + r) e) p l dir ↔ DecoratedLegal e p l r dir := by
  have hsrc : (decoratedPath (l + 1 + r) e)[l]? = some (e.color l r) := by
    rw [decoratedPath_getElem? _ (by omega)]
    congr 2
    omega
  cases dir with
  | left =>
    by_cases hl : 0 < l
    · rw [Legal, hsrc]
      change some (e.color l r) = some p ∧ (_ → _) ∧
        (decoratedPath (l + 1 + r) e)[l-1]? = some p.other ↔ _
      rw [decoratedPath_getElem? _ (by omega)]
      rw [show l + 1 + r - 1 - (l - 1) = r + 1 by omega]
      simp [DecoratedLegal, hl]
    · simp [Legal, DecoratedLegal, hl]
  | right =>
    by_cases hr : 0 < r
    · rw [Legal, hsrc]
      change some (e.color l r) = some p ∧ (_ → _) ∧
        (decoratedPath (l + 1 + r) e)[l+1]? = some p.other ↔ _
      rw [decoratedPath_getElem? _ (by omega)]
      rw [show l + 1 + r - 1 - (l + 1) = r - 1 by omega]
      simp [DecoratedLegal, hr]
    · simp [Legal, DecoratedLegal, hr, Direction.target]

private theorem split_decorated_left_getElem (e : Edges background L R) (p : Stone)
    {l r i : ℕ} (dir : Direction) (hi : i < l) :
    (split (decoratedPath (l + 1 + r) e) p l dir).1[i]? = some (e.leftCell p l r dir i) := by
  have hlen : ((decoratedPath (l + 1 + r) e).take l).length = l := by
    rw [List.length_take_of_le (by simp; omega)]
  have hget : ((decoratedPath (l + 1 + r) e).take l)[i]? = some (e.color i (l + r - i)) := by
    rw [List.getElem?_take_of_lt hi, decoratedPath_getElem? _ (by omega)]
    congr 2
    omega
  cases dir with
  | left =>
    simp only [split, List.getElem?_set, hlen, hget, Edges.leftCell, true_and, eq_self]
    by_cases h : i = l - 1
    · simp [h, show l - 1 < l by omega]
    · simp [h, Ne.symm h]
  | right => simpa [split, Edges.leftCell] using hget

private theorem split_decorated_right_getElem (e : Edges background L R) (p : Stone)
    {l r j : ℕ} (dir : Direction) (hj : j < r) :
    (split (decoratedPath (l + 1 + r) e) p l dir).2[j]? = some (e.rightCell p l r dir j) := by
  have hlen : ((decoratedPath (l + 1 + r) e).drop (l + 1)).length = r := by simp
  have hget : ((decoratedPath (l + 1 + r) e).drop (l + 1))[j]? =
      some (e.color (l + 1 + j) (r - 1 - j)) := by
    rw [List.getElem?_drop, decoratedPath_getElem? _ (by omega)]
    congr 2
    omega
  cases dir with
  | left => simpa [split, Edges.rightCell] using hget
  | right =>
    simp only [split, List.getElem?_set, hlen, hget, Edges.rightCell, true_and, eq_self]
    by_cases h : j = 0
    · simp [h, show 0 < r by omega]
    · simp [h, Ne.symm h]

/-- Splitting a decorated periodic path retains the outer decorations. The new
widths need room for the recolored endpoint and any surviving old end letters. -/
theorem decorated_split (e : Edges background L R) (p : Stone) (l r : ℕ) (dir : Direction)
    {leftNear rightNear : ℕ} (hl : 0 < leftNear) (hr : 0 < rightNear)
    (hlw : R ≤ leftNear + 1) (hrw : L ≤ rightNear + 1) :
    split (decoratedPath (l + 1 + r) e) p l dir =
      (decoratedPath l (e.leftChild leftNear p l r dir),
        decoratedPath r (e.rightChild rightNear p l r dir)) := by
  obtain ⟨hL, hR⟩ := split_lengths (p := p) (d := dir)
    (show l < (decoratedPath (l + 1 + r) e).length by simp; omega)
  rw [decoratedPath_length, show l + 1 + r - (l + 1) = r by omega] at hR
  apply Prod.ext
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < l
    · rw [split_decorated_left_getElem _ _ _ hi, decoratedPath_getElem? _ hi,
        leftChild_color _ _ _ hl hlw hi]
    · rw [List.getElem?_eq_none (by simpa [hL] using hi),
        List.getElem?_eq_none (by simpa using hi)]
  · apply List.ext_getElem?
    intro j
    by_cases hj : j < r
    · rw [split_decorated_right_getElem _ _ _ hj, decoratedPath_getElem? _ hj,
        rightChild_color _ _ _ hr hrw hj]
    · rw [List.getElem?_eq_none (by simpa [hR] using hj),
        List.getElem?_eq_none (by simpa using hj)]

/-- Positive fixed widths give a family closed under taking Clobber fragments. -/
theorem decorated_fragments {n : ℕ} (e : Edges background L R) (hL : 0 < L) (hR : 0 < R)
    {p : Stone} {pair : Word × Word}
    (h : pair ∈ fragments (decoratedPath n e) p) :
    ∃ e₁ : Edges background L R, ∃ e₂ : Edges background L R,
      pair.1 = decoratedPath pair.1.length e₁ ∧ pair.2 = decoratedPath pair.2.length e₂ := by
  obtain ⟨l, hl, dir, _, rfl⟩ := mem_fragments.mp h
  have hn : n = l + 1 + (n - (l + 1)) := by simp at hl; omega
  generalize n - (l + 1) = r at hn
  subst n
  rw [decorated_split e p l r dir (leftNear := R) (rightNear := L) hR hL (by omega) (by omega)]
  exact ⟨e.leftChild R p l r dir, e.rightChild L p l r dir, by simp, by simp⟩

private theorem index_mod_add {d i : ℕ} (hd : background.length ∣ d) :
    (i + d) % background.length = i % background.length := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

private theorem Edges.color_extend_left (e : Edges background L R) {l r d : ℕ}
    (hd : background.length ∣ d) (hl : L ≤ l) : e.color (l + d) r = e.color l r := by
  simp [Edges.color, show ¬l < L by omega, show ¬l + d < L by omega, backgroundLetter,
    show e.phase.val + (l + d - L) = e.phase.val + (l - L) + d by omega, index_mod_add hd]

private theorem Edges.color_extend_right (e : Edges background L R) {l r d : ℕ}
    (hr : R ≤ r) : e.color l (r + d) = e.color l r := by
  simp [Edges.color, show ¬r < R by omega, show ¬r + d < R by omega]

private theorem legal_extend_left (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r d : ℕ} (hd : background.length ∣ d) (hl : L + 2 ≤ l) :
    DecoratedLegal e p (l + d) r dir ↔ DecoratedLegal e p l r dir := by
  have hleft : e.color (l + d - 1) (r + 1) = e.color (l - 1) (r + 1) := by
    rw [show l + d - 1 = (l - 1) + d by omega, e.color_extend_left hd (by omega)]
  have hright : e.color (l + d + 1) (r - 1) = e.color (l + 1) (r - 1) := by
    rw [show l + d + 1 = (l + 1) + d by omega, e.color_extend_left hd (by omega)]
  cases dir <;> simp [DecoratedLegal, e.color_extend_left hd (show L ≤ l by omega),
    hleft, hright, show 0 < l by omega, show 0 < l + d by omega]

private theorem legal_extend_right (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r d : ℕ} (hr : R + 2 ≤ r) :
    DecoratedLegal e p l (r + d) dir ↔ DecoratedLegal e p l r dir := by
  have hleft : e.color (l - 1) (r + d + 1) = e.color (l - 1) (r + 1) := by
    rw [show r + d + 1 = (r + 1) + d by omega, e.color_extend_right (by omega)]
  have hright : e.color (l + 1) (r + d - 1) = e.color (l + 1) (r - 1) := by
    rw [show r + d - 1 = (r - 1) + d by omega, e.color_extend_right (by omega)]
  cases dir <;> simp [DecoratedLegal, e.color_extend_right (show R ≤ r by omega),
    hleft, hright, show 0 < r by omega, show 0 < r + d by omega]

/-- Inserting a full period into the left side of a cut preserves both
fragment types and legality. -/
theorem decorated_grow_left (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r d a b : ℕ} (hd : background.length ∣ d) (hl : L + a + 2 ≤ l) :
    (DecoratedLegal e p (l + d) r dir ↔ DecoratedLegal e p l r dir) ∧
      e.leftChild a p (l + d) r dir = e.leftChild a p l r dir ∧
      e.rightChild b p (l + d) r dir = e.rightChild b p l r dir := by
  refine ⟨legal_extend_left e p dir hd (by omega), ?_, ?_⟩
  · apply Edges.ext
    · rfl
    · funext i
      have hi := i.isLt
      simp [Edges.leftChild, Edges.leftCell, Edges.color,
        show i.val ≠ l + d - 1 by omega, show i.val ≠ l - 1 by omega]
    · funext j
      have hj := j.isLt
      have hpos : l + d - 1 - j.val = l - 1 - j.val + d := by omega
      have hleft : L ≤ l - 1 - j.val := by omega
      have hR₁ : l + d + r - (l - 1 - j.val + d) = r + 1 + j.val := by omega
      have hR₂ : l + r - (l - 1 - j.val) = r + 1 + j.val := by omega
      have hcut₁ : (l - 1 - j.val + d = l + d - 1) = (j.val = 0) :=
        propext (by omega)
      have hcut₂ : (l - 1 - j.val = l - 1) = (j.val = 0) := propext (by omega)
      simp [Edges.leftChild, Edges.leftCell, hpos, hR₁, hR₂, hcut₁, hcut₂,
        e.color_extend_left hd hleft]
  · apply Edges.ext
    · apply Fin.ext
      change (e.phase.val + (l + d + 1 + b - L)) % background.length =
        (e.phase.val + (l + 1 + b - L)) % background.length
      rw [show e.phase.val + (l + d + 1 + b - L) =
        e.phase.val + (l + 1 + b - L) + d by omega, index_mod_add hd]
    · funext i
      have hs : l + d + 1 + i.val = (l + 1 + i.val) + d := by omega
      simp [Edges.rightChild, Edges.rightCell, hs,
        e.color_extend_left hd (show L ≤ l + 1 + i by omega)]
    · funext j
      have hs : l + d + 1 + (r - 1 - j.val) = (l + 1 + (r - 1 - j.val)) + d := by omega
      simp [Edges.rightChild, Edges.rightCell, hs,
        e.color_extend_left hd (show L ≤ l + 1 + (r - 1 - j.val) by omega)]

/-- Inserting cells into the right side of a cut preserves both fragment types
and legality whenever the right fragment is long enough. -/
theorem decorated_grow_right (e : Edges background L R) (p : Stone) (dir : Direction)
    {l r d a b : ℕ} (hr : R + b + 2 ≤ r) (hL : L + R ≤ r) :
    (DecoratedLegal e p l (r + d) dir ↔ DecoratedLegal e p l r dir) ∧
      e.leftChild a p l (r + d) dir = e.leftChild a p l r dir ∧
      e.rightChild b p l (r + d) dir = e.rightChild b p l r dir := by
  refine ⟨legal_extend_right e p dir (by omega), ?_, ?_⟩
  · apply Edges.ext
    · rfl
    · funext i
      simp [Edges.leftChild, Edges.leftCell, Edges.color]
    · funext j
      have hs : l + (r + d) - (l - 1 - j.val) = (l + r - (l - 1 - j.val)) + d := by omega
      simp [Edges.leftChild, Edges.leftCell, hs,
        e.color_extend_right (show R ≤ l + r - (l - 1 - j.val) by omega)]
  · apply Edges.ext
    · rfl
    · funext i
      have hi := i.isLt
      have hs : r + d - 1 - i.val = (r - 1 - i.val) + d := by omega
      simp [Edges.rightChild, Edges.rightCell, hs,
        e.color_extend_right (show R ≤ r - 1 - i.val by omega)]
    · funext j
      have hj := j.isLt
      have hs₁ : r + d - 1 - (r + d - 1 - j.val) = j.val := by omega
      have hs₂ : r - 1 - (r - 1 - j.val) = j.val := by omega
      simp [Edges.rightChild, Edges.rightCell, hs₁, hs₂, Edges.color, hj,
        show ¬ l + 1 + (r + d - 1 - j.val) < L by omega,
        show ¬ l + 1 + (r - 1 - j.val) < L by omega,
        show r + d - 1 - j.val ≠ 0 by omega, show r - 1 - j.val ≠ 0 by omega]

/-- Deleting whole periods from the interior preserves the decorated type. -/
theorem decorated_trim (e : Edges background L R) {m n suffixWidth : ℕ}
    (hL : L + suffixWidth ≤ m) (hR : R ≤ suffixWidth) (hn : m ≤ n)
    (hperiod : background.length ∣ (n - m)) :
    (decoratedPath n e).take (m - suffixWidth) ++
      (decoratedPath n e).drop (n - suffixWidth) = decoratedPath m e := by
  have htake : ((decoratedPath n e).take (m - suffixWidth)).length = m - suffixWidth := by
    rw [List.length_take_of_le (by simp; omega)]
  have hdrop : ((decoratedPath n e).drop (n - suffixWidth)).length = suffixWidth := by
    simp only [List.length_drop, decoratedPath_length]
    omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · rw [decoratedPath_getElem? e hi]
    by_cases h : i < m - suffixWidth
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h,
        decoratedPath_getElem? e (by omega),
        show n - 1 - i = m - 1 - i + (n - m) by omega,
        e.color_extend_right (show R ≤ m - 1 - i by omega)]
    · rw [List.getElem?_append_right (by omega), htake, List.getElem?_drop,
        show n - suffixWidth + (i - (m - suffixWidth)) = i + (n - m) by omega,
        decoratedPath_getElem? e (by omega),
        show n - 1 - (i + (n - m)) = m - 1 - i by omega,
        e.color_extend_left hperiod (show L ≤ i by omega)]
  · rw [List.getElem?_eq_none (by simp only [List.length_append, htake, hdrop]; omega),
      List.getElem?_eq_none (by simpa using hi)]

private noncomputable def decoratedOption (assign : Word → Game.{0}) (e : Edges background L R)
    (p : Stone) (l r : ℕ) (dir : Direction) : Game.{0} :=
  assign (decoratedPath l (e.leftChild R p l r dir)) +
    assign (decoratedPath r (e.rightChild L p l r dir))

private theorem mem_decoratedOptions {assign : Word → Game.{0}} {e : Edges background L R}
    {p : Stone} {n : ℕ} {g : Game.{0}} (hL : 0 < L) (hR : 0 < R) :
    g ∈ optionValues assign (decoratedPath n e) p ↔
      ∃ l r dir, l + 1 + r = n ∧ DecoratedLegal e p l r dir ∧
        g = decoratedOption assign e p l r dir := by
  rw [optionValues, List.mem_map]
  constructor
  · rintro ⟨pair, hp, rfl⟩
    obtain ⟨l, hl, dir, hlegal, rfl⟩ := mem_fragments.mp hp
    have hn : n = l + 1 + (n - (l + 1)) := by simp at hl; omega
    generalize n - (l + 1) = r at hn
    subst n
    rw [decorated_split e p l r dir (leftNear := R) (rightNear := L) hR hL (by omega) (by omega)]
    exact ⟨l, r, dir, rfl, (decorated_legal_iff ..).mp hlegal, rfl⟩
  · rintro ⟨l, r, dir, rfl, hlegal, rfl⟩
    refine ⟨_, mem_fragments.mpr ⟨l, ?_, dir, (decorated_legal_iff ..).mpr hlegal,
      decorated_split e p l r dir hR hL (by omega) (by omega)⟩, rfl⟩
    simp only [decoratedPath_length]
    omega

/-- Option covariance for a fixed decoration on either end of a periodic path.
Each move is transported by resizing one sufficiently long fragment. -/
theorem decorated_options_shift {T n d : ℕ} (hL : 0 < L) (hR : 0 < R)
    (hT : L + R + 2 ≤ T) (hperiod : background.length ∣ d) (hn : 2 * T + d ≤ n)
    (assign : Word → Game.{0}) (D : Game.{0})
    (hshift : ∀ m (e : Edges background L R), T ≤ m →
      assign (decoratedPath (m + d) e) = assign (decoratedPath m e) + D)
    (e : Edges background L R) (p : Stone) (g : Game.{0}) :
    g ∈ optionValues assign (decoratedPath (n + d) e) p ↔
      ∃ h ∈ optionValues assign (decoratedPath n e) p, g = h + D := by
  have growLeft {l r : ℕ} (hl : T ≤ l) (dir : Direction) :
      (DecoratedLegal e p (l + d) r dir ↔ DecoratedLegal e p l r dir) ∧
        decoratedOption assign e p (l + d) r dir = decoratedOption assign e p l r dir + D := by
    obtain ⟨hlegal, h₁, h₂⟩ := decorated_grow_left e p dir
      (l := l) (r := r) (a := R) (b := L) hperiod (hT.trans hl)
    refine ⟨hlegal, ?_⟩
    simp only [decoratedOption, h₁, h₂, hshift l _ hl]
    ac_rfl
  have growRight {l r : ℕ} (hr : T ≤ r) (dir : Direction) :
      (DecoratedLegal e p l (r + d) dir ↔ DecoratedLegal e p l r dir) ∧
        decoratedOption assign e p l (r + d) dir = decoratedOption assign e p l r dir + D := by
    obtain ⟨hlegal, h₁, h₂⟩ := decorated_grow_right e p dir
      (l := l) (r := r) (d := d) (a := R) (b := L) (by omega) (by omega)
    refine ⟨hlegal, ?_⟩
    simp only [decoratedOption, h₁, h₂, hshift r _ hr, add_assoc]
  simp only [mem_decoratedOptions hL hR]
  constructor
  · rintro ⟨l, r, dir, hlen, hlegal, rfl⟩
    by_cases h : T + d ≤ l
    · obtain ⟨he, hv⟩ := growLeft (r := r) (show T ≤ l - d by omega) dir
      rw [show l - d + d = l by omega] at he hv
      exact ⟨_, ⟨l - d, r, dir, by omega, he.mp hlegal, rfl⟩, hv⟩
    · obtain ⟨he, hv⟩ := growRight (l := l) (show T ≤ r - d by omega) dir
      rw [show r - d + d = r by omega] at he hv
      exact ⟨_, ⟨l, r - d, dir, by omega, he.mp hlegal, rfl⟩, hv⟩
  · rintro ⟨h, ⟨l, r, dir, hlen, hlegal, rfl⟩, rfl⟩
    by_cases h : T ≤ l
    · obtain ⟨he, hv⟩ := growLeft (r := r) h dir
      exact ⟨l + d, r, dir, by omega, he.mpr hlegal, hv.symm⟩
    · obtain ⟨he, hv⟩ := growRight (l := l) (show T ≤ r by omega) dir
      exact ⟨l, r + d, dir, by omega, he.mpr hlegal, hv.symm⟩

end Xxoxxo.Decorated

end
