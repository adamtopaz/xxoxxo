/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

public import Xxoxxo.Robust.Birthday
public import Xxoxxo.Robust.Clipping
public import Xxoxxo.Robust.ShortTranslation
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel
import Xxoxxo.Board.Symmetry

/-!
# Independent clipping of positive nimber-option stocks

To clip one coordinate, put every other negative stock into the anchor.
A touched stock is then a finite nimber, and an untouched stock cancels its
part of the cut translation. All other coordinates therefore leave a nimber
plus nonnegative residual stock in an exit. The dicot birthday bound makes
the exit positive when the selected coordinate reaches its cutoff.
-/

public noncomputable section

namespace Xxoxxo.Robust

open Affine Decorated Nimber
open scoped BigOperators

private theorem wsubposition_induct {P : IGame.{0} → Prop}
    (step : ∀ x, P x → ∀ p y, y ∈ x.moves p → P y)
    {x f : IGame.{0}} (hx : P x) (hf : IGame.WSubposition f x) : P f := by
  induction x using IGame.moveRecOn generalizing f with
  | ind x ih =>
    rcases IGame.wsubposition_iff_eq_or_subposition.mp hf with rfl | hg
    · exact hx
    · obtain ⟨p, y, hy, hf⟩ := IGame.subposition_iff_exists.mp hg
      exact ih p y hy (step x hx p y hy) hf

private theorem sum_follower {x y f : IGame.{0}} (hf : IGame.WSubposition f (x + y)) :
    ∃ a b, IGame.WSubposition a x ∧ IGame.WSubposition b y ∧ f = a + b := by
  apply wsubposition_induct (P := fun z ↦
    ∃ a b, IGame.WSubposition a x ∧ IGame.WSubposition b y ∧ z = a + b) _ ⟨x, y, .rfl, .rfl, rfl⟩ hf
  rintro _ ⟨a, b, ha, hb, rfl⟩ p z hz
  rw [IGame.moves_add, Set.mem_union] at hz
  obtain ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ := hz
  · exact ⟨u, b, (IGame.WSubposition.of_mem_moves hu).trans ha, hb, rfl⟩
  · exact ⟨a, v, ha, (IGame.WSubposition.of_mem_moves hv).trans hb, rfl⟩

private theorem nim_move {n : ℕ} {x : IGame.{0}} {p : Player}
    (hx : x ∈ (IGame.nim (∗n)).moves p) : ∃ m : ℕ, x = IGame.nim (∗m) := by
  obtain ⟨m, _, he⟩ := IGame.exists_moves_nim_natCast.mp ⟨x, hx, rfl⟩
  exact ⟨m, he⟩

private theorem nim_follower {n : ℕ} {x : IGame.{0}}
    (hx : IGame.WSubposition x (IGame.nim (∗n))) : ∃ m : ℕ, x = IGame.nim (∗m) := by
  apply wsubposition_induct (P := fun z ↦ ∃ m : ℕ, z = IGame.nim (∗m)) _ ⟨n, rfl⟩ hx
  rintro _ ⟨m, rfl⟩ _ y hy
  exact nim_move hy

/-- Finite nimber lists for both players' options in a stock. -/
abbrev NimStock := Player → List ℕ

namespace NimStock

private def options (S : NimStock) (p : Player) : List IGame.{0} :=
  (S p).map (fun m : ℕ ↦ IGame.nim (∗m))

private def form (S : NimStock) : IGame.{0} :=
  !{optionSet (S.options .left) | optionSet (S.options .right)}

private theorem moves_form (S : NimStock) (p : Player) :
    S.form.moves p = optionSet (S.options p) := by
  cases p
  · exact IGame.moves_left_ofSets _ _
  · exact IGame.moves_right_ofSets _ _

/-- The quotient value of the stock with the chosen finite nimber options. -/
def value (S : NimStock) : Game.{0} := Game.mk S.form

private theorem value_option (S : NimStock) (p : Player) (x : IGame.{0})
    (hx : x ∈ S.form.moves p) : ∃ η : Nimber.{0}, Game.mk x = Game.mk (IGame.nim η) := by
  rw [S.moves_form, mem_optionSet, options, List.mem_map] at hx
  obtain ⟨η, _, rfl⟩ := hx
  exact ⟨∗η, rfl⟩

private def negative (S : NimStock) : Cut :=
  ⟨(S .right).map nimValue, (S .left).map nimValue⟩

private theorem value_def (S : NimStock) :
    S.value = gameFromOptions ((S .left).map nimValue) ((S .right).map nimValue) := by
  unfold nimValue
  have h := gameFromOptions_map_mk (S.options .left) (S.options .right)
  simpa only [value, form, options, List.map_map, Function.comp_def] using h.symm

private theorem negative_value (S : NimStock) : S.negative.value = -S.value := by
  rw [S.value_def, neg_gameFromOptions]
  simp [negative, Cut.value, List.map_map, Function.comp_def]

private theorem negative_options (S : NimStock) (p : Player) :
    S.negative.options p = (S (-p)).map nimValue := by
  cases p <;> rfl

private def jumps (S : NimStock) (k : ℕ) (bound : ∀ p m, m ∈ S p → m < 2 ^ k) :
    Jumps S.negative (nimArena k) where
  next p γ := (S (-p)).attach.map (fun m ↦
    ⟨γ.val ^^^ m.val, Nat.xor_lt_two_pow γ.isLt (bound (-p) m.val m.property)⟩)
  specification p γ g := by
    rw [negative_options, List.map_map, List.mem_map]
    simp only [List.mem_attach, true_and, List.mem_map]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨nimValue m.val, ⟨m.val, m.property, rfl⟩, nimValue_xor _ _⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨⟨m, hm⟩, nimValue_xor _ _⟩

private theorem exists_bound (S : NimStock) : ∃ k : ℕ, ∀ p m, m ∈ S p → m < 2 ^ k := by
  have bounded (l : List ℕ) : ∃ k : ℕ, ∀ m ∈ l, m ≤ k := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons m l ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨max m k, fun n hn ↦ (List.mem_cons.mp hn).elim
        (fun he ↦ he ▸ le_max_left m k) (fun h ↦ (hk n h).trans (le_max_right m k))⟩
  obtain ⟨l, hl⟩ := bounded (S .left)
  obtain ⟨r, hr⟩ := bounded (S .right)
  refine ⟨max l r, ?_⟩
  intro p m hm
  have h : m ≤ max l r := by
    cases p
    · exact (hl m hm).trans (le_max_left l r)
    · exact (hr m hm).trans (le_max_right l r)
  exact h.trans_lt Nat.lt_two_pow_self

private theorem residual (S : NimStock) (positive : 0 ≤ S.value) {f : IGame.{0}}
    (hf : IGame.WSubposition f (-S.form)) :
    ∃ m : ℕ, nimValue m ≤ Game.mk f + S.value := by
  rcases IGame.wsubposition_iff_eq_or_subposition.mp hf with rfl | hh
  · exact ⟨0, by simp [value]⟩
  obtain ⟨p, g, hg, hfg⟩ := IGame.subposition_iff_exists.mp hh
  obtain ⟨q, hq, he⟩ := (IGame.exists_moves_neg (P := fun x ↦ g = x)).mp ⟨g, hg, rfl⟩
  subst g
  rw [S.moves_form, mem_optionSet, options, List.mem_map] at hq
  obtain ⟨m, _, rfl⟩ := hq
  rw [IGame.neg_nim] at hfg
  obtain ⟨j, rfl⟩ := nim_follower hfg
  refine ⟨j, ?_⟩
  change nimValue j ≤ nimValue j + S.value
  simpa only [add_zero] using add_le_add (le_refl (nimValue j)) positive

private theorem short_form (S : NimStock) : IGame.Short S.form := by
  rw [IGame.short_def]
  intro p
  rw [S.moves_form]
  refine ⟨?_, ?_⟩
  · exact ((S.options p).finite_toSet).subset (fun _ hx ↦ mem_optionSet.mp hx)
  · intro x hx
    rw [mem_optionSet, options, List.mem_map] at hx
    obtain ⟨n, _, rfl⟩ := hx
    rw [IGame.short_iff_birthday_finite, IGame.birthday_nim]
    simp

private theorem exists_nimIndex (G : ShortForm) {η : Nimber.{0}}
    (h : G.value = Game.mk (IGame.nim η)) : ∃ n : ℕ, G.value = nimValue n := by
  have hb := (Game.birthday_mk_le G.val).trans_lt (@IGame.Short.birthday_lt_omega0 G.val G.property)
  change G.value.birthday < _ at hb
  rw [h, Game.birthday_nim] at hb
  obtain ⟨n, hn⟩ := NatOrdinal.lt_omega0.mp hb
  have he : η = (∗n) := by
    rw [← NatOrdinal.of_natCast, NatOrdinal.of.eq_iff_eq] at hn
    exact Nimber.val.injective (by simpa using hn)
  refine ⟨n, ?_⟩
  rw [h, he, nimValue]

/-- Replace short nimber-valued options by their canonical finite nim heaps. -/
theorem exists_of_nim_options (D : ShortForm)
    (nim_options : ∀ p x, x ∈ D.val.moves p → ∃ η : Nimber.{0}, Game.mk x = Game.mk (IGame.nim η)) :
    ∃ S : NimStock, S.value = D.value := by
  classical
  have hex (p : Player) (x : {x // x ∈ D.moves p}) : ∃ n : ℕ, x.val.value = nimValue n := by
    obtain ⟨η, hη⟩ := nim_options p x.val.val ((ShortForm.mem_moves _ _ _).mp x.property)
    exact exists_nimIndex x.val hη
  let S : NimStock := fun p ↦ (D.moves p).attach.map (fun x ↦ (hex p x).choose)
  refine ⟨S, ?_⟩
  have map_eq (p : Player) : (S p).map nimValue = (D.moves p).map ShortForm.value := by
    rw [show S p = _ by rfl, List.map_map, ← List.attach_map_val (l := D.moves p)]
    apply List.map_congr_left
    intro x _
    exact (hex p x).choose_spec.symm
  rw [S.value_def, map_eq, map_eq, ← D.value_eq_options]

end NimStock

private theorem residual_list (S : List NimStock) (positive : ∀ d ∈ S, 0 ≤ d.value)
    {f : IGame.{0}} (hf : IGame.WSubposition f (S.map (fun d ↦ -d.form)).sum) :
    ∃ m : ℕ, nimValue m ≤ Game.mk f + (S.map NimStock.value).sum := by
  induction S generalizing f with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hf ⊢
    have he : f = 0 := by
      rcases IGame.wsubposition_iff_eq_or_subposition.mp hf with h | h
      · exact h
      · obtain ⟨p, x, hx, _⟩ := IGame.subposition_iff_exists.mp h
        simp at hx
    exact ⟨0, by simp [he]⟩
  | cons d S ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := sum_follower (by
      simpa only [List.map_cons, List.sum_cons] using hf)
    obtain ⟨m, hm⟩ := d.residual (positive d (by simp)) ha
    obtain ⟨n, hn⟩ := ih (fun e he ↦ positive e (List.mem_cons_of_mem _ he)) hb
    refine ⟨m ^^^ n, ?_⟩
    rw [nimValue_xor, Game.mk_add, List.map_cons, List.sum_cons]
    convert add_le_add hm hn using 1
    abel

private def otherReserve (S : List NimStock) : ShortForm :=
  ⟨(S.map (fun d ↦ -d.form)).sum, by
    induction S with
    | nil => simp
    | cons d S ih =>
      simp only [List.map_cons, List.sum_cons]
      exact @IGame.Short.add _ _ (@IGame.Short.neg _ d.short_form) ih⟩

private theorem shortArena_reachable {a f : ShortForm} (h : ArenaReachable shortArena a f) :
    IGame.WSubposition f.val a.val := by
  induction h with
  | refl => exact .rfl
  | tail _ hg ih =>
    obtain ⟨p, hp⟩ := hg
    exact (IGame.WSubposition.of_mem_moves ((ShortForm.mem_moves _ _ _).mp hp)).trans ih

private theorem shortCut_options (L R : List ShortForm) :
    (shortCut L R).left ++ (shortCut L R).right = (L ++ R).map ShortForm.value := by
  simp [shortCut, List.map_append]

private theorem stock_values (S : List NimStock) :
    (otherReserve S).value = -(S.map NimStock.value).sum := by
  induction S with
  | nil => simp [otherReserve, ShortForm.value]
  | cons d S ih =>
    change Game.mk (-d.form + (otherReserve S).val) = -(d.value + (S.map NimStock.value).sum)
    rw [Game.mk_add, Game.mk_neg,
      show Game.mk (otherReserve S).val = (otherReserve S).value from rfl,
      ih, NimStock.value, neg_add]

private def shiftWins (A : ShortForm) (L R : List ShortForm) (s : Game.{0})
    (turn : Player) : Prop :=
  Wins .left turn (((shortCut L R).translate s).value - (A.value + s))

private theorem wins_one_coordinate (A : ShortForm) (L R : List ShortForm)
    (anchor_dicot : IGame.Dicotic A.val) (option_dicot : ∀ q ∈ L ++ R, IGame.Dicotic q.val)
    (left_options : L ≠ []) (b : ℕ)
    (birthday : ∀ q ∈ L ++ R, ∀ F, IGame.WSubposition F A.neg.val →
      (q.val + F).birthday ≤ (b : NatOrdinal.{0}))
    (D : NimStock) (positive : 0 < D.value)
    (S : List NimStock) (other_positive : ∀ d ∈ S, 0 ≤ d.value)
    (n : ℕ) (turn : Player) :
    shiftWins A L R ((S.map NimStock.value).sum + n • D.value) turn ↔
    shiftWins A L R ((S.map NimStock.value).sum + min n (b + 2) • D.value) turn := by
  by_cases hn : n ≤ b + 2
  · rw [min_eq_left hn]
  obtain ⟨k, hk⟩ := D.exists_bound
  let C := (S.map NimStock.value).sum
  let Q := (shortCut L R).translate C
  let a : ShortForm := ⟨A.neg.val + (otherReserve S).val,
    @IGame.Short.add _ _ A.neg.property (otherReserve S).property⟩
  have hA : shortArena.value a = -A.value - C := by
    change Game.mk (A.neg.val + (otherReserve S).val) = _
    rw [Game.mk_add, show Game.mk A.neg.val = A.neg.value from rfl, ShortForm.value_neg,
      show Game.mk (otherReserve S).val = (otherReserve S).value from rfl, stock_values,
      sub_eq_add_neg]
  have hx : Q.left ≠ [] := by
    simpa [Q, Cut.translate, shortCut] using left_options
  let zero : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos _⟩
  have hz : (nimArena k).value zero = 0 := nimValue_zero
  have touch (f : ShortForm) (hf : ArenaReachable shortArena a f) (q : Game.{0})
      (hq : q ∈ Q.left ++ Q.right) (γ : Fin (2 ^ k)) :
      0 < q + shortArena.value f + (b + 2) • D.value + (nimArena k).value γ := by
    have hh := shortArena_reachable hf
    obtain ⟨F, B, hF, hB, he⟩ := sum_follower hh
    obtain ⟨m, hmn⟩ := residual_list S other_positive hB
    have hq' : q ∈ ((L ++ R).map (fun x : ShortForm ↦ x.value + C)) := by
      simpa [Q, Cut.translate, shortCut_options, ← List.map_append, List.map_map,
        Function.comp_def] using hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
    have df : IGame.Dicotic F := by
      have : IGame.Dicotic A.val := anchor_dicot
      exact @IGame.Dicotic.wsubposition _ _ (@IGame.Dicotic.neg _ anchor_dicot) hF
    have dr : IGame.Dicotic r.val := option_dicot r hr
    have dsum : IGame.Dicotic (r.val + F) := IGame.Dicotic.add _ _
    have hpos := dicot_nimber_stock_pos D.form (r.val + F) positive D.value_option
      dsum b (birthday r hr F hF) (∗(m ^^^ γ.val))
    change 0 < (b + 2) • D.value + Game.mk (r.val + F) + nimValue (m ^^^ γ.val) at hpos
    change 0 < r.value + C + Game.mk f.val + (b + 2) • D.value + nimValue γ.val
    rw [he, Game.mk_add]
    rw [Game.mk_add, nimValue_xor] at hpos
    change 0 < (b + 2) • D.value + (r.value + Game.mk F) +
      (nimValue m + nimValue γ.val) at hpos
    apply hpos.trans_le
    change nimValue m ≤ Game.mk B + C at hmn
    have hm := add_le_add (add_le_add
      (le_refl ((b + 2) • D.value + (r.value + Game.mk F))) hmn) (le_refl (nimValue γ.val))
    convert hm using 1 <;> abel
  have h := translated_wins_iff_of_positive_exits (D.jumps k hk) D.negative_value
    positive.le hx zero hz touch (n := n) (n' := min n (b + 2)) (by omega) (by omega) turn
  simp only [hA, Q, Cut.translate_add] at h
  unfold shiftWins
  have normalize (j : ℕ) :
      ((shortCut L R).translate (C + j • D.value)).value + (-A.value - C) - j • D.value =
        ((shortCut L R).translate (C + j • D.value)).value -
          (A.value + (C + j • D.value)) := by
    abel
  rwa [normalize, normalize] at h

private def expandStocks (items : List (NimStock × ℕ)) : List NimStock :=
  items.flatMap (fun item ↦ List.replicate item.2 item.1)

private theorem expanded_sum (items : List (NimStock × ℕ)) :
    ((expandStocks items).map NimStock.value).sum =
      (items.map (fun item ↦ item.2 • item.1.value)).sum := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simpa only [expandStocks, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, List.map_cons, List.sum_cons] using
      congrArg (item.2 • item.1.value + ·) ih

private theorem mem_expandStocks {items : List (NimStock × ℕ)} {s : NimStock}
    (hs : s ∈ expandStocks items) : ∃ item ∈ items, item.1 = s := by
  obtain ⟨item, hi, hrep⟩ := List.mem_flatMap.mp hs
  exact ⟨item, hi, (List.mem_replicate.mp hrep).2.symm⟩

private theorem wins_clip_list (A : ShortForm) (L R : List ShortForm)
    (anchor_dicot : IGame.Dicotic A.val) (option_dicot : ∀ q ∈ L ++ R, IGame.Dicotic q.val)
    (left_options : L ≠ []) (b : ℕ)
    (birthday : ∀ q ∈ L ++ R, ∀ F, IGame.WSubposition F A.neg.val →
      (q.val + F).birthday ≤ (b : NatOrdinal.{0}))
    (items : List (NimStock × ℕ)) (positive : ∀ d ∈ items, 0 < d.1.value)
    (extras : List NimStock) (other_positive : ∀ d ∈ extras, 0 ≤ d.value) (turn : Player) :
    shiftWins A L R ((extras.map NimStock.value).sum +
      (items.map (fun item ↦ item.2 • item.1.value)).sum) turn ↔
    shiftWins A L R ((extras.map NimStock.value).sum +
      (items.map (fun item ↦ min item.2 (b + 2) • item.1.value)).sum) turn := by
  induction items generalizing extras with
  | nil => rfl
  | cons item items ih =>
    let tail := expandStocks items
    have hp (d : NimStock × ℕ) (hd : d ∈ items) : 0 < d.1.value :=
      positive d (List.mem_cons_of_mem _ hd)
    have headPos := positive item List.mem_cons_self
    have extPos (d : NimStock) (hd : d ∈ extras ++ tail) : 0 ≤ d.value := by
      rcases List.mem_append.mp hd with he | ht
      · exact other_positive d he
      · obtain ⟨di, hi, rfl⟩ := mem_expandStocks ht
        exact (hp di hi).le
    have h₁ := wins_one_coordinate A L R anchor_dicot option_dicot left_options b birthday
      item.1 headPos (extras ++ tail) extPos item.2 turn
    let newExtras := extras ++ List.replicate (min item.2 (b + 2)) item.1
    have newPos (d : NimStock) (hd : d ∈ newExtras) : 0 ≤ d.value := by
      rcases List.mem_append.mp hd with he | hr
      · exact other_positive d he
      · have he := (List.mem_replicate.mp hr).2
        subst d
        exact headPos.le
    have h₂ := ih hp newExtras newPos
    simp only [List.map_append, List.sum_append, tail, expanded_sum] at h₁
    simp only [newExtras, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate] at h₂
    rw [add_right_comm _ _ (item.2 • item.1.value),
      add_right_comm _ _ (min item.2 (b + 2) • item.1.value)] at h₁
    simpa only [List.map_cons, List.sum_cons, add_assoc] using h₁.trans h₂

/-- Each positive stock multiplicity can be clipped at `b + 2`, where `b` bounds the
birthdays of the cut options plus any follower of the negative dicot anchor.
The result holds for both starting conventions. -/
theorem dicot_vector_clip {I : Type*} (A : ShortForm) (L R : List ShortForm)
    (anchor_dicot : IGame.Dicotic A.val) (option_dicot : ∀ q ∈ L ++ R, IGame.Dicotic q.val)
    (left_options : L ≠ []) (b : ℕ)
    (birthday : ∀ q ∈ L ++ R, ∀ F, IGame.WSubposition F A.neg.val →
      (q.val + F).birthday ≤ (b : NatOrdinal.{0}))
    (D : I → ShortForm) (positive : ∀ i, 0 < (D i).value)
    (nim_options : ∀ i p x, x ∈ (D i).val.moves p →
      ∃ η : Nimber.{0}, Game.mk x = Game.mk (IGame.nim η))
    (kinds : List I) (count : I → ℕ) (turn : Player) :
    let s := (kinds.map (fun i ↦ count i • (D i).value)).sum
    let t := (kinds.map (fun i ↦ min (count i) (b + 2) • (D i).value)).sum
    Wins .left turn (((shortCut L R).translate s).value - (A.value + s)) ↔
      Wins .left turn (((shortCut L R).translate t).value - (A.value + t)) := by
  classical
  choose S stock_eq using fun i ↦ NimStock.exists_of_nim_options (D i) (nim_options i)
  have hstock (p : NimStock × ℕ) (hp : p ∈ kinds.map (fun i ↦ (S i, count i))) :
      0 < p.1.value := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simpa only [stock_eq] using positive i
  have h := wins_clip_list A L R anchor_dicot option_dicot left_options b birthday
    (kinds.map (fun i ↦ (S i, count i))) hstock [] (by simp) turn
  simpa only [shiftWins, List.map_nil, List.sum_nil, zero_add,
    List.map_map, Function.comp_def, stock_eq] using h

/-- Shortness supplies a common birthday bound for all cut options and anchor followers. -/
theorem exists_exit_birthday_bound (A : ShortForm) (L R : List ShortForm) :
    ∃ b : ℕ, ∀ q ∈ L ++ R, ∀ F, IGame.WSubposition F A.neg.val →
      (q.val + F).birthday ≤ (b : NatOrdinal.{0}) := by
  have hform (g : ShortForm) : ∃ n : ℕ, g.val.birthday = n :=
    NatOrdinal.lt_omega0.mp (@IGame.Short.birthday_lt_omega0 g.val g.property)
  have hlist (l : List ShortForm) : ∃ n : ℕ, ∀ q ∈ l, q.val.birthday ≤ (n : NatOrdinal.{0}) := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons q l ih =>
      obtain ⟨m, hm⟩ := hform q
      obtain ⟨n, hn⟩ := ih
      refine ⟨max m n, fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hm]
        exact_mod_cast le_max_left m n
      · exact (hn g hg).trans (by exact_mod_cast le_max_right m n)
  obtain ⟨a, ha⟩ := hform A.neg
  obtain ⟨q, hq⟩ := hlist (L ++ R)
  refine ⟨q + a, fun r hr F hf ↦ ?_⟩
  have hf' := IGame.birthday_le_of_wsubposition hf
  rw [ha] at hf'
  rw [IGame.birthday_add, Nat.cast_add]
  exact add_le_add (hq r hr) hf'

/-- Universal testing of any predicate on the two comparison flags reduces to the finite
cube of multiplicities through `b + 2`. This includes both orders and equality. -/
theorem dicot_vector_finite_tests {I : Type*} [Fintype I] (A : ShortForm) (L R : List ShortForm)
    (anchor_dicot : IGame.Dicotic A.val) (option_dicot : ∀ q ∈ L ++ R, IGame.Dicotic q.val)
    (left_options : L ≠ []) (b : ℕ)
    (birthday : ∀ q ∈ L ++ R, ∀ F, IGame.WSubposition F A.neg.val →
      (q.val + F).birthday ≤ (b : NatOrdinal.{0}))
    (D : I → ShortForm) (positive : ∀ i, 0 < (D i).value)
    (nim_options : ∀ i p x, x ∈ (D i).val.moves p →
      ∃ η : Nimber.{0}, Game.mk x = Game.mk (IGame.nim η))
    (test : (Player → Bool) → Prop) :
    let flags (count : I → ℕ) (turn : Player) :=
      let s : Game.{0} := ∑ i, count i • (D i).value
      leftFlag turn (((shortCut L R).translate s).value - (A.value + s))
    (∀ count, test (flags count)) ↔
      (∀ count : I → Fin (b + 3), test (flags (fun i ↦ count i))) := by
  classical
  intro flags
  refine ⟨fun h count ↦ h (fun i ↦ count i), fun h count ↦ ?_⟩
  let clipped (i : I) : Fin (b + 3) := ⟨min (count i) (b + 2), by omega⟩
  have hclip : flags count = flags (fun i ↦ (clipped i).val) := by
    funext turn
    have hw := dicot_vector_clip A L R anchor_dicot option_dicot left_options b birthday
      D positive nim_options Finset.univ.toList count turn
    simp only [Finset.sum_map_toList] at hw
    have hf : flags count turn = true ↔ flags (fun i ↦ (clipped i).val) turn = true := by
      simpa only [flags, clipped, leftFlag_true] using hw
    cases h₁ : flags count turn <;> cases h₂ : flags (fun i ↦ (clipped i).val) turn <;> simp_all
  rw [hclip]
  exact h clipped

end Xxoxxo.Robust

end
