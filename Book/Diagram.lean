/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import VersoManual
import Xxoxxo.Board.Words

/-!
# The first few boards

The keyboard-accessible figure for the statement of the conjecture displays the
ordinary concatenated word and the value given by the theorem. The alternatives are rendered
at build time so that the figure also works with JavaScript disabled. A second figure illustrates
the two ways to extend a board around a capture, using examples of the formal move predicate.
-/

open Lean Verso Doc Elab
open Verso.Genre Manual
open Verso.Output Html

namespace Book

private def boardExample (t : Nat) : Html := Id.run do
  let label := s!"copies-{t}"
  let checked := if t == 2 then #[("checked", "checked")] else #[]
  let word := String.join (List.replicate t "xxo")
  let stones := word.toList.map fun stone =>
    html%{<span class={if stone == 'x' then "stone black" else "stone white"}>{toString stone}</span>}
  let k := (t + 1) / 2
  let value := if k == 0 then "0" else if k == 1 then "↑" else s!"{k}↑"
  let description := if t == 0 then "Empty path" else word
  return html%{
    <input type="radio" name="copies" id={label} {...checked} />
    <label for={label}>{toString t}</label>
    <div class="board-panel">
      <div class="stone-line" role="img" aria-label={description}>
        {if t == 0 then html%{<span class="empty-path">{"Empty path"}</span>}
         else .seq stones.toArray}
      </div>
      <div class="board-reading">{"Game value"}<strong>{value}</strong></div>
    </div>
  }

block_extension Block.firstBoards where
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some <| fun _ _ _ _ _ => pure <| html%{
    <fieldset class="board-figure">
      <legend>{"Copies of xxo"}</legend>
      <div class="board-controls">{(List.range 7).toArray.map boardExample}</div>
    </fieldset>}

/-- Display the sequence of values on the first seven boards. -/
@[directive] meta def firstBoards : DirectiveExpanderOf Unit
  | (), _ => ``(Verso.Doc.Block.other Block.firstBoards #[])

open Xxoxxo in
private def cutRow (label : String) (n i : Nat)
    (_ : Legal (family n ⟨1, .x, .o⟩) .x i .right) : Html :=
  let r := n - i - 1
  let style := s!"grid-template-columns: {i}fr 1fr {r}fr; width: {100 * n / 68}%"
  html%{
    <div class="cut-row">
      <span class="cut-label">{label}</span>
      <div class="cut-track" style={style}>
        <span class="cut-left">{s!"{i} cells"}</span>
        <span class="cut-gap" aria-label="vacated cell">{"·"}</span>
        <span class="cut-right">{s!"{r} cells"}</span>
      </div>
    </div>}

block_extension Block.resizedCapture where
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some <| fun _ _ _ _ _ => pure <| html%{
    <figure class="cut-figure">
      {cutRow "Original" 62 31 (by decide)}
      {cutRow "Grow the left" 68 37 (by decide)}
      {cutRow "Grow the right" 68 31 (by decide)}
      <figcaption>{"Fragment lengths after a rightward capture. The dot marks its source."}</figcaption>
    </figure>}

/-- Visualize both legal extensions of the same cut on a 62-cell board. -/
@[directive] meta def resizedCapture : DirectiveExpanderOf Unit
  | (), _ => ``(Verso.Doc.Block.other Block.resizedCapture #[])

end Book
