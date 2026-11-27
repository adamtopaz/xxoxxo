import VersoManual

/-!
# The first few boards

A keyboard-accessible figure for the statement of the conjecture. Each setting displays the
ordinary concatenated word and the value given by the theorem. The alternatives are rendered
at build time so that the figure also works with JavaScript disabled.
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

end Book
