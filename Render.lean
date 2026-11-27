import Book

/-! Render the Verso proof with `lake run versoMain Render.lean --output _out`. -/

open Verso.Genre Manual
open Lean Verso.Output Html

def main := manualMain (%doc Book) (config := {
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  sourceLink := some "https://github.com/adamtopaz/xxoxxo"
  logoLink := some "./"
  extraFilesHtml := [("Book/reader.css", "reader.css")]
  extraHead := #[html%{<link rel="stylesheet" href="reader.css"/>}]
})
