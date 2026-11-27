/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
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
