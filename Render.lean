/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
import Book

/-! Render the Verso proof with `lake run versoMain Render.lean --output _out`. -/

open Verso.Genre Manual
open Lean Verso.Output Html

/-- Preserve published chapter URLs when an edition groups their contents into paper sections.
The resolved Verso anchor tracks the section even when its displayed title changes. -/
private def preserveChapterLinks : ExtraStep := fun mode cfg state book => do
  let .multi := mode | return
  for chapter in book.subParts do
    for part in chapter.subParts do
      let some file := part.metadata.bind (·.file) | continue
      let some tag := part.metadata.bind (·.tag) | continue
      let .ok dst := state.resolveDomainObject sectionDomain tag
        | throw <| IO.userError s!"Unresolved chapter tag {tag}"
      if dst.path == #[file] then continue
      let url := Verso.Multi.Path.relativize #[file] dst.link
      let html := html%{
        <html lang="en"><head><meta charset="utf-8"/>
          <title>{part.titleString}</title>
          <meta http-equiv="refresh" content={"0; url=" ++ url}/>
          <link rel="canonical" href={url}/>
        </head><body><p><a href={url}>{part.titleString}</a></p></body></html>}
      let dir := cfg.destination / "html-multi" / file
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / "index.html") (Html.doctype ++ html.render)

def main := manualMain (%doc Book) (config := {
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  sourceLink := some "https://github.com/adamtopaz/xxoxxo"
  logoLink := some "./"
  extraFilesHtml := [("Book/reader.css", "reader.css")]
  extraHead := #[html%{<link rel="stylesheet" href="reader.css"/>}]
}) (extraSteps := [preserveChapterLinks])
