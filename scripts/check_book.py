#!/usr/bin/env python3
"""Check the rendered book's local links, anchors, assets, and mathematical formulas."""

import json
import subprocess
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.base = ""
        self.ids = set()
        self.links = []
        self.formulas = []
        self.in_formula = False
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if attrs.get("id"):
            self.ids.add(attrs["id"])
        if tag == "base":
            self.base = attrs.get("href") or ""
        else:
            self.links.extend(attrs[key] for key in ("href", "src") if attrs.get(key))
        if tag == "code" and "math" in (attrs.get("class") or "").split():
            self.in_formula = True
            self.formulas.append("")

    def handle_data(self, data):
        if self.in_formula:
            self.formulas[-1] += data

    def handle_endtag(self, tag):
        if tag == "code":
            self.in_formula = False


def check_links(root, pages):
    origin = "https://example.org"
    prefix = "/xxoxxo/"
    for path, page in pages.items():
        url = origin + prefix + path.relative_to(root).as_posix()
        base = urljoin(url, page.base)
        for link in page.links:
            target = urlsplit(urljoin(base, link))
            if target.netloc != "example.org" or target.scheme != "https":
                continue
            if not target.path.startswith(prefix):
                raise ValueError(f"{path}: {link!r} escapes the Pages site")
            local = root / unquote(target.path.removeprefix(prefix))
            if local.is_dir():
                local = local / "index.html"
            if not local.is_file():
                raise ValueError(f"{path}: {link!r} points to a missing file")
            if local in pages and target.fragment and unquote(target.fragment) not in pages[local].ids:
                raise ValueError(f"{path}: {link!r} points to a missing anchor")


def check_math(root, pages):
    formulas = [(str(page.path.relative_to(root)), tex) for page in pages for tex in page.formulas]
    katex = root / "-verso-data/katex/katex.js"
    # Use the same KaTeX bundle as the reader's browser, with parse errors enabled.
    script = """
const katex = require(process.argv[1]);
const formulas = JSON.parse(require("fs").readFileSync(0, "utf8"));
for (const [page, tex] of formulas) {
  try { katex.renderToString(tex, {throwOnError: true}); }
  catch (error) { console.error(page, tex, error.message); process.exitCode = 1; }
}
"""
    subprocess.run(["node", "-e", script, str(katex)], input=json.dumps(formulas),
                   text=True, check=True)
    return len(formulas)


def main():
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "_out/html-multi").resolve()
    if not (root / "index.html").is_file():
        raise SystemExit(f"Missing book at {root}")
    pages = {path: Page(path) for path in root.rglob("*.html")}
    check_links(root, pages)
    count = check_math(root, pages.values())
    print(f"Checked links on {len(pages)} pages and parsed {count} formulas.")


if __name__ == "__main__":
    main()
