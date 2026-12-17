#!/usr/bin/env bash
# Run from the repository root. Both source files are self-contained.
set -euo pipefail
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --update-pdfs ) ]]; then
  echo "Usage: bash scripts/build-docs.sh [--update-pdfs]" >&2
  exit 2
fi

# Keep the font cache writable even with a read-only home directory.
export TEXMFVAR="$PWD/build/texmf-var"
export TEXMFCACHE="$TEXMFVAR"
mkdir -p "$TEXMFVAR"

# Both documents compile independently. Check the four theorem environments
# and the condition on pairs (1.5), which the guide explains after Theorem 1.4.
extract_theorems() {
  awk '
    /^\\begin\{theorem\}/ { copying = 1 }
    copying { print }
    /^\\end\{theorem\}/ { copying = 0; if (++count == 4) exit }
    END { if (count != 4) exit 1 }
  ' "$1"
  sed -n '/^\\begin{equation}\\label{eq:pre}/,/^\\end{equation}/p' "$1"
}
extract_theorems docs/entropy-and-hyperbolicity-real-powers.tex > build/paper-theorems.tex
extract_theorems docs/reading-the-lean-statements.tex > build/guide-theorems.tex
diff -u build/paper-theorems.tex build/guide-theorems.tex

flags=(-norc -g -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -outdir=build)
latexmk "${flags[@]}" -pdf docs/entropy-and-hyperbolicity-real-powers.tex
latexmk "${flags[@]}" -lualatex docs/reading-the-lean-statements.tex

# Only inspect the last pass. Earlier passes have unresolved cross-references.
documents=(entropy-and-hyperbolicity-real-powers reading-the-lean-statements)
for name in "${documents[@]}"; do
  test -s "build/$name.pdf"
  test -s "build/$name.log"
  # The fallback EC bitmap fonts corrupt ligatures when a reader copies
  # text from the paper. Require scalable fonts in both documents.
  pdffonts "build/$name.pdf" > "build/$name.fonts"
  if grep -E 'Type[[:space:]]+3[[:space:]]' "build/$name.fonts"; then
    echo "Found Type 3 fonts in $name. Check the full cm-super installation." >&2
    exit 1
  fi
  if grep -Ei 'undefined (references|citations)|multiply[- ]defined|Missing character:|Rerun to get cross-references right|Warning: (Reference|Citation).*undefined' "build/$name.log"; then
    echo "Please check the final LaTeX log for $name." >&2
    exit 1
  fi
done

# Compare all the text of the four uninterrupted blocks in the PDF
# with the Lean file. Poppler infers spacing from glyph positions, so
# normalize indentation and spaces between consecutive tokens.
pdftotext -layout build/reading-the-lean-statements.pdf build/guide.txt
extract_statements() {
  awk '
    /^[[:space:]]*def Theorem1_[1-4] : Prop :=/ { copying = 1; count++ }
    NF == 0 { copying = 0 }
    copying { $1 = $1; print }
    END { if (count != 4) exit 1 }
  ' "$1"
}
extract_statements EntropyRealPowers/Statements.lean > build/source-statements.txt
extract_statements build/guide.txt > build/pdf-statements.txt
diff -u build/source-statements.txt build/pdf-statements.txt

# Update the tracked copies only after both documents pass every check.
if [[ ${1:-} == --update-pdfs ]]; then
  mkdir -p docs/pdf
  for name in "${documents[@]}"; do
    cp "build/$name.pdf" "docs/pdf/$name.pdf"
  done
fi
