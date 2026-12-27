#!/bin/sh
# Rebuild the article from local TeX and figure data.
set -eu
cd "$(dirname "$0")"
umask 077
mkdir -p .work/build .work/tmp .work/tex-var .work/tex-config
export TMPDIR="$PWD/.work/tmp" TEXMFVAR="$PWD/.work/tex-var"
export TEXMFCONFIG="$PWD/.work/tex-config"
export TEXINPUTS="src:"
export TZ=UTC SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
    if ! pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        -file-line-error -recorder -output-directory=.work/build src/paper.tex \
        > ".work/build/pass-$pass.txt"; then
        tail -45 ".work/build/pass-$pass.txt"
        exit 1
    fi
done
if grep -E '(^!|^Overfull|^Underfull|undefined|Warning:|warning \(|Rerun to get|^Missing character|has been referenced but does not exist)' .work/build/paper.log; then
    echo "Unresolved diagnostics in .work/build/paper.log" >&2
    exit 1
fi
cp .work/build/paper.pdf .work/build/complete.pdf
mv .work/build/complete.pdf paper.pdf
grep 'Output written' .work/build/paper.log
