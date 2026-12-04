#!/bin/sh
# Builds every document of revision 2 into papers/build/.  Run from papers/.
# Papers A-M are in their own directories (paper E in variation/, paper M in annulus/),
# the notes in notes/ and the reports in reports/.
#
# Papers K (oddcount), B (trapezoids), G (scales), D (parity) and C (gap) cite each
# other's theorem numbers through the package xr-hyper, with one prefix per document
# (K-, B-, G-, D-, C-; macros \extK, \extB, \extG, \extD, \extC): oddcount.tex reads
# build/trapezoids.aux and parity.aux; trapezoids.tex reads oddcount.aux, gap.aux,
# parity.aux and scales.aux; scales.tex reads oddcount.aux, trapezoids.aux, gap.aux and
# parity.aux; parity.tex reads oddcount.aux, trapezoids.aux, gap.aux and scales.aux;
# gap.tex reads trapezoids.aux, parity.aux and scales.aux.  tectonic deletes the .aux
# files unless it is run with --keep-intermediates, so these five documents are built
# with that option, in the order K, B, G, D, C, K, B, G, D, C:
#   pass 1 of K  writes oddcount.aux (its references to B and D are still undefined);
#   pass 1 of B  reads it, so its references to K are correct, writes trapezoids.aux
#                (its references to C, D and G are still undefined);
#   pass 1 of G  reads both, so its references to K and B are correct, writes scales.aux;
#   pass 1 of D  reads these, so its references to K, B and G are correct, writes parity.aux;
#   pass 1 of C  reads all of them, so C is already correct, and writes gap.aux;
#   pass 2 of K  reads trapezoids.aux and parity.aux, so K is correct;
#   pass 2 of B  reads gap.aux, parity.aux and scales.aux, so B is correct;
#   pass 2 of G  reads gap.aux and parity.aux, so G is correct;
#   pass 2 of D  reads gap.aux, so D is correct;
#   pass 2 of C  is a check.
# The order follows the dependencies of the proofs (B uses K; G uses B; D uses K, B
# and G; C uses B and G; K uses none of them, it cites B and D for notation and
# pointers only) and so leaves the fewest undefined references after pass 1.  Every .aux written
# in pass 1 already has the final numbers of its own document, because the numbers of
# one paper do not depend on those of the others (a cited number is text inside a
# line); so two passes each are enough, and the build fails below if a reference is
# undefined.  The intermediates (.aux, .log, .out, .toc) stay in build/, which is not
# tracked.  The other documents do not use xr.
set -e
mkdir -p build
for f in small/small annulus/annulus notes/polygons/polygons \
         notes/stability/stability notes/gridcurves/gridcurves variation/variation spirals/spirals nosquare/nosquare beads/beads onepoint/onepoint profile/profile reports/structure/structure reports/routes/routes \
         reports/literature/literature reports/computations/computations; do
  (cd "$(dirname $f)" && tectonic --outdir "$OLDPWD/build" "$(basename $f).tex")
done
for f in oddcount/oddcount trapezoids/trapezoids scales/scales parity/parity gap/gap \
         oddcount/oddcount trapezoids/trapezoids scales/scales parity/parity gap/gap; do
  (cd "$(dirname $f)" && tectonic --keep-intermediates --keep-logs --outdir "$OLDPWD/build" "$(basename $f).tex")
done
for d in oddcount trapezoids scales parity gap; do
  if grep -q "There were undefined references" "build/$d.log"; then
    echo "build.sh: undefined references in $d (see build/$d.log)" >&2
    exit 1
  fi
done

# Checksums of the built PDFs, kept with the sources (common/SHA256SUMS; sha256sum format,
# sorted by file name).  Lines of common/sha256-fixed.txt are carried over unchanged.
{ (cd build && sha256sum ./*.pdf | sed 's|  \./|  |'); cat common/sha256-fixed.txt; } \
  | sort -k2 > common/SHA256SUMS

# Page counts in the table of ../README.md, taken from the PDFs just built: in every table row
# that names a source directory (`papers/...`), the third column is replaced by the page count
# of build/<last path component>.pdf.
awk -F'|' -v OFS='|' '
  /^\| / && match($0, /`papers\/[A-Za-z\/]+`/) {
    d = substr($0, RSTART + 8, RLENGTH - 9); n = split(d, a, "/"); pdf = "build/" a[n] ".pdf"
    cmd = "pdfinfo " pdf " 2>/dev/null | awk \"/^Pages:/{print \\$2}\""
    p = ""; cmd | getline p; close(cmd)
    if (p != "") $4 = " " p " "
  }
  { print }' ../README.md > ../README.md.tmp && mv ../README.md.tmp ../README.md

# The PDFs kept in the repository (papers/pdf/), refreshed from this build.
mkdir -p pdf && cp build/*.pdf pdf/
