#!/bin/sh
# Reruns the certificates of the main part of the paper and compares each output with the
# committed result file.  Prints IDENTICAL or DIFFERS per file; exit code 1 if any differs.
#
#   cargo build --release --manifest-path rust/Cargo.toml
#   ./reproduce.sh [B]        B = directory of the binaries, default rust/target/release
#
# Statements: Theorems hub:H and hub:P, Proposition prop:constant, Proposition nb:25, and the
# rows of Table tab:gap that the main part cites (integer 41-gon, the two long-arm polygons,
# H(135), H(1000), P(40), P(5000)).  The commands for all other cited files are in REPRODUCE.md.
# Every output begins with the validation block of its program; a failed validation makes the
# program exit with code 1, and the file is then reported as DIFFERS.
# Total time about 15 minutes (one process at a time; quasi_prod_K2best_best takes about 11
# minutes, the 26-gon about 70 s).
cd "$(dirname "$0")" || exit 2
B=${1:-rust/target/release}
TMP=$(mktemp -d) || exit 2
trap 'rm -rf "$TMP"' EXIT
bad=0
n=0

# check FILE COMMAND...   the output of the command must be byte-identical to FILE
check() {
  file=$1
  shift
  n=$((n + 1))
  if "$@" > "$TMP/out.txt" 2> "$TMP/err.txt" && cmp -s "$TMP/out.txt" "$file"; then
    echo "IDENTICAL  $file"
  else
    echo "DIFFERS    $file"
    bad=$((bad + 1))
  fi
}
# polygon of a table row: the line of results/gap/polygons.list with this name
row() { awk -F'\t' -v n="$1" '$1 == n { print $2; exit }' results/gap/polygons.list; }

for p in hubproof gapx sqrt2n figgap; do
  [ -x "$B/$p" ] || { echo "missing binary $B/$p: run cargo build --release --manifest-path rust/Cargo.toml"; exit 2; }
done

# Theorem hub:H
check results/hubproof/H_all_m_from28.txt "$B/hubproof" data/hub16.txt 28 0,6,11,11
check results/hubproof/H_all_m.txt "$B/hubproof" data/hub16.txt 135 0,6,11,11 --scan
# Theorem hub:P
check results/hubproof/P_all_m_from6.txt "$B/hubproof" data/rooms13.txt 6 1,5,8,10
check results/hubproof/P_all_m.txt "$B/hubproof" data/rooms13.txt 171 1,5,8,10 --scan
# Proposition prop:constant (and the first row of Table tab:gap)
check results/gap/descent_41_fine.txt "$B/gapx" --file results/gap/descent_41.poly --name "integer 41-gon, eps 1/100000" --eps 1/100000 --rho-eps 1/100000
check results/attack2/proved_F51_descent_from_41gon.txt "$B/gapx" --file results/gap/descent_41.poly --name F51_descent_from_41gon --eps 1/1000 --rho-eps 1/100000
check results/gap/descent_41_closer_pair_repro.txt "$B/gapx" --file results/gap/descent_41.poly --name "integer 41-gon (descent_41.poly), closer pair" --rho-eps 1/1000000000 --pair 32 64381569642/729717029329 36 0
# Proposition nb:25
check results/gap/nonarrow_26b_certificate.txt "$B/sqrt2n" certify "$(cat results/gap/nonarrow_26b.poly)"
check results/gap/nonarrow_26b_gapx.txt "$B/gapx" --file results/gap/nonarrow_26b.poly --name "26-gon without a narrow place (best)" --eps 1/1000 --rho-eps 1/100000
# Table tab:gap, rows cited in the main part
check results/gap/quasi_prod_K2best_best.txt "$B/gapx" "$(row quasi_prod_K2best_best)" --name quasi_prod_K2best_best --eps 1/1000 --rho-eps 1/1000
check results/gap/quasi_prod_hub3_best.txt "$B/gapx" "$(row quasi_prod_hub3_best)" --name quasi_prod_hub3_best --eps 1/1000 --rho-eps 1/10000
check results/gap/H_135_.txt "$B/gapx" --file results/hubproof/H135.poly --name "H(135)" --eps 1/1000 --rho-eps 1/10000
check results/gap/H_1000_.txt "$B/gapx" "$(row 'H(1000)')" --name "H(1000)" --eps 1/1000 --rho-eps 1/10000
check results/gap/three_rooms_P_40_.txt "$B/gapx" "$(row 'three rooms P(40)')" --name "three rooms P(40)" --eps 1/1000 --rho-eps 1/10000
check results/gap/three_rooms_P_5000_.txt "$B/gapx" "$(row 'three rooms P(5000)')" --name "three rooms P(5000)" --eps 1/1000 --rho-eps 1/10000


# figure of the introduction: program output (without its "wrote" line) and the SVG itself
figcheck() {
  "$B/figgap" "$TMP/gap.svg" 2> "$TMP/err.txt" | grep -v '^wrote ' > "$TMP/fig.txt"
  n=$((n + 1))
  if cmp -s "$TMP/fig.txt" results/figgap/figgap.txt && cmp -s "$TMP/gap.svg" ../paper/src/figures/gap.svg; then
    echo "IDENTICAL  results/figgap/figgap.txt and ../paper/src/figures/gap.svg"
  else
    echo "DIFFERS    results/figgap/figgap.txt or ../paper/src/figures/gap.svg"
    bad=$((bad + 1))
  fi
}
figcheck
echo "$n files compared, $bad differ"
[ "$bad" -eq 0 ]
