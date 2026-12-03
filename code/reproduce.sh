#!/bin/sh
# Reruns the certificates of the main part of the paper and compares each output with the
# committed result file.  Prints IDENTICAL or DIFFERS per file; exit code 1 if any differs.
#
#   cargo build --release --manifest-path rust/Cargo.toml
#   ./reproduce.sh [B]        B = directory of the binaries, default rust/target/release
#
# Statements: Theorems hub:H and hub:P, Proposition prop:constant, Proposition nb:25, and the
# rows of Table tab:gap that the main part cites (integer 41-gon, the two long-arm polygons,
# H(135), H(1000), P(40), P(5000)); the midpoint-gap, sharp and finger files; and, for paper B
# Section 6 and paper D Section 2, the runs of barrier, gapmid, gapx, gapj, margcert, mcensus and
# jointtest that take under a minute each.  The commands for all other cited files, among them
# the slower runs of gapj, gapscale, mcensus, qsearch and jointtest, are in REPRODUCE.md.
# Every output begins with the validation block of its program; a failed validation makes the
# program exit with code 1, and the file is then reported as DIFFERS.
# Total time about 15 minutes (one process at a time; quasi_prod_K2best_best takes about 11
# minutes, the 26-gon about 70 s); the midpoint-gap checks add about 3 minutes, the sharp and
# finger polygons (results/sharp/) about 1 minute, the Section 6 checks about 6 minutes.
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

for p in hubproof gapx sqrt2n figgap hubmid gapmid refratio fingercheck barrier gapj margcert mcensus jointtest; do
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

# Midpoint gap (revision 2): hub families for all m, and gapmid enclosures (about 3 minutes)
check results/hubmid/H_from28.txt "$B/hubmid" data/hub16.txt 28 0,6,11,11 --scan
check results/hubmid/P_from6.txt "$B/hubmid" data/rooms13.txt 6 1,5,8,10 --scan
check results/midsearch/round2/cert/gg_random_6_2_4.gapmid.txt "$B/gapmid" --file results/verify/r2_gg_random_6_2_4.poly --eps 1/20000 --rho-eps 1/1000000 --name gg_random_6_2_4
check results/verify/gapmid_nonarrow_26b.txt "$B/gapmid" --file results/gap/nonarrow_26b.poly --name nonarrow_26b
check results/verify/gapmid_gon41.txt "$B/gapmid" --file results/verify/gon41.poly --name gon41
check results/verify/gapmid_pent2.txt "$B/gapmid" --file results/roombreak/pent2.poly --name pent2
check results/verify/gapmid_hept1.txt "$B/gapmid" --file results/roombreak/hept1.poly --name hept1

# Sharp polygons (paper B, Proposition mid:sharp2(2)), finger polygons (paper C, Proposition
# mid:finger) and the column S/M (about 1 minute)
for poly in sharp_51 sharp_47 sharp_48; do
  check results/sharp/$poly.gapmid.txt "$B/gapmid" --file results/sharp/$poly.poly --eps 1/10000 --name $poly
done
for poly in sharp_43 finger_square finger_dumbbell; do
  check results/sharp/$poly.gapmid.txt "$B/gapmid" --file results/sharp/$poly.poly --name $poly
done
for poly in sharp_51 sharp_47 sharp_48 sharp_43 finger_square finger_dumbbell; do
  check results/sharp/$poly.gapx.txt "$B/gapx" --file results/sharp/$poly.poly --name $poly
done
check results/sharp/fingercheck.txt "$B/fingercheck"
check results/sharp/table_ratio.txt "$B/refratio" --only sup3_2,ell1.3_2,ratio_L_0_1.5_2,srho_best_sup3_3,ratio_ngon8_2,ngon12_2,ngon8_2,srho_ngon20_3,srho_notch_30_0.1_3,paloviita_H30_t5,search_A1,search_A3,search_A2,search_A4,slit_k1_L100,arm_family_G300_t2,slit_k1_L600,lobes_s_20,paloviita_H100_t3,paloviita_H1000_t13,lobes_s_25,lobes_s_100,sharp_51,sharp_47,sharp_48,sharp_43,finger_square,finger_dumbbell results/midsearch/cert/run2_sup3_2.txt results/midsearch/cert/run2_ell1.3_2.txt results/midsearch/round2/cert/ratio_L_0_1.5_2.gapmid.txt results/midsearch/round2/cert/srho_best_sup3_3.gapmid.txt results/midsearch/round2/cert/ratio_ngon8_2.gapmid.txt results/midsearch/cert/run2_ngon12_2.txt results/midsearch/cert/ngon8_2.txt results/midsearch/round2/cert/srho_ngon20_3.gapmid.txt results/midsearch/round2/cert/srho_notch_30_0.1_3.gapmid.txt results/midattack/out_search.txt results/midattack/round2/out_desc.txt results/midattack/round2/out_slit.txt results/midattack/out_lobes.txt results/sharp/sharp_51.gapmid.txt results/sharp/sharp_47.gapmid.txt results/sharp/sharp_48.gapmid.txt results/sharp/sharp_43.gapmid.txt results/sharp/finger_square.gapmid.txt results/sharp/finger_dumbbell.gapmid.txt

# Paper B, Section 6 and Appendix sec:comp; paper C, Proposition mid:oct; paper D, Propositions
# jt:exA, jt:hubs and Remark jt:polyrem (about 6 minutes in all, each run under a minute; the
# slower runs are listed in REPRODUCE.md under "Not in the quick run").
# checkt FILE COMMAND...  as check, but the last field (seconds) of the ROW lines is dropped on
# both sides before the comparison (margcert prints its run time there)
checkt() {
  file=$1
  shift
  n=$((n + 1))
  if "$@" > "$TMP/out.txt" 2> "$TMP/err.txt" \
     && sed '/^ROW/s/\t[^\t]*$//' "$TMP/out.txt" > "$TMP/a.txt" \
     && sed '/^ROW/s/\t[^\t]*$//' "$file" > "$TMP/b.txt" && cmp -s "$TMP/a.txt" "$TMP/b.txt"; then
    echo "IDENTICAL  $file (run times ignored)"
  else
    echo "DIFFERS    $file"
    bad=$((bad + 1))
  fi
}
# barrier: Propositions lim:barrier, lim:pos, Table tab:limits (each 0.1 s to 40 s)
for poly in common21b common21 dart4 spike_dumbbell m4pos12 exampleA H100 P100 octagon; do
  check results/barriers/$poly.barrier.txt "$B/barrier" --file results/barriers/$poly.poly --name $poly --grid 16
done
for poly in octagon_perturbed_a octagon_perturbed_b; do
  check results/barriers/$poly.barrier.txt "$B/barrier" --file results/marginal/$poly.poly --name $poly --grid 16
done
# gapmid and gapx on the barrier polygons (each under 20 s)
for poly in common21b common21 dart4 spike_dumbbell m4pos12; do
  check results/barriers/$poly.gapmid.txt "$B/gapmid" --file results/barriers/$poly.poly --name $poly
done
check results/barriers/m4pos12.gapx.txt "$B/gapx" --file results/barriers/m4pos12.poly --name m4pos12
# gapj: the scales named in lim:barrier, lim:pos, jt:exA, hub:joint (P100 is not in the quick run)
check results/barriers/dart4.gapj.txt "$B/gapj" --file results/barriers/dart4.poly --name dart4 --tau 53/100,1
check results/barriers/common21b.gapj.txt "$B/gapj" --file results/barriers/common21b.poly --name common21b --tau 1/2,2,5,8
check results/barriers/exampleA.gapj.txt "$B/gapj" --file results/barriers/exampleA.poly --name exampleA --tau 1,11/10
check results/barriers/spike_dumbbell.gapj.txt "$B/gapj" --file results/barriers/spike_dumbbell.poly --name spike_dumbbell --tau2 22648081/1488500
check results/barriers/H100.gapj.txt "$B/gapj" --file results/barriers/H100.poly --name H100 --tau2 22174681/117013,1896129/10000
# margcert: the marginal pairs of the barrier polygons, and the census of the 8-gon (paper C, mid:oct)
for poly in common21b common21 dart4; do
  echo "results/barriers/$poly.poly" > "$TMP/list_$poly.txt"
  checkt results/barriers/$poly.margcert.txt "$B/margcert" --list "$TMP/list_$poly.txt"
done
check results/marginal/octagon_census.txt "$B/margcert" --census results/marginal/octagon.poly results/marginal/octagon_perturbed_a.poly results/marginal/octagon_perturbed_b.poly results/marginal/octagon_top7.poly results/marginal/octagon_top37.poly
# mcensus: one polygon of the census (Section sec:mlargeopen: a 15-gon with two m-large squares);
# its ROW line must be that of results/census/mcensus.txt, run time ignored
n=$((n + 1))
echo results/freecorner/c15.poly > "$TMP/c15.txt"
if "$B/mcensus" --list "$TMP/c15.txt" --threads 1 > "$TMP/out.txt" 2> "$TMP/err.txt" \
   && grep -P '^ROW\tresults/freecorner/c15.poly\t' "$TMP/out.txt" | sed 's/\t[^\t]*$//' > "$TMP/a.txt" \
   && grep -P '^ROW\tresults/freecorner/c15.poly\t' results/census/mcensus.txt | sed 's/\t[^\t]*$//' > "$TMP/b.txt" \
   && [ -s "$TMP/a.txt" ] && cmp -s "$TMP/a.txt" "$TMP/b.txt"; then
  echo "IDENTICAL  results/census/mcensus.txt (the line of results/freecorner/c15.poly, run time ignored)"
else
  echo "DIFFERS    results/census/mcensus.txt (the line of results/freecorner/c15.poly)"
  bad=$((bad + 1))
fi
# jointtest: the four attack outputs of Remark jt:polyrem (about 6 s)
check results/jointtest/attack_certify.txt "$B/jointtest" results/jointtest/attack_list.txt 70

# figure of the introduction: program output (without its "wrote" line) and the SVG itself
figcheck() {
  "$B/figgap" "$TMP/gap.svg" 2> "$TMP/err.txt" | grep -v '^wrote ' > "$TMP/fig.txt"
  n=$((n + 1))
  if cmp -s "$TMP/fig.txt" results/figgap/figgap.txt && cmp -s "$TMP/gap.svg" ../papers/gap/figures/gap.svg; then
    echo "IDENTICAL  results/figgap/figgap.txt and ../papers/gap/figures/gap.svg"
  else
    echo "DIFFERS    results/figgap/figgap.txt or ../papers/gap/figures/gap.svg"
    bad=$((bad + 1))
  fi
}
figcheck
echo "$n files compared, $bad differ"
[ "$bad" -eq 0 ]
