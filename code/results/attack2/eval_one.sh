#!/bin/sh
# usage: eval_one.sh "family<TAB>params<TAB>polygon"  ->  one TSV line: family params n squares nonlocal tau S rho g S/g polygon
B=${B:-$(cd "$(dirname "$0")/../.." && pwd)/rust/target/release}   # the binaries of this repository
fam=$(printf '%s' "$1" | cut -f1); par=$(printf '%s' "$1" | cut -f2); poly=$(printf '%s' "$1" | cut -f3)
out=$(timeout 150 $B/gapattack eval "$poly" 2>/dev/null | head -1)
case "$out" in
  n\ *) set -- $out; printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$fam" "$par" "$2" "$4" "${10}" "${12}" "${14}" "${18}" "${20}" "${22}" "$poly" ;;
  *) printf '%s\t%s\tFAIL\t%s\n' "$fam" "$par" "$(printf '%s' "$out" | cut -c1-40)" ;;
esac
