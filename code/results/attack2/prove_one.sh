#!/bin/sh
B=${B:-$(cd "$(dirname "$0")/../.." && pwd)/rust/target/release}   # the binaries of this repository
fam=$(printf '%s' "$1" | cut -f1); poly=$(printf '%s' "$1" | cut -f11)
out=$(timeout 300 $B/gapx "$poly" --name "$fam" 2>&1)
case "$out" in *"S / g in"*) ;; *) out=$(timeout 600 $B/gapx "$poly" --name "$fam" --rho-eps 1/1000 --eps 1/100 2>&1);; esac
printf '%s\n' "$out" > proved_$fam.txt
ga=$($B/gapattack eval "$poly" | head -1)
printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$fam" "$(printf '%s' "$out" | grep -o 'inscribed squares [0-9]*' | cut -d' ' -f3)" "$(printf '%s' "$out" | grep -o 'family of squares [0-9]*' | cut -d' ' -f4)" "$(printf '%s' "$out" | grep '^S / g in' | grep -o '\[[0-9., ]*\]' | head -1)" "$(printf '%s' "$out" | grep -o 'g / rho in \[[0-9., ]*\]')" "$ga"
