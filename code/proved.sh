#!/bin/sh
# Proved bounds (exact S, enclosed rho and K) for every polygon of data/quasi_zoo.txt.
# Run from the directory code/ after `cargo build --release --manifest-path rust/Cargo.toml`.
#   ./proved.sh [jobs=14] [seconds per polygon=1500]
D=.
grep -v '^#' $D/data/quasi_zoo.txt | grep '|' | while IFS='|' read -r name poly; do
  slug=$(printf '%s' "$name" | tr -c 'A-Za-z0-9._-' '_')
  printf '%s\t%s\n' "$slug" "$poly"
done | xargs -P "${1:-14}" -d '\n' -n 1 sh -c '
  slug=$(printf "%s" "$1" | cut -f1); poly=$(printf "%s" "$1" | cut -f2)
  timeout '"${2:-1500}"' rust/target/release/exact "$poly" --turning --keps 1/1000 --eps 1/10000 > '"$D"'/results/proved/$slug.txt 2>&1 || echo "TIMEOUT OR ERROR" >> '"$D"'/results/proved/$slug.txt
' _
