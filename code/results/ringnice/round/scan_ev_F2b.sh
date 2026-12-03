#!/bin/bash
# args: tb td v3x v3y te tf v4x v4y
R=../../../rust/target/release/ringnice   # run from code/results/ringnice/round
f=$(mktemp /tmp/ringnice.XXXXXX.tmpl)
printf "R1 2.415\nDELTA 1/1000\ninner 0 1/2\ninner 1/2 $1\ntend 2\ninner -3 $2\nv $3 $4\nouter $5 $6\nv $7 $8\n" > $f
e=$($R dopt $f 1 1 2>/dev/null | sed -n 2p | cut -c10-16)
rm $f; echo "$* $e"
