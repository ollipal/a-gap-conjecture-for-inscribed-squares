#!/bin/bash
# args: s1 td te tf v3x v3y v4x v4y
R=../../../rust/target/release/ringnice   # run from code/results/ringnice/round
f=$(mktemp /tmp/ringnice.XXXXXX.tmpl)
printf "R1 2.415\nDELTA 1/1000\ninner 0 1/2\ninner 1/2 2\ntend $1\ninner -3 $2\nv $5 $6\nouter $3 $4\nv $7 $8\n" > $f
e=$($R dopt $f 1 1 2>/dev/null | sed -n 2p | cut -c10-16)
rm $f; echo "$* $e"
