#!/bin/bash
# args: v2x v2y td te tf v3x v3y v4x v4y
R=../../../rust/target/release/ringnice   # run from code/results/ringnice/round
f=$(mktemp /tmp/ringnice.XXXXXX.tmpl)
printf "R1 2.4142136\nDELTA 0.00000004\ninner 0 1/2\ninner 1/2 2\nv $1 $2\ninner -3 $3\nv $6 $7\nouter $4 $5\nv $8 $9\n" > $f
e=$($R dopt $f 1 1 2>/dev/null | sed -n 2p | cut -c10-16)
rm $f; echo "$* $e"
