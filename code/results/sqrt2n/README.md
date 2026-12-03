# sqrt2n: is sqrt2 the constant for curves without a narrow place?  No.

Certified (exact rational arithmetic, `sqrt2n certify "<poly>"`): polygons with g = rho exactly
and S < sqrt2 rho.

| file | n | S/rho | certificate |
|---|---|---|---|
| certified_25gon.poly | 25 | [1.159480, 1.159481] | certified_25gon_certificate.txt |
| certified_26gon.poly | 26 | [1.090030, 1.090031] | certified_26gon_certificate.txt; gapx: cand_c1_gapx.txt |
| certified_final.poly | 26 | [1.086278, 1.086279] | certified_final_certificate.txt |

Logs: flip_*, quick_*, push_*, strict_*, strict2_* used sampling for the constraint g = rho and
are NOT valid examples (shallow touchings at radius rho, corners of 89 degrees). strict3_*,
strict4_* use the exact touching test (`events_band`); their REC lines are candidates.
scan_*, ncscan_*: designed families (floating point). Note: drafts/sqrt2-no-narrow.md (the author's working notes, not part of this repository).
