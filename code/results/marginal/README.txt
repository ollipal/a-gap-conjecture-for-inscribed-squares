Marginal pairs and CERT(P) (Theorem N of drafts/open-case-deformation.md; referee report
drafts/referee-open-case-deformation.md, section 6).  Program: rust/src/bin/margcert.rs.
Run everything from code/ (the validation reads results/sharp/finger_dumbbell.poly).

  cargo build --release --manifest-path rust/Cargo.toml --bin margcert
  ./rust/target/release/margcert --list results/marginal/hubs.list  > results/marginal/hubs.out.txt
  ./rust/target/release/margcert --list results/marginal/named.list > results/marginal/named.out.txt
  timeout 75m ./rust/target/release/margcert --list results/marginal/library_small_by_SG.list > results/marginal/library.out.txt
  ./rust/target/release/margcert --census results/marginal/octagon*.poly > results/marginal/octagon_census.txt

Every output starts with the validation block (27 cases, NEGATIVE ones included); the
program stops with exit code 1 if a case fails.

summary.txt                 the summary: counts, hub statement, residual list by kind.
hubs.list                   P(m), H(m) for m = 30, 100, 1000 and G(m) for m = 100, 300, 1000
                            (G(30) is not in results/armtest/his*.txt), lines name|polygon.
named.list                  results/sharp/*.poly, results/gap/*.poly, results/hubproof/gon41.poly.
library_small_by_SG.list    the 3522 rows of results/refined/library.txt with last flag
                            "small" = 1 (G <= (2/sqrt5) rho), sorted by S/G_hi ascending (the
                            order is a floating-point proposal; it decides nothing).
*.out.txt                   program output: per polygon CERTIFIED / MARGINAL / UNDECIDED, the
                            exact certificates, the kind of each marginal pair; ROW and KIND lines.
octagon.poly                the 8-gon 0,0;18,0;177/10,-7;213/10,-36/5;21,0;40,0;41,11;1,12.
octagon_perturbed_a.poly    perturbed copy (sides 0 and 4 moved by 1/10).
octagon_perturbed_b.poly    perturbed copy (1/97, 1/89, 1/53).
octagon_top7.poly           sibling, top 41,7;1,8.
octagon_top37.poly          sibling, top 41,37;1,40 (G/rho >= 1.383; the validation case that must certify).
octagon_census.txt          exact census (margcert --census): cyclic squares, m-large / confined at rho.
octagon.gapmid_referee.txt, octagon.exact_referee.txt
                            outputs of gapmid and exact on the 8-gon, as run by the referee.
indep_referee.rs            the referee's independent square counter (std only, i128 rationals),
                            source only, not part of the crate.  Usage: indep "POLY" lo2n lo2d hi2n hi2d
                            (rho^2 enclosure as two fractions).  Compile with overflow checks
                            (rustc -O -C overflow-checks=on indep_referee.rs): plain release
                            arithmetic on i128 wraps silently.  Its counts agree with margcert --census.

Method and rigour: see the header of margcert.rs.  CERTIFIED = interval branch and bound (f64
with outward rounding after every operation, inputs enclosed exactly) closed every cell;
MARGINAL = an exact rational certificate (two pairs on the same two edges, both with
|a-b|^2 <= (4/5) rho_lo^2, reachm^2 < rho_lo^2 and > rho_hi^2; distance convex on the segment
between them, a != b on it) was checked; the kind is decided by exact tests on a pair found by
exact bisection on that segment.
