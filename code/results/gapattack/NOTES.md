# Designed attacks on the gap conjecture: what was tried and why it failed

Conjecture attacked: every simple polygon has an inscribed square of side S >= c g (sharp form
S >= g), g = inf{|a-b| : both boundary arcs between a and b leave the open disc B(a, rho)}.
Numbers for every construction are in LOG.md (S exact; rho a proved lower bound unless marked;
g floating point at 2000 samples per edge, an upper estimate, so S/g is a lower estimate).

## The structural fact found (ESTABLISHED by a two-line argument, checked numerically)

If an inscribed square has two corners a, b that form a counting pair (both arcs between them
leave B(a, rho)), then g <= |a-b| <= sqrt2 * side, and g <= side if a, b are neighbouring corners.
So:

* S < g/sqrt2 requires that NO inscribed square has a counting pair among its corners;
* S < g requires that no inscribed square has a counting pair of NEIGHBOURING corners.

Call a square local if it has no counting pair of corners: seen from each corner, the part of the
curve at distance >= rho lies in a single one of the four arcs between consecutive corners.
A counterexample to the weak form is exactly a family whose inscribed squares are all local and
small compared with g. In all 70 collected polygons at least one square has a counting pair, and
in 69 the largest square does. In both search minima (best_gap.txt, best_gap2.txt) the largest
square has all four arcs leaving the disc and its own neighbouring corners are a counting pair at
distance S: that is why the annealing on S/g stops at 1. It is not a deep floor: it is g <= S.

So the gap conjecture in sharp form follows from, and is close to equivalent to:
"every polygon has an inscribed square that is not local at the scale of the inradius".

## Mechanisms tried

1. One room enlarged (F1). Hub polygon H(200) with one room scaled by k. For k >= 4 the two small
   rooms lie within rho of the hub, their doorways stop counting and g jumps from ~14 to 400-1900;
   but squares of the size of the big room return already at k = 2 (S = 2100-7300). S/g >= 3.6.
   Reason: a square of the closed big room has ONE corner on the doorway wall; when the wall is
   opened that corner is carried through the doorway over a distance comparable to the square
   itself, so the space behind the doorway must be about as large as the big room. Rooms that fit
   in a disc of radius rho are too small for that.
2. Long tapered arm with the small rooms shrunk (F2, from quasi_prod_K2best_best). Two failures at
   once: shrinking the two small rooms by 1/2 brings back squares of the width of the arm
   (S = 225-250); and the pointed far end of the arm is an acute corner with long sides, which
   makes g tiny (g <= 2 rho sin(theta/2) for a corner of angle theta with sides >= rho), as does
   the thin slit next to the hub. S/g >= 340.
3. Big chamber with pockets (flower1/3/5): a round chamber of inradius ~93 with 1, 3, 5 rooms of
   diameter < rho behind narrow mouths. The pockets do not count (g ~ 46-56, set by the chamber's
   corners) but the chamber keeps its own large squares (S = 140-170). S/g >= 2.5. Reason: the
   chamber's squares are stable and the pockets are away from their corners.
4. Exterior slits and wedges. They lower g (pairs across a slit of depth >= rho count) and do not
   lower S. Wrong direction for an attack; this is how the search found the 3 % violation of the
   sqrt2 form.
5. Multi-scale / nested hubs. At the top level three comparable rooms always meet at a hub whose
   squares have corners on different rooms' walls; those squares are not local (two arcs go round
   rooms larger than rho), so g <= sqrt2 * (their side). Nesting cannot remove the top level.
6. Annealing with the designed objective tau = max over squares and corner pairs of reach/rho
   (gapattack.rs), trying to make every square local: see below.

## Result of mechanism 6 (annealing tau, floating point)

Eight chains finished (four from the 41-gon best_gap2, four from flower1; the runs from LLx6,
flower3 and an octagon were stopped unfinished). All eight end with tau between 2.005 and 2.017,
none below 2, far from the target tau < 1. In each the largest square has S/rho = 1.418 = sqrt2:
a square inscribed in the incircle, whose diagonal pair has reach 2 rho. So this objective has a
floor at the circle configuration and the search could not make every square local. (tau_runs.txt)

Annealing S/g itself from the designed starts LRx4, ULx4, LLx6 (gap_anneal_designed_starts.txt,
g at 24 samples per edge, so slightly pessimistic): every chain ends at S/(sqrt2 g) = 1.0001 to
1.0007, i.e. S/g about 1.414. Not below the 41-gon.

## Verdict

Neither form broken. Smallest S/g with full-resolution confirmation is still the 41-gon of
best_gap2.txt found by the parent's annealing: S = 13.638361 (exact, 7 squares, no families),
rho >= 17.80447 (proved), g <= 13.562373 (2000 samples), S/g >= 1.0056. No designed construction
went below S/g = 2.4.

What an attack would need, stated exactly: a polygon all of whose inscribed squares are local at
scale rho (no two corners with both arcs leaving the rho-disc). None of the 70 collected polygons
and none of the constructions here has that property.
