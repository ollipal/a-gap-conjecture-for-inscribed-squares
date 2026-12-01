//! ztrace: CERTIFIED tracing of the arcs of special trapezoids that start at labelled squares.
//!
//! Replaces the floating-point tracer bin/zset.rs for one question: for a polygon and each
//! labelled cyclic inscribed square, where does its arc of special trapezoids end, and how high
//! does it run.  See drafts/kstar-structure.md (Theorem 1: M = {Phi = 0} is a 1-manifold in the
//! space of cyclic quadruples, each labelled square is the end of exactly one arc of
//! Z~ = M n {delta > 0}, other ends have t4 -> 0).
//!
//! WHAT IS CERTIFIED, AND HOW
//!  * Squares, their labellings and thresholds: exact rational arithmetic (exact::inscribed_squares).
//!  * The curve: on a cell (a choice of sides for x1..x4) M is {F = 0}, F: R^4 -> R^3 quadratic in
//!    the side parameters s1..s4.  The tracer advances by TUBES.  A tube has a pivot coordinate
//!    k, an interval P of values of s_k, and a slanted box  y in y0 + (p - p0) v + Z  for the
//!    other three coordinates.  A parametric Krawczyk test in outward-rounded f64 interval
//!    arithmetic proves: for EVERY p in P there is EXACTLY ONE zero of F in the slanted box.
//!    So M n tube is a single arc, a graph over P.  Consecutive tubes are linked rigorously:
//!    the certified end enclosure E of one tube (a tiny box, re-certified at the fixed end
//!    value of the pivot and shown to lie in the old tube) is shown to lie in the next tube,
//!    and an interval enclosure of d s_old / d s_new over the new tube shows that the old pivot
//!    keeps moving in its direction (no turning back at the junction).
//!  * Walls: a corner reaches a vertex only as the PIVOT, at the exact parameter value 0 or 1;
//!    the corner then moves to the adjacent side with the other three points unchanged, and the
//!    first tube on the new cell is again certified (unique zero for every position of the
//!    corner on the new side).  Tubes never leave [0,1]^4.
//!  * End at a labelled square q: q is an exact point of M; if its parameters (tiny intervals
//!    around the rationals) lie in the current tube, the unique arc in the tube passes through
//!    q.  Start: the first tube contains the start square and d(delta)/dp has a certified sign.
//!  * End "TOP": the certified end enclosure has t4 = (tau1 - tau4 mod n) < eta.  Certified:
//!    the arc reaches loop arcs that miss less than eta (in side-parameter units) of the curve.
//!    NOT certified: the limit point (triangle or sharp vertex) itself.
//!  * Anything else (step underflow, delta < 0 without a matched square, step limit) is
//!    reported as UNDECIDED with its location.  Nothing is guessed.
//!  * Heights: reach of the loop arc x1 -> x4 (max distance from x1 along the arc), upper bound
//!    over every tube hull, lower bound at certified end enclosures; in units of r, the radius
//!    of bridgex (r = 0.999 rho_float, r <= rho PROVED there).
//!  * Level-1 saturation (the criterion of kstar-structure.md, Theorem 3, first stage): the arcs
//!    starting at r-small labellings are swallowed whole; if T(r) from bridgex (exact count of
//!    trapezoids on bridges) equals the number k of r-small labellings whose arc ends outside
//!    the set of r-small labellings, every such arc crosses the bridged graph exactly once and
//!    no other arc of Z crosses it (each of these arcs crosses an odd number of times, the
//!    others an even number, the graph of first exit proper carries no trapezoid).  Then other
//!    square-ended arcs are swallowed while one of their tube boxes may lie below the raised
//!    loop (conservative).  Admissibility of the resulting loop: Corollary nb:W1 if all reaches
//!    are < 2r, otherwise the pair test of Theorem nb:pair on a grid in side parameters
//!    (conservative: "cover not excluded" is reported as UNDECIDED, never as a cover).
//!    NOT certified: that no arc WITHOUT a square end (triangle-triangle arcs, closed curves)
//!    meets the raised part of the loop.
//!
//!   ztrace FILE INDEX [--dir fwd|rev|both] [--eta 1e-4] [--maxsteps N] [--threads 3] [--out DIR]
//!
//! FILE: lines name|x,y;x,y;...  INDEX: 0-based among those lines.

use doorways::exact::{self, Pt, Q};
use num_traits::{FromPrimitive, One, ToPrimitive, Zero};
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

// ---------------------------------------------------------------- intervals

#[derive(Copy, Clone, Debug)]
struct I {
    lo: f64,
    hi: f64,
}
fn dn(x: f64) -> f64 {
    x.next_down()
}
fn up(x: f64) -> f64 {
    x.next_up()
}
impl I {
    fn pt(x: f64) -> I {
        I { lo: x, hi: x }
    }
    fn new(a: f64, b: f64) -> I {
        I { lo: a.min(b), hi: a.max(b) }
    }
    fn mid(self) -> f64 {
        0.5 * (self.lo + self.hi)
    }
    fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    fn rad(self) -> f64 {
        up(0.5 * (self.hi - self.lo))
    }
    fn ok(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    fn add(self, o: I) -> I {
        I { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }
    fn sub(self, o: I) -> I {
        I { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) }
    }
    fn neg(self) -> I {
        I { lo: -self.hi, hi: -self.lo }
    }
    fn mul(self, o: I) -> I {
        let a = self.lo * o.lo;
        let b = self.lo * o.hi;
        let c = self.hi * o.lo;
        let d = self.hi * o.hi;
        I { lo: dn(a.min(b).min(c).min(d)), hi: up(a.max(b).max(c).max(d)) }
    }
    fn scale(self, c: f64) -> I {
        self.mul(I::pt(c))
    }
    fn sqr(self) -> I {
        if self.lo >= 0.0 {
            I { lo: dn(self.lo * self.lo).max(0.0), hi: up(self.hi * self.hi) }
        } else if self.hi <= 0.0 {
            I { lo: dn(self.hi * self.hi).max(0.0), hi: up(self.lo * self.lo) }
        } else {
            let m = self.mag();
            I { lo: 0.0, hi: up(m * m) }
        }
    }
    fn hull(self, o: I) -> I {
        I { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
    fn inside(self, o: I) -> bool {
        o.lo <= self.lo && self.hi <= o.hi
    }
    fn strictly_inside(self, o: I) -> bool {
        o.lo < self.lo && self.hi < o.hi
    }
}
fn qi(x: &Q) -> I {
    // enclosure of a rational
    let f = x.to_f64().unwrap_or(f64::NAN);
    I { lo: dn(dn(f)), hi: up(up(f)) }
}

// ---------------------------------------------------------------- polygon

struct Poly {
    n: usize,
    vq: Vec<Pt>,
    a: Vec<[I; 2]>,
    d: Vec<[I; 2]>,
}
impl Poly {
    fn new(vq: Vec<Pt>) -> Poly {
        let n = vq.len();
        let a: Vec<[I; 2]> = vq.iter().map(|p| [qi(&p.0), qi(&p.1)]).collect();
        let d: Vec<[I; 2]> = (0..n)
            .map(|k| {
                let b = &vq[(k + 1) % n];
                let c = &vq[k];
                [qi(&(&b.0 - &c.0)), qi(&(&b.1 - &c.1))]
            })
            .collect();
        Poly { n, vq, a, d }
    }
    fn point(&self, side: usize, s: I) -> [I; 2] {
        [self.a[side][0].add(s.mul(self.d[side][0])), self.a[side][1].add(s.mul(self.d[side][1]))]
    }
}
fn d2i(p: &[I; 2], q: &[I; 2]) -> I {
    p[0].sub(q[0]).sqr().add(p[1].sub(q[1]).sqr())
}

type Cell = [usize; 4];

struct Ev {
    f: [I; 3],
    j: [[I; 4]; 3],
    delta: I,
    dd: [I; 4],
}

/// F = (d12 - d23, d23 - d34, d13 - d24), delta = d34 - d41 (squared distances), with gradients.
fn eval(pl: &Poly, cell: &Cell, s: &[I; 4]) -> Ev {
    let x: Vec<[I; 2]> = (0..4).map(|i| pl.point(cell[i], s[i])).collect();
    let z = I::pt(0.0);
    let term = |i: usize, j: usize| -> (I, [I; 4]) {
        let dx = x[i][0].sub(x[j][0]);
        let dy = x[i][1].sub(x[j][1]);
        let val = dx.sqr().add(dy.sqr());
        let mut g = [z; 4];
        let di = pl.d[cell[i]];
        let dj = pl.d[cell[j]];
        g[i] = dx.mul(di[0]).add(dy.mul(di[1])).scale(2.0);
        g[j] = dx.mul(dj[0]).add(dy.mul(dj[1])).scale(-2.0);
        (val, g)
    };
    let (v01, g01) = term(0, 1);
    let (v12, g12) = term(1, 2);
    let (v23, g23) = term(2, 3);
    let (v02, g02) = term(0, 2);
    let (v13, g13) = term(1, 3);
    let (v30, g30) = term(3, 0);
    let subg = |a: &[I; 4], b: &[I; 4]| -> [I; 4] {
        [a[0].sub(b[0]), a[1].sub(b[1]), a[2].sub(b[2]), a[3].sub(b[3])]
    };
    Ev {
        f: [v01.sub(v12), v12.sub(v23), v02.sub(v13)],
        j: [subg(&g01, &g12), subg(&g12, &g23), subg(&g02, &g13)],
        delta: v23.sub(v30),
        dd: subg(&g23, &g30),
    }
}

fn others(k: usize) -> [usize; 3] {
    match k {
        0 => [1, 2, 3],
        1 => [0, 2, 3],
        2 => [0, 1, 3],
        _ => [0, 1, 2],
    }
}

fn inv3(m: &[[f64; 3]; 3]) -> Option<[[f64; 3]; 3]> {
    let c = |i: usize, j: usize| -> f64 {
        let (i1, i2) = ((i + 1) % 3, (i + 2) % 3);
        let (j1, j2) = ((j + 1) % 3, (j + 2) % 3);
        m[i1][j1] * m[i2][j2] - m[i1][j2] * m[i2][j1]
    };
    let det = m[0][0] * c(0, 0) + m[0][1] * c(0, 1) + m[0][2] * c(0, 2);
    if !det.is_finite() || det == 0.0 {
        return None;
    }
    let mut r = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            r[j][i] = c(i, j) / det;
        }
    }
    if r.iter().flatten().all(|x| x.is_finite()) {
        Some(r)
    } else {
        None
    }
}

/// Float data at a point: F, J (mid values).
fn feval(pl: &Poly, cell: &Cell, c: &[f64; 4]) -> ([f64; 3], [[f64; 4]; 3], f64, [f64; 4]) {
    let s = [I::pt(c[0]), I::pt(c[1]), I::pt(c[2]), I::pt(c[3])];
    let e = eval(pl, cell, &s);
    let mut f = [0.0; 3];
    let mut j = [[0.0; 4]; 3];
    let mut dd = [0.0; 4];
    for r in 0..3 {
        f[r] = e.f[r].mid();
        for q in 0..4 {
            j[r][q] = e.j[r][q].mid();
        }
    }
    for q in 0..4 {
        dd[q] = e.dd[q].mid();
    }
    (f, j, e.delta.mid(), dd)
}

fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

/// Unit tangent of {F = 0} (null vector of the 3x4 Jacobian), float.
fn tangent(j: &[[f64; 4]; 3]) -> Option<[f64; 4]> {
    // scale rows
    let mut jj = *j;
    for r in 0..3 {
        let m = jj[r].iter().fold(0.0f64, |a, b| a.max(b.abs()));
        if m == 0.0 || !m.is_finite() {
            return None;
        }
        for q in 0..4 {
            jj[r][q] /= m;
        }
    }
    let mut t = [0.0; 4];
    for k in 0..4 {
        let o = others(k);
        let m = [
            [jj[0][o[0]], jj[0][o[1]], jj[0][o[2]]],
            [jj[1][o[0]], jj[1][o[1]], jj[1][o[2]]],
            [jj[2][o[0]], jj[2][o[1]], jj[2][o[2]]],
        ];
        t[k] = if k % 2 == 0 { det3(m) } else { -det3(m) };
    }
    let nrm = t.iter().map(|x| x * x).sum::<f64>().sqrt();
    if nrm == 0.0 || !nrm.is_finite() {
        return None;
    }
    for x in t.iter_mut() {
        *x /= nrm;
    }
    Some(t)
}

/// Float Newton with the pivot coordinate fixed.
fn newton_fixed(pl: &Poly, cell: &Cell, c: &mut [f64; 4], k: usize) -> bool {
    let o = others(k);
    for _ in 0..12 {
        let (f, j, _, _) = feval(pl, cell, c);
        let m = [
            [j[0][o[0]], j[0][o[1]], j[0][o[2]]],
            [j[1][o[0]], j[1][o[1]], j[1][o[2]]],
            [j[2][o[0]], j[2][o[1]], j[2][o[2]]],
        ];
        let Some(inv) = inv3(&m) else { return false };
        let mut big = 0.0f64;
        for a in 0..3 {
            let st = inv[a][0] * f[0] + inv[a][1] * f[1] + inv[a][2] * f[2];
            c[o[a]] -= st;
            big = big.max(st.abs());
        }
        if !big.is_finite() {
            return false;
        }
        if big < 1e-15 {
            return true;
        }
    }
    true
}

struct Tube {
    k: usize,
    p: I,
    p0: f64,
    y0: [f64; 3],
    v: [f64; 3],
    z: [I; 3],
    kz: [I; 3], // Krawczyk image: tighter enclosure of z for all p
    hull: [I; 4],
    beta: f64,
}

/// Parametric Krawczyk test.  `r` < 0: choose the radius from the residual.
fn tube(pl: &Poly, cell: &Cell, base: &[f64; 4], k: usize, p: I, v: &[f64; 3], r: f64) -> Option<Tube> {
    let o = others(k);
    let p0 = base[k];
    let y0 = [base[o[0]], base[o[1]], base[o[2]]];
    let dp = p.sub(I::pt(p0));
    // residual at the base point
    let sb = [I::pt(base[0]), I::pt(base[1]), I::pt(base[2]), I::pt(base[3])];
    let eb = eval(pl, cell, &sb);
    // along the predictor line
    let mut sl = [I::pt(0.0); 4];
    sl[k] = p;
    for a in 0..3 {
        sl[o[a]] = I::pt(y0[a]).add(dp.scale(v[a]));
    }
    let el = eval(pl, cell, &sl);
    let mut hz0 = [I::pt(0.0); 3];
    for row in 0..3 {
        let mut hp = el.j[row][k];
        for a in 0..3 {
            hp = hp.add(el.j[row][o[a]].scale(v[a]));
        }
        hz0[row] = eb.f[row].add(hp.mul(dp));
    }
    // preconditioner
    let (_, jf, _, _) = feval(pl, cell, base);
    let m = [
        [jf[0][o[0]], jf[0][o[1]], jf[0][o[2]]],
        [jf[1][o[0]], jf[1][o[1]], jf[1][o[2]]],
        [jf[2][o[0]], jf[2][o[1]], jf[2][o[2]]],
    ];
    let c = inv3(&m)?;
    let mut ch = [I::pt(0.0); 3];
    for a in 0..3 {
        ch[a] = hz0[0].scale(c[a][0]).add(hz0[1].scale(c[a][1])).add(hz0[2].scale(c[a][2]));
        if !ch[a].ok() {
            return None;
        }
    }
    let rr = if r > 0.0 {
        r
    } else {
        let mx = ch.iter().fold(0.0f64, |a, b| a.max(b.mag()));
        2.0 * mx + 4e-13
    };
    if !(rr.is_finite()) || rr > 0.25 {
        return None;
    }
    let z = [I::new(-rr, rr); 3];
    let mut st = sl;
    for a in 0..3 {
        st[o[a]] = sl[o[a]].add(z[a]);
    }
    let et = eval(pl, cell, &st);
    // M = I - C * Jy over the tube
    let mut mm = [[I::pt(0.0); 3]; 3];
    let mut norm = 0.0f64;
    for a in 0..3 {
        let mut rowsum = 0.0;
        for b in 0..3 {
            let mut e = et.j[0][o[b]].scale(c[a][0]).add(et.j[1][o[b]].scale(c[a][1])).add(et.j[2][o[b]].scale(c[a][2]));
            e = if a == b { I::pt(1.0).sub(e) } else { e.neg() };
            if !e.ok() {
                return None;
            }
            rowsum = up(rowsum + e.mag());
            mm[a][b] = e;
        }
        norm = norm.max(rowsum);
    }
    if !(norm < 1.0) {
        return None;
    }
    let mut kz = [I::pt(0.0); 3];
    for a in 0..3 {
        let mut e = ch[a].neg();
        for b in 0..3 {
            e = e.add(mm[a][b].mul(z[b]));
        }
        if !e.strictly_inside(z[a]) {
            return None;
        }
        kz[a] = e;
    }
    // beta: bound for |dz/dp| over the tube
    let mut g = 0.0f64;
    for a in 0..3 {
        let mut e = I::pt(0.0);
        for row in 0..3 {
            let mut hp = et.j[row][k];
            for b in 0..3 {
                hp = hp.add(et.j[row][o[b]].scale(v[b]));
            }
            e = e.add(hp.scale(c[a][row]));
        }
        g = g.max(e.mag());
    }
    let beta = up(g / dn(1.0 - norm));
    let mut hull = [I::pt(0.0); 4];
    hull[k] = p;
    for a in 0..3 {
        hull[o[a]] = sl[o[a]].add(kz[a]);
    }
    Some(Tube { k, p, p0, y0, v: *v, z, kz, hull, beta })
}

impl Tube {
    /// Is every point of the box `e` in the tube (pivot in P, slanted coordinates in Z)?
    fn contains(&self, e: &[I; 4]) -> bool {
        let o = others(self.k);
        if !e[self.k].inside(self.p) {
            return false;
        }
        let dp = e[self.k].sub(I::pt(self.p0));
        for a in 0..3 {
            let zz = e[o[a]].sub(I::pt(self.y0[a])).sub(dp.scale(self.v[a]));
            if !zz.strictly_inside(self.z[a]) {
                return false;
            }
        }
        true
    }
    /// certified enclosure of d s_j / d p over the tube, j != pivot
    fn slope(&self, j: usize) -> I {
        let o = others(self.k);
        let a = o.iter().position(|&x| x == j).unwrap();
        I::new(dn(self.v[a] - self.beta), up(self.v[a] + self.beta))
    }
}

// ---------------------------------------------------------------- labelled squares

#[derive(Clone)]
struct Lab {
    sq: usize,
    lab: usize,
    cell: Cell,
    s: [Q; 4],
    thr2: Q, // squared reach of the loop arc x1 -> x4
    small: bool,
}

fn param_on_side(vq: &[Pt], side: usize, p: &Pt) -> Q {
    let n = vq.len();
    let a = &vq[side];
    let b = &vq[(side + 1) % n];
    let dx = &b.0 - &a.0;
    let dy = &b.1 - &a.1;
    ((&p.0 - &a.0) * &dx + (&p.1 - &a.1) * &dy) / (&dx * &dx + &dy * &dy)
}
fn q_point(vq: &[Pt], side: usize, s: &Q) -> Pt {
    let n = vq.len();
    let a = &vq[side];
    let b = &vq[(side + 1) % n];
    (&a.0 + s * (&b.0 - &a.0), &a.1 + s * (&b.1 - &a.1))
}
fn qd2(p: &Pt, q: &Pt) -> Q {
    let dx = &p.0 - &q.0;
    let dy = &p.1 - &q.1;
    &dx * &dx + &dy * &dy
}
/// squared reach of the loop arc from (c1,s1) forward to (c4,s4), exact.
fn reach2_exact(vq: &[Pt], c1: usize, s1: &Q, c4: usize, s4: &Q) -> Q {
    let n = vq.len();
    let x1 = q_point(vq, c1, s1);
    let x4 = q_point(vq, c4, s4);
    let mut m = qd2(&x1, &x4);
    let cnt = if c4 == c1 {
        if s4 > s1 {
            0
        } else {
            n
        }
    } else {
        (c4 + n - c1) % n
    };
    for i in 1..=cnt {
        let d = qd2(&x1, &vq[(c1 + i) % n]);
        if d > m {
            m = d;
        }
    }
    m
}

struct SqInfo {
    labs: Vec<Lab>,
    nsq: usize,
    ncyclic: usize,
    families: usize,
    nongeneric: Vec<String>,
}

fn labelled_squares(vq: &[Pt], r2: &Q) -> SqInfo {
    let sq = exact::inscribed_squares(vq);
    let mut labs = Vec::new();
    let mut ncyclic = 0;
    let mut nongeneric = Vec::new();
    for (si, s) in sq.squares.iter().enumerate() {
        let par: Vec<Q> = (0..4).map(|j| param_on_side(vq, s.edges[j], &s.corners[j])).collect();
        if par.iter().any(|p| p.is_zero() || p.is_one()) {
            nongeneric.push(format!("square {si} has a corner at a vertex"));
            continue;
        }
        let mut idx = [0usize, 1, 2, 3];
        idx.sort_by(|&a, &b| (s.edges[a], par[a].clone()).cmp(&(s.edges[b], par[b].clone())));
        // cyclic iff sorted order is a rotation of 0123 or 3210, i.e. idx[0], idx[2] opposite
        let opp = (idx[0] + 2) % 4 == idx[2] && (idx[1] + 2) % 4 == idx[3];
        if !opp {
            continue;
        }
        ncyclic += 1;
        for lab in 0..4 {
            let o = [idx[lab], idx[(lab + 1) % 4], idx[(lab + 2) % 4], idx[(lab + 3) % 4]];
            let cell = [s.edges[o[0]], s.edges[o[1]], s.edges[o[2]], s.edges[o[3]]];
            let ss = [par[o[0]].clone(), par[o[1]].clone(), par[o[2]].clone(), par[o[3]].clone()];
            let thr2 = reach2_exact(vq, cell[0], &ss[0], cell[3], &ss[3]);
            let small = thr2 < *r2;
            labs.push(Lab { sq: si, lab, cell, s: ss, thr2, small });
        }
    }
    SqInfo { labs, nsq: sq.squares.len(), ncyclic, families: sq.families.len(), nongeneric }
}

// ---------------------------------------------------------------- tracing

#[derive(Clone, Debug)]
enum End {
    Square(usize), // index into labs
    Top { t4: f64, sharp: bool },
    Undecided(String),
}

#[derive(Clone)]
struct Piece {
    x1: I,    // tau of x1
    x4u: I,   // unwrapped tau of x4 (in (x1, x1 + n))
    reach_hi: f64,
}

struct Arc {
    start: usize,
    end: End,
    steps: usize,
    walls: usize,
    reach_hi: f64,
    reach_lo: f64,
    pieces: Vec<Piece>,
    conv: usize,    // certified end enclosures of convex type (theta < 2pi/3)
    crossed: usize, // of crossed type
    tyund: usize,   // type not decided
}

fn tau(cell: &Cell, s: &[I; 4], i: usize) -> I {
    I::pt(cell[i] as f64).add(s[i])
}

/// upper bound of the reach of the loop arc x1 -> x4 over a box; also lower bound.
fn reach_box(pl: &Poly, cell: &Cell, s: &[I; 4]) -> (f64, f64) {
    let n = pl.n;
    let x1 = pl.point(cell[0], s[0]);
    let x4 = pl.point(cell[3], s[3]);
    let d = d2i(&x1, &x4);
    let (mut lo, mut hi) = (d.lo, d.hi);
    let cnt = if cell[3] == cell[0] { n } else { (cell[3] + n - cell[0]) % n };
    for i in 1..=cnt {
        let d = d2i(&x1, &pl.a[(cell[0] + i) % n]);
        lo = lo.max(d.lo);
        hi = hi.max(d.hi);
    }
    (dn(lo.max(0.0).sqrt()), up(hi.sqrt()))
}

fn piece_of(pl: &Poly, cell: &Cell, hull: &[I; 4]) -> Piece {
    let n = pl.n as f64;
    let x1 = tau(cell, hull, 0);
    let mut x4 = tau(cell, hull, 3);
    if cell[3] <= cell[0] {
        x4 = x4.add(I::pt(n));
    }
    let (_, hi) = reach_box(pl, cell, hull);
    Piece { x1, x4u: x4, reach_hi: hi }
}

struct Cfg {
    eta: f64,
    maxsteps: usize,
    hmax: f64,
}

fn trace(pl: &Poly, labs: &[Lab], bycell: &HashMap<Cell, Vec<usize>>, start: usize, cfg: &Cfg) -> Arc {
    let n = pl.n;
    let lab = &labs[start];
    let mut cell = lab.cell;
    let mut e: [I; 4] = [qi(&lab.s[0]), qi(&lab.s[1]), qi(&lab.s[2]), qi(&lab.s[3])];
    let mut ko: Option<(usize, f64)> = None;
    let mut h = 1e-3f64;
    let mut arc = Arc { start, end: End::Undecided("not finished".into()), steps: 0, walls: 0, reach_hi: 0.0, reach_lo: 0.0, pieces: Vec::new(), conv: 0, crossed: 0, tyund: 0 };
    let loc = |cell: &Cell, e: &[I; 4]| -> String {
        format!("cell {:?} s = ({:.9}, {:.9}, {:.9}, {:.9})", cell, e[0].mid(), e[1].mid(), e[2].mid(), e[3].mid())
    };
    let mut first = true;
    let mut force: Option<usize> = None;
    let dbg = std::env::var("ZDEBUG").is_ok();
    let mut why = "";
    loop {
        if arc.steps >= cfg.maxsteps {
            arc.end = End::Undecided(format!("step limit {} at {}", cfg.maxsteps, loc(&cell, &e)));
            return arc;
        }
        let c = [e[0].mid(), e[1].mid(), e[2].mid(), e[3].mid()];
        // certified data at the current enclosure
        let (rlo, _) = reach_box(pl, &cell, &e);
        arc.reach_lo = arc.reach_lo.max(rlo);
        // gap t4 (from x4 forward to x1)
        let t1 = tau(&cell, &e, 0);
        let t4 = tau(&cell, &e, 3);
        let mut g4 = t1.sub(t4);
        if g4.hi <= 0.0 || (cell[0] < cell[3]) {
            g4 = g4.add(I::pt(n as f64));
        }
        if cell[0] == cell[3] && g4.lo > (n as f64) - 1.0 {
            // same side, x4 before x1: gap is s1 - s4
            g4 = e[0].sub(e[3]);
        }
        if !first && g4.hi < cfg.eta {
            let t2 = tau(&cell, &e, 1);
            let t3 = tau(&cell, &e, 2);
            let mut g2 = t3.sub(t2);
            if g2.lo < 0.0 {
                g2 = g2.add(I::pt(n as f64));
            }
            let sharp = (n as f64) - g2.lo < 100.0 * cfg.eta;
            arc.end = End::Top { t4: g4.hi, sharp };
            return arc;
        }
        if !first {
            // type: convex iff 2 (x1 - x2).(x3 - x2) < |x2 x3|^2  (cos phi < 1/2, theta < 2pi/3)
            let x: Vec<[I; 2]> = (0..4).map(|i| pl.point(cell[i], e[i])).collect();
            let dot = x[0][0].sub(x[1][0]).mul(x[2][0].sub(x[1][0])).add(x[0][1].sub(x[1][1]).mul(x[2][1].sub(x[1][1])));
            let tv = dot.scale(2.0).sub(d2i(&x[1], &x[2]));
            if tv.hi < 0.0 {
                arc.conv += 1;
            } else if tv.lo > 0.0 {
                arc.crossed += 1;
            } else {
                arc.tyund += 1;
            }
            let ee = eval(pl, &cell, &e);
            if ee.delta.hi < 0.0 {
                arc.end = End::Undecided(format!("delta < 0 without a matched square at {}", loc(&cell, &e)));
                return arc;
            }
        }
        let (_, jf, _, ddf) = feval(pl, &cell, &c);
        let Some(mut t) = tangent(&jf) else {
            arc.end = End::Undecided(format!("no tangent at {}", loc(&cell, &e)));
            return arc;
        };
        match ko {
            Some((k0, d0)) => {
                if t[k0] * d0 < 0.0 {
                    for x in t.iter_mut() {
                        *x = -*x;
                    }
                }
            }
            None => {
                let dd: f64 = (0..4).map(|q| ddf[q] * t[q]).sum();
                if dd < 0.0 {
                    for x in t.iter_mut() {
                        *x = -*x;
                    }
                }
            }
        }
        // nearest wall along the tangent
        let mut jstar = 0;
        let mut tstar = f64::INFINITY;
        for j in 0..4 {
            if t[j].abs() < 1e-12 {
                continue;
            }
            let dist = if t[j] > 0.0 { 1.0 - c[j] } else { c[j] };
            let tt = dist / t[j].abs();
            if tt < tstar {
                tstar = tt;
                jstar = j;
            }
        }
        let mut wall = false;
        let mut k = match ko {
            Some((k0, _)) => {
                let best = (0..4).max_by(|&a, &b| t[a].abs().partial_cmp(&t[b].abs()).unwrap()).unwrap();
                if t[best].abs() > 2.0 * t[k0].abs() {
                    best
                } else {
                    k0
                }
            }
            None => (0..4).max_by(|&a, &b| t[a].abs().partial_cmp(&t[b].abs()).unwrap()).unwrap(),
        };
        if tstar < 3.0 * h && t[jstar].abs() > 1e-4 {
            k = jstar;
            wall = true;
        }
        if let Some(fk) = force {
            // just crossed a wall: the crossing corner is the pivot of the first tube on the new cell
            k = fk;
            wall = false;
        }
        let d = if t[k] > 0.0 { 1.0 } else { -1.0 };
        let o = others(k);
        let v = [t[o[0]] / t[k], t[o[1]] / t[k], t[o[2]] / t[k]];
        let mut pend = if wall {
            if d > 0.0 {
                1.0
            } else {
                0.0
            }
        } else {
            let lim = if force.is_some() { h } else { h.min(0.5 * tstar) };
            c[k] + d * lim * t[k].abs()
        };
        if pend >= 1.0 {
            pend = 1.0;
            wall = true;
        }
        if pend <= 0.0 {
            pend = 0.0;
            wall = true;
        }
        let p = e[k].hull(I::pt(pend));
        let mut okstep = false;
        let mut found: Option<usize> = None;
        let mut found_two: Option<(usize, usize)> = None;
        let mut enew = e;
        'attempt: {
            let Some(tb) = tube(pl, &cell, &c, k, p, &v, -1.0) else { why = "krawczyk"; break 'attempt };
            // stay on the sides
            for j in 0..4 {
                if tb.hull[j].lo < 0.0 || tb.hull[j].hi > 1.0 {
                    why = "hull leaves the sides";
                    break 'attempt;
                }
            }
            if !tb.contains(&e) {
                why = "start enclosure not in tube";
                break 'attempt;
            }
            match ko {
                Some((k0, d0)) => {
                    if k0 != k {
                        let sl = tb.slope(k0);
                        // d s_k0 / d p has a definite sign, and s_k0 keeps moving in d0
                        if !(sl.lo > 0.0 || sl.hi < 0.0) {
                            why = "old pivot slope sign";
                            break 'attempt;
                        }
                        let sg = if sl.lo > 0.0 { 1.0 } else { -1.0 };
                        if sg * d != d0 {
                            why = "old pivot would turn back";
                            break 'attempt;
                        }
                    } else if d != d0 {
                        break 'attempt;
                    }
                }
                None => {
                    // d delta / dp certified, delta increases in direction d
                    let et = eval(pl, &cell, &tb.hull);
                    let mut dd = et.dd[k];
                    for a in 0..3 {
                        dd = dd.add(et.dd[o[a]].mul(tb.slope(o[a])));
                    }
                    if !(dd.lo > 0.0 || dd.hi < 0.0) {
                        break 'attempt;
                    }
                    let sg = if dd.lo > 0.0 { 1.0 } else { -1.0 };
                    if sg * d <= 0.0 {
                        break 'attempt;
                    }
                }
            }
            // end enclosure at pend
            let mut cn = [0.0; 4];
            cn[k] = pend;
            for a in 0..3 {
                cn[o[a]] = c[o[a]] + (pend - c[k]) * v[a];
            }
            if !newton_fixed(pl, &cell, &mut cn, k) {
                why = "newton";
                break 'attempt;
            }
            let mut te = None;
            for rr in [1e-11, 1e-9, 1e-7] {
                if let Some(x) = tube(pl, &cell, &cn, k, I::pt(pend), &v, rr) {
                    te = Some(x);
                    break;
                }
            }
            let Some(te) = te else { why = "end enclosure"; break 'attempt };
            if !tb.contains(&te.hull) {
                why = "end enclosure not in tube";
                break 'attempt;
            }
            // labelled squares in the tube
            if let Some(list) = bycell.get(&cell) {
                for &qi_ in list {
                    if first && qi_ == start {
                        continue;
                    }
                    let q = &labs[qi_];
                    let qb = [qi(&q.s[0]), qi(&q.s[1]), qi(&q.s[2]), qi(&q.s[3])];
                    if qi_ == start {
                        continue;
                    }
                    if tb.contains(&qb) {
                        // F1: never choose between two labelled squares in one tube
                        if let Some(prev) = found {
                            if prev != qi_ {
                                found_two = Some((prev, qi_));
                            }
                        }
                        found = Some(qi_);
                    }
                }
            }
            arc.pieces.push(piece_of(pl, &cell, &tb.hull));
            let (_, rhi) = reach_box(pl, &cell, &tb.hull);
            arc.reach_hi = arc.reach_hi.max(rhi);
            enew = te.hull;
            okstep = true;
        }
        if !okstep {
            if dbg && h < 1e-12 {
                eprintln!("fail: {why} k={k} wall={wall} pend={pend} h={h:e} t={t:?} c={c:?} cell={cell:?} tstar={tstar:e} jstar={jstar}");
            }
            h *= 0.5;
            if h < 1e-14 {
                arc.end = End::Undecided(format!("step underflow ({why}) at {}", loc(&cell, &e)));
                return arc;
            }
            continue;
        }
        arc.steps += 1;
        first = false;
        if let Some((qa, qb_)) = found_two {
            arc.end = End::Undecided(format!(
                "two labelled squares in one tube (sq{} lab{} and sq{} lab{}); which is met first is not certified",
                labs[qa].sq, labs[qa].lab, labs[qb_].sq, labs[qb_].lab
            ));
            return arc;
        }
        if let Some(q) = found {
            arc.end = End::Square(q);
            return arc;
        }
        e = enew;
        ko = Some((k, d));
        force = None;
        if wall {
            // the pivot corner is exactly at a vertex: move it to the adjacent side
            arc.walls += 1;
            if pend == 1.0 {
                cell[k] = (cell[k] + 1) % n;
                e[k] = I::pt(0.0);
                ko = Some((k, 1.0));
                force = Some(k);
            } else {
                cell[k] = (cell[k] + n - 1) % n;
                e[k] = I::pt(1.0);
                ko = Some((k, -1.0));
                force = Some(k);
            }
        }
        h = (h * 1.6).min(cfg.hmax);
    }
}

// ---------------------------------------------------------------- level-1 loop and pair test

struct Sat {
    swallowed: Vec<usize>, // arc indices (by start label)
    top_swallowed: bool,
    undecided_swallowed: bool,
    reach_hi: f64,
    verdict: String,
}

/// upper bound, as a length in tau, of the bridged first-exit arc at radius rr for x1 in [a,b] on side i
fn first_exit_len(pl: &Poly, i: usize, a: f64, b: f64, rr2: f64, sub: usize) -> f64 {
    let n = pl.n;
    let seg = pl.point(i, I::new(a, b));
    for step in 1..=(n * sub) {
        // sample points after the end b of the piece, in steps of 1/sub of a side
        let pos = (i as f64) + 1.0 + (step - 1) as f64 / sub as f64; // tau, starting at the next vertex
        let side = (pos.floor() as usize) % n;
        let s = pos - pos.floor();
        let q = pl.point(side, I::pt(s));
        if d2i(&seg, &q).lo > rr2 {
            return pos - ((i as f64) + a);
        }
    }
    n as f64
}

fn saturate(pl: &Poly, labs: &[Lab], arcs: &[Arc], t_bridge: Option<usize>, r: f64, rho_hi: f64, out: &mut String) -> Sat {
    let n = pl.n;
    let nf = n as f64;
    let grid = 256usize;
    let g = n * grid;
    let w = 1.0 / grid as f64;
    let arc_of: HashMap<usize, usize> = arcs.iter().enumerate().map(|(i, a)| (a.start, i)).collect();
    let mut sw: Vec<bool> = vec![false; arcs.len()];
    let mut k_out = 0usize;
    for (i, a) in arcs.iter().enumerate() {
        if labs[a.start].small {
            sw[i] = true;
            let other_small = matches!(a.end, End::Square(q) if labs[q].small);
            if !other_small {
                k_out += 1;
            }
        }
    }
    // the same arc seen from its other end
    let partner = |i: usize| -> Option<usize> {
        if let End::Square(q) = arcs[i].end {
            arc_of.get(&q).copied()
        } else {
            None
        }
    };
    for i in 0..arcs.len() {
        if sw[i] {
            if let Some(j) = partner(i) {
                sw[j] = true;
            }
        }
    }
    match t_bridge {
        Some(t) => {
            if t == k_out {
                out.push_str(&format!("level 1: T(r) = {t} = number of r-small labellings whose arc ends outside the r-small labellings: every such arc crosses the bridged graph exactly once and NO other arc of Z crosses it (certified, given the exact count T)\n"));
            } else {
                out.push_str(&format!("level 1: T(r) = {t} but {k_out} r-small labellings have arcs ending outside: {} bridge crossings are NOT attributed (UNDECIDED: other arcs may cross the bridges)\n", t as i64 - k_out as i64));
            }
        }
        None => out.push_str("level 1: no bridge count available (UNDECIDED whether other arcs cross the bridges)\n"),
    }
    // iterate: raise over swallowed arcs; swallow square-ended arcs with a box possibly below
    let mut len = vec![0.0f64; g]; // upper bound of L on grid cell, raised part only
    let mut rounds = 0;
    loop {
        rounds += 1;
        for x in len.iter_mut() {
            *x = 0.0;
        }
        for (i, a) in arcs.iter().enumerate() {
            if !sw[i] {
                continue;
            }
            for p in &a.pieces {
                let g0 = ((p.x1.lo / w).floor() as i64).max(0) as usize;
                let g1 = ((p.x1.hi / w).floor() as i64).max(0) as usize;
                for gg in g0..=g1 {
                    let gi = gg % g;
                    let l = p.x4u.hi - p.x1.lo;
                    if l > len[gi] {
                        len[gi] = l;
                    }
                }
            }
        }
        let mut changed = false;
        for (i, a) in arcs.iter().enumerate() {
            if sw[i] {
                continue;
            }
            let mut below = false;
            for p in &a.pieces {
                let g0 = ((p.x1.lo / w).floor() as i64).max(0) as usize;
                let g1 = ((p.x1.hi / w).floor() as i64).max(0) as usize;
                for gg in g0..=g1 {
                    let gi = gg % g;
                    // possibly below the raised loop: lambda_lo <= L_hi
                    if len[gi] > 0.0 && p.x4u.lo - p.x1.hi <= len[gi] {
                        below = true;
                    }
                }
                if below {
                    break;
                }
            }
            if below {
                sw[i] = true;
                if let Some(j) = partner(i) {
                    sw[j] = true;
                }
                changed = true;
            }
        }
        if !changed || rounds > 50 {
            break;
        }
    }
    let swallowed: Vec<usize> = (0..arcs.len()).filter(|&i| sw[i]).collect();
    let top_swallowed = swallowed.iter().any(|&i| matches!(arcs[i].end, End::Top { .. }));
    let undecided_swallowed = swallowed.iter().any(|&i| matches!(arcs[i].end, End::Undecided(_)));
    let reach_hi = swallowed.iter().map(|&i| arcs[i].reach_hi).fold(0.0f64, f64::max);
    out.push_str(&format!(
        "swallowed arcs (by start labelling): {}\n",
        swallowed.iter().map(|&i| format!("sq{} lab{}", labs[arcs[i].start].sq, labs[arcs[i].start].lab)).collect::<Vec<_>>().join(", ")
    ));
    let verdict;
    if swallowed.is_empty() {
        verdict = "nothing swallowed: the loop is first exit itself; ADMISSIBLE (Corollary nb:W1)".to_string();
    } else if undecided_swallowed {
        verdict = "UNDECIDED: a swallowed arc could not be traced to its end".to_string();
    } else if top_swallowed {
        verdict = "NOT ADMISSIBLE (O1): a swallowed arc runs to the top (t4 < eta certified), so the saturated loop has an arc missing less than eta of the curve".to_string();
    } else if reach_hi < 2.0 * r {
        verdict = format!("level-1 loop ADMISSIBLE by Corollary nb:W1: every raised arc has reach <= {:.4} r < 2 r <= 2 rho (certified)", reach_hi / r);
    } else {
        // pair test on the grid
        let mut full = len.clone();
        let rr2 = up(rho_hi * rho_hi);
        for gi in 0..g {
            let side = gi / grid;
            let a = (gi % grid) as f64 * w;
            let fe = first_exit_len(pl, side, a, a + w, rr2, 16);
            if fe > full[gi] {
                full[gi] = fe;
            }
        }
        let mut bad: Option<(usize, usize)> = None;
        'outer: for gi in 0..g {
            if len[gi] <= 0.0 {
                continue;
            }
            let (g0, g1) = (gi as f64 * w, gi as f64 * w + w);
            for hi_ in 0..g {
                let (h0, h1) = (hi_ as f64 * w, hi_ as f64 * w + w);
                let (dmin, dmax) = if hi_ == gi {
                    if full[gi] >= nf - w {
                        bad = Some((gi, hi_));
                        break 'outer;
                    }
                    continue;
                } else if hi_ > gi {
                    (h0 - g1, h1 - g0)
                } else {
                    (h0 - g1 + nf, h1 - g0 + nf)
                };
                let lo = dmin.max(nf - full[hi_]);
                let hi2 = dmax.min(full[gi]);
                if lo <= hi2 {
                    bad = Some((gi, hi_));
                    break 'outer;
                }
            }
        }
        verdict = match bad {
            None => format!("level-1 loop ADMISSIBLE by the pair test (Theorem nb:pair): no two arcs cover; largest raised reach <= {:.4} r (certified)", reach_hi / r),
            Some((a, b)) => format!(
                "UNDECIDED: a cover by two arcs is not excluded by the grid test (x1 near tau {:.3} with length bound {:.3}, and tau {:.3} with length bound {:.3}, n = {})",
                a as f64 * w, full[a], b as f64 * w, full[b], n
            ),
        };
    }
    // F2: other (unswallowed) arcs that are undecided have untraced parts not tested against the loop
    let n_und_other = arcs.iter().enumerate().filter(|(i, a)| matches!(a.end, End::Undecided(_)) && !swallowed.contains(i)).count();
    let verdict = if n_und_other > 0 && verdict.contains("ADMISSIBLE") && !verdict.starts_with("NOT ADMISSIBLE") {
        format!("{verdict} (level 1; {n_und_other} arcs undecided, their untraced parts not tested)")
    } else {
        verdict
    };
    Sat { swallowed, top_swallowed, undecided_swallowed, reach_hi, verdict }
}

// ---------------------------------------------------------------- driver

fn q_from_f64(x: f64) -> Q {
    Q::from_f64(x).expect("finite")
}

fn run_dir(name: &str, vq: Vec<Pt>, dirname: &str, r: f64, rho_hi: f64, bridge: Option<(usize, usize)>, cfg: &Cfg, threads: usize) -> (String, String) {
    let t0 = std::time::Instant::now();
    let pl = Poly::new(vq.clone());
    let r2 = {
        let q = q_from_f64(r);
        &q * &q
    };
    let info = labelled_squares(&vq, &r2);
    let labs = info.labs;
    let mut bycell: HashMap<Cell, Vec<usize>> = HashMap::new();
    for (i, l) in labs.iter().enumerate() {
        bycell.entry(l.cell).or_default().push(i);
    }
    let next = AtomicUsize::new(0);
    let res: Mutex<Vec<Option<Arc>>> = Mutex::new((0..labs.len()).map(|_| None).collect());
    std::thread::scope(|sc| {
        for _ in 0..threads.max(1) {
            sc.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= labs.len() {
                    break;
                }
                let a = trace(&pl, &labs, &bycell, i, cfg);
                res.lock().unwrap()[i] = Some(a);
            });
        }
    });
    let arcs: Vec<Arc> = res.into_inner().unwrap().into_iter().map(|x| x.unwrap()).collect();
    let mut out = String::new();
    out.push_str(&format!(
        "## {name} [{dirname}]  n = {}  squares {} (cyclic {}, families {})  labellings {}  r = {:.9} (r <= rho proved by bridgex), rho <= {:.9}\n",
        pl.n,
        info.nsq,
        info.ncyclic,
        info.families,
        labs.len(),
        r,
        rho_hi
    ));
    for s in &info.nongeneric {
        out.push_str(&format!("NOT GENERIC: {s}\n"));
    }
    if info.families > 0 {
        out.push_str("NOT GENERIC: sliding families of squares; the list of squares is incomplete\n");
    }
    let thr = |l: &Lab| -> f64 { exact::f(&l.thr2).sqrt() / r };
    let (mut n_sq, mut n_top, mut n_und, mut n_same, mut sym_bad) = (0, 0, 0, 0, 0);
    for a in &arcs {
        let l = &labs[a.start];
        let endtxt = match &a.end {
            End::Square(q) => {
                n_sq += 1;
                let m = &labs[*q];
                if m.sq == l.sq {
                    n_same += 1;
                }
                // symmetry: the arc from q must end at l
                if let End::Square(back) = arcs[*q].end {
                    if back != a.start {
                        sym_bad += 1;
                    }
                } else {
                    sym_bad += 1;
                }
                format!("SQUARE sq{} lab{} (threshold {:.4} r{}){}", m.sq, m.lab, thr(m), if m.small { ", r-small" } else { "" }, if m.sq == l.sq { "  [SAME SQUARE]" } else { "" })
            }
            End::Top { t4, sharp } => {
                n_top += 1;
                format!("TOP ({}; t4 < {:.1e} certified)", if *sharp { "sharp vertex" } else { "triangle" }, t4)
            }
            End::Undecided(s) => {
                n_und += 1;
                format!("UNDECIDED: {s}")
            }
        };
        out.push_str(&format!(
            "ARC sq{} lab{} threshold {:.4} r {} -> {}  | reach/r in [{:.4}, {:.4}]  tubes {} walls {}  type {}\n",
            l.sq,
            l.lab,
            thr(l),
            if l.small { "(r-small)" } else { "" },
            endtxt,
            a.reach_lo / r,
            a.reach_hi / r,
            a.steps,
            a.walls,
            if a.crossed == 0 && a.tyund == 0 { "convex (certified at every tube end)".to_string() } else { format!("convex {} crossed {} undecided {}", a.conv, a.crossed, a.tyund) }
        ));
    }
    let nsmall = labs.iter().filter(|l| l.small).count();
    out.push_str(&format!(
        "ends: {} labellings: {} end at a labelled square ({} arcs square-square, {} of the ends at the same square), {} at the top, {} undecided; symmetry failures {}\n",
        labs.len(),
        n_sq,
        n_sq / 2,
        n_same,
        n_top,
        n_und,
        sym_bad
    ));
    if sym_bad > 0 {
        out.push_str(&format!("SYMMETRY FAILURES: {sym_bad} -- the ARC lines of this report must not be used\n"));
        eprintln!("ztrace: {name} {dirname}: {sym_bad} symmetry failures; ARC lines not to be used");
    }
    let mut tb = None;
    if let Some((t, b)) = bridge {
        tb = Some(t);
        out.push_str(&format!(
            "bridgex: T = {t}, B = {b}; r-small labellings here: {nsmall} {}; parity T = B: {}\n",
            if b == nsmall { "(agrees)" } else { "(DISAGREES with bridgex B)" },
            if t % 2 == nsmall % 2 { "holds" } else { "FAILS" }
        ));
    }
    // small labellings: where do they go
    for a in &arcs {
        let l = &labs[a.start];
        if l.small {
            let txt = match &a.end {
                End::Square(q) => {
                    let m = &labs[*q];
                    if m.sq == l.sq {
                        "another labelling of the SAME square (O2)".to_string()
                    } else if m.small {
                        "another r-small labelling".to_string()
                    } else {
                        format!("a labelling of another square, threshold {:.4} r", thr(m))
                    }
                }
                End::Top { .. } => "the TOP (O1)".to_string(),
                End::Undecided(_) => "UNDECIDED".to_string(),
            };
            out.push_str(&format!("SMALL sq{} lab{} (threshold {:.4} r): its arc ends at {}\n", l.sq, l.lab, thr(l), txt));
            if let End::Square(q) = &a.end {
                let mx = thr(l).max(thr(&labs[*q]));
                let (lo, hi) = (a.reach_lo / r, a.reach_hi / r);
                let verdict = if hi <= mx {
                    "HOLDS (certified)".to_string()
                } else if lo > mx * (1.0 + 1e-9) {
                    format!("FAILS (certified): reach >= {:.6} r > {:.6} r", lo, mx)
                } else {
                    format!("holds up to the tube slack: sup reach <= {:.6} r = (1 + {:.2e}) x max end threshold", hi, hi / mx - 1.0)
                };
                out.push_str(&format!("  (M) reach along the arc <= larger end threshold {:.6} r: {}\n", mx, verdict));
            }
        }
    }
    let sat = saturate(&pl, &labs, &arcs, tb, r, rho_hi, &mut out);
    out.push_str(&format!("SATURATION (level 1, square-ended arcs only): {}\n", sat.verdict));
    out.push_str("  not certified: that no arc without a square end (triangle-triangle arcs, closed curves) meets the raised part of the loop\n");
    let secs = t0.elapsed().as_secs_f64();
    out.push_str(&format!("time {:.1} s\n", secs));
    let line = format!(
        "{name}\t{dirname}\tn={}\tlabellings={}\tsmall={}\tsq-ends={}\ttop-ends={}\tundecided={}\tsame-square={}\tsym-fail={}\tT={}\tsat-reach/r<={:.4}\t{}\t{:.0}s\n",
        pl.n,
        labs.len(),
        nsmall,
        n_sq,
        n_top,
        n_und,
        n_same,
        sym_bad,
        tb.map(|t| t.to_string()).unwrap_or("-".into()),
        sat.reach_hi / r,
        sat.verdict.split(':').next().unwrap_or("").split(" by ").next().unwrap_or(""),
        secs
    );
    (out, line)
}

/// Validation, printed before anything else and written at the head of every report file:
/// the interval routines, the exact reach of a loop arc and the labellings, on cases known by
/// hand.  Returns the block.
fn validation(prog: &str) -> String {
    use doorways::selfcheck::{poly, rat, Checks, TRI131415, TRI345};
    let mut c = Checks::new(prog);
    c.library();
    let third = rat(1, 3);
    let x = qi(&third);
    let ex = |v: f64| Q::from_float(v).unwrap_or_else(Q::zero);
    c.case("interval of the rational 1/3 (exact comparison of the two f64 ends with 1/3)", "lo < 1/3 < hi, hi - lo < 1e-15", &format!("[{:e}, {:e}]", x.lo, x.hi), ex(x.lo) < third && third < ex(x.hi) && x.hi - x.lo < 1e-15);
    let s = qi(&rat(1, 10)).add(qi(&rat(2, 10)));
    c.case("outward rounding: [1/10] + [2/10] contains 3/10 (exact comparison)", "lo < 3/10 < hi", &format!("[{:e}, {:e}]", s.lo, s.hi), ex(s.lo) < rat(3, 10) && rat(3, 10) < ex(s.hi));
    let p = I::new(1.0, 2.0).mul(I::new(-1.0, 3.0));
    c.case("[1, 2] * [-1, 3] = [-2, 6], rounded outwards", "lo <= -2, hi >= 6, width < 8 + 1e-14", &format!("[{}, {}]", p.lo, p.hi), p.lo <= -2.0 && p.hi >= 6.0 && p.hi - p.lo < 8.0 + 1e-14);
    let q2 = I::new(-1.0, 2.0).sqr();
    c.case("[-1, 2]^2 = [0, 4]", "lo = 0, 4 <= hi < 4 + 1e-14", &format!("[{}, {}]", q2.lo, q2.hi), q2.lo == 0.0 && q2.hi >= 4.0 && q2.hi < 4.0 + 1e-14);
    let inv = inv3(&[[2.0, 0.0, 0.0], [0.0, 4.0, 0.0], [0.0, 0.0, 5.0]]);
    c.case("inverse of the diagonal matrix (2, 4, 5)", "diagonal (0.5, 0.25, 0.2)", &format!("{:?}", inv.map(|m| [m[0][0], m[1][1], m[2][2]])), inv.map_or(false, |m| m[0][0] == 0.5 && m[1][1] == 0.25 && (m[2][2] - 0.2).abs() < 1e-15 && m[0][1] == 0.0 && m[1][2] == 0.0));
    let sing = inv3(&[[1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [0.0, 1.0, 5.0]]);
    c.case("NEGATIVE inverse of a matrix with two equal rows: none may be returned", "none", if sing.is_none() { "none" } else { "a matrix" }, sing.is_none());
    // reach of the loop arc from x1 forward to x4 on the 3-4-5 triangle (corners (0,0), (4,0), (0,3))
    let t = poly(TRI345);
    c.eq("squared reach of the loop arc from (3, 0) forward to (0, 3/2), triangle 3-4-5 (passes (4, 0) at distance 1 and (0, 3) at distance sqrt 18)", rat(18, 1), reach2_exact(&t, 0, &rat(3, 4), 2, &rat(1, 2)));
    c.eq("squared reach of the loop arc from (1, 0) forward to (3, 0), same side (the straight piece of length 2)", rat(4, 1), reach2_exact(&t, 0, &rat(1, 4), 0, &rat(3, 4)));
    c.eq("squared reach of the loop arc from (3, 0) forward to (1, 0), once round the triangle (farthest corner (0, 3))", rat(18, 1), reach2_exact(&t, 0, &rat(3, 4), 0, &rat(1, 4)));
    // labellings: the 13-14-15 triangle has 3 squares (sides > 6), each cyclic (the curve is
    // convex), 4 labellings each; none is r-small for r = 1, all are for r = 100
    let a = poly(TRI131415);
    let (i1, i2) = (labelled_squares(&a, &rat(1, 1)), labelled_squares(&a, &rat(10000, 1)));
    let cnt = |i: &SqInfo| format!("squares {}, cyclic {}, labellings {}, small {}", i.nsq, i.ncyclic, i.labs.len(), i.labs.iter().filter(|l| l.small).count());
    c.eq("labellings of the triangle 13-14-15, r = 1 (below every side: none small)", "squares 3, cyclic 3, labellings 12, small 0".to_string(), cnt(&i1));
    c.eq("labellings of the triangle 13-14-15, r = 100 (above the diameter: all small)", "squares 3, cyclic 3, labellings 12, small 12".to_string(), cnt(&i2));
    // NEGATIVE: the square in the right angle of the 3-4-5 triangle has a corner at the vertex
    // (0, 0): not in general position, must be reported and not labelled
    let i3 = labelled_squares(&t, &rat(1, 1));
    c.case("NEGATIVE labellings of the triangle 3-4-5: the square with a corner at the vertex (0, 0) must be reported as not generic and left out", "1 square not generic, 4 labellings (of the other square)", &format!("{} not generic, {} labellings", i3.nongeneric.len(), i3.labs.len()), i3.nongeneric.len() == 1 && i3.labs.len() == 4);
    c.finish()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: ztrace FILE INDEX [--dir fwd|rev|both] [--eta 1e-4] [--maxsteps N] [--threads 3] [--out DIR] [--bridgex PATH]");
        std::process::exit(2);
    }
    let vblock = validation("ztrace");
    let file = &args[1];
    let index: usize = args[2].parse().expect("INDEX");
    let mut dir = "both".to_string();
    let mut cfg = Cfg { eta: 1e-4, maxsteps: 3_000_000, hmax: 0.004 };
    let mut threads = 3usize;
    let mut outdir = "results/ztrace".to_string();
    let mut bridgex = "rust/target/release/bridgex".to_string();
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" => {
                dir = args[i + 1].clone();
                i += 1;
            }
            "--eta" => {
                cfg.eta = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--hmax" => {
                cfg.hmax = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--maxsteps" => {
                cfg.maxsteps = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--threads" => {
                threads = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--out" => {
                outdir = args[i + 1].clone();
                i += 1;
            }
            "--bridgex" => {
                bridgex = args[i + 1].clone();
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    let text = std::fs::read_to_string(file).expect("read FILE");
    let lines: Vec<&str> = text.lines().filter(|l| l.contains('|') && !l.trim_start().starts_with('#')).collect();
    let line = lines.get(index).expect("INDEX out of range");
    let (name, poly) = line.split_once('|').unwrap();
    let name = name.trim().to_string();
    let v0 = exact::parse_poly(poly).expect("polygon");
    if !exact::is_simple(&v0) {
        eprintln!("polygon is not simple");
        std::process::exit(1);
    }
    // bridgex: r, T, B per orientation
    let mut rows: HashMap<String, (f64, usize, usize)> = HashMap::new();
    let outp = std::process::Command::new(&bridgex).arg(file).arg(index.to_string()).output();
    match outp {
        Ok(o) => {
            for l in String::from_utf8_lossy(&o.stdout).lines() {
                let c: Vec<&str> = l.split('\t').collect();
                if c.len() > 19 && c[0] == "ROW" {
                    if let (Ok(r), Ok(t), Ok(b)) = (c[6].parse::<f64>(), c[16].parse::<usize>(), c[18].parse::<usize>()) {
                        if c[7].contains("PROVED") {
                            rows.insert(c[3].to_string(), (r, t, b));
                        }
                    }
                }
            }
        }
        Err(e) => eprintln!("bridgex not run: {e}"),
    }
    // rho upper bound
    let eps = Q::new(1.into(), 2000.into());
    let lo2 = exact::enclose_rho(&v0, &eps, 4_000_000).expect("rho");
    let rho_hi = up(exact::f(&exact::sqrt_up(&lo2)) * (1.0 + 1.0 / 2000.0) * (1.0 + 1e-12));
    let rho_lo = dn(exact::f(&exact::sqrt_down(&lo2)) * (1.0 - 1e-12));
    std::fs::create_dir_all(&outdir).ok();
    let safe: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    for dname in ["fwd", "rev"] {
        if dir != "both" && dir != dname {
            continue;
        }
        let mut vq = v0.clone();
        if dname == "rev" {
            vq.reverse();
        }
        let (r, bridge) = match rows.get(dname) {
            Some(&(r, t, b)) => (r, Some((t, b))),
            None => (dn(0.999 * rho_lo), None),
        };
        let (rep, line) = run_dir(&name, vq, dname, r, rho_hi, bridge, &cfg, threads);
        print!("{rep}");
        std::fs::write(format!("{outdir}/{safe}_{dname}.txt"), format!("{vblock}{rep}")).ok();
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")) {
            let _ = f.write_all(line.as_bytes());
            let _ = f.flush();
        }
    }
}
