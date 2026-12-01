//! satcheck: how far do the certified arcs of ztrace go for (K*)?
//!
//! Built on a copy of bin/ztrace.rs (interval arithmetic, tubes with a parametric Krawczyk test,
//! exact squares); see that file for what a tube certifies.  New here:
//!
//!  * THE RAISED REGION IS SEARCHED.  After the level-1 arcs (arcs of special trapezoids from
//!    r-small labellings that leave the first-exit hypograph) are taken in, the loop is raised
//!    over them.  Every pair (x1, x4) with  reach of the loop arc > r  (above the bridged first
//!    exit) and  length <= the raised loop (an upper bound on a grid in x1)  is examined, in all
//!    cells (sides for x1..x4, corners in cyclic order), by branch and bound on boxes of side
//!    parameters in outward-rounded interval arithmetic.  A box is
//!      EXCLUDED     if an interval evaluation shows F != 0, or a <= b (not special), or the pair
//!                   is outside the region, or the order on a shared side is wrong;
//!      IDENTIFIED   if it lies in a FAT TUBE of a taken-in arc: a slanted box around a certified
//!                   tube of that arc in which {F = 0} is one graph over the pivot (Krawczyk), so
//!                   every zero in it is a point of that arc;
//!      LEFT OVER    at the minimal width; then a local tube is certified around it: if a
//!                   taken-in arc passes through it, the box is identified; if a labelled
//!                   square lies in it, that square's arc is taken in; otherwise the arc through
//!                   it (existence certified) is traced in both directions with tubes and taken
//!                   in.  Whatever cannot be decided is reported UNDECIDED.
//!    Both types (convex, crossed) and arcs without square ends are covered: the search is over
//!    all zeros of F with a > b, not over arcs from squares.  The parallelogram branch of
//!    {F = 0} has a < b and is excluded by the sign of delta.
//!  * Rounds are repeated until nothing new is taken in: the result is then an upper bound of
//!    the saturated loop L^sat of Proposition nb:sat (conservative: the region is a superset of
//!    the true raised region, and anything possibly in it is taken in), and it is the loop
//!    whose admissibility is tested (Corollary nb:W1 if reach < 2r, else the pair test).
//!    Soundness of "admissible": taking in more only raises the loop.
//!  * Pairs on or below the bridged first exit are not searched: by the exact count T of bridgex
//!    no special trapezoid other than the level-1 arcs lies on a bridge, and none lies on the
//!    graph of first exit proper, so an arc of special trapezoids below the loop stays below.
//!  * Everything is at the radius r of bridgex (r = 0.999 rho_float, r <= rho proved), as in
//!    ztrace; the sliver between r and rho is not examined.
//!  * Data for Theorem 7 of drafts/kstar-proof-attempt.md: winding number W_c of (loop arc +
//!    chord) about an exact interior point c of depth > r at the labelled-square ends of the
//!    taken-in arcs (interval orientation tests, undecided reported); an upper bound of the
//!    closing side b over the taken-in arcs against 2 depth(c); and, exactly, whether the open
//!    base x4x1 at each non-small square end misses P and on which side it lies.
//!
//!   satcheck FILE INDEX [--dir fwd|rev|both] [--threads 3] [--out DIR] [--wmin 2e-6] [--cap N] [--rounds 6]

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

#[derive(Clone)]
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
    Closed,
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
    tubes: Vec<(Cell, Tube)>, // every certified tube of the arc
    b_hi: f64,      // upper bound of the closing side |x4 x1| over the arc
    special: bool,  // delta > 0 certified at some enclosure (generic arcs)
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

/// `gstart`: start at a certified enclosure of a point of M that is not a labelled square, in the
/// direction sign * (tangent oriented so that its largest component is positive).
fn trace(pl: &Poly, labs: &[Lab], bycell: &HashMap<Cell, Vec<usize>>, start: usize, cfg: &Cfg, gstart: Option<(Cell, [I; 4], f64)>) -> Arc {
    let n = pl.n;
    let (mut cell, mut e): (Cell, [I; 4]) = match &gstart {
        Some((c, e0, _)) => (*c, *e0),
        None => {
            let lab = &labs[start];
            (lab.cell, [qi(&lab.s[0]), qi(&lab.s[1]), qi(&lab.s[2]), qi(&lab.s[3])])
        }
    };
    let (cell0, e0) = (cell, e);
    let mut ko: Option<(usize, f64)> = None;
    let mut h = 1e-3f64;
    let mut arc = Arc { start, end: End::Undecided("not finished".into()), steps: 0, walls: 0, reach_hi: 0.0, reach_lo: 0.0, pieces: Vec::new(), conv: 0, crossed: 0, tyund: 0, tubes: Vec::new(), b_hi: 0.0, special: false };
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
            if ee.delta.lo > 0.0 {
                arc.special = true;
            }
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
            None if gstart.is_some() => {
                let best = (0..4).max_by(|&a, &b| t[a].abs().partial_cmp(&t[b].abs()).unwrap()).unwrap();
                if t[best] * gstart.as_ref().unwrap().2 < 0.0 {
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
        let mut closed = false;
        let mut found: Option<usize> = None;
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
                None if gstart.is_some() => {}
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
                        found = Some(qi_);
                    }
                }
            }
            arc.pieces.push(piece_of(pl, &cell, &tb.hull));
            let (_, rhi) = reach_box(pl, &cell, &tb.hull);
            arc.reach_hi = arc.reach_hi.max(rhi);
            {
                let x1 = pl.point(cell[0], tb.hull[0]);
                let x4 = pl.point(cell[3], tb.hull[3]);
                arc.b_hi = arc.b_hi.max(up(d2i(&x1, &x4).hi.sqrt()));
            }
            if gstart.is_some() && arc.steps >= 3 && cell == cell0 && tb.contains(&e0) {
                closed = true;
            }
            arc.tubes.push((cell, tb.clone()));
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
        if let Some(q) = found {
            arc.end = End::Square(q);
            return arc;
        }
        if closed {
            arc.end = End::Closed;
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

// ================================================================ satcheck: the raised region

const GRID: usize = 256;

/// upper bound, as a length in tau, of the bridged first-exit arc at radius rr for x1 in [a,b] on side i
fn first_exit_len(pl: &Poly, i: usize, a: f64, b: f64, rr2: f64, sub: usize) -> f64 {
    let n = pl.n;
    let seg = pl.point(i, I::new(a, b));
    for step in 1..=(n * sub) {
        let pos = (i as f64) + 1.0 + (step - 1) as f64 / sub as f64;
        let side = (pos.floor() as usize) % n;
        let s = pos - pos.floor();
        let q = pl.point(side, I::pt(s));
        if d2i(&seg, &q).lo > rr2 {
            return pos - ((i as f64) + a);
        }
    }
    n as f64
}

/// upper bound of the raised loop on the grid (0 where no taken-in arc has a piece)
fn len_grid(n: usize, arcs: &[Arc], sw: &[bool]) -> Vec<f64> {
    let g = n * GRID;
    let w = 1.0 / GRID as f64;
    let mut len = vec![0.0f64; g];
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
    len
}

/// pair test of Theorem nb:pair on the grid: None = no two arcs cover (certified)
fn pair_test(pl: &Poly, len: &[f64], rho_hi: f64) -> Option<(usize, usize, f64, f64)> {
    let n = pl.n;
    let nf = n as f64;
    let g = n * GRID;
    let w = 1.0 / GRID as f64;
    let mut full = len.to_vec();
    let rr2 = up(rho_hi * rho_hi);
    for gi in 0..g {
        let side = gi / GRID;
        let a = (gi % GRID) as f64 * w;
        let fe = first_exit_len(pl, side, a, a + w, rr2, 16);
        if fe > full[gi] {
            full[gi] = fe;
        }
    }
    for gi in 0..g {
        if len[gi] <= 0.0 {
            continue;
        }
        let (g0, g1) = (gi as f64 * w, gi as f64 * w + w);
        for hi_ in 0..g {
            let (h0, h1) = (hi_ as f64 * w, hi_ as f64 * w + w);
            let (dmin, dmax) = if hi_ == gi {
                if full[gi] >= nf - w {
                    return Some((gi, hi_, full[gi], full[hi_]));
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
                return Some((gi, hi_, full[gi], full[hi_]));
            }
        }
    }
    None
}

struct Fat {
    tb: Tube,
    arc: usize,
}

/// Fat tubes around every certified tube of an arc: a slanted box of radius R >> the thin tube,
/// over a slightly longer pivot interval, in which {F = 0} is still a single graph over the
/// pivot (Krawczyk).  The thin hull lies in it, so that graph is the arc.
fn build_fat(pl: &Poly, arc: &Arc, id: usize, fats: &mut HashMap<Cell, Vec<Fat>>) -> (usize, f64) {
    let mut failed = 0usize;
    let mut rmin = f64::INFINITY;
    let mut rprev = 0.02f64;
    for (cell, tb) in &arc.tubes {
        let o = others(tb.k);
        let mut base = [0.0; 4];
        base[tb.k] = tb.p0;
        for a in 0..3 {
            base[o[a]] = tb.y0[a];
        }
        let wlen = tb.p.hi - tb.p.lo;
        let mut got = None;
        let mut rr = (rprev * 4.0).min(0.05);
        'radius: while rr > 1e-9 {
            for m in [0.5 * wlen + 1e-12, 0.0] {
                let p = I::new(tb.p.lo - m, tb.p.hi + m);
                if let Some(f) = tube(pl, cell, &base, tb.k, p, &tb.v, rr) {
                    if f.contains(&tb.hull) {
                        got = Some(f);
                        break 'radius;
                    }
                }
            }
            rr *= 0.5;
        }
        match got {
            Some(f) => {
                rprev = rr;
                rmin = rmin.min(rr);
                fats.entry(*cell).or_default().push(Fat { tb: f, arc: id });
            }
            None => failed += 1,
        }
    }
    (failed, rmin)
}

#[derive(Clone)]
struct Task {
    cell: Cell,
    k: [usize; 3], // offsets of the sides of x2, x3, x4 from the side of x1 (k4 = n: same side, behind x1)
    s: [I; 4],
}

struct Bnb {
    boxes: u64,
    excluded: u64,
    ident: u64,
    left: Vec<(Cell, [usize; 3], [I; 4])>,
    hit: Vec<usize>,
    capped: bool,
}

/// Branch and bound over a cell: every box is EXCLUDED (no special trapezoid whose pair lies in
/// the raised region), IDENTIFIED (inside a fat tube of a taken-in arc), split, or left over.
fn bnb(pl: &Poly, fats: &HashMap<Cell, Vec<Fat>>, len: &[f64], r: f64, task: &Task, wmin: f64, cap: u64) -> Bnb {
    let n = pl.n;
    let g = n * GRID;
    let mut out = Bnb { boxes: 0, excluded: 0, ident: 0, left: Vec::new(), hit: Vec::new(), capped: false };
    let mut stack: Vec<[I; 4]> = vec![task.s];
    let cell = task.cell;
    let (k2, k3, k4) = (task.k[0], task.k[1], task.k[2]);
    let empty: Vec<Fat> = Vec::new();
    let fl = fats.get(&cell).unwrap_or(&empty);
    let mut hits = vec![false; 0];
    while let Some(s) = stack.pop() {
        out.boxes += 1;
        if out.boxes > cap {
            out.capped = true;
            out.left.push((cell, task.k, s));
            while let Some(s2) = stack.pop() {
                out.left.push((cell, task.k, s2));
            }
            break;
        }
        // order on shared sides
        if (k2 == 0 && s[1].hi <= s[0].lo) || (k2 == k3 && s[2].hi <= s[1].lo) || (k3 == k4 && s[3].hi <= s[2].lo) || (k4 == n && s[3].lo >= s[0].hi) {
            out.excluded += 1;
            continue;
        }
        // the pair (x1, x4): length of the loop arc against the raised loop
        let lam = I::pt(k4 as f64).add(s[3]).sub(s[0]);
        let t_lo = cell[0] as f64 + s[0].lo.max(0.0);
        let t_hi = cell[0] as f64 + s[0].hi.min(1.0);
        let g0 = (t_lo * GRID as f64).floor() as usize;
        let g1 = (t_hi * GRID as f64).floor() as usize;
        let mut lmax = 0.0f64;
        for gg in g0..=g1 {
            lmax = lmax.max(len[gg % g]);
        }
        if lam.lo > lmax {
            out.excluded += 1;
            continue;
        }
        // pairs on or below the bridged first exit: the loop arc stays in the closed r-disc
        let (_, rhi) = reach_box(pl, &cell, &s);
        if rhi <= r {
            out.excluded += 1;
            continue;
        }
        let ev = eval(pl, &cell, &s);
        if ev.f.iter().any(|f| f.lo > 0.0 || f.hi < 0.0) || ev.delta.hi <= 0.0 {
            out.excluded += 1;
            continue;
        }
        let wmax = (0..4).map(|i| s[i].hi - s[i].lo).fold(0.0f64, f64::max);
        if wmax < 0.05 {
            let mut done = false;
            for f in fl {
                if f.tb.contains(&s) {
                    if hits.len() <= f.arc {
                        hits.resize(f.arc + 1, false);
                    }
                    hits[f.arc] = true;
                    done = true;
                    break;
                }
            }
            if done {
                out.ident += 1;
                continue;
            }
        }
        if wmax < wmin {
            out.left.push((cell, task.k, s));
            continue;
        }
        let j = (0..4).max_by(|&a, &b| (s[a].hi - s[a].lo).partial_cmp(&(s[b].hi - s[b].lo)).unwrap()).unwrap();
        let m = s[j].mid();
        let mut a = s;
        let mut b = s;
        a[j] = I::new(s[j].lo, m);
        b[j] = I::new(m, s[j].hi);
        stack.push(a);
        stack.push(b);
    }
    out.hit = (0..hits.len()).filter(|&i| hits[i]).collect();
    out
}

/// all cells whose pair (x1, x4) can lie in the raised region
fn tasks(n: usize, len: &[f64]) -> Vec<Task> {
    let mut v = Vec::new();
    for c1 in 0..n {
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        let mut lmax = 0.0f64;
        for q in 0..GRID {
            let l = len[c1 * GRID + q];
            if l > 0.0 {
                lo = lo.min(q as f64 / GRID as f64);
                hi = hi.max((q + 1) as f64 / GRID as f64);
                lmax = lmax.max(l);
            }
        }
        if lmax <= 0.0 {
            continue;
        }
        let s1 = I::new(lo, hi);
        let kmax = ((lmax + (hi - 0.0)).floor() as usize + 1).min(n);
        for k4 in 1..=kmax {
            for k2 in 0..=k4.min(n - 1) {
                for k3 in k2..=k4.min(n - 1) {
                    // three corners on one side: no trapezoid
                    if (k2 == 0 && k3 == 0) || (k2 == k3 && k3 == k4) || (k4 == n && k2 == 0) {
                        continue;
                    }
                    let cell = [c1, (c1 + k2) % n, (c1 + k3) % n, (c1 + k4) % n];
                    v.push(Task { cell, k: [k2, k3, k4], s: [s1, I::new(0.0, 1.0), I::new(0.0, 1.0), I::new(0.0, 1.0)] });
                }
            }
        }
    }
    v
}

/// winding number about c of: the polygon arc from x1 forward to x4, then the chord back.
/// Intervals; None if an orientation test is undecided or c may lie on the path.
fn winding(pl: &Poly, cell: &Cell, e: &[I; 4], c: &[I; 2]) -> Option<i32> {
    let n = pl.n;
    let x1 = pl.point(cell[0], e[0]);
    let x4 = pl.point(cell[3], e[3]);
    let mut path: Vec<[I; 2]> = vec![x1];
    let cnt = if cell[3] == cell[0] { n } else { (cell[3] + n - cell[0]) % n };
    for i in 1..=cnt {
        path.push(pl.a[(cell[0] + i) % n]);
    }
    path.push(x4);
    let m = path.len();
    let mut w = 0i32;
    for i in 0..m {
        let p = path[i];
        let q = path[(i + 1) % m];
        // is c left of p -> q ?
        let cr = q[0].sub(p[0]).mul(c[1].sub(p[1])).sub(q[1].sub(p[1]).mul(c[0].sub(p[0])));
        let py = p[1].sub(c[1]);
        let qy = q[1].sub(c[1]);
        // decide p.y <= c.y and q.y > c.y etc.
        let below = |y: I| -> Option<bool> {
            if y.hi < 0.0 {
                Some(true)
            } else if y.lo > 0.0 {
                Some(false)
            } else {
                None
            }
        };
        let pb = below(py)?;
        let qb = below(qy)?;
        if pb != qb {
            if cr.lo > 0.0 {
                if pb {
                    w += 1;
                }
            } else if cr.hi < 0.0 {
                if !pb {
                    w -= 1;
                }
            } else {
                return None;
            }
        }
    }
    Some(w)
}

fn q_from_f64(x: f64) -> Q {
    Q::from_f64(x).expect("finite")
}

/// exact: does the open segment a b meet the polygon, and is its midpoint inside?
fn base_side(vq: &[Pt], a: &Pt, b: &Pt) -> (bool, bool) {
    let n = vq.len();
    let two = Q::from_integer(2.into());
    let mid = ((&a.0 + &b.0) / &two, (&a.1 + &b.1) / &two);
    let mut meets = false;
    let orient = |p: &Pt, q: &Pt, x: &Pt| -> Q { (&q.0 - &p.0) * (&x.1 - &p.1) - (&q.1 - &p.1) * (&x.0 - &p.0) };
    for i in 0..n {
        let c = &vq[i];
        let d = &vq[(i + 1) % n];
        // proper crossing, or a vertex of the polygon in the open segment
        let o1 = orient(a, b, c);
        let o2 = orient(a, b, d);
        let o3 = orient(c, d, a);
        let o4 = orient(c, d, b);
        let z = Q::zero();
        if ((o1 > z && o2 < z) || (o1 < z && o2 > z)) && ((o3 > z && o4 < z) || (o3 < z && o4 > z)) {
            meets = true;
        }
        if o1 == z {
            // c on the line a b: strictly between a and b ?
            let t = (&c.0 - &a.0) * (&b.0 - &a.0) + (&c.1 - &a.1) * (&b.1 - &a.1);
            let l = qd2(a, b);
            if t > z && t < l {
                meets = true;
            }
        }
    }
    (meets, exact::inside(vq, &mid))
}

/// An interior rational point of large depth, found in floating point and CHECKED exactly
/// (inside, exact squared depth).  Used when exact::witness_depth finds none.
fn my_witness(vq: &[Pt], vf: &[(f64, f64)]) -> Option<(Pt, Q)> {
    let n = vf.len();
    let depth = |x: f64, y: f64| -> f64 {
        let mut inside = false;
        let mut d = f64::INFINITY;
        for i in 0..n {
            let (ax, ay) = vf[i];
            let (bx, by) = vf[(i + 1) % n];
            if (ay > y) != (by > y) && x < (bx - ax) * (y - ay) / (by - ay) + ax {
                inside = !inside;
            }
            let (ux, uy) = (bx - ax, by - ay);
            let t = (((x - ax) * ux + (y - ay) * uy) / (ux * ux + uy * uy)).clamp(0.0, 1.0);
            let (px, py) = (ax + t * ux - x, ay + t * uy - y);
            d = d.min((px * px + py * py).sqrt());
        }
        if inside {
            d
        } else {
            -d
        }
    };
    let (mut x0, mut x1, mut y0, mut y1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY);
    for &(x, y) in vf {
        x0 = x0.min(x);
        x1 = x1.max(x);
        y0 = y0.min(y);
        y1 = y1.max(y);
    }
    let m = 600;
    let mut best = (f64::NEG_INFINITY, 0.0, 0.0);
    for i in 0..=m {
        for j in 0..=m {
            let x = x0 + (x1 - x0) * i as f64 / m as f64;
            let y = y0 + (y1 - y0) * j as f64 / m as f64;
            let d = depth(x, y);
            if d > best.0 {
                best = (d, x, y);
            }
        }
    }
    let mut h = (x1 - x0).max(y1 - y0) / m as f64;
    while h > 1e-12 * (x1 - x0).max(y1 - y0) {
        let mut moved = false;
        for (dx, dy) in [(h, 0.0), (-h, 0.0), (0.0, h), (0.0, -h), (h, h), (h, -h), (-h, h), (-h, -h)] {
            let d = depth(best.1 + dx, best.2 + dy);
            if d > best.0 {
                best = (d, best.1 + dx, best.2 + dy);
                moved = true;
            }
        }
        if !moved {
            h *= 0.5;
        }
    }
    let p = (Q::from_f64(best.1)?, Q::from_f64(best.2)?);
    if exact::inside(vq, &p) {
        let d2 = exact::bd2(vq, &p);
        Some((p, d2))
    } else {
        None
    }
}

struct Run {
    report: String,
    line: String,
}

fn run_dir(name: &str, vq: Vec<Pt>, dirname: &str, r: f64, rho_hi: f64, lo2: &Q, bridge: Option<(usize, usize)>, cfg: &Cfg, threads: usize, wmin: f64, cap: u64, maxrounds: usize, kmin_only: bool, validate: bool) -> Run {
    let t0 = std::time::Instant::now();
    let pl = Poly::new(vq.clone());
    let n = pl.n;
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
                let a = trace(&pl, &labs, &bycell, i, cfg, None);
                res.lock().unwrap()[i] = Some(a);
            });
        }
    });
    let mut arcs: Vec<Arc> = res.into_inner().unwrap().into_iter().map(|x| x.unwrap()).collect();
    let nlab = labs.len();
    let mut out = String::new();
    out.push_str(&format!(
        "## {name} [{dirname}]  n = {}  squares {} (cyclic {}, families {})  labellings {}  r = {:.9} (r <= rho proved by bridgex), rho <= {:.9}\n",
        n, info.nsq, info.ncyclic, info.families, nlab, r, rho_hi
    ));
    let mut generic = true;
    for s in &info.nongeneric {
        out.push_str(&format!("NOT GENERIC: {s}\n"));
        generic = false;
    }
    if info.families > 0 {
        out.push_str("NOT GENERIC: sliding families of squares\n");
        generic = false;
    }
    let thr = |l: &Lab| -> f64 { exact::f(&l.thr2).sqrt() / r };
    // ---- (K-min): arcs from rho-small labellings and the closing side
    let kline;
    {
        let rho_hi2 = {
            let q = q_from_f64(rho_hi);
            &q * &q
        };
        let vf: Vec<(f64, f64)> = vq.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect();
        let near = lo2 * Q::new(999_999.into(), 1_000_000.into());
        let wit = exact::witness_depth(&vq, &vq, &near, &vf).or_else(|| exact::witness_depth(&vq, &vq, &r2, &vf)).or_else(|| my_witness(&vq, &vf));
        let ksmall: Vec<bool> = labs.iter().map(|l| l.thr2 < rho_hi2).collect();
        let sliver = (0..nlab).filter(|&i| ksmall[i] && !labs[i].small).count();
        out.push_str(&format!(
            "(K-min) labellings with threshold < rho_hi (treated as rho-small): {}, of which {} have threshold in [r, rho_hi)\n",
            ksmall.iter().filter(|&&x| x).count(),
            sliver
        ));
        let mut verdict = "CERTIFIED";
        let mut fails: Vec<String> = Vec::new();
        let mut bmax = 0.0f64;
        match &wit {
            None => {
                if ksmall.iter().any(|&x| x) {
                    verdict = "UNDECIDED";
                }
                out.push_str("(K-min) no interior witness point found (needed only if there are rho-small labellings)\n");
            }
            Some((c, d2)) => {
                let depth = dn(exact::f(d2).sqrt() * (1.0 - 1e-12));
                let ci = [qi(&c.0), qi(&c.1)];
                out.push_str(&format!("(K-min) interior point c, exact depth >= {:.6} r = {:.6} rho_hi; chords through c have length >= 2 depth(c)\n", depth / r, depth / rho_hi));
                for i in 0..nlab {
                    if !ksmall[i] {
                        continue;
                    }
                    let a = &arcs[i];
                    let l = &labs[i];
                    bmax = bmax.max(a.b_hi);
                    // chord through c ?
                    let mut through_und = 0usize;
                    let short = a.b_hi < 2.0 * depth;
                    if !short {
                        for (cl, tb) in &a.tubes {
                            let x1 = pl.point(cl[0], tb.hull[0]);
                            let x4 = pl.point(cl[3], tb.hull[3]);
                            let ux = x4[0].sub(x1[0]);
                            let uy = x4[1].sub(x1[1]);
                            let cr = ux.mul(ci[1].sub(x1[1])).sub(uy.mul(ci[0].sub(x1[0])));
                            if cr.lo > 0.0 || cr.hi < 0.0 {
                                continue;
                            }
                            let t = ux.mul(ci[0].sub(x1[0])).add(uy.mul(ci[1].sub(x1[1])));
                            let l2 = ux.sqr().add(uy.sqr());
                            if t.hi < 0.0 || t.lo > l2.hi {
                                continue;
                            }
                            through_und += 1;
                        }
                    }
                    let es = [qi(&l.s[0]), qi(&l.s[1]), qi(&l.s[2]), qi(&l.s[3])];
                    let w0 = winding(&pl, &l.cell, &es, &ci);
                    let (endtxt, w1, endok) = match &a.end {
                        End::Square(q) => {
                            let m = &labs[*q];
                            let ee = [qi(&m.s[0]), qi(&m.s[1]), qi(&m.s[2]), qi(&m.s[3])];
                            let other_has_small = (0..nlab).any(|j| labs[j].sq == m.sq && ksmall[j]);
                            (
                                format!(
                                    "sq{} lab{} (threshold {:.4} r; {}; {})",
                                    m.sq,
                                    m.lab,
                                    thr(m),
                                    if m.sq == l.sq { "SAME square" } else { "another square" },
                                    if ksmall[*q] { "itself rho-small" } else if other_has_small { "its square has a rho-small labelling, not this one" } else { "its square has no rho-small labelling" }
                                ),
                                winding(&pl, &m.cell, &ee, &ci),
                                true,
                            )
                        }
                        End::Top { t4, .. } => (format!("the TOP (t4 < {:.1e})", t4), None, true),
                        End::Closed => ("closed".to_string(), None, false),
                        End::Undecided(s) => (format!("UNDECIDED: {s}"), None, false),
                    };
                    let hyp = if !endok {
                        "UNDECIDED (arc not traced to its end)"
                    } else if short {
                        "b < 2 depth(c) along the arc: no closing side through c (certified)"
                    } else if through_und == 0 {
                        "b may exceed 2 depth(c), but the closing side never passes through c (certified tube by tube)"
                    } else {
                        "NOT certified: the closing side may pass through c"
                    };
                    if !endok || (!short && through_und > 0) {
                        if verdict == "CERTIFIED" {
                            verdict = "UNDECIDED";
                        }
                        fails.push(format!("sq{} lab{}", l.sq, l.lab));
                    }
                    let wt = |w: Option<i32>| w.map(|x| x.to_string()).unwrap_or("-".into());
                    out.push_str(&format!(
                        "(K-min) ARC sq{} lab{} (threshold {:.4} r): b <= {:.4} r = {:.4} x 2 depth(c); {}; ends at {}; W_c start {} end {}; reach <= {:.4} r; type {}\n",
                        l.sq,
                        l.lab,
                        thr(l),
                        a.b_hi / r,
                        a.b_hi / (2.0 * depth),
                        hyp,
                        endtxt,
                        wt(w0),
                        wt(w1),
                        a.reach_hi / r,
                        if a.crossed == 0 && a.tyund == 0 { "convex" } else { "not all convex" }
                    ));
                    if endok && (short || through_und == 0) && (w0 != Some(0) || (matches!(a.end, End::Square(_)) && w1 != Some(0))) {
                        out.push_str("(K-min)   NOTE: winding numbers are not both 0 although the hypothesis is certified: CHECK\n");
                        if verdict == "CERTIFIED" {
                            verdict = "UNDECIDED";
                        }
                    }
                }
            }
        }
        if !generic {
            verdict = "NOT GENERIC";
        }
        // squares with no rho-small labelling: rho-large; exact side and a non-local pair
        let nsq = labs.iter().map(|l| l.sq).max().map(|x| x + 1).unwrap_or(0);
        let mut large = 0usize;
        let mut large_nonlocal = 0usize;
        let mut ltxt = Vec::new();
        for q in 0..nsq {
            let idx: Vec<usize> = (0..nlab).filter(|&i| labs[i].sq == q).collect();
            if idx.len() != 4 || idx.iter().any(|&i| ksmall[i]) {
                continue;
            }
            large += 1;
            // neighbouring pairs: labelling i has corners y_i, y_{i+1}, ... ; pair (first, second)
            let mut best = Q::zero();
            for &i in &idx {
                let l = &labs[i];
                let a = q_point(&vq, l.cell[0], &l.s[0]);
                // forward arc a -> second corner, and the other arc second corner -> a
                let m1 = reach2_exact(&vq, l.cell[0], &l.s[0], l.cell[1], &l.s[1]);
                let m2 = {
                    let b = q_point(&vq, l.cell[1], &l.s[1]);
                    let mut m = qd2(&a, &b);
                    let (c1, c4) = (l.cell[1], l.cell[0]);
                    let cnt = if c4 == c1 { if l.s[0] > l.s[1] { 0 } else { n } } else { (c4 + n - c1) % n };
                    for k in 1..=cnt {
                        let d = qd2(&a, &vq[(c1 + k) % n]);
                        if d > m {
                            m = d;
                        }
                    }
                    m
                };
                let rch = if m1 < m2 { m1 } else { m2 };
                if rch > best {
                    best = rch;
                }
                // the pair (first corner, fourth corner): the arc through the other corners, and
                // the gap arc from the fourth corner forward to the first
                let m3 = l.thr2.clone();
                let m4 = {
                    let b = q_point(&vq, l.cell[3], &l.s[3]);
                    let mut m = qd2(&a, &b);
                    let (c1, c4) = (l.cell[3], l.cell[0]);
                    let cnt = if c4 == c1 { if l.s[0] > l.s[3] { 0 } else { n } } else { (c4 + n - c1) % n };
                    for k in 1..=cnt {
                        let d = qd2(&a, &vq[(c1 + k) % n]);
                        if d > m {
                            m = d;
                        }
                    }
                    m
                };
                let rch = if m3 < m4 { m3 } else { m4 };
                if rch > best {
                    best = rch;
                }
            }
            let l0 = &labs[idx[0]];
            let side2 = qd2(&q_point(&vq, l0.cell[0], &l0.s[0]), &q_point(&vq, l0.cell[1], &l0.s[1]));
            let nonlocal = best >= rho_hi2;
            if nonlocal {
                large_nonlocal += 1;
            }
            ltxt.push(format!(
                "sq{q}: side^2 = {} (side {:.6} r), largest reach of a neighbouring pair {:.4} rho_hi: {}",
                { let t = side2.to_string(); if t.len() > 60 { format!("{:.6} (exact rational with {} digits)", exact::f(&side2), t.len()) } else { t } },
                exact::f(&side2).sqrt() / r,
                exact::f(&best).sqrt() / rho_hi,
                if nonlocal { "NON-LOCAL (exact)" } else { "reach >= rho not certified by this pair test" }
            ));
        }
        out.push_str(&format!("(K-min) squares with no rho-small labelling (rho-large, exact): {large}; with a neighbouring pair of reach >= rho_hi (exact): {large_nonlocal}\n"));
        for t in &ltxt {
            out.push_str(&format!("(K-min)   {t}\n"));
        }
        out.push_str(&format!(
            "(K-min) VERDICT: hypothesis {verdict}{}; rho-large squares {large}\n",
            if fails.is_empty() { String::new() } else { format!(" (arcs: {})", fails.join(", ")) }
        ));
        kline = format!(
            "KMIN\t{name}\t{dirname}\tn={n}\tsmall-arcs={}\tmax-b/r<={:.4}\thypothesis={verdict}\trho-large-squares={large}\tnonlocal={large_nonlocal}\n",
            ksmall.iter().filter(|&&x| x).count(),
            bmax / r
        );
    }
    if kmin_only {
        let secs = t0.elapsed().as_secs_f64();
        out.push_str(&format!("time {:.1} s\n", secs));
        return Run { report: out, line: kline };
    }
    // ---- level 1 as in ztrace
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
    for i in 0..nlab {
        if sw[i] {
            if let End::Square(q) = arcs[i].end {
                sw[q] = true;
            }
        }
    }
    let nsmall = labs.iter().filter(|l| l.small).count();
    let bridge_ok = match bridge {
        Some((t, b)) => {
            out.push_str(&format!("bridgex: T = {t}, B = {b}; r-small labellings {nsmall}; arcs from r-small labellings leaving the small set: {k_out}\n"));
            t == k_out && b == nsmall
        }
        None => {
            out.push_str("bridgex: no count available\n");
            false
        }
    };
    if bridge_ok {
        out.push_str("level 1: T = number of leaving arcs: each crosses the bridged graph once and NO other special trapezoid lies on a bridge (exact count)\n");
    } else {
        out.push_str("level 1: UNDECIDED whether other special trapezoids lie on the bridges\n");
    }
    let level1: Vec<usize> = (0..nlab).filter(|&i| sw[i]).collect();
    let lvl1_reach = level1.iter().map(|&i| arcs[i].reach_hi).fold(0.0f64, f64::max);
    out.push_str(&format!(
        "level-1 arcs (by start labelling): {}; reach <= {:.4} r\n",
        level1.iter().map(|&i| format!("sq{} lab{}", labs[arcs[i].start].sq, labs[arcs[i].start].lab)).collect::<Vec<_>>().join(", "),
        lvl1_reach / r
    ));
    // ---- rounds: raise, search the raised region, take in what is found
    let mut fats: HashMap<Cell, Vec<Fat>> = HashMap::new();
    let mut has_fat: Vec<bool> = vec![false; arcs.len()];
    let mut rounds = 0usize;
    let mut found_txt: Vec<String> = Vec::new();
    let mut undecided: Vec<String> = Vec::new();
    let mut stable = false;
    let mut tot_boxes = 0u64;
    let mut n_found_other = 0usize;
    let mut n_sq_taken = 0usize;
    let mut fat_failed = 0usize;
    let mut fat_rmin = f64::INFINITY;
    if level1.is_empty() {
        stable = true;
    }
    while !stable && rounds < maxrounds {
        rounds += 1;
        // ztrace's conservative rule for square-ended arcs with a piece possibly below the raised loop
        loop {
            let len = len_grid(n, &arcs, &sw);
            let g = n * GRID;
            let w = 1.0 / GRID as f64;
            let mut changed = false;
            for i in 0..nlab {
                if sw[i] || validate {
                    continue;
                }
                let mut below = false;
                'p: for p in &arcs[i].pieces {
                    let g0 = ((p.x1.lo / w).floor() as i64).max(0) as usize;
                    let g1 = ((p.x1.hi / w).floor() as i64).max(0) as usize;
                    for gg in g0..=g1 {
                        let gi = gg % g;
                        if len[gi] > 0.0 && p.x4u.lo - p.x1.hi <= len[gi] {
                            let (cl, _) = (p.reach_hi, 0);
                            if cl > r {
                                below = true;
                                break 'p;
                            }
                        }
                    }
                }
                if below {
                    sw[i] = true;
                    n_sq_taken += 1;
                    if let End::Square(q) = arcs[i].end {
                        if q < nlab && !sw[q] {
                            sw[q] = true;
                        }
                    }
                    found_txt.push(format!("round {rounds}: square-ended arc from sq{} lab{} (threshold {:.4} r) has a piece possibly under the raised loop: taken in (conservative)", labs[i].sq, labs[i].lab, thr(&labs[i])));
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for i in 0..arcs.len() {
            if sw[i] && !has_fat[i] && !(validate && i < nlab) {
                let (f, rm) = build_fat(&pl, &arcs[i], i, &mut fats);
                fat_failed += f;
                fat_rmin = fat_rmin.min(rm);
                has_fat[i] = true;
            }
        }
        let len = len_grid(n, &arcs, &sw);
        let tk = tasks(n, &len);
        let nxt = AtomicUsize::new(0);
        let resb: Mutex<Vec<Bnb>> = Mutex::new(Vec::new());
        std::thread::scope(|sc| {
            for _ in 0..threads.max(1) {
                sc.spawn(|| loop {
                    let i = nxt.fetch_add(1, Ordering::SeqCst);
                    if i >= tk.len() {
                        break;
                    }
                    let b = bnb(&pl, &fats, &len, r, &tk[i], wmin, cap);
                    resb.lock().unwrap().push(b);
                });
            }
        });
        let resb = resb.into_inner().unwrap();
        let mut left: Vec<(Cell, [usize; 3], [I; 4])> = Vec::new();
        let (mut nb, mut ne, mut ni) = (0u64, 0u64, 0u64);
        let mut capped = false;
        for b in resb {
            nb += b.boxes;
            ne += b.excluded;
            ni += b.ident;
            capped |= b.capped;
            left.extend(b.left);
        }
        tot_boxes += nb;
        out.push_str(&format!(
            "round {rounds}: cells {}  boxes {nb}  excluded {ne}  inside fat tubes of taken-in arcs {ni}  left over {}{}\n",
            tk.len(),
            left.len(),
            if capped { "  (BOX LIMIT REACHED)" } else { "" }
        ));
        if capped {
            undecided.push(format!("round {rounds}: box limit reached, {} boxes not examined", left.len()));
            break;
        }
        // left-over boxes: local tube; a taken-in arc inside it -> identified; otherwise a new arc
        let mut new_any = false;
        let mut n_ident2 = 0usize;
        let mut n_und = 0usize;
        let mut n_same = 0usize;
        let mut pending = left;
        while let Some((cell, _k, s)) = pending.pop() {
            // already inside a fat tube built in this pass ?
            if let Some(fl) = fats.get(&cell) {
                if fl.iter().any(|f| f.tb.contains(&s)) {
                    n_ident2 += 1;
                    continue;
                }
            }
            let mut c = [s[0].mid(), s[1].mid(), s[2].mid(), s[3].mid()];
            let (_, jf, _, _) = feval(&pl, &cell, &c);
            let Some(t) = tangent(&jf) else {
                n_und += 1;
                undecided.push(format!("round {rounds}: no tangent at cell {:?} s = ({:.8}, {:.8}, {:.8}, {:.8})", cell, c[0], c[1], c[2], c[3]));
                continue;
            };
            let k = (0..4).max_by(|&a, &b| t[a].abs().partial_cmp(&t[b].abs()).unwrap()).unwrap();
            let o = others(k);
            let v = [t[o[0]] / t[k], t[o[1]] / t[k], t[o[2]] / t[k]];
            if !newton_fixed(&pl, &cell, &mut c, k) {
                n_und += 1;
                undecided.push(format!("round {rounds}: Newton failed near cell {:?} s = ({:.8}, {:.8}, {:.8}, {:.8})", cell, c[0], c[1], c[2], c[3]));
                continue;
            }
            let bw = (0..4).map(|i| s[i].hi - s[i].lo).fold(0.0f64, f64::max);
            // a local tube containing the box
            let mut loc: Option<Tube> = None;
            let mut rr = 4.0 * bw;
            while rr < 0.05 {
                let p = s[k].hull(I::pt(c[k])).add(I::new(-rr, rr));
                if let Some(tb) = tube(&pl, &cell, &c, k, p, &v, rr) {
                    if tb.contains(&s) {
                        loc = Some(tb);
                        break;
                    }
                }
                rr *= 4.0;
            }
            let Some(loc) = loc else {
                n_und += 1;
                undecided.push(format!("round {rounds}: box not resolved (no local tube) at cell {:?} s = ({:.8}, {:.8}, {:.8}, {:.8})", cell, c[0], c[1], c[2], c[3]));
                continue;
            };
            // a taken-in arc inside the local tube ?
            let mut owner: Option<usize> = None;
            'own: for (i, a) in arcs.iter().enumerate() {
                if !sw[i] || (validate && i < nlab) {
                    continue;
                }
                for (cl, tb) in &a.tubes {
                    if *cl == cell && loc.contains(&tb.hull) {
                        owner = Some(i);
                        break 'own;
                    }
                }
            }
            if owner.is_some() {
                n_ident2 += 1;
                continue;
            }
            // a labelled square inside the local tube: its arc is this arc
            let mut sq_owner: Option<usize> = None;
            if let Some(list) = bycell.get(&cell) {
                for &q in list {
                    let qb = [qi(&labs[q].s[0]), qi(&labs[q].s[1]), qi(&labs[q].s[2]), qi(&labs[q].s[3])];
                    if loc.contains(&qb) {
                        sq_owner = Some(q);
                    }
                }
            }
            // certified point of the arc
            let mut e0: Option<[I; 4]> = None;
            for rr in [1e-11, 1e-9, 1e-7] {
                if let Some(x) = tube(&pl, &cell, &c, k, I::pt(c[k]), &v, rr) {
                    if loc.contains(&x.hull) {
                        e0 = Some(x.hull);
                        break;
                    }
                }
            }
            let Some(e0) = e0 else {
                n_und += 1;
                undecided.push(format!("round {rounds}: no certified point at cell {:?} s = ({:.8}, {:.8}, {:.8}, {:.8})", cell, c[0], c[1], c[2], c[3]));
                continue;
            };
            let take_square = |q: usize, sw: &mut Vec<bool>| {
                sw[q] = true;
                if let End::Square(p) = arcs[q].end {
                    if p < nlab {
                        sw[p] = true;
                    }
                }
            };
            if let (Some(q), false) = (sq_owner, validate) {
                if !sw[q] {
                    found_txt.push(format!("round {rounds}: labelled square sq{} lab{} (threshold {:.4} r) lies in the raised region: its arc is taken in", labs[q].sq, labs[q].lab, thr(&labs[q])));
                    take_square(q, &mut sw);
                    n_sq_taken += 1;
                    new_any = true;
                    for i in 0..arcs.len() {
                        if sw[i] && !has_fat[i] {
                            let (f, rm) = build_fat(&pl, &arcs[i], i, &mut fats);
                            fat_failed += f;
                            fat_rmin = fat_rmin.min(rm);
                            has_fat[i] = true;
                        }
                    }
                } else {
                    n_ident2 += 1;
                }
                continue;
            }
            // trace the arc through this point in both directions
            let a1 = trace(&pl, &labs, &bycell, usize::MAX, cfg, Some((cell, e0, 1.0)));
            let a2 = if matches!(a1.end, End::Closed) { None } else { Some(trace(&pl, &labs, &bycell, usize::MAX, cfg, Some((cell, e0, -1.0)))) };
            let endtxt = |e: &End| -> String {
                match e {
                    End::Square(q) => format!("labelled square sq{} lab{} (threshold {:.4} r)", labs[*q].sq, labs[*q].lab, thr(&labs[*q])),
                    End::Top { t4, .. } => format!("the TOP (t4 < {:.1e})", t4),
                    End::Closed => "closed curve".to_string(),
                    End::Undecided(s) => format!("UNDECIDED: {s}"),
                }
            };
            // the arc ends at a labelled square: it is that square's arc (already traced)
            let mut sq_end: Option<usize> = None;
            if let End::Square(q) = a1.end {
                sq_end = Some(q);
            }
            if let Some(a2) = &a2 {
                if let End::Square(q) = a2.end {
                    sq_end = Some(q);
                }
            }
            let ty = |a: &Arc| -> &'static str {
                if a.crossed == 0 && a.tyund == 0 && a.conv > 0 {
                    "convex"
                } else if a.conv == 0 && a.tyund == 0 && a.crossed > 0 {
                    "crossed"
                } else {
                    "type mixed/undecided"
                }
            };
            let reach = a1.reach_hi.max(a2.as_ref().map(|a| a.reach_hi).unwrap_or(0.0));
            let desc = format!(
                "round {rounds}: special trapezoids NOT on a taken-in arc, at cell {:?} s = ({:.6}, {:.6}, {:.6}, {:.6}); arc: one way -> {}; other way -> {}; type {}; reach <= {:.4} r",
                cell,
                c[0],
                c[1],
                c[2],
                c[3],
                endtxt(&a1.end),
                a2.as_ref().map(|a| endtxt(&a.end)).unwrap_or("(same closed curve)".into()),
                ty(&a1),
                reach / r
            );
            // each labelled square is the end of exactly one arc: an arc that reaches a taken-in
            // labelled square IS that taken-in arc
            let same = matches!(sq_end, Some(q) if sw[q]);
            if same {
                n_same += 1;
            } else {
                found_txt.push(desc);
                new_any = true;
                if let Some(q) = sq_end {
                    take_square(q, &mut sw);
                    n_sq_taken += 1;
                } else {
                    n_found_other += 1;
                }
            }
            // take the traced pieces in as well (conservative), with fat tubes, so that the rest of
            // the left-over boxes on it are recognised
            for a in [Some(a1), a2].into_iter().flatten() {
                if matches!(a.end, End::Undecided(_)) {
                    undecided.push(format!("round {rounds}: a found arc could not be traced to its end ({})", endtxt(&a.end)));
                }
                arcs.push(a);
                sw.push(true);
                has_fat.push(false);
            }
            for i in 0..arcs.len() {
                if sw[i] && !has_fat[i] && !(validate && i < nlab) {
                    let (f, rm) = build_fat(&pl, &arcs[i], i, &mut fats);
                    fat_failed += f;
                    fat_rmin = fat_rmin.min(rm);
                    has_fat[i] = true;
                }
            }
        }
        out.push_str(&format!("round {rounds}: left-over boxes: {n_ident2} recognised as taken-in arcs by a local tube, {n_same} more by tracing the arc through the box to a taken-in labelled square, {n_und} undecided\n"));
        if !new_any || validate {
            stable = n_und == 0;
            break;
        }
    }
    if !stable && rounds >= maxrounds {
        undecided.push(format!("not stable after {maxrounds} rounds"));
    }
    for s in &found_txt {
        out.push_str(&format!("FOUND {s}\n"));
    }
    for s in &undecided {
        out.push_str(&format!("UNDECIDED {s}\n"));
    }
    // ---- the final loop
    let taken: Vec<usize> = (0..arcs.len()).filter(|&i| sw[i]).collect();
    let reach_hi = taken.iter().map(|&i| arcs[i].reach_hi).fold(0.0f64, f64::max);
    let b_hi = taken.iter().map(|&i| arcs[i].b_hi).fold(0.0f64, f64::max);
    let top_in = taken.iter().any(|&i| matches!(arcs[i].end, End::Top { .. }));
    let und_in = taken.iter().any(|&i| matches!(arcs[i].end, End::Undecided(_)));
    let len = len_grid(n, &arcs, &sw);
    let adm: String;
    let mut adm_ok = false;
    if taken.is_empty() {
        adm = "nothing taken in: the loop is first exit itself; ADMISSIBLE (Corollary nb:W1)".into();
        adm_ok = true;
    } else if und_in {
        adm = "UNDECIDED: a taken-in arc was not traced to its end".into();
    } else if top_in {
        adm = "NOT CERTIFIED (possible O1): an arc taken in (conservatively) runs to the top".into();
    } else if reach_hi < 2.0 * r {
        adm = format!("ADMISSIBLE by Corollary nb:W1: every raised arc has reach <= {:.4} r < 2 r", reach_hi / r);
        adm_ok = true;
    } else {
        match pair_test(&pl, &len, rho_hi) {
            None => {
                adm = format!("ADMISSIBLE by the pair test (Theorem nb:pair): no two arcs cover; reach <= {:.4} r", reach_hi / r);
                adm_ok = true;
            }
            Some((a, b, la, lb)) => {
                adm = format!("UNDECIDED: a cover by two arcs is not excluded on the grid (tau {:.3}, length <= {:.3}; tau {:.3}, length <= {:.3}; n = {n})", a as f64 / GRID as f64, la, b as f64 / GRID as f64, lb);
            }
        }
    }
    let sat_final = stable && undecided.is_empty() && bridge_ok && fat_failed == 0 || (stable && undecided.is_empty() && bridge_ok);
    let verdict = if !generic {
        "NOT GENERIC".to_string()
    } else if sat_final && adm_ok {
        "K* CERTIFIED (at radius r): true saturation computed and admissible".to_string()
    } else if sat_final {
        "saturation computed; admissibility not certified".to_string()
    } else if adm_ok {
        "level-1/partial loop admissible; saturation NOT certified final".to_string()
    } else {
        "UNDECIDED".to_string()
    };
    out.push_str(&format!(
        "SATURATION: rounds {rounds}; stable {}; other trapezoids in the raised region: {}; boxes {tot_boxes}; fat tubes failed {fat_failed}, smallest fat radius {:.1e}\n",
        if stable { "yes" } else { "NO" },
        if n_found_other + n_sq_taken == 0 && undecided.is_empty() { "none (certified)".to_string() } else { format!("{} arcs without a taken-in owner, {} further square-ended arcs, {} undecided items", n_found_other, n_sq_taken, undecided.len()) },
        fat_rmin
    ));
    out.push_str(&format!("FINAL LOOP: {adm}\n"));
    // ---- hypotheses of Theorem 7 of kstar-proof-attempt.md
    let vf: Vec<(f64, f64)> = vq.iter().map(|p| (exact::f(&p.0), exact::f(&p.1))).collect();
    let wit = exact::witness_depth(&vq, &vq, &r2, &vf).or_else(|| my_witness(&vq, &vf));
    let mut t7 = String::new();
    match &wit {
        Some((c, d2)) => {
            let depth = dn(exact::f(d2).sqrt() * (1.0 - 1e-12));
            let ci = [qi(&c.0), qi(&c.1)];
            let mut wall0 = true;
            let mut wtxt = Vec::new();
            for &i in &taken {
                if i < nlab {
                    let l = &labs[i];
                    let e = [qi(&l.s[0]), qi(&l.s[1]), qi(&l.s[2]), qi(&l.s[3])];
                    let w = winding(&pl, &l.cell, &e, &ci);
                    if w != Some(0) {
                        wall0 = false;
                    }
                    wtxt.push(format!("sq{} lab{}: W = {}", l.sq, l.lab, w.map(|x| x.to_string()).unwrap_or("undecided".into())));
                } else if let Some((cl, tb)) = arcs[i].tubes.first() {
                    let w = winding(&pl, cl, &tb.hull, &ci);
                    if w != Some(0) {
                        wall0 = false;
                    }
                    wtxt.push(format!("found arc {}: W = {} (at its first tube)", i, w.map(|x| x.to_string()).unwrap_or("undecided".into())));
                }
            }
            t7.push_str(&format!(
                "Theorem 7 data: interior point c of exact depth >= {:.4} r; W_c at the ends of taken-in arcs: {}\n",
                depth / r,
                if wtxt.is_empty() { "(none)".into() } else { wtxt.join("; ") }
            ));
            t7.push_str(&format!(
                "  closing side b along taken-in arcs <= {:.4} r; 2 depth(c) >= {:.4} r: {}\n",
                b_hi / r,
                2.0 * depth / r,
                if taken.is_empty() { "nothing taken in".to_string() } else if b_hi < 2.0 * depth { "b < 2 depth(c) on every taken-in arc: no closing side passes through c (certified); W_c is constant on each of these arcs".to_string() } else { "b < 2 depth(c) NOT certified".to_string() }
            ));
            // bases at the non-small square ends
            let mut ins = 0;
            let mut outs = 0;
            let mut cross = 0;
            let mut btxt = Vec::new();
            for &i in &taken {
                if i < nlab && !labs[i].small {
                    let l = &labs[i];
                    let x1 = q_point(&vq, l.cell[0], &l.s[0]);
                    let x4 = q_point(&vq, l.cell[3], &l.s[3]);
                    let (meets, inside) = base_side(&vq, &x4, &x1);
                    if meets {
                        cross += 1;
                    } else if inside {
                        ins += 1;
                    } else {
                        outs += 1;
                    }
                    btxt.push(format!("sq{} lab{} (threshold {:.4} r): open base {}", l.sq, l.lab, thr(l), if meets { "MEETS P" } else if inside { "inside P" } else { "outside P" }));
                }
            }
            t7.push_str(&format!("  bases x4x1 at the non-small square ends of taken-in arcs (exact): {}\n", if btxt.is_empty() { "(none)".into() } else { btxt.join("; ") }));
            let ie = cross == 0 && (ins == 0 || outs == 0);
            t7.push_str(&format!(
                "  hypotheses of Theorem 7 at these squares: (W0) {}; (IE) {}  [the bases realising L^sat elsewhere along the arcs are not examined]\n",
                if wall0 { "W = 0 at every end" } else { "FAILS or undecided" },
                if ie { "all inside or all outside, none meeting P" } else { "FAILS (mixed sides or a base meets P)" }
            ));
        }
        None => t7.push_str("Theorem 7 data: no interior witness point found\n"),
    }
    out.push_str(&t7);
    out.push_str(&format!("VERDICT: {verdict}\n"));
    let secs = t0.elapsed().as_secs_f64();
    out.push_str(&format!("time {:.1} s\n", secs));
    let line = kline.clone()
        + &format!(
        "SAT\t{name}\t{dirname}\tn={n}\tsmall={nsmall}\tlevel1-arcs={}\tlevel1-reach/r<={:.4}\tother-in-region={}\trounds={rounds}\tstable={}\tfinal-reach/r<={:.4}\t{}\tb/r<={:.4}\t{}\t{:.0}s\n",
        level1.len(),
        lvl1_reach / r,
        if n_found_other + n_sq_taken == 0 && undecided.is_empty() { "none".to_string() } else { format!("found:{}+sq:{}+und:{}", n_found_other, n_sq_taken, undecided.len()) },
        if stable { "yes" } else { "no" },
        reach_hi / r,
        adm.split(':').next().unwrap_or("").split(" by ").next().unwrap_or(""),
        b_hi / r,
        verdict,
        secs
    );
    Run { report: out, line }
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
        eprintln!("usage: satcheck FILE INDEX [--dir fwd|rev|both] [--threads 3] [--out DIR] [--wmin 2e-6] [--cap N] [--rounds 6]");
        std::process::exit(2);
    }
    let vblock = validation("satcheck");
    let file = &args[1];
    let index: usize = args[2].parse().expect("INDEX");
    let mut dir = "both".to_string();
    let cfg = Cfg { eta: 1e-4, maxsteps: 3_000_000, hmax: 0.004 };
    let mut threads = 3usize;
    let mut outdir = "results/satcheck".to_string();
    let mut bridgex = "rust/target/release/bridgex".to_string();
    let mut wmin = 2e-6f64;
    let mut cap = 200_000_000u64;
    let mut rounds = 6usize;
    let mut kmin_only = false;
    let mut validate = false;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" => {
                dir = args[i + 1].clone();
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
            "--wmin" => {
                wmin = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--cap" => {
                cap = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--validate" => {
                validate = true;
            }
            "--kmin" => {
                kmin_only = true;
            }
            "--rounds" => {
                rounds = args[i + 1].parse().unwrap();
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
        let run = run_dir(&name, vq, dname, r, rho_hi, &lo2, bridge, &cfg, threads, wmin, cap, rounds, kmin_only, validate);
        print!("{}", run.report);
        std::fs::write(format!("{outdir}/{safe}_{dname}{}.txt", if kmin_only { "_kmin" } else { "" }), format!("{vblock}{}", run.report)).ok();
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{outdir}/progress.txt")) {
            let _ = f.write_all(run.line.as_bytes());
            let _ = f.flush();
        }
    }
}
