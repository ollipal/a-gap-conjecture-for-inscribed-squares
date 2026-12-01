//! Rectangle paths: the curve R of inscribed rectangles of a rational polygon, traced exactly
//! from its ends (the THIN CHORDS, where a rectangle degenerates to a segment).
//!
//! Everything decided here is decided in exact rational arithmetic (BigRational, Sturm chains
//! for the real roots of the event polynomials).  Floating point is used only to PRINT numbers
//! and to PROPOSE the first gap pair (which is then checked exactly, as in `gapx`).
//!
//! Pieces.  A rectangle c0 c1 c2 c3 (corners in order round the rectangle) with c_k on edge e_k.
//!  * kind G (no two neighbouring corners on one edge): the direction of the side c0c1 is
//!    d = d0 + dir*tau*perp(d0); for each tau the three unknowns (t0, a, b) in
//!    c0 = A0 + t0 D0, c1 = c0 + a d, c3 = c0 + b perp(d), c2 = c1 + b perp(d) solve a 3x3
//!    linear system with entries linear in tau, so the piece is a rational curve in tau and
//!    tau is monotone on it.  Charts are changed at tau = 1 (d0 <- d0 + dir*perp(d0)).
//!  * kind L (two neighbouring corners on one edge E): the direction is fixed and the corner
//!    parameters are affine in tau (kernel of a 3x4 rational system).
//! Events (roots of polynomials in tau, isolated by Sturm chains, compared exactly through
//! gcds): a corner reaches a polygon vertex (the edge changes; both continuations are tried
//! and the one that is valid at an exact rational sample point is taken; 0 or 2 valid ones is
//! reported as UNDECIDED), the two sides are equal (a SQUARE: identified exactly in the list
//! of `exact::inscribed_squares`), a side has length 0 (the END: a thin chord).
//!
//!   rectpath validate
//!   rectpath --file PATH [--name NAME] | rectpath "x,y;x,y;..." [--name NAME] | rectpath random SEED N
//! The last line starts with ROW (tab separated).
use doorways::exact::{self, enclose_rho, f, inscribed_squares, is_simple, parse_poly, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use doorways::fp;
use glam::DVec2;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }
fn perp(a: &Pt) -> Pt { (-&a.1, a.0.clone()) }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
fn sg(x: &Q) -> i32 { if x.is_positive() { 1 } else if x.is_negative() { -1 } else { 0 } }

// ------------------------------------------------------------------ polynomials over Q
type P = Vec<Q>;
fn trim(mut a: P) -> P { while a.last().map_or(false, |c| c.is_zero()) { a.pop(); } a }
fn pc(c: Q) -> P { trim(vec![c]) }
fn plin(c0: Q, c1: Q) -> P { trim(vec![c0, c1]) }
fn deg(a: &P) -> isize { a.len() as isize - 1 }
fn padd(a: &P, b: &P) -> P { let n = a.len().max(b.len()); trim((0..n).map(|i| a.get(i).cloned().unwrap_or_else(Q::zero) + b.get(i).cloned().unwrap_or_else(Q::zero)).collect()) }
fn pscale(a: &P, c: &Q) -> P { trim(a.iter().map(|x| x * c).collect()) }
fn psub(a: &P, b: &P) -> P { padd(a, &pscale(b, &qi(-1))) }
fn pmul(a: &P, b: &P) -> P {
    if a.is_empty() || b.is_empty() { return vec![] }
    let mut r = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y; } }
    trim(r)
}
fn peval(a: &P, x: &Q) -> Q { let mut r = Q::zero(); for c in a.iter().rev() { r = r * x + c; } r }
fn pderiv(a: &P) -> P { trim(a.iter().enumerate().skip(1).map(|(i, c)| c * qi(i as i64)).collect()) }
fn pdivrem(a: &P, b: &P) -> (P, P) {
    let mut r = a.clone();
    let db = deg(b);
    assert!(db >= 0);
    if deg(a) < db { return (vec![], r) }
    let mut q = vec![Q::zero(); (deg(a) - db + 1) as usize];
    while deg(&r) >= db {
        let k = (deg(&r) - db) as usize;
        let c = r.last().unwrap() / b.last().unwrap();
        for (i, y) in b.iter().enumerate() { r[i + k] -= &c * y; }
        q[k] = c;
        r.pop();
        r = trim(r);
    }
    (trim(q), r)
}
fn monic(a: &P) -> P { if a.is_empty() { vec![] } else { let l = a.last().unwrap().clone(); a.iter().map(|c| c / &l).collect() } }
fn pgcd(a: &P, b: &P) -> P { let (mut x, mut y) = (a.clone(), b.clone()); while !y.is_empty() { let r = pdivrem(&x, &y).1; x = y; y = monic(&r); } monic(&x) }
fn sqfree(a: &P) -> P { if deg(a) <= 1 { return a.clone() } let g = pgcd(a, &pderiv(a)); if deg(&g) >= 1 { pdivrem(a, &g).0 } else { a.clone() } }
fn pneg_arg(a: &P) -> P { a.iter().enumerate().map(|(i, c)| if i % 2 == 1 { -c } else { c.clone() }).collect() }
fn sturm(a: &P) -> Vec<P> {
    let mut ch = vec![a.clone(), pderiv(a)];
    loop {
        let n = ch.len();
        if ch[n - 1].is_empty() { ch.pop(); break }
        let r = pdivrem(&ch[n - 2], &ch[n - 1]).1;
        if r.is_empty() { break }
        ch.push(pscale(&r, &qi(-1)));
    }
    ch
}
fn variations(ch: &[P], x: &Q) -> i64 {
    let (mut v, mut last) = (0, 0);
    for p in ch { let s = sg(&peval(p, x)); if s != 0 { if last != 0 && s != last { v += 1; } last = s; } }
    v
}
/// Number of distinct real roots in (a, b] of the squarefree polynomial whose chain is `ch`.
fn count(ch: &[P], a: &Q, b: &Q) -> i64 { if a >= b { 0 } else { variations(ch, a) - variations(ch, b) } }

/// A real algebraic number: the unique root of the squarefree p in (lo, hi), or lo = hi exactly.
#[derive(Clone)]
struct Alg { p: P, lo: Q, hi: Q }
impl Alg {
    fn exact(r: Q) -> Alg { Alg { p: plin(-r.clone(), Q::one()), lo: r.clone(), hi: r } }
    fn is_exact(&self) -> bool { self.lo == self.hi }
    fn refine(&mut self) {
        if self.is_exact() { return }
        let mid = (&self.lo + &self.hi) / qi(2);
        let s = sg(&peval(&self.p, &mid));
        if s == 0 { self.lo = mid.clone(); self.hi = mid; } else if s == sg(&peval(&self.p, &self.lo)) { self.lo = mid; } else { self.hi = mid; }
    }
    fn neg(&self) -> Alg { Alg { p: pneg_arg(&self.p), lo: -&self.hi, hi: -&self.lo } }
    fn fl(&self) -> f64 { (f(&self.lo) + f(&self.hi)) / 2.0 }
}
fn cmp_alg(a: &mut Alg, b: &mut Alg) -> Result<Ordering, String> {
    let g = pgcd(&a.p, &b.p);
    for _ in 0..4000 {
        if a.hi < b.lo { return Ok(Ordering::Less) }
        if b.hi < a.lo { return Ok(Ordering::Greater) }
        if a.is_exact() && b.is_exact() { return Ok(Ordering::Equal) }
        if a.is_exact() { if peval(&b.p, &a.lo).is_zero() { return Ok(Ordering::Equal) } b.refine(); continue }
        if b.is_exact() { if peval(&a.p, &b.lo).is_zero() { return Ok(Ordering::Equal) } a.refine(); continue }
        if deg(&g) >= 1 {
            let (lo, hi) = (a.lo.clone().max(b.lo.clone()), a.hi.clone().min(b.hi.clone()));
            if count(&sturm(&g), &lo, &hi) >= 1 { return Ok(Ordering::Equal) }
        }
        a.refine();
        b.refine();
    }
    Err("two events could not be ordered".into())
}
/// First root of the squarefree f in (from, end]; f(from) != 0 is required.
fn first_root(fpoly: &P, from: &Q, end: &Q) -> Option<Alg> {
    if deg(fpoly) < 1 || from >= end { return None }
    if deg(fpoly) == 1 { let r = -&fpoly[0] / &fpoly[1]; return if &r > from && &r <= end { Some(Alg::exact(r)) } else { None } }
    let ch = sturm(fpoly);
    if count(&ch, from, end) < 1 { return None }
    let (mut lo, mut hi) = (from.clone(), end.clone());
    while count(&ch, &lo, &hi) > 1 || (count(&ch, &lo, &hi) == 1 && false) {
        let mid = (&lo + &hi) / qi(2);
        if count(&ch, &lo, &mid) >= 1 { hi = mid } else { lo = mid }
    }
    if peval(fpoly, &hi).is_zero() { return Some(Alg::exact(hi)) }
    Some(Alg { p: fpoly.clone(), lo, hi })
}
/// The search polynomials for the roots of f beyond `cur` (cur itself excluded exactly).
fn exclude(cur: &mut Alg, f0: &P) -> Result<Vec<P>, String> {
    let fs = sqfree(f0);
    for _ in 0..4000 {
        if cur.is_exact() {
            let mut g = fs.clone();
            let lin = plin(-cur.lo.clone(), Q::one());
            while deg(&g) >= 1 && peval(&g, &cur.lo).is_zero() { g = pdivrem(&g, &lin).0; }
            return Ok(vec![g]);
        }
        let g = pgcd(&fs, &cur.p);
        let (f1, extra) = if deg(&g) >= 1 && count(&sturm(&g), &cur.lo, &cur.hi) >= 1 { (pdivrem(&fs, &g).0, Some(g)) } else { (fs.clone(), None) };
        let ch = sturm(&f1);
        let mut ok = true;
        while deg(&f1) >= 1 && count(&ch, &cur.lo, &cur.hi) != 0 { cur.refine(); if cur.is_exact() { ok = false; break } }
        if !ok { continue }
        let mut out = vec![f1];
        if let Some(g) = extra { out.push(g); }
        return Ok(out);
    }
    Err("exclusion did not terminate".into())
}

// ------------------------------------------------------------------ pieces
#[derive(Clone, Copy, PartialEq, Debug)]
enum Lab { T0(usize), T1(usize), DegA, DegB, Square, Pole, Chart }
#[derive(Clone)]
enum Kind { G { d0: Pt, dir: i64 }, L { t0: [Q; 4], k: [Q; 4] } }
#[derive(Clone)]
struct Piece { edges: [usize; 4], kind: Kind, t: [P; 4], den: P, s1: [P; 2], s2: [P; 2], a: P, b: P, end: Q }

fn edge(v: &[Pt], e: usize) -> (Pt, Pt) { let n = v.len(); (v[e].clone(), sub(&v[(e + 1) % n], &v[e])) }
fn vdot(a: &[P; 2], b: &Pt) -> P { padd(&pscale(&a[0], &b.0), &pscale(&a[1], &b.1)) }
fn det3(m: &[[P; 3]; 3]) -> P {
    let t = |i: usize, j: usize, k: usize| pmul(&m[0][i], &pmul(&m[1][j], &m[2][k]));
    psub(&padd(&padd(&t(0, 1, 2), &t(1, 2, 0)), &t(2, 0, 1)), &padd(&padd(&t(2, 1, 0), &t(1, 0, 2)), &t(0, 2, 1)))
}
fn is_l(e: &[usize; 4]) -> Option<usize> { (0..4).find(|&k| e[k] == e[(k + 1) % 4]) }

fn build_g(v: &[Pt], edges: [usize; 4], d0: &Pt, dir: i64) -> Option<Piece> {
    let ed: Vec<(Pt, Pt)> = edges.iter().map(|&e| edge(v, e)).collect();
    let dp0 = perp(d0);
    let dq = qi(dir);
    let d: [P; 2] = [plin(d0.0.clone(), &dq * &dp0.0), plin(d0.1.clone(), &dq * &dp0.1)];
    let dp: [P; 2] = [pscale(&d[1], &qi(-1)), d[0].clone()];
    let nk = |k: usize| perp(&ed[k].1);
    let row = |k: usize, ua: bool, ub: bool| -> ([P; 3], P) {
        let n = nk(k);
        ([pc(dot(&n, &ed[0].1)), if ua { vdot(&d, &n) } else { vec![] }, if ub { vdot(&dp, &n) } else { vec![] }], pc(-dot(&n, &sub(&ed[0].0, &ed[k].0))))
    };
    let (r1, r3, r2) = (row(1, true, false), row(3, false, true), row(2, true, true));
    let m = [r1.0.clone(), r3.0.clone(), r2.0.clone()];
    let rhs = [r1.1, r3.1, r2.1];
    let den = det3(&m);
    if den.is_empty() { return None }
    let cram = |c: usize| { let mut mm = m.clone(); for i in 0..3 { mm[i][c] = rhs[i].clone(); } det3(&mm) };
    let (nt, na, nb) = (cram(0), cram(1), cram(2));
    let c0: [P; 2] = [padd(&pscale(&den, &ed[0].0 .0), &pscale(&nt, &ed[0].1 .0)), padd(&pscale(&den, &ed[0].0 .1), &pscale(&nt, &ed[0].1 .1))];
    let s1: [P; 2] = [pmul(&na, &d[0]), pmul(&na, &d[1])];
    let s2: [P; 2] = [pmul(&nb, &dp[0]), pmul(&nb, &dp[1])];
    let c1 = [padd(&c0[0], &s1[0]), padd(&c0[1], &s1[1])];
    let c3 = [padd(&c0[0], &s2[0]), padd(&c0[1], &s2[1])];
    let c2 = [padd(&c1[0], &s2[0]), padd(&c1[1], &s2[1])];
    let tk = |c: &[P; 2], k: usize| { let rel = [psub(&c[0], &pscale(&den, &ed[k].0 .0)), psub(&c[1], &pscale(&den, &ed[k].0 .1))]; pscale(&vdot(&rel, &ed[k].1), &(Q::one() / dot(&ed[k].1, &ed[k].1))) };
    let t = [nt.clone(), tk(&c1, 1), tk(&c2, 2), tk(&c3, 3)];
    Some(Piece { edges, kind: Kind::G { d0: d0.clone(), dir }, t, den, s1, s2, a: na, b: nb, end: Q::one() })
}
/// Kernel of the three linear conditions of an L piece (None if it is not one-dimensional).
fn kernel_l(v: &[Pt], edges: &[usize; 4]) -> Option<[Q; 4]> {
    let k = is_l(edges)?;
    let ed: Vec<(Pt, Pt)> = edges.iter().map(|&e| edge(v, e)).collect();
    let sgn = [qi(1), qi(-1), qi(1), qi(-1)];
    let mut m = vec![vec![Q::zero(); 4]; 3];
    for j in 0..4 { m[0][j] = &sgn[j] * &ed[j].1 .0; m[1][j] = &sgn[j] * &ed[j].1 .1; }
    let de = ed[k].1.clone();
    m[2][(k + 2) % 4] = dot(&de, &ed[(k + 2) % 4].1);
    m[2][(k + 1) % 4] = -dot(&de, &ed[(k + 1) % 4].1);
    let mut out = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
    for j in 0..4 {
        let cols: Vec<usize> = (0..4).filter(|&c| c != j).collect();
        let e = |r: usize, c: usize| m[r][cols[c]].clone();
        let dd = e(0, 0) * (e(1, 1) * e(2, 2) - e(1, 2) * e(2, 1)) - e(0, 1) * (e(1, 0) * e(2, 2) - e(1, 2) * e(2, 0)) + e(0, 2) * (e(1, 0) * e(2, 1) - e(1, 1) * e(2, 0));
        out[j] = if j % 2 == 0 { dd } else { -dd };
    }
    if out.iter().all(|x| x.is_zero()) { None } else { Some(out) }
}
fn build_l(v: &[Pt], edges: [usize; 4], t0: &[Q; 4], k: &[Q; 4]) -> Option<Piece> {
    let sh = is_l(&edges)?;
    let ed: Vec<(Pt, Pt)> = edges.iter().map(|&e| edge(v, e)).collect();
    let t: [P; 4] = [0, 1, 2, 3].map(|j| plin(t0[j].clone(), k[j].clone()));
    let c: Vec<[P; 2]> = (0..4).map(|j| [padd(&pc(ed[j].0 .0.clone()), &pscale(&t[j], &ed[j].1 .0)), padd(&pc(ed[j].0 .1.clone()), &pscale(&t[j], &ed[j].1 .1))]).collect();
    let s1 = [psub(&c[1][0], &c[0][0]), psub(&c[1][1], &c[0][1])];
    let s2 = [psub(&c[3][0], &c[0][0]), psub(&c[3][1], &c[0][1])];
    let (de, ne) = (ed[sh].1.clone(), perp(&ed[sh].1));
    let scal = |s: &[P; 2]| { let x = vdot(s, &de); if x.is_empty() { vdot(s, &ne) } else { x } };
    let mut end: Option<Q> = None;
    for j in 0..4 {
        let ex = if k[j].is_positive() { (Q::one() - &t0[j]) / &k[j] } else if k[j].is_negative() { -&t0[j] / &k[j] } else { continue };
        end = Some(match end { Some(e) => e.min(ex), None => ex });
    }
    let end = end?;
    if !end.is_positive() { return None }
    let (a, b) = (scal(&s1), scal(&s2));
    Some(Piece { edges, kind: Kind::L { t0: t0.clone(), k: k.clone() }, t, den: pc(Q::one()), s1, s2, a, b, end })
}
impl Piece {
    fn params(&self, tau: &Q) -> Option<[Q; 4]> { let d = peval(&self.den, tau); if d.is_zero() { None } else { Some([0, 1, 2, 3].map(|k| peval(&self.t[k], tau) / &d)) } }
    fn valid(&self, tau: &Q) -> bool {
        match self.params(tau) { None => false, Some(t) => t.iter().all(|x| x.is_positive() && x < &Q::one()) && !peval(&self.a, tau).is_zero() && !peval(&self.b, tau).is_zero() }
    }
    fn events(&self) -> Vec<(P, Lab)> {
        let mut ev = Vec::new();
        for k in 0..4 { ev.push((self.t[k].clone(), Lab::T0(k))); ev.push((psub(&self.t[k], &self.den), Lab::T1(k))); }
        ev.push((self.a.clone(), Lab::DegA));
        ev.push((self.b.clone(), Lab::DegB));
        let sq = psub(&padd(&pmul(&self.s1[0], &self.s1[0]), &pmul(&self.s1[1], &self.s1[1])), &padd(&pmul(&self.s2[0], &self.s2[0]), &pmul(&self.s2[1], &self.s2[1])));
        ev.push((sq, Lab::Square));
        if deg(&self.den) >= 1 { ev.push((self.den.clone(), Lab::Pole)); }
        if let Kind::G { .. } = self.kind { ev.push((plin(qi(-1), Q::one()), Lab::Chart)); }
        ev
    }
    /// The parameter at which this piece has the rectangle with corner parameters `t` (if any).
    fn tau_of(&self, v: &[Pt], t: &[Q; 4]) -> Option<Q> {
        match &self.kind {
            Kind::G { d0, dir } => {
                let c: Vec<Pt> = (0..2).map(|j| corner(v, self.edges[j], &t[j])).collect();
                let s = sub(&c[1], &c[0]);
                let den = dot(&s, d0);
                if den.is_zero() { None } else { Some(qi(*dir) * dot(&s, &perp(d0)) / den) }
            }
            Kind::L { t0, k } => (0..4).find(|&j| !k[j].is_zero()).map(|j| (&t[j] - &t0[j]) / &k[j]),
        }
    }
}
fn corner(v: &[Pt], e: usize, t: &Q) -> Pt { let (a, d) = edge(v, e); (&a.0 + t * &d.0, &a.1 + t * &d.1) }

/// The next event after `cur` on a piece, with every event that happens at the same parameter.
fn advance(p: &Piece, cur: &mut Alg) -> Result<(Alg, Vec<Lab>), String> {
    let mut search: Vec<(P, Lab)> = Vec::new();
    for (fp_, lab) in p.events() {
        if fp_.is_empty() { return Err(format!("event polynomial {lab:?} vanishes identically")) }
        if deg(&fp_) < 1 { continue }
        for g in exclude(cur, &fp_)? { search.push((g, lab)); }
    }
    let mut cands: Vec<(Alg, Lab)> = search.iter().filter_map(|(g, lab)| first_root(g, &cur.hi, &p.end).map(|a| (a, *lab))).collect();
    if cands.is_empty() { return Err("no event found".into()) }
    let mut best = 0;
    for i in 1..cands.len() {
        let (mut x, mut y) = (cands[i].0.clone(), cands[best].0.clone());
        let o = cmp_alg(&mut x, &mut y)?;
        cands[i].0 = x;
        cands[best].0 = y;
        if o == Ordering::Less { best = i; }
    }
    let mut labs = Vec::new();
    let mut b = cands[best].0.clone();
    for i in 0..cands.len() {
        let mut x = cands[i].0.clone();
        if cmp_alg(&mut x, &mut b)? == Ordering::Equal && !labs.contains(&cands[i].1) { labs.push(cands[i].1); }
    }
    Ok((b, labs))
}
/// Exact rational sample points strictly between cur and next.
fn samples(cur: &mut Alg, next: &mut Alg, k: i64) -> Result<Vec<Q>, String> {
    for _ in 0..4000 {
        if cur.hi < next.lo { let (a, b) = (cur.hi.clone(), next.lo.clone()); return Ok((1..=k).map(|j| &a + (&b - &a) * qi(j) / qi(k + 1)).collect()) }
        cur.refine();
        next.refine();
    }
    Err("could not separate two consecutive events".into())
}
struct Step { piece: Piece, cur: Alg, next: Alg, labs: Vec<Lab>, smp: Vec<Q> }
fn try_piece(piece: Option<Piece>, cur: Alg) -> Result<Option<Step>, String> {
    let Some(piece) = piece else { return Ok(None) };
    let mut cur = cur;
    let (mut next, labs) = match advance(&piece, &mut cur) { Ok(x) => x, Err(e) if e == "no event found" => return Ok(None), Err(e) => return Err(e) };
    let smp = samples(&mut cur, &mut next, 3)?;
    if !smp.iter().all(|s| piece.valid(s)) { return Ok(None) }
    Ok(Some(Step { piece, cur, next, labs, smp }))
}

// ------------------------------------------------------------------ chords
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
enum Key { VE(usize, usize), VV(usize, usize) }
struct Chord { key: Key, p: Pt, q: Pt, len2: Q, predicted: bool, counted: i32, start: Option<([usize; 4], Kind)>, nstarts: usize, err: Option<String> }

fn starts_for(v: &[Pt], edges: [usize; 4], t0: [Q; 4], chord_dir: &Pt) -> Result<Vec<Step>, String> {
    let mut out = Vec::new();
    if is_l(&edges).is_some() {
        if let Some(k) = kernel_l(v, &edges) {
            for s in [1, -1] { let kk = [0, 1, 2, 3].map(|j| &k[j] * qi(s)); if let Some(st) = try_piece(build_l(v, edges, &t0, &kk), Alg::exact(Q::zero()))? { out.push(st); } }
        }
    } else {
        let d0 = perp(chord_dir);
        for dir in [1, -1] { if let Some(st) = try_piece(build_g(v, edges, &d0, dir), Alg::exact(Q::zero()))? { out.push(st); } }
    }
    Ok(out)
}
fn chord_starts(v: &[Pt], key: Key) -> Result<Vec<Step>, String> {
    let n = v.len();
    match key {
        Key::VE(i, j) => {
            let (a, d) = edge(v, j);
            let fo = dot(&sub(&v[i], &a), &d) / dot(&d, &d);
            starts_for(v, [(i + n - 1) % n, i, j, j], [Q::one(), Q::zero(), fo.clone(), fo], &d)
        }
        Key::VV(i, j) => {
            let w = sub(&v[j], &v[i]);
            let mut out = starts_for(v, [(i + n - 1) % n, i, (j + n - 1) % n, j], [Q::one(), Q::zero(), Q::one(), Q::zero()], &w)?;
            out.extend(starts_for(v, [(i + n - 1) % n, i, j, (j + n - 1) % n], [Q::one(), Q::zero(), Q::zero(), Q::one()], &w)?);
            Ok(out)
        }
    }
}
fn arc_maxima(v: &[Pt], i: usize, j: usize, a: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], a)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], a)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}
fn reach2(v: &[Pt], i: usize, s: &Q, j: usize, t: &Q) -> Q {
    let (a, b) = (corner(v, i, s), corner(v, j, t));
    let ab = d2(&a, &b);
    if i == j { return ab }
    let (fw, bw) = arc_maxima(v, i, j, &a);
    fw.max(ab.clone()).min(bw.max(ab))
}
fn three(x2: &Q, lo2: &Q, hi2: &Q) -> i32 { if x2 >= hi2 { 1 } else if x2 < lo2 { -1 } else { 0 } }

fn all_chords(v: &[Pt], rlo2: &Q, rhi2: &Q) -> Vec<Chord> {
    let n = v.len();
    let mut out = Vec::new();
    let full = n <= 12; // all candidates are tested exactly only for small polygons; otherwise those passing the criterion of note 1.2
    let mut push = |key: Key, p: Pt, q: Pt, predicted: bool, pos: (usize, Q, usize, Q)| {
        if !full && !predicted { return }
        let (r1, r2) = (reach2(v, pos.0, &pos.1, pos.2, &pos.3), reach2(v, pos.2, &pos.3, pos.0, &pos.1));
        let counted = three(&r1, rlo2, rhi2).max(three(&r2, rlo2, rhi2));
        let (start, nstarts, err) = match chord_starts(v, key) {
            Ok(s) => (s.first().map(|st| (st.piece.edges, st.piece.kind.clone())), s.len(), None),
            Err(e) => (None, 0, Some(e)),
        };
        if start.is_some() || predicted || err.is_some() { out.push(Chord { key, len2: d2(&p, &q), p, q, predicted, counted, start, nstarts, err }); }
    };
    for i in 0..n {
        let (pv, nx) = (&v[(i + n - 1) % n], &v[(i + 1) % n]);
        for j in 0..n {
            if j == i || (j + 1) % n == i { continue }
            let (a, d) = edge(v, j);
            let fo = dot(&sub(&v[i], &a), &d) / dot(&d, &d);
            if !(fo.is_positive() && fo < Q::one()) { continue }
            let nn = perp(&d);
            let (s1, s2) = (sg(&dot(&sub(pv, &v[i]), &nn)), sg(&dot(&sub(nx, &v[i]), &nn)));
            push(Key::VE(i, j), v[i].clone(), corner(v, j, &fo), s1 != 0 && s1 == s2, (i, Q::zero(), j, fo));
        }
        for j in i + 1..n {
            let w = sub(&v[j], &v[i]);
            let ext = |k: usize| { let (s1, s2) = (sg(&dot(&sub(&v[(k + n - 1) % n], &v[k]), &w)), sg(&dot(&sub(&v[(k + 1) % n], &v[k]), &w))); s1 != 0 && s1 == s2 };
            push(Key::VV(i, j), v[i].clone(), v[j].clone(), ext(i) && ext(j), (i, Q::zero(), j, Q::zero()));
        }
    }
    out
}

// ------------------------------------------------------------------ tracing
#[derive(Clone, Debug, PartialEq)]
enum End { Chord(Key), Loop, Und(String) }
struct Tr { start_short: char, end_short: char, end: End, squares: Vec<Option<usize>>, pieces: usize, cyc: bool, cyc_const: bool, min_across2: Option<Q>, first_sq_piece: Option<usize>, long2_end: Option<Q> }

fn cyclic(edges: &[usize; 4], t: &[Q; 4]) -> bool {
    let mut o = vec![0usize, 1, 2, 3];
    o.sort_by(|&a, &b| (edges[a], t[a].clone()).cmp(&(edges[b], t[b].clone())));
    let z = o.iter().position(|&x| x == 0).unwrap();
    let r: Vec<usize> = (0..4).map(|k| o[(z + k) % 4]).collect();
    r == [0, 1, 2, 3] || r == [0, 3, 2, 1]
}
fn identify(v: &[Pt], sq: &exact::Squares, p: &Piece, e: &Alg) -> Option<usize> {
    let n = v.len();
    for (idx, s) in sq.squares.iter().enumerate() {
        for rot in 0..4 { for refl in [false, true] {
            let perm: [usize; 4] = [0, 1, 2, 3].map(|k| if refl { (rot + 4 - k) % 4 } else { (rot + k) % 4 });
            if (0..4).any(|k| s.edges[perm[k]] != p.edges[k]) { continue }
            let t: [Q; 4] = [0, 1, 2, 3].map(|k| { let (a, d) = edge(v, p.edges[k]); dot(&sub(&s.corners[perm[k]], &a), &d) / dot(&d, &d) });
            let Some(tau) = p.tau_of(v, &t) else { continue };
            if !(peval(&e.p, &tau).is_zero() && e.lo <= tau && tau <= e.hi) { continue }
            if p.params(&tau).map_or(false, |tt| tt == t) { return Some(idx) }
        } }
        let _ = n;
    }
    None
}
/// Continuations after corner k has reached a vertex (lab = T0(k) or T1(k)) at `next`.
fn continue_after(v: &[Pt], st: &Step, k: usize, at_one: bool) -> Result<Vec<Step>, String> {
    let n = v.len();
    let mut edges = st.piece.edges;
    edges[k] = if at_one { (edges[k] + 1) % n } else { (edges[k] + n - 1) % n };
    let newt = if at_one { Q::zero() } else { Q::one() };
    let mut next = st.next.clone();
    let mut out = Vec::new();
    // an exact parameter is needed when either side is an L piece
    let need_exact = is_l(&edges).is_some() || matches!(st.piece.kind, Kind::L { .. });
    if need_exact && !next.is_exact() {
        if let (Some(sh), Kind::G { d0, dir }) = (is_l(&edges), &st.piece.kind) {
            let de = edge(v, edges[sh]).1;
            let along_d = sh % 2 == 0; // side (0,1) or (2,3) has direction d, the others perp(d)
            let dp0 = perp(d0);
            let (num, den) = if along_d { (cross(d0, &de), cross(&dp0, &de)) } else { (dot(d0, &de), dot(&dp0, &de)) };
            if den.is_zero() { return Err("no rational direction at an L transition".into()) }
            let tau = -num / (qi(*dir) * den);
            if peval(&next.p, &tau).is_zero() && next.lo <= tau && tau <= next.hi { next = Alg::exact(tau); } else { return Err("L transition at a parameter that is not the expected rational".into()) }
        } else {
            for _ in 0..200 { next.refine(); if next.is_exact() { break } }
            if !next.is_exact() { return Err("event of an L piece not located exactly".into()) }
        }
    }
    if need_exact {
        let mut t = st.piece.params(&next.lo).ok_or("pole at an event")?;
        t[k] = newt;
        if is_l(&edges).is_some() {
            if let Some(kk) = kernel_l(v, &edges) {
                for s in [1, -1] { let k2 = [0, 1, 2, 3].map(|j| &kk[j] * qi(s)); if let Some(x) = try_piece(build_l(v, edges, &t, &k2), Alg::exact(Q::zero()))? { out.push(x); } }
            } else { return Err("L piece with a kernel of the wrong dimension (parallel edges)".into()) }
        } else {
            let d0 = sub(&corner(v, edges[1], &t[1]), &corner(v, edges[0], &t[0]));
            for dir in [1, -1] { if let Some(x) = try_piece(build_g(v, edges, &d0, dir), Alg::exact(Q::zero()))? { out.push(x); } }
        }
    } else if let Kind::G { d0, dir } = &st.piece.kind {
        if let Some(x) = try_piece(build_g(v, edges, d0, *dir), next.clone())? { out.push(x); }
        if let Some(x) = try_piece(build_g(v, edges, d0, -*dir), next.neg())? { out.push(x); }
    }
    Ok(out)
}
fn trace(v: &[Pt], sq: &exact::Squares, first: Step, stop_sq: Option<usize>, log: &mut Vec<String>) -> Tr {
    let n = v.len();
    let mut st = first;
    let start_short = if peval(&st.piece.a, &st.cur.lo).is_zero() && st.cur.is_exact() { 'A' } else if st.cur.is_exact() && peval(&st.piece.b, &st.cur.lo).is_zero() { 'B' } else { '-' };
    let mut tr = Tr { start_short, end_short: '-', end: End::Und("cap".into()), squares: vec![], pieces: 0, cyc: false, cyc_const: true, min_across2: None, first_sq_piece: None, long2_end: None };
    for it in 0..20000 {
        tr.pieces += 1;
        // exact samples of this stretch
        for s in &st.smp {
            let t = st.piece.params(s).unwrap();
            let c: Vec<Pt> = (0..4).map(|k| corner(v, st.piece.edges[k], &t[k])).collect();
            let (l1, l2) = (d2(&c[0], &c[1]), d2(&c[0], &c[3]));
            let cy = cyclic(&st.piece.edges, &t);
            if it == 0 && s == &st.smp[0] { tr.cyc = cy; } else if cy != tr.cyc { tr.cyc_const = false; }
            if tr.squares.is_empty() && start_short != '-' {
                let across = if start_short == 'A' { l2.clone() } else { l1.clone() };
                tr.min_across2 = Some(match tr.min_across2.take() { Some(m) => m.min(across), None => across });
            }
            if log.len() < 400 { log.push(format!("    piece {:>3} edges {:?} {} tau {:.6}: sides {:.6} x {:.6}  diag {:.6}  {}", tr.pieces, st.piece.edges, if matches!(st.piece.kind, Kind::L { .. }) { "L" } else { "G" }, f(s), f(&l1).sqrt(), f(&l2).sqrt(), f(&(&l1 + &l2)).sqrt(), if cy { "cyclic" } else { "not cyclic" })); }
        }
        let mut labs = st.labs.clone();
        // a square exactly at the end of a chart (a coincidence of the chart, not of the polygon): record it, then change chart
        if labs.len() == 2 && labs.contains(&Lab::Square) && labs.contains(&Lab::Chart) {
            let id = identify(v, sq, &st.piece, &st.next);
            if tr.squares.is_empty() { tr.first_sq_piece = Some(tr.pieces); }
            if log.len() < 400 { log.push(format!("    SQUARE at a chart end: {}", match id { Some(i) => format!("square #{i} of the exact list, side {:.6}", f(&sq.squares[i].side2).sqrt()), None => "NOT IDENTIFIED in the exact list".into() })); }
            if id.is_some() && id == stop_sq { tr.squares.push(id); tr.end = End::Loop; return tr }
            tr.squares.push(id);
            labs = vec![Lab::Chart];
        }
        if labs.contains(&Lab::DegA) || labs.contains(&Lab::DegB) {
            tr.end_short = if labs.contains(&Lab::DegA) { 'A' } else { 'B' };
            let mut verts: Vec<usize> = labs.iter().filter_map(|l| match l { Lab::T0(k) => Some(st.piece.edges[*k]), Lab::T1(k) => Some((st.piece.edges[*k] + 1) % n), _ => None }).collect();
            verts.sort();
            verts.dedup();
            tr.end = match (verts.len(), is_l(&st.piece.edges)) {
                (2, _) => End::Chord(Key::VV(verts[0], verts[1])),
                (1, Some(sh)) => End::Chord(Key::VE(verts[0], st.piece.edges[sh])),
                _ => End::Und(format!("degenerate end not classified: {labs:?}")),
            };
            return tr;
        }
        if labs.len() != 1 { tr.end = End::Und(format!("coincident events {labs:?} at tau about {:.9}", st.next.fl())); return tr }
        let res: Result<Step, String> = match labs[0] {
            Lab::Square => {
                let id = identify(v, sq, &st.piece, &st.next);
                if tr.squares.is_empty() { tr.first_sq_piece = Some(tr.pieces); }
                if log.len() < 400 { log.push(format!("    SQUARE at tau about {:.9}: {}", st.next.fl(), match id { Some(i) => format!("square #{i} of the exact list, side {:.6}", f(&sq.squares[i].side2).sqrt()), None => "NOT IDENTIFIED in the exact list".into() })); }
                if id.is_some() && id == stop_sq { tr.squares.push(id); tr.end = End::Loop; return tr }
                tr.squares.push(id);
                match try_piece(Some(st.piece.clone()), st.next.clone()) { Ok(Some(x)) => Ok(x), Ok(None) => Err("no continuation through a square".into()), Err(e) => Err(e) }
            }
            Lab::Chart => {
                if let Kind::G { d0, dir } = &st.piece.kind {
                    let dp = perp(d0);
                    let d1 = (&d0.0 + qi(*dir) * &dp.0, &d0.1 + qi(*dir) * &dp.1);
                    match try_piece(build_g(v, st.piece.edges, &d1, *dir), Alg::exact(Q::zero())) { Ok(Some(x)) => Ok(x), Ok(None) => Err("no continuation in the next chart".into()), Err(e) => Err(e) }
                } else { Err("chart event on an L piece".into()) }
            }
            Lab::T0(k) | Lab::T1(k) => match continue_after(v, &st, k, matches!(labs[0], Lab::T1(_))) {
                Ok(mut o) if o.len() == 1 => Ok(o.remove(0)),
                Ok(o) => Err(format!("{} valid continuations at a vertex event (corner {k}, edges {:?})", o.len(), st.piece.edges)),
                Err(e) => Err(e),
            },
            Lab::Pole => Err("pole of the parametrisation".into()),
            _ => Err("unexpected".into()),
        };
        match res { Ok(x) => st = x, Err(e) => { tr.end = End::Und(e); return tr } }
    }
    tr
}

// ------------------------------------------------------------------ gap (as in gapx)
enum Outcome { Proved, Better(usize, Q, usize, Q), Stuck(String) }
fn lower(v: &[Pt], g_lo: &Q, rho_lo: &Q, rho_hi2: &Q, g_hi2: &Q, max_cells: u64) -> Outcome {
    let n = v.len();
    let g_lo2 = g_lo * g_lo;
    let two = qi(2);
    let mut stack: Vec<(usize, Q, Q, usize, Q, Q, u32)> = Vec::new();
    for i in 0..n { for j in 0..n { if i != j { stack.push((i, Q::zero(), Q::one(), j, Q::zero(), Q::one(), 0)); } } }
    let mut cells = 0u64;
    while let Some((i, s0, s1, j, t0, t1, depth)) = stack.pop() {
        cells += 1;
        if cells > max_cells { return Outcome::Stuck(format!("more than {max_cells} cells")) }
        let (a0, a1, b0, b1) = (corner(v, i, &s0), corner(v, i, &s1), corner(v, j, &t0), corner(v, j, &t1));
        let far = seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1));
        if far >= g_lo2 { continue }
        let sm = (&s0 + &s1) / &two;
        let tm = (&t0 + &t1) / &two;
        let (ac, bc) = (corner(v, i, &sm), corner(v, j, &tm));
        let da2 = d2(&a0, &a1) / qi(4);
        let db2 = d2(&b0, &b1) / qi(4);
        let (da, db) = (sqrt_up(&da2), sqrt_up(&db2));
        let (fw, bw) = arc_maxima(v, i, j, &ac);
        let ab2 = d2(&ac, &bc);
        let ab_up = sqrt_up(&ab2) + &db;
        if sqrt_up(&fw).max(ab_up.clone()) + &da < *rho_lo { continue }
        if sqrt_up(&bw).max(ab_up) + &da < *rho_lo { continue }
        if depth >= 70 {
            let r2 = fw.max(ab2.clone()).min(bw.max(ab2.clone()));
            if r2 >= *rho_hi2 && ab2 < *g_hi2 { return Outcome::Better(i, sm, j, tm) }
            return Outcome::Stuck(format!("cell on edges ({i}, {j}) undecided at depth {depth}"));
        }
        if da2 >= db2 { stack.push((i, s0, sm.clone(), j, t0.clone(), t1.clone(), depth + 1)); stack.push((i, sm, s1, j, t0, t1, depth + 1)); } else { stack.push((i, s0.clone(), s1.clone(), j, t0, tm.clone(), depth + 1)); stack.push((i, s0, s1, j, tm, t1, depth + 1)); }
    }
    Outcome::Proved
}
fn locate(v: &[Pt], vf: &[DVec2], p: DVec2) -> (usize, Q) {
    let n = v.len();
    let mut best = (f64::INFINITY, 0usize, 0.0f64);
    for e in 0..n {
        let (a, b) = (vf[e], vf[(e + 1) % n]);
        let d = b - a;
        let t = if d.length_squared() == 0.0 { 0.0 } else { ((p - a).dot(d) / d.length_squared()).clamp(0.0, 1.0) };
        let dist = (a + d * t - p).length();
        if dist < best.0 { best = (dist, e, t); }
    }
    (best.1, Q::from_float(best.2).unwrap_or_else(Q::zero).max(Q::zero()).min(Q::one()))
}

/// rho-largeness thresholds of a cyclic square as in rlarge.rs, exact: (tf^2, tb^2).
fn thresholds(v: &[Pt], s: &exact::Square) -> Option<(Q, Q)> {
    let n = v.len();
    let mut pos: Vec<(usize, Q, Pt)> = (0..4).map(|k| { let (a, d) = edge(v, s.edges[k]); (s.edges[k], dot(&sub(&s.corners[k], &a), &d) / dot(&d, &d), s.corners[k].clone()) }).collect();
    let t: [Q; 4] = [0, 1, 2, 3].map(|k| pos[k].1.clone());
    if !cyclic(&s.edges, &t) { return None }
    pos.sort_by(|a, b| (a.0, a.1.clone()).cmp(&(b.0, b.1.clone())));
    let (mut tf, mut tb): (Option<Q>, Option<Q>) = (None, None);
    for i in 0..4 {
        let (a, b) = (&pos[i], &pos[(i + 3) % 4]);
        let (mut mf, mut mb) = (d2(&a.2, &b.2).max(s.side2.clone()), d2(&a.2, &b.2).max(s.side2.clone()));
        let mut k = (a.0 + 1) % n;
        loop { mf = mf.max(d2(&v[k], &a.2)); mb = mb.max(d2(&v[k], &b.2)); if k == b.0 { break } k = (k + 1) % n; }
        tf = Some(match tf { Some(x) => x.min(mf), None => mf });
        tb = Some(match tb { Some(x) => x.min(mb), None => mb });
    }
    Some((tf.unwrap(), tb.unwrap()))
}

fn keystr(k: &Key) -> String { match k { Key::VE(i, j) => format!("VE(v{i},e{j})"), Key::VV(i, j) => format!("VV(v{i},v{j})") } }
fn tri(x: i32) -> &'static str { match x { 1 => "yes", -1 => "no", _ => "UNDECIDED" } }

struct Report { ok: bool, row: String, nchords: usize, nsq: usize, arcs_sq: usize, loops_sq: usize, gap_end: String }

fn run_poly(name: &str, v: &[Pt], verbose: bool, with_gap: bool) -> Result<Report, String> {
    let n = v.len();
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    println!("== {name}: {n} vertices, simple");
    // degenerate: parallel edges whose shadows overlap give sliding thin rectangles
    for i in 0..n { for j in i + 1..n {
        let ((a, d), (b, e)) = (edge(v, i), edge(v, j));
        if !cross(&d, &e).is_zero() { continue }
        let dd = dot(&d, &d);
        let (x0, x1) = (dot(&sub(&b, &a), &d) / &dd, dot(&sub(&(&b.0 + &e.0, &b.1 + &e.1), &a), &d) / &dd);
        let (lo, hi) = (x0.clone().min(x1.clone()).max(Q::zero()), x0.max(x1).min(Q::one()));
        if lo < hi { println!("DEGENERATE: edges {i} and {j} are parallel with overlapping shadows: a sliding family of thin rectangles. NOT TRACED."); return Ok(Report { ok: true, row: format!("ROW\t{name}\t{n}\tDEGENERATE (parallel edges {i}, {j}): not traced"), nchords: 0, nsq: 0, arcs_sq: 0, loops_sq: 0, gap_end: "degenerate".into() }) }
    } }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() { println!("DEGENERATE: {} sliding families of squares. NOT TRACED.", sq.families.len()); return Ok(Report { ok: true, row: format!("ROW\t{name}\t{n}\tDEGENERATE (square families): not traced"), nchords: 0, nsq: 0, arcs_sq: 0, loops_sq: 0, gap_end: "degenerate".into() }) }
    let sqcyc: Vec<bool> = sq.squares.iter().map(|s| thresholds(v, s).is_some()).collect();
    let ncyc = sqcyc.iter().filter(|&&c| c).count();
    println!("squares (exact enumerator): {} ({} cyclic, {} not cyclic)", sq.squares.len(), ncyc, sq.squares.len() - ncyc);
    let rho_eps = Q::new(1.into(), 100000.into());
    let lo2 = enclose_rho(v, &rho_eps, 40_000_000)?;
    let rho_lo = sqrt_down(&lo2);
    let rho_hi = sqrt_up(&lo2) * (Q::one() + &rho_eps);
    let (rlo2, rhi2) = (&rho_lo * &rho_lo, &rho_hi * &rho_hi);
    println!("rho in [{:.9}, {:.9}] (proved)", f(&rho_lo), f(&rho_hi));

    // thin chords
    let mut chords = all_chords(v, &rlo2, &rhi2);
    chords.sort_by(|a, b| a.len2.cmp(&b.len2));
    let mism = chords.iter().filter(|c| c.predicted != c.start.is_some()).count();
    let multi = chords.iter().filter(|c| c.nstarts > 1).count();
    let errs = chords.iter().filter(|c| c.err.is_some()).count();
    let thin: Vec<usize> = (0..chords.len()).filter(|&i| chords[i].start.is_some()).collect();
    println!("candidates tested exactly: {}", if n <= 12 { "ALL vertex-edge and vertex-vertex pairs" } else { "only those passing the local-extremum criterion (n > 12)" });
    println!("thin chords: {} (VE {}, VV {}); criterion 'vertex is a strict local extremum' disagrees with the exact start test in {mism} cases; chords with more than one start: {multi}; start errors: {errs}", thin.len(), thin.iter().filter(|&&i| matches!(chords[i].key, Key::VE(..))).count(), thin.iter().filter(|&&i| matches!(chords[i].key, Key::VV(..))).count());
    println!("number of thin chords is {}", if thin.len() % 2 == 0 { "EVEN" } else { "ODD" });

    // gap
    let eps = Q::new(1.into(), 1000.into());
    let shortest_counted = thin.iter().copied().find(|&i| chords[i].counted == 1);
    let und_shorter = thin.iter().filter(|&&i| chords[i].counted == 0 && shortest_counted.map_or(true, |s| chords[i].len2 < chords[s].len2)).count();
    let mut gap_chord: Option<usize> = None;
    let (mut g_lo, mut g_hi): (Option<Q>, Option<Q>) = (None, None);
    let mut gap_status = String::from("gap not computed");
    if with_gap {
        let vf: Vec<DVec2> = v.iter().map(|p| DVec2::new(f(&p.0), f(&p.1))).collect();
        let mut pair: Option<(usize, Q, usize, Q)> = None;
        for k in 0..7 {
            let (_, x, y) = fp::neck_width_r(&vf, f(&rho_hi) * (1.0 + 1e-9 * 10f64.powi(k)), 400);
            let ((ei, s), (ej, t)) = (locate(v, &vf, x), locate(v, &vf, y));
            if (ei != ej || s != t) && reach2(v, ei, &s, ej, &t) >= rhi2 { pair = Some((ei, s, ej, t)); break }
        }
        let mut from_chord = false;
        if let Some(sc) = shortest_counted {
            let better = pair.as_ref().map_or(true, |(ei, s, ej, t)| chords[sc].len2 <= d2(&corner(v, *ei, s), &corner(v, *ej, t)) * (Q::one() + Q::new(1.into(), 1000000.into())));
            if better { from_chord = true; }
        }
        let mut cur2: Option<Q> = if from_chord { Some(chords[shortest_counted.unwrap()].len2.clone()) } else { pair.as_ref().map(|(ei, s, ej, t)| d2(&corner(v, *ei, s), &corner(v, *ej, t))) };
        let mut rounds = 0;
        let mut replaced = false;
        let mut best_pair: Option<(usize, Q, usize, Q)> = if from_chord { None } else { pair.clone() };
        while let Some(c2) = cur2.clone() {
            rounds += 1;
            let glo = ((Q::one() - &eps) * sqrt_down(&c2)).min((Q::one() - &eps) * &rho_lo);
            match lower(v, &glo, &rho_lo, &rhi2, &c2, 30_000_000) {
                Outcome::Proved => {
                    let capped = (Q::one() - &eps) * sqrt_down(&c2) > (Q::one() - &eps) * &rho_lo;
                    g_lo = Some(glo); g_hi = Some(sqrt_up(&c2));
                    if from_chord && !replaced && !capped { gap_chord = shortest_counted; gap_status = format!("the gap pair IS the thin chord {} (it is counted, and no counted pair is shorter than (1 - 1/1000) of it: proved)", keystr(&chords[shortest_counted.unwrap()].key)); }
                    else if capped { gap_status = "the gap pair is NOT a thin chord: g = rho within 1/1000 (no counted pair shorter than (1-1/1000) rho_lo: proved); the gap is attained on the level |a-b| = rho".into(); }
                    else { gap_status = "the gap pair is NOT a thin chord: it is a pair constrained by reach = rho (found by branch and bound, exact reach)".into(); }
                    break;
                }
                Outcome::Better(i2, s2, j2, t2) if rounds < 40 => { replaced = true; best_pair = Some((i2, s2.clone(), j2, t2.clone())); cur2 = Some(d2(&corner(v, i2, &s2), &corner(v, j2, &t2))); }
                Outcome::Better(..) => { gap_status = "g UNDECIDED (kept finding better pairs)".into(); break }
                Outcome::Stuck(w) => { g_hi = Some(sqrt_up(&c2)); gap_status = format!("g lower bound UNDECIDED ({w}); g <= {:.9} proved{}", f(&sqrt_up(&c2)), if from_chord && !replaced { " by the shortest counted thin chord" } else { "" }); break }
            }
        }
        if let Some((ei, s, ej, t)) = &best_pair { let (r1, r2) = (reach2(v, *ei, s, *ej, t), reach2(v, *ej, t, *ei, s)); println!("certified gap pair (not a thin chord): a on edge {ei} at t = {:.6}, b on edge {ej} at t = {:.6}, length {:.9}; reach(a,b)/rho_hi = {:.6}, reach(b,a)/rho_hi = {:.6} (a value close to 1 means the pair sits on the constraint reach = rho); shortest counted thin chord: {}", f(s), f(t), f(&d2(&corner(v, *ei, s), &corner(v, *ej, t))).sqrt(), (f(&r1) / f(&rhi2)).sqrt(), (f(&r2) / f(&rhi2)).sqrt(), shortest_counted.map_or("none".into(), |sc| format!("{} length {:.9}", keystr(&chords[sc].key), f(&chords[sc].len2).sqrt()))); }
        if cur2.is_none() { gap_status = "g UNDECIDED (no certified pair)".into(); }
        match (&g_lo, &g_hi) { (Some(a), Some(b)) => println!("g in [{:.9}, {:.9}] (proved).  {gap_status}", f(a), f(b)), _ => println!("{gap_status}") }
        if und_shorter > 0 { println!("NOTE: {und_shorter} thin chords shorter than the shortest counted one have UNDECIDED counted status"); }
    }
    let gref = g_hi.clone();
    let rat = |x2: &Q| -> String { match (&g_lo, &g_hi) { (Some(a), Some(b)) => format!("[{:.5}, {:.5}]", f(&(sqrt_down(x2) / b)), f(&(sqrt_up(x2) / a))), (None, Some(b)) => format!(">= {:.5}", f(&(sqrt_down(x2) / b))), _ => format!("{:.6} (abs)", f(x2).sqrt()) } };

    // trace from every thin chord
    let mut partner: Vec<Option<End>> = vec![None; chords.len()];
    let mut trs: Vec<Option<Tr>> = (0..chords.len()).map(|_| None).collect();
    let mut on_arc = vec![0usize; sq.squares.len()];
    let (mut ok, mut und) = (true, 0);
    // RECTPATH_NEAR=1: trace only from the thin chords of length <= 3 g (large polygons); the global checks are then not made
    let near = std::env::var("RECTPATH_NEAR").is_ok();
    let near_lim = g_hi.as_ref().map(|g| qi(9) * g * g);
    if near { println!("NEAR MODE: only the thin chords of length <= 3 g are traced; pairing is checked only between traced chords; the count of squares on components is NOT checked"); }
    for &i in &thin {
        if near && !near_lim.as_ref().map_or(false, |l| &chords[i].len2 <= l) { continue }
        let mut log = Vec::new();
        let st = match chord_starts(v, chords[i].key) { Ok(mut s) if !s.is_empty() => s.remove(0), _ => continue };
        let tr = trace(v, &sq, st, None, &mut log);
        if verbose || Some(i) == gap_chord { println!("  path from {} (length {:.6}):", keystr(&chords[i].key), f(&chords[i].len2).sqrt()); for l in &log { println!("{l}"); } }
        if let End::Und(_) = tr.end { und += 1; }
        partner[i] = Some(tr.end.clone());
        trs[i] = Some(tr);
    }
    // checks: pairing, parity on arcs, cyclicity
    let (mut pair_bad, mut par_bad, mut cyc_bad, mut unid) = (0, 0, 0, 0);
    let mut arcs = 0;
    for &i in &thin {
        let Some(tr) = trs[i].as_ref() else { continue };
        if !tr.cyc_const { cyc_bad += 1; }
        unid += tr.squares.iter().filter(|s| s.is_none()).count();
        if let End::Chord(k) = &tr.end {
            let j = chords.iter().position(|c| c.key == *k && c.start.is_some());
            match j {
                Some(j) => {
                    if trs[j].is_some() && partner[j] != Some(End::Chord(chords[i].key)) { pair_bad += 1; println!("  PAIRING FAILURE: {} ends at {}, which ends at {:?}", keystr(&chords[i].key), keystr(&chords[j].key), partner[j]); }
                    if i < j || (i == j) { arcs += 1; for s in tr.squares.iter().flatten() { on_arc[*s] += 1; } }
                }
                None => { pair_bad += 1; println!("  PAIRING FAILURE: {} ends at {}, which is not in the list of thin chords", keystr(&chords[i].key), keystr(k)); }
            }
            let odd = tr.squares.len() % 2 == 1;
            if odd != (tr.start_short != tr.end_short) { par_bad += 1; }
            if !tr.cyc && tr.start_short != tr.end_short { par_bad += 1; }
        }
    }
    // loops through the squares that are on no arc
    let mut on_loop = vec![0usize; sq.squares.len()];
    let (mut loops, mut loop_und, mut odd_loops) = (0, 0, 0);
    for si in 0..sq.squares.len() {
        if on_arc[si] > 0 || on_loop[si] > 0 || und > 0 || near { continue }
        let s = &sq.squares[si];
        let d0 = sub(&s.corners[1], &s.corners[0]);
        let mut log = Vec::new();
        match try_piece(build_g(v, s.edges, &d0, 1), Alg::exact(Q::zero())) {
            Ok(Some(st)) => {
                let tr = trace(v, &sq, st, Some(si), &mut log);
                if tr.end == End::Loop { loops += 1; if tr.squares.len() % 2 == 1 { odd_loops += 1; } for x in tr.squares.iter().flatten() { on_loop[*x] += 1; } if !tr.cyc_const { cyc_bad += 1; } println!("  loop through square #{si}: {} squares on it, {} pieces, {}", tr.squares.len(), tr.pieces, if tr.cyc { "cyclic" } else { "not cyclic" }); } else { loop_und += 1; println!("  loop from square #{si}: UNDECIDED ({:?})", tr.end); }
            }
            _ => { loop_und += 1; println!("  loop from square #{si}: UNDECIDED (no start)"); }
        }
    }
    let arcs_sq: usize = on_arc.iter().sum();
    let loops_sq: usize = on_loop.iter().sum();
    let all_once = (0..sq.squares.len()).all(|i| on_arc[i] + on_loop[i] == 1);
    println!("arcs {arcs}, loops {loops} ({odd_loops} with an odd number of squares); squares on arcs {arcs_sq}, on loops {loops_sq}, enumerator {}: every square on exactly one component: {}", sq.squares.len(), if near { "NOT CHECKED (near mode)" } else if und + loop_und > 0 { "UNDECIDED" } else if all_once { "yes" } else { "NO" });
    println!("checks: paths undecided {und}, loops undecided {loop_und}, pairing failures {pair_bad}, parity failures {par_bad}, cyclicity changes {cyc_bad}, squares on paths not in the exact list {unid}");
    if pair_bad + par_bad + cyc_bad + unid > 0 || (und + loop_und == 0 && !all_once && !near) { ok = false; }
    // table of thin chords
    let lim2 = gref.as_ref().map(|g| qi(9) * g * g);
    println!("  thin chords (shortest first; all listed if few):");
    let mut shown = 0;
    for &i in &thin {
        let c = &chords[i];
        let Some(tr) = trs[i].as_ref() else { continue };
        let near = lim2.as_ref().map_or(true, |l| &c.len2 <= l);
        if !(near && c.counted >= 0) && !(verbose && shown < 60) && thin.len() > 40 { continue }
        shown += 1;
        let endtxt = match &tr.end { End::Chord(k) => { let j = chords.iter().position(|x| x.key == *k); format!("chord {} length/g {} counted {}", keystr(k), j.map_or("?".into(), |j| rat(&chords[j].len2)), j.map_or("?", |j| tri(chords[j].counted))) } End::Und(e) => format!("UNDECIDED: {e}"), End::Loop => "loop".into() };
        let sqtxt: Vec<String> = tr.squares.iter().map(|s| match s { Some(k) => { let th = thresholds(v, &sq.squares[*k]); format!("#{k} side/g {} {}{}", rat(&sq.squares[*k].side2), if sqcyc[*k] { "cyclic" } else { "not cyclic" }, th.map_or(String::new(), |(a, b)| format!(" large f:{} b:{}", tri(three(&a, &rlo2, &rhi2)), tri(three(&b, &rlo2, &rhi2))))) } None => "unidentified".into() }).collect();
        println!("   {} len {:.6} len/g {} counted {} {} | {} pieces, {} | squares [{}] | min across/g until first square (exact samples) {} | ends at {}", keystr(&c.key), f(&c.len2).sqrt(), rat(&c.len2), tri(c.counted), if Some(i) == gap_chord { "GAP CHORD" } else { "" }, tr.pieces, if tr.cyc { "cyclic" } else { "not cyclic" }, sqtxt.join("; "), tr.min_across2.as_ref().map_or("-".into(), |m| rat(m)), endtxt);
    }
    // gap chord summary
    let mut gap_end = String::from("n/a");
    let mut gap_row = String::from("-\t-\t-");
    if let Some(gi) = gap_chord {
        let tr = trs[gi].as_ref().unwrap();
        let first = tr.squares.first().cloned().flatten();
        gap_end = match (&tr.end, first) { (End::Und(_), None) => "undecided".into(), (_, Some(_)) => "square".into(), (End::Chord(_), None) => "chord".into(), _ => "undecided".into() };
        let endk = match &tr.end { End::Chord(k) => { let j = chords.iter().position(|x| x.key == *k); format!("{} len/g {} counted {}", keystr(k), j.map_or("?".into(), |j| rat(&chords[j].len2)), j.map_or("?", |j| tri(chords[j].counted))) } e => format!("{e:?}") };
        gap_row = format!("{}\t{}\t{}", first.map_or("no square".into(), |k| format!("first square #{k} side/g {} {} largest:{}", rat(&sq.squares[k].side2), if sqcyc[k] { "cyclic" } else { "not cyclic" }, k == 0)), tr.min_across2.as_ref().map_or("-".into(), |m| rat(m)), endk);
        println!("GAP PATH: {} squares on it; {}; min across/g {}; far end {}", tr.squares.len(), gap_row.split('\t').next().unwrap(), tr.min_across2.as_ref().map_or("-".into(), |m| rat(m)), endk);
        let c = &chords[gi];
        if let Some(s0) = sq.squares.first() { if c.len2 == s0.side2 && s0.corners.contains(&c.p) && s0.corners.contains(&c.q) { gap_end.push_str(" side-of-largest"); println!("the gap chord is a side of the largest square (exact): both ends are corners of square #0 and the lengths agree"); } }
    }
    let ncounted = thin.iter().filter(|&&i| chords[i].counted == 1).count();
    let row = format!("ROW\t{name}\t{n}\t{} ({} cyc)\t{} ({} counted)\t{}\t{arcs}/{loops}\t{}\t{}\t{}\t{}", sq.squares.len(), ncyc, thin.len(), ncounted, if thin.len() % 2 == 0 { "even" } else { "ODD" }, match (&g_lo, &g_hi) { (Some(a), Some(b)) => format!("[{:.6}, {:.6}]", f(a), f(b)), (None, Some(b)) => format!("<= {:.6}", f(b)), _ => "-".into() }, if gap_chord.is_some() { "thin chord" } else if gap_status.contains("g = rho") { "level rho" } else if gap_status.contains("constrained") { "reach = rho" } else { "undecided" }, gap_row, if ok && und + loop_und == 0 { "checks ok" } else if ok { "checks ok, some UNDECIDED" } else { "CHECK FAILED" });
    println!("{row}");
    Ok(Report { ok, row, nchords: thin.len(), nsq: sq.squares.len(), arcs_sq, loops_sq, gap_end })
}

fn ints(c: &[(i64, i64)]) -> Vec<Pt> { c.iter().map(|&(x, y)| (qi(x), qi(y))).collect() }
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn random_poly(seed: u64, n: usize) -> Vec<Pt> {
    let mut s = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let mut u = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((s >> 33) as f64) / (1u64 << 31) as f64 };
    let c: Vec<(i64, i64)> = (0..n).map(|k| { let th = std::f64::consts::TAU * (k as f64 + 0.6 * u()) / n as f64; let r = 300.0 + 700.0 * u(); ((r * th.cos()).round() as i64, (r * th.sin()).round() as i64) }).collect();
    ints(&c)
}
fn validate() -> Result<bool, String> {
    println!("VALIDATION");
    let mut ok = true;
    // (a) rectangle: must be reported degenerate
    let r = run_poly("validation (a): rectangle 4 x 2", &ints(&[(0, 0), (4, 0), (4, 2), (0, 2)]), false, false)?;
    let a_ok = r.row.contains("DEGENERATE");
    println!("validation (a): rectangle reported as degenerate and not traced: {}", if a_ok { "PASS" } else { "FAIL" });
    ok &= a_ok;
    // (b1) acute triangle: by hand, 3 altitudes (VE) and 3 edges (VV), 3 arcs altitude-edge, one square on each
    let r = run_poly("validation (b1): acute triangle (0,0),(7,0),(3,5)", &ints(&[(0, 0), (7, 0), (3, 5)]), true, false)?;
    let b1 = r.ok && r.nchords == 6 && r.nsq == 3 && r.arcs_sq == 3 && r.loops_sq == 0;
    println!("validation (b1): expected by hand 6 thin chords (3 altitudes, 3 edges), 3 squares all on arcs; got {} chords, {} squares, {} on arcs: {}", r.nchords, r.nsq, r.arcs_sq, if b1 { "PASS" } else { "FAIL" });
    ok &= b1;
    // (b2) convex pentagon and a convex quadrilateral: every enumerated square on exactly one component
    for (nm, c) in [("validation (b2): convex pentagon (0,0),(9,1),(11,6),(5,10),(-2,5)", vec![(0i64, 0i64), (9, 1), (11, 6), (5, 10), (-2, 5)]), ("validation (b3): quadrilateral", vec![(0, 0), (10, 1), (8, 7), (1, 5)])] {
        let r = run_poly(nm, &ints(&c), true, false)?;
        let b = r.ok && r.arcs_sq + r.loops_sq == r.nsq && r.nchords % 2 == 0;
        println!("{nm}: all {} enumerated squares found on the rectangle curve exactly once, chords {} (even), pairing symmetric: {}", r.nsq, r.nchords, if b { "PASS" } else { "FAIL" });
        ok &= b;
    }
    // (c) integer 41-gon
    let path = format!("{}/../results/gap/descent_41.poly", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
    let v = ccw(parse_poly(text.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty")?)?);
    let r = run_poly("validation (c): integer 41-gon", &v, false, true)?;
    let c_ok = r.gap_end.contains("side-of-largest");
    println!("validation (c): known answer (depth-at-g.md): the gap pair of the integer 41-gon is a side of its largest square; the program's gap chord is that side, exactly: {}", if c_ok { "PASS" } else { "FAIL" });
    println!("(not a validation, a finding) the path from that gap chord passes a square: {}; all checks of this polygon passed: {}", r.gap_end.starts_with("square"), r.ok);
    ok &= c_ok;
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    Ok(ok)
}
fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(|s| s.as_str()) == Some("validate") { validate()?; return Ok(()) }
    let (mut text, mut name, mut verbose) = (None, String::from("polygon"), false);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--name" => { name = args.get(i + 1).ok_or("--name needs a value")?.clone(); i += 1 }
            "--verbose" => verbose = true,
            "--file" => { let body = std::fs::read_to_string(args.get(i + 1).ok_or("--file needs a path")?).map_err(|e| e.to_string())?; text = Some(body.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty file")?.to_string()); i += 1 }
            "random" => { let seed: u64 = args.get(i + 1).ok_or("seed")?.parse().map_err(|_| "seed")?; let n: usize = args.get(i + 2).ok_or("n")?.parse().map_err(|_| "n")?; let v = random_poly(seed, n); text = Some(v.iter().map(|p| format!("{},{}", p.0, p.1)).collect::<Vec<_>>().join(";")); i += 2 }
            other => text = Some(other.to_string()),
        }
        i += 1;
    }
    let text = text.ok_or("usage: rectpath validate | --file PATH | \"x,y;...\" | random SEED N  [--name NAME] [--verbose]")?;
    println!("polygon: {text}");
    let v = ccw(parse_poly(&text)?);
    run_poly(&name, &v, verbose, true)?;
    Ok(())
}
fn main() { if let Err(e) = run() { println!("ERROR: {e}"); std::process::exit(1); } }
