//! SLOPE FORM: the graph Gamma = {(theta, A)} of all inscribed rectangles of a rational polygon.
//!
//! The rectangle curve R is traced exactly as in `rectpath.rs` (the tracing code below is copied
//! from it; one event is added: FOLD, a stationary point of the aspect ratio inside a piece).
//! At every exact rational sample point and at every square the program records, for the
//! labelled rectangle q0 q1 q2 q3 (counter-clockwise):
//!   x   = -cos(theta) = (|q0q1|^2 - |q1q2|^2)/(|q0q1|^2 + |q1q2|^2)   (rational; theta in (0, pi)
//!         is the angle at the centre from q0 to q1, i.e. the angle by which the diagonal q0q2 is
//!         turned counter-clockwise into q1q3; theta = pi/2 <=> x = 0; x increases with theta),
//!   A   = S(m; path of z from q0 to q1) + S(m; path of w from q2 to q3) - 2 k Area  (exact; the
//!         paths are on the polygon, never meet, and k is fixed by: the chord z - w turns by
//!         exactly theta, as in drafts/action.md; computed independently at every sample),
//!   R^2 = (|q0q1|^2 + |q1q2|^2)/4.
//! The other reading of the same rectangle (diagonal q1q3 -> q2q0) has x -> -x, A -> Area - A.
//! Exact checks at every sample: A_0 + A_1 = Area;  dA/dtau * R^4 = R^2 * (C'D - CD') with
//! C = (q0-m) x (q1-m), D = (q0-m).(q1-m), i.e. dA/dtheta = R^2 as an identity of rational
//! functions evaluated at the rational sample;  sign(Delta A) = sign(Delta x) between samples.
//! Floating point only prints.  Crossings of branches are certified by monotonicity from exact
//! samples (three-state); what is not decided is counted as UNDECIDED.
//!
//!   slope validate
//!   slope [--k K] [--name NAME] (--file PATH | "x,y;x,y;...")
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
enum Lab { T0(usize), T1(usize), DegA, DegB, Square, Pole, Chart, Fold }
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
        let fold = psub(&pmul(&pderiv(&self.a), &self.b), &pmul(&self.a, &pderiv(&self.b)));
        if deg(&fold) >= 1 { ev.push((fold, Lab::Fold)); }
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
    let smp = samples(&mut cur, &mut next, nsamp())?;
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
fn identify(v: &[Pt], sq: &exact::Squares, p: &Piece, e: &Alg) -> Option<(usize, [Q; 4])> {
    let n = v.len();
    for (idx, s) in sq.squares.iter().enumerate() {
        for rot in 0..4 { for refl in [false, true] {
            let perm: [usize; 4] = [0, 1, 2, 3].map(|k| if refl { (rot + 4 - k) % 4 } else { (rot + k) % 4 });
            if (0..4).any(|k| s.edges[perm[k]] != p.edges[k]) { continue }
            let t: [Q; 4] = [0, 1, 2, 3].map(|k| { let (a, d) = edge(v, p.edges[k]); dot(&sub(&s.corners[perm[k]], &a), &d) / dot(&d, &d) });
            let Some(tau) = p.tau_of(v, &t) else { continue };
            if !(peval(&e.p, &tau).is_zero() && e.lo <= tau && tau <= e.hi) { continue }
            if p.params(&tau).map_or(false, |tt| tt == t) { return Some((idx, t)) }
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

// ====================================================================== SLOPE FORM (new code)
use num_bigint::BigUint;
use std::collections::HashMap;
use std::sync::atomic::{AtomicI64, Ordering as AO};
static NSAMP: AtomicI64 = AtomicI64::new(4);
fn nsamp() -> i64 { NSAMP.load(AO::Relaxed) }

type Pos = (usize, Q);
fn qkey(a: &Pos, p: &Pos, n: usize) -> (usize, Q) {
    let off = (p.0 + n - a.0) % n;
    if off == 0 && p.1 < a.1 { (n, p.1.clone()) } else { (off, p.1.clone()) }
}
fn fwd_arc(v: &[Pt], a: &Pos, ca: &Pt, b: &Pos, cb: &Pt) -> Vec<Pt> {
    let n = v.len();
    let mut out = vec![ca.clone()];
    if a.0 == b.0 && b.1 >= a.1 { out.push(cb.clone()); return out }
    let mut e = a.0;
    loop { e = (e + 1) % n; out.push(v[e].clone()); if e == b.0 { break } }
    out.push(cb.clone());
    out
}
fn within(a: &Pos, b: &Pos, p: &Pos, n: usize) -> bool { qkey(a, p, n) > qkey(a, a, n) && qkey(a, p, n) < qkey(a, b, n) }
fn bpath(v: &[Pt], a: &Pos, ca: &Pt, b: &Pos, cb: &Pt, avoid: &Pos) -> Vec<Pt> {
    if within(a, b, avoid, v.len()) { let mut p = fwd_arc(v, b, cb, a, ca); p.reverse(); p } else { fwd_arc(v, a, ca, b, cb) }
}
fn sector(m: &Pt, pts: &[Pt]) -> Q { pts.windows(2).fold(Q::zero(), |s, w| s + cross(&sub(&w[0], m), &sub(&w[1], m))) / qi(2) }
/// d/dtau of `sector` when only the first point, the last point and m move.
fn sector_d(m: &Pt, dm: &Pt, pts: &[Pt], d0: &Pt, d1: &Pt) -> Q {
    let z = (Q::zero(), Q::zero());
    let l = pts.len();
    let mut s = Q::zero();
    for j in 0..l - 1 {
        let da = if j == 0 { d0 } else { &z };
        let db = if j + 1 == l - 1 { d1 } else { &z };
        s += cross(&sub(da, dm), &sub(&pts[j + 1], m)) + cross(&sub(&pts[j], m), &sub(db, dm));
    }
    s / qi(2)
}
fn quadrant(u: &Pt, e1: &Pt, e2: &Pt) -> i64 {
    let (x, y) = (dot(u, e1), dot(u, e2));
    if x.is_positive() && !y.is_negative() { 0 } else if !x.is_positive() && y.is_positive() { 1 } else if x.is_negative() && !y.is_positive() { 2 } else { 3 }
}
fn quarter_turns(us: &[Pt], e1: &Pt, e2: &Pt) -> Result<i64, String> {
    let mut tot = 0i64;
    for w in us.windows(2) {
        let (qa, qb) = (quadrant(&w[0], e1, e2), quadrant(&w[1], e1, e2));
        let c = cross(&w[0], &w[1]);
        if c.is_positive() { let d = (qb - qa).rem_euclid(4); if d == 3 { return Err("turn of three quadrants in one step".into()) } tot += d; }
        else if c.is_negative() { let d = (qa - qb).rem_euclid(4); if d == 3 { return Err("turn of three quadrants in one step".into()) } tot -= d; }
        else if dot(&w[0], &w[1]).is_negative() || (qa != qb) { return Err("chord passes through 0".into()) }
    }
    Ok(tot)
}
/// Action of the reading i of the counter-clockwise rectangle q (positions p): (A, k, path of z, path of w).
fn act(v: &[Pt], area: &Q, q: &[Pt; 4], p: &[Pos; 4], i: usize) -> Result<(Q, i64, Vec<Pt>, Vec<Pt>), String> {
    let (i0, i1, i2, i3) = (i % 4, (i + 1) % 4, (i + 2) % 4, (i + 3) % 4);
    let m = ((&q[0].0 + &q[2].0) / qi(2), (&q[0].1 + &q[2].1) / qi(2));
    let zp = bpath(v, &p[i0], &q[i0], &p[i1], &q[i1], &p[i2]);
    let wp = bpath(v, &p[i2], &q[i2], &p[i3], &q[i3], &p[i1]);
    let e1 = sub(&q[i0], &q[i2]);
    let e2 = perp(&e1);
    let mut us: Vec<Pt> = zp.iter().map(|z| sub(z, &q[i2])).collect();
    us.extend(wp.iter().map(|w| sub(&q[i1], w)));
    let qt = quarter_turns(&us, &e1, &e2)?;
    let endq = quadrant(&sub(&q[i1], &q[i3]), &e1, &e2);
    if endq > 1 || qt.rem_euclid(4) != endq { return Err(format!("quarter turns {qt} do not match the end quadrant {endq}")) }
    let k = qt.div_euclid(4);
    Ok((sector(&m, &zp) + sector(&m, &wp) - qi(2 * k) * area, k, zp, wp))
}
fn npos(n: usize, e: usize, t: &Q) -> Pos { if t.is_one() { ((e + 1) % n, Q::zero()) } else { (e, t.clone()) } }

#[derive(Clone)]
struct Smp { x: Q, a: Q, r2: Q, sq: Option<usize>, stretch: usize, k: i64 }
#[derive(Default)]
struct Chk { samples: usize, dual_bad: usize, deriv_n: usize, deriv_bad: usize, mono_bad: usize, fd_n: usize, fd_max: f64, knz: usize }

/// The sample of the labelled rectangle with corner parameters t on `edges` (reading 0 of the
/// counter-clockwise relabelling), with the exact checks.  dt = derivative of t in tau.
fn sample(v: &[Pt], area: &Q, edges: &[usize; 4], t: &[Q; 4], dt: Option<&[Q; 4]>, chk: &mut Chk) -> Result<Smp, String> {
    let n = v.len();
    let c: Vec<Pt> = (0..4).map(|k| corner(v, edges[k], &t[k])).collect();
    let ccw = cross(&sub(&c[1], &c[0]), &sub(&c[3], &c[0])).is_positive();
    let ix: [usize; 4] = if ccw { [0, 1, 2, 3] } else { [0, 3, 2, 1] };
    let q: [Pt; 4] = ix.map(|k| c[k].clone());
    let p: [Pos; 4] = ix.map(|k| npos(n, edges[k], &t[k]));
    let (l1, l2) = (d2(&q[0], &q[1]), d2(&q[1], &q[2]));
    let x = (&l1 - &l2) / (&l1 + &l2);
    let r2 = (&l1 + &l2) / qi(4);
    let (a0, k0, zp, wp) = act(v, area, &q, &p, 0)?;
    let (a1, _, _, _) = act(v, area, &q, &p, 1)?;
    chk.samples += 1;
    if &a0 + &a1 != *area { chk.dual_bad += 1; }
    if k0 != 0 { chk.knz += 1; }
    if let Some(dt) = dt {
        let dq: [Pt; 4] = ix.map(|k| { let d = edge(v, edges[k]).1; (&dt[k] * &d.0, &dt[k] * &d.1) });
        let m = ((&q[0].0 + &q[2].0) / qi(2), (&q[0].1 + &q[2].1) / qi(2));
        let dm = ((&dq[0].0 + &dq[2].0) / qi(2), (&dq[0].1 + &dq[2].1) / qi(2));
        let da = sector_d(&m, &dm, &zp, &dq[0], &dq[1]) + sector_d(&m, &dm, &wp, &dq[2], &dq[3]);
        let (u, w, du, dw) = (sub(&q[0], &m), sub(&q[1], &m), sub(&dq[0], &dm), sub(&dq[1], &dm));
        let (cc, dd) = (cross(&u, &w), dot(&u, &w));
        let (dc, ddd) = (cross(&du, &w) + cross(&u, &dw), dot(&du, &w) + dot(&u, &dw));
        chk.deriv_n += 1;
        if da * (&cc * &cc + &dd * &dd) != &r2 * (dc * &dd - &cc * ddd) { chk.deriv_bad += 1; }
    }
    Ok(Smp { x, a: a0, r2, sq: None, stretch: 0, k: k0 })
}
fn piece_dt(p: &Piece, tau: &Q) -> Option<[Q; 4]> {
    let d = peval(&p.den, tau);
    if d.is_zero() { return None }
    let dd = peval(&pderiv(&p.den), tau);
    Some([0, 1, 2, 3].map(|k| (peval(&pderiv(&p.t[k]), tau) * &d - peval(&p.t[k], tau) * &dd) / (&d * &d)))
}

#[derive(Clone, Debug, PartialEq)]
enum EndS { ShortFirst, ShortSecond, Open, Und(String) }
struct Comp { items: Vec<Smp>, start: EndS, end: EndS, endkey: Option<Key>, squares: Vec<usize>, pieces: usize }

/// Trace one component.  `stop_sq`: stop on returning to this square (loops).
fn trace_s(v: &[Pt], area: &Q, sq: &exact::Squares, first: Step, stop_sq: Option<usize>, chk: &mut Chk) -> Comp {
    let n = v.len();
    let mut st = first;
    let mut comp = Comp { items: vec![], start: EndS::Open, end: EndS::Und("cap".into()), endkey: None, squares: vec![], pieces: 0 };
    // which side is short at the start (in the labelling of reading 0: q0q1)
    let orient = |p: &Piece, tau: &Q| -> Option<bool> { let t = p.params(tau)?; let c: Vec<Pt> = (0..4).map(|k| corner(v, p.edges[k], &t[k])).collect(); Some(cross(&sub(&c[1], &c[0]), &sub(&c[3], &c[0])).is_positive()) };
    let ccw0 = orient(&st.piece, &st.smp[0]).unwrap_or(true);
    let side = |is_a: bool| if is_a == ccw0 { EndS::ShortFirst } else { EndS::ShortSecond };
    if st.cur.is_exact() && peval(&st.piece.a, &st.cur.lo).is_zero() { comp.start = side(true); } else if st.cur.is_exact() && peval(&st.piece.b, &st.cur.lo).is_zero() { comp.start = side(false); }
    let mut stretch = 0usize;
    for _ in 0..40000 {
        comp.pieces += 1;
        stretch += 1;
        for s in &st.smp {
            let t = match st.piece.params(s) { Some(t) => t, None => { comp.end = EndS::Und("pole at a sample".into()); return comp } };
            let dt = piece_dt(&st.piece, s);
            if orient(&st.piece, s) != Some(ccw0) { comp.end = EndS::Und("orientation changed along the path".into()); return comp }
            match sample(v, area, &st.piece.edges, &t, dt.as_ref(), chk) { Ok(mut x) => { x.stretch = stretch; comp.items.push(x); } Err(e) => { comp.end = EndS::Und(format!("action: {e}")); return comp } }
        }
        let mut labs = st.labs.clone();
        let mut do_square = |comp: &mut Comp, chk: &mut Chk| -> Result<Option<usize>, String> {
            let Some((id, t)) = identify(v, sq, &st.piece, &st.next) else { return Err("square on the path not in the exact list".into()) };
            let mut x = sample(v, area, &st.piece.edges, &t, None, chk)?;
            x.sq = Some(id); x.stretch = usize::MAX;
            comp.items.push(x);
            comp.squares.push(id);
            Ok(Some(id))
        };
        if labs.len() == 2 && labs.contains(&Lab::Square) && labs.contains(&Lab::Chart) {
            match do_square(&mut comp, chk) { Ok(id) => { if id.is_some() && id == stop_sq { comp.end = EndS::Open; return comp } } Err(e) => { comp.end = EndS::Und(e); return comp } }
            labs = vec![Lab::Chart];
        }
        if labs.contains(&Lab::DegA) || labs.contains(&Lab::DegB) {
            comp.end = side(labs.contains(&Lab::DegA));
            let mut verts: Vec<usize> = labs.iter().filter_map(|l| match l { Lab::T0(k) => Some(st.piece.edges[*k]), Lab::T1(k) => Some((st.piece.edges[*k] + 1) % n), _ => None }).collect();
            verts.sort(); verts.dedup();
            comp.endkey = match (verts.len(), is_l(&st.piece.edges)) { (2, _) => Some(Key::VV(verts[0], verts[1])), (1, Some(sh)) => Some(Key::VE(verts[0], st.piece.edges[sh])), _ => None };
            if comp.endkey.is_none() { comp.end = EndS::Und(format!("degenerate end not classified: {labs:?}")); }
            return comp;
        }
        if labs.len() != 1 { comp.end = EndS::Und(format!("coincident events {labs:?} at tau about {:.9}", st.next.fl())); return comp }
        let res: Result<Step, String> = match labs[0] {
            Lab::Square => match do_square(&mut comp, chk) {
                Ok(id) => { if id.is_some() && id == stop_sq { comp.end = EndS::Open; return comp }
                    match try_piece(Some(st.piece.clone()), st.next.clone()) { Ok(Some(x)) => Ok(x), Ok(None) => Err("no continuation through a square".into()), Err(e) => Err(e) } }
                Err(e) => Err(e),
            },
            Lab::Fold => match try_piece(Some(st.piece.clone()), st.next.clone()) { Ok(Some(x)) => Ok(x), Ok(None) => Err("no continuation through a fold".into()), Err(e) => Err(e) },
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
        match res { Ok(x) => st = x, Err(e) => { comp.end = EndS::Und(e); return comp } }
    }
    comp
}

// ------------------------------------------------------------------ the graph Gamma
#[derive(Clone, Copy, PartialEq, Debug)]
enum Nd { Src, Snk, Dead, Sq }
struct Branch { xs: Vec<Q>, av: Vec<Q>, xf: Vec<f64>, af: Vec<f64>, r2: Vec<Q>, sq: Vec<Option<usize>>, left: Nd, right: Nd, comp: usize, reading: usize, run: usize }
fn lessq(af: f64, a: &Q, bf: f64, b: &Q, scale: f64) -> bool { if (af - bf).abs() > 1e-9 * scale { af < bf } else { a < b } }

/// Splits a component (reading r) into branches on which x is monotone, oriented by increasing x.
fn branches_of(ci: usize, c: &Comp, r: usize, area: &Q, chk: &mut Chk, out: &mut Vec<Branch>, errs: &mut Vec<String>) {
    let pts: Vec<(Q, Q, Q, Option<usize>, usize)> = c.items.iter().map(|s| if r == 0 { (s.x.clone(), s.a.clone(), s.r2.clone(), s.sq, s.stretch) } else { (-&s.x, area - &s.a, s.r2.clone(), s.sq, s.stretch) }).collect();
    if pts.len() < 2 { return }
    // direction of each stretch from its own samples (exact)
    let mut dir: HashMap<usize, i32> = HashMap::new();
    let mut i = 0;
    while i < pts.len() {
        let s = pts[i].4;
        let mut j = i;
        while j + 1 < pts.len() && pts[j + 1].4 == s { j += 1; }
        if s != usize::MAX { if j > i { dir.insert(s, sg(&(&pts[j].0 - &pts[i].0))); } else { errs.push("a stretch with one sample".into()); } }
        i = j + 1;
    }
    // runs
    let mut runs: Vec<(usize, usize, i32)> = Vec::new();
    let mut start = 0;
    let mut cur: Option<i32> = None;
    for i in 0..pts.len() {
        if pts[i].4 == usize::MAX { continue }
        let d = *dir.get(&pts[i].4).unwrap_or(&0);
        match cur { None => cur = Some(d), Some(c0) if c0 != d => { runs.push((start, i - 1, c0)); start = i; cur = Some(d); } _ => {} }
    }
    runs.push((start, pts.len() - 1, cur.unwrap_or(1)));
    let nd = |e: &EndS, first: bool| -> Nd { match (e, r) { (EndS::ShortFirst, 0) | (EndS::ShortSecond, 1) => Nd::Src, (EndS::ShortSecond, 0) | (EndS::ShortFirst, 1) => Nd::Snk, (EndS::Open, _) => Nd::Sq, _ => { let _ = first; Nd::Dead } } };
    let nr = runs.len();
    for (ri, &(a, b, d)) in runs.iter().enumerate() {
        let mut idx: Vec<usize> = (a..=b).collect();
        let (mut left, mut right) = (if ri == 0 { nd(&c.start, true) } else { Nd::Dead }, if ri == nr - 1 { nd(&c.end, false) } else { Nd::Dead });
        if d < 0 { idx.reverse(); std::mem::swap(&mut left, &mut right); }
        // exact monotonicity of x and of A along the branch
        for w in idx.windows(2) {
            let (dx, da) = (&pts[w[1]].0 - &pts[w[0]].0, &pts[w[1]].1 - &pts[w[0]].1);
            if !dx.is_positive() || !da.is_positive() { chk.mono_bad += 1; }
            // floating diagnostic: finite difference of A in theta against R^2
            let (t0, t1) = ((-f(&pts[w[0]].0)).acos(), (-f(&pts[w[1]].0)).acos());
            let (ra, rb) = (f(&pts[w[0]].2), f(&pts[w[1]].2));
            if t1 > t0 { let fd = f(&da) / (t1 - t0); let (lo, hi) = (ra.min(rb), ra.max(rb)); let dev = if fd < lo { lo / fd - 1.0 } else if fd > hi { fd / hi - 1.0 } else { 0.0 }; chk.fd_n += 1; if dev > chk.fd_max { chk.fd_max = dev; } }
        }
        if left == Nd::Snk || right == Nd::Src { errs.push(format!("component {ci} reading {r}: a branch runs the wrong way at a thin chord")); }
        out.push(Branch { xs: idx.iter().map(|&i| pts[i].0.clone()).collect(), av: idx.iter().map(|&i| pts[i].1.clone()).collect(), xf: idx.iter().map(|&i| f(&pts[i].0)).collect(), af: idx.iter().map(|&i| f(&pts[i].1)).collect(), r2: idx.iter().map(|&i| pts[i].2.clone()).collect(), sq: idx.iter().map(|&i| pts[i].3).collect(), left, right, comp: ci, reading: r, run: ri });
    }
}
struct Cross { x: f64, pi: usize, pj: usize, a: f64 }
/// Certified crossings of two branches: (crossings, even undecided runs, undecided at the left end, at the right end, touches).
fn crossings(bi: &Branch, bj: &Branch, scale: f64) -> (Vec<Cross>, usize, bool, bool, usize) {
    let (li, lj) = (bi.xs.len(), bj.xs.len());
    let none = (Vec::new(), 0, false, false, 0);
    if li < 2 || lj < 2 { return none }
    if bi.xf[li - 1] < bj.xf[0] - 1e-9 || bj.xf[lj - 1] < bi.xf[0] - 1e-9 { return none }
    if bi.af[li - 1] < bj.af[0] - 1e-9 * scale || bj.af[lj - 1] < bi.af[0] - 1e-9 * scale { return none }
    let lx = |a: usize, b: usize| lessq(bi.xf[a], &bi.xs[a], bj.xf[b], &bj.xs[b], 1.0); // xs_i[a] < xs_j[b]
    let gx = |a: usize, b: usize| lessq(bj.xf[b], &bj.xs[b], bi.xf[a], &bi.xs[a], 1.0);
    let (mut p, mut q) = (0usize, 0usize);
    // start of the common range
    if lx(0, 0) { while p + 1 < li && !gx(p + 1, 0) { p += 1; } } else { while q + 1 < lj && !lx(0, q + 1) { q += 1; } }
    let mut seq: Vec<(i32, f64, usize, usize, f64)> = Vec::new();
    while p + 1 < li && q + 1 < lj {
        let lo = bi.xf[p].max(bj.xf[q]);
        let hi = bi.xf[p + 1].min(bj.xf[q + 1]);
        let s = if lessq(bi.af[p + 1], &bi.av[p + 1], bj.af[q], &bj.av[q], scale) { -1 } else if lessq(bj.af[q + 1], &bj.av[q + 1], bi.af[p], &bi.av[p], scale) { 1 } else { 0 };
        if hi > lo || s == 0 { let xm = (lo + hi) / 2.0; let ip = |b: &Branch, k: usize| { let w = b.xf[k + 1] - b.xf[k]; if w > 0.0 { b.af[k] + (b.af[k + 1] - b.af[k]) * (xm - b.xf[k]) / w } else { b.af[k] } }; seq.push((s, xm, p, q, ip(bi, p) - ip(bj, q))); }
        if lx(p + 1, q + 1) { p += 1; } else if gx(p + 1, q + 1) { q += 1; } else { p += 1; q += 1; }
    }
    let mut out = Vec::new();
    let (mut even, mut el, mut er, mut fextra) = (0, false, false, 0usize);
    let tol = 1e-12 * scale;
    let changes = |seq: &Vec<(i32, f64, usize, usize, f64)>, i: usize, j: usize, before: Option<i32>, after: Option<i32>| -> usize { let mut v: Vec<i32> = Vec::new(); if let Some(b) = before { v.push(b); } for k in i..=j { let d = seq[k].4; if d > tol { v.push(1); } else if d < -tol { v.push(-1); } } if let Some(a) = after { v.push(a); } v.windows(2).filter(|w| w[0] != w[1]).count() };
    let mut last: Option<i32> = None;
    let mut i = 0;
    while i < seq.len() {
        if seq[i].0 != 0 {
            if let Some(l) = last { if l != seq[i].0 && (i == 0 || seq[i - 1].0 != 0) { let s = &seq[i]; out.push(Cross { x: s.1, pi: s.2, pj: s.3, a: 0.0 }); } }
            last = Some(seq[i].0); i += 1; continue
        }
        let mut j = i;
        while j + 1 < seq.len() && seq[j + 1].0 == 0 { j += 1; }
        let next = if j + 1 < seq.len() { Some(seq[j + 1].0) } else { None };
        let ch = changes(&seq, i, j, last, next);
        match (last, next) {
            (None, _) => { el = true; fextra += ch; }
            (_, None) => { er = true; fextra += ch; }
            (Some(a), Some(b)) if a != b => { let s = &seq[(i + j) / 2]; out.push(Cross { x: (seq[i].1 + seq[j].1) / 2.0, pi: s.2, pj: s.3, a: 0.0 }); fextra += ch.saturating_sub(1); }
            _ => { even += 1; fextra += ch; }
        }
        i = j + 1;
    }
    for c in &mut out { c.a = (bi.af[c.pi] + bi.af[c.pi + 1] + bj.af[c.pj] + bj.af[c.pj + 1]) / 4.0; }
    (out, even, el, er, fextra)
}

struct Out { ok: bool, nsq: usize, sel_total: Option<BigUint>, rows: Vec<String>, sqvals: Vec<(usize, Q, Q)>, area: Q, min_slope: Option<f64>, min_slope_hi: Option<f64> }

fn keystr(k: &Key) -> String { match k { Key::VE(i, j) => format!("VE(v{i},e{j})"), Key::VV(i, j) => format!("VV(v{i},v{j})") } }
fn big(x: &BigUint) -> String { let s = x.to_string(); if s.len() > 24 { format!("{}.{}e{}", &s[..1], &s[1..6], s.len() - 1) } else { s } }

fn run_poly(name: &str, v: &[Pt], verbose: bool) -> Result<Out, String> {
    let n = v.len();
    if !is_simple(v) { return Err("NOT SIMPLE".into()) }
    println!("== {name}: {n} vertices, simple; samples per stretch {}", nsamp());
    for i in 0..n { for j in i + 1..n {
        let ((a, d), (b, e)) = (edge(v, i), edge(v, j));
        if !cross(&d, &e).is_zero() { continue }
        let dd = dot(&d, &d);
        let (x0, x1) = (dot(&sub(&b, &a), &d) / &dd, dot(&sub(&(&b.0 + &e.0, &b.1 + &e.1), &a), &d) / &dd);
        let (lo, hi) = (x0.clone().min(x1.clone()).max(Q::zero()), x0.max(x1).min(Q::one()));
        if lo < hi { return Err(format!("DEGENERATE: edges {i} and {j} are parallel with overlapping shadows. NOT TRACED.")) }
    } }
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() { return Err(format!("DEGENERATE: {} sliding families of squares. NOT TRACED.", sq.families.len())) }
    let area = exact::area2(v) / qi(2);
    let rho_eps = Q::new(1.into(), 10000.into());
    let lo2 = enclose_rho(v, &rho_eps, 40_000_000)?;
    let hi2 = &lo2 * (Q::one() + &rho_eps) * (Q::one() + &rho_eps);
    let (rl, rh) = (f(&lo2), f(&hi2));
    let af = f(&area);
    println!("Area = {:.6} (exact rational); rho^2 in [{:.6}, {:.6}] (proved); Area/(pi rho^2) = {:.4}; squares (exact enumerator): {}", af, rl, rh, af / (std::f64::consts::PI * rl), sq.squares.len());
    let mut chords = all_chords(v, &lo2, &hi2);
    chords.sort_by(|a, b| a.len2.cmp(&b.len2));
    let thin: Vec<usize> = (0..chords.len()).filter(|&i| chords[i].start.is_some()).collect();
    println!("thin chords: {} ({}); candidates tested exactly: {}", thin.len(), if thin.len() % 2 == 0 { "even" } else { "ODD" }, if n <= 12 { "all" } else { "those passing the local-extremum criterion" });
    let mut chk = Chk::default();
    let mut comps: Vec<Comp> = Vec::new();
    let mut done: Vec<Key> = Vec::new();
    let (mut und, mut pair_bad) = (0, 0);
    let mut on = vec![0usize; sq.squares.len()];
    for &i in &thin {
        if done.contains(&chords[i].key) { continue }
        let st = match chord_starts(v, chords[i].key) { Ok(mut s) if !s.is_empty() => s.remove(0), _ => continue };
        let c = trace_s(v, &area, &sq, st, None, &mut chk);
        done.push(chords[i].key);
        match (&c.end, &c.endkey) {
            (EndS::Und(e), _) => { und += 1; println!("  path from {}: UNDECIDED ({e}) after {} pieces", keystr(&chords[i].key), c.pieces); }
            (_, Some(k)) => { if done.contains(k) || !chords.iter().any(|x| x.key == *k && x.start.is_some()) { pair_bad += 1; println!("  PAIRING FAILURE at {}", keystr(k)); } done.push(*k); }
            _ => {}
        }
        if verbose { println!("  arc {} -> {:?}: {} pieces, {} samples, squares {:?}, start {:?}, end {:?}", keystr(&chords[i].key), c.endkey.as_ref().map(keystr), c.pieces, c.items.len(), c.squares, c.start, c.end); }
        for s in &c.squares { on[*s] += 1; }
        comps.push(c);
    }
    let arcs = comps.len();
    let (mut loops, mut loop_und) = (0, 0);
    for si in 0..sq.squares.len() {
        if on[si] > 0 || und > 0 { continue }
        let s = &sq.squares[si];
        let d0 = sub(&s.corners[1], &s.corners[0]);
        match try_piece(build_g(v, s.edges, &d0, 1), Alg::exact(Q::zero())) {
            Ok(Some(st)) => {
                let t0: [Q; 4] = [0, 1, 2, 3].map(|k| { let (a, d) = edge(v, s.edges[k]); dot(&sub(&s.corners[k], &a), &d) / dot(&d, &d) });
                let mut c = trace_s(v, &area, &sq, st, Some(si), &mut chk);
                if c.end == EndS::Open {
                    match sample(v, &area, &s.edges, &t0, None, &mut chk) { Ok(mut x) => { x.sq = Some(si); x.stretch = usize::MAX; c.items.insert(0, x); } Err(e) => { loop_und += 1; println!("  loop start: {e}"); continue } }
                    loops += 1;
                    let mut seen: Vec<usize> = c.squares.clone(); seen.sort(); seen.dedup();
                    for x in seen { on[x] += 1; }
                    if verbose { println!("  loop through square #{si}: {} squares met, {} pieces", c.squares.len(), c.pieces); }
                    comps.push(c);
                } else { loop_und += 1; println!("  loop from square #{si}: UNDECIDED ({:?})", c.end); }
            }
            _ => { loop_und += 1; println!("  loop from square #{si}: UNDECIDED (no start)"); }
        }
    }
    let all_once = on.iter().all(|&x| x == 1);
    println!("components: {arcs} arcs, {loops} loops; undecided paths {und}, undecided loops {loop_und}, pairing failures {pair_bad}; every square on exactly one component: {}", if und + loop_und > 0 { "UNDECIDED" } else if all_once { "yes" } else { "NO" });
    // branches
    let mut br: Vec<Branch> = Vec::new();
    let mut errs: Vec<String> = Vec::new();
    for (ci, c) in comps.iter().enumerate() { for r in 0..2 { branches_of(ci, c, r, &area, &mut chk, &mut br, &mut errs); } }
    for e in errs.iter().take(5) { println!("  ERROR: {e}"); }
    println!("exact checks at {} samples: duality A_0 + A_1 = Area fails {}; derivative identity dA/dtheta = R^2 (rational functions, {} samples) fails {}; monotone (Delta x > 0 and Delta A > 0 on every branch) fails {}; samples with k != 0: {}", chk.samples, chk.dual_bad, chk.deriv_n, chk.deriv_bad, chk.mono_bad, chk.knz);
    println!("floating diagnostic (unconfirmed): finite difference Delta A / Delta theta leaves the interval of the two end values of R^2 by at most {:.3e} (relative) over {} pairs", chk.fd_max, chk.fd_n);
    let mut ok = chk.dual_bad + chk.deriv_bad + chk.mono_bad + pair_bad + errs.len() == 0;
    // squares at theta = pi/2: both readings
    let mut sqvals: Vec<(usize, Q, Q)> = Vec::new();
    for b in &br { for (i, s) in b.sq.iter().enumerate() { if let Some(id) = s { if !sqvals.iter().any(|(j, a, _)| j == id && a == &b.av[i]) { sqvals.push((*id, b.av[i].clone(), b.r2[i].clone())); } } } }
    sqvals.sort_by(|a, b| a.1.cmp(&b.1));
    // crossings
    let nb = br.len();
    let mut stations: Vec<Vec<(f64, usize)>> = vec![Vec::new(); nb];
    let mut nodes = 2usize; // 0 = SRC, 1 = SNK
    let mut sqnode: HashMap<(usize, String), usize> = HashMap::new();
    let mut node_info: Vec<String> = vec!["SRC".into(), "SNK".into()];
    for (bi, b) in br.iter().enumerate() {
        if b.left == Nd::Src { stations[bi].push((-2.0, 0)); }
        if b.right == Nd::Snk { stations[bi].push((2.0, 1)); }
        for (i, s) in b.sq.iter().enumerate() { if let Some(id) = s {
            let key = (*id, b.av[i].to_string());
            let nd = *sqnode.entry(key).or_insert_with(|| { nodes += 1; node_info.push(format!("sq{id}")); nodes - 1 });
            stations[bi].push((b.xf[i], nd));
        } }
    }
    let (mut ncross, mut even, mut edge_exp, mut edge_unexp) = (0usize, 0usize, 0usize, 0usize);
    let mut fextra_tot = 0usize;
    let mut cross_at_half = 0;
    for i in 0..nb { for j in i + 1..nb {
        let (cs, ev, el, er, fx) = crossings(&br[i], &br[j], af);
        if !(br[i].comp == br[j].comp && br[i].reading == br[j].reading && (br[i].run + 1 == br[j].run || br[j].run + 1 == br[i].run)) { fextra_tot += fx; }
        even += ev;
        let adj = br[i].comp == br[j].comp && br[i].reading == br[j].reading && (br[i].run + 1 == br[j].run || br[j].run + 1 == br[i].run);
        let share_sq = |a: Option<usize>, b: Option<usize>| a.is_some() && a == b;
        if el { if (br[i].left == Nd::Src && br[j].left == Nd::Src) || adj || share_sq(br[i].sq[0], br[j].sq[0]) { edge_exp += 1 } else { edge_unexp += 1 } }
        if er { if (br[i].right == Nd::Snk && br[j].right == Nd::Snk) || adj || share_sq(*br[i].sq.last().unwrap_or(&None), *br[j].sq.last().unwrap_or(&None)) { edge_exp += 1 } else { edge_unexp += 1 } }
        for c in cs {
            ncross += 1;
            if c.x.abs() < 1e-6 { cross_at_half += 1; }
            nodes += 1; node_info.push(format!("x(theta={:.5},A/Area={:.5})", (-c.x).acos(), c.a / af));
            stations[i].push((c.x, nodes - 1));
            stations[j].push((c.x, nodes - 1));
        }
    } }
    println!("Gamma: {} branches (monotone in theta, both readings); crossings certified by exact samples and monotonicity: {ncross} (each an odd number of crossings in its window, counted as one); undecided windows flanked by equal order (0 or 2 crossings): {even}; undecided at a common end (expected: common node or fold): {edge_exp}; undecided at an end, unexplained: {edge_unexp}; crossings within 1e-6 of pi/2 (floating): {cross_at_half}; further crossings proposed by floating linear interpolation inside undecided windows, NOT in the graph (unconfirmed; cusp-adjacent pairs excluded): {fextra_tot}", nb);
    // DAG
    let mut adjl: Vec<Vec<usize>> = vec![Vec::new(); nodes];
    let mut ties = 0;
    for st in &mut stations {
        st.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(Ordering::Equal));
        for w in st.windows(2) { if w[0].1 != w[1].1 { if (w[1].0 - w[0].0).abs() < 1e-12 { ties += 1; } adjl[w[0].1].push(w[1].1); } }
    }
    let mut indeg = vec![0usize; nodes];
    for a in &adjl { for &b in a { indeg[b] += 1; } }
    let mut order: Vec<usize> = (0..nodes).filter(|&i| indeg[i] == 0).collect();
    let mut h = 0;
    while h < order.len() { let u = order[h]; h += 1; for &w in &adjl[u] { indeg[w] -= 1; if indeg[w] == 0 { order.push(w); } } }
    let acyclic = order.len() == nodes;
    let mut from = vec![BigUint::from(0u32); nodes];
    let mut to = vec![BigUint::from(0u32); nodes];
    from[0] = BigUint::from(1u32);
    to[1] = BigUint::from(1u32);
    if acyclic {
        for &u in &order { let fu = from[u].clone(); for &w in &adjl[u] { from[w] += &fu; } }
        for &u in order.iter().rev() { let mut t = to[u].clone(); for &w in &adjl[u] { t += &to[w]; } if u != 1 { to[u] = t; } }
    }
    let total = if acyclic { Some(from[1].clone()) } else { None };
    let certified = even == 0 && edge_unexp == 0 && und + loop_und == 0 && ties == 0;
    println!("selection graph: {nodes} nodes, acyclic: {acyclic}; order ties of stations on a branch (floating order): {ties}");
    println!("SELECTIONS (monotone continuous paths in Gamma from (0,0) to (pi,Area), switching only at crossings): {}  [{}]", total.as_ref().map_or("UNDECIDED".into(), big), if certified { "all crossings decided at the sampling resolution; uniqueness of the crossing inside each window is not certified" } else { "UNCONFIRMED: some windows undecided, see the counts above" });
    println!("  labelled squares at theta = pi/2 (value, slope = R^2 = side^2/2; left and right slopes are equal unless a crossing sits at pi/2):");
    println!("   sq#   A/Area        A/(pi rho^2)  slope/rho^2   selections through it   admissible (A >= Area/2)");
    let mut rows = Vec::new();
    let (mut min_slope, mut min_slope_hi): (Option<f64>, Option<f64>) = (None, None);
    for (id, a, r2) in &sqvals {
        let nd = sqnode.get(&(*id, a.to_string())).copied();
        let cnt = nd.map(|k| &from[k] * &to[k]).unwrap_or_default();
        let sl = f(r2) / rl;
        let hi = a * qi(2) >= area;
        if cnt > BigUint::from(0u32) { min_slope = Some(min_slope.map_or(sl, |m: f64| m.min(sl))); if hi { min_slope_hi = Some(min_slope_hi.map_or(sl, |m: f64| m.min(sl))); } }
        let line = format!("   {id:3}   {:.9}   {:10.5}   {:10.6}   {:>22}   {}", f(&(a / &area)), f(a) / (std::f64::consts::PI * rl), sl, big(&cnt), if hi { "yes" } else { "no" });
        println!("{line}");
        rows.push(line);
    }
    let mean = af / std::f64::consts::PI / rl;
    println!("  mean slope Area/pi = {:.5} rho^2.  MIN over selections of the slope at pi/2: {} rho^2;  over selections with value >= Area/2: {} rho^2", mean, min_slope.map_or("none".into(), |x| format!("{x:.6}")), min_slope_hi.map_or("none".into(), |x| format!("{x:.6}")));
    println!("SROW\t{name}\t{n}\t{}\t{arcs}/{loops}\t{nb}\t{ncross}\t{even}\t{edge_unexp}\t{}\t{}\t{}\t{}\t{:.5}\t{}", sq.squares.len(), und + loop_und, total.as_ref().map_or("UNDECIDED".into(), big), min_slope.map_or("-".into(), |x| format!("{x:.6}")), min_slope_hi.map_or("-".into(), |x| format!("{x:.6}")), mean, if ok && certified { "checks ok" } else if ok { "checks ok, graph unconfirmed" } else { "CHECK FAILED" });
    if und + loop_und > 0 { ok = ok && true; }
    Ok(Out { ok, nsq: sq.squares.len(), sel_total: total, rows, sqvals, area, min_slope, min_slope_hi })
}

fn ints(c: &[(i64, i64)]) -> Vec<Pt> { c.iter().map(|&(x, y)| (qi(x), qi(y))).collect() }
fn ccw(v: Vec<Pt>) -> Vec<Pt> { if exact::area2(&v).is_negative() { v.into_iter().rev().collect() } else { v } }
fn validate() -> Result<bool, String> {
    println!("VALIDATION (slope)");
    let mut ok = true;
    // (ii-a) triangle (0,0),(4,0),(1,3): by hand (drafts/action.md) the square of side 12/7 on the base has actions 18/7 and 24/7
    let r = run_poly("validation (ii-a): triangle (0,0),(4,0),(1,3)", &ints(&[(0, 0), (4, 0), (1, 3)]), true)?;
    let (w1, w2) = (exact::parse_q("18/7")?, exact::parse_q("24/7")?);
    let s2 = exact::parse_q("72/49")?; // R^2 = side^2/2
    let hit = r.sqvals.iter().any(|(_, a, r2)| a == &w1 && r2 == &s2) && r.sqvals.iter().any(|(_, a, r2)| a == &w2 && r2 == &s2);
    println!("validation (ii-a): triangle: 3 squares, 6 labelled values at pi/2; the square of side 12/7 carries exactly 18/7 and 24/7 with slope 72/49 (by hand); all exact checks pass: {}", if hit && r.ok && r.nsq == 3 && r.sqvals.len() == 6 { "PASS" } else { "FAIL" });
    ok &= hit && r.ok && r.nsq == 3;
    // by hand for a triangle: 3 arcs altitude -> edge, each from (0,0) to (pi,Area) in one reading and back in the other; every arc is monotone
    // (ii-b) acute triangle and a generic quadrilateral: all checks
    for (nm, c) in [("validation (ii-b): acute triangle (0,0),(7,0),(3,5)", vec![(0i64, 0i64), (7, 0), (3, 5)]), ("validation (ii-c): quadrilateral (0,0),(10,1),(8,7),(1,5)", vec![(0, 0), (10, 1), (8, 7), (1, 5)]), ("validation (ii-d): convex pentagon", vec![(0, 0), (9, 1), (11, 6), (5, 10), (-2, 5)])] {
        let r = run_poly(nm, &ints(&c), true)?;
        println!("{nm}: exact checks (duality, derivative identity, monotone, pairing): {}", if r.ok { "PASS" } else { "FAIL" });
        ok &= r.ok;
    }
    // (iii) P(40): the exact table of actionx: A/Area = 0.2840025 and 0.7159975
    let p40 = "-320,3;-3,-3;-237,-1;-242,-239;4,-242;3,-16;7,-281;248,-318;245,1;9,0;0,9;4,241;-288,241";
    let r = run_poly("validation (iii): P(40)", &ccw(parse_poly(p40)?), false)?;
    let vals: Vec<f64> = r.sqvals.iter().map(|(_, a, _)| f(&(a / &r.area))).collect();
    let p_ok = r.ok && vals.len() == 2 && (vals[0] - 0.2840025).abs() < 5e-8 && (vals[1] - 0.7159975).abs() < 5e-8;
    println!("validation (iii): P(40): one square, values at pi/2 {:?} against the exact table of actionx 0.2840025, 0.7159975 (7 decimals): {}", vals, if p_ok { "PASS" } else { "FAIL" });
    ok &= p_ok;
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    Ok(ok)
}
fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut text, mut name, mut verbose, mut val) = (None, String::from("polygon"), false, false);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "validate" => val = true,
            "--name" => { name = args.get(i + 1).ok_or("--name needs a value")?.clone(); i += 1 }
            "--k" => { NSAMP.store(args.get(i + 1).ok_or("--k needs a value")?.parse().map_err(|_| "k")?, AO::Relaxed); i += 1 }
            "--verbose" => verbose = true,
            "--file" => { let body = std::fs::read_to_string(args.get(i + 1).ok_or("--file needs a path")?).map_err(|e| e.to_string())?; text = Some(body.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty file")?.to_string()); i += 1 }
            other => text = Some(other.to_string()),
        }
        i += 1;
    }
    if val { validate()?; return Ok(()) }
    let text = text.ok_or("usage: slope validate | [--k K] [--name NAME] [--verbose] (--file PATH | \"x,y;...\")")?;
    let v = ccw(parse_poly(&text)?);
    run_poly(&name, &v, verbose)?;
    Ok(())
}
fn main() { if let Err(e) = run() { println!("ERROR: {e}"); std::process::exit(1); } }
