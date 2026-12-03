//! rectx: inscribed RECTANGLES of a rational polygon, exactly.
//!
//! A rectangle with corners c0 = p, c1 = p + v, c2 = p + v + s R v, c3 = p + s R v (R the
//! quarter turn) has side ratio |c0c3| / |c0c1| = s.  Every inscribed rectangle of aspect
//! k >= 1 has a labelling with s = k, so all of them are found by taking ALL ordered
//! quadruples of edges (e0, e1, e2, e3) with s = k.  "Corner j on the line of e_j" is linear
//! in (p, v) once s is fixed; for k = 1 this is the square enumeration of
//! `exact::inscribed_squares`.
//!
//! * `enum`: for a rational s, every quadruple's 4 x 4 system is solved exactly.  Singular
//!   systems are analysed by exact Gaussian elimination: inconsistent, point-sized only, or a
//!   one-parameter FAMILY (its exact parameter interval is computed and the family is
//!   reported); a family of dimension >= 2 is reported as UNDECIDED.
//! * `sweep`: by Cramer's rule the solution of a quadruple is a rational function of s whose
//!   numerators and denominator D(s) have degree <= 2.  "Corner j on its closed edge" is
//!   0 <= T_j(s)/D(s) <= L_j with deg T_j <= 2, and "long side >= R" is
//!   G(s) = s^2 |V(s)|^2 - R^2 D(s)^2 >= 0 (deg <= 4).  All real roots of these polynomials
//!   in (1, smax) are isolated (Sturm chains), made pairwise distinct (gcds), and the status
//!   (valid and large) is decided exactly at every root and at a rational point of every gap.
//!   The result is the exact set of aspects in [1, smax] with an inscribed rectangle of long
//!   side >= R coming from a quadruple with D not identically 0.  Quadruples with D == 0
//!   identically and isolated poles are listed separately (see the output).
//!
//!   rectx validate
//!   rectx enum FAMILY M K [K ...]        (FAMILY = data file "x y dx dy", vertex = m(x,y)+(dx,dy))
//!   rectx sweep FAMILY M SMAX [F ...]   (threshold R = F rho, F default 1; each with rho_hi and rho_lo)
//!   rectx scan FAMILY M S0 S1 STEPS     (largest area / short side on a grid; maximality floating point)
//!   rectx quad FAMILY M E0 E1 E2 E3     (one quadruple: D(s), its roots, sizes)
//!   rectx point FAMILY M S               (one exact rectangle report at a rational s)
//! Every command first runs and prints the validation block and aborts if it fails.
use doorways::exact::{enclose_rho, f, inscribed_squares, is_simple, parse_q, sqrt_down, sqrt_up, Pt, Q};
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::collections::BTreeMap;

fn qi(n: i64) -> Q { Q::from_integer(n.into()) }
fn sg(x: &Q) -> i32 { if x.is_positive() { 1 } else if x.is_negative() { -1 } else { 0 } }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn cross(a: &Pt, b: &Pt) -> Q { &a.0 * &b.1 - &a.1 * &b.0 }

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
fn sqfree(a: &P) -> P { if deg(a) <= 1 { return monic(a) } let g = pgcd(a, &pderiv(a)); monic(&if deg(&g) >= 1 { pdivrem(a, &g).0 } else { a.clone() }) }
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
/// distinct real roots in the OPEN interval (a, b) of the squarefree polynomial ch[0]
fn count_open(ch: &[P], a: &Q, b: &Q) -> i64 { if a >= b { return 0 } variations(ch, a) - variations(ch, b) - if peval(&ch[0], b).is_zero() { 1 } else { 0 } }

/// A real algebraic number: the unique root of the squarefree p in the open (lo, hi), or lo = hi exactly.
#[derive(Clone, Debug)]
struct Alg { p: P, lo: Q, hi: Q }
impl Alg {
    fn exact(r: Q) -> Alg { Alg { p: plin(-r.clone(), Q::one()), lo: r.clone(), hi: r } }
    fn is_exact(&self) -> bool { self.lo == self.hi }
    fn refine(&mut self) {
        if self.is_exact() { return }
        let mid = (&self.lo + &self.hi) / qi(2);
        if peval(&self.p, &mid).is_zero() { self.lo = mid.clone(); self.hi = mid; return }
        let ch = sturm(&self.p);
        if count_open(&ch, &self.lo, &mid) >= 1 { self.hi = mid } else { self.lo = mid }
    }
    fn fl(&self) -> f64 { (f(&self.lo) + f(&self.hi)) / 2.0 }
    fn width_below(&mut self, w: &Q) { while !self.is_exact() && &(&self.hi - &self.lo) > w { self.refine() } }
    /// closed form when deg p <= 2
    fn closed(&self) -> String {
        if self.is_exact() { return format!("{}", self.lo) }
        if deg(&self.p) == 2 {
            let (c, b, a) = (&self.p[0], &self.p[1], &self.p[2]);
            let disc = b * b - qi(4) * a * c;
            let mid = (&self.lo + &self.hi) / qi(2);
            let sign = if mid > -b / (qi(2) * a) { "+" } else { "-" };
            return format!("({} {} sqrt({})) / {}", -b, sign, disc, qi(2) * a);
        }
        format!("root of {} in ({}, {})", pstr(&self.p), self.lo, self.hi)
    }
}
fn pstr(p: &P) -> String { p.iter().enumerate().rev().map(|(i, c)| format!("({c}) s^{i}")).collect::<Vec<_>>().join(" + ") }

/// exact sign of f at the algebraic number a
fn sign_at(a: &mut Alg, fp: &P) -> i32 {
    if fp.is_empty() { return 0 }
    if a.is_exact() { return sg(&peval(fp, &a.lo)) }
    let g = pgcd(&a.p, fp);
    if deg(&g) >= 1 && count_open(&sturm(&g), &a.lo, &a.hi) >= 1 { return 0 }
    let fs = sqfree(fp);
    let ch = if deg(&fs) >= 1 { sturm(&fs) } else { vec![] };
    loop {
        if a.is_exact() { return sg(&peval(fp, &a.lo)) }
        let none = deg(&fs) < 1 || count_open(&ch, &a.lo, &a.hi) == 0;
        if none { let mid = (&a.lo + &a.hi) / qi(2); return sg(&peval(fp, &mid)) }
        a.refine();
    }
}
fn cmp_alg(a: &mut Alg, b: &mut Alg) -> Ordering {
    loop {
        if a.is_exact() && b.is_exact() { return a.lo.cmp(&b.lo) }
        if a.hi <= b.lo && !(a.is_exact() && b.is_exact()) { if a.hi < b.lo || !a.is_exact() || !b.is_exact() { if !(a.is_exact() && a.lo == b.lo && b.is_exact()) { return Ordering::Less } } }
        if b.hi <= a.lo { return Ordering::Greater }
        // overlapping
        if a.is_exact() { if peval(&b.p, &a.lo).is_zero() { return Ordering::Equal } b.refine(); continue }
        if b.is_exact() { if peval(&a.p, &b.lo).is_zero() { return Ordering::Equal } a.refine(); continue }
        let g = pgcd(&a.p, &b.p);
        if deg(&g) >= 1 {
            let (lo, hi) = (a.lo.clone().max(b.lo.clone()), a.hi.clone().min(b.hi.clone()));
            if count_open(&sturm(&g), &lo, &hi) >= 1 { return Ordering::Equal }
        }
        a.refine();
        b.refine();
    }
}
/// all roots of p in the open interval (a, b)
fn isolate(p: &P, a: &Q, b: &Q) -> Vec<Alg> {
    let p = sqfree(p);
    if deg(&p) < 1 { return vec![] }
    let ch = sturm(&p);
    let mut out = vec![];
    let mut stack = vec![(a.clone(), b.clone())];
    while let Some((lo, hi)) = stack.pop() {
        let c = count_open(&ch, &lo, &hi);
        if c == 0 { continue }
        if c == 1 { out.push(Alg { p: p.clone(), lo, hi }); continue }
        let mid = (&lo + &hi) / qi(2);
        if peval(&p, &mid).is_zero() { out.push(Alg::exact(mid.clone())); }
        stack.push((lo, mid.clone()));
        stack.push((mid, hi));
    }
    out
}
/// interval enclosure of p on [lo, hi]
fn ienc(p: &P, lo: &Q, hi: &Q) -> (Q, Q) {
    let (mut a, mut b) = (Q::zero(), Q::zero());
    for c in p.iter().rev() {
        let cand = [&a * lo, &a * hi, &b * lo, &b * hi];
        let mn = cand.iter().min().unwrap().clone();
        let mx = cand.iter().max().unwrap().clone();
        a = mn + c;
        b = mx + c;
    }
    (a, b)
}

// ------------------------------------------------------------------ polygon and edges
struct Edge { a: Pt, d: Pt, l: Q, n: Pt, c: Q }
fn edges(v: &[Pt]) -> Vec<Edge> {
    let k = v.len();
    (0..k).map(|i| {
        let (a, b) = (v[i].clone(), v[(i + 1) % k].clone());
        let d = sub(&b, &a);
        let n = (d.1.clone(), -d.0.clone());
        let c = dot(&n, &a);
        Edge { l: dot(&d, &d), a, d, n, c }
    }).collect()
}
fn on_edge(e: &Edge, p: &Pt) -> bool {
    let w = sub(p, &e.a);
    if !cross(&e.d, &w).is_zero() { return false }
    let t = dot(&w, &e.d);
    !t.is_negative() && t <= e.l
}
const AB: [(i64, i64); 4] = [(0, 0), (1, 0), (1, 1), (0, 1)];

/// A quadruple's solution as rational functions of s.
struct Quad { e: [usize; 4], d: P, num: [P; 4], cx: [P; 4], cy: [P; 4], t: [P; 4], u: [P; 4], v2: P }
fn det4(m: &[[P; 4]; 4]) -> P {
    let mut r: P = vec![];
    let perms = permutations4();
    for (pm, sgn) in perms {
        let mut t = pc(qi(sgn));
        for i in 0..4 { t = pmul(&t, &m[i][pm[i]]); if t.is_empty() { break } }
        r = padd(&r, &t);
    }
    r
}
fn permutations4() -> Vec<([usize; 4], i64)> {
    let mut out = vec![];
    for a in 0..4 { for b in 0..4 { for c in 0..4 { for d in 0..4 {
        let p = [a, b, c, d];
        let mut ok = true;
        for i in 0..4 { for j in i + 1..4 { if p[i] == p[j] { ok = false } } }
        if !ok { continue }
        let mut inv = 0;
        for i in 0..4 { for j in i + 1..4 { if p[i] > p[j] { inv += 1 } } }
        out.push((p, if inv % 2 == 0 { 1 } else { -1 }));
    } } } }
    out
}
fn make_quad(es: &[Edge], e: [usize; 4]) -> Quad {
    let mut m: [[P; 4]; 4] = Default::default();
    let mut rhs: [P; 4] = Default::default();
    for j in 0..4 {
        let ed = &es[e[j]];
        let (al, be) = (qi(AB[j].0), qi(AB[j].1));
        let (nx, ny) = (&ed.n.0, &ed.n.1);
        m[j] = [pc(nx.clone()), pc(ny.clone()), plin(&al * nx, &be * ny), plin(&al * ny, -(&be * nx))];
        rhs[j] = pc(ed.c.clone());
    }
    let d = det4(&m);
    let num: [P; 4] = std::array::from_fn(|k| { let mut mm = m.clone(); for j in 0..4 { mm[j][k] = rhs[j].clone(); } det4(&mm) });
    let s = plin(Q::zero(), Q::one());
    let mut cx: [P; 4] = Default::default();
    let mut cy: [P; 4] = Default::default();
    let mut t: [P; 4] = Default::default();
    let mut u: [P; 4] = Default::default();
    for j in 0..4 {
        let (al, be) = (qi(AB[j].0), qi(AB[j].1));
        let bs = pscale(&s, &be);
        cx[j] = psub(&padd(&num[0], &pscale(&num[2], &al)), &pmul(&bs, &num[3]));
        cy[j] = padd(&padd(&num[1], &pscale(&num[3], &al)), &pmul(&bs, &num[2]));
        let ed = &es[e[j]];
        t[j] = padd(&pscale(&psub(&cx[j], &pscale(&d, &ed.a.0)), &ed.d.0), &pscale(&psub(&cy[j], &pscale(&d, &ed.a.1)), &ed.d.1));
        u[j] = psub(&pscale(&d, &ed.l), &t[j]);
    }
    let v2 = padd(&pmul(&num[2], &num[2]), &pmul(&num[3], &num[3]));
    Quad { e, d, num, cx, cy, t, u, v2 }
}

// ------------------------------------------------------------------ rectangles at a rational s
#[derive(Clone, Debug)]
struct Rect { e: [usize; 4], c: [Pt; 4], short2: Q, long2: Q, s: Q }
fn rect_from(e: [usize; 4], x: &[Q; 4], s: &Q) -> Rect {
    let (px, py, vx, vy) = (&x[0], &x[1], &x[2], &x[3]);
    let c: [Pt; 4] = std::array::from_fn(|j| {
        let (al, be) = (qi(AB[j].0), qi(AB[j].1) * s);
        (px + &al * vx - &be * vy, py + &al * vy + &be * vx)
    });
    let v2 = vx * vx + vy * vy;
    Rect { e, c, short2: v2.clone(), long2: s * s * v2, s: s.clone() }
}
/// independent exact check of an inscribed rectangle of side ratio s
fn verify(es: &[Edge], r: &Rect) -> bool {
    let c = &r.c;
    if !(0..4).all(|j| on_edge(&es[r.e[j]], &c[j])) { return false }
    let (a, b) = (sub(&c[1], &c[0]), sub(&c[3], &c[0]));
    if !dot(&a, &b).is_zero() { return false }
    if sub(&c[2], &c[1]) != b { return false }
    let (a2, b2) = (dot(&a, &a), dot(&b, &b));
    !a2.is_zero() && b2 == &r.s * &r.s * &a2 && a2 == r.short2 && b2 == r.long2
}
#[derive(Clone, Debug)]
struct Family { e: [usize; 4], ends: [Rect; 2] }
#[derive(Default)]
struct EnumOut { rects: Vec<Rect>, families: Vec<Family>, undecided: Vec<[usize; 4]> }
fn row_at(es: &[Edge], e: usize, j: usize, s: &Q) -> [Q; 5] {
    let ed = &es[e];
    let (al, be) = (qi(AB[j].0), qi(AB[j].1) * s);
    let (nx, ny) = (&ed.n.0, &ed.n.1);
    [nx.clone(), ny.clone(), &al * nx + &be * ny, &al * ny - &be * nx, ed.c.clone()]
}
/// RREF solve: None (inconsistent), or (particular, kernel basis)
fn solve(rows: &[[Q; 5]; 4]) -> Option<([Q; 4], Vec<[Q; 4]>)> {
    let mut m: Vec<Vec<Q>> = rows.iter().map(|r| r.to_vec()).collect();
    let mut piv = vec![];
    let mut rk = 0;
    for col in 0..4 {
        let Some(p) = (rk..4).find(|&r| !m[r][col].is_zero()) else { continue };
        m.swap(rk, p);
        let pv = m[rk][col].clone();
        for x in m[rk].iter_mut() { *x = &*x / &pv; }
        for r in 0..4 { if r != rk && !m[r][col].is_zero() { let fct = m[r][col].clone(); let pr = m[rk].clone(); for (x, y) in m[r].iter_mut().zip(&pr) { *x = &*x - &fct * y; } } }
        piv.push(col);
        rk += 1;
    }
    for r in rk..4 { if !m[r][4].is_zero() { return None } }
    let mut x0: [Q; 4] = std::array::from_fn(|_| Q::zero());
    for (i, &c) in piv.iter().enumerate() { x0[c] = m[i][4].clone(); }
    let free: Vec<usize> = (0..4).filter(|c| !piv.contains(c)).collect();
    let mut ker = vec![];
    for &fc in &free {
        let mut k: [Q; 4] = std::array::from_fn(|_| Q::zero());
        k[fc] = Q::one();
        for (i, &c) in piv.iter().enumerate() { k[c] = -m[i][fc].clone(); }
        ker.push(k);
    }
    Some((x0, ker))
}
fn tpar(es: &[Edge], e: usize, p: &Pt) -> Q { let ed = &es[e]; dot(&sub(p, &ed.a), &ed.d) / &ed.l }
fn enumerate(es: &[Edge], s: &Q, threads: usize) -> EnumOut {
    let n = es.len();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let parts: Vec<EnumOut> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(|| {
            let mut out = EnumOut::default();
            loop {
                let e0 = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if e0 >= n { break }
                for e1 in 0..n { for e2 in 0..n { for e3 in 0..n {
                    let e = [e0, e1, e2, e3];
                    let rows: [[Q; 5]; 4] = std::array::from_fn(|j| row_at(es, e[j], j, s));
                    let Some((x0, ker)) = solve(&rows) else { continue };
                    if ker.is_empty() {
                        if x0[2].is_zero() && x0[3].is_zero() { continue }
                        let r = rect_from(e, &x0, s);
                        if (0..4).all(|j| { let t = tpar(es, e[j], &r.c[j]); !t.is_negative() && t <= Q::one() }) { out.rects.push(r); }
                    } else if ker.len() == 1 {
                        let k = &ker[0];
                        // corner params affine in lambda
                        let r0 = rect_from(e, &x0, s);
                        let x1: [Q; 4] = std::array::from_fn(|i| &x0[i] + &k[i]);
                        let r1 = rect_from(e, &x1, s);
                        let (mut lo, mut hi): (Option<Q>, Option<Q>) = (None, None);
                        let mut empty = false;
                        for j in 0..4 {
                            let a = tpar(es, e[j], &r0.c[j]);
                            let b = &tpar(es, e[j], &r1.c[j]) - &a;
                            if b.is_zero() { if a.is_negative() || a > Q::one() { empty = true } continue }
                            let (l1, l2) = (-&a / &b, (Q::one() - &a) / &b);
                            let (mn, mx) = if l1 < l2 { (l1, l2) } else { (l2, l1) };
                            lo = Some(lo.map_or(mn.clone(), |x: Q| x.max(mn)));
                            hi = Some(hi.map_or(mx.clone(), |x: Q| x.min(mx)));
                        }
                        let (Some(lo), Some(hi)) = (lo, hi) else { out.undecided.push(e); continue };
                        if empty || lo > hi { continue }
                        let xa: [Q; 4] = std::array::from_fn(|i| &x0[i] + &lo * &k[i]);
                        let xb: [Q; 4] = std::array::from_fn(|i| &x0[i] + &hi * &k[i]);
                        let (ra, rb) = (rect_from(e, &xa, s), rect_from(e, &xb, s));
                        if lo == hi { if !ra.short2.is_zero() { out.rects.push(ra); } continue }
                        // v affine in lambda: identically zero only if zero at both ends
                        if ra.short2.is_zero() && rb.short2.is_zero() { continue }
                        out.families.push(Family { e, ends: [ra, rb] });
                    } else {
                        // >= 2 free parameters: only report when non-point solutions could exist
                        let vfree = ker.iter().any(|k| !k[2].is_zero() || !k[3].is_zero());
                        if vfree || !x0[2].is_zero() || !x0[3].is_zero() { out.undecided.push(e); }
                    }
                } } }
            }
            out
        })).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut out = EnumOut::default();
    let mut seen = BTreeMap::new();
    for p in parts {
        for r in p.rects { let mut key = r.c.to_vec(); key.sort(); seen.entry(key).or_insert(r); }
        out.families.extend(p.families);
        out.undecided.extend(p.undecided);
    }
    out.rects = seen.into_values().collect();
    out.rects.sort_by(|a, b| b.long2.cmp(&a.long2));
    // families: dedupe by the unordered pair of end corner sets
    let mut fseen = BTreeMap::new();
    for fm in out.families.drain(..) {
        let mut ka = fm.ends[0].c.to_vec(); ka.sort();
        let mut kb = fm.ends[1].c.to_vec(); kb.sort();
        let key = if ka < kb { (ka, kb) } else { (kb, ka) };
        fseen.entry(key).or_insert(fm);
    }
    out.families = fseen.into_values().collect();
    out.undecided.sort();
    out
}

// ------------------------------------------------------------------ sweep over s in [1, smax]
#[derive(Clone, Debug)]
enum Pnt { R(Q), A(Alg) }
impl Pnt {
    fn fl(&self) -> f64 { match self { Pnt::R(q) => f(q), Pnt::A(a) => a.fl() } }
    fn alg(&self) -> Alg { match self { Pnt::R(q) => Alg::exact(q.clone()), Pnt::A(a) => a.clone() } }
}
fn sign_pt(p: &mut Pnt, fp: &P) -> i32 { match p { Pnt::R(q) => if fp.is_empty() { 0 } else { sg(&peval(fp, q)) }, Pnt::A(a) => sign_at(a, fp) } }
#[derive(Clone, Copy, PartialEq, Debug)]
enum St { Yes, No, Pole }
fn status(q: &Quad, g: &P, p: &mut Pnt) -> St {
    let sd = sign_pt(p, &q.d);
    if sd == 0 { return St::Pole }
    for j in 0..4 {
        if sign_pt(p, &q.t[j]) * sd < 0 || sign_pt(p, &q.u[j]) * sd < 0 { return St::No }
    }
    if sign_pt(p, g) < 0 { return St::No }
    if sign_pt(p, &q.v2) == 0 { return St::No } // point-sized: not a rectangle
    St::Yes
}
fn active(q: &Quad, g: &P, p: &mut Pnt) -> String {
    let mut v = vec![];
    for j in 0..4 {
        if sign_pt(p, &q.t[j]) == 0 { v.push(format!("corner {j} at the START vertex v{} of edge {}", q.e[j], q.e[j])) }
        if sign_pt(p, &q.u[j]) == 0 { v.push(format!("corner {j} at the END vertex v{} of edge {}", (q.e[j] + 1) % 1_000_000, q.e[j])) }
    }
    if sign_pt(p, g) == 0 { v.push("long side = R".into()) }
    if v.is_empty() { "none (interior)".into() } else { v.join("; ") }
}
struct Run { e: [usize; 4], start: Pnt, end: Pnt, why_start: String, why_end: String, sample: Q }
struct SweepOut { runs: Vec<Run>, poles: Vec<([usize; 4], Pnt)>, anomalies: Vec<String>, degenerate: Vec<[usize; 4]> }
fn sweep_quad(q: &Quad, r2: &Q, smax: &Q, out: &mut SweepOut) {
    let one = Q::one();
    let s = plin(Q::zero(), Q::one());
    let g = psub(&pmul(&pmul(&s, &s), &q.v2), &pscale(&pmul(&q.d, &q.d), r2));
    // quick exit: if G < 0 on all of [1, smax] (no root and negative at 1), nothing large
    let mut polys: Vec<P> = vec![q.d.clone(), g.clone(), q.v2.clone()];
    for j in 0..4 { polys.push(q.t[j].clone()); polys.push(q.u[j].clone()); }
    // distinct monic squarefree factors
    let mut fac: Vec<P> = vec![];
    for p in &polys { if deg(p) >= 1 { let m = sqfree(p); if !fac.contains(&m) { fac.push(m); } } }
    // coprime basis (small degrees)
    loop {
        let mut changed = false;
        'outer: for i in 0..fac.len() { for j in i + 1..fac.len() {
            let gg = pgcd(&fac[i], &fac[j]);
            if deg(&gg) >= 1 {
                let (a, b) = (monic(&pdivrem(&fac[i], &gg).0), monic(&pdivrem(&fac[j], &gg).0));
                let mut nf: Vec<P> = fac.iter().enumerate().filter(|(k, _)| *k != i && *k != j).map(|(_, p)| p.clone()).collect();
                for p in [a, b, gg] { if deg(&p) >= 1 && !nf.contains(&p) { nf.push(p) } }
                fac = nf;
                changed = true;
                break 'outer;
            }
        } }
        if !changed { break }
    }
    let mut roots: Vec<Alg> = vec![];
    for p in &fac { roots.extend(isolate(p, &one, smax)); }
    // make the isolating intervals disjoint (distinct roots since the basis is coprime)
    loop {
        roots.sort_by(|a, b| a.lo.cmp(&b.lo).then(a.hi.cmp(&b.hi)));
        let mut changed = false;
        for i in 0..roots.len().saturating_sub(1) {
            let ov = if roots[i].is_exact() && roots[i + 1].is_exact() { false } else { roots[i].hi > roots[i + 1].lo || (roots[i].hi == roots[i + 1].lo && (roots[i].is_exact() || roots[i + 1].is_exact())) };
            if ov { roots[i].refine(); roots[i + 1].refine(); changed = true; }
        }
        if !changed { break }
    }
    let mut pts: Vec<Pnt> = vec![Pnt::R(one.clone())];
    pts.extend(roots.into_iter().map(|a| if a.is_exact() { Pnt::R(a.lo) } else { Pnt::A(a) }));
    pts.push(Pnt::R(smax.clone()));
    // elements: point, gap, point, ..., point
    let mut elems: Vec<(Pnt, bool)> = vec![]; // (where, is_point)
    for i in 0..pts.len() {
        elems.push((pts[i].clone(), true));
        if i + 1 < pts.len() {
            let a = match &pts[i] { Pnt::R(x) => x.clone(), Pnt::A(a) => a.hi.clone() };
            let b = match &pts[i + 1] { Pnt::R(x) => x.clone(), Pnt::A(a) => a.lo.clone() };
            elems.push((Pnt::R((a + b) / qi(2)), false));
        }
    }
    let mut st: Vec<St> = vec![];
    for (p, _) in elems.iter_mut() { st.push(status(q, &g, p)); }
    let mut i = 0;
    while i < elems.len() {
        if st[i] == St::Pole && elems[i].1 { out.poles.push((q.e, elems[i].0.clone())); }
        if st[i] != St::Yes { i += 1; continue }
        let start = i;
        while i + 1 < elems.len() && st[i + 1] == St::Yes { i += 1; }
        let end = i;
        if !elems[start].1 || !elems[end].1 { out.anomalies.push(format!("quad {:?}: run bounded by a gap (pole adjacent) at s ~ {:.9}", q.e, elems[start].0.fl())); }
        let sample = match &elems[(start + end) / 2 + if start == end { 0 } else { 0 }].0 { Pnt::R(x) => x.clone(), Pnt::A(_) => match &elems[start + 1.min(end - start)].0 { Pnt::R(x) => x.clone(), Pnt::A(a) => a.hi.clone() } };
        let mut sp = elems[start].0.clone();
        let mut ep = elems[end].0.clone();
        let w = Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 15));
        if let Pnt::A(a) = &mut sp { a.width_below(&w); }
        if let Pnt::A(a) = &mut ep { a.width_below(&w); }
        let ws = active(q, &g, &mut sp);
        let we = active(q, &g, &mut ep);
        out.runs.push(Run { e: q.e, start: sp, end: ep, why_start: ws, why_end: we, sample });
        i += 1;
    }
}
fn sweep(es: &[Edge], r2: &Q, smax: &Q, threads: usize) -> SweepOut {
    let n = es.len();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let parts: Vec<SweepOut> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(|| {
            let mut out = SweepOut { runs: vec![], poles: vec![], anomalies: vec![], degenerate: vec![] };
            loop {
                let e0 = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if e0 >= n { break }
                for e1 in 0..n { for e2 in 0..n { for e3 in 0..n {
                    let q = make_quad(es, [e0, e1, e2, e3]);
                    if q.d.is_empty() { out.degenerate.push(q.e); continue }
                    sweep_quad(&q, r2, smax, &mut out);
                } } }
            }
            out
        })).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut out = SweepOut { runs: vec![], poles: vec![], anomalies: vec![], degenerate: vec![] };
    for p in parts { out.runs.extend(p.runs); out.poles.extend(p.poles); out.anomalies.extend(p.anomalies); out.degenerate.extend(p.degenerate); }
    out.degenerate.sort();
    out
}

// ------------------------------------------------------------------ io
fn load_family(path: &str, m: &Q) -> Result<Vec<Pt>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let mut v = vec![];
    for line in text.lines() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') { continue }
        let w: Vec<Q> = l.split_whitespace().map(parse_q).collect::<Result<_, _>>()?;
        if w.len() != 4 { return Err(format!("bad line {l}")) }
        v.push((m * &w[0] + &w[2], m * &w[1] + &w[3]));
    }
    Ok(v)
}
fn pts(v: &[Pt]) -> String { v.iter().map(|p| format!("({}, {})", p.0, p.1)).collect::<Vec<_>>().join(" ") }
fn ptf(v: &[Pt]) -> String { v.iter().map(|p| format!("({:.6}, {:.6})", f(&p.0), f(&p.1))).collect::<Vec<_>>().join(" ") }
fn rho_bounds(v: &[Pt]) -> Result<(Q, Q), String> {
    let eps = Q::new(1.into(), 100000.into());
    let lo2 = enclose_rho(v, &eps, 40_000_000)?;
    Ok((sqrt_down(&lo2), sqrt_up(&lo2) * (Q::one() + &eps)))
}

// ------------------------------------------------------------------ validation
fn check(ok: bool, msg: &str, fails: &mut usize) { println!("  [{}] {msg}", if ok { "ok" } else { "FAIL" }); if !ok { *fails += 1; } }
fn validate() -> Result<(), String> {
    println!("== VALIDATION");
    let mut fails = 0;
    let threads = 4;
    // (1) k = 1 reproduces exact::inscribed_squares on the 3-4-5 triangle and on P(100)
    let tri: Vec<Pt> = vec![(qi(0), qi(0)), (qi(3), qi(0)), (qi(0), qi(4))];
    let p100 = load_family("data/rooms13.txt", &qi(100))?;
    for (name, v) in [("3-4-5 triangle", &tri), ("P(100)", &p100)] {
        let es = edges(v);
        let ours = enumerate(&es, &Q::one(), threads);
        let sq = inscribed_squares(v);
        let mut a: Vec<Vec<Pt>> = ours.rects.iter().map(|r| { let mut k = r.c.to_vec(); k.sort(); k }).collect();
        let mut b: Vec<Vec<Pt>> = sq.squares.iter().map(|s| { let mut k = s.corners.to_vec(); k.sort(); k }).collect();
        a.sort(); b.sort();
        let sides: Vec<String> = ours.rects.iter().map(|r| format!("{} (side {:.6})", r.short2, f(&r.short2).sqrt())).collect();
        check(a == b && ours.families.is_empty() && ours.undecided.is_empty() && ours.rects.iter().all(|r| verify(&es, r)),
            &format!("k = 1 on {name}: {} squares, side^2 = [{}], identical to exact::inscribed_squares ({} squares; its 'families' list: {:?})", a.len(), sides.join(", "), b.len(), sq.families), &mut fails);
    }
    // expected 3-4-5 squares by hand: 144/49 and 3600/1369
    {
        let es = edges(&tri);
        let o = enumerate(&es, &Q::one(), threads);
        let mut s2: Vec<Q> = o.rects.iter().map(|r| r.short2.clone()).collect(); s2.sort();
        check(s2 == vec![Q::new(3600.into(), 1369.into()), Q::new(144.into(), 49.into())], "3-4-5 triangle squares have side^2 144/49 and 3600/1369 (hand)", &mut fails);
        // (2) k = 2 on the 3-4-5 triangle: by hand four rectangles, (short, long) =
        //   corner at the right angle: (6/5, 12/5) and (12/11, 24/11); on the hypotenuse: (60/49, 120/49) and (30/31, 60/31)
        let o2 = enumerate(&es, &qi(2), threads);
        let mut got: Vec<(Q, Q)> = o2.rects.iter().map(|r| (r.short2.clone(), r.long2.clone())).collect(); got.sort();
        let mut want: Vec<(Q, Q)> = [(6, 5), (12, 11), (60, 49), (30, 31)].iter().map(|&(a, b)| { let s = Q::new(a.into(), b.into()); (&s * &s, qi(4) * &s * &s) }).collect(); want.sort();
        check(got == want && o2.families.is_empty() && o2.rects.iter().all(|r| verify(&es, r)), &format!("k = 2 on the 3-4-5 triangle: {} rectangles, short sides {:?} = hand values 6/5, 12/11, 60/49, 30/31", got.len(), got.iter().map(|x| f(&x.0).sqrt()).collect::<Vec<_>>()), &mut fails);
        // sweep on the triangle with R = 0: the aspects with a rectangle are all of [1, 3]
        let sw = sweep(&es, &Q::zero(), &qi(3), threads);
        for r in &sw.runs { if std::env::var("RECTX_DEBUG_RUNS").is_ok() { println!("{:?} {:?} {:?}", r.e, r.start, r.end); } }
        let ok = sw.runs.iter().any(|r| matches!(&r.start, Pnt::R(x) if x.is_one()) && matches!(&r.end, Pnt::R(x) if *x == qi(3)));
        check(ok && sw.anomalies.is_empty(), "sweep on the 3-4-5 triangle (R = 0): some quadruple is valid on all of [1, 3]", &mut fails);
        // sweep with R = long side of the largest k = 2 rectangle (120/49): the largest aspect-2 rectangle sits exactly on the threshold
        let r2 = Q::new(14400.into(), 2401.into());
        let sw = sweep(&es, &r2, &qi(3), threads);
        let mut at2 = sw.runs.iter().filter(|r| { let (mut a, mut b) = (r.start.alg(), r.end.alg()); cmp_alg(&mut a, &mut Alg::exact(qi(2))) != Ordering::Greater && cmp_alg(&mut b, &mut Alg::exact(qi(2))) != Ordering::Less }).count();
        check(at2 > 0, "sweep with R = 120/49: aspect 2 is covered (the hypotenuse rectangle has long side exactly R)", &mut fails);
        let r2b = &r2 * Q::new(1000001.into(), 1000000.into());
        let sw = sweep(&es, &r2b, &qi(3), threads);
        at2 = sw.runs.iter().filter(|r| { let (mut a, mut b) = (r.start.alg(), r.end.alg()); cmp_alg(&mut a, &mut Alg::exact(qi(2))) != Ordering::Greater && cmp_alg(&mut b, &mut Alg::exact(qi(2))) != Ordering::Less }).count();
        check(at2 == 0, "NEGATIVE: sweep with R^2 = (120/49)^2 (1 + 10^-6): aspect 2 is NOT covered", &mut fails);
    }
    // (3) the unit square with k = 2: sliding families and two tilted rectangles
    {
        let sqv: Vec<Pt> = vec![(qi(0), qi(0)), (qi(1), qi(0)), (qi(1), qi(1)), (qi(0), qi(1))];
        let es = edges(&sqv);
        let o = enumerate(&es, &qi(2), threads);
        let half2 = Q::new(1.into(), 4.into());
        let fam_ok = !o.families.is_empty() && o.families.iter().all(|fm| fm.ends.iter().all(|r| r.short2 == half2 && r.long2.is_one() && verify(&es, r)));
        // by hand: 2 sliding families 1 x 1/2 (horizontal, vertical), their 4 end rectangles, and the two
        // 45-degree rectangles (2/3,0),(1,1/3),(1/3,1),(0,2/3) and its mirror: short^2 = 2/9, long^2 = 8/9
        let ends = o.rects.iter().filter(|r| r.short2 == half2 && r.long2.is_one()).count();
        let tilted = o.rects.iter().filter(|r| r.short2 == Q::new(2.into(), 9.into()) && r.long2 == Q::new(8.into(), 9.into())).count();
        let iso_ok = o.rects.iter().all(|r| verify(&es, r)) && ends == 4 && tilted == 2 && o.rects.len() == 6;
        check(fam_ok && o.families.len() == 2 && iso_ok && o.undecided.is_empty(), &format!("unit square, k = 2: {} sliding families 1 x 1/2, {} isolated rectangles = 4 family ends + 2 tilted 45-degree rectangles with sides^2 2/9, 8/9 (hand)", o.families.len(), o.rects.len()), &mut fails);
    }
    // (4) NEGATIVE: the verifier rejects a perturbed rectangle
    {
        let es = edges(&tri);
        let o = enumerate(&es, &qi(2), threads);
        let mut r = o.rects[0].clone();
        r.c[2].0 += Q::new(1.into(), 1000.into());
        check(!verify(&es, &r), "NEGATIVE: a rectangle with one corner moved by 1/1000 is rejected by the exact verifier", &mut fails);
        let mut r = o.rects[0].clone();
        r.s = qi(3);
        check(!verify(&es, &r), "NEGATIVE: the same rectangle is rejected as an aspect-3 rectangle", &mut fails);
    }
    if fails > 0 { return Err(format!("VALIDATION FAILED ({fails})")) }
    println!("VALIDATION PASSED\n");
    Ok(())
}

// ------------------------------------------------------------------ commands
fn print_rect(r: &Rect, rlo: &Q, rhi: &Q) {
    let big = if r.long2 >= rhi * rhi { "LARGE (long >= rho)" } else if r.long2 < rlo * rlo { "small (long < rho)" } else { "UNDECIDED vs rho" };
    println!("    edges {:?}  long {:.6}  short {:.6}  {big}\n      corners {}", r.e, f(&r.long2).sqrt(), f(&r.short2).sqrt(), ptf(&r.c));
}
fn cmd_enum(path: &str, m: &Q, ks: &[Q]) -> Result<(), String> {
    let v = load_family(path, m)?;
    if !is_simple(&v) { return Err("not simple".into()) }
    let es = edges(&v);
    let (rlo, rhi) = rho_bounds(&v)?;
    println!("== {path} m = {m}: {} vertices, simple; rho in [{:.9}, {:.9}] (proved)", v.len(), f(&rlo), f(&rhi));
    println!("polygon: {}", pts(&v));
    for k in ks {
        let o = enumerate(&es, k, 4);
        let allv = o.rects.iter().all(|r| verify(&es, r)) && o.families.iter().all(|fm| fm.ends.iter().all(|r| verify(&es, r)));
        let nl = o.rects.iter().filter(|r| r.long2 >= &rhi * &rhi).count();
        println!("-- aspect k = {k} ({:.6}): {} isolated rectangles (distinct corner sets; {} LARGE), {} one-parameter families, {} undecided quadruples; every listed rectangle re-verified exactly: {}",
            f(k), o.rects.len(), nl, o.families.len(), o.undecided.len(), if allv { "yes" } else { "NO" });
        if let Some(r) = o.rects.first() { println!("  largest isolated: long side^2 = {} (long {:.6}, short {:.6})", r.long2, f(&r.long2).sqrt(), f(&r.short2).sqrt()); }
        for r in &o.rects { print_rect(r, &rlo, &rhi); }
        for fm in &o.families { println!("  FAMILY on edges {:?}: ends long {:.6}/{:.6}, short {:.6}/{:.6}", fm.e, f(&fm.ends[0].long2).sqrt(), f(&fm.ends[1].long2).sqrt(), f(&fm.ends[0].short2).sqrt(), f(&fm.ends[1].short2).sqrt()); }
        for u in &o.undecided { println!("  UNDECIDED quadruple {:?}", u); }
        println!("ROWK\t{m}\t{k}\t{}\t{nl}\t{}\t{}\t{}", o.rects.len(), o.families.len(), o.undecided.len(), o.rects.first().map_or("-".into(), |r| format!("{:.6}", f(&r.long2).sqrt())));
    }
    Ok(())
}
fn cmd_point(path: &str, m: &Q, s: &Q) -> Result<(), String> {
    let v = load_family(path, m)?;
    let es = edges(&v);
    let o = enumerate(&es, s, 4);
    for r in &o.rects {
        println!("RECT s = {s}: edges {:?}, verified {}\n  corners (exact) {}\n  short^2 = {}\n  long^2 = {}\n  short ~ {:.9}, long ~ {:.9}", r.e, verify(&es, r), pts(&r.c), r.short2, r.long2, f(&r.short2).sqrt(), f(&r.long2).sqrt());
    }
    Ok(())
}
fn cmd_sweep(path: &str, m: &Q, smax: &Q, factors: &[Q]) -> Result<(), String> {
    let v = load_family(path, m)?;
    if !is_simple(&v) { return Err("not simple".into()) }
    let es = edges(&v);
    let (rlo, rhi) = rho_bounds(&v)?;
    println!("== SWEEP {path} m = {m}: {} vertices; rho in [{:.9}, {:.9}] (proved); aspects s in [1, {smax}]", v.len(), f(&rlo), f(&rhi));
    let sq = inscribed_squares(&v);
    println!("squares (exact::inscribed_squares): {}, largest side {:.6}, families {}", sq.squares.len(), sq.squares.first().map_or(0.0, |s| f(&s.side2).sqrt()), sq.families.len());
    let mut thr: Vec<(String, Q)> = vec![];
    for fc in factors { thr.push((format!("R = {fc} rho_hi"), fc * &rhi)); thr.push((format!("R = {fc} rho_lo"), fc * &rlo)); }
    for (label, r) in thr.iter() {
        let label = label.as_str();
        let r2 = r * r;
        let mut sw = sweep(&es, &r2, smax, 4);
        println!("-- threshold {label} = {:.9}: {} runs (quadruple x maximal interval of s with a valid rectangle of long side >= R), {} poles inside runs' neighbourhood candidates, {} anomalies, {} quadruples with D == 0 identically",
            f(r), sw.runs.len(), sw.poles.len(), sw.anomalies.len(), sw.degenerate.len());
        for a in &sw.anomalies { println!("  ANOMALY {a}"); }
        // k0 = least start
        let mut idx: Vec<usize> = (0..sw.runs.len()).collect();
        let mut starts: Vec<Alg> = sw.runs.iter().map(|r| r.start.alg()).collect();
        // sort by start (exact comparison)
        let mut order = idx.clone();
        order.sort_by(|&a, &b| { let (mut x, mut y) = (starts[a].clone(), starts[b].clone()); cmp_alg(&mut x, &mut y) });
        idx = order;
        if idx.is_empty() { println!("  no large rectangle with aspect in [1, {smax}]"); continue }
        let i0 = idx[0];
        let r0 = &sw.runs[i0];
        let mut k0 = starts[i0].clone();
        k0.width_below(&Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 30)));
        println!("  k0 = least aspect with a large rectangle = {} ~ {:.15}  (exact; enclosure ({}, {}))", k0.closed(), k0.fl(), f(&k0.lo), f(&k0.hi));
        println!("  attained on edges {:?}; active at k0: {}; that run ends at s ~ {:.9} ({})", r0.e, r0.why_start, r0.end.fl(), r0.why_end);
        // all runs starting below 1.1
        println!("  runs starting below s = 1.1 (edges, start, end, active constraint at the start):");
        for &i in &idx { let r = &sw.runs[i]; if r.start.fl() > 1.1 { break } println!("    {:?}  [{:.9}, {:.9}]  start: {}  end: {}", r.e, r.start.fl(), r.end.fl(), r.why_start, r.why_end); }
        // union coverage of [k0, smax]
        let mut cover: Option<Alg> = None; // right end of the covered prefix starting at k0
        let mut gaps = vec![];
        for &i in &idx {
            let r = &sw.runs[i];
            let (mut a, mut b) = (r.start.alg(), r.end.alg());
            match &mut cover {
                None => cover = Some(b),
                Some(c) => {
                    if cmp_alg(&mut a, c) == Ordering::Greater { gaps.push((c.fl(), a.fl())); cover = Some(b); }
                    else if cmp_alg(&mut b, c) == Ordering::Greater { cover = Some(b); }
                }
            }
        }
        let c = cover.unwrap();
        println!("  union of the runs from k0: gaps {:?}; covered up to s ~ {:.9} (smax = {smax})", gaps, c.fl());
        // poles: report those at s < 1.1 for quadruples that are not trivially empty
        // Poles below k0.  At a pole s0 of a quadruple Q the solutions form an affine set; if it held a
        // valid rectangle of long side >= R, the |v|^2-largest point of its compact valid part has a
        // corner at a polygon vertex, so it is also a solution of a quadruple Q' with that corner moved
        // to the adjacent edge.  If every such Q' is NON-singular at s0, that rectangle is seen by the
        // sweep of Q' at s0, so s0 >= k0.  We check that no neighbour swap is singular at s0.
        let mut np = 0; let mut unresolved = 0;
        for (e, p) in sw.poles.iter() {
            let mut a = p.alg();
            let mut kk = k0.clone();
            if cmp_alg(&mut a, &mut kk) != Ordering::Less { continue }
            np += 1;
            for j in 0..4 { for dlt in [1, es.len() - 1] {
                let mut e2 = *e; e2[j] = (e2[j] + dlt) % es.len();
                let q2 = make_quad(&es, e2);
                let mut a2 = p.alg();
                if q2.d.is_empty() || sign_at(&mut a2, &q2.d) == 0 {
                    // a singular neighbour: decide this pole by exact enumeration if s0 is rational
                    unresolved += 1;
                    println!("  POLE s0 ~ {:.12} of {:?}: neighbour {:?} is also singular there", p.fl(), e, e2);
                }
            } }
        }
        println!("  poles (D(s0) = 0, D not identically 0) at s0 < k0: {np}; of these with a singular neighbour swap: {unresolved}{}", if unresolved == 0 { " -> k0 is the exact infimum (PROVED)" } else { " -> UNDECIDED whether k0 is the infimum" });
        // degenerate quadruples: check that every neighbour swap is non-degenerate
        let mut bad = 0;
        for e in &sw.degenerate {
            for j in 0..4 { for dlt in [1, es.len() - 1] {
                let mut e2 = *e; e2[j] = (e2[j] + dlt) % es.len();
                if make_quad(&es, e2).d.is_empty() { bad += 1; }
            } }
        }
        println!("  quadruples with D == 0 identically: {}; neighbour swaps (one corner moved to an adjacent edge) that are again identically degenerate: {bad}", sw.degenerate.len());
        let kinds: std::collections::BTreeSet<String> = sw.degenerate.iter().map(|e| { let mut u = e.to_vec(); u.sort(); u.dedup(); format!("{}", u.len()) }).collect();
        println!("  distinct edges used by the degenerate quadruples: {:?}", kinds);
        // a rational rectangle just above k0 on the attaining quadruple
        let q = make_quad(&es, r0.e);
        let mut sr = k0.hi.clone();
        // round up to a short decimal inside the run
        for digits in 4..40u32 {
            let sc = num_traits::pow(num_bigint::BigInt::from(10), digits as usize);
            let cand = Q::new(((&k0.hi * Q::from_integer(sc.clone())).ceil()).to_integer(), sc);
            let mut p = Pnt::R(cand.clone());
            let s2 = plin(Q::zero(), Q::one());
            let g = psub(&pmul(&pmul(&s2, &s2), &q.v2), &pscale(&pmul(&q.d, &q.d), &r2));
            if status(&q, &g, &mut p) == St::Yes { sr = cand; break }
        }
        let dv = peval(&q.d, &sr);
        let x: [Q; 4] = std::array::from_fn(|i| peval(&q.num[i], &sr) / &dv);
        let rect = rect_from(r0.e, &x, &sr);
        println!("  RATIONAL RECTANGLE at s = {sr} (just above k0) on edges {:?}: verified exactly: {}\n    corners {}\n    short^2 = {}\n    long^2 = {}\n    short ~ {:.9}, long ~ {:.9}, long/rho_hi ~ {:.6}",
            r0.e, verify(&es, &rect), pts(&rect.c), rect.short2, rect.long2, f(&rect.short2).sqrt(), f(&rect.long2).sqrt(), f(&rect.long2).sqrt() / f(&rhi));
        // the rectangle AT k0, as a certified enclosure of its corners
        let mut a = k0.clone();
        a.width_below(&Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 40)));
        let (dl, dh) = ienc(&q.d, &a.lo, &a.hi);
        if sg(&dl) == sg(&dh) && sg(&dl) != 0 {
            let enc = |p: &P| { let (nl, nh) = ienc(p, &a.lo, &a.hi); let c = [&nl / &dl, &nl / &dh, &nh / &dl, &nh / &dh]; (c.iter().min().unwrap().clone(), c.iter().max().unwrap().clone()) };
            let cs: Vec<String> = (0..4).map(|j| { let (x0, x1) = enc(&q.cx[j]); let (y0, y1) = enc(&q.cy[j]); format!("([{:.9}, {:.9}], [{:.9}, {:.9}])", f(&x0), f(&x1), f(&y0), f(&y1)) }).collect();
            let s2 = padd(&pmul(&q.num[2], &q.num[2]), &pmul(&q.num[3], &q.num[3]));
            let (vl, vh) = enc(&s2);
            let (dl2, dh2) = ienc(&pmul(&q.d, &q.d), &a.lo, &a.hi);
            let _ = (vl, vh);
            let (nl, nh) = ienc(&s2, &a.lo, &a.hi);
            let sh_lo = &nl / &dh2; let sh_hi = &nh / &dl2;
            println!("  RECTANGLE AT k0 (certified enclosure): corners {}\n    short side in [{:.9}, {:.9}], long side = k0 * short in [{:.9}, {:.9}]", cs.join(" "), f(&sh_lo).sqrt(), f(&sh_hi).sqrt(), f(&sh_lo).sqrt() * a.fl(), f(&sh_hi).sqrt() * a.fl());
        }
        println!("ROWS\t{m}\t{label}\t{:.15}\t{:?}\t{}", k0.fl(), r0.e, r0.why_start);
    }
    Ok(())
}
/// Largest AREA and largest SHORT side over a rational grid of s (each rectangle exact; maximality
/// over all s is only a floating-point observation).
fn cmd_scan(path: &str, m: &Q, s0: &Q, s1: &Q, steps: i64) -> Result<(), String> {
    let v = load_family(path, m)?;
    let es = edges(&v);
    let mut best_area: Option<Rect> = None;
    let mut best_short: Option<Rect> = None;
    for i in 0..=steps {
        let s = s0 + (s1 - s0) * Q::new(i.into(), steps.into());
        let o = enumerate(&es, &s, 4);
        for r in o.rects.iter().chain(o.families.iter().flat_map(|fm| fm.ends.iter())) {
            let area2 = &r.short2 * &r.long2;
            if best_area.as_ref().map_or(true, |b| area2 > &b.short2 * &b.long2) { best_area = Some(r.clone()); }
            if best_short.as_ref().map_or(true, |b| r.short2 > b.short2) { best_short = Some(r.clone()); }
        }
    }
    for (lab, r) in [("largest area", best_area), ("largest short side", best_short)] {
        let r = r.unwrap();
        println!("SCAN {lab} over s = {s0} .. {s1} ({steps} steps): s = {}, edges {:?}, verified {}\n  corners {}\n  short^2 = {}\n  long^2 = {}\n  short ~ {:.6}, long ~ {:.6}, area ~ {:.3}",
            r.s, r.e, verify(&es, &r), pts(&r.c), r.short2, r.long2, f(&r.short2).sqrt(), f(&r.long2).sqrt(), (f(&r.short2) * f(&r.long2)).sqrt());
    }
    Ok(())
}
/// One quadruple: D(s), |V(s)|^2, the real roots of D in (1/2, 2) (exact), and the long side at a few s.
fn cmd_quad(path: &str, m: &Q, e: [usize; 4]) -> Result<(), String> {
    let v = load_family(path, m)?;
    let es = edges(&v);
    let q = make_quad(&es, e);
    println!("QUAD {:?} of {path} m = {m}\n  D(s) = {}\n  |V(s)|^2 = {}", e, pstr(&q.d), pstr(&q.v2));
    for mut r in isolate(&q.d, &Q::new(1.into(), 2.into()), &qi(2)) {
        r.width_below(&Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 20)));
        println!("  root of D: s_inf = {} ~ {:.15} (enclosure ({}, {}))", r.closed(), r.fl(), f(&r.lo), f(&r.hi));
    }
    for sv in ["1", "1.0001", "1.0002", "1.0003", "1.00034", "1.000341"] {
        let sq = parse_q(sv)?;
        let dv = peval(&q.d, &sq);
        if dv.is_zero() { continue }
        let x: [Q; 4] = std::array::from_fn(|i| peval(&q.num[i], &sq) / &dv);
        let r = rect_from(e, &x, &sq);
        let ok = (0..4).all(|j| { let t = tpar(&es, e[j], &r.c[j]); !t.is_negative() && t <= Q::one() });
        println!("  s = {sv}: long side^2 = {} (~ {:.6}); corners on their closed edges: {}", r.long2, f(&r.long2).sqrt(), ok);
    }
    Ok(())
}
fn run() -> Result<(), String> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    validate()?;
    match a.first().map(String::as_str) {
        Some("validate") | None => Ok(()),
        Some("enum") if a.len() >= 4 => { let m = parse_q(&a[2])?; let ks: Vec<Q> = a[3..].iter().map(|s| parse_q(s)).collect::<Result<_, _>>()?; cmd_enum(&a[1], &m, &ks) }
        Some("sweep") if a.len() >= 4 => { let fs: Vec<Q> = if a.len() > 4 { a[4..].iter().map(|s| parse_q(s)).collect::<Result<_, _>>()? } else { vec![Q::one()] }; cmd_sweep(&a[1], &parse_q(&a[2])?, &parse_q(&a[3])?, &fs) }
        Some("scan") if a.len() == 6 => cmd_scan(&a[1], &parse_q(&a[2])?, &parse_q(&a[3])?, &parse_q(&a[4])?, a[5].parse().map_err(|_| "steps")?),
        Some("quad") if a.len() == 7 => { let e: Vec<usize> = a[3..7].iter().map(|x| x.parse().unwrap_or(0)).collect(); cmd_quad(&a[1], &parse_q(&a[2])?, [e[0], e[1], e[2], e[3]]) }
        Some("point") if a.len() == 4 => cmd_point(&a[1], &parse_q(&a[2])?, &parse_q(&a[3])?),
        _ => Err("usage: rectx validate | enum FAMILY M K.. | sweep FAMILY M SMAX | point FAMILY M S".into()),
    }
}
fn main() { if let Err(e) = run() { println!("ERROR: {e}"); std::process::exit(1); } }
