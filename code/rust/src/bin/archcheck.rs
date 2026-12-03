// Referee check of Lemma A ("arches") of drafts/connection-levy-area.md.
// Exact arithmetic only: lattice polygons (i64 vertices), rationals over i128. No floats.
// Build and run:  rustc -O referee-connection-levy-area-check.rs -o levy_check && ./levy_check
//
// For an embedded polygonal arc P_i..P_j with chord line L through its end points it checks:
//  (I)  identity:    int P^*lambda - ell = sum of signed areas of the arches closed by their bases
//  (A1) inequality:  |int P^*lambda - ell| <= sum over arches of osc(x) * osc(xi)
//  (A2) inequality:  (int P^*lambda - ell)^2 <= V2(x) * V2(xi), V2 = exact 2-variation (sup of
//       sums of squares over partitions; for a piecewise affine real function the sup is
//       attained on vertices, AI2 Lemma lem:polygonal-var, so a dynamic programme is exact)
// Embeddedness of every test polygon is decided exactly. The program first validates itself on
// cases with known answers, including a NON-embedded path on which (A1) must fail.

use std::cmp::Ordering;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}
impl Q {
    fn new(n: i128, d: i128) -> Q {
        assert!(d != 0);
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Q { n: s * n / g, d: s * d / g }
    }
    fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    fn add(self, o: Q) -> Q {
        Q::new(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    fn sub(self, o: Q) -> Q {
        Q::new(self.n * o.d - o.n * self.d, self.d * o.d)
    }
    fn mul(self, o: Q) -> Q {
        Q::new(self.n * o.n, self.d * o.d)
    }
    fn abs(self) -> Q {
        Q { n: self.n.abs(), d: self.d }
    }
    fn cmp(self, o: Q) -> Ordering {
        (self.n * o.d).cmp(&(o.n * self.d))
    }
}

type P = (i64, i64);

fn cross(o: P, a: P, b: P) -> i128 {
    (a.0 - o.0) as i128 * (b.1 - o.1) as i128 - (a.1 - o.1) as i128 * (b.0 - o.0) as i128
}
fn on_seg(a: P, b: P, c: P) -> bool {
    cross(a, b, c) == 0
        && c.0 >= a.0.min(b.0)
        && c.0 <= a.0.max(b.0)
        && c.1 >= a.1.min(b.1)
        && c.1 <= a.1.max(b.1)
}
fn seg_meet(a: P, b: P, c: P, d: P) -> bool {
    let d1 = cross(a, b, c).signum();
    let d2 = cross(a, b, d).signum();
    let d3 = cross(c, d, a).signum();
    let d4 = cross(c, d, b).signum();
    if d1 * d2 < 0 && d3 * d4 < 0 {
        return true;
    }
    on_seg(a, b, c) || on_seg(a, b, d) || on_seg(c, d, a) || on_seg(c, d, b)
}
/// Exact decision: is the polygonal arc injective with non-degenerate edges?
fn embedded(p: &[P]) -> bool {
    let n = p.len();
    for k in 0..n - 1 {
        if p[k] == p[k + 1] {
            return false;
        }
    }
    for k in 0..n - 1 {
        // adjacent edges may share only the common vertex
        if k + 2 < n {
            let (a, b, c) = (p[k], p[k + 1], p[k + 2]);
            if cross(a, b, c) == 0 {
                let dot = (a.0 - b.0) as i128 * (c.0 - b.0) as i128
                    + (a.1 - b.1) as i128 * (c.1 - b.1) as i128;
                if dot > 0 {
                    return false;
                }
            }
        }
        for m in k + 2..n - 1 {
            if seg_meet(p[k], p[k + 1], p[m], p[m + 1]) {
                return false;
            }
        }
    }
    true
}

/// twice the integral of xi dx along the open polygon q (rational points)
fn two_int(q: &[(Q, Q)], closed: bool) -> Q {
    let mut s = Q::int(0);
    let m = q.len();
    let last = if closed { m } else { m - 1 };
    for k in 0..last {
        let a = q[k];
        let b = q[(k + 1) % m];
        s = s.add(a.1.add(b.1).mul(b.0.sub(a.0)));
    }
    s
}

/// exact 2-variation (sum of squares) of an integer sequence, by dynamic programming
fn v2(u: &[i64]) -> i128 {
    let n = u.len();
    let mut best = vec![0i128; n];
    for b in 1..n {
        let mut m = 0i128;
        for a in 0..b {
            let d = (u[b] - u[a]) as i128;
            m = m.max(best[a] + d * d);
        }
        best[b] = m;
    }
    best[n - 1]
}

struct Res {
    identity: bool,
    a1: bool,
    a2: bool,
    arches: usize,
    tight: bool,
}

/// checks on the sub-arc p[i..=j]; requires p[i] != p[j]
fn check(p: &[P], i: usize, j: usize) -> Res {
    let (a, b) = (p[i], p[j]);
    let fq = |v: P| (Q::int(v.0 as i128), Q::int(v.1 as i128));
    let sub: Vec<(Q, Q)> = p[i..=j].iter().map(|&v| fq(v)).collect();
    let two_ell = Q::int((a.1 + b.1) as i128 * (b.0 - a.0) as i128);
    let two_d = two_int(&sub, false).sub(two_ell); // 2 * (int - ell)

    let side: Vec<i128> = p[i..=j].iter().map(|&v| cross(a, b, v)).collect();
    let mut arches: Vec<Vec<(Q, Q)>> = Vec::new();
    let mut cur: Vec<(Q, Q)> = Vec::new();
    for k in 0..side.len() - 1 {
        let (s0, s1) = (side[k], side[k + 1]);
        let (v0, v1) = (p[i + k], p[i + k + 1]);
        if s0 == 0 && s1 == 0 {
            continue;
        }
        if s0 == 0 {
            cur = vec![fq(v0), fq(v1)];
        } else if s1 == 0 {
            cur.push(fq(v1));
            arches.push(std::mem::take(&mut cur));
        } else if (s0 > 0) == (s1 > 0) {
            cur.push(fq(v1));
        } else {
            let t = Q::new(s0, s0 - s1);
            let x = Q::int(v0.0 as i128).add(t.mul(Q::int((v1.0 - v0.0) as i128)));
            let y = Q::int(v0.1 as i128).add(t.mul(Q::int((v1.1 - v0.1) as i128)));
            cur.push((x, y));
            arches.push(std::mem::take(&mut cur));
            cur = vec![(x, y), fq(v1)];
        }
    }
    assert!(cur.is_empty(), "arc must end on its chord line");

    let mut two_sum_signed = Q::int(0);
    let mut box_sum = Q::int(0);
    for ar in &arches {
        two_sum_signed = two_sum_signed.add(two_int(ar, true));
        let mut xmin = ar[0].0;
        let mut xmax = ar[0].0;
        let mut ymin = ar[0].1;
        let mut ymax = ar[0].1;
        for &(x, y) in ar {
            if x.cmp(xmin) == Ordering::Less { xmin = x; }
            if x.cmp(xmax) == Ordering::Greater { xmax = x; }
            if y.cmp(ymin) == Ordering::Less { ymin = y; }
            if y.cmp(ymax) == Ordering::Greater { ymax = y; }
        }
        box_sum = box_sum.add(xmax.sub(xmin).mul(ymax.sub(ymin)));
    }
    let identity = two_sum_signed == two_d;
    let c = two_d.abs().cmp(Q::int(2).mul(box_sum));
    let a1 = c != Ordering::Greater;
    let xs: Vec<i64> = p[i..=j].iter().map(|v| v.0).collect();
    let ys: Vec<i64> = p[i..=j].iter().map(|v| v.1).collect();
    // (2D)^2 <= 4 V2(x) V2(xi)
    let lhs = two_d.mul(two_d);
    let rhs = Q::int(4 * v2(&xs) * v2(&ys));
    let a2 = lhs.cmp(rhs) != Ordering::Greater;
    Res { identity, a1, a2, arches: arches.len(), tight: c == Ordering::Equal && two_d.n != 0 }
}

struct Tally {
    arcs: u64,
    id_fail: u64,
    a1_fail: u64,
    a2_fail: u64,
    tight: u64,
    max_arches: usize,
}

fn run_all_subarcs(name: &str, p: &[P]) -> Tally {
    let mut t = Tally { arcs: 0, id_fail: 0, a1_fail: 0, a2_fail: 0, tight: 0, max_arches: 0 };
    if !embedded(p) {
        println!("{name}: NOT EMBEDDED (exact test) - skipped, UNDECIDED");
        return t;
    }
    for i in 0..p.len() {
        for j in i + 1..p.len() {
            let r = check(p, i, j);
            t.arcs += 1;
            if !r.identity { t.id_fail += 1; }
            if !r.a1 { t.a1_fail += 1; }
            if !r.a2 { t.a2_fail += 1; }
            if r.tight { t.tight += 1; }
            t.max_arches = t.max_arches.max(r.arches);
        }
    }
    t
}

fn report(name: &str, t: &Tally) {
    println!(
        "{name}: sub-arcs {}  identity failures {}  (A1) failures {}  (A2) failures {}  (A1) equalities {}  max arches {}",
        t.arcs, t.id_fail, t.a1_fail, t.a2_fail, t.tight, t.max_arches
    );
}

/// inward square spiral with `turns` turns and pitch `g` (lattice, embedded)
fn spiral(turns: i64, g: i64) -> Vec<P> {
    let mut p = Vec::new();
    let r0 = turns * g + g;
    for k in 0..turns {
        let r = r0 - k * g;
        p.push((-r, -r));
        p.push((r, -r));
        p.push((r, r));
        p.push((-r, r));
        p.push((-r, -r + g)); // comes down to just above the start, next ring starts inside
    }
    p.push((0, 0));
    p
}
/// spiral in and out again between its own turns, plus a sheared copy
fn double_spiral(turns: i64) -> Vec<P> {
    let mut p = spiral(turns, 4);
    p.pop();
    let last = *p.last().unwrap();
    let mut back: Vec<P> = p.iter().rev().skip(1).map(|&(x, y)| {
        // inner parallel copy at distance 2 (the rings have pitch 4)
        let sx = if x < 0 { x + 2 } else { x - 2 };
        let sy = if y < 0 { y + 2 } else { y - 2 };
        (sx, sy)
    }).collect();
    p.push((last.0 + 2, last.1));
    p.append(&mut back);
    p
}
fn comb(teeth: i64, h: i64) -> Vec<P> {
    let mut p = vec![(0, 0)];
    for k in 0..teeth {
        let hh = h + (k * 7) % 5;
        p.push((2 * k, hh));
        p.push((2 * k + 1, hh));
        p.push((2 * k + 1, if k % 3 == 0 { -1 } else { 0 }));
        p.push((2 * k + 2, if k % 3 == 0 { -1 } else { 0 }));
    }
    p
}
fn shear(p: &[P], a: i64, b: i64) -> Vec<P> {
    // unimodular map (x,y) -> (x + a y, b x + (1 + a b) y): keeps the lattice and embeddedness
    p.iter().map(|&(x, y)| (x + a * y, b * x + (1 + a * b) * y)).collect()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}
/// random self-avoiding lattice walk with steps of random length 1..=3 (exactly tested afterwards)
fn saw(rng: &mut Rng, len: usize) -> Option<Vec<P>> {
    let mut p: Vec<P> = vec![(0, 0)];
    let dirs = [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, 1), (1, -2), (2, 1)];
    'outer: for _ in 0..len {
        for _try in 0..30 {
            let d = dirs[(rng.next() % 8) as usize];
            let l = (rng.next() % 3) as i64 + 1;
            let sgn = if rng.next() % 2 == 0 { 1 } else { -1 };
            let last = *p.last().unwrap();
            let q = (last.0 + sgn * l * d.0, last.1 + sgn * l * d.1);
            p.push(q);
            if embedded(&p) {
                continue 'outer;
            }
            p.pop();
        }
        return None;
    }
    Some(p)
}

fn main() {
    println!("== validation on known exact answers ==");
    // 1. U-shape: int xi dx = 1, chord term 0, one arch with box 1 x 1: equality in (A1).
    let u = vec![(0, 0), (0, 1), (1, 1), (1, 0)];
    let r = check(&u, 0, 3);
    println!("U-shape: embedded {}  identity {}  (A1) {} with equality {}  arches {}   [expected: true true true true 1]",
        embedded(&u), r.identity, r.a1, r.tight, r.arches);
    // 2. Staircase touching its chord y = x at (2,2): two arches, both below the chord.
    let st = vec![(0, 0), (2, 0), (2, 2), (4, 2), (4, 4)];
    let r = check(&st, 0, 4);
    println!("staircase: embedded {}  identity {}  (A1) {}  arches {}   [expected: true true true 2]",
        embedded(&st), r.identity, r.a1, r.arches);
    // 3. NON-embedded: k loops around a unit square inside one arch. int = k + 2, box = 2.
    //    (A1) must FAIL for k >= 1, and the exact embeddedness test must say false.
    for k in 0..4 {
        let mut p = vec![(0, 0), (0, 1)];
        for _ in 0..k {
            p.extend_from_slice(&[(0, 2), (1, 2), (1, 1), (0, 1)]);
        }
        p.extend_from_slice(&[(0, 2), (1, 2), (1, 1), (1, 0)]);
        let r = check(&p, 0, p.len() - 1);
        println!("loops k={k}: embedded {}  identity {}  (A1) {}   [expected: embedded {}  identity true  (A1) {}]",
            embedded(&p), r.identity, r.a1, k == 0, k == 0);
    }
    // 4. v2: sequence 0,3,1,4 : best partition all points: 9+4+9 = 22 ; 0,1,2,3: one step 9.
    println!("v2(0,3,1,4) = {} [expected 22]   v2(0,1,2,3) = {} [expected 9]", v2(&[0, 3, 1, 4]), v2(&[0, 1, 2, 3]));

    println!("== embedded test polygons, every sub-arc between two vertices ==");
    let mut total = Tally { arcs: 0, id_fail: 0, a1_fail: 0, a2_fail: 0, tight: 0, max_arches: 0 };
    let mut add = |name: &str, p: Vec<P>, quiet: bool| {
        let t = run_all_subarcs(name, &p);
        if !quiet { report(name, &t); }
        total.arcs += t.arcs;
        total.id_fail += t.id_fail;
        total.a1_fail += t.a1_fail;
        total.a2_fail += t.a2_fail;
        total.tight += t.tight;
        total.max_arches = total.max_arches.max(t.max_arches);
    };
    for turns in [1, 2, 5, 12, 30] {
        add(&format!("square spiral, {turns} turns"), spiral(turns, 1), false);
        add(&format!("square spiral, {turns} turns, sheared (3,2)"), shear(&spiral(turns, 1), 3, 2), false);
    }
    for turns in [2, 6, 15] {
        add(&format!("double spiral (in and out), {turns} turns"), double_spiral(turns), false);
        add(&format!("double spiral, {turns} turns, sheared (1,-2)"), shear(&double_spiral(turns), 1, -2), false);
    }
    for teeth in [3, 10, 40] {
        add(&format!("comb, {teeth} teeth"), comb(teeth, 3), false);
        add(&format!("comb, {teeth} teeth, sheared (2,1)"), shear(&comb(teeth, 3), 2, 1), false);
    }
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let mut made = 0;
    let mut tries = 0;
    while made < 3000 && tries < 100000 {
        tries += 1;
        let len = 5 + (rng.next() % 40) as usize;
        if let Some(p) = saw(&mut rng, len) {
            made += 1;
            add("random walk", p, true);
        }
    }
    println!("random self-avoiding walks (8 step directions, lengths 5..44 edges): {made} polygons, included in the total");
    report("TOTAL", &total);
    if total.id_fail == 0 && total.a1_fail == 0 && total.a2_fail == 0 {
        println!("RESULT: no counterexample to Lemma A (identity, (A1), (A2)) in this exact search.");
    } else {
        println!("RESULT: COUNTEREXAMPLE FOUND.");
    }
}
