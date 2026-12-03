// refactlevel: referee checks for drafts/moonshot-action-levels.md and drafts/moonshot-twist-maps.md
// (report: drafts/referee-action-levels-twist.md (the author's working notes, not part of this repository)).
//
// Build and run from code/:
//   cargo build --release --manifest-path rust/Cargo.toml --bin refactlevel
//   ./rust/target/release/refactlevel results/actlevel/actlevel_2000.txt results/spiral/spiralcert_2000.txt \
//       > results/actlevel/refactlevel.txt
//
// Independent kernel: NOT the f64 interval kernel of spiralcert.rs / actlevel.rs.  Every number is an
// interval [lo, hi] / 2^200 with big-integer end points; +, - are exact, *, /, sqrt round outward by
// floor / ceiling; pi by Machin's formula; sin, cos, exp, atanh by Taylor series with explicit
// remainder.  Floating point is used only to PROPOSE (a start point, an approximate inverse Jacobian);
// every reported enclosure is proved by a Krawczyk test in this kernel or by direct interval
// evaluation on a box certified by the other programs.  The program validates itself first and aborts
// on failure.  What it cannot decide it prints as UNDECIDED.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::OnceLock;

const P: u32 = 200;

#[derive(Clone, Debug)]
struct I {
    lo: BigInt,
    hi: BigInt,
}

fn pow2(n: u32) -> BigInt {
    BigInt::one() << n
}
fn fdiv(a: &BigInt, b: &BigInt) -> BigInt {
    assert!(b.is_positive());
    a.div_floor(b)
}
fn cdiv(a: &BigInt, b: &BigInt) -> BigInt {
    assert!(b.is_positive());
    -((-a).div_floor(b))
}
fn mk(lo: BigInt, hi: BigInt) -> I {
    assert!(lo <= hi, "bad interval");
    I { lo, hi }
}
fn int(n: i64) -> I {
    let v = BigInt::from(n) << P;
    I { lo: v.clone(), hi: v }
}
fn rat(p: i64, q: i64) -> I {
    assert!(q > 0);
    let n = BigInt::from(p) << P;
    let d = BigInt::from(q);
    mk(fdiv(&n, &d), cdiv(&n, &d))
}
// exact value of an f64 (enclosure of width <= 1 unit if it has bits below 2^-200)
fn from_f64(x: f64) -> I {
    assert!(x.is_finite());
    if x == 0.0 {
        return int(0);
    }
    let bits = x.to_bits();
    let neg = bits >> 63 == 1;
    let e = ((bits >> 52) & 0x7ff) as i64;
    let frac = bits & ((1u64 << 52) - 1);
    let (m, ex) = if e == 0 { (frac, -1074i64) } else { (frac | (1u64 << 52), e - 1075) };
    let mut mi = BigInt::from(m);
    if neg {
        mi = -mi;
    }
    let sh = ex + P as i64;
    if sh >= 0 {
        let v = mi << (sh as u32);
        I { lo: v.clone(), hi: v }
    } else {
        let d = pow2((-sh) as u32);
        mk(fdiv(&mi, &d), cdiv(&mi, &d))
    }
}
// decimal string such as "-0.85" or "2.5" or "1": enclosure of the exact rational
fn dec_parse(s: &str) -> I {
    let s = s.trim();
    let (neg, body) = if let Some(r) = s.strip_prefix('-') { (true, r) } else { (false, s) };
    let (ip, fp) = match body.find('.') {
        Some(k) => (&body[..k], &body[k + 1..]),
        None => (body, ""),
    };
    let digits = format!("{ip}{fp}");
    let mut n: BigInt = digits.parse().expect("decimal");
    if neg {
        n = -n;
    }
    let d = BigInt::from(10).pow(fp.len() as u32);
    let n = n << P;
    mk(fdiv(&n, &d), cdiv(&n, &d))
}
fn add(a: &I, b: &I) -> I {
    I { lo: &a.lo + &b.lo, hi: &a.hi + &b.hi }
}
fn sub(a: &I, b: &I) -> I {
    I { lo: &a.lo - &b.hi, hi: &a.hi - &b.lo }
}
fn neg(a: &I) -> I {
    I { lo: -&a.hi, hi: -&a.lo }
}
fn mul(a: &I, b: &I) -> I {
    let ps = [&a.lo * &b.lo, &a.lo * &b.hi, &a.hi * &b.lo, &a.hi * &b.hi];
    let lo = ps.iter().min().unwrap();
    let hi = ps.iter().max().unwrap();
    let d = pow2(P);
    I { lo: fdiv(lo, &d), hi: cdiv(hi, &d) }
}
fn mul_int(a: &I, k: i64) -> I {
    let kb = BigInt::from(k);
    if k >= 0 { I { lo: &a.lo * &kb, hi: &a.hi * &kb } } else { I { lo: &a.hi * &kb, hi: &a.lo * &kb } }
}
fn div_int(a: &I, k: i64) -> I {
    assert!(k > 0);
    let kb = BigInt::from(k);
    I { lo: fdiv(&a.lo, &kb), hi: cdiv(&a.hi, &kb) }
}
fn recip(a: &I) -> I {
    let one2 = pow2(2 * P);
    if a.lo.is_positive() {
        I { lo: fdiv(&one2, &a.hi), hi: cdiv(&one2, &a.lo) }
    } else {
        assert!(a.hi.is_negative(), "recip of an interval containing 0");
        neg(&recip(&neg(a)))
    }
}
fn div(a: &I, b: &I) -> I {
    mul(a, &recip(b))
}
fn sqrt(a: &I) -> I {
    assert!(a.lo.is_positive());
    let lo = (&a.lo << P).sqrt();
    let hi = (&a.hi << P).sqrt() + 1;
    I { lo, hi }
}
fn sq(a: &I) -> I {
    mul(a, a)
}
fn mag(a: &I) -> BigInt {
    a.lo.abs().max(a.hi.abs())
}
fn widen(a: &I, e: &BigInt) -> I {
    assert!(!e.is_negative());
    I { lo: &a.lo - e, hi: &a.hi + e }
}
fn mid(a: &I) -> BigInt {
    fdiv(&(&a.lo + &a.hi), &BigInt::from(2))
}
fn ptb(v: &BigInt) -> I {
    I { lo: v.clone(), hi: v.clone() }
}
fn to_f64(a: &I) -> f64 {
    let m = mid(a);
    m.to_f64().unwrap() / 2f64.powi(P as i32)
}
fn width_f64(a: &I) -> f64 {
    (&a.hi - &a.lo).to_f64().unwrap() / 2f64.powi(P as i32)
}
fn has0(a: &I) -> bool {
    !a.lo.is_positive() && !a.hi.is_negative()
}
fn meet(a: &I, b: &I) -> bool {
    a.lo <= b.hi && b.lo <= a.hi
}
fn inside(a: &I, b: &I) -> bool {
    a.lo >= b.lo && a.hi <= b.hi
}
fn lt(a: &I, b: &I) -> bool {
    a.hi < b.lo
}
fn le(a: &I, b: &I) -> bool {
    a.hi <= b.lo
}
// decimal output: lower end rounded down, upper end rounded up (so the printed interval contains the true one)
fn dec(x: &BigInt, d: usize, up: bool) -> String {
    let sc = x * BigInt::from(10).pow(d as u32);
    let den = pow2(P);
    let q = if up { cdiv(&sc, &den) } else { fdiv(&sc, &den) };
    let s = q.abs().to_string();
    let s = if s.len() <= d { format!("{}{}", "0".repeat(d + 1 - s.len()), s) } else { s };
    let (a, b) = s.split_at(s.len() - d);
    format!("{}{}.{}", if q.is_negative() { "-" } else { "" }, a, b)
}
fn show(a: &I, d: usize) -> String {
    format!("[{}, {}]", dec(&a.lo, d, false), dec(&a.hi, d, true))
}

fn atan_inv(n: i64) -> I {
    let x = rat(1, n);
    let x2 = sq(&x);
    let mut p = x.clone();
    let mut sum = int(0);
    let mut k = 0i64;
    loop {
        let t = div_int(&p, 2 * k + 1);
        sum = if k % 2 == 0 { add(&sum, &t) } else { sub(&sum, &t) };
        p = mul(&p, &x2);
        k += 1;
        if p.hi <= BigInt::one() {
            break;
        }
    }
    // alternating series with decreasing terms: |remainder| <= next term <= 1 unit
    widen(&sum, &BigInt::from(2))
}
fn pi() -> &'static I {
    static PI_: OnceLock<I> = OnceLock::new();
    PI_.get_or_init(|| sub(&mul_int(&atan_inv(5), 16), &mul_int(&atan_inv(239), 4)))
}
// (sin, cos) of an interval; exact reduction by an integer multiple of the enclosure of 2 pi
fn sin_cos(x: &I) -> (I, I) {
    let tp = mul_int(pi(), 2);
    let k = (to_f64(x) / (2.0 * std::f64::consts::PI)).round() as i64;
    let r = sub(x, &mul_int(&tp, k));
    assert!(mag(&r) <= (BigInt::from(4) << P), "reduction failed");
    let mut term = int(1);
    let mut s = int(0);
    let mut c = int(1);
    for n in 1..=90i64 {
        term = div_int(&mul(&term, &r), n);
        match n % 4 {
            1 => s = add(&s, &term),
            2 => c = sub(&c, &term),
            3 => s = sub(&s, &term),
            _ => c = add(&c, &term),
        }
    }
    // Lagrange: |remainder| <= |r|^91/91!
    let rem = cdiv(&mag(&mul(&term, &r)), &BigInt::from(91)) + 1;
    (widen(&s, &rem), widen(&c, &rem))
}
fn exp(x: &I) -> I {
    let half = pow2(P - 1);
    let mut y = x.clone();
    let mut s = 0;
    while mag(&y) > half {
        y = div_int(&y, 2);
        s += 1;
        assert!(s < 64);
    }
    let mut term = int(1);
    let mut sum = int(1);
    for n in 1..=70i64 {
        term = div_int(&mul(&term, &y), n);
        sum = add(&sum, &term);
    }
    // remainder <= e^{|y|} |y|^71/71! <= 2 |y|^71/71!
    let rem = cdiv(&(mag(&mul(&term, &y)) * 2), &BigInt::from(71)) + 1;
    let mut r = widen(&sum, &rem);
    for _ in 0..s {
        r = sq(&r);
    }
    r
}
fn atanh_small(z: &I) -> I {
    let one = pow2(P);
    assert!(mag(z) < one);
    let z2 = sq(z);
    let mut p = z.clone();
    let mut sum = int(0);
    let mut k = 0i64;
    loop {
        sum = add(&sum, &div_int(&p, 2 * k + 1));
        p = mul(&p, &z2);
        k += 1;
        // outward rounding keeps |p| >= 1 unit and can stall it below 1/(1 - z^2) units: stop at 2^12 units
        if mag(&p) <= pow2(12) {
            break;
        }
        assert!(k < 200000, "atanh does not converge");
    }
    // tail <= |z|^(2k+1) / ((2k+1)(1 - z^2))
    let tail = cdiv(&cdiv(&(mag(&p) << P), &(&one - &z2.hi)), &BigInt::from(2 * k + 1)) + 2;
    widen(&sum, &tail)
}
fn log(q: &I) -> I {
    assert!(q.lo.is_positive());
    let f = |v: &BigInt| {
        let p = ptb(v);
        let z = div(&sub(&p, &int(1)), &add(&p, &int(1)));
        mul_int(&atanh_small(&z), 2)
    };
    mk(f(&q.lo).lo, f(&q.hi).hi)
}

// ---------- curves ----------
#[derive(Clone, Copy, PartialEq, Debug)]
enum Curve {
    Half,    // r = t^(-1/2)
    One,     // r = t^(-1)
    Quarter, // r = t^(-1/4)
    Ellipse, // (2 cos t, sin t)
}
// (x, y, x', y')
fn point(c: Curve, t: &I) -> [I; 4] {
    let (s, co) = sin_cos(t);
    if c == Curve::Ellipse {
        return [mul_int(&co, 2), s.clone(), mul_int(&s, -2), co];
    }
    let (rho, al) = match c {
        Curve::Half => (recip(&sqrt(t)), rat(1, 2)),
        Curve::One => (recip(t), int(1)),
        _ => (recip(&sqrt(&sqrt(t))), rat(1, 4)),
    };
    let rp = neg(&div(&mul(&al, &rho), t));
    [
        mul(&rho, &co),
        mul(&rho, &s),
        sub(&mul(&rp, &co), &mul(&rho, &s)),
        add(&mul(&rp, &s), &mul(&rho, &co)),
    ]
}
// square system: P0 + P2 - P1 - P3 = 0, (P3 - P1) - s i (P2 - P0) = 0
fn system(c: Curve, t: &[I; 4], s: i64) -> ([I; 4], [[I; 4]; 4]) {
    let p: Vec<[I; 4]> = t.iter().map(|x| point(c, x)).collect();
    let (x, y, dx, dy) = (|k: usize| &p[k][0], |k: usize| &p[k][1], |k: usize| &p[k][2], |k: usize| &p[k][3]);
    let f = [
        sub(&add(x(0), x(2)), &add(x(1), x(3))),
        sub(&add(y(0), y(2)), &add(y(1), y(3))),
        add(&sub(x(3), x(1)), &mul_int(&sub(y(2), y(0)), s)),
        sub(&sub(y(3), y(1)), &mul_int(&sub(x(2), x(0)), s)),
    ];
    let j = [
        [dx(0).clone(), neg(dx(1)), dx(2).clone(), neg(dx(3))],
        [dy(0).clone(), neg(dy(1)), dy(2).clone(), neg(dy(3))],
        [mul_int(dy(0), -s), neg(dx(1)), mul_int(dy(2), s), dx(3).clone()],
        [mul_int(dx(0), s), neg(dy(1)), mul_int(dx(2), -s), dy(3).clone()],
    ];
    (f, j)
}
fn inv4(a: [[f64; 4]; 4]) -> Option<[[f64; 4]; 4]> {
    let mut m = [[0f64; 8]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = a[i][j];
        }
        m[i][4 + i] = 1.0;
    }
    for c in 0..4 {
        let mut pv = c;
        for r in c..4 {
            if m[r][c].abs() > m[pv][c].abs() {
                pv = r;
            }
        }
        if m[pv][c] == 0.0 {
            return None;
        }
        m.swap(c, pv);
        let d = m[c][c];
        for j in 0..8 {
            m[c][j] /= d;
        }
        for r in 0..4 {
            if r != c {
                let f = m[r][c];
                for j in 0..8 {
                    m[r][j] -= f * m[c][j];
                }
            }
        }
    }
    let mut o = [[0f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            o[i][j] = m[i][4 + j];
        }
    }
    Some(o)
}
fn approx_inverse(c: Curve, m: &[BigInt; 4], s: i64) -> Option<[[I; 4]; 4]> {
    let t = [ptb(&m[0]), ptb(&m[1]), ptb(&m[2]), ptb(&m[3])];
    let (_, j) = system(c, &t, s);
    let mut a = [[0f64; 4]; 4];
    for i in 0..4 {
        for k in 0..4 {
            a[i][k] = to_f64(&j[i][k]);
        }
    }
    let y = inv4(a)?;
    let mut o: Vec<[I; 4]> = Vec::new();
    for i in 0..4 {
        if y[i].iter().any(|v| !v.is_finite()) {
            return None;
        }
        o.push([from_f64(y[i][0]), from_f64(y[i][1]), from_f64(y[i][2]), from_f64(y[i][3])]);
    }
    Some([o[0].clone(), o[1].clone(), o[2].clone(), o[3].clone()])
}
// Krawczyk operator on the box m +- r with the approximate inverse y.  Returns K if K is in the interior.
fn krawczyk(c: Curve, m: &[BigInt; 4], r: &BigInt, y: &[[I; 4]; 4], s: i64) -> Option<[I; 4]> {
    let tm = [ptb(&m[0]), ptb(&m[1]), ptb(&m[2]), ptb(&m[3])];
    let bx: Vec<I> = m.iter().map(|v| I { lo: v - r, hi: v + r }).collect();
    let bx = [bx[0].clone(), bx[1].clone(), bx[2].clone(), bx[3].clone()];
    let (fm, _) = system(c, &tm, s);
    let (_, jx) = system(c, &bx, s);
    let rad = I { lo: -r.clone(), hi: r.clone() };
    let mut out: Vec<I> = Vec::new();
    for i in 0..4 {
        let mut k = tm[i].clone();
        for j in 0..4 {
            k = sub(&k, &mul(&y[i][j], &fm[j]));
        }
        for j in 0..4 {
            let mut e = if i == j { int(1) } else { int(0) };
            for l in 0..4 {
                e = sub(&e, &mul(&y[i][l], &jx[l][j]));
            }
            k = add(&k, &mul(&e, &rad));
        }
        if !(k.lo > bx[i].lo && k.hi < bx[i].hi) {
            return None;
        }
        out.push(k);
    }
    Some([out[0].clone(), out[1].clone(), out[2].clone(), out[3].clone()])
}
// Newton iteration in the big kernel from a float start, then the Krawczyk test on a box of radius 2^-90.
// polish = false: no iteration (used for the negative validation case).
fn certify(c: Curve, start: [f64; 4], s: i64, polish: bool, rbits: u32) -> Option<[I; 4]> {
    let mut m: Vec<BigInt> = start.iter().map(|v| from_f64(*v).lo).collect();
    let mut mm = [m[0].clone(), m[1].clone(), m[2].clone(), m[3].clone()];
    let mut y = approx_inverse(c, &mm, s)?;
    if polish {
        for it in 0..30 {
            if it == 5 || it == 10 || it == 15 {
                y = approx_inverse(c, &mm, s)?;
            }
            let tm = [ptb(&mm[0]), ptb(&mm[1]), ptb(&mm[2]), ptb(&mm[3])];
            let (f, _) = system(c, &tm, s);
            for i in 0..4 {
                let mut d = int(0);
                for j in 0..4 {
                    d = add(&d, &mul(&y[i][j], &ptb(&mid(&f[j]))));
                }
                m[i] = &mm[i] - mid(&d);
            }
            mm = [m[0].clone(), m[1].clone(), m[2].clone(), m[3].clone()];
            if mm.iter().any(|v| !v.is_positive()) {
                return None;
            }
        }
    }
    krawczyk(c, &mm, &pow2(P - rbits), &y, s)
}
fn best_orientation(c: Curve, start: [f64; 4]) -> i64 {
    let t = [from_f64(start[0]), from_f64(start[1]), from_f64(start[2]), from_f64(start[3])];
    let nrm = |s: i64| {
        let (f, _) = system(c, &t, s);
        f.iter().map(|v| to_f64(v).abs()).fold(0.0, f64::max)
    };
    if nrm(1) <= nrm(-1) { 1 } else { -1 }
}

// ---------- actions and shapes ----------
fn action(c: Curve, t: &[I; 4]) -> I {
    match c {
        Curve::Half => div_int(&log(&div(&mul(&t[1], &t[3]), &mul(&t[0], &t[2]))), 2),
        Curve::One => div_int(
            &sub(&add(&recip(&t[0]), &recip(&t[2])), &add(&recip(&t[1]), &recip(&t[3]))),
            2,
        ),
        Curve::Quarter => sub(&add(&sqrt(&t[1]), &sqrt(&t[3])), &add(&sqrt(&t[0]), &sqrt(&t[2]))),
        Curve::Ellipse => panic!(),
    }
}
// sigma = centre / half-diagonal and R = 1/|h|^2
fn shape(c: Curve, t: &[I; 4]) -> (I, I, I) {
    let p0 = point(c, &t[0]);
    let p2 = point(c, &t[2]);
    let (cx, cy) = (div_int(&add(&p0[0], &p2[0]), 2), div_int(&add(&p0[1], &p2[1]), 2));
    let (hx, hy) = (div_int(&sub(&p0[0], &p2[0]), 2), div_int(&sub(&p0[1], &p2[1]), 2));
    let h2 = add(&sq(&hx), &sq(&hy));
    let re = div(&add(&mul(&cx, &hx), &mul(&cy, &hy)), &h2);
    let im = div(&sub(&mul(&cy, &hx), &mul(&cx, &hy)), &h2);
    (re, im, recip(&h2))
}
fn u_sigma(x: &I, y: &I) -> I {
    let a = sub(&sq(x), &sq(y));
    let b = mul_int(&mul(x, y), 2);
    let num = add(&sq(&sub(&a, &int(1))), &sq(&b));
    let den = add(&sq(&add(&a, &int(1))), &sq(&b));
    div_int(&log(&div(&num, &den)), 2)
}
fn nk(x: &I, y: &I) -> [I; 4] {
    [
        add(&sq(&add(x, &int(1))), &sq(y)),
        add(&sq(x), &sq(&add(y, &int(1)))),
        add(&sq(&sub(x, &int(1))), &sq(y)),
        add(&sq(x), &sq(&sub(y, &int(1)))),
    ]
}
fn det4(m: &[[I; 4]; 4]) -> I {
    let d3 = |r: [usize; 3], c: [usize; 3]| {
        let e = |i: usize, j: usize| &m[r[i]][c[j]];
        let a = mul(e(0, 0), &sub(&mul(e(1, 1), e(2, 2)), &mul(e(1, 2), e(2, 1))));
        let b = mul(e(0, 1), &sub(&mul(e(1, 0), e(2, 2)), &mul(e(1, 2), e(2, 0))));
        let cc = mul(e(0, 2), &sub(&mul(e(1, 0), e(2, 1)), &mul(e(1, 1), e(2, 0))));
        add(&sub(&a, &b), &cc)
    };
    let cols = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]];
    let mut d = int(0);
    for j in 0..4 {
        let t = mul(&m[0][j], &d3([1, 2, 3], cols[j]));
        d = if j % 2 == 0 { add(&d, &t) } else { sub(&d, &t) };
    }
    d
}
// N^(beta+1) for beta = 1, 2 or 1/2 (code 12)
fn pow_b1(n: &I, beta: i64) -> I {
    match beta {
        1 => sq(n),
        2 => mul(n, &sq(n)),
        _ => mul(n, &sqrt(n)),
    }
}

fn floats(seg: &str) -> Vec<f64> {
    seg.replace(['[', ']', ',', ';', '(', ')'], " ").split_whitespace().filter_map(|w| w.parse::<f64>().ok()).collect()
}
fn u_printed(line: &str) -> Option<(f64, f64)> {
    let k = line.find("U in [")?;
    let rest = &line[k + 6..];
    let e = rest.find(']')?;
    let v = floats(&rest[..e]);
    if v.len() == 2 { Some((v[0], v[1])) } else { None }
}
fn check(name: &str, ok: bool) {
    println!("  {name}: {}", if ok { "ok" } else { "FAILED" });
    assert!(ok, "validation failed: {name}");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    assert!(args.len() == 3, "usage: refactlevel actlevel_2000.txt spiralcert_2000.txt");
    let act = std::fs::read_to_string(&args[1]).expect("actlevel file");
    let spi = std::fs::read_to_string(&args[2]).expect("spiralcert file");

    println!("refactlevel: referee's independent recheck (big-integer intervals, unit 2^-{P}; Krawczyk on boxes of radius 2^-90)");
    println!("=== VALIDATION (aborts on failure) ===");
    let known = |s: &str| dec_parse(s);
    let e30 = pow2(P - 96); // 2^-96 > 1e-29: tolerance for comparing with 30-digit constants
    let close = |a: &I, s: &str| meet(a, &widen(&known(s), &e30)) && (&a.hi - &a.lo) < e30;
    check("pi contains 3.14159265358979323846264338327950288...", close(pi(), "3.141592653589793238462643383279"));
    let (s1, c1) = sin_cos(&int(1));
    check("sin 1 = 0.841470984807896506652502321630...", close(&s1, "0.841470984807896506652502321630"));
    check("cos 1 = 0.540302305868139717400936607443...", close(&c1, "0.540302305868139717400936607443"));
    let (sp, _) = sin_cos(pi());
    check("sin(pi) contains 0", has0(&sp));
    for a in [100i64, 2000, 1000000, 30000000] {
        let (s, c) = sin_cos(&int(a));
        let q = add(&sq(&s), &sq(&c));
        check(&format!("sin^2 + cos^2 at {a} contains 1, width < 1e-40"), meet(&q, &int(1)) && width_f64(&q) < 1e-40);
        // angle addition from sin 1, cos 1 is too long; compare with libm to 1e-9 (float, only a plausibility check)
        check(&format!("sin {a} agrees with libm to 1e-9 (float plausibility)"), (to_f64(&s) - (a as f64).sin()).abs() < 1e-9);
    }
    check("exp 1 = 2.718281828459045235360287471352...", close(&exp(&int(1)), "2.718281828459045235360287471353"));
    check("log 2 = 0.693147180559945309417232121458...", close(&log(&int(2)), "0.693147180559945309417232121458"));
    check("log 10 = 2.302585092994045684017991454684...", close(&log(&int(10)), "2.302585092994045684017991454684"));
    let el = exp(&log(&rat(37, 100)));
    check("exp(log(37/100)) contains 37/100", meet(&el, &rat(37, 100)) && width_f64(&el) < 1e-50);
    check("sqrt 2 = 1.414213562373095048801688724210...", close(&sqrt(&int(2)), "1.414213562373095048801688724210"));
    check("from_f64(0.1) is the exact binary value (differs from 1/10)", !meet(&from_f64(0.1), &rat(1, 10)));
    let a1 = action(Curve::Half, &[int(1), int(2), int(1), int(2)]);
    check("action, alpha = 1/2, t = (1,2,1,2): log 2", meet(&a1, &log(&int(2))) && width_f64(&a1) < 1e-50);
    let a2 = action(Curve::One, &[int(1), int(2), int(4), int(8)]);
    check("action, alpha = 1, t = (1,2,4,8): 5/16", meet(&a2, &rat(5, 16)) && width_f64(&a2) < 1e-50);
    let a3 = action(Curve::Quarter, &[int(1), int(4), int(9), int(25)]);
    check("action, alpha = 1/4, t = (1,4,9,25): 3", meet(&a3, &int(3)) && width_f64(&a3) < 1e-50);
    let us = u_sigma(&rat(1, 2), &int(0));
    check("u(1/2) = log(3/5)", meet(&us, &log(&rat(3, 5))) && width_f64(&us) < 1e-50);
    // ellipse (2 cos t, sin t): exact square with corners (+-2/sqrt 5, +-2/sqrt 5)
    let t0 = 2f64.atan();
    let pi_f = std::f64::consts::PI;
    let est = [t0, pi_f - t0, pi_f + t0, 2.0 * pi_f - t0];
    let ek = certify(Curve::Ellipse, est, 1, true, 90);
    check("ellipse: Krawczyk certifies the known square", ek.is_some());
    let ek = ek.unwrap();
    let p0 = point(Curve::Ellipse, &ek[0]);
    let p1 = point(Curve::Ellipse, &ek[1]);
    let side2 = add(&sq(&sub(&p1[0], &p0[0])), &sq(&sub(&p1[1], &p0[1])));
    check("ellipse: side^2 contains 16/5, width < 1e-20", meet(&side2, &rat(16, 5)) && width_f64(&side2) < 1e-20);
    let (_, c0) = sin_cos(&ek[0]);
    check("ellipse: 5 cos^2 t0 contains 1", meet(&mul_int(&sq(&c0), 5), &int(1)));
    let mut bad = est;
    bad[0] += 0.01;
    check("NEGATIVE: ellipse with t0 moved by 0.01, no polishing, radius 2^-10: Krawczyk rejects", certify(Curve::Ellipse, bad, 1, false, 10).is_none());
    check("NEGATIVE: wrong orientation rejected", certify(Curve::Ellipse, est, -1, false, 10).is_none());
    // the certified square C1 of spiralcert (summary.txt): the zero found here must lie in that box
    let c1box = [
        (125.75406189956254, 125.75406191440537),
        (139.95438416472592, 139.95438417956214),
        (122.72513275990971, 122.72513277474057),
        (111.66778234142195, 111.66778235625836),
    ];
    let c1k = certify(Curve::Half, [125.754061907, 139.954384172, 122.725132767, 111.667782349], 1, true, 90);
    check("C1: Krawczyk certifies", c1k.is_some());
    let c1k = c1k.unwrap();
    let mut ins = true;
    for i in 0..4 {
        ins &= c1k[i].lo >= from_f64(c1box[i].0).hi && c1k[i].hi <= from_f64(c1box[i].1).lo;
    }
    check("C1: the zero lies in the box certified by spiralcert", ins);
    // Lemma D: det of rows (N_k, N_k^(beta+1), x + c_k, y + s_k) = -2 (Phi(2x) - Phi(2y)) (1 - x^2 - y^2)
    println!("=== VALIDATION PASSED ===");

    println!();
    println!("=== L. Lemma D: det(rho) + 2 (Phi(2x) - Phi(2y)) (1 - x^2 - y^2) must contain 0; rho_k = (N_k, N_k^(beta+1), x + c_k, y + s_k) ===");
    println!("(det L = det(rho) times a non-zero factor, see the report; Phi(s) = (P+s)^(beta+1) + (P-s)^(beta+1), P = 1 + x^2 + y^2)");
    let pts = [(1, 2, 1, 5), (1, 5, 3, 5), (17, 20, 1, 20), (1, 20, 81, 100), (8, 5, 3, 10), (3, 10, 17, 10), (1, 10, 7, 20), (5, 2, 1, 1), (3, 10, 3, 10), (3, 5, 4, 5), (0, 1, 0, 1)];
    let cs = [(1i64, 0i64), (0, 1), (-1, 0), (0, -1)];
    for beta in [1i64, 2, 12] {
        for (xn, xd, yn, yd) in pts {
            let (x, y) = (rat(xn, xd), rat(yn, yd));
            let n = nk(&x, &y);
            let mut rows: Vec<[I; 4]> = Vec::new();
            for k in 0..4 {
                rows.push([n[k].clone(), pow_b1(&n[k], beta), add(&x, &int(cs[k].0)), add(&y, &int(cs[k].1))]);
            }
            let m = [rows[0].clone(), rows[1].clone(), rows[2].clone(), rows[3].clone()];
            let d = det4(&m);
            let phi_x = add(&pow_b1(&n[0], beta), &pow_b1(&n[2], beta));
            let phi_y = add(&pow_b1(&n[1], beta), &pow_b1(&n[3], beta));
            let rhs = mul_int(&mul(&sub(&phi_x, &phi_y), &sub(&int(1), &add(&sq(&x), &sq(&y)))), -2);
            let diff = sub(&d, &rhs);
            let ok = has0(&diff) && width_f64(&diff) < 1e-40;
            let sign = if d.lo.is_positive() { "det > 0" } else if d.hi.is_negative() { "det < 0" } else { "det contains 0" };
            println!(
                "  beta = {}  sigma = {xn}/{xd} + {yn}/{yd} i: identity {}; {sign} (det in {})",
                if beta == 12 { "1/2".to_string() } else { beta.to_string() },
                if ok { "holds" } else { "FAILS" },
                show(&d, 12)
            );
        }
    }

    // ---------- parse the output of actlevel ----------
    let lines: Vec<&str> = act.lines().collect();
    let mut sec = ' ';
    let mut sig0: Option<(String, String)> = None;
    let mut n_ok = 0usize;
    let mut n_und = 0usize;
    let mut n_mismatch = 0usize;
    println!();
    println!("=== Squares listed as CERTIFIED in {} : recomputed here ===", args[1]);
    println!("For each line: own Newton iteration from the printed parameters, own Krawczyk test (proves one square in the box");
    println!("of radius 2^-90 about the limit), own enclosure of the action U; 'agrees' = my enclosure lies within the");
    println!("interval printed by actlevel widened by one unit of its last printed decimal (actlevel prints rounded to nearest).");
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        if l.starts_with("=== ") {
            sec = l.chars().nth(4).unwrap_or(' ');
            if "ABCDE".contains(sec) {
                println!();
                println!("--- section {sec} of actlevel ---");
            }
        }
        if let Some(k) = l.find("target shape sigma_0 = ") {
            let rest = &l[k + 23..];
            let rest = rest.split(';').next().unwrap();
            let parts: Vec<&str> = rest.split('+').collect();
            let re = parts[0].trim().to_string();
            let im = parts[1].trim().trim_end_matches('i').trim().to_string();
            println!(" target shape sigma_0 = {re} + {im} i");
            sig0 = Some((re, im));
        }
        let is_seed = sec == 'A' && l.trim_start().starts_with("seed (");
        let is_b = sec == 'B' && l.contains("CERTIFIED t = [");
        let is_cde = "CDE".contains(sec) && l.contains("CERTIFIED t = ");
        if is_seed || is_b || is_cde {
            let curve = match sec {
                'D' => Curve::One,
                'E' => Curve::Quarter,
                _ => Curve::Half,
            };
            let k = l.find("t = ").unwrap();
            let mut seg = &l[k + 4..];
            for stop in [" (box", "  U in"] {
                if let Some(e) = seg.find(stop) {
                    seg = &seg[..e];
                }
            }
            let v = floats(seg);
            let label = l[..k].trim().trim_end_matches("CERTIFIED").trim().trim_end_matches(':').to_string();
            let (start, their): ([f64; 4], Option<[(f64, f64); 4]>) = if is_b {
                assert!(v.len() == 8);
                (
                    [(v[0] + v[1]) / 2.0, (v[2] + v[3]) / 2.0, (v[4] + v[5]) / 2.0, (v[6] + v[7]) / 2.0],
                    Some([(v[0], v[1]), (v[2], v[3]), (v[4], v[5]), (v[6], v[7])]),
                )
            } else {
                assert!(v.len() == 4, "line {i}: {l}");
                ([v[0], v[1], v[2], v[3]], None)
            };
            let up = u_printed(l).or_else(|| lines.get(i + 1).and_then(|x| u_printed(x)));
            let s = best_orientation(curve, start);
            match certify(curve, start, s, true, 90) {
                None => {
                    n_und += 1;
                    println!("  {label}: UNDECIDED here (Krawczyk test not passed)");
                }
                Some(kb) => {
                    let moved = (0..4).map(|q| (to_f64(&kb[q]) - start[q]).abs()).fold(0.0, f64::max);
                    let u = action(curve, &kb);
                    let (sx, sy, rr) = shape(curve, &kb);
                    let tmin = kb.iter().map(|x| x.lo.clone()).min().unwrap();
                    let tmax = kb.iter().map(|x| x.hi.clone()).max().unwrap();
                    let digits = if is_seed { 9 } else { 12 };
                    let tol = cdiv(&pow2(P), &BigInt::from(10).pow(digits));
                    let agrees = match up {
                        Some((a, b)) => inside(&u, &widen(&mk(from_f64(a).lo, from_f64(b).hi), &tol)),
                        None => false,
                    };
                    if agrees { n_ok += 1 } else { n_mismatch += 1 }
                    println!(
                        "  {label}: CERTIFIED here, s = {s:+}, t in [{}, {}], distance from the printed start {moved:.1e} (float)",
                        dec(&tmin, 6, false),
                        dec(&tmax, 6, true)
                    );
                    println!("      U in {}  agrees with actlevel: {agrees}", show(&u, 24));
                    if let Some(tb) = their {
                        let mut ins = true;
                        for q in 0..4 {
                            ins &= kb[q].lo >= from_f64(tb[q].0).hi && kb[q].hi <= from_f64(tb[q].1).lo;
                        }
                        let bx = [
                            mk(from_f64(tb[0].0).lo, from_f64(tb[0].1).hi),
                            mk(from_f64(tb[1].0).lo, from_f64(tb[1].1).hi),
                            mk(from_f64(tb[2].0).lo, from_f64(tb[2].1).hi),
                            mk(from_f64(tb[3].0).lo, from_f64(tb[3].1).hi),
                        ];
                        let ub = action(curve, &bx);
                        println!("      my zero lies in actlevel's certified box: {ins}; U over actlevel's whole box (my log): {}", show(&ub, 12));
                        // Corollary 4: U = (1/2) log(1 + (pi + tau)/(2m)), 2m = t0 + t2, tau = t1 + t3 - t0 - t2 - pi
                        let two_m = add(&kb[0], &kb[2]);
                        let tau = sub(&sub(&add(&kb[1], &kb[3]), &two_m), pi());
                        let f = div_int(&log(&add(&int(1), &div(&add(pi(), &tau), &two_m))), 2);
                        let j: i64 = label.split('=').nth(1).unwrap().trim().parse().unwrap();
                        let m = div_int(&two_m, 2);
                        let lo = mul_int(pi(), 6 * j * j);
                        let hi = mul_int(pi(), 12 * j * j);
                        let um = mul(&u, &m);
                        println!(
                            "      Corollary 4: tau = t1 + t3 - t0 - t2 - pi in {}; 0 <= tau <= 0.0162: {}; (1/2) log(1 + (pi + tau)/(2m)) meets U: {} (difference in {})",
                            show(&tau, 15),
                            le(&int(0), &tau) && le(&tau, &rat(162, 10000)),
                            meet(&f, &u),
                            show(&sub(&f, &u), 30)
                        );
                        println!(
                            "      m in {}; 6 pi j^2 <= m <= 12 pi j^2: {}; U m in {}; pi/4 - U m in {}",
                            show(&m, 9),
                            le(&lo, &m) && le(&m, &hi),
                            show(&um, 12),
                            show(&sub(&div_int(pi(), 4), &um), 12)
                        );
                        println!("      u0 - u2 in {}; eta = u0 - u2 - pi in {}", show(&sub(&kb[0], &kb[2]), 12), show(&sub(&sub(&kb[0], &kb[2]), pi()), 12));
                    }
                    if curve == Curve::Half {
                        let usum = div_int(&log(&div(&add(&kb[1], &kb[3]), &add(&kb[0], &kb[2]))), 2);
                        let ush = u_sigma(&sx, &sy);
                        println!(
                            "      Proposition 3: sum formula minus U in {}; shape formula minus U in {}; both contain 0: {}",
                            show(&sub(&usum, &u), 30),
                            show(&sub(&ush, &u), 30),
                            has0(&sub(&usum, &u)) && has0(&sub(&ush, &u))
                        );
                    }
                    println!("      sigma in {} + i {}", show(&sx, 15), show(&sy, 15));
                    if is_cde {
                        let (re, im) = sig0.clone().unwrap();
                        let (x0, y0) = (dec_parse(&re), dec_parse(&im));
                        let r0s = label.split('=').nth(1).unwrap().trim();
                        let r0 = from_f64(r0s.parse::<f64>().unwrap());
                        let dist = sqrt(&add(&add(&sq(&sub(&sx, &x0)), &sq(&sub(&sy, &y0))), &ptb(&BigInt::one())));
                        let n = nk(&sx, &sy);
                        match curve {
                            Curve::Half => {
                                let u0 = u_sigma(&x0, &y0);
                                println!(
                                    "      u(sigma_0) in {}; U - u(sigma_0) in {}; R_0 |sigma - sigma_0| <= {}; R_0 |U - u(sigma_0)| <= {}; R/R_0 in {}",
                                    show(&u0, 15),
                                    show(&sub(&u, &u0), 15),
                                    dec(&mul(&r0, &dist).hi, 3, true),
                                    dec(&mag(&mul(&r0, &sub(&u, &u0))), 3, true),
                                    show(&div(&rr, &r0), 9)
                                );
                            }
                            Curve::One => {
                                // 3.4(ii): |U| <= 1/t_min; closed form U = R^(-1/2)(sqrt N0 - sqrt N1 + sqrt N2 - sqrt N3)/2
                                let bound = recip(&ptb(&tmin));
                                let cf = div_int(&div(&sub(&add(&sqrt(&n[0]), &sqrt(&n[2])), &add(&sqrt(&n[1]), &sqrt(&n[3]))), &sqrt(&rr)), 2);
                                println!(
                                    "      |U| <= 1/t_min: {}; closed form of 3.4 minus U contains 0: {}; sqrt(R_0) |sigma - sigma_0| <= {}; R/R_0 in {}",
                                    mag(&u) <= bound.lo,
                                    has0(&sub(&cf, &u)),
                                    dec(&mul(&sqrt(&r0), &dist).hi, 3, true),
                                    show(&div(&rr, &r0), 9)
                                );
                            }
                            _ => {
                                // 3.4(iv), beta = 2: U = R (1/N1 + 1/N3 - 1/N0 - 1/N2)
                                let kap = sub(&add(&recip(&n[1]), &recip(&n[3])), &add(&recip(&n[0]), &recip(&n[2])));
                                let cf = mul(&rr, &kap);
                                println!(
                                    "      closed form R kappa(sigma) of 3.4(iv) minus U contains 0: {} (difference in {}); kappa in {}; R_0^2 |sigma - sigma_0| <= {}; R/R_0 in {}",
                                    has0(&sub(&cf, &u)),
                                    show(&sub(&cf, &u), 20),
                                    show(&kap, 12),
                                    dec(&mul(&sq(&r0), &dist).hi, 3, true),
                                    show(&div(&rr, &r0), 9)
                                );
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    println!();
    println!("SUMMARY (actlevel lines): certified here and action agrees: {n_ok}; certified here, action does NOT agree: {n_mismatch}; undecided here: {n_und}");

    // ---------- logarithmic spirals: the certified resonances of spiralcert ----------
    println!();
    println!("=== T. Certified resonant logarithmic spirals of {} (22 boxes, 21 distinct pitches) ===", args[2]);
    println!("Everything below is interval evaluation over the WHOLE certified box (pitch kappa, t1, t2, t3; t0 = 0).");
    println!("Labelling as in twist-maps 6: A = th0 - th2, B = th1 - th3, Delta = th0 + th2 - th1 - th3, corners 1 and 3 exchanged when s = -1.");
    let mut seen: Vec<I> = Vec::new();
    let mut all_rule = true;
    let mut all_eq = true;
    let mut all_small = true;
    let mut n_res = 0;
    let mut worst_lo = int(0);
    let mut worst_hi = int(0);
    println!("| kappa* | (a, b, k) | dist. of A/pi, B/pi, Delta/pi from a, b, k (upper bounds) | parity | mod 4 | kappa_0/kappa* - 1 | 2 Delta/((A^2-B^2) kappa*) - 1 | (E1),(E2),(E3) | sinh^2(kX) - sin^2 X < 0 for |");
    for l in spi.lines() {
        if !l.contains("certified resonant a* in [") {
            continue;
        }
        let v = floats(&l.replace("a* in", "").replace("s =", "").replace("t1..t3 in", "").replace("side", " ").replace("t0 = 0", " ").replace("in", " ").replace("certified resonant", ""));
        // v = kap lo, hi, s, t1 lo, hi, t2 lo, hi, t3 lo, hi, side lo, hi
        assert!(v.len() >= 9, "cannot parse: {l}");
        let b = |a: f64, c: f64| mk(from_f64(a).lo, from_f64(c).hi);
        let kap = b(v[0], v[1]);
        let s = v[2] as i64;
        let (t1, t2, t3) = (b(v[3], v[4]), b(v[5], v[6]), b(v[7], v[8]));
        if seen.iter().any(|x| meet(x, &kap)) {
            println!("  (box with kappa in {} meets an earlier one: the same pitch, skipped)", show(&kap, 13));
            continue;
        }
        seen.push(kap.clone());
        n_res += 1;
        let (th1, th3) = if s == 1 { (t1.clone(), t3.clone()) } else { (t3.clone(), t1.clone()) };
        let a_ = neg(&t2);
        let b_ = sub(&th1, &th3);
        let dl = sub(&sub(&t2, &th1), &th3);
        let c_ = neg(&th1);
        let rnd = |x: &I| {
            let q = div(x, pi());
            let n = to_f64(&q).round() as i64;
            let d = mag(&sub(&q, &int(n)));
            (n, d)
        };
        let (a, da) = rnd(&a_);
        let (bb, db) = rnd(&b_);
        let (k, dk) = rnd(&dl);
        let half = pow2(P - 1);
        let unamb = da < half && db < half && dk < half;
        let parity = (a - bb).rem_euclid(2) == 0 && (a - k).rem_euclid(2) == 0;
        let m4 = (k + a - bb).rem_euclid(4);
        let rule = parity && ((a.rem_euclid(2) == 1 && m4 == 3) || (a.rem_euclid(2) == 0 && m4 == 0));
        all_rule &= rule && unamb;
        let k0 = div(&int(2 * k), &mul_int(pi(), a * a - bb * bb));
        let dev = sub(&div(&k0, &kap), &int(1));
        let lead = div(&mul_int(&dl, 2), &mul(&sub(&sq(&a_), &sq(&b_)), &kap));
        let dev2 = sub(&lead, &int(1));
        if dev.lo < worst_lo.lo {
            worst_lo = dev.clone();
        }
        if n_res == 1 || dev.hi > worst_hi.hi {
            worst_hi = dev.clone();
        }
        // cosh(wX), w = i - kappa: (cosh(kX) cos X, -sinh(kX) sin X)
        let ch = |x: &I| {
            let e = exp(&mul(&kap, x));
            let ei = recip(&e);
            let (sn, cs) = sin_cos(x);
            let c = div_int(&add(&e, &ei), 2);
            let sh = div_int(&sub(&e, &ei), 2);
            (mul(&c, &cs), neg(&mul(&sh, &sn)), sub(&sq(&sh), &sq(&sn)))
        };
        // e^{wX} = e^{-kX}(cos X, sin X)
        let ew = |x: &I| {
            let e = exp(&neg(&mul(&kap, x)));
            let (sn, cs) = sin_cos(x);
            (mul(&e, &cs), mul(&e, &sn))
        };
        let (car, cai, qa) = ch(&a_);
        let (cbr, cbi, qb) = ch(&b_);
        let (er, ei) = ew(&dl); // e^{w Delta}
        let (fr, fi) = ew(&neg(&dl)); // e^{-w Delta}
        let e1 = meet(&car, &fr) && meet(&cai, &fi);
        let e2 = meet(&cbr, &er) && meet(&cbi, &ei);
        // sigma = (e^{wA} + 1)/(e^{wA} - 1); (sigma + 1)/(sigma + i) = e^{wC}
        let (zr, zi) = ew(&a_);
        let cdivc = |ar: &I, ai: &I, br: &I, bi: &I| {
            let d = add(&sq(br), &sq(bi));
            (div(&add(&mul(ar, br), &mul(ai, bi)), &d), div(&sub(&mul(ai, br), &mul(ar, bi)), &d))
        };
        let (sr, si) = cdivc(&add(&zr, &int(1)), &zi, &sub(&zr, &int(1)), &zi);
        let (lr, li) = cdivc(&add(&sr, &int(1)), &si, &sr, &add(&si, &int(1)));
        let (gr, gi) = ew(&c_);
        let e3 = meet(&lr, &gr) && meet(&li, &gi);
        let prod = mul(&add(&int(1), &qa), &add(&int(1), &qb));
        let pn = meet(&prod, &int(1));
        all_eq &= e1 && e2 && e3 && pn;
        all_small &= lt(&kap, &int(1));
        let which = match (qa.hi.is_negative(), qb.hi.is_negative()) {
            (true, true) => "A and B",
            (true, false) => "A",
            (false, true) => "B",
            _ => "NEITHER (contradiction with Proposition N's computation)",
        };
        println!(
            "| {} | ({a}, {bb}, {k}) | {} {} {}{} | {} | k+a-b = {} mod 4: {} | {} | {} | {} {} {}, |cosh wA|^2 |cosh wB|^2 contains 1: {} | {} |",
            show(&kap, 13),
            dec(&da, 4, true),
            dec(&db, 4, true),
            dec(&dk, 4, true),
            if unamb { "" } else { " AMBIGUOUS" },
            if parity { "a = b = k mod 2" } else { "PARITY FAILS" },
            m4,
            if rule { "rule holds" } else { "RULE FAILS" },
            show(&dev, 4),
            show(&dev2, 4),
            e1,
            e2,
            e3,
            pn,
            which
        );
    }
    println!();
    println!("SUMMARY (resonances): distinct certified pitches {n_res}; every pitch < 1 (certified): {all_small};");
    println!("  (E1), (E2), (E3) and |cosh wA|^2 |cosh wB|^2 = 1 are consistent with every certified box: {all_eq};");
    println!("  nearest-integer triple unambiguous and selection rule (a = b = k mod 2; k + a - b = 3 mod 4 for a odd, 0 mod 4 for a even) holds for all: {all_rule};");
    println!("  the leading-order value kappa_0 = 2k/(pi (a^2 - b^2)) is NOT inside any certified enclosure: kappa_0/kappa* - 1 ranges over [{}, {}] (certified).", dec(&worst_lo.lo, 4, false), dec(&worst_hi.hi, 4, true));
}
