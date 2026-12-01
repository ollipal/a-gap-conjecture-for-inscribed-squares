//! signs: the orientation sign of a labelled inscribed square as an end of the curve of
//! special trapezoids.  Exact rational arithmetic throughout; nothing here is floating point.
//!
//! For a cyclic quadruple (x1, x2, x3, x4) with x_k moving on a line with direction u_k and
//! parameter t_k, put
//!   e1 = d12^2 - d23^2,  e2 = d23^2 - d34^2,  e3 = d34^2 - d41^2,  f = d13^2 - d24^2,
//! and D = det d(e1, e2, f, e3)/d(t1, t2, t3, t4).  The trapezoid curve is {e1 = e2 = f = 0,
//! e3 > 0}; at a labelled square it ends at e3 = 0.  If tau spans the kernel of d(e1, e2, f)
//! with det(d(e1,e2,f); tau) > 0, then sign D = sign de3(tau): D > 0 means the oriented curve
//! starts at this end, D < 0 means it finishes there.  We print eps = sign D.
//!
//! Modes:
//!   signs formula            the 16 coefficients of D in local corner coordinates (p_k, q_k),
//!                            and exact checks of the behaviour under the cyclic shift of the
//!                            labelling and under reversal of direction
//!   signs poly "<poly>" [rev]  eps for every labelled cyclic square of a polygon (squares and
//!                            labellings exactly as in ztrace: sq index from
//!                            exact::inscribed_squares, lab = rotation of the corners sorted
//!                            along the polygon)
use doorways::exact::{self, Pt, Q};
use num_traits::{One, Signed, Zero};

fn qi(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn dot(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.0 + &a.1 * &b.1
}
fn sub(a: &Pt, b: &Pt) -> Pt {
    (&a.0 - &b.0, &a.1 - &b.1)
}

/// gradient of d_ab^2 with respect to (t1..t4), divided by 2
fn grad_d2(x: &[Pt; 4], u: &[Pt; 4], a: usize, b: usize) -> [Q; 4] {
    let mut g = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
    g[a] = dot(&sub(&x[a], &x[b]), &u[a]);
    g[b] = dot(&sub(&x[b], &x[a]), &u[b]);
    g
}
fn row_diff(p: &[Q; 4], q: &[Q; 4]) -> [Q; 4] {
    [&p[0] - &q[0], &p[1] - &q[1], &p[2] - &q[2], &p[3] - &q[3]]
}
fn det3(m: &[[Q; 3]; 3]) -> Q {
    &m[0][0] * (&m[1][1] * &m[2][2] - &m[1][2] * &m[2][1]) - &m[0][1] * (&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0])
        + &m[0][2] * (&m[1][0] * &m[2][1] - &m[1][1] * &m[2][0])
}
fn det4(m: &[[Q; 4]; 4]) -> Q {
    let mut d = Q::zero();
    for c in 0..4 {
        let mut mi: [[Q; 3]; 3] = Default::default();
        for r in 1..4 {
            let mut cc = 0;
            for k in 0..4 {
                if k == c {
                    continue;
                }
                mi[r - 1][cc] = m[r][k].clone();
                cc += 1;
            }
        }
        let t = &m[0][c] * det3(&mi);
        if c % 2 == 0 {
            d += t
        } else {
            d -= t
        }
    }
    d
}
/// D = det d(e1, e2, f, e3)/d(t1..t4), up to the positive factor 16
fn big_d(x: &[Pt; 4], u: &[Pt; 4]) -> Q {
    let d12 = grad_d2(x, u, 0, 1);
    let d23 = grad_d2(x, u, 1, 2);
    let d34 = grad_d2(x, u, 2, 3);
    let d41 = grad_d2(x, u, 3, 0);
    let d13 = grad_d2(x, u, 0, 2);
    let d24 = grad_d2(x, u, 1, 3);
    let m = [row_diff(&d12, &d23), row_diff(&d23, &d34), row_diff(&d13, &d24), row_diff(&d34, &d41)];
    det4(&m)
}

/// unit square, counterclockwise, corner k with direction p_k (towards the next corner) and
/// q_k (towards the previous corner)
fn local_d(pq: &[(Q, Q); 4]) -> Q {
    let y: [Pt; 4] = [(qi(0), qi(0)), (qi(1), qi(0)), (qi(1), qi(1)), (qi(0), qi(1))];
    let mut u: [Pt; 4] = Default::default();
    for k in 0..4 {
        let nx = sub(&y[(k + 1) % 4], &y[k]);
        let pv = sub(&y[(k + 3) % 4], &y[k]);
        u[k] = (&pq[k].0 * &nx.0 + &pq[k].1 * &pv.0, &pq[k].0 * &nx.1 + &pq[k].1 * &pv.1);
    }
    big_d(&y, &u)
}

fn formula() {
    println!("D in local coordinates: corner k moves with velocity p_k (towards corner k+1) + q_k (towards corner k-1); unit square, counterclockwise");
    println!("D is linear in (p_k, q_k) for each k; coefficients of the 16 monomials:");
    for mask in 0..16u32 {
        let mut pq: [(Q, Q); 4] = Default::default();
        let mut name = String::new();
        for k in 0..4 {
            if mask >> k & 1 == 0 {
                pq[k] = (qi(1), qi(0));
                name.push_str(&format!("p{}", k + 1));
            } else {
                pq[k] = (qi(0), qi(1));
                name.push_str(&format!("q{}", k + 1));
            }
        }
        let c = local_d(&pq);
        if !c.is_zero() {
            println!("  {:>4}  {}", c, name);
        }
    }
    // cyclic shift and reversal on integer instances
    let inst: [[(i64, i64); 4]; 4] = [
        [(3, -1), (2, -5), (7, -2), (1, -4)],
        [(1, -1), (2, -1), (1, -3), (5, -2)],
        [(-2, 3), (4, 1), (1, -6), (3, -2)],
        [(5, 2), (-1, -3), (2, -7), (4, 9)],
    ];
    println!("checks on integer instances (p_k, q_k), k = 1..4:");
    for ins in inst.iter() {
        let pq: [(Q, Q); 4] = [0, 1, 2, 3].map(|k| (qi(ins[k].0), qi(ins[k].1)));
        let d0 = local_d(&pq);
        // labelling shifted by one: first corner = old corner 2
        let sh: [(Q, Q); 4] = [0, 1, 2, 3].map(|k| pq[(k + 1) % 4].clone());
        let d1 = local_d(&sh);
        // reversal of direction: quadruple (x4, x3, x2, x1), velocities negated; in the local
        // frame of the mirrored order "next" and "previous" are exchanged
        let rv: [(Q, Q); 4] = [0, 1, 2, 3].map(|k| {
            let (p, q) = pq[3 - k].clone();
            (-q, -p)
        });
        // the reversed quadruple is clockwise: use the mirror image (y -> -y) to bring it to the
        // counterclockwise model; a reflection does not change distances, so D is unchanged
        let d2 = local_d(&rv);
        println!("  {:?}: D = {}, shifted labelling D = {}, reversed direction D = {}", ins, d0, d1, d2);
        assert_eq!(d1, -d0.clone(), "shift does not negate D");
    }
    println!("cyclic shift of the labelling: D -> -D in every instance (asserted)");
}

fn param_on_side(vq: &[Pt], side: usize, p: &Pt) -> Q {
    let n = vq.len();
    let a = &vq[side];
    let b = &vq[(side + 1) % n];
    let dx = &b.0 - &a.0;
    let dy = &b.1 - &a.1;
    ((&p.0 - &a.0) * &dx + (&p.1 - &a.1) * &dy) / (&dx * &dx + &dy * &dy)
}

fn poly(text: &str, rev: bool) {
    let mut v = exact::parse_poly(text).expect("polygon");
    if rev {
        v.reverse();
    }
    let n = v.len();
    let sq = exact::inscribed_squares(&v);
    println!("n = {n}  squares {}  families {}  direction {}", sq.squares.len(), sq.families.len(), if rev { "reversed" } else { "as given" });
    for (si, s) in sq.squares.iter().enumerate() {
        let par: Vec<Q> = (0..4).map(|j| param_on_side(&v, s.edges[j], &s.corners[j])).collect();
        if par.iter().any(|p| p.is_zero() || p.is_one()) {
            println!("sq{si}: corner at a vertex, skipped");
            continue;
        }
        let mut idx = [0usize, 1, 2, 3];
        idx.sort_by(|&a, &b| (s.edges[a], par[a].clone()).cmp(&(s.edges[b], par[b].clone())));
        let opp = (idx[0] + 2) % 4 == idx[2] && (idx[1] + 2) % 4 == idx[3];
        if !opp {
            println!("sq{si}: not cyclic, skipped");
            continue;
        }
        let mut line = format!("sq{si} sides {:?}:", [s.edges[idx[0]], s.edges[idx[1]], s.edges[idx[2]], s.edges[idx[3]]]);
        let mut ds = Vec::new();
        for lab in 0..4 {
            let o = [idx[lab], idx[(lab + 1) % 4], idx[(lab + 2) % 4], idx[(lab + 3) % 4]];
            let x: [Pt; 4] = [0, 1, 2, 3].map(|k| s.corners[o[k]].clone());
            let u: [Pt; 4] = [0, 1, 2, 3].map(|k| {
                let e = s.edges[o[k]];
                sub(&v[(e + 1) % n], &v[e])
            });
            let d = big_d(&x, &u);
            assert!(!d.is_zero(), "degenerate square");
            line.push_str(&format!("  lab{lab} eps {}", if d.is_positive() { "+" } else { "-" }));
            ds.push(d);
        }
        // exact relation between the labellings
        let alt = ds[1] == -ds[0].clone() && ds[2] == ds[0] && ds[3] == -ds[0].clone();
        line.push_str(&format!("   D(lab j) = (-1)^j D(lab 0) exactly: {}", alt));
        println!("{line}");
    }
}

/// Validation, printed before the output of both modes.
fn validation() {
    let mut c = doorways::selfcheck::Checks::new("signs");
    c.library();
    let m4 = |r: [[i64; 4]; 4]| -> [[Q; 4]; 4] { r.map(|row| row.map(qi)) };
    c.eq("det4 of the diagonal matrix (2, 3, 5, 7)", qi(210), det4(&m4([[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 5, 0], [0, 0, 0, 7]])));
    c.eq("det4 of the identity with rows 1 and 2 exchanged", qi(-1), det4(&m4([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])));
    c.eq("det4 of [[1,2,3,4],[0,1,2,3],[0,0,1,2],[1,0,0,1]] (first column: 1 * 1 - 1 * det[[2,3,4],[1,2,3],[0,1,2]] = 1 - 0)", qi(1), det4(&m4([[1, 2, 3, 4], [0, 1, 2, 3], [0, 0, 1, 2], [1, 0, 0, 1]])));
    c.eq("det4 of a matrix with two equal rows", qi(0), det4(&m4([[1, 2, 3, 4], [5, 6, 7, 8], [1, 2, 3, 4], [0, 1, 0, 1]])));
    // NEGATIVE: the inscribed squares (t,0), (1,t), (1-t,1), (0,1-t) of the unit square form a
    // family: every corner moves towards the next one, all four equations stay 0, so D = 0
    // (a degenerate end: no sign may be given).
    let slide: [(Q, Q); 4] = [0, 1, 2, 3].map(|_| (qi(1), qi(0)));
    let d = local_d(&slide);
    c.case("NEGATIVE D for the sliding family of the unit square (every corner moves towards the next: degenerate, no sign)", "D = 0", &format!("D = {d}"), d.is_zero());
    // the cyclic shift of the labelling: D -> -D
    let ins = [(3i64, -1i64), (2, -5), (7, -2), (1, -4)];
    let pq: [(Q, Q); 4] = [0, 1, 2, 3].map(|k| (qi(ins[k].0), qi(ins[k].1)));
    let sh: [(Q, Q); 4] = [0, 1, 2, 3].map(|k| pq[(k + 1) % 4].clone());
    let (d0, d1) = (local_d(&pq), local_d(&sh));
    c.case("cyclic shift of the labelling on the instance (p, q) = (3,-1), (2,-5), (7,-2), (1,-4): D changes sign and is not 0", "D(shifted) = -D, D != 0", &format!("D = {d0}, D(shifted) = {d1}"), d1 == -d0.clone() && !d0.is_zero());
    c.finish();
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("formula") => { validation(); formula() }
        Some("poly") => { validation(); poly(&a[2], a.get(3).map_or(false, |s| s == "rev")) }
        _ => {
            eprintln!("usage: signs formula | signs poly \"<poly>\" [rev]");
            std::process::exit(2)
        }
    }
    let _ = Q::one();
}
