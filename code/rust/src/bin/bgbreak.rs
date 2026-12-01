//! Designed attempts to break statement (B_g) of drafts/scale.md:
//!   "for a polygon in general position, in at least one direction no special trapezoid lies on a
//!    bridge of first exit at radius g (the gap)".
//!
//!   bgbreak gen FAMILY            print polygons, one per line  name|x,y;x,y;...
//!   bgbreak eval FILE [threads]   for each line: g and rho in FLOATING POINT from `search gap`
//!                                 (proposal only), then the EXACT counter `bridgex` at the radius
//!                                 r = 0.999 * g_float (both directions); one TSV line per polygon
//!   bgbreak at FILE INDEX R       bridgex at the given radius R (e.g. 0.999 * proved lower bound
//!                                 of g from gapx), full ROW lines
//!
//! Everything reported as a count (T, B, number of r-large squares) comes from bridgex (rational
//! arithmetic, see its header).  g_float is a proposal; for the polygons quoted in the note the
//! radius is taken below a PROVED lower bound of g (gapx), mode `at`.
//!
//! Families (all on one dumbbell body: two rooms and a neck that realises the gap):
//!   notch   a dovetail notch (mouth narrower than floor) cut into a wall of a room
//!   tooth   a sharp tooth (outward spike) on a wall
//!   vnotch  a sharp V-shaped notch
//!   nt      a notch with a tooth on its floor
//!   sym     a mirror-symmetric dumbbell with a notch on the axis, slightly perturbed
use std::process::Command;

type P = (f64, f64);

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 11) as f64) / ((1u64 << 53) as f64) - 0.5
    }
}

fn body() -> Vec<P> {
    // counterclockwise; the neck (width about 11) realises the gap; rho about 60
    vec![(-150.0, -60.0), (-40.0, -55.0), (-15.0, -5.0), (15.0, -6.0), (42.0, -58.0), (155.0, -62.0), (160.0, 65.0), (38.0, 60.0), (15.0, 5.0), (-15.0, 6.5), (-45.0, 58.0), (-152.0, 63.0)]
}

/// replace the side k (v[k] -> v[k+1]) by itself with a feature inserted at parameter pos
fn insert(v: &[P], k: usize, pos: f64, feat: &dyn Fn(P, P, P) -> Vec<P>) -> Vec<P> {
    let n = v.len();
    let a = v[k];
    let b = v[(k + 1) % n];
    let len = ((b.0 - a.0).powi(2) + (b.1 - a.1).powi(2)).sqrt();
    let u = ((b.0 - a.0) / len, (b.1 - a.1) / len);
    let nr = (-u.1, u.0); // inward normal of a counterclockwise polygon
    let c = (a.0 + pos * (b.0 - a.0), a.1 + pos * (b.1 - a.1));
    let mut out = Vec::new();
    for i in 0..n {
        out.push(v[i]);
        if i == k { out.extend(feat(c, u, nr)) }
    }
    out
}
fn at(c: P, u: P, nr: P, s: f64, h: f64) -> P { (c.0 + s * u.0 + h * nr.0, c.1 + s * u.1 + h * nr.1) }

fn notch(m: f64, fl: f64, d: f64, sk: f64, tilt: f64) -> impl Fn(P, P, P) -> Vec<P> {
    move |c, u, nr| vec![at(c, u, nr, -m / 2.0, 0.0), at(c, u, nr, -fl / 2.0 + sk, d), at(c, u, nr, fl / 2.0 + sk, d + tilt), at(c, u, nr, m / 2.0, 0.0)]
}
fn tooth(m: f64, len: f64, sk: f64) -> impl Fn(P, P, P) -> Vec<P> {
    move |c, u, nr| vec![at(c, u, nr, -m / 2.0, 0.0), at(c, u, nr, sk, -len), at(c, u, nr, m / 2.0, 0.0)]
}
fn vnotch(m: f64, len: f64, sk: f64) -> impl Fn(P, P, P) -> Vec<P> {
    move |c, u, nr| vec![at(c, u, nr, -m / 2.0, 0.0), at(c, u, nr, sk, len), at(c, u, nr, m / 2.0, 0.0)]
}
fn notch_tooth(m: f64, fl: f64, d: f64, tw: f64, th: f64, sk: f64) -> impl Fn(P, P, P) -> Vec<P> {
    move |c, u, nr| vec![at(c, u, nr, -m / 2.0, 0.0), at(c, u, nr, -fl / 2.0, d), at(c, u, nr, sk - tw / 2.0, d + 0.03 * fl), at(c, u, nr, sk, d - th), at(c, u, nr, sk + tw / 2.0, d - 0.02 * fl), at(c, u, nr, fl / 2.0, d + 0.05 * fl), at(c, u, nr, m / 2.0, 0.0)]
}

fn jitter(v: &mut [P], rng: &mut Rng, eps: f64) { for p in v.iter_mut() { p.0 += eps * rng.f(); p.1 += eps * rng.f() } }
fn line(name: &str, v: &[P]) -> String { format!("{}|{}", name, v.iter().map(|p| format!("{:.4},{:.4}", p.0, p.1)).collect::<Vec<_>>().join(";")) }

fn generate(fam: &str) {
    let g = 11.0; // nominal gap of the body
    let mut rng = Rng(20261201);
    match fam {
        "notch" => {
            for (ki, k) in [6usize, 4, 0].iter().enumerate() {
                for &s in &[0.25, 0.35, 0.5, 0.7, 0.9] {
                    for &mr in &[0.45, 0.6, 0.8] {
                        for &dr in &[1.0, 1.4] {
                            let fl = s * g;
                            let mut v = insert(&body(), *k, 0.37 + 0.11 * ki as f64, &notch(mr * fl, fl, dr * fl, 0.07 * fl, 0.04 * fl));
                            jitter(&mut v, &mut rng, 0.02);
                            println!("{}", line(&format!("notch_k{k}_s{s}_m{mr}_d{dr}"), &v));
                        }
                    }
                }
            }
        }
        "tooth" => {
            for &s in &[0.3, 0.5, 0.8, 1.0, 1.5] {
                for &ar in &[0.15, 0.25, 0.4, 0.55] {
                    for &sk in &[0.0, 0.3] {
                        let len = s * g;
                        let mut v = insert(&body(), 6, 0.41, &tooth(ar * len * 2.0, len, sk * len));
                        jitter(&mut v, &mut rng, 0.02);
                        println!("{}", line(&format!("tooth_s{s}_a{ar}_k{sk}"), &v));
                    }
                }
            }
        }
        "vnotch" => {
            for &s in &[0.3, 0.5, 0.8, 1.0, 1.5] {
                for &ar in &[0.15, 0.25, 0.4, 0.55] {
                    for &sk in &[0.0, 0.3] {
                        let len = s * g;
                        let mut v = insert(&body(), 6, 0.41, &vnotch(ar * len * 2.0, len, sk * len));
                        jitter(&mut v, &mut rng, 0.02);
                        println!("{}", line(&format!("vnotch_s{s}_a{ar}_k{sk}"), &v));
                    }
                }
            }
        }
        "nt" => {
            for &s in &[0.5, 0.7, 0.9] {
                for &mr in &[0.5, 0.8] {
                    for &tw in &[0.15, 0.3] {
                        for &th in &[0.3, 0.6] {
                            let fl = s * g;
                            let mut v = insert(&body(), 6, 0.41, &notch_tooth(mr * fl, fl, 1.2 * fl, tw * fl, th * fl, 0.06 * fl));
                            jitter(&mut v, &mut rng, 0.02);
                            println!("{}", line(&format!("nt_s{s}_m{mr}_tw{tw}_th{th}"), &v));
                        }
                    }
                }
            }
        }
        "sym" => {
            // mirror-symmetric in the y-axis: half body, notch on the axis at the bottom of the neck
            for &s in &[0.25, 0.35, 0.5, 0.7] {
                for &mr in &[0.45, 0.6, 0.8] {
                    for &eps in &[0.0, 0.01, 0.05] {
                        let fl = s * g;
                        let d = 1.2 * fl;
                        // body: bottom wall y = -70 from x = -150 to 150 with a dovetail notch at x = 0;
                        // two rooms joined by a neck entering from the top
                        let mut v: Vec<P> = vec![
                            (-150.0, -70.0), (-mr * fl / 2.0, -70.0), (-fl / 2.0, -70.0 + d), (fl / 2.0, -70.0 + d), (mr * fl / 2.0, -70.0), (150.0, -70.0),
                            (158.0, 60.0), (20.0, 55.0), (5.5, 20.0), (5.5, -20.0), (4.0, -40.0), (-4.0, -40.0), (-5.5, -20.0), (-5.5, 20.0), (-20.0, 55.0), (-158.0, 60.0),
                        ];
                        // the slit between the rooms: from the top, walls x = +-5.5 down to y = -40: this
                        // makes the polygon a U whose two arms are the rooms; the gap is the slit width
                        if eps > 0.0 { jitter(&mut v, &mut rng, eps) }
                        println!("{}", line(&format!("sym_s{s}_m{mr}_e{eps}"), &v));
                    }
                }
            }
        }
        _ => panic!("family?"),
    }
}

/// the other programs: rust/target/release relative to the directory code/ (from which the
/// program is run); the directory can be changed with the environment variable DOORWAYS_BIN
fn bin(name: &str) -> String { format!("{}/{name}", std::env::var("DOORWAYS_BIN").unwrap_or_else(|_| "rust/target/release".to_string())) }

fn gap_float(poly: &str) -> Option<(f64, f64, usize)> {
    let out = Command::new(bin("search")).args(["gap", poly]).output().ok()?;
    let s = String::from_utf8_lossy(&out.stdout).to_string();
    let l = s.lines().rev().find(|l| l.contains(" rho ") && l.contains(" g "))?;
    let w: Vec<&str> = l.split_whitespace().collect();
    let get = |k: &str| w.iter().position(|x| *x == k).and_then(|i| w.get(i + 1)).and_then(|x| x.parse::<f64>().ok());
    Some((get("g")?, get("rho")?, get("squares")? as usize))
}

fn bridgex_rows(file: &str, idx: usize, fr: f64) -> Vec<Vec<String>> {
    let out = Command::new("timeout").args(["600", &bin("bridgex"), file, &idx.to_string(), &format!("{fr:.12}")]).output().expect("bridgex");
    String::from_utf8_lossy(&out.stdout).lines().filter(|l| l.starts_with("ROW")).map(|l| l.split('\t').map(|x| x.to_string()).collect()).collect()
}

fn eval_one(file: &str, idx: usize, name: &str, poly: &str) -> String {
    let Some((g, rho, nsq)) = gap_float(poly) else { return format!("{name}\tNOGAP") };
    // bridgex uses its own floating-point inradius; read it from a first cheap call
    let r0 = bridgex_rows(file, idx, 0.01);
    if r0.is_empty() { return format!("{name}\tBRIDGEX FAILED (not simple, too many vertices, or timeout)") }
    let rho_b: f64 = r0[0][6].parse::<f64>().unwrap() / 0.01;
    let fr = 0.999 * g / rho_b;
    let rows = bridgex_rows(file, idx, fr);
    if rows.len() < 2 { return format!("{name}\tBRIDGEX FAILED at r") }
    let mut s = format!("{name}\tn={}\tg_float={g:.6}\trho_float={rho:.6}\tsquares={nsq}\tr={}", rows[0][2], rows[0][6]);
    for r in &rows {
        s += &format!("\t{}: fam={} J={} T={} [{}] B={} large={} {} flags={} cert={}", r[3], r[12], r[14], r[16], r[17], r[18], r[19], r[22], r[25], r[7]);
    }
    let t: Vec<usize> = rows.iter().map(|r| r[16].parse().unwrap_or(0)).collect();
    s += if t[0] > 0 && t[1] > 0 { "\tBOTH" } else { "\t-" };
    s
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("gen") => generate(&a[2]),
        Some("eval") => {
            let file = a[2].clone();
            let threads: usize = a.get(3).map_or(6, |s| s.parse().unwrap());
            let body = std::fs::read_to_string(&file).unwrap();
            let lines: Vec<(usize, String, String)> = body.lines().filter(|l| !l.starts_with('#') && l.contains('|')).enumerate().map(|(i, l)| { let (n, p) = l.split_once('|').unwrap(); (i, n.to_string(), p.to_string()) }).collect();
            let next = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if i >= lines.len() { break }
                        let (idx, name, poly) = &lines[i];
                        let s = eval_one(&file, *idx, name, poly);
                        println!("{s}");
                    });
                }
            });
        }
        Some("at") => {
            let idx: usize = a[3].parse().unwrap();
            let r: f64 = a[4].parse().unwrap();
            let r0 = bridgex_rows(&a[2], idx, 0.01);
            let rho_b: f64 = r0[0][6].parse::<f64>().unwrap() / 0.01;
            for row in bridgex_rows(&a[2], idx, r / rho_b) { println!("{}", row.join("\t")) }
        }
        _ => eprintln!("usage: bgbreak gen FAMILY | eval FILE [threads] | at FILE INDEX R"),
    }
}
