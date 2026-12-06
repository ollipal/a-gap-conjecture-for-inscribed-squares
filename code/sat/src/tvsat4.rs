//! tvsat: grid curves violating Conjecture C (2 S^2 < i^2) as a SAT problem, with the
//! connectivity conditions added lazily as sound cuts.  Integers and Booleans only.
//!
//! Variables: one per cell of a W x H box, one per lattice point ("on the curve").
//! Clauses (each is a NECESSARY condition for a violator with i(J) = k placed in the box):
//!   (1) a k x k block of cells is inside (selector per position; in box mode positions are
//!       reduced by the symmetries of the box; in window mode the block is fixed at the centre);
//!   (2) every (k+1) x (k+1) block has a cell outside (i(J) = k exactly);
//!   (3) a lattice point with two edge-adjacent cells of different state around it is on the curve;
//!   (4) no four points on the curve form a square with s^2 >= T (default T = ceil(k^2 / 2));
//!   (5) no 2 x 2 checkerboard (pinch);
//!   (6) lazily: no hole (an outside component not reaching the border of the box), no second
//!       piece (an inside component which is not the whole shape).
//! box mode: every cell outside the box is outside the curve.  UNSAT means: no violator with
//!   i(J) = k has a translate inside the box.  SAT gives a violator, re-verified independently.
//! window mode (win K R): the box is the block with a margin of R cells; cells beyond the box are
//!   unknown, points on the border of the box are unconstrained, components touching the border
//!   are accepted.  UNSAT means: NO grid curve with i(J) = k is a violator.  SAT proves nothing.
//!
//!   tvsat validate
//!   tvsat box K W H [T]
//!   tvsat win K R [T]
use std::collections::HashSet;
use varisat::{ExtendFormula, Lit, Solver};
type C = (i32, i32);

struct Enc { w: i32, h: i32, k: i32, t: i32, win: bool, chord: bool, allpos: bool, span: bool, pin: Option<C> }
impl Enc {
    fn cell(&self, x: i32, y: i32) -> Option<isize> { if x < 0 || y < 0 || x >= self.w || y >= self.h { None } else { Some((1 + y * self.w + x) as isize) } }
    fn pt(&self, x: i32, y: i32) -> isize { (1 + self.w * self.h + y * (self.w + 1) + x) as isize }
    fn nbase(&self) -> isize { (1 + self.w * self.h + (self.w + 1) * (self.h + 1)) as isize }
    fn positions(&self) -> Vec<C> {
        if let Some(p) = self.pin { return vec![p] }
        if self.win { let r = (self.w - self.k) / 2; return vec![(r, r)] }
        let mut v = vec![];
        for by in 0..=self.h - self.k { for bx in 0..=self.w - self.k {
            // span mode: only the left-right reflection preserves the normalisation
            if self.span { if 2 * bx + self.k <= self.w { v.push((bx, by)) } continue }
            if !self.allpos && (2 * bx + self.k > self.w || 2 * by + self.k > self.h) { continue }
            if !self.allpos && self.w == self.h && bx > by { continue }
            v.push((bx, by)) } }
        v
    }
    fn clauses(&self) -> Vec<Vec<isize>> {
        let (w, h, k) = (self.w, self.h, self.k); let mut cl: Vec<Vec<isize>> = vec![];
        // (1)
        let pos = self.positions(); let nb = self.nbase();
        let mut any = vec![];
        for (j, &(bx, by)) in pos.iter().enumerate() { let s = nb + j as isize; any.push(s);
            for y in 0..k { for x in 0..k { cl.push(vec![-s, self.cell(bx + x, by + y).unwrap()]) } } }
        cl.push(any);
        // span mode: the shape meets column 0, column w-1 and row 0 (width exactly w, translated to touch row 0)
        if self.span { cl.push((0..h).map(|y| self.cell(0, y).unwrap()).collect()); cl.push((0..h).map(|y| self.cell(w - 1, y).unwrap()).collect()); cl.push((0..w).map(|x| self.cell(x, 0).unwrap()).collect()) }
        // (2)
        for by in 0..=h - k - 1 { for bx in 0..=w - k - 1 { let mut c = vec![]; for y in 0..=k { for x in 0..=k { c.push(-self.cell(bx + x, by + y).unwrap()) } } cl.push(c) } }
        // (3): the four cells around point (x, y) in cyclic order
        for y in 0..=h { for x in 0..=w {
            if self.win && (x == 0 || y == 0 || x == w || y == h) { continue }
            let around = [self.cell(x - 1, y - 1), self.cell(x, y - 1), self.cell(x, y), self.cell(x - 1, y)];
            for j in 0..4 { let (a, b) = (around[j], around[(j + 1) % 4]);
                match (a, b) { (Some(a), Some(b)) => { cl.push(vec![-a, b, self.pt(x, y)]); cl.push(vec![a, -b, self.pt(x, y)]) }
                    (Some(a), None) | (None, Some(a)) => cl.push(vec![-a, self.pt(x, y)]), _ => {} } }
        } }
        // (4)
        let ok = |x: i32, y: i32| if self.win { x > 0 && y > 0 && x < w && y < h } else { x >= 0 && y >= 0 && x <= w && y <= h };
        for a in 1..=w.max(h) { for b in 0..=w.max(h) { if a * a + b * b < self.t { continue }
            for y in 0..=h { for x in 0..=w { let q = [(x, y), (x + a, y + b), (x + a - b, y + b + a), (x - b, y + a)];
                if q.iter().all(|p| ok(p.0, p.1)) { cl.push(q.iter().map(|p| -self.pt(p.0, p.1)).collect()) } } } } }
        // (5)
        for y in 0..h - 1 { for x in 0..w - 1 { let (a, b, c, d) = (self.cell(x, y).unwrap(), self.cell(x + 1, y).unwrap(), self.cell(x, y + 1).unwrap(), self.cell(x + 1, y + 1).unwrap());
            cl.push(vec![-a, -d, b, c]); cl.push(vec![a, d, -b, -c]) } }
        // (7) optional: no inner unit chord (a grid edge between two inside cells with both ends on the curve).
        // Sound for a violator with i = k of fewest cells (cutting along a chord keeps the block in one piece, adds no lattice point).
        if self.chord { for y in 0..=h { for x in 0..=w {
            if let (Some(a), Some(b)) = (self.cell(x, y - 1), self.cell(x, y)) { if x + 1 <= w { cl.push(vec![-a, -b, -self.pt(x, y), -self.pt(x + 1, y)]) } }
            if let (Some(a), Some(b)) = (self.cell(x - 1, y), self.cell(x, y)) { if y + 1 <= h { cl.push(vec![-a, -b, -self.pt(x, y), -self.pt(x, y + 1)]) } }
        } } }
        cl
    }
}
fn lits(c: &[isize]) -> Vec<Lit> { c.iter().map(|&l| Lit::from_dimacs(l)).collect() }

/// Back end: varisat in process, or (TV_EXT=1) an external solver writing a DRAT proof that is
/// checked by drat-trim.  In external mode every call to solve() writes the whole current CNF
/// (encoding plus all cuts so far) to TV_OUT/cnf.cnf; an UNSAT answer is accepted only if
/// drat-trim prints "s VERIFIED" for exactly that CNF and proof.
struct Back { v: Option<Solver<'static>>, cl: Vec<Vec<isize>>, nv: isize, model: Vec<bool>, pub stats: String }
fn tools() -> String { std::env::var("TV_TOOLS").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../sat_tools").to_string()) }
impl Back {
    fn new() -> Back { if std::env::var("TV_EXT").map_or(false, |v| v == "1") { Back { v: None, cl: vec![], nv: 0, model: vec![], stats: String::new() } } else { Back { v: Some(Solver::new()), cl: vec![], nv: 0, model: vec![], stats: String::new() } } }
    fn add_clause(&mut self, c: &[Lit]) { if let Some(s) = &mut self.v { s.add_clause(c) } else { let v: Vec<isize> = c.iter().map(|l| l.to_dimacs()).collect(); for &x in &v { self.nv = self.nv.max(x.abs()) } self.cl.push(v) } }
    fn solve(&mut self) -> Option<bool> {
        if let Some(s) = &mut self.v { return s.solve().ok() }
        let out = std::env::var("TV_OUT").unwrap_or("/tmp/tvsat_ext".into()); std::fs::create_dir_all(&out).unwrap();
        let cnf = format!("{out}/cnf.cnf"); let prf = format!("{out}/proof.drat");
        { use std::io::Write; let mut f = std::io::BufWriter::new(std::fs::File::create(&cnf).unwrap()); writeln!(f, "p cnf {} {}", self.nv, self.cl.len()).unwrap();
          for c in &self.cl { for l in c { write!(f, "{l} ").unwrap() } writeln!(f, "0").unwrap() } }
        let tl = std::env::var("TV_TL").unwrap_or("1800".into());
        let t0 = std::time::Instant::now();
        let kis = std::env::var("TV_SOLVER").map_or(false, |v| v == "kissat");
        // TV_NOPROOF=1 (search runs only): no DRAT proof is written; an UNSAT answer is then reported as UNDECIDED (never as UNSAT)
        let nop = std::env::var("TV_NOPROOF").map_or(false, |v| v == "1");
        if nop { let o = if kis { std::process::Command::new("nice").args(["-n", "10", &format!("{}/kissat/build/kissat", tools()), "-q", &format!("--time={tl}"), &cnf]).output().unwrap() } else { std::process::Command::new("nice").args(["-n", "10", &format!("{}/cadical/build/cadical", tools()), "-q", "-t", &tl, &cnf]).output().unwrap() };
            let st = String::from_utf8_lossy(&o.stdout).to_string(); let ts = t0.elapsed().as_secs_f64();
            if st.lines().any(|l| l == "s SATISFIABLE") { let mut m = vec![false; self.nv as usize + 1];
                for l in st.lines().filter(|l| l.starts_with("v ")) { for x in l[2..].split_whitespace() { let x: isize = x.parse().unwrap(); if x > 0 { m[x as usize] = true } } }
                self.model = m; self.stats = format!("last call SAT (no proof mode): {} vars, {} clauses, {ts:.1}s", self.nv, self.cl.len()); return Some(true) }
            self.stats = format!("no proof mode: {} ({} vars, {} clauses, {ts:.1}s): UNDECIDED", if st.lines().any(|l| l == "s UNSATISFIABLE") { "solver says UNSAT, not certified" } else { "no answer" }, self.nv, self.cl.len()); eprintln!("{}", self.stats); return None }
        let o = if kis { std::process::Command::new("nice").args(["-n", "10", &format!("{}/kissat/build/kissat", tools()), "-q", "--no-binary", &format!("--time={tl}"), &cnf, &prf]).output().unwrap() }
            else { std::process::Command::new("nice").args(["-n", "10", &format!("{}/cadical/build/cadical", tools()), "-q", "--no-binary", "-t", &tl, &cnf, &prf]).output().unwrap() };
        let sname = if kis { "kissat" } else { "cadical" };
        let st = String::from_utf8_lossy(&o.stdout).to_string(); let ts = t0.elapsed().as_secs_f64();
        if st.lines().any(|l| l == "s SATISFIABLE") {
            let mut m = vec![false; self.nv as usize + 1];
            for l in st.lines().filter(|l| l.starts_with("v ")) { for x in l[2..].split_whitespace() { let x: isize = x.parse().unwrap(); if x > 0 { m[x as usize] = true } } }
            self.model = m; self.stats = format!("last call SAT: {} vars, {} clauses, {sname} {ts:.1}s", self.nv, self.cl.len()); let _ = std::fs::remove_file(&prf); return Some(true) }
        if !st.lines().any(|l| l == "s UNSATISFIABLE") { self.stats = format!("{sname} gave no answer ({} vars, {} clauses, {ts:.1}s): UNDECIDED", self.nv, self.cl.len()); eprintln!("{}", self.stats); return None }
        let psz = std::fs::metadata(&prf).map(|m| m.len()).unwrap_or(0);
        let t1 = std::time::Instant::now();
        let d = std::process::Command::new("nice").args(["-n", "10", &format!("{}/drat-trim/drat-trim", tools()), &cnf, &prf, "-t", "20000"]).output().unwrap();
        let ds = String::from_utf8_lossy(&d.stdout).to_string(); let td = t1.elapsed().as_secs_f64();
        let ver = ds.lines().any(|l| l.trim() == "s VERIFIED");
        self.stats = format!("CNF {} vars, {} clauses; {sname} UNSAT {ts:.1}s; DRAT proof {psz} bytes; drat-trim {td:.1}s: {}", self.nv, self.cl.len(), if ver { "s VERIFIED" } else { "NOT VERIFIED" });
        if !ver { eprintln!("{}\n{ds}", self.stats); return None }
        let _ = std::fs::remove_file(&prf);
        Some(false)
    }
    fn val(&self, var: usize) -> bool { if let Some(s) = &self.v { s.model().unwrap()[var].is_positive() } else { self.model[var + 1] } }
}

// ---- independent evaluation of a cell set (same routines as gcref) ----
fn simple(s: &HashSet<C>) -> bool {
    if s.is_empty() { return false }
    let (x0, x1) = (s.iter().map(|c| c.0).min().unwrap() - 1, s.iter().map(|c| c.0).max().unwrap() + 1);
    let (y0, y1) = (s.iter().map(|c| c.1).min().unwrap() - 1, s.iter().map(|c| c.1).max().unwrap() + 1);
    for x in x0..x1 { for y in y0..y1 { let (a, b, c, d) = (s.contains(&(x, y)), s.contains(&(x + 1, y)), s.contains(&(x, y + 1)), s.contains(&(x + 1, y + 1))); if a == d && b == c && a != b { return false } } }
    let flood = |start: C, inside: bool| { let mut seen = HashSet::new(); let mut st = vec![start]; seen.insert(start);
        while let Some(p) = st.pop() { for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if q.0 < x0 || q.0 > x1 || q.1 < y0 || q.1 > y1 { continue } if s.contains(&q) == inside && seen.insert(q) { st.push(q) } } } seen.len() };
    let total = ((x1 - x0 + 1) * (y1 - y0 + 1)) as usize;
    flood(*s.iter().next().unwrap(), true) == s.len() && flood((x0, y0), false) == total - s.len()
}
fn bpts(s: &HashSet<C>) -> HashSet<C> { let mut b = HashSet::new(); for &(x, y) in s { for (dx, dy) in [(0, 0), (1, 0), (0, 1), (1, 1)] { let p = (x + dx, y + dy);
    let n = [(-1, -1), (0, -1), (-1, 0), (0, 0)].iter().filter(|d| s.contains(&(p.0 + d.0, p.1 + d.1))).count(); if n < 4 { b.insert(p); } } } b }
fn imax(s: &HashSet<C>) -> i32 { let mut k = 0; loop { if !s.iter().any(|&(x, y)| (0..=k).all(|a| (0..=k).all(|b| s.contains(&(x + a, y + b))))) { return k } k += 1 } }
fn smax(b: &HashSet<C>) -> i32 { let mut m = 0; for &p in b { for &q in b { if p == q { continue } let v = (q.0 - p.0, q.1 - p.1); let l = v.0 * v.0 + v.1 * v.1; if l > m && b.contains(&(p.0 - v.1, p.1 + v.0)) && b.contains(&(q.0 - v.1, q.1 + v.0)) { m = l } } } m }
fn chordfree(s: &HashSet<C>) -> bool { let b = bpts(s); for &(x, y) in s { if s.contains(&(x, y + 1)) && b.contains(&(x, y + 1)) && b.contains(&(x + 1, y + 1)) { return false } if s.contains(&(x + 1, y)) && b.contains(&(x + 1, y)) && b.contains(&(x + 1, y + 1)) { return false } } true }
/// exact: is s a simple curve with i = k and no square with s^2 >= t
fn qualifies(s: &HashSet<C>, k: i32, t: i32) -> bool { simple(s) && imax(s) == k && smax(&bpts(s)) < t }

fn components(e: &Enc, g: &Vec<bool>, inside: bool) -> Vec<Vec<C>> {
    let (w, h) = (e.w, e.h); let mut seen = vec![false; (w * h) as usize]; let mut out = vec![];
    for y in 0..h { for x in 0..w { let i = (y * w + x) as usize; if g[i] != inside || seen[i] { continue }
        let mut comp = vec![]; let mut st = vec![(x, y)]; seen[i] = true;
        while let Some(p) = st.pop() { comp.push(p); for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if q.0 < 0 || q.1 < 0 || q.0 >= w || q.1 >= h { continue } let j = (q.1 * w + q.0) as usize; if g[j] == inside && !seen[j] { seen[j] = true; st.push(q) } } }
        out.push(comp) } }
    out
}
enum Res { Unsat(usize), Sat(HashSet<C>, usize), Undecided }
/// fixed: cells forced to the given set (for validation); None = free
/// at most m of the variables true (sequential counter); aux variables from *next on
fn atmost(x: &[isize], m: usize, next: &mut isize) -> Vec<Vec<isize>> {
    let n = x.len(); let mut cl = vec![];
    if m >= n { return cl }
    if m == 0 { return x.iter().map(|&v| vec![-v]).collect() }
    let base = *next; *next += ((n - 1) * m) as isize; let s = |i: usize, j: usize| base + (i * m + j) as isize;
    cl.push(vec![-x[0], s(0, 0)]); for j in 1..m { cl.push(vec![-s(0, j)]) }
    for i in 1..n - 1 { cl.push(vec![-x[i], s(i, 0)]); cl.push(vec![-s(i - 1, 0), s(i, 0)]);
        for j in 1..m { cl.push(vec![-x[i], -s(i - 1, j - 1), s(i, j)]); cl.push(vec![-s(i - 1, j), s(i, j)]) }
        cl.push(vec![-x[i], -s(i - 1, m - 1)]) }
    cl.push(vec![-x[n - 1], -s(n - 2, m - 1)]);
    cl
}
fn solve(e: &Enc, fixed: Option<&HashSet<C>>, verbose: bool) -> Res { solve_x(e, fixed, None, None, verbose) }
/// free: cells not fixed although `fixed` is given; cap: at most that many cells inside
fn solve_x(e: &Enc, fixed: Option<&HashSet<C>>, free: Option<&HashSet<C>>, cap: Option<usize>, verbose: bool) -> Res {
    let mut s = Back::new();
    for c in e.clauses() { s.add_clause(&lits(&c)) }
    let isfree = |x: i32, y: i32| fixed.is_none() || free.map_or(false, |f| f.contains(&(x, y)));
    if let Some(m) = cap { let mut vars = vec![]; let mut nfix = 0; for y in 0..e.h { for x in 0..e.w { if isfree(x, y) { vars.push(e.cell(x, y).unwrap()) } else if fixed.unwrap().contains(&(x, y)) { nfix += 1 } } }
        if nfix > m { return Res::Unsat(0) }
        let mut next = e.nbase() + e.positions().len() as isize; for c in atmost(&vars, m - nfix, &mut next) { s.add_clause(&lits(&c)) } }
    if let Some(f) = fixed { for y in 0..e.h { for x in 0..e.w { if isfree(x, y) { continue } let v = e.cell(x, y).unwrap(); s.add_clause(&lits(&[if f.contains(&(x, y)) { v } else { -v }])) } } }
    let (w, h) = (e.w, e.h); let mut cuts = 0usize; let t0 = std::time::Instant::now();
    loop {
        match s.solve() { None => return Res::Undecided, Some(false) => { if verbose && !s.stats.is_empty() { println!("  [proof] {}", s.stats) } return Res::Unsat(cuts) } _ => {} }
        let g: Vec<bool> = (0..(w * h) as usize).map(|i| s.val(i)).collect();
        let at = |x: i32, y: i32| x >= 0 && y >= 0 && x < w && y < h && g[(y * w + x) as usize];
        let border = |c: &Vec<C>| c.iter().any(|p| p.0 == 0 || p.1 == 0 || p.0 == w - 1 || p.1 == h - 1);
        let mut added = 0;
        // holes
        for hc in components(e, &g, false) { if border(&hc) { continue }
            let mut cl: Vec<isize> = hc.iter().map(|p| e.cell(p.0, p.1).unwrap()).collect(); let mut nb = HashSet::new();
            for p in &hc { for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if at(q.0, q.1) { nb.insert(q); } } }
            cl.extend(nb.iter().map(|q| -e.cell(q.0, q.1).unwrap())); s.add_clause(&lits(&cl)); added += 1 }
        // pieces
        let comps = components(e, &g, true);
        let has_block = |c: &Vec<C>| { let set: HashSet<C> = c.iter().copied().collect(); c.iter().any(|&(x, y)| (0..e.k).all(|a| (0..e.k).all(|b| set.contains(&(x + a, y + b))))) };
        let centre = ((w - e.k) / 2, (h - e.k) / 2);
        for c in &comps {
            if e.win { if border(c) || c.contains(&centre) { continue } }
            else { if comps.len() == 1 { continue }
                if has_block(c) { let set: HashSet<C> = c.iter().copied().collect();
                    let cons = cap.map_or(true, |m| set.len() <= m) && (0..h).all(|y| (0..w).all(|x| isfree(x, y) || fixed.unwrap().contains(&(x, y)) == set.contains(&(x, y))));
                    if cons && qualifies(&set, e.k, e.t) && (!e.chord || chordfree(&set)) { return Res::Sat(set, cuts) } } }
            let mut cl: Vec<isize> = c.iter().map(|p| -e.cell(p.0, p.1).unwrap()).collect(); let mut nb = HashSet::new();
            for p in c { for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] { let q = (p.0 + dx, p.1 + dy); if q.0 >= 0 && q.1 >= 0 && q.0 < w && q.1 < h && !at(q.0, q.1) { nb.insert(q); } } }
            cl.extend(nb.iter().map(|q| e.cell(q.0, q.1).unwrap())); s.add_clause(&lits(&cl)); added += 1 }
        if added == 0 { let set: HashSet<C> = (0..h).flat_map(|y| (0..w).map(move |x| (x, y))).filter(|p| at(p.0, p.1)).collect(); return Res::Sat(set, cuts) }
        cuts += added;
        if verbose && cuts % 200 < added { eprintln!("  ... {cuts} cuts, {:.0}s", t0.elapsed().as_secs_f64()) }
    }
}
fn show(e: &Enc, s: &HashSet<C>) { for y in (0..e.h).rev() { println!("    {}", (0..e.w).map(|x| if s.contains(&(x, y)) { '1' } else { '0' }).collect::<String>()) } }

/// brute force over all subsets of a w x h box: is there a simple curve with i = k, no square s^2 >= t
fn brute(w: i32, h: i32) -> HashSet<(i32, i32, bool, usize)> {
    let mut out = HashSet::new();
    for mask in 1u32..(1u32 << (w * h)) { let s: HashSet<C> = (0..w * h).filter(|j| mask >> j & 1 == 1).map(|j| (j % w, j / w)).collect();
        if simple(&s) { out.insert((imax(&s), smax(&bpts(&s)), chordfree(&s), s.len())); } }
    out
}
fn from_pts(path: &str) -> HashSet<C> { let t = std::fs::read_to_string(path).unwrap(); let p: Vec<C> = t.lines().filter(|l| !l.starts_with('#')).filter_map(|l| { let v: Vec<i32> = l.split_whitespace().filter_map(|s| s.parse().ok()).collect(); if v.len() == 2 { Some((v[0], v[1])) } else { None } }).collect();
    let m = p.len(); let (x0, y0) = (p.iter().map(|q| q.0).min().unwrap(), p.iter().map(|q| q.1).min().unwrap()); let mut s = HashSet::new();
    for y in 0..70 { for x in 0..70 { let cr = (0..m).filter(|&i| { let (a, b) = (p[i], p[(i + 1) % m]); a.0 == b.0 && a.0 - x0 > x && a.1.min(b.1) - y0 == y }).count(); if cr % 2 == 1 { s.insert((x, y)); } } } s }
fn validate() -> bool {
    let mut ok = true;
    // 1. SAT/UNSAT against brute force on small boxes, for thresholds where both answers occur
    let (mut nsat, mut nunsat) = (0, 0);
    for (w, h) in [(3, 3), (4, 3), (4, 4), (5, 3)] { let tab = brute(w, h); for k in 1..=3 { if k > w.min(h) { continue } for t in [1, 2, 4, 5, 8, 9, 10, 16, 17] { for chord in [false, true] { for cap in [None, Some((k * k) as usize), Some((k * k + 2) as usize), Some((k * k + 5) as usize)] { for allpos in [false, true] {
        let b = tab.iter().any(|&(i, s2, cf, n)| i == k && s2 < t && (cf || !chord) && cap.map_or(true, |m| n <= m));
        let e = Enc { w, h, k, t, win: false, chord, allpos , span: false, pin: None };
        let r = match solve_x(&e, None, None, cap, false) { Res::Sat(s, _) => { if !qualifies(&s, k, t) { println!("  [FAILED] box {w}x{h} k {k} T {t}: model does not qualify"); ok = false } true } Res::Unsat(_) => false, Res::Undecided => { ok = false; false } };
        if r != b { println!("  [FAILED] box {w}x{h} k {k} T {t}: sat {r} brute force {b}"); ok = false }
        if b { nsat += 1 } else { nunsat += 1 } } } } } } }
    println!("  [{}] box mode equals brute force over all cell sets on 4 small boxes, k 1..3, 9 thresholds, without and with the chord clauses, 4 cell caps, reduced and all block positions ({nsat} satisfiable, {nunsat} unsatisfiable cases)", if ok { "ok" } else { "FAILED" });
    // 1b. span mode against brute force: some simple shape of width exactly w touching row 0 with i = k, S^2 < t
    { let mut good = true; let (mut ns, mut nu) = (0, 0);
      for (w, h) in [(3, 3), (4, 3), (3, 4), (4, 4), (5, 3)] { let mut tab = HashSet::new();
        for mask in 1u32..(1u32 << (w * h)) { let s: HashSet<C> = (0..w * h).filter(|j| mask >> j & 1 == 1).map(|j| (j % w, j / w)).collect();
            let (x0, x1, y0) = (s.iter().map(|c| c.0).min().unwrap(), s.iter().map(|c| c.0).max().unwrap(), s.iter().map(|c| c.1).min().unwrap());
            if x0 == 0 && x1 == w - 1 && y0 == 0 && simple(&s) { tab.insert((imax(&s), smax(&bpts(&s)))); } }
        for k in 1..=3 { if k > w.min(h) { continue } for t in [1, 2, 4, 5, 8, 9, 10] {
            let b = tab.iter().any(|&(i, s2)| i == k && s2 < t);
            let r = match solve(&Enc { w, h, k, t, win: false, chord: false, allpos: false, span: true, pin: None }, None, false) { Res::Sat(s, _) => { if !qualifies(&s, k, t) { good = false } true } Res::Unsat(_) => false, Res::Undecided => { good = false; false } };
            if r != b { println!("  [FAILED] span {w}x{h} k {k} T {t}: sat {r} brute force {b}"); good = false } if b { ns += 1 } else { nu += 1 } } } }
      println!("  [{}] span mode equals brute force (shapes of width exactly w touching row 0) on 5 small boxes, k 1..3, 7 thresholds ({ns} satisfiable, {nu} unsatisfiable)", if good { "ok" } else { "FAILED" }); ok &= good; }
    // 1c. design mode (block pinned, all other cells free, cap): the OR over all pins equals brute force
    { let mut good = true; let (mut ns, mut nu) = (0, 0);
      for (w, h) in [(3, 3), (4, 3), (4, 4), (5, 3)] { let tab = brute(w, h); for k in 1..=3 { if k > w.min(h) { continue } for t in [1, 2, 4, 5, 8, 9, 10] { for chord in [false, true] { for cap in [(k * k) as usize, (k * k + 2) as usize, (k * k + 5) as usize] {
        let b = tab.iter().any(|&(i, s2, cf, n)| i == k && s2 < t && (cf || !chord) && n <= cap);
        let mut r = false;
        for by in 0..=h - k { for bx in 0..=w - k { if r { continue } let e = Enc { w, h, k, t, win: false, chord, allpos: true, span: false, pin: Some((bx, by)) };
            match design_solve(&e, cap, false) { Res::Sat(s, _) => { if !qualifies(&s, k, t) || s.len() > cap || (chord && !chordfree(&s)) { good = false } r = true } Res::Unsat(_) => {} Res::Undecided => good = false } } }
        if r != b { println!("  [FAILED] design {w}x{h} k {k} T {t} cap {cap}: sat {r} brute force {b}"); good = false } if b { ns += 1 } else { nu += 1 } } } } } }
      println!("  [{}] design mode (pinned block, cap): OR over all pins equals brute force on 4 small boxes, k 1..3, 7 thresholds, chord off/on, 3 caps ({ns} satisfiable, {nu} unsatisfiable)", if good { "ok" } else { "FAILED" }); ok &= good; }
    // 1d. design mode accepts the 214-cell violator with its block pinned (k 8, its bounding box, cap 214) and rejects cap 213 with all its cells fixed
    if let Ok(f) = std::env::var("TV_REC214") { let s = from_pts(&f); let (w, h) = (s.iter().map(|c| c.0).max().unwrap() + 1, s.iter().map(|c| c.1).max().unwrap() + 1);
        let (bx, by) = *s.iter().filter(|&&(x, y)| (0..8).all(|a| (0..8).all(|b| s.contains(&(x + a, y + b))))).min().unwrap();
        let e = Enc { w, h, k: 8, t: 32, win: false, chord: false, allpos: true, span: false, pin: Some((bx, by)) };
        let a1 = matches!(solve_x(&e, Some(&s), None, Some(214), false), Res::Sat(..)); let a2 = matches!(solve_x(&e, Some(&s), None, Some(213), false), Res::Unsat(_));
        println!("  [{}] 214-cell record: accepted with block pinned at ({bx}, {by}), cap 214; rejected with cap 213", if a1 && a2 { "ok" } else { "FAILED" }); ok &= a1 && a2; }
    // 2. known violators satisfy the encoding (cells fixed), in box mode and in window mode
    let dir = std::env::var("TV_RESULTS").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../results/").into());
    for (f, k, n) in [("gridall/devigili_curve.txt", 10, 319), ("tvcells/records/n227_i9.txt", 9, 227), ("tvcells/best_cells258.txt", 10, 258)] {
        let s = from_pts(&format!("{dir}{f}"));
        let (w, h) = (s.iter().map(|c| c.0).max().unwrap() + 1, s.iter().map(|c| c.1).max().unwrap() + 1);
        let t = (k * k + 1) / 2;
        let mut good = s.len() == n && qualifies(&s, k, t);
        // box mode needs the block in the symmetry-reduced position set: try the 8 images
        let mut any = false;
        for tr in 0..8 { let img: HashSet<C> = s.iter().map(|&(x, y)| { let (x, y, w2, h2) = if tr & 4 != 0 { (y, x, h, w) } else { (x, y, w, h) }; (if tr & 1 != 0 { w2 - 1 - x } else { x }, if tr & 2 != 0 { h2 - 1 - y } else { y }) }).collect();
            let (w2, h2) = if tr & 4 != 0 { (h, w) } else { (w, h) };
            if let Res::Sat(..) = solve(&Enc { w: w2, h: h2, k, t, win: false, chord: false, allpos: false , span: false, pin: None }, Some(&img), false) { any = true } }
        good &= any;
        let cf = chordfree(&s); let withc = matches!(solve(&Enc { w, h, k, t, win: false, chord: true, allpos: false , span: false, pin: None }, Some(&s), false), Res::Sat(..)) || matches!(solve(&Enc { w: h, h: w, k, t, win: false, chord: true, allpos: false , span: false, pin: None }, Some(&s.iter().map(|&(x, y)| (y, x)).collect()), false), Res::Sat(..));
        println!("      {f}: inner unit chords: {}", if cf { "none" } else { "present" });
        let _ = withc;
        // one cell less in the threshold: must become unsatisfiable (its largest square is then forbidden)
        let s2 = smax(&bpts(&s));
        if !matches!(solve(&Enc { w, h, k, t: s2, win: false, chord: false, allpos: false , span: false, pin: None }, Some(&s), false), Res::Unsat(_)) { good = false }
        // window mode: cut the shape to the window around its block
        let (bx, by) = *s.iter().find(|&&(x, y)| (0..k).all(|a| (0..k).all(|b| s.contains(&(x + a, y + b))))).unwrap();
        for r in [2, 4, 6] { let img: HashSet<C> = s.iter().map(|&(x, y)| (x - bx + r, y - by + r)).filter(|&(x, y)| x >= 0 && y >= 0 && x < k + 2 * r && y < k + 2 * r).collect();
            if !matches!(solve(&Enc { w: k + 2 * r, h: k + 2 * r, k, t, win: true, chord: false, allpos: false , span: false, pin: None }, Some(&img), false), Res::Sat(..)) { good = false } }
        println!("  [{}] {f}: {n} cells, i {k}, violator; accepted by the box encoding (some image) and by the window encoding (R 2, 4, 6); rejected with T = S^2 = {s2}", if good { "ok" } else { "FAILED" }); ok &= good;
    }
    // 3. window mode: k = 1 is unsatisfiable (the four corners of a maximal single cell are on the curve)
    let r1 = matches!(solve(&Enc { w: 5, h: 5, k: 1, t: 1, win: true, chord: false, allpos: false , span: false, pin: None }, None, false), Res::Unsat(_));
    println!("  [{}] window k 1 R 2: unsatisfiable", if r1 { "ok" } else { "FAILED" }); ok &= r1;
    ok
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    println!("VALIDATION (back end: {})", if std::env::var("TV_EXT").map_or(false, |v| v == "1") { if std::env::var("TV_SOLVER").map_or(false, |v| v == "kissat") { "external kissat, every UNSAT checked by drat-trim" } else { "external CaDiCaL, every UNSAT checked by drat-trim" } } else { "varisat" }); if std::env::var("TV_NOVAL").is_ok() { println!("VALIDATION SKIPPED (TV_NOVAL); see the validation run of the same build in the log") } else if !validate() { println!("VALIDATION FAILED"); std::process::exit(1) } else { println!("VALIDATION PASSED") }
    let p = |i: usize| a[i].parse::<i32>().unwrap();
    let t0 = std::time::Instant::now();
    let chord = std::env::var("TV_CHORD").map_or(true, |v| v != "0");
    println!("chord clauses (fewest-cell violator has no inner unit chord): {}", if chord { "on" } else { "off" });
    match a.get(1).map(|s| s.as_str()) {
        Some("box") => { let (k, w, h) = (p(2), p(3), p(4)); let t = if a.len() > 5 { p(5) } else { (k * k + 1) / 2 }; let e = Enc { w, h, k, t, win: false, chord, allpos: false , span: false, pin: None };
            match solve(&e, None, true) {
                Res::Unsat(c) => println!("box {w}x{h} k {k} T {t}: UNSATISFIABLE ({c} cuts, {:.1}s): no simple grid curve in the box has i = {k} and all lattice squares s^2 < {t}", t0.elapsed().as_secs_f64()),
                Res::Sat(s, c) => { let q = qualifies(&s, k, t); println!("box {w}x{h} k {k} T {t}: SATISFIABLE ({c} cuts, {:.1}s); cells {} i {} S^2 {}; independent evaluation: {}", t0.elapsed().as_secs_f64(), s.len(), imax(&s), smax(&bpts(&s)), if q { "qualifies" } else { "DOES NOT QUALIFY (error)" }); show(&e, &s) } Res::Undecided => println!("box {w}x{h} k {k} T {t}: UNDECIDED ({:.1}s)", t0.elapsed().as_secs_f64()) } }
        Some("span") => { let (k, w, h) = (p(2), p(3), p(4)); let t = (k * k + 1) / 2; let e = Enc { w, h, k, t, win: false, chord, allpos: false, span: true, pin: None };
            match solve(&e, None, true) {
                Res::Unsat(c) => println!("span {w}x{h} k {k} T {t}: UNSATISFIABLE ({c} cuts, {:.1}s): no simple grid curve of width exactly {w} and height at most {h} has i = {k} and all lattice squares s^2 < {t}", t0.elapsed().as_secs_f64()),
                Res::Sat(s, c) => { let q = qualifies(&s, k, t); println!("span {w}x{h} k {k} T {t}: SATISFIABLE ({c} cuts, {:.1}s); cells {} i {} S^2 {}; independent evaluation: {}", t0.elapsed().as_secs_f64(), s.len(), imax(&s), smax(&bpts(&s)), if q { "qualifies" } else { "DOES NOT QUALIFY (error)" }); show(&e, &s); if q { if let Ok(f) = std::env::var("TV_SAVE") { save(&s, &f) } } }
                Res::Undecided => println!("span {w}x{h} k {k} T {t}: UNDECIDED ({:.1}s)", t0.elapsed().as_secs_f64()) } }
        Some("win") => { let (k, r) = (p(2), p(3)); let t = if a.len() > 4 { p(4) } else { (k * k + 1) / 2 }; let e = Enc { w: k + 2 * r, h: k + 2 * r, k, t, win: true, chord, allpos: false , span: false, pin: None };
            match solve(&e, None, true) {
                Res::Unsat(c) => println!("window k {k} R {r} T {t}: UNSATISFIABLE ({c} cuts, {:.1}s): no grid curve with i = {k} has all lattice squares s^2 < {t}", t0.elapsed().as_secs_f64()),
                Res::Sat(s, c) => { println!("window k {k} R {r} T {t}: satisfiable ({c} cuts, {:.1}s), nothing proved; a local solution ({} cells in the window):", t0.elapsed().as_secs_f64(), s.len()); show(&e, &s) } Res::Undecided => println!("window k {k} R {r} T {t}: UNDECIDED") } }
        Some("design") => design_main(&a, chord),
        Some("anat") => anat(&a[2], p(3)),
        Some("lns") => { let k = p(3); lns(&a[2], k, p(4), p(5) as usize, if a.len() > 6 { p(6) } else { (k * k + 1) / 2 }) }
        _ => {}
    }
}
/// lns FILE K D CAP: all cells within L1 distance D of the boundary band of the curve are free,
/// every other cell is fixed as in the curve; at most CAP cells; i = K exactly.  No chord clauses
/// (the class is not closed under cutting).  UNSAT is exact for this class.
fn lns(path: &str, k: i32, d: i32, cap: usize, t: i32) {
    let s0 = from_pts(path); let m = d + 2;
    let s: HashSet<C> = s0.iter().map(|&(x, y)| (x + m, y + m)).collect();
    let (w, h) = (s.iter().map(|c| c.0).max().unwrap() + 1 + m, s.iter().map(|c| c.1).max().unwrap() + 1 + m);
    // TV_WIN="x0 y0 x1 y1" (coordinates of the curve file, inclusive): cells at distance 1..D from the band are free only inside this rectangle
    let win: Option<Vec<i32>> = std::env::var("TV_WIN").ok().map(|v| v.split_whitespace().map(|t| t.parse().unwrap()).collect());
    let (ox, oy) = (s0.iter().map(|c| c.0).min().unwrap(), s0.iter().map(|c| c.1).min().unwrap());
    let _ = (ox, oy);
    let inwin = |x: i32, y: i32| win.as_ref().map_or(true, |w| x - m >= w[0] && x - m <= w[2] && y - m >= w[1] && y - m <= w[3]);
    if let Some(w) = &win { println!("  window for the extra free cells: x {}..{}, y {}..{} (cell coordinates of the curve as read, before the margin)", w[0], w[2], w[1], w[3]) }
    let mut band = HashSet::new();
    for y in 0..h { for x in 0..w { for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] { if s.contains(&(x, y)) != s.contains(&(x + dx, y + dy)) { band.insert((x, y)); } } } }
    let free: HashSet<C> = (0..h).flat_map(|y| (0..w).map(move |x| (x, y))).filter(|&(x, y)| band.iter().any(|b| (b.0 - x).abs() + (b.1 - y).abs() <= d)).filter(|&(x, y)| band.contains(&(x, y)) || inwin(x, y)).collect();
    println!("lns {path}: {} cells, i {}, S^2 {}; band {} cells, free cells (L1 <= {d} from the band) {}; i = {k}, squares s^2 < {t}, at most {cap} cells", s.len(), imax(&s), smax(&bpts(&s)), band.len(), free.len());
    // the values of i possible at all: i >= the largest block of the fixed inside cells, i <= the largest block of fixed inside + free cells
    let fin: HashSet<C> = s.iter().copied().filter(|c| !free.contains(c)).collect(); let fany: HashSet<C> = fin.union(&free).copied().collect();
    println!("  i is forced into [{}, {}] (largest block of the fixed inside cells, of fixed inside plus free cells)", if fin.is_empty() { 0 } else { imax(&fin) }, imax(&fany));
    let e = Enc { w, h, k, t, win: false, chord: false, allpos: true , span: false, pin: None };
    let t0 = std::time::Instant::now();
    match solve_x(&e, Some(&s), Some(&free), Some(cap), true) {
        Res::Unsat(c) => println!("  UNSATISFIABLE ({c} cuts, {:.1}s): no simple grid curve with i = {k}, all lattice squares s^2 < {t} and at most {cap} cells agrees with the curve outside the free cells", t0.elapsed().as_secs_f64()),
        Res::Sat(r, c) => { let q = qualifies(&r, k, t); let diff = r.symmetric_difference(&s).count(); if std::env::var("TV_DEBUG").is_ok() { let mut d: Vec<_> = r.symmetric_difference(&s).collect(); d.sort(); println!("  diff cells {d:?}"); println!("  start:"); show(&e, &s) }
            println!("  SATISFIABLE ({c} cuts, {:.1}s): cells {} i {} S^2 {}, differs from the start in {diff} cells; independent evaluation: {}", t0.elapsed().as_secs_f64(), r.len(), imax(&r), smax(&bpts(&r)), if q && r.len() <= cap { "qualifies" } else { "DOES NOT QUALIFY (error)" }); show(&e, &r); if q && std::env::var("TV_SAVE").is_ok() { save(&r, &std::env::var("TV_SAVE").unwrap()) } } Res::Undecided => println!("  UNDECIDED ({:.1}s)", t0.elapsed().as_secs_f64()) }
}
/// write a cell set as a list of cells "x y" (one per line)
/// write the boundary of a cell set as its lattice points in counter-clockwise order (format of the records, read by `tverberg check`)
fn save(r: &HashSet<C>, path: &str) {
    let mut nx = std::collections::HashMap::new();
    for &(x, y) in r { if !r.contains(&(x, y - 1)) { nx.insert((x, y), (x + 1, y)); } if !r.contains(&(x + 1, y)) { nx.insert((x + 1, y), (x + 1, y + 1)); }
        if !r.contains(&(x, y + 1)) { nx.insert((x + 1, y + 1), (x, y + 1)); } if !r.contains(&(x - 1, y)) { nx.insert((x, y + 1), (x, y)); } }
    let start = *nx.keys().min().unwrap(); let mut p = start; let mut out = format!("# tvsat model, cells {}\n", r.len());
    loop { out += &format!("{} {}\n", p.0, p.1); p = nx[&p]; if p == start { break } }
    std::fs::write(path, out).unwrap(); println!("  saved boundary to {path}") }

/// design: the k-block pinned at e.pin is inside (fixed), every other cell of the box is free, at most cap cells
fn design_solve(e: &Enc, cap: usize, verbose: bool) -> Res {
    let (bx, by) = e.pin.unwrap(); let mut blk = HashSet::new(); for y in 0..e.k { for x in 0..e.k { blk.insert((bx + x, by + y)); } }
    let mut free = HashSet::new(); for y in 0..e.h { for x in 0..e.w { if !blk.contains(&(x, y)) { free.insert((x, y)); } } }
    // optional skeleton hints: TV_HINT="x y v; x y v; ..." (v 1 inside, 0 outside); a run with hints proves only the hinted class
    let mut fixed = blk.clone();
    if let Ok(hs) = std::env::var("TV_HINT") { for t in hs.split(';') { let v: Vec<i32> = t.split_whitespace().map(|q| q.parse().unwrap()).collect(); if v.len() == 3 { free.remove(&(v[0], v[1])); if v[2] == 1 { fixed.insert((v[0], v[1])); } } } if verbose { println!("  hints: {hs}") } }
    solve_x(e, Some(&fixed), Some(&free), Some(cap), verbose)
}
fn design_main(a: &[String], chord: bool) {
    let p = |i: usize| a[i].parse::<i32>().unwrap();
    let (k, w, h, bx, by, cap) = (p(2), p(3), p(4), p(5), p(6), p(7) as usize); let t = if a.len() > 8 { p(8) } else { (k * k + 1) / 2 };
    let e = Enc { w, h, k, t, win: false, chord, allpos: true, span: false, pin: Some((bx, by)) }; let t0 = std::time::Instant::now();
    println!("design {w}x{h} k {k} T {t} block at ({bx}, {by}) cap {cap}");
    match design_solve(&e, cap, true) {
        Res::Unsat(c) => println!("  UNSATISFIABLE ({c} cuts, {:.1}s): no simple grid curve in the {w}x{h} box with its {k}-block at ({bx}, {by}), i = {k}, all lattice squares s^2 < {t}, at most {cap} cells{}", t0.elapsed().as_secs_f64(), if chord { ", without inner unit chord" } else { "" }),
        Res::Sat(s, c) => { let q = qualifies(&s, k, t); println!("  SATISFIABLE ({c} cuts, {:.1}s): cells {} i {} S^2 {}; independent evaluation: {}", t0.elapsed().as_secs_f64(), s.len(), imax(&s), smax(&bpts(&s)), if q && s.len() <= cap { "qualifies" } else { "DOES NOT QUALIFY (error)" }); show(&e, &s); if q { if let Ok(f) = std::env::var("TV_SAVE") { save(&s, &f) } } }
        Res::Undecided => println!("  UNDECIDED ({:.1}s)", t0.elapsed().as_secs_f64()) }
}
/// anat FILE K: blocks, lattice squares with s^2 >= ceil(K^2/2) and block-boundary points that are interior
fn anat(path: &str, k: i32) {
    let s = from_pts(path); let b = bpts(&s); let t = (k * k + 1) / 2;
    let (w, h) = (s.iter().map(|c| c.0).max().unwrap() + 1, s.iter().map(|c| c.1).max().unwrap() + 1);
    println!("anat {path}: cells {} i {} S^2 {} box {w}x{h}", s.len(), imax(&s), smax(&b));
    let blocks: Vec<C> = { let mut v: Vec<C> = s.iter().copied().filter(|&(x, y)| (0..k).all(|a| (0..k).all(|c| s.contains(&(x + a, y + c))))).collect(); v.sort(); v };
    println!("  {k}-blocks at (lower-left cell): {blocks:?}");
    let mut sq = vec![]; for &p in &b { for &q in &b { let v = (q.0 - p.0, q.1 - p.1); if v.0 > 0 && v.1 >= 0 { let l = v.0 * v.0 + v.1 * v.1; if l >= 17 && b.contains(&(p.0 - v.1, p.1 + v.0)) && b.contains(&(q.0 - v.1, q.1 + v.0)) { sq.push((l, v, p)); } } } }
    sq.sort(); sq.reverse(); for (l, v, p) in &sq { println!("  square s^2 {l} vector {v:?} corner {p:?}") }
    for &(bx, by) in &blocks { let mut pts = vec![]; for j in 0..k { pts.push((bx + j, by)); pts.push((bx + k, by + j)); pts.push((bx + k - j, by + k)); pts.push((bx, by + k - j)); }
        let inner: Vec<C> = pts.iter().copied().filter(|p| !b.contains(p)).collect();
        println!("  block ({bx}, {by}): interior points on its boundary: {inner:?}") }
    for y in (0..h).rev() { println!("    {}", (0..w).map(|x| { let inb = blocks.iter().any(|&(bx, by)| x >= bx && x < bx + k && y >= by && y < by + k); if inb { 'B' } else if s.contains(&(x, y)) { '#' } else { '.' } }).collect::<String>()) }
    let _ = t;
}
