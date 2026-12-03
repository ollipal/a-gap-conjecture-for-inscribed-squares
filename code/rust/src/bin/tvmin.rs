//! Exhaustive search for small grid curves violating Conjecture C of Pettersson, Tverberg and
//! Ostergard (DCG 51 (2014)): J a simple closed curve of unit grid edges, i(J) = side of the
//! largest k x k block of cells enclosed, S^2 = largest squared side of a square with its four
//! corners at lattice points of J.  Violation: 2 S^2 < i(J)^2.  Integer arithmetic only.
//!
//! Search for a fixed k (stratum): J encloses the block B = [0,k]^2 (cells (0..k)x(0..k)), and
//! no four lattice points of J form a square with 2 s^2 >= k^2.  Every violator with i(J) = k is
//! (after translation) such a curve, and every such curve is a violator (i(J) >= k > sqrt2 S).
//! The property "four points of J form a square with 2 s^2 >= k^2" is monotone along a partial
//! path, so a partial path is pruned as soon as it contains such a square.
//!
//! Rooting: let a >= 0 be largest with the vertical edge (-a,0)-(-a,1) on J (leftmost crossing
//! of the ray from cell (0,0) to the left).  The walk starts at (-a,0), first step up, and never
//! uses a vertical edge (x,0)-(x,1) with x < -a; it closes at (-a,0).  Enclosure of cell (0,0):
//! odd number of vertical edges (x,0)-(x,1), x <= 0.  Lattice points strictly inside B are
//! forbidden (no edge of J between two cells of B), so all of B is inside once (0,0) is.
//! Each curve enclosing B is found exactly once (fixed start, fixed first direction = one
//! orientation).  Bounds: number of edges <= E, optionally bounding box spans <= W (both axes).
//!
//!   tvmin validate
//!   tvmin count K E [W]          single thread, prints nodes and curves per length
//!   tvmin run K E W THREADS OUTDIR [SPLIT]   multi-threaded, checkpointed (resumes from OUTDIR)
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

type C = (i32, i32);
const G: i32 = 160;
const OFF: i32 = 64;
#[inline] fn ix(x: i32, y: i32) -> usize { ((x + OFF) * G + (y + OFF)) as usize }

#[derive(Clone)]
struct Cfg { k: i32, thr: i32, e: usize, w: i32, prune_sq: bool, mask: Option<HashSet<(C, C)>> }

struct Dfs<'a> {
    cfg: &'a Cfg,
    pos: Vec<i16>,      // index in path or -1
    blocked: Vec<bool>,
    path: Vec<C>,
    a: i32,
    nodes: u64,
    found: Vec<Vec<C>>,
    split: usize,
    prefixes: Vec<Vec<C>>,
    per_len: Vec<u64>,
    minx: Vec<i32>, maxx: Vec<i32>, miny: Vec<i32>, maxy: Vec<i32>,
}

impl<'a> Dfs<'a> {
    fn new(cfg: &'a Cfg) -> Self {
        let mut blocked = vec![false; (G * G) as usize];
        for x in 1..cfg.k { for y in 1..cfg.k { blocked[ix(x, y)] = true } }
        Dfs { cfg, pos: vec![-1; (G * G) as usize], blocked, path: Vec::new(), a: 0, nodes: 0, found: Vec::new(), split: 0, prefixes: Vec::new(),
              per_len: vec![0; cfg.e + 1], minx: vec![], maxx: vec![], miny: vec![], maxy: vec![] }
    }
    /// does adding v (not yet in path) complete a forbidden square with three path points?
    fn bad_square(&self, v: C) -> bool {
        if !self.cfg.prune_sq { return false }
        let k2 = self.cfg.thr;
        for &p in &self.path {
            let d = (p.0 - v.0, p.1 - v.1);
            if 2 * (d.0 * d.0 + d.1 * d.1) < k2 { continue }
            for r in [(-d.1, d.0), (d.1, -d.0)] {
                let (q1, q2) = ((p.0 + r.0, p.1 + r.1), (v.0 + r.0, v.1 + r.1));
                if self.on(q1) && self.on(q2) { return true }
            }
        }
        false
    }
    #[inline] fn on(&self, q: C) -> bool {
        q.0 > -OFF && q.0 < G - OFF && q.1 > -OFF && q.1 < G - OFF && self.pos[ix(q.0, q.1)] >= 0
    }
    fn edge_ok(&self, p: C, q: C) -> bool {
        // forbidden vertical edges on row 0 left of the root crossing
        if p.0 == q.0 && p.0 < -self.a && p.1.min(q.1) == 0 { return false }
        if let Some(m) = &self.cfg.mask { if !m.contains(&(p, q)) && !m.contains(&(q, p)) { return false } }
        true
    }
    fn push(&mut self, v: C) {
        let l = self.path.len();
        self.pos[ix(v.0, v.1)] = l as i16;
        let (a, b, c, d) = if l == 0 { (v.0, v.0, v.1, v.1) } else {
            (self.minx[l - 1].min(v.0), self.maxx[l - 1].max(v.0), self.miny[l - 1].min(v.1), self.maxy[l - 1].max(v.1)) };
        self.minx.push(a); self.maxx.push(b); self.miny.push(c); self.maxy.push(d);
        self.path.push(v);
    }
    fn pop(&mut self) {
        let v = self.path.pop().unwrap();
        self.pos[ix(v.0, v.1)] = -1;
        self.minx.pop(); self.maxx.pop(); self.miny.pop(); self.maxy.pop();
    }
    fn closed_ok(&self) -> bool {
        // enclosure of cell (0,0): parity of vertical edges (x,0)-(x,1), x <= 0
        let n = self.path.len();
        let mut cr = 0;
        for i in 0..n {
            let (p, q) = (self.path[i], self.path[(i + 1) % n]);
            if p.0 == q.0 && p.0 <= 0 && p.1.min(q.1) == 0 { cr += 1 }
        }
        cr % 2 == 1
    }
    fn rec(&mut self) {
        self.nodes += 1;
        let l = self.path.len();
        if self.split > 0 && l == self.split { self.prefixes.push(self.path.clone()); return }
        let v = self.path[l - 1];
        let s = self.path[0];
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
            let q = (v.0 + dx, v.1 + dy);
            if q == s {
                if l >= 4 && l <= self.cfg.e && self.edge_ok(v, q) && self.closed_ok() {
                    self.per_len[l] += 1;
                    if self.found.len() < 1000 { self.found.push(self.path.clone()) }
                }
                continue;
            }
            if q.0 <= -OFF + 1 || q.0 >= G - OFF - 1 || q.1 <= -OFF + 1 || q.1 >= G - OFF - 1 { continue }
            if self.pos[ix(q.0, q.1)] >= 0 || self.blocked[ix(q.0, q.1)] { continue }
            // remaining edges after stepping to q: need >= L1(q,s) more, total <= e
            let dist = ((q.0 - s.0).abs() + (q.1 - s.1).abs()) as usize;
            if l + dist > self.cfg.e { continue }
            if !self.edge_ok(v, q) { continue }
            let (nx0, nx1, ny0, ny1) = (self.minx[l - 1].min(q.0), self.maxx[l - 1].max(q.0), self.miny[l - 1].min(q.1), self.maxy[l - 1].max(q.1));
            if nx1 - nx0 > self.cfg.w || ny1 - ny0 > self.cfg.w { continue }
            // the closed curve encloses B, so its bounding box contains path and [0,k]^2; length >= 2(W+H)
            let (bw, bh) = (nx1.max(self.cfg.k) - nx0.min(0), ny1.max(self.cfg.k) - ny0.min(0));
            if (2 * (bw + bh)) as usize > self.cfg.e { continue }
            if self.bad_square(q) { continue }
            self.push(q);
            self.rec();
            self.pop();
        }
    }
}

// ------------------------------------------------------------ drivers
/// roots a = 0..=amax with 2(a+k)+2k <= e (width >= a+k, height >= k)
fn amax(cfg: &Cfg) -> i32 { let m = (cfg.e as i32 - 4 * cfg.k) / 2; m.min(cfg.w - cfg.k) }

fn start(d: &mut Dfs, a: i32) -> bool {
    d.a = a;
    let (s, t) = ((-a, 0), (-a, 1));
    if d.blocked[ix(s.0, s.1)] || d.blocked[ix(t.0, t.1)] { return false }
    d.push(s);
    d.push(t);
    true
}
fn finish(d: &mut Dfs) { d.pop(); d.pop(); }

/// whole search single-threaded: (nodes, curves per length, curves)
fn search(cfg: &Cfg) -> (u64, Vec<u64>, Vec<Vec<C>>) {
    let mut d = Dfs::new(cfg);
    for a in 0..=amax(cfg) { if start(&mut d, a) { d.rec(); finish(&mut d) } }
    (d.nodes, d.per_len.clone(), d.found.clone())
}

// ---------------------------------------------- independent exact routines for checking
fn lattice_squares(pts: &[C]) -> (usize, i64) {
    let set: HashSet<C> = pts.iter().copied().collect();
    let (mut n, mut best) = (0usize, 0i64);
    for i in 0..pts.len() { for j in 0..pts.len() { if i != j {
        let (p, q) = (pts[i], pts[j]);
        let v = (q.0 - p.0, q.1 - p.1);
        let r = (-v.1, v.0);
        if set.contains(&(q.0 + r.0, q.1 + r.1)) && set.contains(&(p.0 + r.0, p.1 + r.1)) {
            n += 1; best = best.max((v.0 * v.0 + v.1 * v.1) as i64);
        }
    } } }
    (n / 4, best) // each square is seen 4 times (ordered adjacent pairs in one rotation sense)
}
/// cells inside a closed unit-step curve (crossing parity), and whether the curve is simple
fn cells_inside(pts: &[C]) -> Option<Vec<C>> {
    let m = pts.len();
    if pts.iter().collect::<HashSet<_>>().len() != m { return None }
    for i in 0..m { let (p, q) = (pts[i], pts[(i + 1) % m]); if (p.0 - q.0).abs() + (p.1 - q.1).abs() != 1 { return None } }
    let (x0, x1) = (pts.iter().map(|p| p.0).min()?, pts.iter().map(|p| p.0).max()?);
    let (y0, y1) = (pts.iter().map(|p| p.1).min()?, pts.iter().map(|p| p.1).max()?);
    let mut cells = Vec::new();
    for y in y0..y1 { for x in x0..x1 {
        let cr = (0..m).filter(|&i| { let (p, q) = (pts[i], pts[(i + 1) % m]); p.0 == q.0 && p.0 > x && p.1.min(q.1) == y }).count();
        if cr % 2 == 1 { cells.push((x, y)) }
    } }
    Some(cells)
}
fn inner_brute(cells: &[C]) -> i64 {
    let set: HashSet<C> = cells.iter().copied().collect();
    let mut best = 0;
    for &(x, y) in cells {
        let mut k = 1;
        while (0..k).all(|a| (0..k).all(|b| set.contains(&(x + a, y + b)))) { k += 1 }
        best = best.max(k as i64 - 1);
    }
    best
}
/// full exact verdict on a curve: (cells, i, nsq, S^2, box w, box h, violates)
fn verdict(pts: &[C]) -> Option<(usize, i64, usize, i64, i32, i32, bool)> {
    let cells = cells_inside(pts)?;
    let i = inner_brute(&cells);
    let (n, s2) = lattice_squares(pts);
    let w = pts.iter().map(|p| p.0).max()? - pts.iter().map(|p| p.0).min()?;
    let h = pts.iter().map(|p| p.1).max()? - pts.iter().map(|p| p.1).min()?;
    Some((cells.len(), i, n, s2, w, h, 2 * s2 < i * i))
}

/// naive reference: all closed self-avoiding walks of length L from every start vertex in a
/// window, enclosing B = [0,k]^2 (all k*k cells inside by crossing parity), and (if sq) no
/// lattice square with 2 s^2 >= k^2; returns number of curves = walks / (2L).
fn naive(k: i32, l: usize, sq: bool) -> u64 { naive_t(k, k * k, l, sq) }
fn naive_t(k: i32, thr: i32, l: usize, sq: bool) -> u64 {
    fn walk(p: &mut Vec<C>, set: &mut HashSet<C>, l: usize, k: i32, thr: i32, sq: bool, cnt: &mut u64) {
        let v = *p.last().unwrap();
        for (dx, dy) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
            let q = (v.0 + dx, v.1 + dy);
            if q == p[0] && p.len() == l {
                let cells: HashSet<C> = cells_inside(p).unwrap().into_iter().collect();
                if (0..k).all(|x| (0..k).all(|y| cells.contains(&(x, y)))) {
                    if !sq || { let (_, s2) = lattice_squares(p); 2 * s2 < thr as i64 } { *cnt += 1 }
                }
                continue;
            }
            if p.len() >= l || set.contains(&q) { continue }
            let dist = ((q.0 - p[0].0).abs() + (q.1 - p[0].1).abs()) as usize;
            if p.len() + dist > l { continue }
            p.push(q); set.insert(q);
            walk(p, set, l, k, thr, sq, cnt);
            set.remove(&q); p.pop();
        }
    }
    let r = l as i32 / 2;
    let mut cnt = 0u64;
    for x in -r..=r + k { for y in -r..=r + k {
        let mut p = vec![(x, y)];
        let mut set: HashSet<C> = p.iter().copied().collect();
        walk(&mut p, &mut set, l, k, thr, sq, &mut cnt);
    } }
    assert!(cnt % (2 * l as u64) == 0);
    cnt / (2 * l as u64)
}

fn read_pts(path: &str) -> Vec<C> {
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| { let v: Vec<i32> = l.split_whitespace().map(|t| t.parse().unwrap()).collect(); (v[0], v[1]) }).collect()
}
fn same_curve(a: &[C], b: &[C]) -> bool { a.len() == b.len() && a.iter().collect::<HashSet<_>>() == b.iter().collect::<HashSet<_>>() }

fn validate(root: &str) -> bool {
    let mut ok = true;
    let mut chk = |name: &str, got: u64, want: u64| { let g = got == want; ok &= g;
        println!("  [{}] {name}: got {got}, expected {want}", if g { "ok" } else { "FAIL" }); };
    println!("VALIDATION (tvmin)");
    // 1. counting without square pruning, k = 1: polygons enclosing a fixed cell
    //    hand values: perimeter 4: 1 (unit square); 6: 4 (dominoes, 2 orientations x 2 positions);
    //    8: 22 (2x2: 4, I-tromino: 2x3, L-tromino: 4x3)
    let cfg = |k, e, sq| Cfg { k, thr: k * k, e, w: 1000, prune_sq: sq, mask: None };
    let (_, pl, _) = search(&cfg(1, 8, false));
    chk("k=1, no square pruning, length 4 (hand)", pl[4], 1);
    chk("k=1, no square pruning, length 6 (hand)", pl[6], 4);
    chk("k=1, no square pruning, length 8 (hand)", pl[8], 22);
    // 2. against the naive enumeration (all start vertices, both directions, / 2L)
    let (_, pl, _) = search(&cfg(1, 12, false));
    for l in [10, 12] { chk(&format!("k=1, no pruning, length {l} vs naive"), pl[l], naive(1, l, false)) }
    let (_, pl, _) = search(&cfg(2, 14, false));
    for l in [8, 10, 12, 14] { chk(&format!("k=2, no pruning, length {l} vs naive"), pl[l], naive(2, l, false)) }
    // 3. square pruning against naive filter by the independent lattice_squares
    for k in [2, 3] {
        let (_, pl, _) = search(&cfg(k, 14, true));
        for l in [8, 10, 12, 14] { chk(&format!("k={k}, square pruning, length {l} vs naive"), pl[l], naive(k, l, true)) }
    }
    // 3b. non-trivial counts: k = 2 with larger thresholds (forbid 2 s^2 >= thr)
    for thr in [9, 11, 17, 19] {
        let c = Cfg { k: 2, thr, e: 14, w: 1000, prune_sq: true, mask: None };
        let (_, pl, _) = search(&c);
        for l in [10, 12, 14] { chk(&format!("k=2, forbid 2s^2>={thr}, length {l} vs naive"), pl[l], naive_t(2, thr, l, true)) }
    }
    // 4. known curves: Devigili (114 points, 319 cells, 22x23, i=10, 8 squares, S^2=41) and 289-cell curve
    for (file, cells, m, nsq) in [("results/gridall/devigili_curve.txt", 319usize, 114usize, 8usize), ("results/tverberg/best_cells289.txt", 289, 120, 18)] {
        let pts = read_pts(&format!("{root}/{file}"));
        let v = verdict(&pts).unwrap();
        println!("  {file}: points {} cells {} i {} squares {} S^2 {} box {}x{} violates {}", pts.len(), v.0, v.1, v.2, v.3, v.4, v.5, v.6);
        chk("  points", pts.len() as u64, m as u64); chk("  cells", v.0 as u64, cells as u64); chk("  i(J)", v.1 as u64, 10);
        chk("  lattice squares", v.2 as u64, nsq as u64); chk("  S^2", v.3 as u64, 41); chk("  violates", v.6 as u64, 1);
        // the DFS restricted to the curve's edges must find it once per 10x10 block position
        let cset: HashSet<C> = cells_inside(&pts).unwrap().into_iter().collect();
        let mut nblk = 0u64; let mut nfound = 0u64; let mut allsame = true;
        let mut cl: Vec<&C> = cset.iter().collect(); cl.sort();
        for &&(bx, by) in &cl {
            if !(0..10).all(|x| (0..10).all(|y| cset.contains(&(bx + x, by + y)))) { continue }
            nblk += 1;
            let sh: Vec<C> = pts.iter().map(|p| (p.0 - bx, p.1 - by)).collect();
            let mut mask = HashSet::new();
            for i in 0..sh.len() { mask.insert((sh[i], sh[(i + 1) % sh.len()])); }
            let c = Cfg { k: 10, thr: 100, e: 130, w: 40, prune_sq: true, mask: Some(mask) };
            let (_, pl, f) = search(&c);
            nfound += pl.iter().sum::<u64>();
            allsame &= f.iter().all(|g| same_curve(g, &sh));
        }
        chk("  DFS (edges restricted to the curve, k=10) finds it once per 10x10 block", nfound, nblk);
        chk("  found curves equal the input", allsame as u64, 1);
        // and with k = 11 it must not be found (i(J) = 10, but squares are pruned at 2s^2 >= 121: S^2=41 passes;
        // the curve does not enclose an 11x11 block, so 0)
    }
    println!("VALIDATION {}", if ok { "PASSED" } else { "FAILED" });
    ok
}

fn count(k: i32, e: usize, w: i32) {
    let c = Cfg { k, thr: k * k, e, w, prune_sq: true, mask: None };
    let t = std::time::Instant::now();
    let (nodes, pl, f) = search(&c);
    let tot: u64 = pl.iter().sum();
    println!("count k={k} E<={e} W<={w}: nodes {nodes} curves {tot} time {:.2}s", t.elapsed().as_secs_f64());
    let s: Vec<String> = pl.iter().enumerate().filter(|(_, n)| **n > 0).map(|(l, n)| format!("{l}:{n}")).collect();
    println!("  curves per length: {}", s.join(" "));
    for g in f.iter().take(3) { println!("  example: {:?} verdict {:?}", g, verdict(g)) }
}

// ------------------------------------------------------------ parallel checkpointed run
fn run(k: i32, e: usize, w: i32, threads: usize, outdir: &str, split: usize) {
    std::fs::create_dir_all(outdir).unwrap();
    let cfg = Cfg { k, thr: k * k, e, w, prune_sq: true, mask: None };
    // tasks: prefixes of length `split`; short curves found while generating them are recorded
    let mut tasks: Vec<(i32, Vec<C>)> = Vec::new();
    let mut d = Dfs::new(&cfg);
    d.split = split;
    let mut pre_len = vec![0u64; e + 1];
    let mut pre_found = Vec::new();
    for a in 0..=amax(&cfg) {
        if start(&mut d, a) { d.rec(); finish(&mut d) }
        for p in d.prefixes.drain(..) { tasks.push((a, p)) }
    }
    for (l, n) in d.per_len.iter().enumerate() { pre_len[l] += n }
    pre_found.extend(d.found.drain(..));
    let tag = format!("k{k}_e{e}_w{w}_s{split}");
    let donef = format!("{outdir}/{tag}.done");
    let curvesf = format!("{outdir}/{tag}.curves");
    let mut done = vec![false; tasks.len()];
    let mut tot_nodes = d.nodes - tasks.len() as u64; // prefix leaves are counted again by their task
    let mut tot_len = pre_len.clone();
    if let Ok(s) = std::fs::read_to_string(&donef) {
        for line in s.lines() {
            let v: Vec<u64> = line.split_whitespace().map(|t| t.parse().unwrap()).collect();
            if v.len() < 2 { continue }
            done[v[0] as usize] = true; tot_nodes += v[1];
            for (l, n) in v[2..].chunks(2).map(|c| (c[0] as usize, c[1])) { tot_len[l] += n }
        }
    }
    let ndone0 = done.iter().filter(|&&b| b).count();
    println!("run {tag}: {} tasks, {} already done (resume), threads {threads}", tasks.len(), ndone0);
    if ndone0 == 0 { for f in &pre_found { report_curve(&curvesf, f) } }
    let todo: Vec<usize> = (0..tasks.len()).filter(|&i| !done[i]).collect();
    let next = Arc::new(AtomicUsize::new(0));
    let finished = Arc::new(AtomicUsize::new(ndone0));
    let nodes = Arc::new(AtomicU64::new(tot_nodes));
    let lens = Arc::new(Mutex::new(tot_len));
    let dlock = Arc::new(Mutex::new(()));
    let t0 = std::time::Instant::now();
    let ntasks = tasks.len();
    let tasks = Arc::new(tasks);
    let todo = Arc::new(todo);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            let (next, finished, nodes, lens, dlock, tasks, todo, cfg) = (next.clone(), finished.clone(), nodes.clone(), lens.clone(), dlock.clone(), tasks.clone(), todo.clone(), cfg.clone());
            let (donef, curvesf) = (donef.clone(), curvesf.clone());
            sc.spawn(move || {
                let mut d = Dfs::new(&cfg);
                loop {
                    let j = next.fetch_add(1, Ordering::SeqCst);
                    if j >= todo.len() { break }
                    let ti = todo[j];
                    let (a, ref pre) = tasks[ti];
                    d.a = a; d.nodes = 0; d.found.clear(); for x in d.per_len.iter_mut() { *x = 0 }
                    for &p in pre { d.push(p) }
                    d.rec();
                    for _ in 0..pre.len() { d.pop() }
                    let _g = dlock.lock().unwrap();
                    for f in &d.found { report_curve(&curvesf, f) }
                    let mut line = format!("{ti} {}", d.nodes);
                    { let mut lv = lens.lock().unwrap();
                      for (l, &n) in d.per_len.iter().enumerate() { if n > 0 { line += &format!(" {l} {n}"); lv[l] += n } } }
                    let mut fh = std::fs::OpenOptions::new().create(true).append(true).open(&donef).unwrap();
                    writeln!(fh, "{line}").unwrap();
                    let nd = nodes.fetch_add(d.nodes, Ordering::SeqCst) + d.nodes;
                    let fin = finished.fetch_add(1, Ordering::SeqCst) + 1;
                    if fin % 200 == 0 || fin == ntasks {
                        let c: u64 = lens.lock().unwrap().iter().sum();
                        println!("progress {fin}/{ntasks} tasks, nodes {nd}, violators {c}, {:.0}s", t0.elapsed().as_secs_f64());
                        std::io::stdout().flush().unwrap();
                    }
                }
            });
        }
    });
    let lv = lens.lock().unwrap();
    let c: u64 = lv.iter().sum();
    let s: Vec<String> = lv.iter().enumerate().filter(|(_, n)| **n > 0).map(|(l, n)| format!("{l}:{n}")).collect();
    println!("COMPLETE {tag}: exhaustive over all grid curves with <= {e} edges, box spans <= {w}, enclosing a {k}x{k} block, \
              no lattice square with 2s^2 >= {}: nodes {}, curves found {c} [{}]", k * k, nodes.load(Ordering::SeqCst), s.join(" "));
}
fn report_curve(path: &str, f: &[C]) {
    let v = verdict(f);
    let mut fh = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
    writeln!(fh, "# verdict (cells, i, nsq, S^2, w, h, violates) {:?}\n{}", v, f.iter().map(|p| format!("{} {}", p.0, p.1)).collect::<Vec<_>>().join(";")).unwrap();
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let root = std::env::var("TVMIN_ROOT").unwrap_or_else(|_| ".".into());
    match a.get(1).map(|s| s.as_str()) {
        Some("validate") => { validate(&root); }
        Some("count") => { if !validate(&root) { std::process::exit(1) }
            count(a[2].parse().unwrap(), a[3].parse().unwrap(), a.get(4).map_or(1000, |s| s.parse().unwrap())) }
        Some("count-nv") => count(a[2].parse().unwrap(), a[3].parse().unwrap(), a.get(4).map_or(1000, |s| s.parse().unwrap())),
        Some("run") => { if !validate(&root) { std::process::exit(1) }
            run(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), &a[6], a.get(7).map_or(14, |s| s.parse().unwrap())) }
        _ => eprintln!("usage: tvmin validate | count K E [W] | count-nv K E [W] | run K E W THREADS OUTDIR [SPLIT]"),
    }
}
