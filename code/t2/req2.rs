// CHECK_2 (folder t2): end-to-end test of Theorem S on Poliakova's anchor M=1009, B={1,5,7}. Exact i128 arithmetic.
mod common; use common::*; use std::collections::{BTreeSet, HashMap};
type F = (i128, i128);
fn flt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn fle(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn feq(a: F, b: F) -> bool { a.0 * b.1 == b.0 * a.1 }
fn fred(a: F) -> F { let g = gcd_i(a.0, a.1).max(1); (a.0 / g, a.1 / g) }
/// closed set [lo,hi] minus union of open arcs (s,e); returns closed gap pieces (lo,hi) (points have lo==hi)
fn gaps_in(lo: F, hi: F, arcs: &mut Vec<(F, F)>) -> Vec<(F, F)> {
    arcs.sort_unstable_by(|x, y| (x.0 .0 * y.0 .1).cmp(&(y.0 .0 * x.0 .1)));
    let mut out = vec![]; let mut fr = lo;
    for &(s, e) in arcs.iter() {
        if fle(fr, s) { if fle(fr, hi) { out.push((fr, if flt(hi, s) { hi } else { s })); } else { break; } }
        if flt(fr, e) { fr = e; }
    }
    if fle(fr, hi) { out.push((fr, hi)); }
    out
}
const M: i128 = 1009; const D: i128 = 2 * M; const LL: i128 = 15; const S: i128 = 32 * M * M * M;
/// anchor U runners (v, a/(4M)); allowed set at theta = P/S over x in [0,1]
fn anchor_gaps(u: &[Run], p: i128) -> Vec<(F, F)> {
    let mut arcs: Vec<(F, F)> = vec![];
    for &(v, a) in u { let v = v as i128; let a = a as i128;
        for k in 0..=v { let sn = S * k - 8 * M * M * a - p; let en = sn + 2 * p; let den = S * v; if en <= 0 || sn >= den { continue; } arcs.push(((sn, den), (en, den))); } }
    gaps_in((0, 1), (1, 1), &mut arcs).into_iter().map(|(a, b)| (fred(a), fred(b))).collect()
}
#[derive(Clone, Copy, PartialEq, Debug)] enum Cfg { Main, C1, C2, C3, C3b }
/// runner descriptor: speed w, shift sn/sd
type Rn = (i128, i128, i128);
fn units(q: i128) -> Vec<i128> { (1..).filter(|&c| gcd_i(c, q) == 1).take(3).collect() }
fn gadget(cfg: Cfg, rho: i128, q: i128, j: usize) -> Rn {
    let mut c = units(q)[j]; if cfg == Cfg::C3 && q == 15 { c *= 3; } if cfg == Cfg::C3b && q == 15 { c *= 5; }
    let w = if cfg == Cfg::C1 { c * LL / q } else { c * D * LL / q };
    if cfg == Cfg::C2 { (w, (1 - 3 * c * rho).rem_euclid(3 * q), 3 * q) } else { (w, (-c * rho).rem_euclid(q), q) }
}
fn pad(j: i128) -> Rn { (D * LL * j, 1, 2) }
fn runner_arcs(r: Rn, lo: F, hi: F, p: i128) -> Vec<(F, F)> {
    let (w, sn, sd) = r;
    let k0 = (w * lo.0 * sd + sn * lo.1).div_euclid(lo.1 * sd) - 1; let k1 = (w * hi.0 * sd + sn * hi.1).div_euclid(hi.1 * sd) + 1;
    assert!(k1 - k0 < 1000);
    let mut out = vec![];
    for k in k0..=k1 { let base = S * (k * sd - sn); let den = S * sd * w; let s = (base - p * sd, den); let e = (base + p * sd, den);
        if flt(s, hi) && flt(lo, e) { out.push((s, e)); } }
    out
}
fn covers(sys: &[(i128, i128)]) -> bool { (0..15).all(|y| sys.iter().any(|&(r, q)| y % q == r)) }

fn main() {
    let t0 = std::time::Instant::now();
    let (u, _) = build(M as u64, &[1, 5, 7], Var::Main); assert_eq!(u.len(), 1005); assert!(distinct(&u));
    println!("== CHECK_2 == anchor M={} B={{1,5,7}} |U|={} D={} L={}", M, u.len(), D, LL);
    // anchor: ML(U) = 1/M exactly?
    let g_plus = anchor_gaps(&u, 32 * M * M + 1);
    let g_pt = anchor_gaps(&u, 32 * M * M);
    let gam = 32 * M * M - 1; // theta' = 1/M - g, g = 1/(32 M^3)
    let g_lo = anchor_gaps(&u, gam);
    let npt_pts = g_pt.iter().filter(|g| feq(g.0, g.1)).count();
    println!("anchor A_U(1/M+g): {} gaps (empty => ML(U) <= 1/M) ; A_U(1/M): {} gaps of which {} points ; A_U(1/M-g): {} gaps, {} points  [{:.1}s]",
        g_plus.len(), g_pt.len(), npt_pts, g_lo.len(), g_lo.iter().filter(|g| feq(g.0, g.1)).count(), t0.elapsed().as_secs_f64());
    let mut maxw: F = (0, 1); for g in &g_lo { let w = (g.1 .0 * g.0 .1 - g.0 .0 * g.1 .1, g.1 .1 * g.0 .1); if flt(maxw, w) { maxw = w; } }
    println!("anchor: widest gap of A_U(1/M-g) = {}/{} = {:.3e} (g = {:.3e})", maxw.0, maxw.1, maxw.0 as f64 / maxw.1 as f64, 1.0 / (32.0 * (M as f64).powi(3)));
    // grid points
    let mut apts: Vec<(i128, F)> = vec![]; // (a, x)
    for g in &g_pt { assert!(feq(g.0, g.1)); let x = g.0; if x.0 == x.1 { continue; } let a = D * x.0; assert!(a % x.1 == 0, "OFF-GRID anchor point"); apts.push((a / x.1, x)); }
    println!("anchor grid points |A_U| = {} (CHECK_1 value for M=1009,B=all: 1956)", apts.len());
    // lifted windows
    let lift = |x: F, m: i128| -> F { (x.0 + m * x.1, x.1 * LL) };
    let mut win_pt: Vec<(F, F, i128, i128)> = vec![]; // (lo,hi,a,m)
    for &(a, x) in &apts { for m in 0..LL { let t = lift(x, m); win_pt.push((t, t, a, m)); } }
    let mut win_lo: Vec<(F, F)> = vec![];
    for g in &g_lo { if g.0 .0 == g.0 .1 && g.0 .0 != 0 { continue; } if feq(g.0, (1, 1)) { continue; } for m in 0..LL { win_lo.push((lift(g.0, m), lift(g.1, m))); } }
    println!("lifted windows: points {} ; theta' windows {}", win_pt.len(), win_lo.len());
    // direct independent sweep on the lifted anchor L*U at theta=1/M (15.1M arcs)
    {
        let lu: Vec<Run> = u.iter().map(|&(v, a)| (v * LL as u64, a)).collect();
        let gd = sweep(M as u64, &lu, 2_000_000);
        let direct: BTreeSet<F> = gd.pts.iter().filter(|p| !(p.0 == p.1)).map(|p| (p.0 as i128, p.1 as i128)).collect();
        let lifted: BTreeSet<F> = win_pt.iter().map(|w| fred(w.0)).collect();
        println!("DIRECT sweep of L*U (arcs={}): points {} intervals {} ; equals lift of A_U: {} ; [{:.1}s]", gd.arcs, gd.n_pts, gd.n_iv, direct == lifted && gd.n_iv == 0, t0.elapsed().as_secs_f64());
    }
    // systems
    let mut classes: Vec<(i128, i128)> = vec![]; for q in [3i128, 5, 15] { for r in 0..q { classes.push((r, q)); } }
    let mut systems: Vec<Vec<(i128, i128)>> = vec![];
    let nc = classes.len();
    for i in 0..nc { systems.push(vec![classes[i]]); for j in i + 1..nc { systems.push(vec![classes[i], classes[j]]); for l in j + 1..nc { systems.push(vec![classes[i], classes[j], classes[l]]); } } }
    let ncov = systems.iter().filter(|s| covers(s)).count();
    println!("systems enumerated: {} ; covering: {} ; non-covering: {}", systems.len(), ncov, systems.len() - ncov);
    for s in systems.iter().filter(|s| covers(s)) { println!("   covering system: {:?}", s); }
    println!("   NOTE: the covering system has three classes mod 3; only 2 units in [1,3), so the literal 'c in [1,Q) distinct' is impossible; c = j-th positive integer coprime to Q (1,2,4 for Q=3).");

    for cfg in [Cfg::Main, Cfg::C1, Cfg::C2, Cfg::C3, Cfg::C3b] {
        let tc = std::time::Instant::now();
        // runner table + caches
        let mut idx: HashMap<(i128, i128, usize, i128), usize> = HashMap::new(); // (rho,q,j) or pad
        let mut table: Vec<Rn> = vec![]; let mut cache_pt: Vec<Vec<Vec<(F, F)>>> = vec![]; let mut cache_lo: Vec<Vec<Vec<(F, F)>>> = vec![];
        let mut get = |key: (i128, i128, usize, i128), rn: Rn, table: &mut Vec<Rn>, cpt: &mut Vec<Vec<Vec<(F, F)>>>, clo: &mut Vec<Vec<Vec<(F, F)>>>| -> usize {
            if let Some(&i) = idx.get(&key) { return i; }
            let i = table.len(); table.push(rn);
            cpt.push(win_pt.iter().map(|w| runner_arcs(rn, w.0, w.1, 32 * M * M)).collect());
            clo.push(win_lo.iter().map(|w| runner_arcs(rn, w.0, w.1, gam)).collect());
            idx.insert(key, i); i };
        // per-system results
        let mut dup_speed_systems = 0usize;
        let (mut nc_ok, mut nc_empty, nc_noprime) = (0, 0, 0); let (mut cv_pt_alive, mut cv_lo_alive) = (0, 0);
        let (mut nc_lo_empty, mut p3_ok, mut p3_bad) = (0usize, 0usize, 0usize);
        let mut first_bad: Vec<String> = vec![];
        let mut sys_runners: Vec<Vec<usize>> = vec![];
        for sys in &systems {
            let mut rs = vec![]; let mut cnt: HashMap<i128, usize> = HashMap::new();
            let mut sorted = sys.clone(); sorted.sort_by_key(|&(r, q)| (q, r));
            for &(rho, q) in &sorted { let j = *cnt.entry(q).or_insert(0); *cnt.get_mut(&q).unwrap() += 1;
                let rn = gadget(cfg, rho, q, j); rs.push(get((rho, q, j, 0), rn, &mut table, &mut cache_pt, &mut cache_lo)); }
            for j in 1..=(3 - sys.len() as i128) { rs.push(get((0, 0, 0, j), pad(j), &mut table, &mut cache_pt, &mut cache_lo)); }
            let mut sp: Vec<i128> = rs.iter().map(|&i| table[i].0).collect(); sp.sort(); sp.dedup();
            if sp.len() < 3 || u.iter().any(|&(v, _)| sp.contains(&(v as i128 * LL))) { dup_speed_systems += 1; }
            sys_runners.push(rs);
        }
        println!("-- config {:?}: runner table {} entries, caches built [{:.1}s]; systems with a repeated speed (incl. clash with anchor): {}", cfg, table.len(), tc.elapsed().as_secs_f64(), dup_speed_systems);
        for (si, sys) in systems.iter().enumerate() {
            let rs = &sys_runners[si]; let cov = covers(sys);
            let alive = |cache: &Vec<Vec<Vec<(F, F)>>>, wins: &Vec<(F, F)>, wi: usize| -> bool {
                let mut arcs: Vec<(F, F)> = vec![]; for &r in rs { arcs.extend_from_slice(&cache[r][wi]); }
                if arcs.is_empty() { return true; }
                !gaps_in(wins[wi].0, wins[wi].1, &mut arcs).is_empty() };
            let wp: Vec<(F, F)> = win_pt.iter().map(|w| (w.0, w.1)).collect();
            let mut alive_pt: Vec<usize> = vec![]; for wi in 0..win_pt.len() { if alive(&cache_pt, &wp, wi) { alive_pt.push(wi); } }
            let mut n_lo = 0usize; for wi in 0..win_lo.len() { if alive(&cache_lo, &win_lo, wi) { n_lo += 1; } }
            if !cov { if alive_pt.is_empty() { nc_empty += 1; } else { nc_ok += 1; } if n_lo == 0 { nc_lo_empty += 1; } }
            else { if !alive_pt.is_empty() { cv_pt_alive += 1; } if n_lo > 0 { cv_lo_alive += 1; } }
            if cfg == Cfg::Main && !cov {
                // P3: alive set == {(a,m): a in A_U, (a+D m) mod 15 not in a class of S}
                let pred: BTreeSet<usize> = win_pt.iter().enumerate().filter(|(_, w)| { let y = (w.2 + D * w.3).rem_euclid(15); !sys.iter().any(|&(r, q)| y % q == r) }).map(|(i, _)| i).collect();
                let got: BTreeSet<usize> = alive_pt.iter().cloned().collect();
                if pred == got { p3_ok += 1; } else { p3_bad += 1; if first_bad.len() < 3 { first_bad.push(format!("P3 mismatch system {:?}: predicted {} alive {}", sys, pred.len(), got.len())); } }
            }
            if cov && (!alive_pt.is_empty() || n_lo > 0) && first_bad.len() < 6 { first_bad.push(format!("covering system {:?} alive: points@1/M={} windows@1/M-g={}", sys, alive_pt.len(), n_lo)); }
            if !cov && alive_pt.is_empty() && first_bad.len() < 6 { first_bad.push(format!("non-covering system {:?}: A(1/M) EMPTY (max f_V < 1/M)", sys)); }
        }
        println!("   non-covering: A(1/M) nonempty {} / empty {} ; A(1/M-g) empty {} ; covering: A(1/M) nonempty {} , A(1/M-g) nonempty {} (of {} covering)", nc_ok, nc_empty, nc_lo_empty, cv_pt_alive, cv_lo_alive, ncov);
        if cfg == Cfg::Main { println!("   P3 (alive set == lift minus classes) true for {} non-covering systems, false for {}", p3_ok, p3_bad); }
        for s in &first_bad { println!("   {}", s); }
        let _ = (nc_noprime,);
        println!("   config time {:.1}s", tc.elapsed().as_secs_f64());
    }
    // independent exact f_V spot check on ~25 systems (full runner set), all lifted candidate points + 1000 random rationals
    println!("-- independent full-runner exact evaluation of f_V --");
    let mut rng: u64 = 20261225; let mut next = || { rng = rng.wrapping_add(0x9E3779B97F4A7C15); let mut z = rng; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) };
    let mut classes2: Vec<(i128, i128)> = vec![]; for q in [3i128, 5, 15] { for r in 0..q { classes2.push((r, q)); } }
    let mut picks: Vec<Vec<(i128, i128)>> = vec![vec![(0, 3), (1, 3), (2, 3)]];
    while picks.len() < 25 { let sz = 1 + (next() % 3) as usize; let mut s: Vec<(i128, i128)> = vec![]; while s.len() < sz { let c = classes2[(next() % 23) as usize]; if !s.contains(&c) { s.push(c); } } picks.push(s); }
    let fv = |full: &Vec<Rn>, n: i128, d: i128| -> F { // exact f_V(n/d) as fraction
        let mut best: F = (1, 2);
        for &(w, sn, sd) in full { let den = d * sd; let r = (w * n * sd + sn * d).rem_euclid(den); let x = (r.min(den - r), den); if flt(x, best) { best = x; } } best };
    for sys in &picks {
        let mut sorted = sys.clone(); sorted.sort_by_key(|&(r, q)| (q, r)); let mut cnt: HashMap<i128, usize> = HashMap::new();
        let mut full: Vec<Rn> = u.iter().map(|&(v, a)| (v as i128 * LL, a as i128, 4 * M)).collect();
        for &(rho, q) in &sorted { let j = *cnt.entry(q).or_insert(0); *cnt.get_mut(&q).unwrap() += 1; full.push(gadget(Cfg::Main, rho, q, j)); }
        for j in 1..=(3 - sys.len() as i128) { full.push(pad(j)); }
        assert_eq!(full.len() as i128, M - 1);
        let mut npts = 0; let mut mx: F = (0, 1); let thr: F = (1, M);
        for w in &win_pt { let t = fred(w.0); let f = fv(&full, t.0, t.1); if feq(f, thr) { npts += 1; } if flt(mx, f) { mx = f; } }
        let mut rmax: F = (0, 1); for _ in 0..1000 { let q = 1 + (next() % 2_000_000) as i128; let p = (next() % q as u64) as i128; let f = fv(&full, p, q); if flt(rmax, f) { rmax = f; } }
        println!("   system {:?} covering={} : f_V==1/M at {} of {} lifted candidates (predicted by class rule: {}) ; max f_V over candidates {}/{} (1/M = 1/{}) ; max over 1000 random rationals {:.3e} (<=1/M: {})",
            sys, covers(sys), npts, win_pt.len(), win_pt.iter().filter(|w| { let y = (w.2 + D * w.3).rem_euclid(15); !sys.iter().any(|&(r, q)| y % q == r) }).count(), mx.0, mx.1, M, rmax.0 as f64 / rmax.1 as f64, fle(rmax, thr));
    }
    println!("== total time {:.1}s ==", t0.elapsed().as_secs_f64());
}
