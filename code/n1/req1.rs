// CHECK_1 (folder n1): exact A = {t: f(t) >= 1/M} of Poliakova's family for EVEN and COMPOSITE M; Lemma K*, K0.
mod common; use common::*; use std::collections::BTreeSet;
static mut FAILS: u32 = 0; static mut CHECKS: u32 = 0;
fn chk(name: &str, ok: bool) { unsafe { CHECKS += 1; if !ok { FAILS += 1; } } println!("     CHECK {}: {}", name, if ok { "PASS" } else { "FAIL" }); }
fn case(label: &str, m: u64, scales: &[u64], var: Var, expect_kills: Option<&[u64]>, with_ml: bool, expect_pred: Option<usize>) {
    let t0 = std::time::Instant::now();
    let rule = rule_main(m, var);
    let (runs, apps) = build(m, scales, &rule);
    assert!(distinct(&runs), "velocities not distinct");
    let n = runs.len();
    let g = sweep(m, &runs, 4_000_000);
    let mut off = 0u64; let mut nonunit = 0u64; let mut fbad = 0u64; let mut aset: BTreeSet<u64> = BTreeSet::new();
    for &(pn, pd) in &g.pts {
        if pn == pd && pd == 1 { continue; }
        let num = 2 * m as i128 * pn as i128;
        if num % pd as i128 != 0 { off += 1; if off < 5 { println!("   OFF-GRID POINT t={}/{}", pn, pd); } continue; }
        let a = (num / pd as i128) as u64; aset.insert(a);
        if gcd(a, m) != 1 { nonunit += 1; }
        let (b, den) = f_at(m, &runs, pn as i128, pd as i128);
        if b * m as i128 != den { fbad += 1; }
    }
    println!("[{}] M={} B={:?} var={:?} n={} arcs={} | points={} intervals={} | offgrid={} nonunit_a={} f!=1/M:{} | |A|(grid pts)={}",
        label, m, scales, var, n, g.arcs, g.n_pts, g.n_iv, off, nonunit, fbad, aset.len());
    if g.n_iv > 0 { let (lo, hi) = g.ivs[0]; let mid = (lo.0 as i128 * hi.1 as i128 + hi.0 as i128 * lo.1 as i128, 2 * lo.1 as i128 * hi.1 as i128);
        let (b, den) = f_at(m, &runs, mid.0, mid.1); println!("     first interval [{}/{},{}/{}] f(mid)={:.6} vs 1/M={:.6}", lo.0, lo.1, hi.0, hi.1, b as f64 / den as f64, 1.0 / m as f64); }
    // formula (second route): direct evaluation of rule runners on the grid, per application
    let mut grid: Vec<u64> = vec![]; for a in 0..2 * m { if gcd(a, m) == 1 { grid.push(a); } }
    let mut killed: BTreeSet<u64> = BTreeSet::new(); let mut per: Vec<(u64, usize, usize)> = vec![]; let mut raw_total = 0usize;
    for (bi, ap) in apps.iter().enumerate() {
        let mut un: BTreeSet<u64> = BTreeSet::new(); let mut raw = 0usize;
        for &(v, sh) in ap { for &a in &grid { let r = (2 * v * a + sh) % (4 * m); if r.min(4 * m - r) < 4 { raw += 1; un.insert(a); killed.insert(a); } } }
        per.push((scales[bi], raw, un.len())); raw_total += raw; }
    let direct: BTreeSet<u64> = grid.iter().cloned().filter(|&a| { let (b, den) = f_at(m, &runs, a as i128, 2 * m as i128); b * m as i128 >= den }).collect();
    let predset: BTreeSet<u64> = grid.iter().cloned().filter(|a| !killed.contains(a)).collect();
    println!("     |G|=2phi={} ; kills(union)={} ; sum of raw per-app = {} ; predicted |A| = {} ; observed |A| = {} ; per-app (b,raw,union) = {:?}", grid.len(), killed.len(), raw_total, predset.len(), aset.len(), if per.len() > 12 { per[..12].to_vec() } else { per.clone() });
    if var == Var::Main {
        chk("P1 A finite (no interval), nonempty", g.n_iv == 0 && !aset.is_empty());
        chk("P1 f==1/M at every point of A", fbad == 0);
        chk("P2 zero off-grid points, all units", off == 0 && nonunit == 0);
        chk("P2 set equality A == G minus formula kill set", aset == predset);
        chk("P2' direct f(a/2M)>=1/M on G == A (third route)", direct == aset);
        let mut ok3 = true; for &(b, raw, _) in &per { let want = if gcd(b, m) == 1 { table(m) as usize } else { 0 }; if raw != want { ok3 = false; println!("     per-app MISMATCH b={} raw={} table={}", b, raw, want); } }
        chk("P3 per-application raw kill count == Lemma K*/K0 table", ok3);
        let ov: usize = per.iter().map(|p| p.1).sum::<usize>() - killed.len(); println!("     overlaps (sum raw - union) = {}", ov);
        let uo = per.iter().filter(|p| p.1 != p.2).count(); println!("     applications with internal overlap raw!=union: {}", uo);
        if let Some(e) = expect_kills { let ks: BTreeSet<u64> = e.iter().cloned().collect(); chk("exact predicted kill set matches", ks == killed); }
        if let Some(e) = expect_pred { chk(&format!("predicted |A| = {}", e), aset.len() == e); }
    } else { println!("     CONTROL: P1 {} ; P2 {}", if g.n_iv == 0 && !aset.is_empty() { "holds" } else { "FAILS (expected)" }, if off == 0 && aset == predset { "holds" } else { "FAILS (expected)" }); }
    if with_ml { let v: Vec<u64> = runs.iter().map(|r| r.0).collect(); let a: Vec<u64> = runs.iter().map(|r| r.1).collect();
        let (x, y) = ml_core(&v, &a, 4 * m); println!("     independent ML via candidate-peak routine = {}/{} = {:.8} ; 1/M = {:.8}", x, y, x as f64 / y as f64, 1.0 / m as f64);
        if var == Var::Main { chk("ML(candidate-peak) == 1/M", x * m == y); } }
    println!("     time {:.1}s", t0.elapsed().as_secs_f64());
}
fn main() {
    println!("== check N1-1 ==");
    println!("-- (a) even M, B={{1}} --");
    let e98 = [1u64, 99, 51, 149, 53, 151, 57, 155]; let e100 = [39u64, 61, 117, 183]; let e: [u64; 0] = [];
    case("a", 98, &[1], Var::Main, Some(&e98), true, Some(76));
    case("a", 100, &[1], Var::Main, Some(&e100), true, Some(76));
    case("a", 102, &[1], Var::Main, Some(&e), true, Some(64));
    for (m, p) in [(104u64, 92usize), (106, 96), (108, 72), (110, 72), (112, 92), (114, 72), (116, 108), (118, 108), (120, 64)] { case("a", m, &[1], Var::Main, None, true, Some(p)); }
    println!("-- (b) shared-factor scales (Lemma K0) --");
    for (m, b, p) in [(1000u64, 5u64, 800usize), (1005, 5, 1056), (1001, 7, 1440), (2005, 5, 3200)] { case("b", m, &[b], Var::Main, None, false, Some(p)); }
    println!("-- (c) mixed --");
    for (m, p) in [(1000u64, 792usize), (1002, 664), (1006, 980), (1024, 1012), (999, 1266)] { case("c", m, &[1, 5, 7], Var::Main, None, false, Some(p)); }
    case("c", 2005, &[1, 5, 7, 11, 13, 17, 19], Var::Main, None, false, Some(3080));
    println!("-- (d) full family --");
    for m in [2048u64, 2310, 3000, 3002, 3004, 3003] { let adm = admissible(m); case("d", m, &adm, Var::Main, None, false, None); }
    println!("-- controls --");
    for m in [100u64, 1006] { case("C1 swap", m, &[1], Var::Swap, None, m <= 120, None); }
    case("C2 drop9", 1024, &[1], Var::Drop9, None, false, None);
    for m in [100u64, 1000, 1024] { case("C3 base", m, &[], Var::Main, None, m <= 120, Some(2 * phi(m) as usize)); }
    unsafe { println!("== SUMMARY: {} checks, {} FAIL ==", CHECKS, FAILS); }
}
