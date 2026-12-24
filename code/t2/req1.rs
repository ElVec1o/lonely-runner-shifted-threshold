// CHECK_1 (folder t2): exact feasible set A = {t: f(t) >= 1/M} of Poliakova's configuration; Theorem G / Lemma K test.
mod common; use common::*; use std::collections::BTreeSet;
fn case(label: &str, m: u64, scales: &[u64], var: Var, with_ml: bool) {
    let t0 = std::time::Instant::now();
    let (runs, rule) = build(m, scales, var);
    assert!(distinct(&runs), "velocities not distinct");
    let n = runs.len();
    let g = sweep(m, &runs, 2_000_000);
    let mut off = 0u64; let mut nonunit = 0u64; let mut fbad = 0u64; let mut aset: BTreeSet<u64> = BTreeSet::new();
    let mut zero_in = false; let mut one_in = false;
    for &(pn, pd) in &g.pts {
        if pn == pd && pd == 1 { one_in = true; continue; }
        if pn == 0 { zero_in = true; }
        // on grid a/(2M)?
        let num = 2 * m as i128 * pn as i128;
        if num % pd as i128 != 0 { off += 1; println!("   OFF-GRID POINT t={}/{}", pn, pd); continue; }
        let a = (num / pd as i128) as u64; aset.insert(a);
        if gcd(a, m) != 1 { nonunit += 1; }
        let (b, den) = f_at(m, &runs, pn as i128, pd as i128);
        if b * m as i128 != den { fbad += 1; println!("   f != 1/M at t={}/{}: {}/{}", pn, pd, b, den); }
    }
    let mut s = format!("[{}] M={} B={:?} n={} arcs={} | points={} intervals={} | offgrid={} nonunit_a={} f!=1/M:{} | t=0 in A:{} t=1 in A:{}",
        label, m, scales, n, g.arcs, g.n_pts, g.n_iv, off, nonunit, fbad, zero_in, one_in);
    if g.n_iv > 0 { let (lo, hi) = g.ivs[0]; let mid = (lo.0 as i128 * hi.1 as i128 + hi.0 as i128 * lo.1 as i128, 2 * lo.1 as i128 * hi.1 as i128);
        let (b, den) = f_at(m, &runs, mid.0, mid.1); s += &format!(" | first interval [{}/{},{}/{}] f(mid)={}/{}={:.6} vs 1/M={:.6}", lo.0, lo.1, hi.0, hi.1, b, den, b as f64 / den as f64, 1.0 / m as f64); }
    println!("{}", s);
    // kill formula (Lemma K) and set equality with grid \ killed
    if var == Var::Main {
        let mut grid: BTreeSet<u64> = BTreeSet::new(); let mut killed: BTreeSet<u64> = BTreeSet::new();
        for a in 0..2 * m { if gcd(a, m) != 1 { continue; } grid.insert(a);
            for &(v, sh) in &rule { let r = (2 * v * a + sh) % (4 * m); if r.min(4 * m - r) < 4 { killed.insert(a); break; } } }
        let pred: BTreeSet<u64> = grid.difference(&killed).cloned().collect();
        let ph = phi(m);
        println!("     kills(closed formula)={} (per application {:.2}) ; 2phi(M)={} ; predicted |A|=2phi-kills={} ; observed |A|={} ; set equality A == grid\\killed: {} ; M prime:{}",
            killed.len(), killed.len() as f64 / scales.len().max(1) as f64, 2 * ph, 2 * ph as usize - killed.len(), aset.len(), pred == aset, ph == m - 1);
    }
    if with_ml { let v: Vec<u64> = runs.iter().map(|r| r.0).collect(); let a: Vec<u64> = runs.iter().map(|r| r.1).collect();
        let (x, y) = ml_core(&v, &a, 4 * m); println!("     independent ML via candidate-peak routine (ml_core) = {}/{} = {:.8} ; 1/M={:.8}", x, y, x as f64 / y as f64, 1.0 / m as f64); }
    println!("     time {:.1}s", t0.elapsed().as_secs_f64());
}
fn main() {
    // self-test of the sweep: base {2,4,..,2K} must give exactly 2 phi(M) points, ML=1/M
    println!("== CHECK_1 ==");
    println!("-- positive control C3 (base only, B empty) --");
    for m in [101u64, 131, 201, 1009, 2003, 3001] { case("C3 base", m, &[], Var::Main, m <= 201); }
    println!("-- main cases (non-swap, full rule) --");
    for m in [101u64, 131, 201] { case("MAIN", m, &[1], Var::Main, true); }
    for m in [1009u64, 2003, 3001] {
        let adm = admissible(m);
        case("MAIN all", m, &adm, Var::Main, false);
        case("MAIN B={1}", m, &[1], Var::Main, false);
        case("MAIN first2", m, &adm[..2], Var::Main, false);
    }
    println!("-- control C1 (swap shifts of the two rephase groups) --");
    for m in [101u64, 131, 201, 1009] { case("C1 swap", m, &[1], Var::SwapShifts, m <= 201); }
    println!("-- control C2 (drop added runner 9b) --");
    for m in [101u64, 131, 201, 1009] { case("C2 drop9", m, &[1], Var::Drop9, m <= 201); }
    println!("-- extra: C1/C2 with all admissible scales at M=1009 --");
    let adm = admissible(1009); case("C1 swap all", 1009, &adm, Var::SwapShifts, false); case("C2 drop9 all", 1009, &adm, Var::Drop9, false);
    println!("== done ==");
}
