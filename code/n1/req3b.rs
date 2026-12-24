// CHECK_3 Part B (folder n1): Poliakova Table 1 row "19 -> 17", transcribed from the PDF page 6 (checked against the text extraction: identical).
mod common; use common::*; use std::collections::BTreeSet;
fn rule_1917(m: u64, drop135: bool) -> Rule {
    let fm = 4 * m; let mid = 2 * (m + 1) % fm; let neg = fm - 4; let neg2 = fm - 8; let q1 = (m + 1) % fm; let q3 = (3 * m + 1) % fm;
    let mut reph = vec![]; for x in [12u64, 24, 48, 60, 96, 108, 120] { reph.push((x, mid)); } for x in [16u64, 64, 80] { reph.push((x, neg)); } reph.push((216, neg2));
    let mut add = vec![]; for x in [3u64, 9, 27] { add.push((x, q1)); } for x in [15u64, 45, 135] { if drop135 && x == 135 { continue; } add.push((x, q3)); }
    Rule { removed: vec![8, 32, 36, 40, 72, 180, 192, 240], reph, add }
}
fn adm(m: u64) -> Vec<u64> { (1..).take_while(|&b| 240 * b <= 2 * (m - 1)).filter(|&b| gcd(b, 30) == 1).collect() }
fn case(label: &str, m: u64, scales: &[u64], drop135: bool) -> (bool, bool, bool) {
    let t0 = std::time::Instant::now();
    let rule = rule_1917(m, drop135); let (runs, _apps) = build(m, scales, &rule); assert!(distinct(&runs), "velocities not distinct");
    let g = sweep(m, &runs, 4_000_000);
    let (mut off, mut nonunit, mut fbad, mut on) = (0u64, 0u64, 0u64, 0u64); let mut ex: Vec<String> = vec![];
    for &(pn, pd) in &g.pts { if pn == pd && pd == 1 { continue; }
        let (b, den) = f_at(m, &runs, pn as i128, pd as i128); if b * m as i128 != den { fbad += 1; }
        let num = 2 * m as i128 * pn as i128;
        if num % pd as i128 != 0 { off += 1; if ex.len() < 3 { ex.push(format!("{}/{} (f={:.6})", pn, pd, b as f64 / den as f64)); } continue; }
        let a = (num / pd as i128) as u64; on += 1; if gcd(a, m) != 1 { nonunit += 1; } }
    let mut ivs = String::new(); if g.n_iv > 0 { let (lo, hi) = g.ivs[0]; let mid = (lo.0 as i128 * hi.1 as i128 + hi.0 as i128 * lo.1 as i128, 2 * lo.1 as i128 * hi.1 as i128); let (b, den) = f_at(m, &runs, mid.0, mid.1); ivs = format!(" first interval [{}/{},{}/{}] f(mid)={:.6} > 1/M={:.6}", lo.0, lo.1, hi.0, hi.1, b as f64 / den as f64, 1.0 / m as f64); }
    let pb1 = g.n_iv == 0 && fbad == 0; let pb3 = g.n_pts + g.n_iv > 0; let pb2 = off == 0 && nonunit == 0;
    println!("[{}] M={} |B|={} B={:?} n={} arcs={} | A: points={} intervals={} | on-grid pts={} off-grid={} nonunit={} f!=1/M:{} | PB1(delta-cover, no f>1/M) {} PB2(grid) {} PB3(A nonempty) {} |2phi={} {}",
        label, m, scales.len(), if scales.len() > 6 { scales[..6].to_vec() } else { scales.to_vec() }, runs.len(), g.arcs, g.n_pts, g.n_iv, on, off, nonunit, fbad, pb1, pb2, pb3, 2 * phi(m), ivs);
    for e in &ex { println!("     off-grid point t={}", e); }
    println!("     time {:.1}s", t0.elapsed().as_secs_f64());
    (pb1, pb2, pb3)
}
fn main() {
    println!("== check N1-3 Part B: 19->17 rule ==");
    println!("rule check: R={:?} reph(12,24,48,60,96,108,120 -> (1+d)/2; 16,64,80 -> -d; 216 -> -2d) add(3,9,27 -> (1+d)/4; 15,45,135 -> (3+d)/4); admissible: gcd(b,30)=1, 240b <= 2(M-1)", rule_1917(121, false).removed);
    for m in [121u64, 241, 500, 1001, 1002, 2003, 3001] { let a = adm(m); case("all", m, &a, false); case("B={1}", m, &[1], false); }
    println!("-- control: drop runner 135b --");
    for m in [121u64, 241, 500, 1001, 2003] { let a = adm(m); case("ctl all", m, &a, true); case("ctl B={1}", m, &[1], true); }
}
