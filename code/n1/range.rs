// EXTRA (folder n1): exhaustive M-range test of the grid property (Theorem G) for the 9->8 rule (all M in [97,HI]) and PB1-PB3 for the 19->17 rule (all M in [121,HI]).
mod common; use common::*; use std::collections::BTreeSet;
fn rule_1917(m: u64) -> Rule {
    let fm = 4 * m; let mid = 2 * (m + 1) % fm; let neg = fm - 4; let neg2 = fm - 8; let q1 = (m + 1) % fm; let q3 = (3 * m + 1) % fm;
    let mut reph = vec![]; for x in [12u64, 24, 48, 60, 96, 108, 120] { reph.push((x, mid)); } for x in [16u64, 64, 80] { reph.push((x, neg)); } reph.push((216, neg2));
    let mut add = vec![]; for x in [3u64, 9, 27] { add.push((x, q1)); } for x in [15u64, 45, 135] { add.push((x, q3)); }
    Rule { removed: vec![8, 32, 36, 40, 72, 180, 192, 240], reph, add }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let which = a[1].clone(); let lo: u64 = a[2].parse().unwrap(); let hi: u64 = a[3].parse().unwrap();
    let t0 = std::time::Instant::now();
    let (mut ncase, mut bad_iv, mut bad_off, mut bad_empty, mut bad_f, mut bad_set, mut bad_tab) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64); let mut ex: Vec<String> = vec![];
    let mut min_ratio = 2.0f64; let mut argmin = 0u64;
    for m in lo..=hi {
        let (rule, scales): (Rule, Vec<u64>) = if which == "98" { (rule_main(m, Var::Main), admissible(m)) } else { (rule_1917(m), (1..).take_while(|&b| 240 * b <= 2 * (m - 1)).filter(|&b| gcd(b, 30) == 1).collect()) };
        if scales.is_empty() { continue; }
        ncase += 1;
        let (runs, apps) = build(m, &scales, &rule); assert!(distinct(&runs));
        let g = sweep(m, &runs, 4_000_000);
        let mut aset: BTreeSet<u64> = BTreeSet::new(); let (mut off, mut fbad) = (0u64, 0u64);
        for &(pn, pd) in &g.pts { if pn == pd && pd == 1 { continue; }
            let (b, den) = f_at(m, &runs, pn as i128, pd as i128); if b * m as i128 != den { fbad += 1; }
            let num = 2 * m as i128 * pn as i128; if num % pd as i128 != 0 { off += 1; continue; } let a = (num / pd as i128) as u64; if gcd(a, m) != 1 { off += 1; } else { aset.insert(a); } }
        if g.n_iv > 0 { bad_iv += 1; if ex.len() < 6 { ex.push(format!("M={} intervals={}", m, g.n_iv)); } }
        if off > 0 { bad_off += 1; if ex.len() < 6 { ex.push(format!("M={} off-grid/nonunit points={}", m, off)); } }
        if fbad > 0 { bad_f += 1; }
        if aset.is_empty() { bad_empty += 1; if ex.len() < 6 { ex.push(format!("M={} A empty", m)); } }
        let ph2 = 2 * phi(m); let r = aset.len() as f64 / ph2 as f64; if r < min_ratio { min_ratio = r; argmin = m; }
        if which == "98" {
            let mut killed: BTreeSet<u64> = BTreeSet::new(); let mut tab_ok = true;
            for (bi, ap) in apps.iter().enumerate() { let mut raw = 0usize;
                for &(v, sh) in ap { for a in 0..2 * m { if gcd(a, m) != 1 { continue; } let r = (2 * v * a + sh) % (4 * m); if r.min(4 * m - r) < 4 { raw += 1; killed.insert(a); } } }
                let want = if gcd(scales[bi], m) == 1 { table(m) as usize } else { 0 }; if raw != want { tab_ok = false; } }
            let grid: BTreeSet<u64> = (0..2 * m).filter(|&a| gcd(a, m) == 1).collect(); let pred: BTreeSet<u64> = grid.difference(&killed).cloned().collect();
            if pred != aset { bad_set += 1; if ex.len() < 6 { ex.push(format!("M={} A != G minus kills", m)); } }
            if !tab_ok { bad_tab += 1; if ex.len() < 6 { ex.push(format!("M={} table mismatch", m)); } }
        }
    }
    println!("== range test rule {} M in [{},{}], B = all admissible scales ==", if which == "98" { "9->8 (Poliakova Thm 7)" } else { "19->17 (Table 1)" }, lo, hi);
    println!("M tested {} ; with intervals in A (f>1/M somewhere): {} ; with off-grid or non-unit points: {} ; f!=1/M at a point: {} ; A empty: {} ; (9->8 only) A != G minus kills: {} ; per-app table mismatch: {}", ncase, bad_iv, bad_off, bad_f, bad_empty, bad_set, bad_tab);
    println!("min |A|/(2phi) = {:.4} at M={}", min_ratio, argmin);
    for e in &ex { println!("   {}", e); }
    println!("time {:.1}s", t0.elapsed().as_secs_f64());
}
