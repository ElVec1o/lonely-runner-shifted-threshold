// CHECK_2 (folder n1): end-to-end Theorem S on EVEN and COMPOSITE anchors (E1 M=1000, E2 M=1006, O9 M=999). Exact i128.
mod common; use common::*; use std::collections::{BTreeSet, HashMap};
type F = (i128, i128);
fn flt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn fle(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn feq(a: F, b: F) -> bool { a.0 * b.1 == b.0 * a.1 }
fn fred(a: F) -> F { let g = gcd_i(a.0, a.1).max(1); (a.0 / g, a.1 / g) }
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
#[derive(Clone, Copy, PartialEq, Debug)] enum Cfg { Main, C1NoD, C3NonUnit }
type Rn = (i128, i128, i128); // speed, shift num, shift den
struct Inst { tag: &'static str, m: i128, b: Vec<u64>, mods: Vec<i128>, l: i128, nonunit_q: i128, nonunit_f: i128 }
fn cth(q: i128, j: usize) -> i128 { (1..).filter(|&c| gcd_i(c, q) == 1).nth(j).unwrap() }
fn gadget(inst: &Inst, cfg: Cfg, rho: i128, q: i128, j: usize) -> Rn {
    let mut c = cth(q, j); if cfg == Cfg::C3NonUnit && q == inst.nonunit_q { c *= inst.nonunit_f; }
    let d = 2 * inst.m;
    let w = if cfg == Cfg::C1NoD { c * inst.l / q } else { c * d * inst.l / q };
    (w, (-c * rho).rem_euclid(q), q)
}
fn pad(inst: &Inst, j: i128) -> Rn { (2 * inst.m * inst.l * j, 1, 2) }
fn runner_arcs(rn: Rn, lo: F, hi: F, p: i128, s: i128) -> Vec<(F, F)> {
    let (w, sn, sd) = rn;
    let k0 = (w * lo.0 * sd + sn * lo.1).div_euclid(lo.1 * sd) - 1; let k1 = (w * hi.0 * sd + sn * hi.1).div_euclid(hi.1 * sd) + 1;
    assert!(k1 - k0 < 100000);
    let mut out = vec![];
    for k in k0..=k1 { let base = s * (k * sd - sn); let den = s * sd * w; let a = (base - p * sd, den); let e = (base + p * sd, den); if flt(a, hi) && flt(lo, e) { out.push((a, e)); } }
    out
}
fn covers(sys: &[(i128, i128)], l: i128) -> bool { (0..l).all(|y| sys.iter().any(|&(r, q)| y % q == r)) }
fn avoided(sys: &[(i128, i128)], l: i128) -> i128 { (0..l).filter(|&y| !sys.iter().any(|&(r, q)| y % q == r)).count() as i128 }
fn main() {
    let which: Vec<String> = std::env::args().skip(1).collect();
    let insts = vec![
        Inst { tag: "E1", m: 1000, b: vec![1, 5, 7], mods: vec![3, 7, 21], l: 21, nonunit_q: 21, nonunit_f: 3 },
        Inst { tag: "E2", m: 1006, b: vec![1, 5, 7], mods: vec![3, 5, 15], l: 15, nonunit_q: 15, nonunit_f: 3 },
        Inst { tag: "O9", m: 999, b: vec![1, 5, 7], mods: vec![5, 7, 35], l: 35, nonunit_q: 35, nonunit_f: 5 },
        Inst { tag: "E1c2", m: 1000, b: vec![1, 5, 7], mods: vec![5, 7, 35], l: 35, nonunit_q: 0, nonunit_f: 1 }, // control C2: system prime 5 divides M
    ];
    for inst in &insts { if !which.is_empty() && !which.contains(&inst.tag.to_string()) { continue; }
        let cfgs: Vec<Cfg> = if inst.tag == "E1c2" { vec![Cfg::Main] } else if inst.nonunit_q > 0 && which.len() > 0 && which.contains(&"nocontrols".to_string()) { vec![Cfg::Main] } else { vec![Cfg::Main, Cfg::C1NoD, Cfg::C3NonUnit] };
        run(inst, &cfgs); }
}
fn run(inst: &Inst, cfgs: &[Cfg]) {
    let t0 = std::time::Instant::now(); let m = inst.m; let l = inst.l; let d = 2 * m; let s = 32 * m * m * m; let pr = 32 * m * m; // radius 1/M <-> p = 32 M^2 ; g <-> 1
    println!("\n=== instance {} : M={} B={:?} moduli={:?} L={} D={} gcd(D,L)={} ===", inst.tag, m, inst.b, inst.mods, l, d, gcd_i(d, l));
    let (u, _) = build(m as u64, &inst.b, &rule_main(m as u64, Var::Main)); assert!(distinct(&u));
    let anchor_gaps = |p: i128| -> Vec<(F, F)> {
        let mut arcs: Vec<(F, F)> = vec![];
        for &(v, a) in &u { let v = v as i128; let a = a as i128;
            for k in 0..=v { let sn = s * k - 8 * m * m * a - p; let en = sn + 2 * p; let den = s * v; if en <= 0 || sn >= den { continue; } arcs.push(((sn, den), (en, den))); } }
        gaps_in((0, 1), (1, 1), &mut arcs).into_iter().map(|(a, b)| (fred(a), fred(b))).collect() };
    let g_plus = anchor_gaps(pr + 1); let g_pt = anchor_gaps(pr); let g_lo = anchor_gaps(pr - 1);
    println!("anchor |U|={} : A_U(1/M+g) gaps {} (empty => ML<1/M+g) ; A_U(1/M) gaps {} of which points {} ; A_U(1/M-g) gaps {} [{:.1}s]", u.len(), g_plus.len(), g_pt.len(), g_pt.iter().filter(|g| feq(g.0, g.1)).count(), g_lo.len(), t0.elapsed().as_secs_f64());
    // anchor grid points
    let mut apts: Vec<(i128, F)> = vec![];
    for g in &g_pt { assert!(feq(g.0, g.1), "interval in A_U(1/M)"); let x = g.0; if x.0 == x.1 || x.0 == 0 { continue; } let a = d * x.0; assert!(a % x.1 == 0, "OFF-GRID anchor point"); apts.push((a / x.1, x)); }
    let ph = phi(m as u64) as usize; println!("anchor grid points |A_U| = {} (= 2phi - kills of CHECK_1; 2phi = {})", apts.len(), 2 * ph);
    // candidate points t = (a + D m')/(D L)
    struct Pt { a: i128, mm: i128, n: i128 }
    let mut pts: Vec<Pt> = vec![]; for &(a, _) in &apts { for mm in 0..l { pts.push(Pt { a, mm, n: a + d * mm }); } }
    let dl = d * l; let np = pts.len();
    // direct verification: anchor block value at every candidate point is exactly 1/M
    { let lu: Vec<Run> = u.iter().map(|&(v, a)| (v * l as u64, a)).collect(); let mut bad = 0; for p in &pts { let (b, den) = f_at(m as u64, &lu, p.n, dl); if b * m != den { bad += 1; } } println!("anchor block L*U: f at the {} lifted candidate points equals 1/M exactly: {} failures", np, bad); }
    // independent direct sweep of L*U at 1/M equals the lift (points only)
    if l <= 21 { let lu: Vec<Run> = u.iter().map(|&(v, a)| (v * l as u64, a)).collect(); let gd = sweep(m as u64, &lu, 4_000_000);
      let direct: BTreeSet<F> = gd.pts.iter().filter(|p| p.0 != p.1).map(|p| (p.0 as i128, p.1 as i128)).collect();
      let lifted: BTreeSet<F> = pts.iter().map(|p| fred((p.n, dl))).collect();
      println!("DIRECT sweep of L*U (arcs={}): points {} intervals {} ; equals lift of A_U: {}", gd.arcs, gd.n_pts, gd.n_iv, direct == lifted && gd.n_iv == 0); }
    // lo windows
    let lift = |x: F, mm: i128| -> F { (x.0 + mm * x.1, x.1 * l) };
    let mut win_lo: Vec<(F, F)> = vec![];
    for g in &g_lo { if feq(g.0, g.1) && (g.0 .0 == 0 || feq(g.0, (1, 1))) { continue; } if feq(g.0, (1, 1)) { continue; } for mm in 0..l { win_lo.push((lift(g.0, mm), lift(g.1, mm))); } }
    println!("lifted windows at theta'=1/M-g: {}", win_lo.len());
    // systems
    let mut classes: Vec<(i128, i128)> = vec![]; for &q in &inst.mods { for r in 0..q { classes.push((r, q)); } }
    let mut systems: Vec<Vec<(i128, i128)>> = vec![]; let nc = classes.len();
    for i in 0..nc { systems.push(vec![classes[i]]); for j in i + 1..nc { systems.push(vec![classes[i], classes[j]]); for k in j + 1..nc { systems.push(vec![classes[i], classes[j], classes[k]]); } } }
    let n_small = systems.len();
    // designated larger systems: valid (c<Q) covering systems and each minus one class
    let mut designated: Vec<Vec<(i128, i128)>> = vec![];
    let mo = &inst.mods; // mods[0]=q1,mods[1]=q2,mods[2]=q1*q2
    let (q1, q2, q12) = (mo[0], mo[1], mo[2]);
    let mut dsys = |sys: Vec<(i128, i128)>| { designated.push(sys); };
    // type A: q1-1 classes mod q1 (all residues but 0.. leaving residue q1-1) + all classes mod q12 with residue = q1-1 mod q1... (if q1-1 <= phi(q1))
    { let mut s1: Vec<(i128, i128)> = (0..q1 - 1).map(|r| (r, q1)).collect(); for r in 0..q12 { if r % q1 == q1 - 1 { s1.push((r, q12)); } } if (q1 - 1) as usize <= units(q1) { dsys(s1); } }
    { let mut s2: Vec<(i128, i128)> = (0..q2 - 1).map(|r| (r, q2)).collect(); for r in 0..q12 { if r % q2 == q2 - 1 { s2.push((r, q12)); } } if (q2 - 1) as usize <= units(q2) { dsys(s2); } }
    { let s3: Vec<(i128, i128)> = (0..q1).map(|r| (r, q1)).collect(); dsys(s3); } // degenerate if q1 classes > phi(q1)
    { let s4: Vec<(i128, i128)> = (0..q2).map(|r| (r, q2)).collect(); dsys(s4); }
    let mut dall: Vec<Vec<(i128, i128)>> = vec![];
    for s0 in &designated { dall.push(s0.clone()); for i in 0..s0.len() { let mut t = s0.clone(); t.remove(i); dall.push(t); } }
    for s0 in dall { systems.push(s0); }
    let ncov = systems.iter().filter(|x| covers(x, l)).count();
    println!("systems: {} small (R<=3) + {} designated = {} ; covering: {}", n_small, systems.len() - n_small, systems.len(), ncov);
    for x in systems.iter().filter(|x| covers(x, l)) { let big = x.iter().any(|&(_, q)| (x.iter().filter(|&&(_, q2)| q2 == q).count()) > units(q)); println!("   covering system R={} {:?}{}", x.len(), if x.len() <= 12 { format!("{:?}", x) } else { "(long)".into() }, if big { " [needs c>=Q: degenerate]" } else { "" }); }
    for &cfg in cfgs {
        let tc = std::time::Instant::now();
        let mut table: HashMap<(i128, i128, i128, i128), usize> = HashMap::new(); let mut kills: Vec<Vec<bool>> = vec![]; let mut rns: Vec<Rn> = vec![];
        let mut get = |key: (i128, i128, i128, i128), rn: Rn, kills: &mut Vec<Vec<bool>>, rns: &mut Vec<Rn>| -> usize {
            if let Some(&i) = table.get(&key) { return i; }
            let i = rns.len(); rns.push(rn);
            let (w, sn, sd) = rn; let den = dl * sd;
            kills.push(pts.iter().map(|p| { let r = (w * p.n * sd + sn * dl).rem_euclid(den); let x = r.min(den - r); x * m < den }).collect());
            table.insert(key, i); i };
        let mut sys_r: Vec<Vec<usize>> = vec![]; let mut dup_speed = 0usize;
        for sys in &systems {
            let mut sorted = sys.clone(); sorted.sort_by_key(|&(r, q)| (q, r)); let mut cnt: HashMap<i128, i128> = HashMap::new(); let mut rs = vec![];
            for &(rho, q) in &sorted { let j = *cnt.entry(q).or_insert(0); *cnt.get_mut(&q).unwrap() += 1; let rn = gadget(inst, cfg, rho, q, j as usize); rs.push(get((rho, q, j, 0), rn, &mut kills, &mut rns)); }
            let npad = (3 - sys.len() as i128).max(0); for j in 1..=npad { rs.push(get((0, 0, 0, j), pad(inst, j), &mut kills, &mut rns)); }
            let mut sp: Vec<i128> = rs.iter().map(|&i| rns[i].0).collect(); let nn = sp.len(); sp.sort(); sp.dedup(); if sp.len() < nn || u.iter().any(|&(v, _)| sp.contains(&(v as i128 * l))) { dup_speed += 1; }
            sys_r.push(rs); }
        println!("-- config {:?}: runner table {} entries [{:.1}s]; systems with repeated/clashing speeds: {}", cfg, rns.len(), tc.elapsed().as_secs_f64(), dup_speed);
        let (mut nc_ok, mut nc_empty, mut cv_alive, mut p3_ok, mut p3_bad, mut p4_ok, mut p4_bad) = (0, 0, 0, 0, 0, 0, 0); let mut first: Vec<String> = vec![];
        let (mut cov_lo_alive, mut cov_lo_tested, mut nc_lo_alive, mut nc_lo_tested) = (0, 0, 0, 0);
        let mut rng: u64 = 20261225;
        for (si, sys) in systems.iter().enumerate() {
            let rs = &sys_r[si]; let cov = covers(sys, l);
            let alive: Vec<usize> = (0..np).filter(|&i| !rs.iter().any(|&r| kills[r][i])).collect();
            let pred: Vec<usize> = (0..np).filter(|&i| { let y = (pts[i].a + d * pts[i].mm).rem_euclid(l); !sys.iter().any(|&(r, q)| y % q == r) }).collect();
            if cov { if !alive.is_empty() { cv_alive += 1; if first.len() < 6 { first.push(format!("covering system R={} has {} alive points at 1/M", sys.len(), alive.len())); } } }
            else { if alive.is_empty() { nc_empty += 1; if first.len() < 6 { first.push(format!("non-covering system {:?}: A(1/M) EMPTY", if sys.len() <= 6 { format!("{:?}", sys) } else { "(long)".into() })); } } else { nc_ok += 1; } }
            if !cov { if alive == pred { p3_ok += 1; } else { p3_bad += 1; if first.len() < 6 { first.push(format!("P3 mismatch: alive {} predicted {}", alive.len(), pred.len())); } }
                      if alive.len() as i128 == apts.len() as i128 * avoided(sys, l) { p4_ok += 1; } else { p4_bad += 1; } }
            // lo windows: all covering systems; sample of 120 non-covering systems
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let do_lo = cov || (rng >> 33) % (systems.len() as u64 / 120 + 1) == 0;
            if do_lo {
                let mut n_alive = 0usize;
                for w in &win_lo { let mut arcs: Vec<(F, F)> = vec![]; for &r in rs { arcs.extend(runner_arcs(rns[r], w.0, w.1, pr - 1, s)); } if arcs.is_empty() { n_alive += 1; continue; } if !gaps_in(w.0, w.1, &mut arcs).is_empty() { n_alive += 1; } }
                if cov { cov_lo_tested += 1; if n_alive > 0 { cov_lo_alive += 1; if first.len() < 6 { first.push(format!("covering system R={}: {} windows alive at 1/M-g", sys.len(), n_alive)); } } } else { nc_lo_tested += 1; if n_alive > 0 { nc_lo_alive += 1; } }
            }
        }
        println!("   non-covering: A(1/M) nonempty {} / EMPTY {} ; covering: A(1/M) nonempty {} of {} ; P3 (alive == lift minus classes) true {} false {} ; P4 (count == |A_U| * avoided residues) true {} false {}", nc_ok, nc_empty, cv_alive, ncov, p3_ok, p3_bad, p4_ok, p4_bad);
        println!("   theta'=1/M-g windows: covering systems tested {} with alive windows {} ; non-covering sample tested {} with alive windows {}", cov_lo_tested, cov_lo_alive, nc_lo_tested, nc_lo_alive);
        for x in &first { println!("   {}", x); }
        if cfg == Cfg::Main {
            // independent full-runner exact evaluation on a few systems
            let mut picks: Vec<usize> = vec![]; for (i, x) in systems.iter().enumerate() { if covers(x, l) { picks.push(i); } }
            picks.truncate(3); let ncv = picks.len(); let mut st = 12345u64; while picks.len() < ncv + 5 { st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let i = ((st >> 33) as usize) % n_small; if !covers(&systems[i], l) { picks.push(i); } }
            for &si in &picks { let sys = &systems[si]; let mut sorted = sys.clone(); sorted.sort_by_key(|&(r, q)| (q, r)); let mut cnt: HashMap<i128, i128> = HashMap::new();
                let mut full: Vec<Rn> = u.iter().map(|&(v, a)| (v as i128 * l, a as i128, 4 * m)).collect();
                for &(rho, q) in &sorted { let j = *cnt.entry(q).or_insert(0); *cnt.get_mut(&q).unwrap() += 1; full.push(gadget(inst, cfg, rho, q, j as usize)); }
                for j in 1..=(3 - sys.len() as i128).max(0) { full.push(pad(inst, j)); }
                let mut npt = 0usize; let mut mx: F = (0, 1);
                for p in &pts { let mut best: F = (1, 2); for &(w, sn, sd) in &full { let den = dl * sd; let r = (w * p.n * sd + sn * dl).rem_euclid(den); let x = (r.min(den - r), den); if flt(x, best) { best = x; } } if feq(best, (1, m)) { npt += 1; } if flt(mx, best) { mx = best; } }
                let predn = pts.iter().filter(|p| { let y = (p.a + d * p.mm).rem_euclid(l); !sys.iter().any(|&(r, q)| y % q == r) }).count();
                println!("   full-runner check system R={} covering={} : f_V==1/M at {} of {} lifted points (class rule predicts {}) ; max f_V over lifted points = {:.6e} (1/M={:.6e}) ; |V|={}", sys.len(), covers(sys, l), npt, np, predn, mx.0 as f64 / mx.1 as f64, 1.0 / m as f64, full.len()); }
        }
        println!("   config time {:.1}s", tc.elapsed().as_secs_f64());
    }
    println!("instance {} total {:.1}s", inst.tag, t0.elapsed().as_secs_f64());
}
fn units(q: i128) -> usize { (1..q).filter(|&c| gcd_i(c, q) == 1).count() }
