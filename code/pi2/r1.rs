// r1: free-gadget dichotomy (Theorem B) and Theorem A, exact integer arithmetic (i128).
// Units: W = 8 M^2 (1/W = unit). 1/M = 8M units, eps = 1/(8M^2) = 1 unit, 1/(4M^2) = 2 units.
// A rational x is (N, v) = N/(W v).  Lineage: ../stage0r/stage0r.rs (arc sweeps, kill masks).
// usage: r1 M anchor(two|one) mode(all|ctrlC1|rand3) [dropD=0|1] [seed]
use std::collections::{HashMap, HashSet};
type F = (i128, i128);
fn lt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn eq(a: F, b: F) -> bool { a.0 * b.1 == b.0 * a.1 }
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn dnum(p: i128, q: i128) -> i128 { let r = p.rem_euclid(q); r.min(q - r) }

fn build(m: i64, bs: &[i64], eps: i128) -> Vec<(i64, i128)> {
    let mm = m as i128;
    let mut mp: HashMap<i64, i128> = HashMap::new();
    for j in 1..m { mp.insert(2 * j, 0); }
    for &b in bs {
        for c in [8i64, 32, 192] { assert!(mp.remove(&(c * b)).is_some()); }
        for c in [12i64, 24, 48, 96] { *mp.get_mut(&(c * b)).unwrap() = 4 * mm * (mm + 1); }
        for c in [16i64, 64] { *mp.get_mut(&(c * b)).unwrap() = -8 * mm; }
        for c in [3i64, 9] { assert!(mp.insert(c * b, 2 * mm * mm).is_none()); }
    }
    if eps != 0 {
        *mp.get_mut(&2).unwrap() += eps; *mp.get_mut(&(2 * m - 2)).unwrap() -= eps;
        for &b in bs { if m as i64 - 3 == 96 * b { *mp.get_mut(&(96 * b)).unwrap() -= eps; } }
    }
    let mut v: Vec<(i64, i128)> = mp.into_iter().collect(); v.sort(); v
}
fn arcs_in(u: &[(i64, i128)], w: i128, lo: F, hi: F, t: i128, out: &mut Vec<(F, F)>) {
    for &(v, s) in u {
        let v128 = v as i128;
        let top = (v128 * hi.0 + (s + t) * hi.1).div_euclid(w * hi.1);
        let nhi = if (v128 * hi.0 + (s + t) * hi.1).rem_euclid(w * hi.1) == 0 { top - 1 } else { top };
        let nlo = (v128 * lo.0 + (s - t) * lo.1).div_euclid(w * lo.1) + 1;
        let mut n = nlo;
        while n <= nhi { out.push((((n * w - s - t), v128), ((n * w - s + t), v128))); n += 1; }
    }
}
fn gaps_in(lo: F, hi: F, arcs: &mut Vec<(F, F)>) -> Vec<(F, F)> {
    arcs.sort_unstable_by(|x, y| (x.0 .0 * y.0 .1).cmp(&(y.0 .0 * x.0 .1)));
    let mut out = vec![]; let mut fr = lo;
    for &(s, e) in arcs.iter() {
        if le(fr, s) { if le(fr, hi) { out.push((fr, if lt(hi, s) { hi } else { s })); } else { break; } }
        if lt(fr, e) { fr = e; }
    }
    if le(fr, hi) { out.push((fr, hi)); }
    out
}
#[derive(Clone, Copy, Debug)]
struct Cl { rho: i128, q: i128, c: i128, p: i128, sq: i128, d: i128 } // shift = p/sq ; speed c d L / q
fn mk_class(rho: i128, q: i128, c: i128, d: i128, rounded: bool, w: i128) -> Cl {
    if !rounded { Cl { rho, q, c, p: -c * rho, sq: q, d } }
    else { let num = -c * rho * w; let r = (2 * num + q).div_euclid(2 * q); Cl { rho, q, c, p: r, sq: w, d } }
}
// phase numerator/denominator of class g at x=(n,v), lift ml, L
fn phase(g: &Cl, x: F, ml: i128, w: i128) -> (i128, i128) {
    (g.c * g.d * (x.0 + ml * w * x.1) * g.sq + g.p * g.q * w * x.1, g.q * g.sq * w * x.1)
}
fn dead_at(g: &Cl, x: F, ml: i128, w: i128, t: i128) -> bool { let (p, q) = phase(g, x, ml, w); dnum(p, q) * w < t * q }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let m: i64 = a[1].parse().unwrap(); let two = a[2] == "two"; let mode = a[3].as_str();
    let drop_d = a.get(4).map(|s| s == "1").unwrap_or(false);
    let seed: u64 = a.get(5).map(|s| s.parse().unwrap()).unwrap_or(12345);
    let mm = m as i128; let w = 8 * mm * mm; let dd = 2 * mm; let l: i128 = if mode == "ctrlC1" { 1515 } else { 15 };
    let eps: i128 = if two { 1 } else { 0 };
    let t_main = 8 * mm + eps;          // alive level: 1/M + eps
    let t_dead = 8 * mm - if two { 1 } else { 2 }; // 1/M - eta
    let bs = vec![1i64, 5, 7];
    let t0 = std::time::Instant::now();
    let u = build(m, &bs, eps);
    println!("M={} anchor={} |U|={} alive level T={} dead level T'={} mode={} dropD={}", m, a[2], u.len(), t_main, t_dead, mode, drop_d);

    if mode == "ctrlC1" {
        // Control C1: free row with Q=505 > (M-1)/2 (M=1009): K(sigma) may contain two residues.
        let q: i128 = 505; let mut worst = 0usize; let mut ex = (0i128, 0i128, 0usize);
        for c in [1i128, 2, 3, 7, 11, 100, 252] {
            let mut bp: Vec<i128> = vec![];
            for y in 0..q { for sgn in [-1i128, 1] { bp.push((-c * y * w + sgn * q * t_main).rem_euclid(q * w)); } }
            bp.sort(); bp.dedup();
            let mut sig: Vec<(i128, i128)> = bp.iter().map(|&p| (p, q * w)).collect();
            for i in 0..bp.len() { let nx = if i + 1 < bp.len() { bp[i + 1] } else { bp[0] + q * w }; sig.push((bp[i] + nx, 2 * q * w)); }
            for &(p, den) in &sig { let mut k = 0usize;
                for y in 0..q { let (pp, qq) = (c * y * den + p * q, q * den); if dnum(pp, qq) * w < t_main * qq { k += 1; } }
                if k > worst { worst = k; ex = (c, p, k); } let _ = den; }
        }
        println!("C1: Q=505 at theta=1/M+eps : max residues killed by one free runner over the sweep = {} (example c={}, sigma numerator {}/{}) -> P1 {}", worst, ex.0, ex.1, 505 * w, if worst >= 2 { "FAILS as predicted" } else { "HOLDS (control passed: finding)" });
        return;
    }
    // anchor alive points at t_main
    let mut pts: Vec<F> = vec![]; let mut wins: Vec<(F, F)> = vec![]; let mut arcs: Vec<(F, F)> = vec![];
    for wi in 0..2 * mm {
        let lo: F = (4 * mm * wi, 1); let hi: F = (4 * mm * (wi + 1), 1);
        arcs.clear(); arcs_in(&u, w, lo, hi, t_main, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { assert!(eq(g1, g2), "alive set not points"); if !eq(g1, hi) { pts.push(g1); } }
        arcs.clear(); arcs_in(&u, w, lo, hi, t_dead, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !(eq(g1, hi) && eq(g1, g2)) { wins.push((g1, g2)); } }
    }
    pts.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1))); pts.dedup_by(|a, b| eq(*a, *b));
    println!("alive anchor points at T: {} ; dead-level windows at T': {} [{:.1}s]", pts.len(), wins.len(), t0.elapsed().as_secs_f64());

    // pool of prescribed classes
    let mut pool: Vec<Cl> = vec![];
    for &q in &[3i128, 5, 15] { for rho in 0..q { let c = if rho == 0 { 1 } else { rho }; if gcd(c, q) != 1 { continue; } pool.push(mk_class(rho, q, c, dd, false, w)); } }
    let np = pool.len();
    // row types
    let rows: Vec<(i128, i128)> = vec![(3, 1), (3, 2), (5, 1), (5, 2), (5, 3), (5, 4)];
    let fdd = if drop_d { 1 } else { dd };
    // sigma lists per row type at t_main: (p, q) rationals
    let mut sigs: Vec<Vec<(i128, i128)>> = vec![];
    for &(q, c) in &rows {
        let mut bp: Vec<i128> = vec![];
        for y in 0..q { for sgn in [-1i128, 1] { bp.push((-c * y * w + sgn * q * t_main).rem_euclid(q * w)); } }
        bp.sort(); bp.dedup();
        let mut s: Vec<(i128, i128)> = bp.iter().map(|&p| (p, q * w)).collect();
        for i in 0..bp.len() { let nx = if i + 1 < bp.len() { bp[i + 1] } else { bp[0] + q * w }; s.push((bp[i] + nx, 2 * q * w)); }
        s.sort_by(|x, y| ((x.0.rem_euclid(x.1)) * y.1).cmp(&((y.0.rem_euclid(y.1)) * x.1)));
        sigs.push(s);
    }
    println!("sweep sizes per row type {:?}", sigs.iter().map(|s| s.len()).collect::<Vec<_>>());
    // P1: kill counts at three thetas (pure residue arithmetic, no anchor)
    let mut p1_viol = 0usize; let mut p1_tot = 0usize; let mut p1_max = 0usize;
    for (ri, &(q, c)) in rows.iter().enumerate() {
        for th in [8 * mm + eps, 8 * mm, 8 * mm - if two { 1 } else { 2 }] { for &(p, den) in &sigs[ri] {
            let mut k = 0; for y in 0..q { if dnum(c * y * den + p * q, q * den) * w < th * q * den { k += 1; } }
            p1_tot += 1; if k > p1_max { p1_max = k; } if k > 1 { p1_viol += 1; } } }
    }
    println!("P1 (kills <= 1 class at theta in {{1/M+eps,1/M,1/M-eta}}): sweeps tested {} ; violations {} ; max kills {}", p1_tot, p1_viol, p1_max);
    // signatures at lifted points
    let nl = l;
    let mut sigset: HashSet<(u32, [u32; 6])> = HashSet::new(); let mut lift_mismatch = 0usize; let mut lift_tot = 0usize;
    for &x in &pts { for ml in 0..nl {
        let mut pm = 0u32; for (gi, g) in pool.iter().enumerate() { if dead_at(g, x, ml, w, t_main) { pm |= 1 << gi; } }
        let mut rb = [0u32; 6];
        for (ri, &(q, c)) in rows.iter().enumerate() {
            for (si, &(p, den)) in sigs[ri].iter().enumerate() {
                let g = Cl { rho: 0, q, c, p, sq: den, d: fdd };
                let dead = dead_at(&g, x, ml, w, t_main); if dead { rb[ri] |= 1 << si; }
                // consistency with K1: slot residue y = a + D ml (a = n/(4 M v)) mod q
                if !drop_d && (x.0 % (4 * mm * x.1)) == 0 { let aa = x.0 / (4 * mm * x.1); let y = (aa + dd * ml).rem_euclid(q);
                    let kd = dnum(c * y * den + p * q, q * den) * w < t_main * q * den; lift_tot += 1; if kd != dead { lift_mismatch += 1; } }
            }
        }
        sigset.insert((pm, rb));
    } }
    let sigv: Vec<(u32, [u32; 6])> = sigset.into_iter().collect();
    println!("lifted (x,ml) pairs {} -> distinct signatures {} ; lift-vs-K1 consistency: {} checked, {} mismatches [{:.1}s]", pts.len() as i128 * nl, sigv.len(), lift_tot, lift_mismatch, t0.elapsed().as_secs_f64());

    // extended class list for window checks: pool (exact) + free classes exact + free classes rounded
    struct Ext { cls: Vec<Cl> }
    let mut ext = Ext { cls: pool.clone() };
    let mut fidx: HashMap<(usize, i128, bool), usize> = HashMap::new(); // (rowtype, rho, rounded) -> ext index
    for (ri, &(q, c)) in rows.iter().enumerate() { for rho in 0..q { for rounded in [false, true] {
        fidx.insert((ri, rho, rounded), ext.cls.len()); ext.cls.push(mk_class(rho, q, c, fdd, rounded, w)); } } }
    assert!(ext.cls.len() <= 128);
    struct Wd { dead: u128, part: u128, arcs: Vec<(usize, F, F)>, lo: F, hi: F }
    let mut wd: Vec<Wd> = vec![];
    if mode == "all" || mode == "rand3" {
        for &(g1, g2) in &wins { for ml in 0..nl {
            let (mut dead, mut part) = (0u128, 0u128); let mut arcl = vec![];
            for (gi, g) in ext.cls.iter().enumerate() {
                let fl = |x: F| -> i128 { let (p, q) = phase(g, x, ml, w); p.div_euclid(q) };
                let (n0, n1) = (fl(g1) - 1, fl(g2) + 1); let mut cov = false; let mut touched = false;
                for n in n0..=n1 {
                    let v = g.sq * g.c * g.d;
                    let base = g.q * (n * g.sq * w - g.p * w) - ml * g.sq * w * g.c * g.d;
                    let tt = g.q * g.sq * t_dead;
                    let (l_, r_) = ((base - tt, v), (base + tt, v));
                    if lt(l_, g2) && lt(g1, r_) { touched = true; arcl.push((gi, l_, r_)); if lt(l_, g1) && lt(g2, r_) { cov = true; } }
                }
                if cov { dead |= 1u128 << gi; } else if touched { part |= 1u128 << gi; }
            }
            wd.push(Wd { dead, part, arcs: arcl, lo: g1, hi: g2 });
        } }
        println!("window x ml entries {} ; with some partially hit class {} [{:.1}s]", wd.len(), wd.iter().filter(|x| x.part != 0).count(), t0.elapsed().as_secs_f64());
    }
    let mut memo: HashMap<u128, bool> = HashMap::new();
    let mut alive_window = |s: u128, wd: &Vec<Wd>| -> bool {
        if let Some(&r) = memo.get(&s) { return r; }
        let mut res = false;
        for x in wd { if x.dead & s != 0 { continue; } if x.part & s == 0 { res = true; break; }
            let mut ar: Vec<(F, F)> = x.arcs.iter().filter(|a| s >> a.0 & 1 == 1).map(|a| (a.1, a.2)).collect();
            if !gaps_in(x.lo, x.hi, &mut ar).is_empty() { res = true; break; } }
        memo.insert(s, res); res
    };

    // case enumeration
    let clash = |a: &Cl, b: &Cl| a.q == b.q && a.c == b.c && a.rho != b.rho;
    let mut s0list: Vec<u32> = vec![];
    for s in 0u32..(1u32 << np) { if s.count_ones() > 6 { continue; }
        let sel: Vec<usize> = (0..np).filter(|&i| s >> i & 1 == 1).collect(); let mut ok = true;
        for &i in &sel { for &j in &sel { if clash(&pool[i], &pool[j]) { ok = false; } } } if ok { s0list.push(s); } }
    println!("admissible S_0 (<=6 classes): {}", s0list.len());
    // random F sets of size 3 (mode rand3), else all F of size 1,2
    let mut fsets: Vec<Vec<usize>> = vec![];
    if mode == "all" { for i in 0..6 { fsets.push(vec![i]); for j in i + 1..6 { fsets.push(vec![i, j]); } } }
    let mut rng = seed;
    let mut rnd = |n: u64| -> u64 { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng % n };
    if mode == "rand3" { for _ in 0..5 { let mut ch: Vec<usize> = vec![]; while ch.len() < 3 { let r = rnd(6) as usize; if !ch.contains(&r) { ch.push(r); } } ch.sort(); fsets.push(ch); } }
    if mode == "rand3" { let mut sm: Vec<u32> = vec![]; for _ in 0..2000 { sm.push(s0list[rnd(s0list.len() as u64) as usize]); } s0list = sm; }
    // statistics by |F|
    #[derive(Default, Clone)] struct St { cases: u64, lose: u64, win: u64, vecs: u64, p2_bad: u64, p3pt_bad: u64, win_alive_vecs: u64, win_with_alive: u64, p3win_bad_exact: u64, p3win_bad_round: u64, p3win_checked: u64, p3pt_checked: u64 }
    let mut st: Vec<St> = vec![St::default(); 4];
    let mut p3_alive_examples: Vec<String> = vec![]; let mut p2_examples: Vec<String> = vec![];
    let mut cache_s0: HashMap<u32, Vec<(u32, [u32; 6])>> = HashMap::new();
    let mut s0cnt = 0u64;
    for &s0 in &s0list {
        let comp: Vec<(u32, [u32; 6])> = sigv.iter().filter(|x| x.0 & s0 == 0).cloned().collect();
        cache_s0.clear(); cache_s0.insert(s0, comp.clone());
        s0cnt += 1; if s0cnt % 4000 == 0 { println!("  .. S_0 {} / {} [{:.0}s]", s0cnt, s0list.len(), t0.elapsed().as_secs_f64()); }
        let pairs0: Vec<(i128, i128)> = (0..np).filter(|&i| s0 >> i & 1 == 1).map(|i| (pool[i].q, pool[i].c)).collect();
        for fs in &fsets {
            if fs.iter().any(|&r| pairs0.contains(&rows[r])) { continue; }
            let k = fs.len(); st[k].cases += 1;
            // GAME: adversary picks rho_j mod Q_j; wins iff covers Z/15
            let mut wins_rho: Vec<Vec<i128>> = vec![];
            let mut idx = vec![0i128; k];
            loop {
                let cov = (0..15i128).all(|y| (0..np).any(|i| s0 >> i & 1 == 1 && y % pool[i].q == pool[i].rho) || (0..k).any(|j| y % rows[fs[j]].0 == idx[j]));
                if cov { wins_rho.push(idx.clone()); }
                let mut j = 0; while j < k { idx[j] += 1; if idx[j] < rows[fs[j]].0 { break; } idx[j] = 0; j += 1; } if j == k { break; }
            }
            let adv_wins = !wins_rho.is_empty();
            if adv_wins { st[k].win += 1; } else { st[k].lose += 1; }
            // sweep all phase vectors
            let mut cur = vec![0usize; k]; let mut alive_vecs = 0u64; let mut nvec = 0u64;
            let lens: Vec<usize> = fs.iter().map(|&r| sigs[r].len()).collect();
            // witness sigma indices
            let mut witidx: Vec<Vec<usize>> = vec![]; // per wins_rho tuple: sigma index per row
            for tup in &wins_rho { let mut v = vec![]; for j in 0..k { let (q, c) = rows[fs[j]]; let (wp, wq) = (-c * tup[j] * w, q * w);
                let pos = sigs[fs[j]].iter().position(|&(p, den)| (p * wq - wp * den).rem_euclid(den * wq) == 0).expect("witness phase missing from sweep"); v.push(pos); } witidx.push(v); }
            let mut witalive = vec![false; wins_rho.len()];
            loop {
                nvec += 1;
                let alive = comp.iter().any(|sg| (0..k).all(|j| sg.1[fs[j]] >> cur[j] & 1 == 0));
                if alive { alive_vecs += 1; }
                if !adv_wins && !alive { st[k].p2_bad += 1; if p2_examples.len() < 3 { p2_examples.push(format!("S0={:#x} F={:?} sigma_idx={:?}", s0, fs, cur)); } }
                for (ti, wv) in witidx.iter().enumerate() { if *wv == cur { witalive[ti] = alive; } }
                let mut j = 0; while j < k { cur[j] += 1; if cur[j] < lens[j] { break; } cur[j] = 0; j += 1; } if j == k { break; }
            }
            st[k].vecs += nvec;
            if adv_wins {
                st[k].win_alive_vecs += alive_vecs; if alive_vecs > 0 { st[k].win_with_alive += 1; }
                for ti in 0..wins_rho.len() { st[k].p3pt_checked += 1; if witalive[ti] { st[k].p3pt_bad += 1; if p3_alive_examples.len() < 3 { p3_alive_examples.push(format!("POINT-LEVEL alive at witness: S0={:#x} F={:?} rho={:?}", s0, fs, wins_rho[ti])); } } }
                if mode == "all" || mode == "rand3" {
                    for tup in &wins_rho {
                        for rounded in [false, true] {
                            let mut sm: u128 = s0 as u128;
                            for j in 0..k { sm |= 1u128 << fidx[&(fs[j], tup[j], rounded)]; }
                            let al = alive_window(sm, &wd); st[k].p3win_checked += 1;
                            if al { if rounded { st[k].p3win_bad_round += 1; } else { st[k].p3win_bad_exact += 1; }
                                if p3_alive_examples.len() < 6 { p3_alive_examples.push(format!("WINDOW alive (rounded={}): S0={:#x} F={:?} rho={:?}", rounded, s0, fs, tup)); } }
                        }
                    }
                }
            }
        }
    }
    println!("== RESULTS M={} anchor={} mode={} dropD={} ==", m, a[2], mode, drop_d);
    println!("|F| | cases | adv-loses | adv-wins | vectors swept | P2 mismatches (lose but some vector dead) | P3pt checked / alive-at-witness | P3 window checked / alive (exact) / alive (rounded) | P4: win cases with some alive vector / alive vectors");
    for k in 1..4 { let s = &st[k]; if s.cases == 0 { continue; }
        println!("{} | {} | {} | {} | {} | {} | {} / {} | {} / {} / {} | {} / {}", k, s.cases, s.lose, s.win, s.vecs, s.p2_bad, s.p3pt_checked, s.p3pt_bad, s.p3win_checked, s.p3win_bad_exact, s.p3win_bad_round, s.win_with_alive, s.win_alive_vecs); }
    for e in p2_examples.iter().chain(p3_alive_examples.iter()) { println!("  example: {}", e); }
    // P5 hand cases
    let find = |q: i128, rho: i128| pool.iter().position(|g| g.q == q && g.rho == rho).unwrap();
    let h1 = [(3, 0), (5, 0), (5, 3), (5, 4), (15, 1), (15, 2)]; let h2 = [(3, 0), (5, 0), (5, 3), (5, 4), (15, 1), (15, 7)];
    for (name, h) in [("P5a (formula (u|x)&(!u|!x))", &h1), ("P5b (formula (u|x)&(u|!x))", &h2)] {
        let mut s0 = 0u32; for &(q, rho) in h.iter() { s0 |= 1 << find(q, rho); }
        let comp: Vec<&(u32, [u32; 6])> = sigv.iter().filter(|x| x.0 & s0 == 0).collect();
        let ri = 1usize; // row (3, c=2)
        let mut alive_all = true; let mut dead_list = vec![];
        for (si, &(p, den)) in sigs[ri].iter().enumerate() { let al = comp.iter().any(|sg| sg.1[ri] >> si & 1 == 0); if !al { alive_all = false; dead_list.push(format!("{}/{}", p.rem_euclid(den), den)); } }
        let wit: Vec<String> = (0..3i128).map(|rho| { let mut sm = s0 as u128; sm |= 1u128 << fidx[&(ri, rho, false)]; format!("rho={} window-alive={}", rho, if wd.is_empty() { "n/a".into() } else { alive_window(sm, &wd).to_string() }) }).collect();
        println!("{}: alive at EVERY swept free phase: {} ; dead phases: {:?} ; witness-window results: {:?}", name, alive_all, dead_list.iter().take(6).collect::<Vec<_>>(), wit);
    }
    println!("done [{:.1}s]", t0.elapsed().as_secs_f64());
}
