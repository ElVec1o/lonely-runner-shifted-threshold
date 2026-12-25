// g2.rs: exact numerics for the two-sided gap (lifted anchor, two-sided dichotomy, second peak). Exact i128 integer arithmetic only.
// Adapted from ../stage0r/stage0r.rs.
// A rational time x is stored as F=(N,v) meaning N/(W v).  Shifts are integers in units 1/W.
use std::collections::{BTreeSet, HashMap};
type F = (i128, i128);
fn lt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn eq(a: F, b: F) -> bool { a.0 * b.1 == b.0 * a.1 }
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn coprime6(b: i64) -> bool { b % 2 != 0 && b % 3 != 0 }
fn admissible_scales(m: i64) -> Vec<i64> { (1..).take_while(|&b| 96 * b + 3 <= m).filter(|&b| coprime6(b)).collect() }
fn parse_b(m: i64, s: &str) -> Vec<i64> { if s == "all" { admissible_scales(m) } else { s.split(',').map(|x| x.parse().unwrap()).collect() } }

#[derive(Clone, Copy, PartialEq)]
enum Pert { None, Full, Part2 }

/// Poliakova configuration P_{M,B} (speeds 2j, j<M), shifts in units 1/w; w must be a multiple of 8M^2 (and of 2M, 4).
fn build_raw(m: i64, bs: &[i64], w: i128) -> Vec<(i64, i128)> {
    let mm = m as i128;
    assert!(w % (2 * mm) == 0 && w % 4 == 0);
    let half = w * (mm + 1) / (2 * mm); let neg = -(w / mm); let quarter = w / 4;
    let mut mp: HashMap<i64, i128> = HashMap::new();
    for j in 1..m { mp.insert(2 * j, 0); }
    for &b in bs {
        for c in [8i64, 32, 192] { assert!(mp.remove(&(c * b)).is_some(), "removed speed {} absent", c * b); }
        for c in [12i64, 24, 48, 96] { *mp.get_mut(&(c * b)).expect("rephase absent") = half; }
        for c in [16i64, 64] { *mp.get_mut(&(c * b)).expect("rephase absent") = neg; }
        for c in [3i64, 9] { assert!(mp.insert(c * b, quarter).is_none(), "added speed clash"); }
    }
    let mut v: Vec<(i64, i128)> = mp.into_iter().collect(); v.sort(); v
}
/// distance (units 1/w) of runner (v,s) from 0 at x0=1/(2M), and the centred position in (-w/2, w/2]
fn pos_x0(m: i64, w: i128, v: i64, s: i128) -> (i128, i128) {
    let x0 = w / (2 * m as i128); let p = (v as i128 * x0 + s).rem_euclid(w);
    let c = if 2 * p > w { p - w } else { p }; (c.abs(), c)
}
/// perturbed anchor: generic Lemma L at a0=1, D=2M, N=M, eps in units. Returns (config, set A of lifted speeds)
fn lift(m: i64, w: i128, u: &[(i64, i128)], eps: i128, mode: Pert) -> (Vec<(i64, i128)>, Vec<i64>) {
    let mm = m as i128; let base_thr = w / mm; // 1/M in units
    let mut out = u.to_vec(); let mut a = vec![];
    if mode == Pert::None { return (out, a); }
    for e in out.iter_mut() {
        let (d, p) = pos_x0(m, w, e.0, e.1);
        assert!(d >= base_thr, "witness fails at speed {}", e.0);
        if d < base_thr + eps {
            if mode == Pert::Part2 && !(e.0 == 2 || e.0 as i128 == 2 * mm - 2) { continue; }
            assert!(p != 0); e.1 += if p > 0 { eps } else { -eps }; a.push(e.0);
        }
    }
    (out, a)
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
fn dnum(p: i128, q: i128) -> (i128, i128) { let r = p.rem_euclid(q); (r.min(q - r), q) }

/// does some x in [0,1) have all runners at distance >= level/w ?  (windows [wi/(2M),(wi+1)/(2M)], w multiple of 2M)
fn alive_any(u: &[(i64, i128)], w: i128, m: i64, level: i128) -> Option<F> {
    let mm = m as i128; let step = w / (2 * mm); let mut arcs: Vec<(F, F)> = Vec::new();
    for wi in 0..2 * mm {
        let lo: F = (step * wi, 1); let hi: F = (step * (wi + 1), 1);
        arcs.clear(); arcs_in(u, w, lo, hi, level, &mut arcs);
        let g = gaps_in(lo, hi, &mut arcs);
        if let Some(&(g1, _)) = g.first() { return Some(g1); }
    }
    None
}
/// all alive gaps at level, over [0,1)
fn alive_all(u: &[(i64, i128)], w: i128, m: i64, level: i128) -> Vec<(F, F)> {
    let mm = m as i128; let step = w / (2 * mm); let mut arcs: Vec<(F, F)> = Vec::new(); let mut res = vec![];
    for wi in 0..2 * mm {
        let lo: F = (step * wi, 1); let hi: F = (step * (wi + 1), 1);
        arcs.clear(); arcs_in(u, w, lo, hi, level, &mut arcs);
        res.extend(gaps_in(lo, hi, &mut arcs));
    }
    res
}
fn fstr(x: F, w: i128) -> String { // x = N/(W v) as decimal * 2M? give N/(W v) numerically
    format!("{}/{}", x.0, x.1 * w)
}

// ---------------- Part A ----------------
// K: fine scale; w = 16 M^2 K ; eps = 2K ; 1/M = 16 M K
fn part_a(m: i64, bs: &[i64], label: &str, mode: Pert, k: i128, verify_exact: bool) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let w = 16 * mm * mm * k; let eps = 2 * k; let one_m = 16 * mm * k;
    let raw = build_raw(m, bs, w);
    // A4 on the UNPERTURBED configuration
    let thr = 24 * mm * k; // 3/(2M)
    let mut near: Vec<(i64, i128)> = vec![];
    for &(v, s) in &raw { let (d, _) = pos_x0(m, w, v, s); if d < thr { near.push((v, d)); } }
    let min_all = raw.iter().map(|&(v, s)| pos_x0(m, w, v, s).0).min().unwrap();
    let (u, a) = lift(m, w, &raw, eps, mode);
    let rule_expected: BTreeSet<i64> = { let mut s: BTreeSet<i64> = [2i64, 2 * m - 2].iter().cloned().collect(); for &b in bs { if m - 3 == 96 * b { s.insert(96 * b); } } s };
    let a_set: BTreeSet<i64> = a.iter().cloned().collect();
    let min_after = u.iter().map(|&(v, s)| pos_x0(m, w, v, s).0).min().unwrap();
    print!("M={} B={} mode={} |U|={} K={} : A4 runners with dist<3/(2M) at x0 (unperturbed): {:?} ; min dist {} units (1/M = {}) ; lifted set A={:?} matches rule {{2,2M-2,96b if 96b=M-3}}: {} ; min dist after lift {} units (1/M+eps = {})",
        m, label, if mode == Pert::None { "none" } else if mode == Pert::Full { "full" } else { "part2" }, u.len(),
        k, near.iter().map(|&(v, d)| (v, format!("{}/{}", d, one_m))).collect::<Vec<_>>(), min_all, one_m, a_set, a_set == rule_expected || mode == Pert::None, min_after, one_m + eps);
    println!();
    if !verify_exact { return; }
    // predicted exact maximum: full -> 1/M+eps ; none -> 1/M ; part2 -> compute by bisection (report)
    let pred: Option<i128> = match mode { Pert::None => Some(one_m), Pert::Full => Some(one_m + eps), Pert::Part2 => None };
    match pred {
        Some(r) => {
            let alive = alive_any(&u, w, m, r); let dead_above = alive_any(&u, w, m, r + 1);
            println!("   ML test: alive at level R*={} units (=1/M{}): {} (witness x={}) ; alive at R*+1 (=R*+1/K units): {} => ML {} [{:.1}s]",
                r, if r > one_m { "+eps" } else { "" }, alive.is_some(), alive.map(|x| fstr(x, w)).unwrap_or("-".into()), dead_above.is_some(),
                if alive.is_some() && dead_above.is_none() { "= R* EXACTLY (candidate values have denominator <= 4M < K)" } else { "NOT = R*  <-- MISMATCH" }, t0.elapsed().as_secs_f64());
        }
        None => {
            // bisection on integer level in [one_m, one_m+eps]
            let (mut lo, mut hi) = (one_m, one_m + eps + 1); // alive(lo) true, alive(hi) false
            assert!(alive_any(&u, w, m, lo).is_some());
            while hi - lo > 1 { let mid = (lo + hi) / 2; if alive_any(&u, w, m, mid).is_some() { lo = mid } else { hi = mid } }
            // lo = largest integer alive level in K-units: ML in [lo, lo+1)/K units
            let ml_over_eps_num = lo - one_m; // in K units; eps = 2K
            let g = alive_all(&u, w, m, lo); let x = g.first().map(|&(a, _)| a);
            println!("   bisection: largest alive level = {} K-units = 1/M + {}/{} eps (= {:.9} eps), next level dead; first alive x={} ; predicted 48/49 eps = {:.9} eps [{:.1}s]",
                lo, ml_over_eps_num, eps, ml_over_eps_num as f64 / eps as f64, x.map(|x| fstr(x, w)).unwrap_or("-".into()), 48.0 / 49.0, t0.elapsed().as_secs_f64());
            // exact rational check: 96/49 units * K  -> level pred
            if k % 49 == 0 {
                let r = one_m + 96 * k / 49; let a1 = alive_any(&u, w, m, r).is_some(); let a2 = alive_any(&u, w, m, r + 1).is_some();
                println!("   exact test at R*=1/M+(48/49)eps ({} K-units): alive {} ; alive at +1: {} => ML {} (48/49) eps", r, a1, a2, if a1 && !a2 { "=" } else { "!=" });
            }
        }
    }
}

// ---------------- e2e (generalised from stage0r.rs) ----------------
#[derive(Clone, Copy)] struct Cl { rho: i128, q: i128, c: i128, num: i128, den: i128, sg: i128 }
/// pad=true adds the always-on pad class (speed D u', shift 1/2) -- used by C2; level T for windows given separately
fn round_even(num: i128, den: i128, unit: i128) -> i128 { // nearest multiple of `unit` to num/den
    let x2 = 2 * num + unit * den; let fl = x2.div_euclid(2 * unit * den); fl * unit }
fn run_e2e(m: i64, bs: &[i64], with_d: bool, mode: Pert, rounded: bool, yoff: i128) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let w = 16 * mm * mm; let d: i128 = if with_d { 2 * mm } else { 1 }; let l: i128 = 15;
    let raw = build_raw(m, bs, w); let (u, _a) = lift(m, w, &raw, 2, mode);
    let woff: i128 = std::env::var("WOFF").ok().and_then(|x| x.parse().ok()).unwrap_or(2); let ylev = 16 * mm + yoff; let wlev = 16 * mm - woff;
    let step = w / (2 * mm);
    let mut pts: Vec<F> = vec![]; let mut wins: Vec<(F, F)> = vec![]; let mut arcs: Vec<(F, F)> = vec![]; let mut nonisolated = 0;
    for wi in 0..2 * mm {
        let lo: F = (step * wi, 1); let hi: F = (step * (wi + 1), 1);
        arcs.clear(); arcs_in(&u, w, lo, hi, ylev, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !eq(g1, g2) { nonisolated += 1; } if !eq(g1, hi) { pts.push(g1); } }
        arcs.clear(); arcs_in(&u, w, lo, hi, wlev, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !eq(g1, hi) || !eq(g1, g2) { wins.push((g1, g2)); } }
    }
    pts.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1))); pts.dedup_by(|a, b| eq(*a, *b));
    println!("[window level = 1/M - {} units] M={} B={:?} with_D={} mode={} rounded={} : level yes = 1/M+{} units (1/M={} units, eps=2 units) : |anchor alive set at yes-level|={} points (non-isolated gaps {}) ; anchor windows at 1/M-eta (eta=2 units)={} [{:.1}s]",
        woff, m, bs, with_d, if mode == Pert::None { "none" } else { "full" }, rounded, yoff, 16 * mm, pts.len(), nonisolated, wins.len(), t0.elapsed().as_secs_f64());
    // class pool
    let mut pool: Vec<Cl> = vec![];
    for &q in &[3i128, 5, 15] { for rho in 0..q { let c = if rho == 0 { 1 } else { rho }; if gcd(c, q) != 1 { continue; }
        let sg_exact = -c * rho * w; // sigma*Q in units; sigma = -c rho / Q
        let sg = if rounded { // sigma_u = nearest multiple of 2 units to sg_exact/q ; sg = sigma_u * q
            let su = round_even(sg_exact, q, 2); su * q } else { sg_exact };
        pool.push(Cl { rho, q, c, num: c * d, den: q, sg }); } }
    let np = pool.len();
    let clash = |a: &Cl, b: &Cl| a.q == b.q && a.c == b.c && a.rho != b.rho;
    let phase = |g: &Cl, x: F, ml: i128| -> (i128, i128) { let (n, v) = x; (g.num * (n + ml * w * v) + g.sg * v, g.den * w * v) };
    let mut masks: HashMap<u32, usize> = HashMap::new();
    for &x in &pts { for ml in 0..l {
        let mut mk = 0u32; for (gi, g) in pool.iter().enumerate() { let (p, q) = phase(g, x, ml); let (mn, _q) = dnum(p, q); let v = x.1;
            if mn < ylev * g.den * v { mk |= 1 << gi; } }
        *masks.entry(mk).or_insert(0) += 1; } }
    struct Wd { dead: u32, part: u32, arcs: Vec<(usize, F, F)>, lo: F, hi: F }
    let mut wd: Vec<Wd> = vec![];
    for &(g1, g2) in &wins { for ml in 0..l {
        let mut dead = 0u32; let mut part = 0u32; let mut arcl: Vec<(usize, F, F)> = vec![];
        for (gi, g) in pool.iter().enumerate() {
            let f_floor = |x: F| -> i128 { let (p, q) = phase(g, x, ml); p.div_euclid(q) };
            let (n0, n1) = (f_floor(g1) - 1, f_floor(g2) + 1);
            let mut cov = false; let mut touched = false;
            for n in n0..=n1 {
                let base = w * (g.den * n - g.num * ml) - g.sg; let tt = g.den * wlev;
                let l_ = (base - tt, g.num); let r_ = (base + tt, g.num);
                if lt(l_, g2) && lt(g1, r_) { touched = true; arcl.push((gi, l_, r_)); if lt(l_, g1) && lt(g2, r_) { cov = true; } }
            }
            if cov { dead |= 1 << gi; } else if touched { part |= 1 << gi; }
        }
        wd.push(Wd { dead, part, arcs: arcl, lo: g1, hi: g2 });
    } }
    let npart = wd.iter().filter(|x| x.part != 0).count();
    println!("   classes in pool {} ; distinct kill masks at points {} ; windows {} (with some partially hit class: {}) [{:.1}s]", np, masks.len(), wd.len(), npart, t0.elapsed().as_secs_f64());
    let (mut nsys, mut ncov, mut ncovbad_pt, mut ncovbad_win, mut nnc, mut nncbad) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for s in 1u32..(1u32 << np) {
        let mut okset = true; let sel: Vec<usize> = (0..np).filter(|&i| s >> i & 1 == 1).collect();
        'o: for &i in &sel { for &j in &sel { if clash(&pool[i], &pool[j]) { okset = false; break 'o; } } }
        if !okset { continue; }
        nsys += 1;
        let covering = (0..15i128).all(|y| sel.iter().any(|&i| y % pool[i].q == pool[i].rho));
        let alive_pt = masks.keys().any(|&mk| mk & s == 0);
        let mut alive_win = false;
        if covering { for x in &wd { if x.dead & s != 0 { continue; }
            if x.part & s == 0 { alive_win = true; break; }
            let mut ar: Vec<(F, F)> = x.arcs.iter().filter(|a| s >> a.0 & 1 == 1).map(|a| (a.1, a.2)).collect();
            if !gaps_in(x.lo, x.hi, &mut ar).is_empty() { alive_win = true; break; } } }
        if covering { ncov += 1; if alive_pt { ncovbad_pt += 1; } if alive_win { ncovbad_win += 1; } }
        else { nnc += 1; if !alive_pt { nncbad += 1; } }
    }
    println!("   systems {} : covering {} (alive point at yes-level: {} ; alive window at 1/M-eta: {})  non-covering {} (NO alive point at yes-level: {})  [{:.1}s]  => dichotomy {}",
        nsys, ncov, ncovbad_pt, ncovbad_win, nnc, nncbad, t0.elapsed().as_secs_f64(), if ncovbad_pt == 0 && ncovbad_win == 0 && nncbad == 0 { "HOLDS" } else { "FAILS" });
}

// ---------------- second-peak count and supremum (mode c1) ----------------
fn c1(m: i64, bs: &[i64], label: &str, ex: i128) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let m1 = mm + 1;
    // part 1: points t = a/(2(M+1)), gcd(a,M+1)=1 : f_P(t) >= 1/(M+1).   Dn = 4M(M+1) ; position*Dn = 2M v a + s*Dn/ (units)
    let w2 = 4 * mm * m1; let raw = build_raw(m, bs, w2);
    let (mut npts, mut nalive) = (0, 0);
    for a in 0..2 * m1 { if gcd(a, m1) != 1 { continue; } npts += 1;
        // t = a/(2(M+1)) = a * 2M units (units 1/w2): position = v*a*2M + s
        let mut ok = true; for &(v, s) in &raw { let (dd, _) = dnum(v as i128 * a * 2 * mm + s, w2); if dd < 4 * mm { ok = false; break; } }
        if ok { nalive += 1; } }
    let phi = (1..=m1).filter(|&x| gcd(x, m1) == 1).count() as i128;
    println!("C1 M={} B={} |B|={} : points t=a/(2(M+1)), gcd(a,M+1)=1: {} (2phi(M+1)={}) ; with f_P(t)>=1/(M+1): {} ; predicted >= 2phi - 40|B| = {} [{:.1}s]",
        m, label, bs.len(), npts, 2 * phi, nalive, 2 * phi - 40 * bs.len() as i128, t0.elapsed().as_secs_f64());
    // part 2: S2 = sup f_P over {t : dist(t,(1/(2M))Z) >= 1/(4M(M+1))}, K-scaled
    let k: i128 = 8192; let w = w2 * k; let raw = build_raw(m, bs, w);
    let step = w / (2 * mm); // grid spacing in units; excluded radius = K units
    let alive_r = |level: i128| -> bool {
        let mut arcs: Vec<(F, F)> = Vec::new();
        for wi in 0..2 * mm {
            let lo: F = (step * wi + ex * k, 1); let hi: F = (step * (wi + 1) - ex * k, 1);
            if !le(lo, hi) { continue; }
            arcs.clear(); arcs_in(&raw, w, lo, hi, level, &mut arcs);
            if !gaps_in(lo, hi, &mut arcs).is_empty() { return true; }
        }
        false };
    let pred = 4 * mm * k; // 1/(M+1) in K-units of 1/w2... (1/(M+1) = 4M units of 1/w2)
    let a1 = alive_r(pred); let a2 = alive_r(pred + 1);
    println!("   S2 test (restricted to dist from (1/(2M))Z >= {}/(4M(M+1))): alive at 1/(M+1): {} ; alive at 1/(M+1)+1/K unit: {} => S2 {} 1/(M+1) [{:.1}s]", ex, a1, a2,
        if a1 && !a2 { "=" } else if !a1 { "<" } else { ">" }, t0.elapsed().as_secs_f64());
    if !a1 || a2 { // bisection for the actual value
        let (mut lo, mut hi) = (0i128, 4 * (mm + 1) * k + 1); // 1/M = 4(M+1) units
        while hi - lo > 1 { let mid = (lo + hi) / 2; if alive_r(mid) { lo = mid } else { hi = mid } }
        println!("   bisection: S2 in [{}, {}) /K units of 1/(4M(M+1)) = {:.9} .. ; 1/(M+1) = {} units ; ratio S2*(M+1) = {:.9} [{:.1}s]", lo, lo + 1, lo as f64 / k as f64, 4 * mm, lo as f64 / k as f64 / (4.0 * mm as f64), t0.elapsed().as_secs_f64());
    }
}

// ---------------- pad variant (mode c2) ----------------
fn c2(m: i64, bs: &[i64]) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let m1 = mm + 1; let w = 16 * mm * mm * m1; let d = 2 * mm; let l: i128 = 15;
    let u = build_raw(m, bs, w);
    let maxu = u.iter().map(|x| x.0).max().unwrap() as i128; let up = maxu + 1;
    let tlev = 16 * mm * mm - 2 * m1; // 1/(M+1) - 1/(8M^2) in units 1/w
    let step = w / (2 * mm);
    let mut wins: Vec<(F, F)> = vec![]; let mut arcs: Vec<(F, F)> = vec![];
    for wi in 0..2 * mm {
        let lo: F = (step * wi, 1); let hi: F = (step * (wi + 1), 1);
        arcs.clear(); arcs_in(&u, w, lo, hi, tlev, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !eq(g1, hi) || !eq(g1, g2) { wins.push((g1, g2)); } }
    }
    let maxw = wins.iter().map(|&(a, b)| ((b.0 * a.1 - a.0 * b.1) as f64) / ((a.1 * b.1) as f64)).fold(0.0, f64::max);
    println!("C2 M={} B={:?} |U|={} max speed {} pad speed D*L*{} : anchor alive windows at level 1/(M+1)-1/(8M^2): {} (widest {:.1} units of 1/w; 1 unit = 1/(16M^2(M+1))) [{:.1}s]", m, bs, u.len(), maxu, up, wins.len(), maxw, t0.elapsed().as_secs_f64());
    let mut pool: Vec<Cl> = vec![];
    for &q in &[3i128, 5, 15] { for rho in 0..q { let c = if rho == 0 { 1 } else { rho }; if gcd(c, q) != 1 { continue; }
        pool.push(Cl { rho, q, c, num: c * d, den: q, sg: -c * rho * w }); } }
    let np = pool.len();
    pool.push(Cl { rho: 0, q: 1, c: 1, num: d * up, den: 1, sg: w / 2 }); // pad: index np
    let phase = |g: &Cl, x: F, ml: i128| -> (i128, i128) { let (n, v) = x; (g.num * (n + ml * w * v) + g.sg * v, g.den * w * v) };
    struct Wd { dead: u32, part: u32, arcs: Vec<(usize, F, F)>, lo: F, hi: F }
    let mut wd: Vec<Wd> = vec![];
    let padbit = 1u32 << np;
    for &(g1, g2) in &wins { for ml in 0..l {
        let mut dead = 0u32; let mut part = 0u32; let mut arcl: Vec<(usize, F, F)> = vec![];
        for (gi, g) in pool.iter().enumerate() {
            let f_floor = |x: F| -> i128 { let (p, q) = phase(g, x, ml); p.div_euclid(q) };
            let (n0, n1) = (f_floor(g1) - 1, f_floor(g2) + 1);
            let mut cov = false; let mut touched = false;
            for n in n0..=n1 {
                let base = w * (g.den * n - g.num * ml) - g.sg; let tt = g.den * tlev;
                let l_ = (base - tt, g.num); let r_ = (base + tt, g.num);
                if lt(l_, g2) && lt(g1, r_) { touched = true; arcl.push((gi, l_, r_)); if lt(l_, g1) && lt(g2, r_) { cov = true; } }
            }
            if cov { dead |= 1 << gi; } else if touched { part |= 1 << gi; }
        }
        wd.push(Wd { dead, part, arcs: arcl, lo: g1, hi: g2 });
    } }
    println!("   pool {} classes + pad ; (window, lift) pairs {} [{:.1}s]", np, wd.len(), t0.elapsed().as_secs_f64());
    let clash = |a: &Cl, b: &Cl| a.q == b.q && a.c == b.c && a.rho != b.rho;
    let (mut ncov, mut nalive, mut nalive_nopad) = (0u64, 0u64, 0u64); let mut ex: Option<(u32, F, i128)> = None;
    for s in 1u32..(1u32 << np) {
        let sel: Vec<usize> = (0..np).filter(|&i| s >> i & 1 == 1).collect();
        let mut okset = true; 'o: for &i in &sel { for &j in &sel { if clash(&pool[i], &pool[j]) { okset = false; break 'o; } } }
        if !okset { continue; }
        if !(0..15i128).all(|y| sel.iter().any(|&i| y % pool[i].q == pool[i].rho)) { continue; }
        ncov += 1;
        let mut alive = false; let mut alive_np = false;
        for (wi, x) in wd.iter().enumerate() {
            if x.dead & s != 0 { continue; }
            let mut ar: Vec<(F, F)> = x.arcs.iter().filter(|a| (s >> a.0 & 1 == 1)).map(|a| (a.1, a.2)).collect();
            let g_np = gaps_in(x.lo, x.hi, &mut ar); // without pad
            if !g_np.is_empty() { alive_np = true; }
            if x.dead & padbit != 0 { continue; }
            let mut ar: Vec<(F, F)> = x.arcs.iter().filter(|a| (s >> a.0 & 1 == 1) || a.0 == np).map(|a| (a.1, a.2)).collect();
            let g = gaps_in(x.lo, x.hi, &mut ar);
            if !g.is_empty() { alive = true; if ex.is_none() { ex = Some((s, g[0].0, (wi % 15) as i128)); } }
            if alive && alive_np { break; }
        }
        if alive { nalive += 1; } if alive_np { nalive_nopad += 1; }
    }
    println!("   covering systems {} : alive at 1/(M+1)-1/(8M^2) WITH pad: {} ; alive WITHOUT pad (anchor+gadgets only): {} ; example (mask,x,ml) {:?} [{:.1}s]", ncov, nalive, nalive_nopad, ex.map(|e| (e.0, fstr(e.1, w), e.2)), t0.elapsed().as_secs_f64());
}


fn scan(lo: i64, hi: i64) {
    let k: i128 = 4096 * 7; let (mut tested, mut bad_rule, mut bad_ml, mut cfgs) = (0, 0, 0, 0);
    for m in lo..=hi {
        let all = admissible_scales(m); if all.is_empty() { continue; }
        let mut configs: Vec<Vec<i64>> = vec![all.clone(), vec![all[0]]]; if let Some(&l) = all.last() { configs.push(vec![l]); }
        // scale with 96b = M-3 exactly (third active runner) is covered when it occurs
        for bs in configs { cfgs += 1;
            let mm = m as i128; let w = 16 * mm * mm * k; let raw = build_raw(m, &bs, w);
            let (u, a) = lift(m, w, &raw, 2 * k, Pert::Full);
            let mut exp: BTreeSet<i64> = [2i64, 2 * m - 2].iter().cloned().collect(); for &b in &bs { if m - 3 == 96 * b { exp.insert(96 * b); } }
            let aset: BTreeSet<i64> = a.iter().cloned().collect(); if aset != exp { bad_rule += 1; println!("RULE MISMATCH M={} B={:?} A={:?}", m, bs, aset); }
            // other runners at >= 3/(2M)
            let thr = 24 * mm * k; for &(v, s) in &raw { let (d, _) = pos_x0(m, w, v, s); if d < thr && !exp.contains(&v) { println!("A0 VIOLATION M={} speed {}", m, v); bad_rule += 1; } }
            let r = 16 * mm * k + 2 * k; let al = alive_any(&u, w, m, r).is_some(); let de = alive_any(&u, w, m, r + 1).is_none();
            if !(al && de) { bad_ml += 1; println!("ML MISMATCH M={} B={:?} alive {} dead-above {}", m, bs, al, de); }
            tested += 1; }
    }
    println!("scan M in [{}, {}] : {} configs ({} tested) : A0/rule mismatches {} ; ML != 1/M+eps mismatches {}", lo, hi, cfgs, tested, bad_rule, bad_ml);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        // a1 M Bspec full|none|part2 [noexact]
        "a" => { let m: i64 = a[2].parse().unwrap(); let bs = parse_b(m, &a[3]);
            let mode = match a[4].as_str() { "full" => Pert::Full, "part2" => Pert::Part2, _ => Pert::None };
            let k: i128 = 49 * 4096; part_a(m, &bs, &a[3], mode, k, a.len() < 6); }
        // e2e M Bspec D|N full|none round|exact yoff
        "e2e" => { let m: i64 = a[2].parse().unwrap(); let bs = parse_b(m, &a[3]);
            let mode = if a[5] == "full" { Pert::Full } else { Pert::None };
            run_e2e(m, &bs, a[4] == "D", mode, a[6] == "round", a[7].parse().unwrap()); }
        "c1" => { let m: i64 = a[2].parse().unwrap(); let bs = parse_b(m, &a[3]); let ex: i128 = if a.len() > 4 { a[4].parse().unwrap() } else { 1 }; c1(m, &bs, &a[3], ex); }
        "scan" => { scan(a[2].parse().unwrap(), a[3].parse().unwrap()); }
        "c2" => { let m: i64 = a[2].parse().unwrap(); let bs = parse_b(m, &a[3]); c2(m, &bs); }
        _ => panic!("mode"),
    }
}
