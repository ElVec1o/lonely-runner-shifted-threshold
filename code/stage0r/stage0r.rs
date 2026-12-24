// Route R numerics: exact numerics for Route R (the Route R plan). Exact i128 integer arithmetic only.
// Units: W = 4 M^2.  A rational time/phase x is stored as (N, v) meaning N/(W v).  Shifts are integers in units 1/W.
//   (1+delta)/2 -> 2M(M+1) ; -delta -> -4M ; 1/4 -> M^2 ; theta = 1/M -> T = 4M ; eta = 1/(4M^2) -> 1 ; theta-eta -> 4M-1.
use std::collections::{BTreeSet, HashMap};
type F = (i128, i128); // N/(W v) represented as (N, v)  [den v only; W implicit]
fn lt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn eq(a: F, b: F) -> bool { a.0 * b.1 == b.0 * a.1 }
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

fn coprime6(b: i64) -> bool { b % 2 != 0 && b % 3 != 0 }
fn admissible_scales(m: i64) -> Vec<i64> { (1..).take_while(|&b| 96 * b + 3 <= m).filter(|&b| coprime6(b)).collect() }

/// Poliakova configuration P_{K,B}, K = M-1 (speeds 2j), shifts in units 1/W
fn build(m: i64, bs: &[i64]) -> Vec<(i64, i128)> {
    let mm = m as i128;
    let mut mp: HashMap<i64, i128> = HashMap::new();
    for j in 1..m { mp.insert(2 * j, 0); }
    for &b in bs {
        for c in [8i64, 32, 192] { assert!(mp.remove(&(c * b)).is_some(), "removed speed {} absent", c * b); }
        for c in [12i64, 24, 48, 96] { let e = mp.get_mut(&(c * b)).expect("rephase absent"); *e = 2 * mm * (mm + 1); }
        for c in [16i64, 64] { let e = mp.get_mut(&(c * b)).expect("rephase absent"); *e = -4 * mm; }
        let mutv = std::env::var("MUT").unwrap_or_default();
        for c in [3i64, 9] { if mutv == "1" && c == 9 { continue; } assert!(mp.insert(c * b, mm * mm).is_none(), "added speed clash"); }
        if mutv == "2" { for c in [16i64, 64] { *mp.get_mut(&(c * b)).unwrap() = 4 * mm; } }
    }
    let mut v: Vec<(i64, i128)> = mp.into_iter().collect(); v.sort(); v
}

/// open arcs {x : ||v x + S/W|| < T/W} intersecting open interval (L,R) ; arcs as (l,r)
fn arcs_in(u: &[(i64, i128)], w: i128, lo: F, hi: F, t: i128, out: &mut Vec<(F, F)>) {
    // lo = (nl, vl) : x = nl/(W vl) ; v*x*W = v*nl/vl
    for &(v, s) in u {
        let v128 = v as i128;
        // need n with n*W - s - t < v*hi*W  and  n*W - s + t > v*lo*W
        let top = (v128 * hi.0 + (s + t) * hi.1).div_euclid(w * hi.1); // floor((v*hiN/hiV + s + t)/W)
        let nhi = if (v128 * hi.0 + (s + t) * hi.1).rem_euclid(w * hi.1) == 0 { top - 1 } else { top }; // n < ...
        let nlo = (v128 * lo.0 + (s - t) * lo.1).div_euclid(w * lo.1) + 1; // n > ...
        let mut n = nlo;
        while n <= nhi { out.push((((n * w - s - t), v128), ((n * w - s + t), v128))); n += 1; }
    }
}
/// closed [lo,hi] minus union of OPEN arcs: closed gap pieces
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
/// is [lo,hi] covered by CLOSED arcs (l,r)?
fn closed_cover(lo: F, hi: F, arcs: &mut Vec<(F, F)>) -> bool {
    arcs.retain(|a| le(lo, a.1) && le(a.0, hi));
    arcs.sort_unstable_by(|x, y| (x.0 .0 * y.0 .1).cmp(&(y.0 .0 * x.0 .1)));
    let mut cur: Option<F> = None;
    for &(s, e) in arcs.iter() {
        match cur { None => { if le(s, lo) { cur = Some(e); } else { return false; } }
                    Some(c) => { if le(s, c) { if lt(c, e) { cur = Some(e); } } else { return false; } } }
        if le(hi, cur.unwrap()) { return true; }
    }
    match cur { Some(c) => le(hi, c), None => false }
}
/// distance to nearest integer of the fraction P/Q (returns min(r, Q-r), Q)
fn dnum(p: i128, q: i128) -> (i128, i128) { let r = p.rem_euclid(q); (r.min(q - r), q) }

// ---------- R1: the explicit witness t = 1/(2M) ----------
fn r1_min(m: i64, u: &[(i64, i128)]) -> (i128, i64) {
    // x0 = 1/(2M) = 2M/W ; position*W = v*2M + s ; distance in units 1/W
    let mm = m as i128; let w = 4 * mm * mm; let mut best = (i128::MAX, 0);
    for &(v, s) in u { let d = dnum(v as i128 * 2 * mm + s, w).0; if d < best.0 { best = (d, v); } }
    best
}

// ---------- R0-1 ----------
fn r01(m: i64, bs: &[i64], label: &str) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let w = 4 * mm * mm;
    let u = build(m, bs);
    let (d0, vmin) = r1_min(m, &u);
    let a_ok = d0 >= 4 * mm;
    print!("M={} {} |U|={} : (a) t=1/(2M) lonely at 1/M: {} (min dist {}/W vs 4M={}, argmin speed {})", m, label, u.len(), a_ok, d0, 4 * mm, vmin);
    // windows
    let mut gaps_eta = 0usize; let mut ok_b = true; let mut ok_c = true; let mut grid_alive: BTreeSet<i128> = BTreeSet::new();
    let mut ok_pt = true; let mut pts0 = 0usize; let mut ok_cov = true; let mut maxw: f64 = 0.0;
    let mut arcs: Vec<(F, F)> = Vec::new();
    for wi in 0..2 * mm {
        let lo: F = (2 * mm * wi, 1); let hi: F = (2 * mm * (wi + 1), 1);
        // theta' = 1/M - eta  (open arcs, T = 4M-1)
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm - 1, &mut arcs);
        let gs = gaps_in(lo, hi, &mut arcs);
        for &(g1, g2) in &gs {
            gaps_eta += 1; grid_alive.insert(wi);
            // (b) within eta=1 unit of window ends : g in [lo, lo+1/W] or [hi-1/W, hi]
            let near_lo = le(lo, g1) && le(g2, (lo.0 + 1, 1)); let near_hi = le((hi.0 - 1, 1), g1) && le(g2, hi);
            if !(near_lo || near_hi) { ok_b = false; }
            // width in W-units (as float for report)
            let wd = (g2.0 * g1.1 - g1.0 * g2.1) as f64 / (g1.1 * g2.1) as f64; if wd > maxw { maxw = wd; }
            // (c) all base speeds 2j at both endpoints >= 1/M - 2 eta  <=> min*2M^2 >= (2M-1)*Q
            for g in [g1, g2] { let q = w * g.1; for j in 1..m { let (mn, q) = dnum(2 * j as i128 * g.0, q); if mn * 2 * mm * mm < (2 * mm - 1) * q { ok_c = false; } } }
        }
        // theta = 1/M exactly (T = 4M): alive points must be grid points
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !eq(g1, g2) { ok_pt = false; } else if eq(g1, lo) { pts0 += 1; } else if !eq(g1, hi) { ok_pt = false; } }
        // cover: closed arcs radius 1/M  (every x has a runner within <= 1/M)
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm, &mut arcs);
        // arcs_in lists open-arc intersections of the *forbidden* open arcs; for cover we need closed arcs of radius 1/M around
        // positions: use forbidden arcs of the complement: "within <= 1/M" = closed arcs  ||v x + s|| <= 1/M, built with the same code
        // but they are the closed arcs centred at (n W - s)/ (W v) : reuse with centre = same, half width T : endpoints identical
        // (open and closed arcs share endpoints) ; closed_cover treats them as closed.  Note arcs_in used strict inequalities for overlap
        // with the window interior, so also add arcs that merely touch the window: handled by widening the window below.
        let mut arcs2: Vec<(F, F)> = Vec::new(); arcs_in(&u, w, (lo.0 - 1, 1), (hi.0 + 1, 1), 4 * mm, &mut arcs2);
        if !closed_cover(lo, hi, &mut arcs2) { ok_cov = false; }
    }
    println!("\n   (b) A_eta within eta of grid: {} [{} gaps, {} windows nonempty, widest gap {:.3} units of 1/W (eta=1)] ; (c) base speeds >= 1/M-2eta on A_eta: {} ; A_0 only grid points: {} (window-left points {}) ; cover (max f_U <= 1/M): {}  [{:.1}s]",
        ok_b, gaps_eta, grid_alive.len(), maxw, ok_c, ok_pt, pts0, ok_cov, t0.elapsed().as_secs_f64());
}


// ---------- R2 at larger eta (eta in units of 1/W, eta <= delta/8 = M/2 units) : base speeds at distance >= 1/M-2eta on whole closed gaps ----------
fn r2eta(m: i64, bs: &[i64], eta: i128) {
    let mm = m as i128; let w = 4 * mm * mm; let u = build(m, bs); let mut arcs: Vec<(F, F)> = vec![];
    let (mut ngaps, mut bad, mut worst) = (0usize, 0usize, i128::MAX);
    for wi in 0..2 * mm {
        let lo: F = (2 * mm * wi, 1); let hi: F = (2 * mm * (wi + 1), 1);
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm - eta, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { ngaps += 1; let mut gbad = false;
            for j in 1..m { let j2 = 2 * j as i128;
                // integer inside [j2 g1, j2 g2] ?
                let q1 = w * g1.1; let q2 = w * g2.1;
                let c1 = -((-(j2 * g1.0)).div_euclid(q1)); let f2 = (j2 * g2.0).div_euclid(q2);
                if c1 <= f2 { gbad = true; worst = 0; break; }
                for (g, q) in [(g1, q1), (g2, q2)] { let (mn, _) = dnum(j2 * g.0, q); let marg = mn * 1 - (4 * mm - 2 * eta) * g.1; if marg < worst { worst = marg; } if marg < 0 { gbad = true; } }
            }
            if gbad { bad += 1; } }
    }
    println!("R2 test M={} B={:?} eta={} units (eta/delta = {:.4}) : gaps {} ; gaps violating 'all base speeds >= 1/M-2eta on whole gap': {} ; worst margin (units 1/(W v)) {}", m, bs, eta, eta as f64 / (w as f64 / mm as f64), ngaps, bad, worst);
}

// ---------- R1 scan over all M ----------
fn r1_scan() {
    for &b in &[1i64, 5, 7, 11, 13, 25] {
        let mut mism = 0; let mut tested = 0; let mut first_ok = 0; let mut last_fail = 0;
        for m in (96 * b + 1)..(96 * b + 400) { // rule applicable iff 192 b <= 2M-2
            if 192 * b > 2 * m as i64 - 2 { continue; }
            let u = build(m, &[b]); let d0 = r1_min(m, &u).0; let ok = d0 >= 4 * m as i128; tested += 1;
            let pred = 96 * b + 3 <= m; if ok != pred { mism += 1; }
            if ok && first_ok == 0 { first_ok = m; } if !ok { last_fail = m; }
        }
        println!("R1 scan b={}: M tested {} ; mismatches with (96b+3<=M) {} ; last failing M {} ; first passing M {}", b, tested, mism, last_fail, first_ok);
    }
    // also a mixed larger B at even/composite M
    for &m in &[128i64, 201, 1024, 1200, 3000] {
        let bs = admissible_scales(m); let u = build(m, &bs); let d0 = r1_min(m, &u).0;
        println!("R1 all-admissible B at M={} (|B|={}, max b {}): lonely at 1/(2M): {} ", m, bs.len(), bs.last().unwrap(), d0 >= 4 * m as i128);
    }
}

// ---------- R0-2 end-to-end ----------
#[derive(Clone, Copy)] struct Cl { rho: i128, q: i128, c: i128 }
fn run_e2e(m: i64, bs: &[i64], with_d: bool) {
    let t0 = std::time::Instant::now();
    let mm = m as i128; let w = 4 * mm * mm; let d: i128 = if with_d { 2 * mm } else { 1 }; let l: i128 = 15;
    let u = build(m, bs);
    // anchor A_U at theta = 1/M (points) and theta' = 1/M - eta (windows) over x in [0,1)
    let mut pts: Vec<F> = vec![]; let mut wins: Vec<(F, F)> = vec![]; let mut arcs: Vec<(F, F)> = vec![];
    for wi in 0..2 * mm {
        let lo: F = (2 * mm * wi, 1); let hi: F = (2 * mm * (wi + 1), 1);
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { assert!(eq(g1, g2)); if !eq(g1, hi) { pts.push(g1); } }
        arcs.clear(); arcs_in(&u, w, lo, hi, 4 * mm - 1, &mut arcs);
        for (g1, g2) in gaps_in(lo, hi, &mut arcs) { if !eq(g1, hi) || !eq(g1, g2) { wins.push((g1, g2)); } }
    }
    pts.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1))); pts.dedup_by(|a, b| eq(*a, *b));
    println!("M={} B={:?} with_D={} : |A_U(1/M)|={} grid points ; A_U(1/M-eta) windows={} [{:.1}s]", m, bs, with_d, pts.len(), wins.len(), t0.elapsed().as_secs_f64());
    // class pool: c = rho mod Q (units), Z-class (0,Q): c=1
    let mut pool: Vec<Cl> = vec![];
    for &q in &[3i128, 5, 15] { for rho in 0..q { let c = if rho == 0 { 1 } else { rho }; if gcd(c, q) != 1 { continue; } pool.push(Cl { rho, q, c }); } }
    let np = pool.len();
    let clash = |a: &Cl, b: &Cl| a.q == b.q && a.c == b.c && a.rho != b.rho;
    // kill masks at lifted points (theta = 1/M): class g kills point iff dist < 1/M
    // gadget phase at t=(x+mlift)/L : [d c (N + mlift W v) - c rho W v] / (q W v)
    let phase = |g: &Cl, x: F, ml: i128| -> (i128, i128) { let (n, v) = x; (d * g.c * (n + ml * w * v) - g.c * g.rho * w * v, g.q * w * v) };
    let mut masks: HashMap<u32, usize> = HashMap::new();
    for &x in &pts { for ml in 0..l {
        let mut mk = 0u32; for (gi, g) in pool.iter().enumerate() { let (p, q) = phase(g, x, ml); let (mn, q) = dnum(p, q); let v = x.1; // dist >= 1/M <=> mn >= 4M * Q * v
            if mn < 4 * mm * g.q * v { mk |= 1 << gi; } let _ = q; }
        *masks.entry(mk).or_insert(0) += 1; } }
    // windows at theta' : per class classification
    struct Wd { dead: u32, part: u32, arcs: Vec<(usize, F, F)>, lo: F, hi: F }
    let mut wd: Vec<Wd> = vec![];
    for &(g1, g2) in &wins { for ml in 0..l {
        let mut dead = 0u32; let mut part = 0u32; let mut arcl: Vec<(usize, F, F)> = vec![];
        for (gi, g) in pool.iter().enumerate() {
            // f(x) = (d c (N/(W v) + ml) - c rho)/q ; arcs where ||f|| < (4M-1)/W ; x = (q n - d c ml + c rho +- q T/W) /(d c)
            let f_floor = |x: F| -> i128 { let (p, q) = phase(g, x, ml); p.div_euclid(q) };
            let (n0, n1) = (f_floor(g1) - 1, f_floor(g2) + 1);
            let mut cov = false; let mut touched = false;
            for n in n0..=n1 {
                // endpoint x = (W (q n - d c ml + c rho) -/+ q T) / (W d c)   as (num, den) with den = d c * (W/W)... express as F=(N,v): N/(W v) => N = W*(...) -/+ q*T ... den v = d*c
                let base = g.q * n - d * g.c * ml + g.c * g.rho; let tt = g.q * (4 * mm - 1);
                let l_ = (w * base - tt, d * g.c); let r_ = (w * base + tt, d * g.c);
                // open arc (l_,r_) ; intersects the closed window iff l_ < g2 and g1 < r_
                if lt(l_, g2) && lt(g1, r_) { touched = true; arcl.push((gi, l_, r_)); if lt(l_, g1) && lt(g2, r_) { cov = true; } }
            }
            if cov { dead |= 1 << gi; } else if touched { part |= 1 << gi; }
        }
        wd.push(Wd { dead, part, arcs: arcl, lo: g1, hi: g2 });
    } }
    let npart = wd.iter().filter(|x| x.part != 0).count();
    println!("   classes in pool {} ; distinct kill masks at points {} ; windows {} (with some partially hit class: {}) [{:.1}s]", np, masks.len(), wd.len(), npart, t0.elapsed().as_secs_f64());
    // enumerate systems
    let (mut nsys, mut ncov, mut ncovbad_pt, mut ncovbad_win, mut nnc, mut nncbad) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for s in 1u32..(1u32 << np) {
        let mut okset = true; let sel: Vec<usize> = (0..np).filter(|&i| s >> i & 1 == 1).collect();
        'o: for &i in &sel { for &j in &sel { if clash(&pool[i], &pool[j]) { okset = false; break 'o; } } }
        if !okset { continue; }
        nsys += 1;
        let covering = (0..15i128).all(|y| sel.iter().any(|&i| y % pool[i].q == pool[i].rho));
        let alive_pt = masks.keys().any(|&mk| mk & s == 0);
        // theta' windows
        let mut alive_win = false;
        if covering { for x in &wd { if x.dead & s != 0 { continue; }
            if x.part & s == 0 { alive_win = true; break; }
            let mut ar: Vec<(F, F)> = x.arcs.iter().filter(|a| s >> a.0 & 1 == 1).map(|a| (a.1, a.2)).collect();
            if !gaps_in(x.lo, x.hi, &mut ar).is_empty() { alive_win = true; break; } } }
        if covering { ncov += 1; if alive_pt { ncovbad_pt += 1; } if alive_win { ncovbad_win += 1; } }
        else { nnc += 1; if !alive_pt { nncbad += 1; } }
    }
    println!("   systems {} : covering {} (alive point at 1/M: {} ; alive window at 1/M-eta: {})  non-covering {} (NO alive point at 1/M: {})  [{:.1}s]  => dichotomy {}",
        nsys, ncov, ncovbad_pt, ncovbad_win, nnc, nncbad, t0.elapsed().as_secs_f64(), if ncovbad_pt == 0 && ncovbad_win == 0 && nncbad == 0 { "HOLDS" } else { "FAILS" });
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "r1scan" => r1_scan(),
        "r01" => { let m: i64 = a[2].parse().unwrap(); let bs: Vec<i64> = if a[3] == "all" { admissible_scales(m) } else { a[3].split(',').map(|x| x.parse().unwrap()).collect() }; r01(m, &bs, &a[3]); }
        "e2e" => { let m: i64 = a[2].parse().unwrap(); let bs: Vec<i64> = a[3].split(',').map(|x| x.parse().unwrap()).collect(); run_e2e(m, &bs, a[4] == "D"); }
        "r2eta" => { let m: i64 = a[2].parse().unwrap(); let bs: Vec<i64> = a[3].split(',').map(|x| x.parse().unwrap()).collect(); r2eta(m, &bs, a[4].parse().unwrap()); }
        _ => panic!("mode"),
    }
}
