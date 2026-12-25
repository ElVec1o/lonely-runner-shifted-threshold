// r2: Prop L (local phase-extremality) and box robustness; exact i128. Units W = 64 M^3 (1/W).
// 1/M = 64 M^2 units; 1/(4M^2) = 16 M units; tau grid 1/(64M^3) = 1 unit. x = (N, v) = N/(W v).
// usage: r2 t1|t2|t3 M bs(1 | 1,5,7) [trials] [seed]
use std::collections::HashMap;
type F = (i128, i128);
fn lt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn dnum(p: i128, q: i128) -> i128 { let r = p.rem_euclid(q); r.min(q - r) }
struct Cfg { m: i128, w: i128, base: Vec<(i64, i128)>, kind: Vec<u8> } // kind: 0 base untouched, 1 rephased, 2 added
fn build(m: i64, bs: &[i64]) -> Cfg {
    let mm = m as i128; let w = 64 * mm * mm * mm;
    let mut mp: HashMap<i64, (i128, u8)> = HashMap::new();
    for j in 1..m { mp.insert(2 * j, (0, 0)); }
    for &b in bs {
        for c in [8i64, 32, 192] { assert!(mp.remove(&(c * b)).is_some()); }
        for c in [12i64, 24, 48, 96] { *mp.get_mut(&(c * b)).unwrap() = (32 * mm * mm * (mm + 1), 1); }
        for c in [16i64, 64] { *mp.get_mut(&(c * b)).unwrap() = (-64 * mm * mm, 1); }
        for c in [3i64, 9] { assert!(mp.insert(c * b, (16 * mm * mm * mm, 2)).is_none()); }
    }
    let mut v: Vec<(i64, (i128, u8))> = mp.into_iter().collect(); v.sort();
    Cfg { m: mm, w, base: v.iter().map(|x| (x.0, x.1 .0)).collect(), kind: v.iter().map(|x| x.1 .1).collect() }
}
fn arcs_in(u: &[(i64, i128)], w: i128, lo: F, hi: F, t: i128, out: &mut Vec<(F, F)>) {
    for &(v, s) in u {
        let v128 = v as i128;
        let tp = v128 * hi.0 + (s + t) * hi.1;
        let top = tp.div_euclid(w * hi.1);
        let nhi = if tp.rem_euclid(w * hi.1) == 0 { top - 1 } else { top };
        let nlo = (v128 * lo.0 + (s - t) * lo.1).div_euclid(w * lo.1) + 1;
        let mut n = nlo;
        while n <= nhi { out.push((((n * w - s - t), v128), ((n * w - s + t), v128))); n += 1; }
    }
}
fn has_gap(lo: F, hi: F, arcs: &mut Vec<(F, F)>) -> bool {
    arcs.sort_unstable_by(|x, y| (x.0 .0 * y.0 .1).cmp(&(y.0 .0 * x.0 .1)));
    let mut fr = lo;
    for &(s, e) in arcs.iter() { if le(fr, s) { return le(fr, hi); } if lt(fr, e) { fr = e; } if lt(hi, fr) { return false; } }
    le(fr, hi)
}
// alive at level T within windows [c-r, c+r] for centres c = a*32 M^2 (a in list); full line: r = 16 M^2 (half a grid cell), all a
fn alive(u: &[(i64, i128)], m: i128, w: i128, alist: &[i128], r: i128, t: i128, arcs: &mut Vec<(F, F)>) -> bool {
    for &a in alist {
        let c = a * 32 * m * m; let lo: F = (c - r, 1); let hi: F = (c + r, 1);
        arcs.clear(); arcs_in(u, w, lo, hi, t, arcs);
        if has_gap(lo, hi, arcs) { return true; }
    }
    false
}
fn shifted(cfg: &Cfg, e: &[i128]) -> Vec<(i64, i128)> { cfg.base.iter().zip(e.iter()).map(|(b, x)| (b.0, b.1 + x)).collect() }
struct Rng(u64); impl Rng { fn n(&mut self, k: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 % k } }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a[1].as_str(); let m: i64 = a[2].parse().unwrap();
    let bs: Vec<i64> = a[3].split(',').map(|x| x.parse().unwrap()).collect();
    let trials: usize = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(2000);
    let mut rng = Rng(a.get(5).map(|s| s.parse().unwrap()).unwrap_or(88172645463325252));
    let cfg = build(m, &bs); let mm = cfg.m; let w = cfg.w; let n = cfg.base.len();
    let t0 = 64 * mm * mm; let eps0 = 16 * mm; // 1/M and 1/(4M^2)
    let all_a: Vec<i128> = (0..2 * mm).collect();
    let coprime_a: Vec<i128> = (0..2 * mm).filter(|&x| gcd(x, mm) == 1).collect();
    let t_start = std::time::Instant::now();
    let idx: HashMap<i64, usize> = cfg.base.iter().enumerate().map(|(i, b)| (b.0, i)).collect();
    // modular inverse mod M
    let inv = |x: i128| -> i128 { let mut r = 1i128; let mut b = x.rem_euclid(mm); let mut e = mm - 2; while e > 0 { if e & 1 == 1 { r = r * b % mm; } b = b * b % mm; e >>= 1; } r };
    let is_prime = (2..mm).take_while(|d| d * d <= mm).all(|d| mm % d != 0);
    // clean analysis
    let mut clean = vec![false; 2 * mm as usize]; let mut t1_ok_i = true; let mut t1_ok_i_cnt = 0; let mut t1_bad = vec![];
    for &aa in &coprime_a {
        let jp = inv(aa); let jm = mm - jp; let (vp, vm) = (2 * jp as i64, 2 * jm as i64);
        let (ip, im) = (idx.get(&vp), idx.get(&vm));
        let mut cl = ip.is_some() && im.is_some() && cfg.base[*ip.unwrap()].1 == 0 && cfg.base[*im.unwrap()].1 == 0;
        let mut dist: Vec<i128> = vec![];
        for i in 0..n { let (v, s) = cfg.base[i]; let d = dnum(v as i128 * aa * 32 * mm * mm + s, w); dist.push(d);
            if cfg.kind[i] == 1 && d <= t0 { cl = false; } if cfg.kind[i] == 2 && d < t0 { cl = false; } }
        if cl { clean[aa as usize] = true;
            let fmin = *dist.iter().min().unwrap(); let at: Vec<usize> = (0..n).filter(|&i| dist[i] == t0).collect();
            let mut ok = fmin == t0 && at.len() == 2 && cfg.base[at[0]].0 as i128 * 0 == 0;
            let want: Vec<i64> = { let mut x = vec![vp, vm]; x.sort(); x };
            let got: Vec<i64> = at.iter().map(|&i| cfg.base[i].0).collect(); if got != want { ok = false; }
            for i in 0..n { if !at.contains(&i) && dist[i] * 4 < 5 * t0 { ok = false; } }
            t1_ok_i_cnt += 1; if !ok { t1_ok_i = false; t1_bad.push(aa); } }
    }
    let ncop = coprime_a.len(); let nclean = coprime_a.iter().filter(|&&x| clean[x as usize]).count();
    let npair = coprime_a.iter().filter(|&&x| clean[x as usize] && clean[((2 * mm - x) % (2 * mm)) as usize]).count();
    if mode == "t1" {
        println!("T1 M={} (prime: {}) B={:?} : a with gcd(a,M)=1: {} ; clean: {} ; unclean: {} (bound 76|B| = {}) ; a with a and -a both clean: {} (bound 2(M-1)-152|B| = {}) ; prediction (i) at every clean a (f = 1/M exactly, exactly runners 2j+,2j- at distance 1/M, others >= 5/(4M)): checked {} , all hold: {} {:?}",
            m, is_prime, bs, ncop, nclean, ncop - nclean, 76 * bs.len(), npair, 2 * (mm - 1) - 152 * bs.len() as i128, t1_ok_i_cnt, t1_ok_i, &t1_bad[..t1_bad.len().min(5)]);
        return;
    }
    let clean_list: Vec<i128> = coprime_a.iter().cloned().filter(|&x| clean[x as usize]).collect();
    let mut arcs: Vec<(F, F)> = Vec::new();
    // ML bracket (units): largest T with a gap, using windows radius r around all grid points (valid for |e| <= eps0 : pinning radius eps0) or full line
    let ml_bracket = |u: &[(i64, i128)], r: i128, lo_t: i128, hi_t: i128, arcs: &mut Vec<(F, F)>| -> i128 {
        // invariant: alive at lo (assumed) , dead at hi+1 ; returns largest alive T in [lo_t,hi_t], or lo_t-1 if none
        if !alive(u, mm, w, &all_a, r, lo_t, arcs) { return lo_t - 1; }
        let (mut lo, mut hi) = (lo_t, hi_t);
        while lo < hi { let mid = (lo + hi + 1) / 2; if alive(u, mm, w, &all_a, r, mid, arcs) { lo = mid; } else { hi = mid - 1; } }
        lo
    };
    let alive_quick = |u: &[(i64, i128)], arcs: &mut Vec<(F, F)>| -> bool {
        // certified: look in clean windows first (exact positive witness), else all windows (radius eps0+1), else full line
        if alive(u, mm, w, &clean_list, eps0 + 1, t0, arcs) { return true; }
        if alive(u, mm, w, &all_a, eps0 + 1, t0, arcs) { return true; }
        alive(u, mm, w, &all_a, 16 * mm * mm, t0, arcs)
    };
    if mode == "t2" {
        let mut viol = 0usize; let mut quick_fail = 0usize;
        for _ in 0..trials { let e: Vec<i128> = (0..n).map(|_| rng.n((2 * eps0 + 1) as u64) as i128 - eps0).collect(); let u = shifted(&cfg, &e);
            if !alive_quick(&u, &mut arcs) { viol += 1; quick_fail += 1; } }
        println!("T2 M={} B={:?}: random perturbations (uniform integer grid, |e|<=1/(4M^2)): trials {} violations (ML<1/M): {} [{:.1}s]", m, bs, trials, viol, t_start.elapsed().as_secs_f64()); let _ = quick_fail;
        // A1
        let e1: Vec<i128> = (0..n).map(|i| if cfg.kind[i] == 0 { -eps0 } else { 0 }).collect(); let u1 = shifted(&cfg, &e1);
        let b1 = ml_bracket(&u1, eps0 + 1, t0, t0 + eps0 + 1, &mut arcs);
        println!("T2 A1 (all base runners -1/(4M^2)): ML - 1/M in [{} , {}) units of 1/(64M^3) (1/(4M^2) = {} units) ; prediction 'exactly 0' {}", b1 - t0, b1 - t0 + 1, eps0, if b1 == t0 { "CONFIRMED" } else { "NOT confirmed (ML strictly above 1/M, see report)" });
        // A2 over clean pairs (sample if many)
        let pairs: Vec<i128> = clean_list.iter().cloned().filter(|&x| x < mm && clean[((2 * mm - x) % (2 * mm)) as usize]).collect();
        let mut a2_dead_a = 0usize; let mut a2_alive_neg = 0usize; let mut a2_tot = 0usize; let mut a2_minml = i128::MAX; let mut a2_cnt_ml = 0usize;
        let lim = if m > 300 { 30 } else { pairs.len() };
        for (pi, &aa) in pairs.iter().enumerate() { if pi >= lim { break; }
            let jp = inv(aa); let jm = mm - jp; let (ip, im) = (idx[&(2 * jp as i64)], idx[&(2 * jm as i64)]);
            let mut e = vec![0i128; n]; e[ip] = -eps0; e[im] = eps0; let u = shifted(&cfg, &e);
            a2_tot += 1;
            let dead_a = !alive(&u, mm, w, &[aa], eps0, t0, &mut arcs);                // within 1/(4M^2) of tau_a
            let alive_neg = alive(&u, mm, w, &[2 * mm - aa], eps0 / 2 + 1, t0, &mut arcs); // within 1/(8M^2) of tau_{-a}
            if dead_a { a2_dead_a += 1; } if alive_neg { a2_alive_neg += 1; }
            if a2_cnt_ml < 25 { a2_cnt_ml += 1; let b = ml_bracket(&u, eps0 + 1, t0, t0 + eps0 + 1, &mut arcs); if b - t0 < a2_minml { a2_minml = b - t0; } }
        }
        println!("T2 A2 (contact pair e_+=-eps0,e_-=+eps0): pairs tested {} ; no good point within 1/(4M^2) of tau_a: {} ; good point within 1/(8M^2) of tau_-a: {} ; min over first {} pairs of (ML-1/M) lower bracket: {} units [{:.1}s]", a2_tot, a2_dead_a, a2_alive_neg, a2_cnt_ml, a2_minml, t_start.elapsed().as_secs_f64());
        // A3 greedy coordinate descent
        let passes = if m <= 131 { 3 } else if m <= 211 { 2 } else { 1 };
        let mut e = e1.clone(); let mut cur = ml_bracket(&shifted(&cfg, &e), eps0 + 1, t0, t0 + eps0 + 1, &mut arcs); let mut evals = 1;
        let nco = if m > 300 { 10 } else { n };
        for _ in 0..passes { for _ in 0..nco { let i = rng.n(n as u64) as usize;
            for cand in [-eps0, 0, eps0] { if cand == e[i] { continue; } let old = e[i]; e[i] = cand; let v = ml_bracket(&shifted(&cfg, &e), eps0 + 1, t0, t0 + eps0 + 1, &mut arcs); evals += 1;
                if v < cur { cur = v; } else { e[i] = old; } } } }
        println!("T2 A3 (greedy coordinate descent from A1, {} passes, {} evals, coords from {{-eps0,0,eps0}}): final ML - 1/M in [{} , {}) units ; floor 1/M predicted: {}", passes, evals, cur - t0, cur - t0 + 1, if cur >= t0 { "respected" } else { "VIOLATED" });
    }
    if mode == "t3" {
        let radii: Vec<(&str, i128)> = vec![("1/(2M^2)", 32 * mm), ("1/M^2", 64 * mm), ("1/(4M)", 16 * mm * mm), ("1/(2M)", 32 * mm * mm)];
        for (name, rho) in radii {
            let full = 16 * mm * mm; let hi_t = t0 + rho; let lo_t = t0 / 2;
            let mut best = i128::MAX; let mut bestvec: Vec<i128> = vec![]; let mut evals = 0;
            // random trials
            for _ in 0..trials { let e: Vec<i128> = (0..n).map(|_| ((rng.n(2 * rho as u64 + 1)) as i128) - rho).collect(); let v = ml_bracket(&shifted(&cfg, &e), full, lo_t, hi_t, &mut arcs); evals += 1; if v < best { best = v; bestvec = e.clone(); } }
            let rbest = best;
            // greedy from s* and from best random, coordinate moves in {-rho,0,rho} plus {-rho/2, rho/2}
            for start in 0..2 {
                let mut e = if start == 0 { vec![0i128; n] } else { bestvec.clone() };
                let mut cur = ml_bracket(&shifted(&cfg, &e), full, lo_t, hi_t, &mut arcs); evals += 1;
                let tl = std::time::Instant::now();
                'o: for _ in 0..4 { for _ in 0..n { if tl.elapsed().as_secs() > 25 { break 'o; } let i = rng.n(n as u64) as usize;
                    for cand in [-rho, -rho / 2, rho / 2, rho, 0] { if cand == e[i] { continue; } let old = e[i]; e[i] = cand; let v = ml_bracket(&shifted(&cfg, &e), full, lo_t, hi_t, &mut arcs); evals += 1; if v < cur { cur = v; } else { e[i] = old; } } } }
                if cur < best { best = cur; bestvec = e.clone(); }
            }
            let uv = shifted(&cfg, &bestvec);
            // independent re-check of the best value: alive at best and dead at best+1 via full line with the other window layout (radius = half cell, same code) plus direct f at the witness not needed
            let alive_at_best = alive(&uv, mm, w, &all_a, full, best, &mut arcs); let dead_next = !alive(&uv, mm, w, &all_a, full, best + 1, &mut arcs);
            println!("T3 M={} rho={} ({} units): smallest ML found: bracket [{} , {}) units, i.e. ML - 1/M in [{} , {}) units ; random-trial best {} ; evals {} ; recheck alive@best {} dead@best+1 {} ; {} [{:.0}s]", m, name, rho, best, best + 1, best - t0, best - t0 + 1, rbest - t0, evals, alive_at_best, dead_next,
                if best < t0 { "BELOW 1/M: PE COUNTEREXAMPLE CANDIDATE" } else { "no value below 1/M" }, t_start.elapsed().as_secs_f64());
            if best < t0 { println!("  phase vector e (units 1/(64M^3), added to s*): {:?}", bestvec); }
        }
    }
}
