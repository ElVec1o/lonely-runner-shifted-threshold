// r3: heuristic global probe of PE(M,{1}) (phase vector with ML(U;s) < 1/M ?).
// Search objective: f64 uncovered measure D(s) of the circle by OPEN arcs of radius gamma-shrunk delta' = (1-g)/M ; D = 0 would give ML < 1/M (then verified EXACTLY in integers).
// Phases live on the grid (1/W)Z, W = 4 M K.  Exact verification uses integer arc sweeps (x=(N,v)=N/(W v)).
// usage: r3 k1 secs | r3 search M U|K2 secs threads K
use std::time::Instant;
type F = (i128, i128);
fn lt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn le(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
struct Rng(u64); impl Rng { fn u(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn f(&mut self) -> f64 { (self.u() >> 11) as f64 / (1u64 << 53) as f64 } fn n(&mut self, k: u64) -> u64 { self.u() % k } }

fn uncovered(v: &[i64], k: &[i64], w: i64, delta: f64, buf: &mut Vec<(f64, f64)>) -> f64 {
    buf.clear();
    for i in 0..v.len() {
        let vi = v[i] as f64; let s = k[i].rem_euclid(w) as f64 / w as f64;
        // arcs (n - s -/+ delta)/v, n such that intersects [0,1]
        let nmin = (s - delta).floor() as i64 - 0; let nmax = (vi + s + delta).ceil() as i64;
        for n in nmin..=nmax { let a = (n as f64 - s - delta) / vi; let b = (n as f64 - s + delta) / vi; if b > 0.0 && a < 1.0 { buf.push((a.max(0.0), b.min(1.0))); } }
    }
    buf.sort_unstable_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
    let mut cov = 0.0f64; let mut reach = 0.0f64; let mut unc = 0.0f64;
    for &(a, b) in buf.iter() { if a > reach { unc += a - reach; } if b > reach { reach = b; } } let _ = cov; cov = 0.0; let _ = cov;
    if reach < 1.0 { unc += 1.0 - reach; }
    unc
}
// ML by bisection on delta (uncovered measure is positive iff some point survives only for closed vs open; use measure > 1e-13 as 'gap')
fn ml_f64(v: &[i64], k: &[i64], w: i64, buf: &mut Vec<(f64, f64)>) -> f64 {
    let (mut lo, mut hi) = (0.0f64, 0.5f64);
    for _ in 0..40 { let mid = 0.5 * (lo + hi); if uncovered(v, k, w, mid, buf) > 1e-12 { lo = mid; } else { hi = mid; } }
    lo
}
// EXACT: is there t with all runners at distance >= T/W (T integer), i.e. ML >= T/W ?  (open arcs radius T/W; gap incl. isolated points)
fn exact_alive(v: &[i64], k: &[i64], w: i128, t: i128) -> bool {
    let mut arcs: Vec<(F, F)> = vec![];
    for i in 0..v.len() { let vi = v[i] as i128; let s = k[i] as i128;
        // arcs x with n*W - s -/+ t over (W v) intersecting [0,1]: n in [?]
        for n in -2..=(vi + 2) { let l: F = (n * w - s - t, vi); let r: F = (n * w - s + t, vi); if lt((0, 1), r) && lt(l, (w, 1)) { arcs.push((l, r)); } } }
    arcs.sort_by(|x, y| (x.0 .0 * y.0 .1).cmp(&(y.0 .0 * x.0 .1)));
    let lo: F = (0, 1); let hi: F = (w, 1); let mut fr = lo;
    for &(s, e) in arcs.iter() { if le(fr, s) { return le(fr, hi); } if lt(fr, e) { fr = e; } if lt(hi, fr) { return false; } }
    le(fr, hi)
}
// independent evaluator: candidate-time enumeration, ML >= T/W ?  maximum is at candidate times (k - s_i - s_j)/(v_i+v_j) or single-runner peaks; we test f(t) >= T/W at each candidate (+ both-sided closure)
fn exact_ml_ge_candidates(v: &[i64], k: &[i64], w: i128, t: i128) -> bool {
    let n = v.len();
    let f_ge = |num: i128, den: i128| -> bool { // time = num/den ; runner i position v_i num/den + k_i/W
        for i in 0..n { let p = v[i] as i128 * num * w + k[i] as i128 * den; let q = den * w; let r = p.rem_euclid(q); let d = r.min(q - r); if d * w < t * q { return false; } } true };
    for i in 0..n { for j in i..n { let den = (v[i] + v[j]) as i128 * w;
        // (v_i+v_j) t + s_i + s_j = integer  => t = (m W - k_i - k_j) / (W (v_i+v_j)); m over one period of t in [0,1)
        for mm in 0..=(v[i] + v[j]) as i128 { let num = mm * w - k[i] as i128 - k[j] as i128; let nn = num.rem_euclid(den); if f_ge(nn, den) { return true; } }
        if i == j { for mm in 0..(v[i] as i128) { // peak: v t + s = 1/2 + m  -> t = ((2m+1) W - 2 k)/ (2 W v)
            let num = (2 * mm + 1) * w - 2 * k[i] as i128; let den2 = 2 * w * v[i] as i128; if f_ge(num.rem_euclid(den2), den2) { return true; } } } } }
    false
}
fn poli(m: i64, kk: i64, extra: Option<(i64, i64)>, bs: &[i64]) -> (Vec<i64>, Vec<i64>, i64) {
    // P_{M,{1}} phases in units 1/W, W=4MK ; extra: Some((Mprime, _)) uses Poliakova-type shifts built from Mprime (structured starts)
    let w = 4 * m * kk; let mp = extra.map(|x| x.0).unwrap_or(m);
    let mut sp: std::collections::BTreeMap<i64, i64> = (1..m).map(|j| (2 * j, 0)).collect();
    // shifts: (Mp+1)/(2 Mp) and -1/Mp in units 1/W (rounded to nearest grid unit)
    let half = ((mp + 1) as f64 / (2.0 * mp as f64) * w as f64).round() as i64; let neg = (-(w as f64) / mp as f64).round() as i64; let quarter = w / 4;
    for &b in bs {
        let exist = |c: i64| 192 * b <= 2 * m - 2 || c * b <= 2 * m - 2;
        for c in [8i64, 32, 192] { if exist(c) { sp.remove(&(c * b)); } }
        for c in [12i64, 24, 48, 96] { if let Some(e) = sp.get_mut(&(c * b)) { *e = half; } }
        for c in [16i64, 64] { if let Some(e) = sp.get_mut(&(c * b)) { *e = neg; } }
        if extra.is_none() { for c in [3i64, 9] { sp.insert(c * b, quarter); } }
    }
    (sp.keys().cloned().collect(), sp.values().cloned().collect(), w)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t0 = Instant::now();
    if a[1] == "k1" {
        let secs: f64 = a[2].parse().unwrap(); let v = vec![1i64, 2, 3, 4, 5]; let w = 376i64; let mut buf = vec![]; let mut rng = Rng(0x9E3779B97F4A7C15);
        let mut best = 1.0f64; let mut bk = vec![0i64; 5]; let mut starts = 0; let mut evals = 0u64;
        while t0.elapsed().as_secs_f64() < secs {
            starts += 1; let mut k: Vec<i64> = (0..5).map(|i| if i == 0 { 0 } else { rng.n(w as u64) as i64 }).collect();
            let mut cur = ml_f64(&v, &k, w, &mut buf); evals += 1; let mut temp = 0.02;
            for _ in 0..4000 { let i = 1 + rng.n(4) as usize; let old = k[i]; k[i] = (k[i] + rng.n(2 * 40 + 1) as i64 - 40).rem_euclid(w);
                let nv = ml_f64(&v, &k, w, &mut buf); evals += 1; if nv <= cur || rng.f() < ((cur - nv) / temp).exp() { cur = nv; if cur < best { best = cur; bk = k.clone(); } } else { k[i] = old; } temp *= 0.999; }
        }
        println!("K1 search: starts {} evals {} best ML (f64) {:.9} = {:.3} * (1/94) ; target 15/94 = {:.9} ; best phases (units 1/376) {:?} ; exact check at 15/94 (T=60/376 ... ) : alive@60/376 = {} ; alive@61/376 = {}", starts, evals, best, best * 94.0, 15.0 / 94.0, bk, exact_alive(&v, &bk, 376, 60), exact_alive(&v, &bk, 376, 61));
        println!("  (15/94 = 60/376 exactly; 'alive@60' means ML >= 15/94 ; 'alive@61' false means ML < 61/376)");
        return;
    }
    // search
    let m: i64 = a[2].parse().unwrap(); let set = a[3].clone(); let secs: f64 = a[4].parse().unwrap(); let nth: usize = a[5].parse().unwrap(); let kk: i64 = a[6].parse().unwrap();
    let (v, k_star, w) = if set == "U" { poli(m, kk, None, &[1]) } else { let w = 4 * m * kk; ((1..m).map(|j| 2 * j).collect::<Vec<_>>(), vec![0i64; (m - 1) as usize], w) };
    let n = v.len();
    println!("set {} M={} |V|={} W={} K={} threads={} secs={}", set, m, n, w, kk, nth, secs);
    let gam = 0.02; let delta = (1.0 - gam) / m as f64;
    { let mut buf = vec![]; let d0 = uncovered(&v, &k_star, w, delta, &mut buf); let ml = ml_f64(&v, &k_star, w, &mut buf);
      println!("start s*: D(0.98/M) = {:.3e}, ML(f64) = {:.9} vs 1/M = {:.9} ; exact alive@1/M (T=4K={}): {} ; alive@T+1: {}", d0, ml, 1.0 / m as f64, 4 * kk, exact_alive(&v, &k_star, w as i128, 4 * kk as i128), exact_alive(&v, &k_star, w as i128, 4 * kk as i128 + 1)); }
    let vref = &v; let kref = &k_star; let is_u = set == "U";
    let results: Vec<(f64, f64, Vec<i64>, u64, u64, String)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..nth).map(|th| { sc.spawn(move || {
            let mut rng = Rng(0x2545F4914F6CDD1D ^ ((th as u64 + 1) * 0x9E3779B97F4A7C15)); let mut buf = vec![];
            let mut best = (f64::MAX, vec![]); let mut evals = 0u64; let mut starts = 0u64; let tstart = Instant::now();
            let kind = ["basin-of-s*", "structured", "random"][th % 3];
            while tstart.elapsed().as_secs_f64() < secs {
                starts += 1;
                let mut k: Vec<i64> = match kind {
                    "basin-of-s*" => kref.clone(),
                    "structured" => { let which = starts % 4; let mp = if which < 2 { m - 1 } else { m + 1 };
                        let mut k = if is_u { let (_, ks, _) = poli(m, kk, None, &[1]); ks } else { kref.clone() };
                        // rephase speeds belonging to scales b' = 5,7 and (for which odd) Poliakova-type shifts with M' in {M-1,M+1}
                        let half = ((mp + 1) as f64 / (2.0 * mp as f64) * w as f64).round() as i64; let neg = (-(w as f64) / mp as f64).round() as i64;
                        for (i, &vi) in vref.iter().enumerate() { for &b in &[5i64, 7] { for c in [12i64, 24, 48, 96] { if vi == c * b { k[i] = half; } } for c in [16i64, 64] { if vi == c * b { k[i] = neg; } } } }
                        if which % 2 == 1 { for (i, &vi) in vref.iter().enumerate() { for c in [12i64, 24, 48, 96] { if vi == c { k[i] = half; } } for c in [16i64, 64] { if vi == c { k[i] = neg; } } } }
                        k }
                    _ => (0..n).map(|_| rng.n(w as u64) as i64).collect(),
                };
                let mut cur = (uncovered(vref, &k, w, delta, &mut buf) + 1e-9).ln(); evals += 1; let mut temp = if kind == "random" { 0.5 } else { 0.1 };
                let steps = if kind == "random" { 20000 } else { 60000 };
                for _ in 0..steps {
                    if tstart.elapsed().as_secs_f64() >= secs { break; }
                    let i = rng.n(n as u64) as usize; let old = k[i]; let amp = (w as f64 * 10f64.powf(-3.5 * rng.f())).max(1.0);
                    let dlt = ((rng.f() * 2.0 - 1.0) * amp).round() as i64; if dlt == 0 { continue; } k[i] = (k[i] + dlt).rem_euclid(w);
                    let nv = (uncovered(vref, &k, w, delta, &mut buf) + 1e-9).ln(); evals += 1;
                    if nv <= cur || rng.f() < ((cur - nv) / temp).exp() { cur = nv; if cur < best.0 { best = (cur, k.clone()); } } else { k[i] = old; }
                    temp = (temp * 0.99993).max(0.002);
                }
                if kind == "basin-of-s*" || kind == "structured" { /* restart from same start with new seed */ }
                if best.0 < (1e-9f64).ln() + 0.5 { break; } // D ~ 0 : hit candidate
            }
            let d = best.0.exp() - 1e-9; let ml = if best.1.is_empty() { f64::NAN } else { ml_f64(vref, &best.1, w, &mut buf) };
            (d, ml, best.1, evals, starts, kind.to_string())
        }) }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for (d, ml, kv, ev, st, kind) in &results {
        let (ea, ea1) = if kv.is_empty() { (false, false) } else { (exact_alive(&v, kv, w as i128, 4 * kk as i128), exact_alive(&v, kv, w as i128, 4 * kk as i128 + 1)) };
        println!("thread {:>12}: starts {} evals {} ; best D(0.98/M) = {:.3e} ; ML(f64) of that state = {:.9} (1/M = {:.9}, diff {:+.3e}) ; exact: ML >= 1/M : {} ; ML >= 1/M + 1 grid unit : {}", kind, st, ev, d, ml, 1.0 / m as f64, ml - 1.0 / m as f64, ea, ea1);
        if !ea && !kv.is_empty() { println!("  *** CANDIDATE HIT: exact says ML < 1/M ; phases (units 1/{}) {:?} ; independent candidate-time check ML>=1/M : {}", w, kv, exact_ml_ge_candidates(&v, kv, w as i128, 4 * kk as i128)); }
    }
    println!("done [{:.0}s]", t0.elapsed().as_secs_f64());
}
