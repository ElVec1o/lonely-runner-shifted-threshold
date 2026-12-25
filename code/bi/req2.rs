// req2: parameter table, Lemma B, Lemma C, thresholds, old lemma.  Written from the definitions.
// Integer arithmetic u128 (saturating for Theta_k); f64 only for bit lengths and Part E (stated).
use std::time::Instant;

fn sieve(n: usize) -> Vec<u64> {
    let mut s = vec![true; n + 1]; s[0] = false; s[1] = false;
    let mut i = 2; while i * i <= n { if s[i] { let mut j = i * i; while j <= n { s[j] = false; j += i; } } i += 1; }
    (2..=n).filter(|&i| s[i]).map(|i| i as u64).collect()
}
struct Ctx { q: Vec<u64>, bstar: Vec<u64>, isp: Vec<bool>, pre: Vec<u128> } // q[0]=3 (q_1), bstar[r-1] = r-th element of B_*
fn val3_even(mut b: u64) -> bool { let mut v = 0; while b % 3 == 0 { b /= 3; v += 1; } v % 2 == 0 }
fn scale_max(c: &Ctx, set: char, r: u64) -> u64 { // largest scale of the R-set
    match set { '6' => if r % 2 == 1 { 3 * r - 2 } else { 3 * r - 1 }, '*' => c.bstar[(r - 1) as usize], 'L' => 6 * (r - 1) + 1, _ => unreachable!() }
}
// the nu smallest odd primes not dividing M ; returns (primes, k) with k = # odd primes below p_nu dividing M
fn sys_primes(c: &Ctx, m: u64, nu: usize) -> (Vec<u64>, usize) {
    let mut v = vec![]; let mut k = 0;
    for &p in &c.q { if m % p == 0 { if v.len() < nu { k += 1; } } else { v.push(p); if v.len() == nu { break; } } }
    (v, k)
}
struct Adm { ok: bool, r: u64, qmax: u64, p: Vec<u64>, bmax: u64 }
fn admissible(c: &Ctx, m: u64, nu: usize, mu: u64, w: usize, set: char) -> Adm {
    let (p, _) = sys_primes(c, m, nu);
    let r: u64 = p.iter().map(|x| x - 2).sum::<u64>() + mu;
    let qmax: u64 = p[nu - w..].iter().product();
    let bmax = scale_max(c, set, r);
    let ok = m >= qmax + 1 && if set == 'L' { 576 * r + 3 <= m && w >= 2 } else { 96 * bmax + 3 <= m };
    Adm { ok, r, qmax, p, bmax }
}
fn bits(ln: f64) -> u64 { (ln / std::f64::consts::LN_2).floor() as u64 + 1 }

fn part_a(c: &Ctx) {
    println!("== PART A: least admissible M per scale set; pre-registered (*): 484 676 1636 1828 2404 4132 4324 9316 12581 37348 45988 60964 347264 12112042");
    let rows: [(usize, u64, usize); 14] = [(1,1,1),(1,2,1),(2,3,2),(2,4,2),(3,1,3),(3,7,3),(3,8,3),(5,8,3),(5,21,3),(10,8,3),(10,42,3),(10,100,3),(20,85,3),(50,213,3)];
    let pre: [u64; 14] = [484,676,1636,1828,2404,4132,4324,9316,12581,37348,45988,60964,347264,12112042];
    for (ri, &(nu, mu, w)) in rows.iter().enumerate() {
        for set in ['*', '6', 'L'] {
            if set == 'L' && w < 2 { println!("row nu={} mu={} w={} set {}: n/a (width 1)", nu, mu, w, set); continue; }
            let t0 = Instant::now();
            let mut m = 2u64; let mut least = 0;
            while m < 100_000_000 { if admissible(c, m, nu, mu, w, set).ok { least = m; break; } m += 1; }
            // least power of 2 and least prime at or above 'least' (admissibility is not monotone in M, so test directly)
            let mut p2 = 0; for k in 1..40 { let mm = 1u64 << k; if mm >= least && admissible(c, mm, nu, mu, w, set).ok { p2 = mm; break; } }
            let mut pr = 0; let mut mm = least; while pr == 0 { if is_prime(mm) && admissible(c, mm, nu, mu, w, set).ok { pr = mm; } mm += 1; }
            let a = admissible(c, least, nu, mu, w, set);
            let lnl: f64 = a.p.iter().map(|&x| (x as f64).ln()).sum();
            let lnmax = ((2 * (least - 1)) as f64).ln() + lnl; let ln4 = (4.0 * least as f64).ln() + lnl;
            let lval = if lnl < 80.0 { format!("{}", a.p.iter().map(|&x| x as u128).product::<u128>()) } else { format!("e^{:.1}", lnl) };
            let mark = if set == '*' { if least == pre[ri] { "MATCH pre-registered" } else { "MISMATCH pre-registered" } } else { "" };
            println!("row nu={} mu={} w={} set {}: M={} {} | pow2 {} | prime {} | R={} Qmax={} n={} L={} primes_last={} bmax={} | largest speed 2(M-1)L ~ 10^{:.2} ({} bits); 4ML {} bits [{:.1}s]",
                nu, mu, w, set, least, mark, p2, pr, a.r, a.qmax, least - 1, lval, a.p[nu - 1], a.bmax, lnmax / std::f64::consts::LN_10, bits(lnmax), bits(ln4), t0.elapsed().as_secs_f64());
        }
    }
}
fn is_prime(n: u64) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }

fn theta(c: &Ctx, k: usize) -> u128 { let mut t: u128 = 1; for i in 0..k { t = t.saturating_mul(c.q[i] as u128); } t }
fn s_nuk(c: &Ctx, nu: usize, k: usize) -> u128 { c.pre[k + nu] - c.pre[k] } // sum_{j=k+1}^{k+nu}(q_j-2), prefix sums
fn log10_theta(c: &Ctx, k: usize) -> f64 { (0..k).map(|i| (c.q[i] as f64).log10()).sum() }

fn part_b(c: &Ctx) {
    println!("== PART B: Lemma B for 3<=nu<=100000, all k with Theta_k <= 1e60");
    let t0 = Instant::now();
    let (mut npairs, mut v1, mut v2, mut vpa, mut vpb) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut sup = 0.0f64; let mut supat = (0, 0); let mut sup_all = 0.0f64;
    for nu in 3..=100_000usize {
        let a = 64u128 * ((nu as u128 + 1).pow(4));
        // (P-a),(P-b): q_{2nu} is c.q[2nu-1]
        let q2 = c.q[2 * nu - 1] as u128;
        if q2.pow(3) > a { vpa += 1; }
        if 288 * ((nu as u128) * (q2 - 2) + 1) > a { vpb += 1; }
        let mut k = 0usize;
        loop {
            if log10_theta(c, k) > 60.0 { break; }
            let th = theta(c, k); let q = c.q[nu + k - 1] as u128; let s = s_nuk(c, nu, k);
            npairs += 1;
            if q.pow(3) > a.max(th) { v1 += 1; }
            if !(288 * (s + 1) <= a || 576 * s <= th) { v2 += 1; }
            let r = (q.pow(3)).max(288 * (s + 1)); let ratio = r as f64 / (a as f64 / 64.0);
            if ratio > sup_all { sup_all = ratio; }
            if th < r { if ratio > sup { sup = ratio; supat = (nu, k); } }
            k += 1;
        }
    }
    println!("pairs checked {} ; (N1) violations {} ; (N2) violations {} ; (P-a) violations {} ; (P-b) violations {}  [{:.1}s]", npairs, v1, v2, vpa, vpb, t0.elapsed().as_secs_f64());
    println!("sup of max(q^3,288(S+1))/(nu+1)^4 over pairs with Theta_k < that max: {:.4} at (nu,k)={:?} (pre-registered 60.75 at (3,5)); over ALL pairs (no Theta filter): {:.4}", sup, supat, sup_all);
    let (mut vc, mut vd) = (0, 0);
    for k in 6..=40usize { let th = theta(c, k); let q2k1 = c.q[2 * k - 2] as u128; let q2k = c.q[2 * k - 1] as u128;
        if th < q2k1.pow(3) { vc += 1; println!("P-c violated k={}", k); }
        if th < 576 * (k as u128) * q2k { vd += 1; println!("P-d violated k={}", k); } }
    println!("(P-c) violations k=6..40: {} ; (P-d) violations: {}", vc, vd);
}

fn part_c(c: &Ctx) {
    println!("== PART C: Lemma C directly (no use of Lemma B)");
    let t0 = Instant::now();
    let binom3 = |n: u64| n * (n - 1) * (n - 2) / 6;
    let mut tested = 0u64; let mut fails = 0u64; let mut firstfail = vec![];
    let mut tested_mult = 0u64; let mut fails_mult = 0u64;
    for nu in 3..=12usize {
        for mu in [1u64, 2, 8, 8 * binom3(nu as u64)] {
            let s = nu as u128 + mu as u128; let lo = (64 * s.pow(4)) as u64;
            for m in lo..=lo + 2_000_000 {
                tested += 1; let (p, _) = sys_primes(c, m, nu);
                let r: u64 = p.iter().map(|x| x - 2).sum::<u64>() + mu; let pn = p[nu - 1] as u128;
                if !(pn.pow(3) <= m as u128 && 288 * r as u128 <= m as u128) { fails += 1; if firstfail.len() < 5 { firstfail.push((nu, mu, m)); } }
            }
            for k in 0..=12usize {
                let th = theta(c, k) as u64; if th == 0 { continue; }
                let mut m = ((lo + th - 1) / th) * th; let mut cnt = 0;
                while m <= 1_000_000_000_000_000u64 && cnt < 10_000 {
                    tested_mult += 1; cnt += 1; let (p, _) = sys_primes(c, m, nu);
                    let r: u64 = p.iter().map(|x| x - 2).sum::<u64>() + mu; let pn = p[nu - 1] as u128;
                    if !(pn.pow(3) <= m as u128 && 288 * r as u128 <= m as u128) { fails_mult += 1; if firstfail.len() < 5 { firstfail.push((nu, mu, m)); } }
                    m += th;
                }
            }
        }
    }
    println!("consecutive M: tested {} failures {} ; multiples of Theta_k: tested {} failures {} ; first failures {:?} [{:.1}s]", tested, fails, tested_mult, fails_mult, firstfail, t0.elapsed().as_secs_f64());
    // negative control
    let (p, _) = sys_primes(c, 15015, 3); let r: u64 = p.iter().map(|x| x - 2).sum::<u64>() + 1;
    let b6 = scale_max(c, '6', r); let bs = scale_max(c, '*', r);
    println!("control (3,1,15015): primes {:?} R={} ; scales coprime to 6: b_R={} 96b+3={} <=M? {} ; 288R={} <=M? {} ; scales B_*: b_R={} 96b+3={} <=M? {}", p, r, b6, 96 * b6 + 3, 96 * b6 + 3 <= 15015, 288 * r, 288 * r <= 15015, bs, 96 * bs + 3, 96 * bs + 3 <= 15015);
}
fn part_d(c: &Ctx) {
    println!("== PART D: n0*(nu,mu); pre-registered (3,1)15459 (3,8)17475 (5,21)37347 (10,42)148877 (20,85)1092727 (50,213)19902511");
    for &(nu, mu) in &[(3usize, 1u128), (3, 8), (5, 21), (10, 42), (20, 85), (50, 213)] {
        let mut best = 0u128; let mut kb = 0;
        for k in 0..60usize {
            let q = c.q[nu + k - 1] as u128; let s = s_nuk(c, nu, k);
            let f = (q.pow(3)).max((288 * (s + mu)).saturating_sub(93)); let th = theta(c, k);
            if th <= f && f > best { best = f; kb = k; }
        }
        println!("(nu,mu)=({},{}) n0* = {} (attained at k={})", nu, mu, best, kb);
    }
    for k in 6..=10usize { let t = theta(c, k) as f64 / (576.0 * k as f64 * c.q[2 * k - 1] as f64); println!("tau_{} = {:.2}", k, t); }
}
fn part_e() {
    println!("== PART E: old lemma, f64 (not a decision; margins reported)");
    for k in 20..=45u32 {
        let m = 2f64.powi(k as i32); let l = k as f64 + 1.0; let ln2l = (2.0 * l).ln();
        let a = 64.0 * l.powi(3) * ln2l.powi(3); let b = 1152.0 * l * l * ln2l + 3.0; let d = 7200.0 * l.powi(4) * ln2l * ln2l;
        println!("k={} first pair true: {} (64l^3ln^3={:.3e}, 1152l^2ln+3={:.3e}) ; 7200 l^4 ln^2 < M: {} ({:.3e} vs {:.3e})", k, a < m && b < m, a, b, d < m, d, m);
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let which = a.get(1).map(|s| s.as_str()).unwrap_or("all");
    let pr = sieve(3_000_000);
    let isp = vec![]; let mut q: Vec<u64> = pr.iter().cloned().filter(|&x| x > 2).collect(); q.truncate(300_000);
    let mut bstar = vec![]; let mut b = 1u64; while bstar.len() < 200_000 { if b % 2 == 1 && val3_even(b) { bstar.push(b); } b += 2; }
    let mut pre = vec![0u128]; for &x in &q { let l = *pre.last().unwrap(); pre.push(l + (x - 2) as u128); }
    let c = Ctx { q, bstar, isp, pre };
    if which == "all" || which == "a" { part_a(&c); }
    if which == "all" || which == "b" { part_b(&c); }
    if which == "all" || which == "c" { part_c(&c); }
    if which == "all" || which == "d" { part_d(&c); }
    if which == "all" || which == "e" { part_e(); }
}
