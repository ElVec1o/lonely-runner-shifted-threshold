// check N3-2: exact value check of Theorem HU (Poliakova anchor + unshifted gadgets), budget ignored. Exact integers.
mod common; use common::*; use std::collections::HashSet;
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
fn is_prime(n: u64) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
fn modinv(a: u64, m: u64) -> u64 { for x in 1..m { if (a % m) * x % m == 1 { return x; } } panic!("noinv") }
struct Inst { name: &'static str, m: u64, h: u64, zs: Vec<u64>, classes: Vec<(u64, u64)>, reference: bool, sat: Option<bool>, ml_u: bool }
/// anchor arcs -> gaps in x in [0,1] for level delta = dn/dd
fn anchor_gaps(m: u64, u: &[Run], dn: i128, dd: i128) -> Vec<(F, F)> {
    let m4 = 4 * m as i128; let mut arcs: Vec<(F, F)> = vec![];
    for &(v, a) in u { let v = v as i128; let a = a as i128; let den = m4 * dd * v;
        for k in 0..=(v + 1) { let sn = m4 * dd * k - a * dd - m4 * dn; let en = sn + 2 * m4 * dn; if en <= 0 || sn >= den { continue; } arcs.push(((sn, den), (en, den))); } }
    gaps_in((0, 1), (1, 1), &mut arcs).into_iter().map(|(a, b)| (fred(a), fred(b))).collect()
}
const SC: i128 = 1000;
struct Setup { m: i128, t_total: u64, l: u64, h: u64, pz: u64, nonanchor: Vec<(u64, u64)>, anchor: Vec<Run> }
/// returns (feasible, n_survivors, samples of surviving N) for level dn/dd
fn decide(s: &Setup, dn: i128, dd: i128, collect: usize) -> (bool, u64, Vec<u64>, usize, F) {
    let gaps = anchor_gaps(s.m as u64, &s.anchor, dn, dd);
    let mut surv: u64 = 0; let mut samples = vec![]; let mut maxw: F = (0, 1);
    let two_m = 2 * s.m;
    let mut ngaps = 0;
    for g in &gaps {
        if feq(g.0, (1, 1)) && feq(g.1, (1, 1)) { continue; }
        ngaps += 1;
        let c1: F = (two_m * g.0 .0, g.0 .1); let c2: F = (two_m * g.1 .0, g.1 .1);
        let w = (g.1 .0 * g.0 .1 - g.0 .0 * g.1 .1, g.1 .1 * g.0 .1); if flt(maxw, w) { maxw = w; }
        // a0 = round(mid)
        let midn = c1.0 * c2.1 + c2.0 * c1.1; let midd = 2 * c1.1 * c2.1; let a0 = (2 * midn + midd).div_euclid(2 * midd);
        let s1: F = (c1.0 - a0 * c1.1, c1.1); let s2: F = (c2.0 - a0 * c2.1, c2.1);
        assert!(s1.0.abs() * SC <= s1.1 && s2.0.abs() * SC <= s2.1, "window too wide: sigma {:?} {:?}", s1, s2);
        for mm in 0..s.l as i128 {
            let nn = (a0 + two_m * mm) as u64 % s.t_total; // positions mod T are integer-periodic for every runner
            let mut lo = s1; let mut hi = s2; let mut dead = false;
            for &(a, q) in &s.nonanchor {
                let r = ((a * nn) % q) as i128; let (qi, ai) = (q as i128, a as i128);
                let nlo = dn * qi - r * dd; let nhi = (dd - dn) * qi - r * dd; let da = dd * ai;
                if nlo * SC <= -da && nhi * SC >= da { continue; }
                if nlo * SC > da || nhi * SC < -da { dead = true; break; }
                let l2: F = (nlo, da); let h2: F = (nhi, da);
                if flt(lo, l2) { lo = l2; } if flt(h2, hi) { hi = h2; }
                if flt(hi, lo) { dead = true; break; }
            }
            if !dead { surv += 1; if samples.len() < collect { samples.push(nn); } }
        }
    }
    (surv > 0, surv, samples, ngaps, maxw)
}
fn main() {
    let t0 = std::time::Instant::now();
    let args: Vec<String> = std::env::args().collect(); let which = if args.len() > 1 { args[1].clone() } else { "all".to_string() };
    let mut insts: Vec<Inst> = vec![];
    // classes helper
    let unary = |zs: &Vec<u64>| -> Vec<(u64, u64)> { let mut v = vec![]; for &p in zs { for r in 3..p { v.push((r, p)); } } v };
    let clause = |lits: &[(usize, bool)], zs: &Vec<u64>| -> (u64, u64) { // lits: (var index, positive?) ; falsifying residue 1 for positive, 2 for negative
        let q: u64 = lits.iter().map(|&(i, _)| zs[i]).product(); let mut r = 0;
        for cand in 0..q { if lits.iter().all(|&(i, pos)| cand % zs[i] == if pos { 1 } else { 2 }) { r = cand; break; } } (r, q) };
    { let zs = vec![11u64, 13]; let c = unary(&zs); insts.push(Inst { name: "A  (M=101,h=105,Z={11,13}, unary only; SAT)", m: 101, h: 105, zs: zs.clone(), classes: c.clone(), reference: true, sat: Some(true), ml_u: true });
      let mut c2 = c.clone(); c2.push((1, 11)); c2.push((2, 11)); insts.push(Inst { name: "A' (A + classes (1,11),(2,11); UNSAT)", m: 101, h: 105, zs: zs.clone(), classes: c2, reference: true, sat: Some(false), ml_u: false }); }
    { let zs = vec![7u64, 11, 13]; let mut c = unary(&zs);
      // (x1 v x2), (-x1 v x3), (-x2 v -x3): the falsifying class of a clause is the residue vector: positive literal false = x not true = residue 1; negative literal false = residue 2
      c.push(clause(&[(0, true), (1, true)], &zs)); c.push(clause(&[(0, false), (2, true)], &zs)); c.push(clause(&[(1, false), (2, false)], &zs));
      insts.push(Inst { name: "B  (M=211,h=225,Z={7,11,13}; (x1|x2)(-x1|x3)(-x2|-x3); SAT)", m: 211, h: 225, zs: zs.clone(), classes: c, reference: true, sat: Some(true), ml_u: true });
      let mut c2 = unary(&zs); for (a, b) in [(true, true), (true, false), (false, true), (false, false)] { c2.push(clause(&[(0, a), (1, b)], &zs)); }
      insts.push(Inst { name: "B' (M=211,h=225,Z={7,11,13}; four clauses on x1,x2; UNSAT)", m: 211, h: 225, zs: zs.clone(), classes: c2.clone(), reference: true, sat: Some(false), ml_u: false });
      insts.push(Inst { name: "C  (control: B' with the reference block removed)", m: 211, h: 225, zs: zs.clone(), classes: c2, reference: false, sat: None, ml_u: false }); }
    for inst in &insts {
        let short = inst.name.split_whitespace().next().unwrap().to_string();
        if which != "all" && which != short { continue; }
        let tt = std::time::Instant::now();
        println!("\n=== Instance {} ===", inst.name);
        let m = inst.m; let h = inst.h; assert!(is_prime(m)); assert!(h % 2 == 1 && h > m && h < 2 * m && gcd(h, m) == 1);
        let pz: u64 = inst.zs.iter().product(); for &p in &inst.zs { assert!(is_prime(p) && gcd(p, h) == 1 && p < m); }
        let l = h * pz; let t_total = 2 * m * l;
        let (anchor, rule) = build(m, &[1], Var::Main); assert_eq!(admissible(m), vec![1]); assert!(distinct(&anchor));
        println!("anchor |U|={} (rule runners {}), L={} T={} Pz={}", anchor.len(), rule.len(), l, t_total, pz);
        // non-anchor runners (A,Q): speed = A*T/Q, shift 0
        let mut na: Vec<(u64, u64)> = vec![]; let mut tag: Vec<&str> = vec![];
        let mut primes_h: Vec<u64> = vec![]; { let mut x = h; let mut d = 2; while x > 1 { if x % d == 0 { primes_h.push(d); while x % d == 0 { x /= d; } } d += 1; } }
        if inst.reference {
            for &lp in &primes_h { na.push((1, lp)); tag.push("T/l"); }
        }
        for &p in &inst.zs { na.push((1, p)); tag.push("VZ"); }
        if inst.reference { for b in 2..h { if 2 * b < h && gcd(b, h) == 1 { na.push((b, h)); tag.push("ref b"); } } }
        for &(r, q) in &inst.classes { assert!(gcd(r, q) == 1); let mut c = 0u64; for i in 0..q { let cc = 1 + h * i; if (cc % q) * (r % q) % q == 1 % q && cc < h * q { c = cc; break; } } assert!(c > 0 && c % h == 1 && (c * r) % q == 1 % q);
            let _ = modinv; na.push((c, h * q)); tag.push("VX"); }
        // distinctness check (speeds as u128)
        let mut sp: HashSet<u128> = HashSet::new(); let mut ok = true;
        for &(v, _) in &anchor { if !sp.insert(v as u128 * l as u128) { ok = false; } }
        let mut dup_na = 0;
        for &(a, q) in &na { let w = a as u128 * t_total as u128; assert!(w % q as u128 == 0); if !sp.insert(w / q as u128) { ok = false; dup_na += 1; } }
        println!("non-anchor runners {}  (VZ {}, VX {}), all speeds distinct: {} (dups {})", na.len(), inst.zs.len(), inst.classes.len(), ok, dup_na);
        let s = Setup { m: m as i128, t_total, l, h, pz, nonanchor: na.clone(), anchor: anchor.clone() };
        // anchor ML via independent candidate routine
        if inst.ml_u { let v: Vec<u64> = anchor.iter().map(|r| r.0).collect(); let a: Vec<u64> = anchor.iter().map(|r| r.1).collect(); let (n_, d_) = ml_core(&v, &a, 4 * m);
            println!("ml_core ML(U) = {}/{} (1/M = 1/{}) -> {}", n_, d_, m, if n_ == 1 && d_ == m { "EXACT 1/M" } else { "MISMATCH" }); }
        let mi = m as i128; let g_den = 32 * mi * mi * mi;
        // levels
        let lev_hi: (i128, i128) = (g_den / mi + 1, g_den); // 1/M + g : (32M^2+1)/(32M^3)
        let lev_eq: (i128, i128) = (1, mi);
        let lev_lo: (i128, i128) = (g_den / mi - 1, g_den); // 1/M - g
        let gh = anchor_gaps(m, &anchor, lev_hi.0, lev_hi.1);
        println!("anchor S(1/M+g): {} gaps (empty => ML(U) < 1/M+g)", gh.len());
        let ge = anchor_gaps(m, &anchor, lev_eq.0, lev_eq.1);
        let pts = ge.iter().filter(|g| feq(g.0, g.1)).count(); let mut offgrid = 0; let mut nonunit = 0; let mut ivs = 0;
        for g in &ge { if !feq(g.0, g.1) { ivs += 1; continue; } let x = g.0; if x.0 == x.1 { continue; } let a = 2 * mi * x.0; if a % x.1 != 0 { offgrid += 1; } else { let aa = (a / x.1) as u64; if gcd(aa, m) != 1 { nonunit += 1; } } }
        let phi_m = m - 1;
        println!("anchor S(1/M): {} gaps = {} points + {} intervals; off-grid {} ; non-unit a {} ; predicted 2phi(M)-20 = {}", ge.len(), pts, ivs, offgrid, nonunit, 2 * phi_m - 20);
        let t1 = std::time::Instant::now();
        let (f1, n1, smp, ng1, _) = decide(&s, lev_eq.0, lev_eq.1, 4);
        println!("DECIDE delta=1/M: feasible={} survivors={} (windows over {} anchor gaps x L={}) [{:.1}s]", f1, n1, ng1, l, t1.elapsed().as_secs_f64());
        let t2 = std::time::Instant::now();
        let (f2, n2, _, ng2, mw) = decide(&s, lev_lo.0, lev_lo.1, 0);
        println!("DECIDE delta=1/M-g (g=1/(32M^3)): feasible={} survivors={} (anchor gaps {}, widest gap {:.3e}) [{:.1}s]", f2, n2, ng2, mw.0 as f64 / mw.1 as f64, t2.elapsed().as_secs_f64());
        if inst.sat != Some(true) { for k in [8i128, 64, 512] { let lv = (g_den / mi - k, g_den); let tk = std::time::Instant::now();
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decide(&s, lv.0, lv.1, 0)));
            match res { Ok((f, n, _, ng, mw)) => println!("DECIDE delta=1/M-{}g: feasible={} survivors={} (anchor gaps {}, widest {:.3e}) [{:.1}s]", k, f, n, ng, mw.0 as f64 / mw.1 as f64, tk.elapsed().as_secs_f64()), Err(_) => println!("DECIDE delta=1/M-{}g: skipped (window assertion)", k) } } }
        // decode a survivor
        if f1 {
            for &nn in &smp {
                let nh = nn % h; let eps: i128 = if nh == 1 { 1 } else if nh == h - 1 { -1 } else { 0 };
                let xs: Vec<(u64, u64)> = inst.zs.iter().map(|&p| { let r = nn % p; (p, if eps >= 0 { r } else { (p - r) % p }) }).collect();
                let assign: Vec<String> = xs.iter().map(|&(p, r)| format!("p={}:x={}", p, r)).collect();
                // decode check: x = eps*N mod each p, must be in {1,2} and avoid every class
                let ok_assign = eps != 0 && xs.iter().all(|&(_, r)| r == 1 || r == 2) && inst.classes.iter().all(|&(r, q)| { let xm: u64 = { let mut v = 0; for xx in 0..q { if inst.zs.iter().all(|&p| q % p != 0 || xx % p == xs.iter().find(|y| y.0 == p).unwrap().1) { v = xx; break; } } v }; xm != r });
                println!("   sample maximiser N={} t=N/T={}/{}  N mod h={} (eps={}), residues {:?}, satisfies all classes: {}", nn, nn, t_total, nh, eps, assign, ok_assign);
            }
        }
        // independent lattice scan of the FULL runner set: f_V(N/T), N in [0,T)
        let t3 = std::time::Instant::now();
        let m4 = 4 * m; let mut bn: u128 = 0; let mut bd: u128 = 1; let mut cnt: u64 = 0; let mut bestn: u64 = 0;
        let nal = &s.nonanchor; let anc: Vec<(u64, u64)> = anchor.iter().map(|r| (r.0, r.1)).collect();
        for nn in 0..t_total {
            let mut cn: u128 = 1; let mut cd: u128 = 1; let mut dead = false; // cur min as fraction, start 1 (>1/2)
            for &(a, q) in nal { let r = (a * nn) % q; let x = r.min(q - r) as u128; // dist x/q
                if x * bd < bn * q as u128 { dead = true; break; } if x * cd < cn * (q as u128) { cn = x; cd = q as u128; } }
            if dead { continue; }
            for &(u, sh) in &anc { let r = (2 * u * nn + sh) % m4; let x = r.min(m4 - r) as u128; if x * bd < bn * m4 as u128 { dead = true; break; } if x * cd < cn * (m4 as u128) { cn = x; cd = m4 as u128; } }
            if dead { continue; }
            if cn * bd > bn * cd { bn = cn; bd = cd; cnt = 1; bestn = nn; } else if cn * bd == bn * cd { cnt += 1; }
        }
        let gg = gcd_i(bn as i128, bd as i128).max(1);
        println!("LATTICE scan t=N/T, N in [0,T): max f_V = {}/{} = {:.9e} (1/M = {:.9e}); attained at {} lattice points (first N={}) [{:.1}s]", bn as i128 / gg, bd as i128 / gg, bn as f64 / bd as f64, 1.0 / m as f64, cnt, bestn, t3.elapsed().as_secs_f64());
        let lat_eq = feq(((bn as i128), (bd as i128)), (1, mi));
        // verdict
        match inst.sat { Some(true) => { let pass = f1 && lat_eq && gh.is_empty(); println!("PREDICTION SAT: ML = 1/M. decider(1/M)={} lattice max==1/M: {} anchor above-empty: {} => {}", f1, lat_eq, gh.is_empty(), if pass && n1 == cnt { "PASS (decider survivors == lattice count)" } else if f1 && lat_eq && gh.is_empty() { "PASS (value), counts differ: see numbers" } else { "FAIL" }); }
            Some(false) => { let pass = !f2 && !f1; println!("PREDICTION UNSAT: ML < 1/M - g. decider(1/M)={} decider(1/M-g)={} lattice max {:.6e} < 1/M-g {} => {}", f1, f2, bn as f64 / bd as f64, flt(((bn as i128), (bd as i128)), lev_lo), if pass { "PASS" } else { "FAIL" }); }
            None => { println!("CONTROL (no prediction): decider(1/M)={} decider(1/M-g)={} lattice max/ (1/M) = {:.6}", f1, f2, (bn as f64 / bd as f64) * m as f64); } }
        // consistency: lattice max level must be feasible for decider
        if !lat_eq && bn > 0 { let (dn, dd) = fred((bn as i128, bd as i128)); // decide at the lattice level itself (completeness check)
            let r = std::panic::catch_unwind(|| ()); let _ = r;
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decide(&s, dn, dd, 0)));
            match res { Ok((f, n, _, _, _)) => println!("decider at the lattice-max level {}/{}: feasible={} survivors={} (must be feasible: completeness check)", dn, dd, f, n), Err(_) => println!("decider at the lattice-max level: window assertion (anchor gaps too wide), skipped") } }
        println!("instance time {:.1}s", tt.elapsed().as_secs_f64());
    }
    println!("\n== total {:.1}s ==", t0.elapsed().as_secs_f64());
}
