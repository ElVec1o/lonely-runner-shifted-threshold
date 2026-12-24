// Reference recomputation: end-to-end slot test of the Theorem H reduction on a REAL formula instance (nu=3), exact integer arithmetic.
// For each formula build S(Phi) (Lemma C), multipliers, M, B, anchor P_{M-1,B}, gadgets (Theorem S), n=M-1 speeds.
// Evaluate f_V exactly at every lifted slot t=(a/(2M)+m)/L, a in full grid {gcd(a,M)=1}, m=0..L-1.
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn is_prime(x: i64) -> bool { if x < 2 { return false; } let mut d = 2; while d * d <= x { if x % d == 0 { return false; } d += 1; } true }
fn run(name: &str, clauses: &[[i32; 3]]) {
    let primes = [3i64, 5, 7]; let l: i64 = 105;
    // classes (rho, Q)
    let mut classes: Vec<(i64, i64)> = Vec::new();
    for &p in primes.iter() { classes.push((0, p)); for r in 3..p { classes.push((r, p)); } }
    for c in clauses.iter() {
        // c[i] = +-(i+1)
        let mut r: i64 = 0;
        for crt in 0..l { let mut ok = true; for &lit in c.iter() { let v = (lit.abs() - 1) as usize; let p = primes[v]; let want = if lit > 0 { 1 } else { 2 }; if crt % p != want { ok = false; } } if ok { r = crt; break; } }
        classes.push((r, l)); // clause on all three variables => Q = 105
    }
    let rr = classes.len() as i64;
    let mut m = (288 * rr + 1).max(344); while !is_prime(m) { m += 1; }
    // multipliers: j-th integer in [1,Q) coprime to Q for j-th class of that modulus
    let mut cnt: std::collections::HashMap<i64, usize> = Default::default();
    let mut mult: Vec<i64> = Vec::new();
    for &(_, q) in classes.iter() { let j = { let e = cnt.entry(q).or_insert(0); *e += 1; *e }; let mut k = 0; let mut c = 0; let mut x = 0; while k < j { x += 1; if x >= q { panic!("not enough units"); } if gcd(x, q) == 1 { k += 1; c = x; } } mult.push(c); }
    // covers Z? (brute force over Z/105)
    let mut uncovered = 0; for y in 0..l { if !classes.iter().any(|&(rho, q)| (y - rho).rem_euclid(q) == 0) { uncovered += 1; } }
    // anchor P_{M-1,B}
    let k = m - 1; let mut bs: Vec<i64> = Vec::new(); let mut x = 1; while (bs.len() as i64) < rr { if gcd(x, 6) == 1 { bs.push(x); } x += 1; }
    assert!(bs.iter().all(|&b| 192 * b <= 2 * k && gcd(b, m) == 1));
    // velocities with shifts as numerators over 4M
    let mut vel: std::collections::BTreeMap<i64, i64> = Default::default();
    for j in 1..=k { vel.insert(2 * j, 0); }
    for &b in bs.iter() {
        for r in [8, 32, 192] { assert!(vel.remove(&(r * b)).is_some()); }
        for r in [12, 24, 48, 96] { *vel.get_mut(&(r * b)).unwrap() = 2 * (m + 1); }
        for r in [16, 64] { *vel.get_mut(&(r * b)).unwrap() = -4; }
        assert!(vel.insert(3 * b, m).is_none()); assert!(vel.insert(9 * b, m).is_none());
    }
    let u_n = vel.len() as i64; let d = 2 * m; let den = 4 * m * l; // all positions over den
    // runners: (speed, shift numerator over den)
    let mut runs: Vec<(i64, i64)> = Vec::new();
    for (&c, (&_cm, &_x)) in classes.iter().zip(mult.iter().zip(mult.iter())) { let _ = c; }
    for (i, &(rho, q)) in classes.iter().enumerate() { let c = mult[i]; runs.push((c * d * l / q, -(c * rho) * (l / q) * 4 * m)); }
    for (&u, &sn) in vel.iter() { runs.push((l * u, sn * l)); }
    let n = runs.len() as i64;
    // distinct speeds?
    let mut sp: Vec<i64> = runs.iter().map(|r| r.0).collect(); sp.sort(); let dup = sp.windows(2).filter(|w| w[0] == w[1]).count();
    let phi = m - 1; let mut best: i64 = 0; let mut alive = 0u64; let mut slots = 0u64;
    for a in 0..2 * m { if gcd(a, m) != 1 { continue; }
        for mm in 0..l { slots += 1;
            let tn = 2 * (a + 2 * m * mm); // t = tn/den
            let mut f = den; // sentinel > 1/2
            let mut dead = false;
            for &(w, s) in runs.iter() { let pos = ((w as i128 * tn as i128 + s as i128).rem_euclid(den as i128)) as i64; let dd = pos.min(den - pos); if dd <= best { dead = true; break; } if dd < f { f = dd; } }
            if !dead { best = f; }
            if best * m >= den { alive += 0; }
        }
    }
    // count alive slots (f >= 1/M) in a second pass
    for a in 0..2 * m { if gcd(a, m) != 1 { continue; }
        for mm in 0..l { let tn = 2 * (a + 2 * m * mm); let mut ok = true;
            for &(w, s) in runs.iter() { let pos = ((w as i128 * tn as i128 + s as i128).rem_euclid(den as i128)) as i64; let dd = pos.min(den - pos); if dd * m < den { ok = false; break; } }
            if ok { alive += 1; } } }
    println!("[{}] mu={} R={} M={} n={} (|U|={} + R) distinct-speed-dups={} ; S covers Z: {} ; slots={} ; 2phi(M)={} ; max f_V over slots = {}/{} (1/M = {}/{}) ; slots with f_V >= 1/M: {} ; max speed {}",
        name, clauses.len(), rr, m, n, u_n, dup, uncovered == 0, slots, 2 * phi, best, den, 1, m, alive, sp.last().unwrap());
}
fn main() {
    let mut all: Vec<[i32; 3]> = Vec::new();
    for s1 in [1, -1] { for s2 in [1, -1] { for s3 in [1, -1] { all.push([s1, 2 * s2, 3 * s3]); } } }
    run("UNSAT: all 8 sign patterns on x1,x2,x3", &all);
    let mut sat = all.clone(); sat.remove(0);
    run("SAT: 7 of the 8 patterns (x1=x2=x3=false... falsifying pattern removed)", &sat);
    let mut sat2 = all.clone(); sat2.truncate(1);
    run("SAT: 1 clause (x1 or x2 or x3)", &sat2);
}
