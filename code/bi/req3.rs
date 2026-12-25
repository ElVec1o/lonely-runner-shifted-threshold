// req3: check every Route R hypothesis (H1..H10) on genuine formulas; exact i128 arithmetic.
// Formula = list of clauses, clause = list of (var index 0-based, positive).
use std::collections::{BTreeMap, HashSet};
type Cl = Vec<(usize, bool)>;
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn egcd(a: i128, b: i128) -> (i128, i128, i128) { if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a % b); (g, y, x - (a / b) * y) } }
fn inv(a: i128, m: i128) -> i128 { let (g, x, _) = egcd(a.rem_euclid(m), m); assert!(g == 1 || m == 1); x.rem_euclid(m) }
fn sieve(n: usize) -> Vec<u64> { let mut s = vec![true; n + 1]; s[0] = false; s[1] = false; let mut i = 2; while i * i <= n { if s[i] { let mut j = i * i; while j <= n { s[j] = false; j += i; } } i += 1; } (3..=n).filter(|&i| s[i]).map(|i| i as u64).collect() }
fn val3_even(mut b: u64) -> bool { let mut v = 0; while b % 3 == 0 { b /= 3; v += 1; } v % 2 == 0 }
#[derive(Clone, Copy, PartialEq, Debug)] enum Mult { Paper, Strict, Lean }
#[derive(Clone, Copy, PartialEq, Debug)] enum Scale { Star, Six, Lean }
struct Rng(u64); impl Rng { fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x } }
fn rand_formula(nu: usize, mu: usize, seed: u64) -> Vec<Cl> {
    let mut r = Rng(seed); let mut seen: HashSet<Vec<(usize, bool)>> = HashSet::new(); let mut out = vec![];
    while out.len() < mu {
        let mut vs: Vec<usize> = vec![]; while vs.len() < 3 { let v = (r.next() % nu as u64) as usize; if !vs.contains(&v) { vs.push(v); } }
        vs.sort(); let bits = r.next(); let cl: Cl = vs.iter().enumerate().map(|(i, &v)| (v, (bits >> i) & 1 == 1)).collect();
        if seen.insert(cl.clone()) { out.push(cl); }
    }
    out
}
fn add_eight(f: &mut Vec<Cl>) { for b in 0..8u32 { let cl: Cl = (0..3).map(|i| (i, (b >> i) & 1 == 1)).collect(); if !f.contains(&cl) { f.push(cl); } } }
fn sat_brute(nu: usize, f: &[Cl]) -> Option<u64> { for a in 0..(1u64 << nu) { if f.iter().all(|c| c.iter().any(|&(v, pos)| ((a >> v) & 1 == 1) == pos)) { return Some(a); } } None }

struct Sys { primes: Vec<i128>, classes: Vec<(i128, i128, i128)>, l: i128, flags_big_c: usize, mult_fail: bool }
fn build_sys(f: &[Cl], primes: &[i128], mode: Mult) -> Sys {
    let l: i128 = primes.iter().product(); let mut raw: Vec<(i128, i128)> = vec![]; // (rho,Q)
    for &p in primes { raw.push((0, p)); for r in 3..p { raw.push((r, p)); } }
    for c in f { let q: i128 = c.iter().map(|&(v, _)| primes[v]).product(); let mut rho = 0i128;
        // CRT over the clause primes
        let mut m = 1i128; for &(v, pos) in c { let p = primes[v]; let res = if pos { 1 } else { 2 }; // find x = rho mod m, x = res mod p
            let mut x = rho; while x.rem_euclid(p) != res { x += m; } rho = x; m *= p; }
        raw.push((rho.rem_euclid(q), q)); }
    let mut cnt: BTreeMap<i128, i128> = BTreeMap::new(); let mut classes = vec![]; let (mut big, mut fail) = (0, false);
    for (rho, q) in raw {
        let c = match mode {
            Mult::Lean => if rho % q == 0 { 1 } else { rho % q },
            _ => { let j = cnt.entry(q).or_insert(0); *j += 1; let (mut seen, mut x) = (0, 0i128); let lim = if mode == Mult::Strict { q } else { 2 * q };
                   let mut found = 0; while x + 1 < lim { x += 1; if gcd(x, q) == 1 { seen += 1; if seen == *j { found = x; break; } } }
                   if found == 0 { fail = true; 1 } else { found } }
        };
        if c >= q { big += 1; } classes.push((rho, q, c));
    }
    Sys { primes: primes.to_vec(), classes, l, flags_big_c: big, mult_fail: fail }
}
fn sys_primes(q: &[u64], m: u64, nu: usize) -> Vec<i128> { let mut v = vec![]; for &p in q { if m % p != 0 { v.push(p as i128); if v.len() == nu { break; } } } v }
fn scale_set(bstar: &[u64], sc: Scale, r: usize) -> Vec<u64> { match sc { Scale::Star => bstar[..r].to_vec(), Scale::Six => (1..).filter(|b| b % 2 == 1 && b % 3 != 0).take(r).collect(), Scale::Lean => (0..r as u64).map(|i| 6 * i + 1).collect() } }
fn admissible(q: &[u64], bstar: &[u64], f: &[Cl], nu: usize, m: u64, sc: Scale, mode: Mult) -> bool {
    let p = sys_primes(q, m, nu); let s = build_sys(f, &p, mode); if s.mult_fail { return false; }
    let r = s.classes.len(); let qmax = s.classes.iter().map(|x| x.1).max().unwrap();
    if (m as i128) < qmax + 1 { return false; }
    let b = scale_set(bstar, sc, r); let bm = *b.last().unwrap();
    match sc { Scale::Lean => 576 * r as u64 + 3 <= m && f.iter().all(|c| c.len() >= 2), _ => 96 * bm + 3 <= m }
}
fn bits(x: i128) -> u32 { 128 - (x as u128).leading_zeros() }
struct Res { name: String, pass: Vec<(String, bool, String)> }
fn chk(r: &mut Res, name: &str, ok: bool, why: &str) { r.pass.push((name.to_string(), ok, if ok { String::new() } else { why.to_string() })); }

fn run_case(label: &str, f: &[Cl], nu: usize, m: u64, primes_in: Option<Vec<i128>>, sc: Scale, mode: Mult, bset_override: Option<Vec<u64>>, q: &[u64], bstar: &[u64]) -> Res {
    let mut r = Res { name: format!("{} M={} scales={:?} mult={:?}", label, m, sc, mode), pass: vec![] };
    let mm = m as i128;
    let primes = primes_in.unwrap_or_else(|| sys_primes(q, m, nu));
    let sys = build_sys(f, &primes, mode); let l = sys.l; let nc = sys.classes.len(); let mu = f.len();
    // H1
    let h1 = primes.iter().all(|&p| p % 2 == 1 && (3..).take_while(|d| d * d <= p).all(|d| p % d != 0)) && { let mut s = primes.clone(); s.sort(); s.dedup(); s.len() == primes.len() } && primes.iter().all(|&p| mm % p != 0) && gcd(2 * mm, l) == 1;
    chk(&mut r, "H1", h1, "prime not odd/distinct/coprime to M or gcd(2M,L)!=1");
    // H2
    let rr: i128 = primes.iter().map(|p| p - 2).sum::<i128>() + mu as i128;
    let mut h2 = nc as i128 == rr && !sys.mult_fail; let mut pairs = HashSet::new();
    for &(_, qq, c) in &sys.classes { if !(l % qq == 0 && qq >= 2 && qq <= mm - 1 && c >= 1 && c < 2 * qq && gcd(c, qq) == 1 && pairs.insert((qq, c))) { h2 = false; } }
    let strict = sys.classes.iter().all(|x| x.2 < x.1);
    chk(&mut r, "H2", h2, if sys.mult_fail { "no multiplier c<bound exists for some class" } else { "class data (Q|L, Q<=M-1, c unit, distinct (Q,c), R count)" });
    // H3
    let sat = sat_brute(nu, f);
    let mut cover_assign = true; // by assignments
    for a in 0..(1u64 << nu) { let mut y_ok = true; // build y residues: x_i true -> 2 else 1
        let res: Vec<i128> = (0..nu).map(|i| if (a >> i) & 1 == 1 { 2 } else { 1 }).collect();
        for &(rho, qq, _) in &sys.classes { // class contains y iff y = rho mod Q ; check prime by prime (Q is a product of distinct system primes)
            let mut inside = true; for (i, &p) in primes.iter().enumerate() { if qq % p == 0 && rho.rem_euclid(p) != res[i] { inside = false; } } if inside { y_ok = false; } }
        if y_ok { cover_assign = false; } }
    // also: every y mod p outside {1,2} lies in a unary class
    let mut unary_ok = true; for &p in &primes { for r0 in 0..p { if r0 != 1 && r0 != 2 && !sys.classes.iter().any(|x| x.1 == p && x.0 == r0) { unary_ok = false; } } }
    let mut h3 = unary_ok && (cover_assign == sat.is_none());
    let mut h3note = String::new();
    if l <= 20000 { let cov = (0..l).all(|y| sys.classes.iter().any(|&(rho, qq, _)| y.rem_euclid(qq) == rho)); if cov != sat.is_none() { h3 = false; h3note = "direct y-listing disagrees with brute-force SAT".into(); } }
    chk(&mut r, "H3", h3, &format!("covers != unsat or unary classes incomplete {}", h3note));
    // H4 scales
    let b: Vec<u64> = bset_override.unwrap_or_else(|| scale_set(bstar, sc, nc)); let mut h4 = b.len() == nc; let mut why4 = String::new();
    if b.iter().any(|x| x % 2 == 0) { h4 = false; why4 += "even scale;"; }
    for i in 0..b.len() { for j in 0..b.len() { if i != j && (b[i] == 3 * b[j]) { h4 = false; why4 += "ratio 3;"; } } }
    if sc != Scale::Star && b.iter().any(|x| x % 6 == 0 || gcd(*x as i128, 6) != 1) { h4 = false; why4 += "not coprime to 6;"; }
    if b.iter().any(|&x| 96 * x + 3 > m) { h4 = false; why4 += "96b+3>M;"; }
    if b.iter().any(|&x| 192 * x > 2 * m - 2) { h4 = false; why4 += "192b>2M-2;"; }
    { let cs = [3u64, 8, 9, 12, 16, 24, 32, 48, 64, 96, 192]; let mut seen = HashSet::new(); for &x in &b { for &c in &cs { if !seen.insert(c * x) { h4 = false; why4 += "C*b overlap;"; } } } }
    if b.len() != nc { why4 += "|B|!=R;"; }
    chk(&mut r, "H4", h4, &why4);
    // H5 anchor
    let mut u: BTreeMap<u64, i128> = BTreeMap::new(); // shift in units 1/(4M)
    for j in 1..m { u.insert(2 * j, 0); }
    let mut h5 = true; let mut why5 = String::new();
    for &x in &b { for c in [8u64, 32, 192] { if u.remove(&(c * x)).is_none() { h5 = false; why5 += "removed speed absent;"; } }
        for c in [12u64, 24, 48, 96] { match u.get_mut(&(c * x)) { Some(e) => *e = 2 * (mm + 1), None => { h5 = false; why5 += "rephase absent;"; } } }
        for c in [16u64, 64] { match u.get_mut(&(c * x)) { Some(e) => *e = -4, None => { h5 = false; why5 += "rephase absent;"; } } }
        for c in [3u64, 9] { if u.insert(c * x, mm).is_some() { h5 = false; why5 += "added speed clash;"; } } }
    if u.len() as i128 != mm - 1 - nc as i128 { h5 = false; why5 += "|U|!=M-1-R;"; }
    let mut mind = i128::MAX; let mut near: Vec<u64> = vec![];
    for (&v, &s) in &u { let pos = (2 * v as i128 + s).rem_euclid(4 * mm); let d = pos.min(4 * mm - pos); if d < mind { mind = d; } if d < 6 { near.push(v); } }
    if mind != 4 { h5 = false; why5 += &format!("min dist {} units != 4;", mind); }
    let mut expect = vec![2u64, 2 * m - 2]; if m >= 3 && (m - 3) % 96 == 0 && b.contains(&((m - 3) / 96)) { expect.push(m - 3); } expect.sort(); near.sort();
    if near != expect { h5 = false; why5 += &format!("near set {:?} != {:?};", near, expect); }
    chk(&mut r, "H5", h5, &why5);
    // H6 instance
    let mut speeds: Vec<i128> = u.keys().map(|&v| v as i128 * l).collect();
    for &(_, qq, c) in &sys.classes { let v = c * 2 * mm * l; if v % qq != 0 { speeds.push(-1); } else { speeds.push(v / qq); } }
    let ns = speeds.len(); let mx = *speeds.iter().max().unwrap(); speeds.sort(); let distinct = speeds.windows(2).all(|w| w[0] != w[1]) && speeds[0] > 0;
    let mut dens_ok = true; for &(rho, qq, c) in &sys.classes { if (c * rho * 4 * mm * l) % qq != 0 { dens_ok = false; } }
    chk(&mut r, "H6", ns as i128 == mm - 1 && distinct && dens_ok, "n!=M-1, repeated/non-positive speed, or shift denominator not | 4ML");
    // H7
    let mut h7 = 2 * mm + 1 <= 4 * mm && 8 * mm * mm <= 1000000000000 * 0 + 8 * mm * mm && 8 * mm * mm >= mm * (mm - 1);
    for &(_, qq, c) in &sys.classes { if !(qq * (4 * mm - 1) > 2 * mm * c) { h7 = false; } if !(8 * mm * c + 3 * qq <= 16 * mm * qq) { h7 = false; } }
    chk(&mut r, "H7", h7, "c*2M/(4M^2 Q) < 1/M-1/(4M^2) or two-sided rounding bound fails");
    // H8 yes-slot (one- and two-sided)
    let mut h8 = true; let mut why8 = String::new(); let mut h8s = "n/a (unsat)".to_string();
    if let Some(a) = sat {
        let res: Vec<i128> = (0..nu).map(|i| if (a >> i) & 1 == 1 { 2 } else { 1 }).collect();
        let mut y = 0i128; let mut md = 1i128; for (i, &p) in primes.iter().enumerate() { let mut x = y; while x.rem_euclid(p) != res[i] { x += md; } y = x; md *= p; }
        let unc = sys.classes.iter().all(|&(rho, qq, _)| y.rem_euclid(qq) != rho);
        let mmod = ((y - 1).rem_euclid(l) * inv(2 * mm, l)).rem_euclid(l);
        let tn = 1 + 2 * mm * mmod; let w = 8 * mm * mm * l; let per = 2 * mm * l; // t = tn/per
        for two in [false, true] {
            let eps = if two { l } else { 0 }; // 1/(8M^2) = L units of 1/W
            let mut mn = i128::MAX;
            let mut sh_anchor = |v: u64, s4m: i128| -> i128 { let mut s = s4m * 2 * mm * l; if two { if v == 2 { s += eps; } else if v == 2 * m - 2 { s -= eps; } else if m >= 3 && v == m - 3 && s4m == 2 * (mm + 1) { s -= eps; } } s };
            for (&v, &s4m) in &u { let s = sh_anchor(v, s4m); let vv = v as i128 * l; let pos = (((vv * tn) % per) * 4 * mm + s).rem_euclid(w); let d = pos.min(w - pos); if d < mn { mn = d; } }
            for &(rho, qq, c) in &sys.classes { let vv = c * 2 * mm * l / qq; let mut s = -(c * rho * 8 * mm * mm * (l / qq));
                if two { let num = -(c * rho * 8 * mm * mm); /* shift = num/Q in units 1/(8M^2) */ let rr_ = (2 * num + qq).div_euclid(2 * qq); s = rr_ * l; }
                let pos = (((vv * tn) % per) * 4 * mm + s).rem_euclid(w); let d = pos.min(w - pos); if d < mn { mn = d; } }
            let want = 8 * mm * l + eps; // 1/M + eps in units 1/W : (1/M)*W = 8ML
            if mn != want { h8 = false; why8 += &format!("{}-sided min {} != {};", if two { 2 } else { 1 }, mn, want); } else if two { h8s = format!("min = 1/M and 1/M+1/(8M^2) exact, y uncovered {}", unc); }
        }
        if !unc { h8 = false; why8 += "y covered;"; }
    }
    chk(&mut r, "H8", h8, &why8); let _ = h8s;
    // H9 Lean form
    if sc == Scale::Lean || mode == Mult::Lean {
        let qc = sys.classes.iter().map(|x| x.1).max().unwrap();
        let h9 = f.iter().all(|c| c.len() >= 2) && primes.iter().all(|&p| p + 1 <= mm) && qc + 1 <= mm && 576 * nc as i128 + 3 <= mm && m >= 4 && { let s: HashSet<(i128, i128)> = sys.classes.iter().map(|x| (x.1, x.2)).collect(); s.len() == nc };
        chk(&mut r, "H9", h9, "Lean CnfHyp conditions (width>=2, p+1<=M, Q+1<=M, 576R+3<=M, distinct pairs)");
    }
    // H10 uniform lemma
    let s_ = (nu + mu) as u128; let uni = (m as u128) >= 64 * s_.pow(4);
    let c1 = (*primes.last().unwrap() as u128).pow(3) <= m as u128; let c2 = 288 * nc as u128 <= m as u128 + 93;
    r.pass.push(("H10".into(), true, format!("M>=64s^4: {} ; (C1) p_nu^3<=M: {} ; (C2) 288R<=M+93: {} ; strict c<Q: {} ; c>=Q count {} ; largest speed {} ({} bits)", uni, c1, c2, strict, sys.flags_big_c, mx, bits(mx))));
    r
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let _ = a;
    let q = sieve(400_000); let mut bstar = vec![]; let mut b = 1u64; while bstar.len() < 3000 { if b % 2 == 1 && val3_even(b) { bstar.push(b); } b += 2; }
    let p = |v: usize, pos: bool| (v, pos);
    let mut forms: Vec<(String, usize, Vec<Cl>)> = vec![];
    forms.push(("nu1 (x1)".into(), 1, vec![vec![p(0, true)]]));
    forms.push(("nu1 (x1)(~x1)".into(), 1, vec![vec![p(0, true)], vec![p(0, false)]]));
    let two = |s: &[(bool, bool)]| -> Vec<Cl> { s.iter().map(|&(a, b)| vec![p(0, a), p(1, b)]).collect() };
    forms.push(("nu2 three 2-clauses".into(), 2, two(&[(true, true), (true, false), (false, true)])));
    forms.push(("nu2 four 2-clauses".into(), 2, two(&[(true, true), (true, false), (false, true), (false, false)])));
    forms.push(("nu3 one clause".into(), 3, vec![vec![p(0, true), p(1, true), p(2, true)]]));
    let eight: Vec<Cl> = { let mut f = vec![]; add_eight(&mut f); f };
    forms.push(("nu3 seven patterns".into(), 3, eight[1..].to_vec())); // all but (all false->pattern 0) -> see note
    forms.push(("nu3 eight patterns".into(), 3, eight.clone()));
    let f5 = rand_formula(5, 21, 20261226); let mut f5u = f5.clone(); add_eight(&mut f5u);
    forms.push(("nu5 mu21 random".into(), 5, f5)); forms.push(("nu5 random+eight".into(), 5, f5u));
    let f10 = rand_formula(10, 42, 20261226); let mut f10u = f10.clone(); add_eight(&mut f10u);
    forms.push(("nu10 mu42 random".into(), 10, f10)); forms.push(("nu10 random+eight".into(), 10, f10u));
    println!("formula notes: xorshift64 seed 20261226 (x^=x<<13; x^=x>>7; x^=x<<17), per clause: 3 distinct variables by rejection (v = next % nu), sorted, signs from bits of next(); duplicates rejected. 'seven patterns' = eight patterns minus pattern bit-vector 000 (pattern b: variable i positive iff bit i of b is 1, so the removed clause is (~x1 v ~x2 v ~x3)).");
    let mut total = 0; let mut fails: Vec<String> = vec![]; let mut flagged: Vec<String> = vec![];
    for (name, nu, f) in &forms {
        let width1 = f.iter().any(|c| c.len() < 2);
        for sc in [Scale::Star, Scale::Six, Scale::Lean] {
            if sc == Scale::Lean && width1 { continue; }
            let mode = if sc == Scale::Lean { Mult::Lean } else { Mult::Paper };
            let mut m = 4u64; let mut least = 0; while m < 5_000_000 { if admissible(&q, &bstar, f, *nu, m, sc, mode) { least = m; break; } m += 1; }
            let mut p2 = 0; for k in 2..30 { let mm = 1u64 << k; if mm >= least && admissible(&q, &bstar, f, *nu, mm, sc, mode) { p2 = mm; break; } }
            for (kind, mm) in [("least", least), ("pow2", p2)] {
                let r = run_case(&format!("{} [{}]", name, kind), f, *nu, mm, None, sc, mode, None, &q, &bstar);
                total += 1;
                let line: Vec<String> = r.pass.iter().map(|(n, ok, _)| format!("{}:{}", n, if *ok { "PASS" } else { "FAIL" })).collect();
                println!("{} | {}", r.name, line.join(" "));
                for (n, ok, why) in &r.pass { if !*ok { fails.push(format!("{} {} : {}", r.name, n, why)); } if n == "H10" { println!("      {}", why); if why.contains("c>=Q count") && !why.contains("count 0") { flagged.push(r.name.clone()); } } }
            }
        }
    }
    println!("\n== NEGATIVE CONTROLS (each must print FAIL at the named item)");
    let f31 = vec![vec![p(0, true), p(1, true), p(2, true)]];
    let r = run_case("CTRL nu3 mu1 M=15015 scales coprime to 6", &f31, 3, 15015, None, Scale::Six, Mult::Paper, None, &q, &bstar);
    for (n, ok, why) in &r.pass { println!("  {} {} {} {}", r.name, n, if *ok { "PASS" } else { "FAIL" }, why); }
    let r = run_case("CTRL scales contain 3 and 9", &f31, 3, 5000, None, Scale::Six, Mult::Paper, Some({ let mut v = vec![1u64, 3, 9]; v.extend((4..11).map(|i| 6 * i as u64 + 1)); v }), &q, &bstar);
    for (n, ok, why) in &r.pass { if n == "H4" { println!("  {} {} {} {}", r.name, n, if *ok { "PASS" } else { "FAIL" }, why); } }
    let r = run_case("CTRL system prime 3 divides M=1830, primes forced (3,5)", &forms[3].2, 2, 1830, Some(vec![3, 5]), Scale::Six, Mult::Paper, None, &q, &bstar);
    for (n, ok, why) in &r.pass { if n == "H1" { println!("  {} {} {} {}", r.name, n, if *ok { "PASS" } else { "FAIL" }, why); } }
    let r = run_case("CTRL (x1)(~x1) with multipliers restricted to c<Q", &forms[1].2, 1, 676, None, Scale::Star, Mult::Strict, None, &q, &bstar);
    for (n, ok, why) in &r.pass { if n == "H2" { println!("  {} {} {} {}", r.name, n, if *ok { "PASS" } else { "FAIL" }, why); } }
    println!("\ncases {} ; FAIL list ({}):", total, fails.len()); for f in &fails { println!("  {}", f); }
    println!("flagged c>=Q cases: {:?}", flagged);
}
