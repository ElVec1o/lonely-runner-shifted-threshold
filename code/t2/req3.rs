// CHECK_3 (folder t2): brute-force check of the coset/subset-sum form (Proposition I2). All arithmetic over F_3, exact.
use std::collections::BTreeSet;
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) } }
fn pow3(n: usize) -> usize { 3usize.pow(n as u32) }
/// RREF over F3 of rows (each Vec<u8> len c). returns (rows, pivots)
fn rref(mut g: Vec<Vec<u8>>, c: usize) -> (Vec<Vec<u8>>, Vec<usize>) {
    let mut piv = vec![]; let mut r = 0;
    for col in 0..c { if r >= g.len() { break; }
        let Some(p) = (r..g.len()).find(|&i| g[i][col] != 0) else { continue }; g.swap(r, p);
        let inv = if g[r][col] == 1 { 1 } else { 2 }; for x in g[r].iter_mut() { *x = (*x * inv) % 3; }
        for i in 0..g.len() { if i != r && g[i][col] != 0 { let f = g[i][col]; for j in 0..c { g[i][j] = (g[i][j] + 3 * 3 - f * g[r][j]) % 3; } } }
        piv.push(col); r += 1; }
    g.truncate(r); (g, piv)
}
fn parity_check(g: &Vec<Vec<u8>>, piv: &Vec<usize>, c: usize) -> Vec<Vec<u8>> {
    let mut h = vec![]; for f in 0..c { if piv.contains(&f) { continue; } let mut row = vec![0u8; c]; row[f] = 1; for (i, &p) in piv.iter().enumerate() { row[p] = (3 - g[i][f]) % 3; } h.push(row); }
    for hr in &h { for gr in g { let d: u32 = (0..c).map(|j| hr[j] as u32 * gr[j] as u32).sum(); assert!(d % 3 == 0, "G H^T != 0"); } }
    h
}
fn code_words(g: &Vec<Vec<u8>>, c: usize) -> Vec<Vec<u8>> {
    let k = g.len(); let mut out = vec![]; for idx in 0..pow3(k) { let mut w = vec![0u8; c]; let mut t = idx; for i in 0..k { let co = (t % 3) as u8; t /= 3; for j in 0..c { w[j] = (w[j] + co * g[i][j]) % 3; } } out.push(w); } out
}
fn enc(v: &[u8]) -> usize { v.iter().rev().fold(0usize, |a, &x| a * 3 + x as usize) }
/// (a) AVOID
fn avoid(y: &Vec<Vec<u8>>, c: usize) -> bool {
    let mut seen = vec![false; pow3(c)];
    for w in y { for mask in 0..(1usize << c) { let phi: Vec<u8> = (0..c).map(|i| (w[i] + 1 + ((mask >> i) & 1) as u8) % 3).collect(); seen[enc(&phi)] = true; } }
    seen.iter().all(|&b| b)
}
/// (b) COSET: every coset has a vector with all coordinates nonzero. canonical coset id = min encoding over y in Y.
fn coset(y: &Vec<Vec<u8>>, c: usize) -> bool {
    let ncos = pow3(c) / y.len(); let mut ids: BTreeSet<usize> = BTreeSet::new();
    for mask in 0..(1usize << c) { let x: Vec<u8> = (0..c).map(|i| 1 + ((mask >> i) & 1) as u8).collect();
        let id = y.iter().map(|w| enc(&(0..c).map(|i| (x[i] + w[i]) % 3).collect::<Vec<u8>>())).min().unwrap(); ids.insert(id); }
    ids.len() == ncos
}
/// subset sums of given column vectors (each of length m) cover F_3^m ?
fn subset_cover(cols: &Vec<Vec<u8>>, m: usize) -> bool {
    let mut set = vec![false; pow3(m)]; set[0] = true;
    for col in cols { let mut ns = set.clone();
        for idx in 0..pow3(m) { if !set[idx] { continue; } let mut t = idx; let mut v = vec![0u8; m]; for i in 0..m { v[i] = (t % 3) as u8; t /= 3; }
            let s: Vec<u8> = (0..m).map(|i| (v[i] + col[i]) % 3).collect(); ns[enc(&s)] = true; }
        set = ns; }
    set.iter().all(|&b| b)
}
/// (c') H({1,2}^c) = F_3^m
fn h_cover(h: &Vec<Vec<u8>>, c: usize, m: usize) -> bool {
    let mut set = vec![false; pow3(m)];
    for mask in 0..(1usize << c) { let s: Vec<u8> = (0..m).map(|r| ((0..c).map(|j| (1 + ((mask >> j) & 1) as u32) * h[r][j] as u32).sum::<u32>() % 3) as u8).collect(); set[enc(&s)] = true; }
    set.iter().all(|&b| b)
}
/// (d) LATTICE: mu_inf(L) <= 1 for L = {x in Z^c: x mod 3 in Y}. Brute force over the half-integer grid p in (1/2 Z / 3Z)^c (c<=7),
/// or the half-odd grid {1/2,3/2,5/2}^c (c>=8; integer coordinates only relax the constraint); also a quarter grid for c<=4.
/// dist in units 1/u (u = 2 or 4) from p_i/u to y_i + 3Z.
fn lattice(y: &Vec<Vec<u8>>, c: usize, unit: i32, odd_only: bool) -> bool {
    let per = 3 * unit; let lim = unit; // mu<=1 iff exists y with all dist <= 1 i.e. <= unit in 1/unit units
    let vals: Vec<i32> = (0..per).filter(|&p| !odd_only || (p * 2 / unit) % 2 == 1 && p * 2 % unit == 0).collect();
    let nv = vals.len(); let mut idx = vec![0usize; c];
    loop {
        let p: Vec<i32> = idx.iter().map(|&i| vals[i]).collect();
        let ok = y.iter().any(|w| (0..c).all(|i| { let d = (p[i] - unit * w[i] as i32).rem_euclid(per); d.min(per - d) <= lim }));
        if !ok { return false; }
        let mut k = 0; while k < c { idx[k] += 1; if idx[k] < nv { break; } idx[k] = 0; k += 1; } if k == c { break; }
    }
    true
}
struct Res { a: bool, b: bool, c: bool, c2: bool, d: bool, gen: bool }
fn analyse(gmat: Vec<Vec<u8>>, c: usize) -> (Res, usize, usize) {
    let (g, piv) = rref(gmat, c); let k = g.len(); let m = c - k;
    let y = code_words(&g, c); let h = parity_check(&g, &piv, c);
    let a = avoid(&y, c); let b = coset(&y, c);
    // columns of H (length m)
    let cols: Vec<Vec<u8>> = (0..c).map(|j| (0..m).map(|r| h[r][j]).collect()).collect();
    let cc = subset_cover(&cols, m); let c2 = h_cover(&h, c, m);
    let d = if c <= 7 { lattice(&y, c, 2, false) } else { lattice(&y, c, 2, true) };
    // control: subset sums of columns of a GENERATOR matrix cover F_3^k
    let gcols: Vec<Vec<u8>> = (0..c).map(|j| (0..k).map(|r| g[r][j]).collect()).collect();
    let gen = subset_cover(&gcols, k);
    (Res { a, b, c: cc, c2, d, gen }, k, m)
}
fn main() {
    let t0 = std::time::Instant::now(); let mut rng = Rng(20261225);
    println!("== CHECK_3 ==");
    let (mut n, mut mism, mut na_true, mut gen_mism, mut fine_mism, mut fine_n) = (0, 0, 0, 0, 0, 0);
    let mut by_c = [[0usize; 2]; 10];
    for _ in 0..2000 {
        let c = 3 + (rng.next() % 7) as usize; let k = (rng.next() % (c as u64 + 1)) as usize;
        let gm: Vec<Vec<u8>> = (0..k).map(|_| (0..c).map(|_| (rng.next() % 3) as u8).collect()).collect();
        let (r, _, _) = analyse(gm.clone(), c); n += 1;
        if r.a { na_true += 1; } by_c[c][r.a as usize] += 1;
        if !(r.a == r.b && r.b == r.c && r.c == r.d && r.c == r.c2) { mism += 1; println!("MISMATCH c={} G={:?} a={} b={} c={} c'={} d={}", c, gm, r.a, r.b, r.c, r.c2, r.d); }
        if r.gen != r.a { gen_mism += 1; }
        if c <= 4 { let (g, _) = rref(gm.clone(), c); let y = code_words(&g, c); let f = lattice(&y, c, 4, false); fine_n += 1; if f != r.d { fine_mism += 1; } }
    }
    println!("random codes: {} instances (c=3..9, dim k uniform in 0..=c): (a) true in {} / false in {}; mismatches among (a),(b),(c),(c'),(d): {}", n, na_true, n - na_true, mism);
    for c in 3..10 { println!("   c={}: (a) false {} / true {}", c, by_c[c][0], by_c[c][1]); }
    println!("quarter-grid refinement of (d) for c<=4: {} instances, {} disagree with half-grid", fine_n, fine_mism);
    println!("CONTROL (c) replaced by generator-matrix column subset sums: disagrees with (a) on {} / {} instances", gen_mism, n);
    // graphs: connected simple graphs with <= 7 edges, canonical by brute-force permutations
    let mut graphs: BTreeSet<(usize, Vec<(usize, usize)>)> = BTreeSet::new(); graphs.insert((2, vec![(0, 1)]));
    let mut level: BTreeSet<(usize, Vec<(usize, usize)>)> = graphs.clone(); let mut total = graphs.clone();
    let canon = |nv: usize, es: &Vec<(usize, usize)>| -> Vec<(usize, usize)> {
        let mut best: Option<Vec<(usize, usize)>> = None; let mut perm: Vec<usize> = (0..nv).collect();
        fn rec(k: usize, perm: &mut Vec<usize>, es: &Vec<(usize, usize)>, best: &mut Option<Vec<(usize, usize)>>) {
            if k == perm.len() { let mut e: Vec<(usize, usize)> = es.iter().map(|&(a, b)| { let (x, y) = (perm[a], perm[b]); if x < y { (x, y) } else { (y, x) } }).collect(); e.sort(); if best.as_ref().map_or(true, |b| e < *b) { *best = Some(e); } return; }
            for i in k..perm.len() { perm.swap(k, i); rec(k + 1, perm, es, best); perm.swap(k, i); } }
        rec(0, &mut perm, es, &mut best); best.unwrap() };
    for _e in 2..=7 { let mut next: BTreeSet<(usize, Vec<(usize, usize)>)> = BTreeSet::new();
        for (nv, es) in &level {
            for a in 0..*nv { for b in a + 1..*nv { if es.contains(&(a, b)) { continue; } let mut e2 = es.clone(); e2.push((a, b)); next.insert((*nv, canon(*nv, &e2))); } }
            for a in 0..*nv { let mut e2 = es.clone(); e2.push((a, *nv)); next.insert((nv + 1, canon(nv + 1, &e2))); } }
        for x in &next { total.insert(x.clone()); } level = next; }
    println!("connected simple graphs with 1..7 edges (up to iso): {} (expected 1+1+3+5+12+30+79 = 131)", total.len());
    let (mut gm, mut gcol_yes, mut gdirect_mism) = (0, 0, 0);
    for (nv, es) in &total { let c = es.len(); let nv = *nv;
        // cut space generator: one row per vertex v: y_e = [e leaves... ] kappa_u - kappa_v (oriented u<v): row for vertex x
        let rows: Vec<Vec<u8>> = (0..nv).map(|x| es.iter().map(|&(u, v)| if u == x { 1 } else if v == x { 2 } else { 0 }).collect()).collect();
        let (r, _, _) = analyse(rows, c);
        // direct Z_3-group colourability: every edge labelling phi has colouring kappa with kappa_u - kappa_v != phi_e
        let mut colourable = true;
        'lab: for lab in 0..pow3(c) { let phi: Vec<u8> = (0..c).map(|i| ((lab / pow3(i)) % 3) as u8).collect();
            let mut found = false;
            for col in 0..pow3(nv - 1) { let kap: Vec<u8> = std::iter::once(0).chain((0..nv - 1).map(|i| ((col / pow3(i)) % 3) as u8)).collect();
                if es.iter().zip(&phi).all(|(&(u, v), &p)| (kap[u] + 3 - kap[v]) % 3 != p) { found = true; break; } }
            if !found { colourable = false; break 'lab; } }
        if colourable { gcol_yes += 1; }
        if !(r.a == r.b && r.b == r.c && r.c == r.d && r.c == r.c2) { gm += 1; println!("GRAPH MISMATCH {:?}", es); }
        if colourable != r.a { gdirect_mism += 1; println!("GRAPH direct colouring {} vs (a) {} : {:?}", colourable, r.a, es); }
    }
    println!("graphs: {} ; (a) true (Z3-group colourable) for {} ; mismatches among (a),(b),(c),(c'),(d): {} ; mismatches of (a) vs direct labelling/colouring brute force: {}", total.len(), gcol_yes, gm, gdirect_mism);
    println!("== time {:.1}s ==", t0.elapsed().as_secs_f64());
}
