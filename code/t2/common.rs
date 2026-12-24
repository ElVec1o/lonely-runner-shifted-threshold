// t2 common: Poliakova configuration builder, compact exact sweep, shifted ML (ported from an earlier test program (function ml_core)).
#![allow(dead_code)]
pub fn gcd(a: u64, b: u64) -> u64 { let (mut a, mut b) = (a, b); while b != 0 { let t = a % b; a = b; b = t; } a }
pub fn gcd_i(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
pub fn phi(m: u64) -> u64 { (1..=m).filter(|&a| gcd(a, m) == 1).count() as u64 }

/// runner = (velocity v, shift a) with shift a/(4M) mod 1, 0<=a<4M
pub type Run = (u64, u64);
#[derive(Clone, Copy, PartialEq)]
pub enum Var { Main, SwapShifts, Drop9 }
/// Poliakova P_{K,B}, K = M-1. Returns runners and the list of "rule" runners (rephased or added) for the kill formula.
pub fn build(m: u64, scales: &[u64], var: Var) -> (Vec<Run>, Vec<Run>) {
    let k = m - 1; let fm = 4 * m;
    let mid = 2 * (m + 1) % fm; let neg = fm - 4; let quarter = m;
    let (g1, g2) = if var == Var::SwapShifts { (neg, mid) } else { (mid, neg) };
    let mut rm: std::collections::HashSet<u64> = Default::default();
    let mut ph: std::collections::HashMap<u64, u64> = Default::default();
    let mut add: Vec<Run> = vec![];
    for &b in scales {
        for x in [8, 32, 192] { rm.insert(x * b); }
        for x in [12, 24, 48, 96] { ph.insert(x * b, g1); }
        for x in [16, 64] { ph.insert(x * b, g2); }
        add.push((3 * b, quarter)); if var != Var::Drop9 { add.push((9 * b, quarter)); }
    }
    let mut out = vec![]; let mut rule = vec![];
    for j in 1..=k { let v = 2 * j; if rm.contains(&v) { continue; }
        if let Some(&a) = ph.get(&v) { out.push((v, a)); rule.push((v, a)); } else { out.push((v, 0)); } }
    for &r in &add { out.push(r); rule.push(r); }
    (out, rule)
}
pub fn admissible(m: u64) -> Vec<u64> { let k = m - 1; (1..).take_while(|&b| 192 * b <= 2 * k).filter(|&b| gcd(b, 6) == 1).collect() }
pub fn distinct(v: &[Run]) -> bool { let mut s: Vec<u64> = v.iter().map(|r| r.0).collect(); s.sort(); let n = s.len(); s.dedup(); s.len() == n }

/// exact f at t = n/d (d>0): returns (min dist numerator, 4*M*d) so f = num/den. runners shift a/(4M).
pub fn f_at(m: u64, runs: &[Run], n: i128, d: i128) -> (i128, i128) {
    let den = 4 * m as i128 * d; let mut best = den;
    for &(v, a) in runs { let r = (4 * m as i128 * v as i128 * n + a as i128 * d).rem_euclid(den); let x = r.min(den - r); if x < best { best = x; } }
    (best, den)
}

pub type Fr = (i64, i64);
pub struct Gaps { pub pts: Vec<Fr>, pub ivs: Vec<(Fr, Fr)>, pub n_pts: u64, pub n_iv: u64, pub arcs: usize }
fn lt(a: Fr, b: Fr) -> bool { (a.0 as i128) * (b.1 as i128) < (b.0 as i128) * (a.1 as i128) }
fn le(a: Fr, b: Fr) -> bool { (a.0 as i128) * (b.1 as i128) <= (b.0 as i128) * (a.1 as i128) }
fn eq(a: Fr, b: Fr) -> bool { (a.0 as i128) * (b.1 as i128) == (b.0 as i128) * (a.1 as i128) }
fn red(a: Fr) -> Fr { let g = gcd_i(a.0 as i128, a.1 as i128).max(1) as i64; (a.0 / g, a.1 / g) }

/// A = { t in [0,1] : ||v t + a/(4M)|| >= 1/M for all runners } as gaps of the union of open forbidden arcs.
/// arc k of runner: t in ((4Mk - a - 4)/(4Mv), (4Mk - a + 4)/(4Mv)).
pub fn sweep(m: u64, runs: &[Run], cap: usize) -> Gaps {
    let fm = 4 * m as i64;
    let mut arcs: Vec<(i32, u32)> = vec![];
    for &(v, a) in runs { let den = fm * v as i64;
        for k in 0..=(v as i64) { let sn = fm * k - a as i64 - 4; let en = sn + 8; if en <= 0 || sn >= den { continue; } arcs.push((sn as i32, den as u32)); } }
    arcs.sort_unstable_by(|x, y| ((x.0 as i64) * (y.1 as i64)).cmp(&((y.0 as i64) * (x.1 as i64))));
    let mut g = Gaps { pts: vec![], ivs: vec![], n_pts: 0, n_iv: 0, arcs: arcs.len() };
    let mut fr: Fr = (0, 1);
    let rec = |g: &mut Gaps, lo: Fr, hi: Fr| { if eq(lo, hi) { g.n_pts += 1; if g.pts.len() < cap { g.pts.push(red(lo)); } } else { g.n_iv += 1; if g.ivs.len() < cap { g.ivs.push((red(lo), red(hi))); } } };
    for &(sn, den) in &arcs { let s: Fr = (sn as i64, den as i64); let e: Fr = (sn as i64 + 8, den as i64);
        if le(fr, s) { if le(fr, (1, 1)) { let hi = if lt((1, 1), s) { (1, 1) } else { s }; rec(&mut g, fr, hi); } }
        if lt(fr, e) { fr = e; } }
    if le(fr, (1, 1)) { rec(&mut g, fr, (1, 1)); }
    g
}

// ---- shifted ML (ported from an earlier test program (function ml_core); candidates t=(kD-a_i-a_j)/(D(v_i+v_j))), D = 4M
pub fn ml_core(v: &[u64], a: &[u64], d: u64) -> (u64, u64) {
    let n = v.len(); let (mut bn, mut bd): (u128, u128) = (0, 1);
    for i in 0..n { for j in i..n {
        let w = v[i] + v[j]; let l = d * w; let base = (a[i] + a[j]) % l;
        for k in 0..w { let r = (k * d + l - base) % l; let mut mm = l; let mut ok = true;
            for q in 0..n { let x = (r * v[q] + a[q] * w) % l; let dd = if x < l - x { x } else { l - x };
                if dd < mm { mm = dd; if (mm as u128) * bd <= bn * (l as u128) { ok = false; break; } } }
            if ok && (mm as u128) * bd > bn * (l as u128) { bn = mm as u128; bd = l as u128; } } } }
    let g = { let (mut x, mut y) = (bn, bd); while y != 0 { let t = x % y; x = y; y = t; } x.max(1) };
    ((bn / g) as u64, (bd / g) as u64)
}
