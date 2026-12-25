// req1: build and exactly decide the genuine-formula instances. Exact integer arithmetic (i64/i128), no floats in decisions.
// Units: every time/phase/level is an integer multiple of 1/U0, U0 = 8 M^2 L.  1/M = 8ML units, 1/(4M^2) = 2L, 1/(8M^2) = L.
use std::cmp::Ordering;
use std::time::Instant;
type F = (i128, i128); // value num/den, den>0
fn cmpf(a: F, b: F) -> Ordering { (a.0 * b.1).cmp(&(b.0 * a.1)) }
fn fdiv(a: i128, b: i128) -> i128 { a.div_euclid(b) }
fn cdiv(a: i128, b: i128) -> i128 { -((-a).div_euclid(b)) }
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }

#[derive(Clone)]
struct Inst { name: String, m: i64, l: i64, u0: i64, anchor: Vec<(i64, i64)>, extras: Vec<(i64, i64)>, t_yes: i64, t_no: i64, sat: bool, two: bool }
#[derive(Clone, Copy, PartialEq)] enum Ctl { None, NoD, Swap, Drop9 }

fn build_anchor(m: i64, b: &[i64], two: bool, l: i64, ctl: Ctl) -> Vec<(i64, i64)> {
    let u0 = 8 * m * m * l; let mut mp: std::collections::BTreeMap<i64, i64> = std::collections::BTreeMap::new();
    for j in 1..m { mp.insert(2 * j, 0); }
    let (reph, neg) = (4 * m * (m + 1) * l, -8 * m * l); let (ra, rb) = if ctl == Ctl::Swap { (neg, reph) } else { (reph, neg) };
    for &x in b {
        for c in [8i64, 32, 192] { assert!(mp.remove(&(c * x)).is_some()); }
        for c in [12i64, 24, 48, 96] { *mp.get_mut(&(c * x)).unwrap() = ra; }
        for c in [16i64, 64] { *mp.get_mut(&(c * x)).unwrap() = rb; }
        for c in [3i64, 9] { if ctl == Ctl::Drop9 && c == 9 { continue; } assert!(mp.insert(c * x, 2 * m * m * l).is_none()); }
    }
    if two { *mp.get_mut(&2).unwrap() += l; *mp.get_mut(&(2 * m - 2)).unwrap() -= l;
        for &x in b { if 96 * x == m - 3 { *mp.get_mut(&(96 * x)).unwrap() -= l; } } }
    mp.into_iter().map(|(v, s)| (v, s.rem_euclid(u0))).collect()
}
fn make(name: &str, m: i64, l: i64, b: &[i64], classes: &[(i64, i64, i64)], sat: bool, two: bool, nod: bool, ctl: Ctl, pad: bool) -> Inst {
    let u0 = 8 * m * m * l; let anchor = build_anchor(m, b, two, l, ctl); let d = if nod { 1 } else { 2 * m }; let mut extras = vec![];
    for &(rho, q, c) in classes { let v = c * d * l; assert!(v % q == 0); let v = v / q;
        let sh = if two { let num = -(c * rho * 8 * m * m); let r = (2 * num as i128 + q as i128).div_euclid(2 * q as i128) as i64; r * l } else { -(c * rho * 8 * m * m * (l / q)) };
        extras.push((v, sh.rem_euclid(u0))); }
    if pad { let umax = anchor.iter().map(|x| x.0).max().unwrap() / 2 + 1; let umax = (umax.max(anchor.last().unwrap().0 + 1)) as i64; extras.push((2 * m * l * umax, u0 / 2)); }
    let eps = if two { l } else { 0 };
    Inst { name: name.to_string(), m, l, u0, anchor, extras, t_yes: 8 * m * l + eps, t_no: if two { 8 * m * l - l } else { 8 * m * l - 2 * l }, sat, two }
}
struct Sw { points: u64, intervals: u64, first: Option<(i64, i64)>, pieces: Vec<(F, F)> }
// sweep runners (v, s) at level T over windows [w*wlen, (w+1)*wlen), w < nw ; alive = complement of open arcs ; windows half open.
fn sweep(run: &[(i64, i64)], u0: i64, t: i64, wlen: i64, nw: i64, collect: bool, stop: bool) -> Sw {
    let mut res = Sw { points: 0, intervals: 0, first: None, pieces: vec![] };
    let mut arcs: Vec<(i64, i64, i64)> = Vec::with_capacity(1 << 16); // (l_num, r_num, v)
    let u0w = u0 as i128;
    for w in 0..nw {
        let lo = w * wlen; let hi = lo + wlen; arcs.clear();
        for &(v, s) in run {
            let nmin = fdiv(v as i128 * lo as i128 + s as i128 - t as i128, u0w) + 1;
            let nmax = cdiv(v as i128 * hi as i128 + s as i128 + t as i128, u0w) - 1;
            let mut n = nmin; while n <= nmax { let base = (n * u0w) as i64 - s; arcs.push((base - t, base + t, v)); n += 1; }
        }
        arcs.sort_unstable_by(|a, b| ((a.0 as i128) * (b.2 as i128)).cmp(&((b.0 as i128) * (a.2 as i128))));
        let hif: F = (hi as i128, 1); let mut f: F = (lo as i128, 1); let mut done = false;
        for &(ln, rn, v) in arcs.iter() {
            let l: F = (ln as i128, v as i128); let r: F = (rn as i128, v as i128);
            if cmpf(l, f) != Ordering::Less { // f not covered
                if cmpf(f, hif) == Ordering::Less {
                    let e = if cmpf(l, hif) == Ordering::Less { l } else { hif };
                    if cmpf(l, f) == Ordering::Equal { res.points += 1; } else { res.intervals += 1; }
                    if res.first.is_none() { res.first = Some((f.0 as i64, f.1 as i64)); }
                    if collect { res.pieces.push((f, e)); }
                    if stop { return res; }
                }
                f = r;
            } else if cmpf(r, f) == Ordering::Greater { f = r; }
            if cmpf(f, hif) != Ordering::Less { done = true; break; }
        }
        if !done && cmpf(f, hif) == Ordering::Less { res.intervals += 1; if res.first.is_none() { res.first = Some((f.0 as i64, f.1 as i64)); } if collect { res.pieces.push((f, hif)); } if stop { return res; } }
    }
    res
}
fn route_a(i: &Inst, t: i64, stop: bool) -> Sw {
    let run: Vec<(i64, i64)> = i.anchor.iter().map(|&(v, s)| (v * i.l, s)).chain(i.extras.iter().cloned()).collect();
    sweep(&run, i.u0, t, 4 * i.m, 2 * i.m * i.l, false, stop)
}
fn anchor_pieces(i: &Inst, t: i64) -> Sw { sweep(&i.anchor, i.u0, t, 4 * i.m * i.l, 2 * i.m, true, false) }
// subtract open arcs of gadget (sg, sh) at lift m from closed pieces (values in x)
fn subtract(pieces: Vec<(F, F)>, sg: i64, sh: i64, m: i64, l: i64, u0: i64, t: i64) -> Vec<(F, F)> {
    let (sg, sh, m, l, u0, t) = (sg as i128, sh as i128, m as i128, l as i128, u0 as i128, t as i128);
    let den = sg * u0; let mut out = vec![];
    for (a, b) in pieces {
        let kmin = fdiv(sg * u0 * (m * a.1 + a.0) + (sh - t) * a.1 * l, u0 * a.1 * l) + 1;
        let kmax = cdiv(sg * u0 * (m * b.1 + b.0) + (sh + t) * b.1 * l, u0 * b.1 * l) - 1;
        let mut arcs: Vec<(i128, i128)> = vec![]; let mut k = kmin;
        while k <= kmax { arcs.push(((k * u0 - sh - t) * l - m * sg * u0, (k * u0 - sh + t) * l - m * sg * u0)); k += 1; }
        arcs.sort();
        let mut f = a; let mut dead = false;
        for (ln, rn) in arcs { let l_: F = (ln, den); let r_: F = (rn, den);
            if cmpf(l_, f) != Ordering::Less { if cmpf(f, b) != Ordering::Greater { out.push((f, if cmpf(l_, b) == Ordering::Less { l_ } else { b })); } f = r_; }
            else if cmpf(r_, f) == Ordering::Greater { f = r_; }
            if cmpf(f, b) == Ordering::Greater { dead = true; break; } }
        if !dead && cmpf(f, b) != Ordering::Greater { out.push((f, b)); }
    }
    out
}
// pinned-anchor decider: returns (alive points, alive intervals, |A_U| pieces)
fn route_b(i: &Inst, t: i64, stop: bool) -> (u64, u64, usize) {
    let sw = anchor_pieces(i, t); let mut pcs: Vec<(F, F)> = vec![]; // merge adjacent
    for p in sw.pieces.iter() { let a = (p.0 .0, p.0 .1 * i.u0 as i128); let b = (p.1 .0, p.1 .1 * i.u0 as i128); pcs.push((a, b)); }
    let na = pcs.len(); let (mut pts, mut ivs) = (0u64, 0u64);
    for p in pcs { for m in 0..i.l {
        let mut cur = vec![p];
        for &(sg, sh) in &i.extras { cur = subtract(cur, sg, sh, m, i.l, i.u0, t); if cur.is_empty() { break; } }
        for (a, b) in cur { if cmpf(a, b) == Ordering::Equal { pts += 1; } else { ivs += 1; } }
        if stop && (pts + ivs) > 0 { return (pts, ivs, na); } } }
    (pts, ivs, na)
}
fn bisect<G: FnMut(i64) -> bool>(mut lo: i64, mut hi: i64, mut alive: G) -> i64 { // alive(lo) true, alive(hi) false -> largest alive
    while hi - lo > 1 { let mid = lo + (hi - lo) / 2; if alive(mid) { lo = mid; } else { hi = mid; } } lo
}
fn describe(i: &Inst) {
    let l = i.l; let mut sp: Vec<i64> = i.anchor.iter().map(|x| x.0 * l).chain(i.extras.iter().map(|x| x.0)).collect(); let n = sp.len(); let mx = *sp.iter().max().unwrap(); sp.sort(); sp.dedup();
    println!("[{}] M={} L={} n={} (M-1={}) distinct speeds {} largest speed {} |U|={} extras={} U0={} T_yes={} T_no={} two_sided={}", i.name, i.m, l, n, i.m - 1, sp.len(), mx, i.anchor.len(), i.extras.len(), i.u0, i.t_yes, i.t_no, i.two);
}
fn save(i: &Inst, dir: &str) {
    use std::io::Write; let mut f = std::fs::File::create(format!("{}/{}.txt", dir, i.name.replace(['(', ')', ' ', '+'], "_"))).unwrap();
    writeln!(f, "# instance {} : M={} L={} ; speeds and shifts as integers over U0={} (=8 M^2 L); line: speed shift", i.name, i.m, i.l, i.u0).unwrap();
    for &(v, s) in &i.anchor { writeln!(f, "{} {}", v * i.l, s).unwrap(); } for &(v, s) in &i.extras { writeln!(f, "{} {}", v, s).unwrap(); }
}
fn expect_au(m: i64, nb: usize) -> i64 { let mut ph = 0; for a in 1..=2 * m { if gcd(a as u64, m as u64) == 1 { ph += 1; } } let _ = ph; let phi = (1..=m).filter(|&a| gcd(a as u64, m as u64) == 1).count() as i64; 2 * phi - 4 * nb as i64 }

fn run_inst(i: &Inst, a_full: bool, outdir: &str) {
    let t0 = Instant::now(); describe(i); save(i, outdir);
    let (pts, ivs, na) = route_b(i, i.t_yes, false);
    let au = anchor_pieces(i, 8 * i.m * i.l).points; // anchor alone at 1/M (one-sided level)
    println!("  |A_U(1/M)| = {} (anchor pieces at T_yes {}); predicted 2phi(M)-4|B| = {}", au, na, expect_au(i.m, (i.m - 1) as usize - i.anchor.len()));
    if i.sat {
        println!("  ROUTE B (pinned anchor): alive at T_yes: points {} intervals {} [{:.1}s]", pts, ivs, t0.elapsed().as_secs_f64());
        let (p2, i2, _) = route_b(i, i.t_yes + 1, true); println!("  ROUTE B: dead at T_yes+1: points {} intervals {}", p2, i2);
        if a_full { let a = route_a(i, i.t_yes, false); println!("  ROUTE A (direct sweep): alive at T_yes: points {} intervals {} first t-num/den {:?} [{:.1}s]", a.points, a.intervals, a.first, t0.elapsed().as_secs_f64());
            let a2 = route_a(i, i.t_yes + 1, true); println!("  ROUTE A: dead at T_yes+1: points {} intervals {} [{:.1}s]", a2.points, a2.intervals, t0.elapsed().as_secs_f64()); }
    } else {
        let (pn, inn, _) = route_b(i, i.t_no, true); println!("  ROUTE B: at T_no: points {} intervals {} (must be 0/0) [{:.1}s]", pn, inn, t0.elapsed().as_secs_f64());
        let (mut hi_, mut step) = (i.t_no, 1i64); let mut lo_ = i.t_no - 1; loop { if route_b(i, lo_, true).0 + route_b(i, lo_, true).1 > 0 { break; } hi_ = lo_; step *= 2; lo_ = i.t_no - step; }
        let tb = bisect(lo_, hi_, |t| { let r = route_b(i, t, true); r.0 + r.1 > 0 }); println!("  ROUTE B bisection: largest alive T* = {} ; ML = [T*, T*+1)/U0 ; T_no - T* = {} units of 1/U0 (1/(8M^2L)); 1/M - ML in units of 1/(4M^2) in [{:.3},{:.3}]", tb, i.t_no - tb, (i.t_yes - tb - 1) as f64 / (2 * i.l) as f64, (i.t_yes - tb) as f64 / (2 * i.l) as f64);
        if a_full { let a = route_a(i, i.t_no, true); println!("  ROUTE A: at T_no: points {} intervals {} (must be 0/0) [{:.1}s]", a.points, a.intervals, t0.elapsed().as_secs_f64());
            let a1 = route_a(i, tb, true); let a2 = route_a(i, tb + 1, true); println!("  ROUTE A: alive at T* ({}): {} ; alive at T*+1: {} [{:.1}s]", tb, a1.points + a1.intervals > 0, a2.points + a2.intervals > 0, t0.elapsed().as_secs_f64()); }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let which = a[1].as_str(); let full = a.get(2).map(|s| s == "A").unwrap_or(false);
    let out = "instances"; std::fs::create_dir_all(out).unwrap();
    let b1s = [1i64, 5]; let b1u = [1i64, 5, 7]; let b2s = [1i64, 5, 7, 9, 11, 13, 17]; let b2u = [1i64, 5, 7, 9, 11, 13, 17, 19];
    let c1s = [(0i64, 3i64, 1i64), (1, 3, 2)]; let c1u = [(0i64, 3i64, 1i64), (1, 3, 2), (2, 3, 4)];
    let c2s = [(0i64, 3i64, 1i64), (0, 5, 1), (3, 5, 2), (4, 5, 3), (1, 15, 1), (7, 15, 2), (11, 15, 4)];
    let mut c2u = c2s.to_vec(); c2u.push((2, 15, 7));
    let bLs = [1i64, 7, 13, 19, 25, 31, 37]; let bLu = [1i64, 7, 13, 19, 25, 31, 37, 43];
    let cLs = [(0i64, 3i64, 1i64), (0, 5, 1), (3, 5, 3), (4, 5, 4), (1, 15, 1), (7, 15, 7), (11, 15, 11)]; let mut cLu = cLs.to_vec(); cLu.push((2, 15, 2));
    for two in [false, true] { if two && a.get(3).map(|s| s == "one").unwrap_or(false) { continue; }
        let sfx = if two { "+" } else { "" };
        let ins: Vec<Inst> = match which {
            "I1" => vec![make(&format!("I1s{}", sfx), 676, 3, &b1s, &c1s, true, two, false, Ctl::None, false), make(&format!("I1u{}", sfx), 676, 3, &b1u, &c1u, false, two, false, Ctl::None, false)],
            "I2" => vec![make(&format!("I2s{}", sfx), 1828, 15, &b2s, &c2s, true, two, false, Ctl::None, false), make(&format!("I2u{}", sfx), 1828, 15, &b2u, &c2u, false, two, false, Ctl::None, false)],
            "I2L" => vec![make(&format!("I2sL{}", sfx), 4612, 15, &bLs, &cLs, true, two, false, Ctl::None, false), make(&format!("I2uL{}", sfx), 4612, 15, &bLu, &cLu, false, two, false, Ctl::None, false)],
            _ => vec![],
        };
        for i in &ins { if a.get(4).map(|s| s == "u").unwrap_or(false) && i.sat { continue; } run_inst(i, full, out); }
    }
    if which == "CTL" {
        // C1: no D factor
        for (nm, m, l, b, cl) in [("I1u", 676i64, 3i64, &b1u[..], &c1u[..]), ("I2u", 1828, 15, &b2u[..], &c2u[..])] {
            let i = make(&format!("C1_noD_{}", nm), m, l, b, cl, false, false, true, Ctl::None, false); describe(&i);
            let rb = route_b(&i, i.t_no, false); let ra = route_a(&i, i.t_no, false);
            println!("  C1 {}: alive at T_no: ROUTE B points {} intervals {} ; ROUTE A points {} intervals {}  (prediction: alive)", nm, rb.0, rb.1, ra.points, ra.intervals);
        }
        // C2: M=1830 shares 3 and 5 with L=15 (I2s, 7 scales)
        { let i = make("C2_M1830_I2s", 1830, 15, &b2s, &c2s, true, false, false, Ctl::None, false); describe(&i);
          let sw = anchor_pieces(&i, 8 * i.m * i.l); // points a/(2M)
          let mut cnt2 = 0u64; for p in &sw.pieces { if p.0 .0 == p.1 .0 { // x = num/(den*U0) ; a = 2M x
              let a_num = p.0 .0 * 2 * i.m as i128; let a_den = p.0 .1 * i.u0 as i128; assert!(a_num % a_den == 0); let a = a_num / a_den; if a.rem_euclid(15) == 2 { cnt2 += 1; } } }
          let rb = route_b(&i, i.t_yes, false); let ra = route_a(&i, i.t_yes, false);
          println!("  C2: |A_U|={} ; points with a=2 mod 15: {} -> predicted alive points 15*{} = {} ; ROUTE B alive {} ; ROUTE A alive {} (sat control at M=1830: prediction in the plan was 'loses points or dies'; here the tested prediction is count != |A_U|={})", sw.points, cnt2, cnt2, 15 * cnt2, rb.0, ra.points, sw.points); }
        // C3: swapped rephase shifts, anchor level above 1/M, M=676 B={1,5}
        for (m, l, b) in [(676i64, 3i64, &b1s[..]), (1828, 15, &b2s[..])] { let i = Inst { anchor: build_anchor(m, b, false, l, Ctl::Swap), ..make("C3", m, l, b, &c1s, true, false, false, Ctl::None, false) };
            let sw = anchor_pieces(&i, 8 * m * l + 1); println!("  C3 swap M={}: anchor alive at 1/M+1 unit: points {} intervals {} (prediction: positive-length intervals exist)", m, sw.points, sw.intervals);
            let i9 = Inst { anchor: build_anchor(m, b, false, l, Ctl::Drop9), ..i.clone() }; let sw9 = anchor_pieces(&i9, 8 * m * l + 1); println!("  C3' drop 9b M={}: anchor alive at 1/M+1 unit: points {} intervals {}", m, sw9.points, sw9.intervals); }
        // C4: I2u with class (2,15,7) removed + pad (8 scales)
        { let i = make("C4_I2u_minus_class", 1828, 15, &b2u, &c2s, true, false, false, Ctl::None, true); describe(&i);
          let rb = route_b(&i, i.t_yes, false); let ra = route_a(&i, i.t_yes, false); println!("  C4: alive at 1/M: ROUTE B points {} ; ROUTE A points {} (prediction: alive, = |A_U(B of 8 scales)| = 1824-4*8 = 1792)", rb.0, ra.points); }
    }
}
