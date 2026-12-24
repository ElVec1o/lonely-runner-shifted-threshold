// check N3-1: two-scale lift and shift-line values on BCS (1..5), s=(0,46,38,47,72)/94. Exact integers.
mod common; use common::*;
type F = (i128, i128);
fn fr(n: u64, d: u64) -> F { let g = gcd(n, d).max(1); ((n / g) as i128, (d / g) as i128) }
fn flt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn fle(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn fsub(a: F, b: F) -> F { let n = a.0 * b.1 - b.0 * a.1; let d = a.1 * b.1; let g = gcd_i(n, d).max(1); (n / g, d / g) }
fn dec(a: F) -> f64 { a.0 as f64 / a.1 as f64 }
/// max over (t,y) in torus of min_i ||a_i t + b_i y|| by exact vertex enumeration; returns (value, list of distinct maximiser (t,y) as fractions)
fn line_max(rs: &[(i128, i128)]) -> (F, Vec<(F, F)>) {
    let n = rs.len(); let mut best: F = (0, 1); let mut arg: Vec<(F, F)> = vec![];
    for i in 0..n { for j in i + 1..n { for l in j + 1..n {
        let idx = [i, j, l];
        for sg in 0..8u32 { let e: [i128; 3] = [if sg & 1 == 0 { 1 } else { -1 }, if sg & 2 == 0 { 1 } else { -1 }, if sg & 4 == 0 { 1 } else { -1 }];
            // matrix rows [a b -e]
            let m: [[i128; 3]; 3] = [[rs[i].0, rs[i].1, -e[0]], [rs[j].0, rs[j].1, -e[1]], [rs[l].0, rs[l].1, -e[2]]];
            let det3 = |m: &[[i128; 3]; 3]| -> i128 { m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]) };
            let dl = det3(&m); if dl == 0 { continue; }
            let rng: Vec<(i128, i128)> = idx.iter().map(|&q| (-1, rs[q].0 + rs[q].1 + 1)).collect();
            for n0 in rng[0].0..=rng[0].1 { for n1 in rng[1].0..=rng[1].1 { for n2 in rng[2].0..=rng[2].1 {
                let nv = [n0, n1, n2];
                let mut mt = m; let mut my = m; let mut mp = m; for r in 0..3 { mt[r][0] = nv[r]; my[r][1] = nv[r]; mp[r][2] = nv[r]; }
                let (mut dt, mut dy, mut dp, mut dd) = (det3(&mt), det3(&my), det3(&mp), dl); if dd < 0 { dt = -dt; dy = -dy; dp = -dp; dd = -dd; }
                if dp <= 0 || 2 * dp > dd { continue; }
                if !flt(best, (dp, dd)) && !( (dp * best.1 == best.0 * dd) ) { continue; }
                let mut ok = true;
                for q in 0..n { let num = rs[q].0 * dt + rs[q].1 * dy; let r = num.rem_euclid(dd); let ds = r.min(dd - r); if ds < dp { ok = false; break; } }
                if !ok { continue; }
                let val = { let g = gcd_i(dp, dd); (dp / g, dd / g) };
                let pt = ({ let g = gcd_i(dt.rem_euclid(dd), dd).max(1); (dt.rem_euclid(dd) / g, dd / g) }, { let g = gcd_i(dy.rem_euclid(dd), dd).max(1); (dy.rem_euclid(dd) / g, dd / g) });
                if flt(best, val) { best = val; arg.clear(); }
                if best.0 * val.1 == val.0 * best.1 && !arg.contains(&pt) && arg.len() < 40 { arg.push(pt); }
            } } }
        }
    } } }
    (best, arg)
}
fn main() {
    let t0 = std::time::Instant::now();
    let v: Vec<u64> = vec![1, 2, 3, 4, 5]; let k: Vec<u64> = vec![0, 46, 38, 47, 72]; let d = 94u64;
    let (n1, d1) = ml_core(&v, &k, d); println!("P1 control: ML(V; s=k/94) = {}/{} = {:.9} (expected 15/94 = {:.9}) -> {}", n1, d1, n1 as f64 / d1 as f64, 15.0 / 94.0, if n1 * 94 == 15 * d1 { "PASS" } else { "FAIL (stop: mis-transcribed)" });
    let (n0, d0) = ml_core(&v, &[0; 5], 1); println!("   ML(V; 0) = {}/{} (clock, expected 1/6)", n0, d0);
    // Lambda_line, Lambda'_line
    let rs: Vec<(i128, i128)> = (0..5).map(|i| (v[i] as i128, k[i] as i128)).collect();
    let (lam, arg) = line_max(&rs); println!("Lambda_line = max_y ML(V; y k) = {}/{} = {:.9}  [{:.1}s]", lam.0, lam.1, dec(lam), t0.elapsed().as_secs_f64());
    for (t, y) in arg.iter().take(12) { println!("   maximiser (t,y) = ({}/{}, {}/{}) ", t.0, t.1, y.0, y.1); }
    // evaluate ML(V; y k) at the first maximiser y exactly (independent routine)
    if let Some((_, y)) = arg.first() { let q = y.1 as u64; let a: Vec<u64> = k.iter().map(|&kk| (kk * y.0 as u64) % q).collect(); let (nn, dd) = ml_core(&v, &a, q); println!("   check: ML(V; y k) at y={}/{} by ml_core = {}/{} (must equal Lambda_line)", y.0, y.1, nn, dd); }
    let y_bcs_in = arg.iter().any(|(_, y)| *y == (1, 94) || *y == (93, 94)); let y0_in = arg.iter().any(|(_, y)| y.0 == 0);
    println!("   P6: maximiser y includes 1/94 (BCS point): {} ; includes y=0: {} ; number of distinct maximiser points listed: {}", y_bcs_in, y0_in, arg.len());
    let mut rs2 = rs.clone(); rs2.push((0, 1));
    let (lam2, arg2) = line_max(&rs2); println!("Lambda'_line = max_(y,t) min(||y||, min_i ||v_i t + k_i y||) = {}/{} = {:.9}  [{:.1}s]", lam2.0, lam2.1, dec(lam2), t0.elapsed().as_secs_f64());
    for (t, y) in arg2.iter().take(6) { println!("   maximiser (t,y) = ({}/{}, {}/{})", t.0, t.1, y.0, y.1); }
    // table
    println!("\n  X | ML(W_X) | ML(W'_X) | P2 15/94-36/X | P3 Lam-36/X <= ML <= Lam | P3' (weaker, 72/X) | P4 1/5-72/X | P5 1/6-72/X,1/7 (W') | upper ML(W')<=Lam'");
    let mut all_ok = true;
    for xm in [10u64, 100, 1000, 10000] { let x = 94 * xm;
        let w: Vec<u64> = (0..5).map(|i| k[i] + x * v[i]).collect(); let (a, b) = ml_core(&w, &[0; 5], 1); let mlw = fr(a, b);
        let mut w2 = vec![1u64]; w2.extend(w.iter()); let (a2, b2) = ml_core(&w2, &[0; 6], 1); let mlw2 = fr(a2, b2);
        let xx = x as i128;
        let p2 = !flt(mlw, fsub((15, 94), (36, xx)));
        let p3u = fle(mlw, lam); let p3l = !flt(mlw, fsub(lam, (36, xx))); let p3l72 = !flt(mlw, fsub(lam, (72, xx)));
        let p4 = !flt(mlw, fsub((1, 5), (72, xx)));
        let p5a = !flt(mlw2, fsub((1, 6), (72, xx))); let p5b = !flt(mlw2, (1, 7)); let p5u = fle(mlw2, lam2);
        let lower_ok = !flt(mlw2, fsub(lam2, (72, xx)));
        println!("{:>7} | {}/{}={:.9} | {}/{}={:.9} | {} | up {} low36 {} low72 {} | {} | {} | {} {} | up {} low {}", x, mlw.0, mlw.1, dec(mlw), mlw2.0, mlw2.1, dec(mlw2), if p2 { "pass" } else { "FAIL" }, if p3u { "pass" } else { "FAIL" }, if p3l { "pass" } else { "FAIL" }, if p3l72 { "pass" } else { "FAIL" }, "-", if p4 { "pass" } else { "FAIL" }, if p5a { "pass" } else { "FAIL" }, if p5b { "pass" } else { "FAIL" }, if p5u { "pass" } else { "FAIL" }, if lower_ok { "pass" } else { "FAIL" });
        all_ok &= p2 && p3u && p3l && p3l72 && p4 && p5a && p5b && p5u && lower_ok;
        println!("        speeds W_X = {:?}", w);
    }
    println!("P4 direct: Lambda_line >= 1/5 : {}   P5 direct: Lambda'_line >= 1/6 : {}", fle((1, 5), lam), fle((1, 6), lam2));
    println!("ALL PREDICTIONS P2-P5 (all X): {}", if all_ok { "PASS" } else { "SOME FAIL" });
    // extra: half-phase example from RESEARCH_LOG: V=(1,2,3,4,6,9), s=(0,1/2,1/2,1/2,1/2,0); k=(0,1,1,1,1,0), D=2
    let v2: Vec<u64> = vec![1, 2, 3, 4, 6, 9]; let k2: Vec<u64> = vec![0, 1, 1, 1, 1, 0];
    let (p, q) = ml_core(&v2, &k2, 2); let (p0, q0) = ml_core(&v2, &[0; 6], 1);
    let rs3: Vec<(i128, i128)> = (0..6).map(|i| (v2[i] as i128, k2[i] as i128)).collect(); let (lam3, _) = line_max(&rs3);
    println!("EXTRA half-phase: ML(V;s)={}/{} (reported 3/22), ML(V;0)={}/{} (reported 1/5), Lambda_line={}/{} = {:.6} (Prop 2(a) predicts >= 1/6 = {:.6})", p, q, p0, q0, lam3.0, lam3.1, dec(lam3), 1.0 / 6.0);
    println!("total {:.1}s", t0.elapsed().as_secs_f64());
}
