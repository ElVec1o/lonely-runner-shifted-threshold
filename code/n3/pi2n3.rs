// n3: exact pi_2(U) = largest local-maximum value of f_U below 1/M for Poliakova's anchor (B={1}); compare with the bound 1/M - 1/(16M^3) used in HU.
mod common; use common::*;
fn main() {
    for &m in &[101u64, 131, 211, 487] {
        let t0 = std::time::Instant::now();
        let (runs, _) = build(m, &[1], Var::Main); let n = runs.len(); let d = 4 * m;
        let v: Vec<u64> = runs.iter().map(|r| r.0).collect(); let a: Vec<u64> = runs.iter().map(|r| r.1).collect();
        // best value below 1/M as fraction (bn/bd); local max values
        let (mut bn, mut bd): (u128, u128) = (0, 1); let mut at = (0usize, 0usize, 0u64); let mut n_at_top = 0u64;
        for i in 0..n { for j in i..n {
            let w = v[i] + v[j]; let l = d * w; let base = (a[i] + a[j]) % l;
            for k in 0..w { let r = (k * d + l - base) % l;
                let xi = (r * v[i] + a[i] * w) % l; let di = xi.min(l - xi); if di == 0 { continue; }
                // need value below 1/M and above current best to matter; top values (=1/M) counted
                let is_top = (di as u128) * (m as u128) == l as u128;
                if !is_top && (di as u128) * bd <= bn * (l as u128) { continue; }
                let mut ok = true;
                for q in 0..n { let x = (r * v[q] + a[q] * w) % l; let dd = x.min(l - x); if dd < di { ok = false; break; } }
                if !ok { continue; }
                if is_top { n_at_top += 1; continue; }
                if (di as u128) * bd > bn * (l as u128) { bn = di as u128; bd = l as u128; at = (i, j, k); }
            } } }
        let g = { let (mut x, mut y) = (bn, bd); while y != 0 { let t = x % y; x = y; y = t; } x.max(1) };
        let (pn, pd) = (bn / g, bd / g);
        let gap = 1.0 / m as f64 - pn as f64 / pd as f64; let bound = 1.0 / (16.0 * (m as f64).powi(3)); let bound2 = 1.0 / (16.0 * (m as f64) * (m as f64 - 1.0));
        println!("M={} |U|={} pi_2 = {}/{} = {:.9e}; 1/M - pi_2 = {:.4e}; HU bound 1/(16M^3) = {:.4e} -> {} ; sharper 1/(16M(M-1)) = {:.4e} -> {} ; (top-value candidates seen {}; pair speeds {}+{}) [{:.1}s]",
            m, n, pn, pd, pn as f64 / pd as f64, gap, bound, if gap >= bound { "bound holds" } else { "BOUND VIOLATED" }, bound2, if gap >= bound2 { "holds" } else { "violated" }, n_at_top, v[at.0], v[at.1], t0.elapsed().as_secs_f64());
    }
}
