// CHECK_3 Part A (folder n1): survivor certificate of Poliakova's FULL family for 97 <= M <= MAXM.
// Kill sets by solving 2 v a = e - sh (mod 4M), |e|<=3 (generic, does NOT use the Lemma K* case analysis), each solution verified by direct evaluation;
// for M <= DIRECT_MAX also the full grid is evaluated directly and the two routes are compared.
mod common; use common::*;
fn egcd(a: i64, b: i64) -> (i64, i64, i64) { if b == 0 { (a, 1, 0) } else { let (g, x, y) = egcd(b, a % b); (g, y, x - (a / b) * y) } }
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let maxm: usize = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(200000);
    let direct_max: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(3000);
    let mut spf = vec![0u32; maxm + 1];
    for i in 2..=maxm { if spf[i] == 0 { let mut j = i; while j <= maxm { if spf[j] == 0 { spf[j] = i as u32; } j += i; } } }
    let t0 = std::time::Instant::now();
    let mut stamp = vec![0u32; 2 * maxm + 2];
    let (mut n_nosurv, mut n_mism, mut n_k0, mut n_crude_fail, mut n_direct_mism, mut n_overlap_apps) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut min_ratio = 2.0f64; let mut argmin = 0usize; let mut tot_apps = 0u64; let mut tot_kills_per_class = [0u64; 6]; let mut first_mism: Vec<String> = vec![];
    let mut min_gap_ratio_crude = 1e9f64; let mut argmin_crude = 0usize;
    for m in 97..=maxm {
        let mu = m as u64;
        let mut ps: Vec<u64> = vec![]; { let mut x = m; while x > 1 { let p = spf[x] as usize; ps.push(p as u64); while x % p == 0 { x /= p; } } }
        let ph = phi(mu) as i64; let grid = 2 * ph;
        let rule = rule_main(mu, Var::Main);
        let b_all: Vec<u64> = (1..).take_while(|&b| 192 * b <= 2 * (mu - 1)).filter(|&b| gcd(b, 6) == 1).collect();
        let stp = m as u32;
        let mut union = 0i64; let mut ncop = 0usize; let tab = table(mu) as usize;
        for &b in &b_all {
            let cop = gcd(b, mu) == 1; if cop { ncop += 1; }
            let mut raw = 0usize; let mut app: Vec<u64> = vec![];
            for &(x, sh) in rule.reph.iter().chain(rule.add.iter()) {
                let v = x * b; let a2 = 2 * v as i64; let fm = 4 * mu as i64;
                let (g, xx, _) = egcd(a2, fm); let mprime = fm / g; let inv = ((xx % mprime) + mprime) % mprime; // inverse of a2/g mod fm/g
                let mut cnt_runner = 0usize; let mut sols: Vec<u64> = vec![];
                for e in -3i64..=3 {
                    let c = (e - sh as i64).rem_euclid(fm); if c % g != 0 { continue; }
                    let a0 = (((c / g) % mprime) * inv) % mprime;
                    let k = g / 2; // solutions mod 2M: a0 + j*mprime, j < g/2
                    for j in 0..k { let a = (a0 + j * mprime) % (2 * mu as i64); let au = a as u64;
                        let r = (2 * v * au + sh) % (4 * mu); if r.min(4 * mu - r) >= 4 { panic!("solution fails direct evaluation M={} b={} v={} e={} a={}", m, b, v, e, a); }
                        if ps.iter().all(|&p| au % p != 0) { sols.push(au); } }
                }
                sols.sort(); sols.dedup(); cnt_runner += sols.len(); raw += cnt_runner; app.extend(sols);
            }
            let raw_total = raw;
            app.sort(); let un = { let mut a2 = app.clone(); a2.dedup(); a2.len() };
            if un != raw_total { n_overlap_apps += 1; }
            tot_apps += 1;
            let want = if cop { tab } else { 0 };
            if raw_total != want { if cop { n_mism += 1; } else { n_k0 += 1; } if first_mism.len() < 8 { first_mism.push(format!("M={} b={} raw={} table={} cop={}", m, b, raw_total, want, cop)); } }
            let ci = if mu % 2 == 1 { if mu % 9 == 0 { 2 } else if mu % 3 == 0 { 1 } else { 0 } } else if mu % 3 == 0 { 5 } else if mu % 4 == 0 { 4 } else { 3 };
            if cop { tot_kills_per_class[ci] = raw_total as u64; }
            for &a in &app { let ix = a as usize; if stamp[ix] != stp { stamp[ix] = stp; union += 1; } }
        }
        let surv = grid - union; let ratio = surv as f64 / grid as f64;
        if surv <= 0 { n_nosurv += 1; if first_mism.len() < 8 { first_mism.push(format!("NO SURVIVOR at M={}", m)); } }
        if ratio < min_ratio { min_ratio = ratio; argmin = m; }
        if 20 * ncop as i64 >= grid { n_crude_fail += 1; }
        let cr = (grid as f64) / (20.0 * ncop.max(1) as f64); if cr < min_gap_ratio_crude { min_gap_ratio_crude = cr; argmin_crude = m; }
        if m <= direct_max {
            let (runs, apps) = build(mu, &b_all, &rule); let _ = runs;
            let mut dk: std::collections::BTreeSet<u64> = Default::default();
            for ap in &apps { for &(v, sh) in ap { for a in 0..2 * mu { if gcd(a, mu) != 1 { continue; } let r = (2 * v * a + sh) % (4 * mu); if r.min(4 * mu - r) < 4 { dk.insert(a); } } } }
            if dk.len() as i64 != union { n_direct_mism += 1; if first_mism.len() < 8 { first_mism.push(format!("DIRECT-vs-congruence union mismatch M={} direct={} cong={}", m, dk.len(), union)); } }
        }
        if m % 20000 == 0 { println!("progress M={} elapsed {:.1}s ; no-survivor {} ; table mismatches {} ; K0 nonzero {} ; min surv ratio {:.4} at {}", m, t0.elapsed().as_secs_f64(), n_nosurv, n_mism, n_k0, min_ratio, argmin); }
    }
    println!("== check N1-3A: 97 <= M <= {} (direct full-grid cross-check for M <= {}) ==", maxm, direct_max);
    println!("(1) M with |G| - |kill set| <= 0: {}", n_nosurv);
    println!("(2) (M,b) with raw kill count != table (gcd(b,M)=1): {} ; nonzero with gcd(b,M)>1 (K0 violations): {} ; applications whose runners overlap (raw != union): {} of {}", n_mism, n_k0, n_overlap_apps, tot_apps);
    println!("(3) min over M of (|G|-kills)/|G| = {:.6} at M = {}", min_ratio, argmin);
    println!("(4) crude check 20*#{{b: gcd(b,M)=1}} < 2 phi(M) fails for {} values of M ; tightest 2phi/(20 cnt) = {:.4} at M = {}", n_crude_fail, min_gap_ratio_crude, argmin_crude);
    println!("(5) direct full-grid kill-set union != congruence-route union: {} values of M (M <= {})", n_direct_mism, direct_max);
    for s in &first_mism { println!("   {}", s); }
    println!("time {:.1}s", t0.elapsed().as_secs_f64());
}
