// Reference recomputation: exact recomputation of ML for the n=8 shifted example. All integer arithmetic (i128).
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn lcm(a: i128, b: i128) -> i128 { a / gcd(a, b) * b }
fn main() {
    let v: [i128; 8] = [2, 4, 6, 8, 10, 12, 14, 20];
    let p: [i128; 8] = [8, 7, 14, 0, 4, 14, 13, 14]; // shift = p/20
    let n = 8usize;
    // part 1: candidate times t=(20k-p_i-p_j)/(20(v_i+v_j)), i<=j, k in 0..v_i+v_j-1
    let mut best: (i128, i128) = (0, 1); // value as fraction a/b
    let mut maxers: Vec<(i128, i128)> = Vec::new(); // t mod 1 reduced
    let mut ncand = 0u64;
    for i in 0..n { for j in i..n {
        let w = v[i] + v[j];
        for k in 0..w {
            ncand += 1;
            let tn = 20 * k - p[i] - p[j]; let td = 20 * w; // t = tn/td
            // f(t) = min_l || v_l*tn/td + p_l/20 || ; common den = td (td multiple of 20)
            let mut fmin: (i128, i128) = (1, 2); // start 1/2 (max possible), compare fractions
            for l in 0..n {
                let num = v[l] * tn + p[l] * (td / 20);
                let mut r = num % td; if r < 0 { r += td; }
                let d = r.min(td - r); // distance numerator over td
                // compare d/td < fmin
                if d * fmin.1 < fmin.0 * td { fmin = (d, td); }
            }
            if fmin.0 * best.1 > best.0 * fmin.1 { best = fmin; maxers.clear(); }
            if fmin.0 * best.1 == best.0 * fmin.1 {
                let mut tt = tn % td; if tt < 0 { tt += td; }
                let g = gcd(tt, td); let t = (tt / g, td / g);
                if !maxers.contains(&t) { maxers.push(t); }
            }
        }
    }}
    let g = gcd(best.0, best.1);
    println!("candidates evaluated: {}", ncand);
    println!("max over candidates f = {}/{}", best.0 / g, best.1 / g);
    maxers.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
    println!("distinct maximisers mod 1: {}", maxers.len());
    println!("{:?}", maxers);
    // part 2: independent upper-bound proof. delta=1/10: closed forbidden arcs {t: ||v t + p/20|| <= 1/10}
    // t in [(20m - p - 2)/(20 v), (20m - p + 2)/(20 v)] ; common denominator 20*L, L=lcm(v)
    let mut l = 1i128; for &x in v.iter() { l = lcm(l, x); }
    let den = 20 * l; // period 1 = den units
    let mut arcs: Vec<(i128, i128)> = Vec::new();
    for idx in 0..n { for m in 0..v[idx] {
        let sc = l / v[idx];
        let lo = (20 * m - p[idx] - 2) * sc; let hi = (20 * m - p[idx] + 2) * sc;
        // reduce mod den into [0,den]
        let mut a = lo % den; if a < 0 { a += den; }
        let b = a + (hi - lo);
        if b <= den { arcs.push((a, b)); } else { arcs.push((a, den)); arcs.push((0, b - den)); }
    }}
    arcs.sort();
    let mut reach = 0i128; let mut gap = false;
    for &(a, b) in arcs.iter() { if a > reach { gap = true; println!("GAP at {}..{} (units 1/{})", reach, a, den); break; } if b > reach { reach = b; } }
    if reach < den { gap = true; println!("GAP at end {}..{}", reach, den); }
    println!("closed arcs of radius 1/10 cover the circle: {} (arcs={}, den={})", !gap, arcs.len(), den);
    // the open arcs of radius 1/10 (strict) : points not strictly inside any open arc are exactly where f>=1/10 ; count via candidate set above
    let ratio = (best.1 / g) as f64 / (best.0 / g) as f64;
    println!("1/ML = {}  excess 1/ML - 1 - n = {}", ratio, ratio - 1.0 - n as f64);
}
