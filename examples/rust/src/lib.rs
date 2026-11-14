//! Hand-optimized Rust baselines for the Plato ladder targets, and the shared input/output format of the benchmarks.

use std::io::Read;

/// Lennard-Jones energy of one pair: `4 ε ((σ/r)^12 - (σ/r)^6)`, computed as in the rung 1 compilation.
#[inline(always)]
pub fn lj_pair_u(sigma: f64, eps: f64, x1: f64, y1: f64, z1: f64, x2: f64, y2: f64, z2: f64) -> f64 {
    let dx = x1 - x2;
    let dy = y1 - y2;
    let dz = z1 - z2;
    let r2 = dx * dx + dy * dy + dz * dz;
    let s2 = sigma * sigma / r2;
    let s6 = s2 * s2 * s2;
    4.0 * eps * (s6 * s6 - s6)
}

/// Total Lennard-Jones energy over all pairs `i < j`; `sigma` and `eps` are `n × n` row-major, `pos` is `x y z` per particle.
pub fn lj_u(n: usize, sigma: &[f64], eps: &[f64], pos: &[f64]) -> f64 {
    let (sigma, eps, pos) = (&sigma[..n * n], &eps[..n * n], &pos[..3 * n]);
    let mut u = 0.0;
    for i in 0..n {
        let (xi, yi, zi) = (pos[3 * i], pos[3 * i + 1], pos[3 * i + 2]);
        // Slices of row `i` and of the atoms after `i`, so the inner loop has no bounds checks.
        let row = n * i + i + 1..n * i + n;
        let pairs = sigma[row.clone()].iter().zip(&eps[row]).zip(pos[3 * (i + 1)..].chunks_exact(3));
        for ((&s, &e), p) in pairs {
            let dx = xi - p[0];
            let dy = yi - p[1];
            let dz = zi - p[2];
            let r2 = dx * dx + dy * dy + dz * dz;
            let s2 = s * s / r2;
            let s6 = s2 * s2 * s2;
            u += 4.0 * e * (s6 * s6 - s6);
        }
    }
    u
}

/// Reads a file of little-endian f64 values.
pub fn read_f64s(path: &str) -> Vec<f64> {
    let mut bytes = Vec::new();
    std::fs::File::open(path).expect("open input").read_to_end(&mut bytes).expect("read input");
    bytes.chunks_exact(8).map(|c| f64::from_le_bytes(c.try_into().unwrap())).collect()
}
