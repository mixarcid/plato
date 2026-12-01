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

/// Lennard-Jones forces, `-∇ lj_u`, into `out` (`x y z` per particle). Each pair `i < j` adds its
/// force to atom `i`, kept in registers over the row, and subtracts it from atom `j`, with the
/// float operations in the order of the rung 3 compilation.
pub fn lj_f(n: usize, sigma: &[f64], eps: &[f64], pos: &[f64], out: &mut [f64]) {
    let (sigma, eps, pos, out) = (&sigma[..n * n], &eps[..n * n], &pos[..3 * n], &mut out[..3 * n]);
    out.fill(0.0);
    for i in 0..n {
        let (xi, yi, zi) = (pos[3 * i], pos[3 * i + 1], pos[3 * i + 2]);
        let (head, tail) = out.split_at_mut(3 * (i + 1));
        let (mut fxi, mut fyi, mut fzi) = (head[3 * i], head[3 * i + 1], head[3 * i + 2]);
        let row = n * i + i + 1..n * i + n;
        let pairs = sigma[row.clone()].iter().zip(&eps[row]).zip(pos[3 * (i + 1)..].chunks_exact(3));
        for (((&s, &e), p), o) in pairs.zip(tail.chunks_exact_mut(3)) {
            let dx = xi - p[0];
            let dy = yi - p[1];
            let dz = zi - p[2];
            let r2 = dx * dx + dy * dy + dz * dz;
            let s2 = s * s / r2;
            let s6 = s2 * s2 * s2;
            let c = 24.0 * e * (2.0 * (s6 * s6) - s6) / r2;
            let (fx, fy, fz) = (c * dx, c * dy, c * dz);
            fxi += fx;
            fyi += fy;
            fzi += fz;
            o[0] -= fx;
            o[1] -= fy;
            o[2] -= fz;
        }
        head[3 * i] = fxi;
        head[3 * i + 1] = fyi;
        head[3 * i + 2] = fzi;
    }
}

/// `steps` symplectic Euler steps of damped motion under the Lennard-Jones forces, in place:
/// `u ← u + dt·(f(x) - u)`, then `x ← x + dt·u`. `force` is scratch space of `3n` values.
pub fn trajectory(n: usize, steps: usize, dt: f64, sigma: &[f64], eps: &[f64], pos: &mut [f64],
                  vel: &mut [f64], force: &mut [f64]) {
    for _ in 0..steps {
        lj_f(n, sigma, eps, pos, force);
        for ((x, u), f) in pos[..3 * n].iter_mut().zip(&mut vel[..3 * n]).zip(&force[..3 * n]) {
            *u = *u + dt * (*f - *u);
            *x = *x + dt * *u;
        }
    }
}

/// Reads a file of little-endian f64 values.
pub fn read_f64s(path: &str) -> Vec<f64> {
    let mut bytes = Vec::new();
    std::fs::File::open(path).expect("open input").read_to_end(&mut bytes).expect("read input");
    bytes.chunks_exact(8).map(|c| f64::from_le_bytes(c.try_into().unwrap())).collect()
}
