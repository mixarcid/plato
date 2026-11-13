//! Benchmark driver: `lj_pair_u <input> <reps> [rust|plato]`. The input holds records of 8 f64
//! (σ ε x1 y1 z1 x2 y2 z2). Runs the Rust baseline, or Plato's native code for the same function,
//! with the same loop. Prints each result's bits in hex, then the time per call in ns on stderr.

#[cfg(plato_native)]
extern "C" {
    #[link_name = "lj_pair_U"]
    fn plato_lj_pair_u(sigma: f64, eps: f64, x1: f64, y1: f64, z1: f64, x2: f64, y2: f64, z2: f64) -> f64;
}

/// The Rust baseline as a function that is not inlined, as Plato's is an external call.
#[inline(never)]
fn baseline(sigma: f64, eps: f64, x1: f64, y1: f64, z1: f64, x2: f64, y2: f64, z2: f64) -> f64 {
    plato_baselines::lj_pair_u(sigma, eps, x1, y1, z1, x2, y2, z2)
}

/// One call of the Rust baseline.
fn rust(r: &[f64]) -> f64 {
    baseline(r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7])
}

/// One call of Plato's native code.
#[cfg(plato_native)]
fn plato(r: &[f64]) -> f64 {
    unsafe { plato_lj_pair_u(r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7]) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let data = plato_baselines::read_f64s(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let f: fn(&[f64]) -> f64 = match args.get(3).map(String::as_str) {
        None | Some("rust") => rust,
        #[cfg(plato_native)]
        Some("plato") => plato,
        Some(other) => panic!("unknown or unlinked implementation {other}"),
    };
    let recs: Vec<&[f64]> = data.chunks_exact(8).collect();
    let mut out = vec![0.0; recs.len()];
    let t = std::time::Instant::now();
    for _ in 0..reps {
        for (o, r) in out.iter_mut().zip(&recs) {
            *o = std::hint::black_box(f(std::hint::black_box(r)));
        }
    }
    let ns = t.elapsed().as_nanos() as f64 / (reps * recs.len()) as f64;
    for o in &out { println!("{:016x}", o.to_bits()); }
    eprintln!("{ns}");
}
