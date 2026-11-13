//! Benchmark driver: `lj_pair_u <input> <reps>`. The input holds records of 8 f64 (σ ε x1 y1 z1 x2 y2 z2).
//! Prints each result's bits in hex, then the time per call in ns on stderr.

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let data = plato_baselines::read_f64s(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let recs: Vec<&[f64]> = data.chunks_exact(8).collect();
    let mut out = vec![0.0; recs.len()];
    let t = std::time::Instant::now();
    for _ in 0..reps {
        for (o, r) in out.iter_mut().zip(&recs) {
            *o = std::hint::black_box(plato_baselines::lj_pair_u(r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7]));
        }
    }
    let ns = t.elapsed().as_nanos() as f64 / (reps * recs.len()) as f64;
    for o in &out { println!("{:016x}", o.to_bits()); }
    eprintln!("{ns}");
}
