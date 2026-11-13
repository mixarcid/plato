//! Benchmark driver: `lj_u <input> <reps>`. The input holds `n`, then σ (n×n), ε (n×n), positions (3n), all as f64.
//! Prints the result's bits in hex, then the time per call in ns on stderr.

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let data = plato_baselines::read_f64s(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let n = data[0] as usize;
    let (sigma, rest) = data[1..].split_at(n * n);
    let (eps, pos) = rest.split_at(n * n);
    let mut u = 0.0;
    let t = std::time::Instant::now();
    for _ in 0..reps {
        u = plato_baselines::lj_u(n, std::hint::black_box(sigma), eps, pos);
    }
    let ns = t.elapsed().as_nanos() as f64 / reps as f64;
    println!("{:016x}", u.to_bits());
    eprintln!("{ns}");
}
