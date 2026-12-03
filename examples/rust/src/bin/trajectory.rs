//! Benchmark driver: `trajectory <input> <reps> [rust | plato <lib>]`. The input holds `n`, the
//! number of steps and `dt`, then σ (n×n), ε (n×n), positions (3n) and velocities (3n), all as
//! f64. Runs the Rust baseline, or Plato's native code for the same function from its JIT-compiled
//! shared library `<lib>`. Plato's function takes `dt`, `n` and the number of steps, one pointer
//! per input array, the positions and velocities, which it updates in place, and a force buffer of
//! zeros; it returns whether the atoms stayed distinct. Each repetition starts from the input's
//! positions and velocities. Prints the bits, in hex, of the flag (as 0 or 1), then of each final
//! position and velocity, then the time per call in ns on stderr.

use std::ffi::{c_char, c_int, c_void, CString};

extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, sym: *const c_char) -> *mut c_void;
}

type TrajFn =
    unsafe extern "C" fn(f64, u64, u64, *const f64, *const f64, *mut f64, *mut f64, *mut f64) -> u8;

/// Loads `newton_forward` from Plato's shared library.
fn load_plato(lib: &str) -> TrajFn {
    let path = CString::new(lib).unwrap();
    let sym = CString::new("newton_forward").unwrap();
    unsafe {
        let h = dlopen(path.as_ptr(), 2 /* RTLD_NOW */);
        assert!(!h.is_null(), "cannot load {lib}");
        let f = dlsym(h, sym.as_ptr());
        assert!(!f.is_null(), "no newton_forward in {lib}");
        std::mem::transmute::<*mut c_void, TrajFn>(f)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let data = plato_baselines::read_f64s(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let (n, steps, dt) = (data[0] as usize, data[1] as usize, data[2]);
    let (sigma, rest) = data[3..].split_at(n * n);
    let (eps, rest) = rest.split_at(n * n);
    let (pos0, vel0) = rest.split_at(3 * n);
    let plato = match args.get(3).map(String::as_str) {
        None | Some("rust") => None,
        Some("plato") => Some(load_plato(&args[4])),
        Some(other) => panic!("unknown implementation {other}"),
    };
    let (mut pos, mut vel, mut force) = (pos0.to_vec(), vel0[..3 * n].to_vec(), vec![0.0; 3 * n]);
    let mut ok = 1u8;
    let t = std::time::Instant::now();
    for _ in 0..reps {
        pos.copy_from_slice(pos0);
        vel.copy_from_slice(&vel0[..3 * n]);
        match plato {
            None => plato_baselines::trajectory(n, steps, dt, std::hint::black_box(sigma), eps, &mut pos,
                                                &mut vel, &mut force),
            Some(f) => unsafe {
                force.fill(0.0);
                ok = f(dt, n as u64, steps as u64, std::hint::black_box(sigma.as_ptr()), eps.as_ptr(),
                       pos.as_mut_ptr(), vel.as_mut_ptr(), force.as_mut_ptr()) & 1;
            },
        }
        std::hint::black_box(&mut pos);
    }
    let ns = t.elapsed().as_nanos() as f64 / reps as f64;
    println!("{:016x}", ok);
    for x in pos.iter().chain(&vel) {
        println!("{:016x}", x.to_bits());
    }
    eprintln!("{ns}");
}
