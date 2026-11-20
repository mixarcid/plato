//! Benchmark driver: `lj_f <input> <reps> [rust | plato <lib>]`. The input holds `n`, then σ
//! (n×n), ε (n×n), positions (3n), all as f64. Runs the Rust baseline, or Plato's native code for
//! the same function from its JIT-compiled shared library `<lib>`, which takes `n`, one pointer
//! per input array and the output, which it accumulates into, so the driver zeroes it first, as
//! Plato's wrapper does. Prints the bits of each output value in hex, then the time per call in
//! ns on stderr.

use std::ffi::{c_char, c_int, c_void, CString};

extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, sym: *const c_char) -> *mut c_void;
}

type LjFFn = unsafe extern "C" fn(u64, *const f64, *const f64, *const f64, *mut f64);

/// Loads `lj_F` from Plato's shared library.
fn load_plato(lib: &str) -> LjFFn {
    let path = CString::new(lib).unwrap();
    let sym = CString::new("lj_F").unwrap();
    unsafe {
        let h = dlopen(path.as_ptr(), 2 /* RTLD_NOW */);
        assert!(!h.is_null(), "cannot load {lib}");
        let f = dlsym(h, sym.as_ptr());
        assert!(!f.is_null(), "no lj_F in {lib}");
        std::mem::transmute::<*mut c_void, LjFFn>(f)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let data = plato_baselines::read_f64s(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let n = data[0] as usize;
    let (sigma, rest) = data[1..].split_at(n * n);
    let (eps, pos) = rest.split_at(n * n);
    let plato = match args.get(3).map(String::as_str) {
        None | Some("rust") => None,
        Some("plato") => Some(load_plato(&args[4])),
        Some(other) => panic!("unknown implementation {other}"),
    };
    let mut out = vec![0.0; 3 * n];
    let t = std::time::Instant::now();
    for _ in 0..reps {
        match plato {
            None => plato_baselines::lj_f(n, std::hint::black_box(sigma), eps, pos, &mut out),
            Some(f) => unsafe {
                out.fill(0.0);
                f(n as u64, std::hint::black_box(sigma.as_ptr()), eps.as_ptr(), pos.as_ptr(), out.as_mut_ptr())
            },
        }
        std::hint::black_box(&mut out);
    }
    let ns = t.elapsed().as_nanos() as f64 / reps as f64;
    for x in &out {
        println!("{:016x}", x.to_bits());
    }
    eprintln!("{ns}");
}
