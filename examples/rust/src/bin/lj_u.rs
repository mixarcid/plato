//! Benchmark driver: `lj_u <input> <reps> [rust | plato <lib>]`. The input holds `n`, then σ
//! (n×n), ε (n×n), positions (3n), all as f64. Runs the Rust baseline, or Plato's native code for
//! the same function from its JIT-compiled shared library `<lib>`, which takes `n` and one
//! pointer per array. Prints the result's bits in hex, then the time
//! per call in ns on stderr.

use std::ffi::{c_char, c_int, c_void, CString};

extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, sym: *const c_char) -> *mut c_void;
}

type LjUFn = unsafe extern "C" fn(u64, *const f64, *const f64, *const f64) -> f64;

/// Loads `lj_U` from Plato's shared library.
fn load_plato(lib: &str) -> LjUFn {
    let path = CString::new(lib).unwrap();
    let sym = CString::new("lj_U").unwrap();
    unsafe {
        let h = dlopen(path.as_ptr(), 2 /* RTLD_NOW */);
        assert!(!h.is_null(), "cannot load {lib}");
        let f = dlsym(h, sym.as_ptr());
        assert!(!f.is_null(), "no lj_U in {lib}");
        std::mem::transmute::<*mut c_void, LjUFn>(f)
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
    let mut u = 0.0;
    let t = std::time::Instant::now();
    for _ in 0..reps {
        u = match plato {
            None => plato_baselines::lj_u(n, std::hint::black_box(sigma), eps, pos),
            Some(f) => unsafe {
                f(n as u64, std::hint::black_box(sigma.as_ptr()), eps.as_ptr(), pos.as_ptr())
            },
        };
    }
    let ns = t.elapsed().as_nanos() as f64 / reps as f64;
    println!("{:016x}", u.to_bits());
    eprintln!("{ns}");
}
