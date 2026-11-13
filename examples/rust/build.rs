//! Links Plato's native code (`libplatoNative.a`, built by `lake build`) when it exists, so the
//! drivers can time Plato's functions with the same loop as the baselines (`--cfg plato_native`).

use std::path::Path;

fn main() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.lake/build/lib");
    let lib = dir.join("libplatoNative.a");
    println!("cargo::rustc-check-cfg=cfg(plato_native)");
    println!("cargo::rerun-if-changed={}", lib.display());
    if lib.exists() {
        println!("cargo::rustc-link-search=native={}", dir.display());
        println!("cargo::rustc-link-lib=static=platoNative");
        println!("cargo::rustc-cfg=plato_native");
    }
}
