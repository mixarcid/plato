"""Benchmark suite: runs each ladder target in Rust and in Plato on the same inputs, checks the
results agree bit for bit, writes bench/results/<run>.json and rewrites the README table."""

import json, os, random, re, struct, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INPUTS = os.path.join(ROOT, "bench", "inputs")
RUST = os.path.join(ROOT, "examples", "rust", "target", "release")
PLATO = os.path.join(ROOT, ".lake", "build", "bin")

def write_f64s(path, xs):
    with open(path, "wb") as f:
        f.write(struct.pack("<%dd" % len(xs), *xs))

def gen_pair(path, n=4096, seed=1):
    """Records of (σ, ε, x1, y1, z1, x2, y2, z2) with pair distances around σ."""
    r = random.Random(seed)
    xs = []
    for _ in range(n):
        p1 = [r.uniform(0, 10) for _ in range(3)]
        p2 = [c + r.uniform(-1.5, 1.5) for c in p1]
        xs += [r.uniform(0.9, 1.1), r.uniform(0.5, 1.5)] + p1 + p2
    write_f64s(path, xs)

def gen_lj_u(path, n=2000, seed=2):
    """n, σ (n×n), ε (n×n), positions (3n) on a jittered lattice."""
    r = random.Random(seed)
    side = int(round(n ** (1 / 3))) + 1
    pos = []
    for i in range(n):
        a, b, c = i % side, (i // side) % side, i // (side * side)
        pos += [1.1 * a + r.uniform(-0.05, 0.05), 1.1 * b + r.uniform(-0.05, 0.05), 1.1 * c + r.uniform(-0.05, 0.05)]
    sig = [r.uniform(0.95, 1.05) for _ in range(n * n)]
    eps = [r.uniform(0.5, 1.5) for _ in range(n * n)]
    write_f64s(path, [float(n)] + sig + eps + pos)

def gen_traj(path, n=500, steps=50, dt=0.001, seed=3):
    """n, steps, dt, σ (n×n), ε (n×n), positions (3n) on a jittered lattice, small velocities."""
    r = random.Random(seed)
    side = int(round(n ** (1 / 3))) + 1
    pos = []
    for i in range(n):
        a, b, c = i % side, (i // side) % side, i // (side * side)
        pos += [1.1 * a + r.uniform(-0.05, 0.05), 1.1 * b + r.uniform(-0.05, 0.05), 1.1 * c + r.uniform(-0.05, 0.05)]
    sig = [r.uniform(0.95, 1.05) for _ in range(n * n)]
    eps = [r.uniform(0.5, 1.5) for _ in range(n * n)]
    vel = [r.uniform(-0.1, 0.1) for _ in range(3 * n)]
    write_f64s(path, [float(n), float(steps), dt] + sig + eps + pos + vel)

# Each target: README label, input generator, Rust driver, Plato result driver, repetitions, and the
# compiled Lean definition with its module, whose trust report gives the approximations.
# The Plato result driver computes the results through the compiled Lean function and prints the
# path of its JIT-compiled library; the Rust driver times both implementations with one loop
# (`rust`, or `plato <lib>`).
TARGETS = [
    ("`lj_pair_U`", gen_pair, "lj_pair_u", "plato_lj_pair_u", 4000, "lj_pair_U", "lj_pair_U_compiled"),
    ("`lj_U`", gen_lj_u, "lj_u", "plato_lj_u", 20, "lj_U", "lj_U_compiled"),
    ("`lj_F`", gen_lj_u, "lj_f", "plato_lj_f", 20, "lj_F", "lj_F_compiled"),
    ("trajectory", gen_traj, "trajectory", "plato_trajectory", 5, "newton_forward", "newton_forward_compiled"),
    ("fast CPU", None, None, None, 0, None, None),
    ("GPU", None, None, None, 0, None, None),
]
RUNS = 5  # timings are the minimum over this many runs, alternating implementations

def run(cmd):
    """Runs a driver; returns (result lines, ns per call or None)."""
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    err = p.stderr.strip().splitlines()
    return p.stdout.split(), float(err[-1]) if err else None

def approximations(targets):
    """Runs `#plato_report` on each compiled definition; returns {definition: "Rule ×count, …"}."""
    defs = [(m, d) for *_, m, d in targets if d]
    src = "".join("import «%s»\n" % m for m, _ in defs) + "import Plato.Report\n"
    src += "".join("#plato_report %s\n" % d for _, d in defs)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "report.lean")
        open(path, "w").write(src)
        out = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True).stdout
    reports = out.split("Approximations:")[1:]
    if len(reports) != len(defs):
        return {}
    result = {}
    for (_, d), r in zip(defs, reports):
        uses = re.findall(r"^  (\S+), (\d+) use\(s\):", r, flags=re.M)
        result[d] = ", ".join("%s ×%s" % u for u in uses) or "none"
    return result

def fmt_time(ns):
    return "%.1f ns" % ns if ns < 1e4 else "%.2f ms" % (ns / 1e6)

def main():
    os.makedirs(INPUTS, exist_ok=True)
    subprocess.run(["cargo", "build", "--release", "-q"], cwd=os.path.join(ROOT, "examples", "rust"), check=True)
    approx = approximations(TARGETS)
    rows = []
    for label, gen, rust_bin, plato_bin, reps, _, compiled_def in TARGETS:
        row = {"target": label.strip("`"), "compiles": False, "approximations": None,
               "plato_ns": None, "rust_ns": None, "ratio": None, "agree": None}
        if gen:
            inp = os.path.join(INPUTS, gen.__name__ + ".bin")
            gen(inp)
            rb = os.path.join(RUST, rust_bin)
            pb = os.path.join(PLATO, plato_bin)
            compiled = os.path.exists(pb)
            if compiled:
                p = subprocess.run([pb, inp], capture_output=True, text=True, check=True)
                out_p, lib = p.stdout.split(), p.stderr.strip().splitlines()[-1]
            rust_ns, plato_ns = [], []
            for _ in range(RUNS):
                out_r, t = run([rb, inp, str(reps), "rust"])
                rust_ns.append(t)
                if compiled:
                    out_n, t = run([rb, inp, str(reps), "plato", lib])
                    plato_ns.append(t)
            row["rust_ns"] = min(rust_ns)
            if compiled:
                row["compiles"] = True
                row["approximations"] = approx.get(compiled_def, "unknown")
                row["plato_ns"] = min(plato_ns)
                row["ratio"] = row["plato_ns"] / row["rust_ns"]
                row["agree"] = out_p == out_r and out_n == out_r
        rows.append((label, row))
    run_name = os.environ.get("PLATO_RUN", time.strftime("%Y-%m-%d-%H%M"))
    os.makedirs(os.path.join(ROOT, "bench", "results"), exist_ok=True)
    with open(os.path.join(ROOT, "bench", "results", run_name + ".json"), "w") as f:
        json.dump([r for _, r in rows], f, indent=2)
    table = ["| Target | Compiles | Approximations | Plato | Rust | Ratio | Results agree |",
             "|---|---|---|---|---|---|---|"]
    for label, r in rows:
        cell = lambda v, f: f(v) if v is not None else ""
        table.append("| %s | %s | %s | %s | %s | %s | %s |" % (
            label, "yes" if r["compiles"] else "no", r["approximations"] or "",
            cell(r["plato_ns"], fmt_time), cell(r["rust_ns"], fmt_time),
            cell(r["ratio"], lambda x: "%.2f" % x),
            cell(r["agree"], lambda x: "bit for bit" if x else "**no**")))
    readme = os.path.join(ROOT, "README.md")
    text = open(readme).read()
    text = re.sub(r"\| Target \| Compiles.*?(?=\n\n|\Z)", "\n".join(table), text, flags=re.S)
    open(readme, "w").write(text)
    print("\n".join(table))

if __name__ == "__main__":
    sys.exit(main())
