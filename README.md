# Plato

The idea is to have a high-performance lean "compiler" that's really just a set of semantics-preserving transformations. Loosely inspired by [Rupicola](https://adam.chlipala.net/papers/RupicolaPLDI22/RupicolaPLDI22.pdf); it's a shalllow embedding, but I don't plan to use the proof tactics as the compiler itself. Instead, we'll use a custom directives syntax that will enable the compilation process itself to be compiled.

The ideas is to have a library of tranformations that take as input a lean `Expr` and output an `Expr` along with a proof that the functions they describe are equivalent.

At the bottom of the rewrite is a rubset of lean that trivially compiles (initially to LLVM). I'm thinking that this subset should be functions that take as input a single Arguments type that includes a global memory buffer as a byte array, as well as all the actual arguments as types that are trivially compilable (Int32/64, Floats, etc). Pointers would be ints that index the byte array. And no returning functions -- a closure pass would be a rewrite. So each rewrite must be small. I'm thinking this small subset of lean will utilize some special loop function(s) that are semantically recersive higher-order functions but get compiled to normal loops.

The goal here is to use spec-based development, where the spec can be a normal function written in the most simple, easily understoof way possible, or an function defined by its type. For these functions, we define valid substitutions as any function that populates the type. I'm thinking that most functions in Plato will be noncomputable functions that internall call opaque/noncomputable functions. Those will be transformed away during compilation.

So a typical compilation process will look like a sequence of transformations that:
1. substitute opaque functions for simple functions that implement the type (possibly very inefficiently)
2. transformations that implement large optimizations, eg ones that changes the core algorithm
3. Smaller optimization transformations
4. Once we have the tiny subset of lean, transform into LLVM and compile

The goal is a nice library of transformations and a directives syntax so we can easily combine them to compile functions. These transformations also need to be very simple -- we can optimize them later with the transformations themselves. I don't want a fully universal compiler; the first step is to make the library just large enough to very efficiciently compile the example project: molecular dynamics. `lj.lean` has some examples of the kind of extremely high-level MD code that I want to compile down to efficient GPU code.