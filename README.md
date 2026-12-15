# Reusing three Lean tools from the odd-characteristic DLP proof

These notes and modules are a reuse package for the [fixed proof release](https://github.com/Mehrak25519/odd-dlog-lean/tree/v1.0.0), not a duplicate or a new verification of the main theorem. The three modules below compile against pinned Mathlib without the DLP proof checkout. The links in the mathematical sections point to the exact original source. The original and extracted modules keep the same Lean declaration names; import one version, not both in the same Lean file.

## Import and build

| Import | Main declaration | Use when |
| --- | --- | --- |
| `DLogReuse.AffineMin` | `AffineRows.squeeze_ok` | Keep an affine solution space and zero high coordinates if feasible. |
| `DLogReuse.ScaleBlind` | `Samples.generate` | Turn full exponent readout up to a common multiplier into a generation statement. |
| `DLogReuse.PrimitiveSelect` | `SelectGen.extract_ok` | Assemble a primitive vector from a family spanning a free rank-one submodule over a composite modulus. |

`import DLogReuse` imports all three. The reusable Lean proof bodies are taken from the fixed release with narrowed dependencies: `AffineMin` uses the extracted affine-row toolkit; `ScaleBlind` stops after the group-theoretic theorem; `PrimitiveSelect` uses only a small support file for spanning, reconstruction, and the gcd split. No curve, manuscript solver, or DLP replay modules are imported.

With [Elan](https://github.com/leanprover/elan) installed, run from this checkout:

```sh
lake update
lake exe cache get
lake build DLogReuse.Tests
```

The toolchain is Lean 4.19.0, with Mathlib pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [The test file](DLogReuse/Tests.lean) invokes all three theorem entry points, computes affine truncation over $\mathbb Z/5\mathbb Z$, and computes CRT extraction of $(2,3)$ over $\mathbb Z/6\mathbb Z$. It also prints the axiom dependencies of the three core theorems. See the [recorded passing check](evidence/standalone-check.md). The scale-transfer and exact-period recipe remain application notes pointing to the original proof; not everything in the original proof is vendored here.

## 1. Minimize a degree under affine constraints

**When to reach for it.** A linear system describes all admissible numerator/denominator pairs, but an arbitrary solution need not have the degree profile you want. Maintain the entire affine solution space, not just one witness. Try forcing high coefficients to zero from the top down. The first infeasible constraint marks where the truncation must stop.

**Lean entry:** [`AffineRows.State`, `project_ok`, `step_ok`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/AffineRows.lean) describe and restrict the affine space. [`AffineRows.squeeze_ok`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/MinSolve.lean) proves that the chosen feasible solution satisfies any prescribed high-coordinate truncation that some feasible solution satisfies. [`Interpolation.pass_ok`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Interpolation.lean) applies it to the denominator component. Reuse it for linearized Padé-type interpolation over a field when you can enumerate all coordinates. It does not give a general sparse solution, simultaneous minimization of numerator and denominator, or uniqueness of the optimizer.

**Why the manuscript needs two passes.** The first feasible solution carries approximate radix-digit information, enough to find a shift. Multiplying the sample at each point by the corresponding base raised to the shift changes the exponent but preserves the common unknown multiplier. After shifting into a region with slack, the second pass minimizes the denominator degree. This gives exact digits only together with the local vanishing bounds, exclusion of the exceptional exact order by the divided argument, divisibility and normalization. The specific [reader](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Reader.lean) and [geometric bridge](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/CurveReader/Divided.lean) are an application, not the generic solver.

## 2. Prove that relative samples generate a group

**When to reach for it.** Your decoder sees a whole table only up to an unknown common multiplier. Before looking for an individually primitive sample, ask what the ratios to one anchor can distinguish.

**Lean entry:** [`Samples.Reads` and `Samples.generate`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Samples.lean). If all ratios lie in a proper subgroup $H$ of the finite commutative group $J$, exponent $|H|$ with an adjusted common multiplier gives the same constant table as exponent zero. Decoding all exponents in $[0,|J|)$ for every common multiplier excludes this collision. In additive $C_8$, even samples relative to the zero anchor cannot distinguish exponents zero and four. This proves generation by the entire family, not that any one ratio generates, and says nothing about the cost of decoding. Shortened exponent ranges or restricted multipliers require a new argument. The input multiplier in $J$ is not the later common modular unit $\kappa$; the latter rescales exponent coordinates.

## 3. Extract a primitive vector without factoring the modulus

**When to reach for it.** A finite family spans a free rank-one submodule over a composite modulus, and different columns work on different prime-power factors. There may be no unit coordinate anywhere.

**Lean entry:** [`SelectGen.extract_ok`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Select.lean). For a coordinate representative $b$ and remaining modulus $m$, take $g=\gcd(m,b^{1+\lfloor\log_2m\rfloor})$. This keeps the full powers of primes dividing $b$; the selected column works on the coprime quotient $m/g$. Continue on $g$, then stitch whole columns using CRT idempotents. The proof can reason prime by prime; the algorithm does not factor the modulus. Over $\mathbb Z/6\mathbb Z$, the columns $(2,0)$ and $(0,3)$ generate the cyclic submodule spanned by $(2,3)$. Neither coordinate of $(2,3)$ is a unit, but $2\cdot 2+3=1\pmod 6$, so the vector is primitive. Conversely, in the even submodule of $(\mathbb Z/4\mathbb Z)^2$, every two-by-two determinant vanishes, but the submodule is not free rank one. Check the actual submodule hypotheses, full coordinate enumeration and existence of a primitive witness; that proof witness is not an input to the extraction algorithm. The theorem is not a general basis selector or a runtime bound.

## Supporting recipe: composing exact periods

[`Assembly.Spec`, `linear_spec`, `merge_spec`, `output`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Assembly.lean) separate the bottom-level period from the optional target solution. For example, $8x\equiv4\pmod{12}$ gives least solution 2 and period 3, whereas $8x\equiv6\pmod{12}$ has no solution and still has period 3 for the homogeneous equation. Merge only coprime component periods with this interface. Reuse the Mathlib gcd/Bézout/CRT infrastructure rather than rebuilding it.

## Provenance and what can be imported today

Two-pass interpolation, the sample collision argument, and the prime-power/CRT selection mechanism are already documented in [Zhang's binary-field manuscript source, pinned pre-withdrawal release](https://github.com/kzoacn/math/releases/tag/binary-dlog-v1.2) (respectively `build/interpolation.tex`, around lines 216–254 and 279–283, and `build/solution.tex`, around lines 33–50). This is attribution of recorded techniques, not a certification of the withdrawn manuscript. The [odd-characteristic paper](https://hexagonmath.org/pdf/2612.02168v2) needs its own local-order bounds for two Frobenius graphs with omissions, odd-radix carry analysis, two-torsion and boundary repairs, and a weighted incidence comparison. The abstractions above came later; their existence does not establish a historical sequence of insights.

For the original-project calls (including exact-period composition), see [Calls.lean](examples/Calls.lean). This older targeted replay is separate from the standalone package and from the full main-theorem replay.

### Mathematical case study: why the odd-characteristic adaptation is not just a radix change

There are two separate obstacles: obtaining a local vanishing-order bound, and constructing the particular table for which that bound is useful. An early characteristic-three trace route illustrates the distinction. A candidate estimate of $6d+7$ for local order residues on a set given by $\operatorname{Tr}(t+c/t)=\eta$ did not by itself produce the required elliptic table: the corresponding curve is generally genus two. This is context for the change of route, **not a theorem claimed by the paper or this package**. The actual route uses two Frobenius graphs and permits removing up to two abscissae, making room for exceptional two-torsion fibers. In Lean, the abstract expansion equivalence does not establish the geometric hypotheses. In the concrete proof [`Source.graphs` and `Source.reads`](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/CurveReader/Divided.lean) supply and consume the two sets of local bounds. This makes explicit which part of the recipe must be reproved when trying a different table.

### The two scales in the application

The multiplier in `Samples.Reads` lives in the sample group: the reader accepts each table $z\mapsto cB(z)^x$ without knowing $c$. The modular multiplier $\kappa$ instead acts on exponent coordinates in $\mathbb Z/L\mathbb Z$. In the [application bridge](https://github.com/Mehrak25519/odd-dlog-lean/blob/e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09/src/Samples.lean), `common_scale` proves that the constructed modular table has a common multiplier $\kappa$; `read_scaled` uses the reader and norm/period relations to compute the representative of $\kappa a$, not $a$; `remove_scale` uses the unit hypothesis to prove coprimality and set up cancellation in congruences. None of these steps conflates the group multiplier with the modular unit.

### What each step of the primitive-vector proof buys

1. `extract_span` keeps the output in the span of the input columns.
2. For a fixed prime $\ell\mid L$, `scan_hits` says that if an enumerated coordinate witnesses nonzero reduction modulo $\ell$, the scan preserves **some** nonzero coordinate modulo $\ell$. The CRT idempotent selects the current column or the recursive output depending on which factor contains $\ell$.
3. `survives` supplies that witness for each $\ell$: if every column died modulo $\ell$, so would every vector in its span, contradicting the primitive witness.
4. `extract_ok` uses free rank one to make the output a multiple $r v$ of a primitive witness $v$. The preceding nonvanishing then forces $r$ to be a unit modulo $L$. Therefore the output is primitive, not necessarily a listed column and not necessarily a vector with a single unit coordinate.

### Replay the older original-project calls

Use Lean 4.19.0 and Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Check out the proof at `e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09`. In the Mathlib checkout run `lake exe cache get`. From this repository run:

```sh
python3 tools/check-selected.py /path/to/odd-dlog-lean /path/to/mathlib
```

Expected: `REUSE_CALLS_OK (21 original modules)`. This is a reuse check; the main theorem's full replay is separate.
