# Standalone Lean check

- Tested source commit: `a0a948ad28074d6f21e287ac3d114d267ccf1983`. The final publication adds documentation to these exact tested Lean sources.
- [GitHub Actions job](https://github.com/Mehrak25519/odd-dlog-lean-reuse/actions/runs/49619856475/job/152811861006), completed successfully on 2026-12-15 at 18:52 UTC.
- Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- `lake build DLogReuse.Tests` compiled the standalone modules and all tests without importing the manuscript proof.
- The tests invoke all three theorem entry points. The two numerical regressions are executable `#guard` checks (mod-5 affine truncation and mod-6 column extraction), not separate theorems asserted using a native decision axiom.

Lean reported the following dependencies for each of `AffineRows.squeeze_ok`, `Samples.generate`, and `SelectGen.extract_ok`:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` was reported. This checks the reuse package, not the main theorem's end-to-end proof.
