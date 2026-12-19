# Contained EllipticPDE dependency

The `lean/EllipticPdes.lean` file and the `lean/EllipticPdes/` tree contain 262
unchanged Lean source files from
[`alejandro-soto-franco/EllipticPDE` at `216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`](https://github.com/alejandro-soto-franco/EllipticPDE/tree/216a5e796a8296878a5fe70b9bb4cfa4d0ea6538/lean).
The upstream `lean-toolchain` and `lake-manifest.json` are also retained.

The local `lean/lakefile.toml` selects the library alone and records Mathlib's
full pinned commit. The upstream submission pair, metadata and axiom-audit
target are not part of this package. Copyright and author headers are retained;
the [Apache-2.0 license](LICENSE) and the separate
[fixed-point attribution and MIT notice](LICENSE-fixed-point-theorems) apply.

The root project requires this directory as a contained Lake path dependency.
This gives the dependency its own writable `.lake/build` and `.lake/config`
directories under Palomar's verification policy. A Git dependency with
`subDir = "lean"` instead writes below the Git checkout's `lean/` directory,
which the verifier used for run `50469842761` did not make writable.
