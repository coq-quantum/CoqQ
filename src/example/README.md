# Quantum program examples

中文语言规范与伪代码说明：[classical](classical/PROGRAMMING_GUIDE.md) · [distributive](distributive/PROGRAMMING_GUIDE.md)。说明可表达的程序、执行含义和必须满足的条件。

The examples share the existing `quantum` Dune theory and the `rocq.9.1`
toolchain. Build all examples from the repository root:

```sh
opam exec --switch=rocq.9.1 -- dune build
```

| Directory | Development |
| --- | --- |
| [classical](classical/README.md) | Classical–quantum programs, semantics, Hoare logic, and algorithms |
| [distributive](distributive/README.md) | Distributed programs, concurrency, Hoare logic, and protocols |
| `veri_QEC` | Existing classical–quantum while language and error-correction examples |
| `coqq_paper` | The original CoqQ paper's quantum while language, Hoare rules, and examples |
| `qlaws` | Quantum programming laws, circuits, nondeterminism, and recursion |
| `refinement` | Quantum program refinement |
| `diracdec` | Typed Dirac notation and its semantic laws |

The last four directories were imported from
[`coq-quantum/CoqQ` main at `b169ea4`](https://github.com/coq-quantum/CoqQ/commit/b169ea462b13d20b05e03615ad1d56cc8d8f5784).
Their imports, notations, and proof scripts are adapted to the versions in
`coq-mathcomp-quantum.opam`. The upstream [MIT license](UPSTREAM-LICENSE) is
preserved. These examples use the workspace's existing foundations; the
upstream versions of those foundations were not imported over them.

## Compatibility changes

The imported proofs use explicit MathComp algebra imports,
`mathcomp.reals`, and `sesquilinear` APIs. Proof scripts select the intended
sums explicitly where the newer rewriting matcher chooses a nested sum.
The Dirac demonstration uses `.@[` for substitution to avoid a parser
collision. These adaptations preserve the imported theorem statements and
use the existing complex-scalar and operator-composition conventions.

## Validation after the library merge

On 2026-11-14, all 32 example modules passed ordinary Rocq compilation in the
`rocq.9.1` switch against the merged library. From the repository root, run:

```sh
opam exec --switch=rocq.9.1 -- dune build --root . \
  $(rg --files src/example -g '*.v' | sed 's/\.v$/.vo/')
```

The adaptations make normalized-state carrier conversions explicit, use the
current public structure constructors and trace/spectral lemmas, and keep
indexed tensor notation bound to the register tensor theory where intended.
Proof rewrites follow the merged complement and operator-composition APIs.
All existing named declarations are retained; no admissions or new assumptions
were introduced. Source changes for this compatibility pass are confined to
`src/example`; the library and project configuration are unchanged.
