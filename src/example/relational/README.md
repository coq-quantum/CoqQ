# Relational quantum program logics

This development provides countable classical-quantum program semantics,
quantum transport, and relational proof systems with extended cost assertions.
It extends CoqQ at commit `8c32a1e503f7e87cd61d7e69964cd0c0176d1cfb` on
`rocq-merged-integration-2026-11-15`.

| File | Contents |
| --- | --- |
| `cqstate.v` | Finite typed classical contexts, countable memories, expressions, kernels and cq-states |
| `language.v` | Normalized distributions, program syntax and classical footprints |
| `tensor_support.v` | Tensor, partial-trace and superoperator mathematics |
| `assertion.v` | Extended assertions, admissibility, support predicates and expectations |
| `coupling.v` | Exact and partial couplings, quantum transport and duality |
| `semantics.v` | Denotational and operational semantics, execution and effect transformers |
| `relational_judgment.v` | Relational validity, dual characterizations and semantic relationships |
| `POPL20_expectation.v` | Effect-reward relational calculus |
| `POPL20_projection.v` | Projective support calculus |
| `LICS25.v` | Nonnegative partial-cost calculus and completeness |
| `LICS26.v` | Almost-surely terminating admissible-cost calculus and completeness |
| `relational_logic.v` | General admissible partial-cost calculus and completeness |
| `applications.v` | Program equivalence, uniformity, privacy, noninterference, channel comparison and QNN stability |

The primary judgment is `relational_judgment.valid_partial`: normalized joint
inputs, admissible assertions and budget-one partial output couplings.
`relational_logic.derives` supplies its infinitary duality-and-consequence core;
the specialized systems and their relationships are developed separately.
Classical memory uses the fixed finite typed context `cqstate.G`, whose values
are countable. Quantum memory uses CoqQ's existing `qreg.G` context.

## Build

Use the dependencies pinned in the repository's
[`coq-mathcomp-quantum.opam`](../../../coq-mathcomp-quantum.opam). From a clean
checkout with those dependencies installed:

```sh
opam exec --switch=rocq.9.1 -- dune build --root .
```

The applications entry point builds all thirteen modules and their
dependencies:

```sh
opam exec --switch=rocq.9.1 -- dune build --root . \
  src/example/relational/applications.vo
```

`src/dune` includes subdirectories with qualified names. Imports therefore use
the `quantum.example.relational` namespace, for example:

```coq
From quantum.example.relational Require Import relational_logic applications.
```

## Validation

The published namespace was validated on 24 November 2026: all thirteen files
compiled, all thirteen objects passed independent kernel checking, and all
395 original proposition types were checked after namespace relocation.
The move preserved all code and resolved references apart from the namespace.
These checks used isolated Rocq compilation; the Dune commands above are the
standard repository build instructions. The same nine inherited assumption
origins, including classical principles and the two fixed contexts, remain;
the development does not claim to be axiom-free.
