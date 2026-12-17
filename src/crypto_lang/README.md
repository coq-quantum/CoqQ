# Rocq Crypto

Rocq Crypto defines a language for classical and quantum programs with recursive procedures, persistent module state and access permissions. It lives in CoqQ under `quantum.crypto_lang`. Four files define the syntax and static checks. Five more give the operational and denotational semantics and prove their correspondence.

## Reading guide

1. The [tutorial](TUTORIAL.md) develops programs, types, permissions and module interfaces. Sections 3 and 4 give the typing rules. Section 9 follows a call from A through C to B to show how an indirect read can affect the caller.
2. The [mathematical semantics](SEMANTICS.md) defines the state space, operational rules, classical–quantum kernels and least fixed points for loops and recursion. Section 2.9 works through a quantum call across modules. Section 9 collects the proofs.
3. The [implementation guide](semantics/README.md) maps Theorems 1–14 to Rocq declarations and explains their typing, permission, service and trace-preservation hypotheses.

For example, a declaration in the first command of a sequence is in scope in the second. Write $\Gamma[c]$ for the static environment on exit from $c$. The [typing rule](typing.v) for the [sequence constructor](syntax.v) is

$$
\frac{\Gamma\vdash c_1\quad \Gamma[c_1]\vdash c_2}
     {\Gamma\vdash c_1\,;\,c_2}.
$$

A block restores the declarations in scope on entry. Compare the [execution rules](semantics/Execution.v) with the [type preservation proofs](semantics/Locality.v). See [permission.v](permission.v) for call restrictions and resource effects, and [module_types.v](module_types.v) for concrete modules and interface instances.

## Build and check

The base is [CoqQ relational at 1f8b7ac9](https://github.com/coq-quantum/CoqQ/tree/1f8b7ac970a7fdd69b3abda4d11b1ef5d3d04c38). The tested environment uses Rocq 9.1.1, OCaml 4.14.5, Hierarchy Builder 1.10.3, MathComp 2.6.0 and MathComp Analysis 1.18.0. See the [CoqQ package manifest](../../coq-mathcomp-quantum.opam) for dependency constraints.

From the [repository root](../../README.md), run

```sh
opam exec --switch=rocq.9.1 -- make -C src/crypto_lang check
```

The [Makefile](Makefile) uses [CoqQ's Dune rules](../dune) to build `src/crypto_lang/semantics/Semantics.vo` and its dependencies. It then runs `rocq check` on the nine language units, loading the other libraries as compiled dependencies. Omit `check` to build only. The [editor configuration](_CoqProject) maps `_build/default/src` to `quantum`. During the build the local [coqc](tools/coqc) and [coqdep](tools/coqdep) scripts forward Dune's commands to `rocq compile` and `rocq dep`.

## Use the language

The public entry point [Semantics](semantics/Semantics.v) brings together [Kernels](semantics/Kernels.v), [Execution](semantics/Execution.v), [Denotations](semantics/Denotations.v) and [Locality](semantics/Locality.v). This example constructs the kernel for the main procedure of a client instantiated with a counter.

```coq
From quantum.crypto_lang.semantics Require Import Semantics.
From quantum.crypto_lang Require Import module_types.

Definition main_semantics :=
  Programs.member (Client MainCounter) concrete_client_wf
    (client_main MainCounter) (client_main_owned MainCounter).

Check Programs.probability.
Check TypedSemantics.procedure_correspondence.
Check NativeSemantics.procedure_least.
```

The language imports CoqQ's relational library through `quantum.example.relational`.
