# Operational semantics and classical–quantum denotations for `quantum.crypto_lang`

The table below maps the definitions and theorems in the [mathematical account](../SEMANTICS.md) to their Rocq counterparts. The public entry point is [Semantics.v](Semantics.v). The semantics depends only on the four front-end units in the parent directory, CoqQ, and its underlying libraries. See the [project guide](../README.md) for build instructions.

```coq
From quantum.crypto_lang.semantics Require Import Semantics.
From quantum.crypto_lang Require Import module_types.

Definition main_semantics :=
  Programs.member (Client MainCounter) concrete_client_wf
    (client_main MainCounter) (client_main_owned MainCounter).

Check Programs.run_hide.
Check TypedSemantics.procedure_correspondence.
Check NativeSemantics.Phi_commutes.
Check NativeSemantics.procedure_least.
Check NativeContinuity.Psi_continuous.
Check NativeContinuity.loop_interchange.
Check Boundary.phi_legal.
Check Programs.procedure_lfp.
Check CQHistory.history_compose.
Check QuantumCoverage.strict_quantum.
Check ReadFrame.strict_noninterference.
Check HiddenBlocks.path_factorization.
Check HiddenBlocks.kernel_reduced.
Check Adaptive.stopping_records.
```

## Semantic interfaces

- [Execution.v](Execution.v) defines the store for a single computation, quantum operations, finite paths, operational rules, the call stack, and arbitrary finite execution prefixes.
- [Kernels.v](Kernels.v) develops the mathematical framework. Each index can have its own quantum space. The zero kernel, partial operations, composition, branching, loops, products, and simultaneous recursion all use the same order.
- [Denotations.v](Denotations.v) defines branch maps for native commands and procedures, kernels aggregated by output, events, recursive unfolding, and histories of calls to module members. Use `TypedSemantics` for well-typed programs.
- [Locality.v](Locality.v) covers preservation of compatibility, register substitution at calls, resource accesses along prefixes, preservation and noninterference for classical fields, quantum reduction, and finite-dimensional reference systems.
- [Semantics.v](Semantics.v) interprets actual programs on a joint state that includes private storage. Use `Programs.execute` and `Programs.run` for a single computation path, `Programs.command`, `Programs.procedure`, and `Programs.member` for kernels, and `Programs.probability` for the probability of a return event.

### Storage and unspecified entry points

In `PrivateIndex.Index`, `gamma` contains only the classical assignments to global fields and to variables in the current frame. The field `meta` stores the interpretation η of quantum references, the layout, the next local root identifier, and the shape of the private quantum blocks. The field `bits` stores the private classical bits of each module. A branch carries a joint operator on the space associated with its index. Identifiers distinguish local roots, and η interprets names and projections. Every finite prefix of a recursive computation uses a finite layout and a finite stack, although the identifiers have no global upper bound. On return, the computation releases newly allocated local quantum systems and restores the caller's references and local frame. Changes to the state of borrowed registers can persist after the call.

`Programs.admissible_input` states the compatibility conditions for a particular entry point. Initialization can start with empty private blocks. The operation `PrivateIndex.provide` adds finitely many bits and qubits to a specified module. A constructed procedure calls the actual procedures stored in its syntax. A legal completion of an interface, represented by `PrivateServices.Completion`, may include authorized additional services. The predicates `known_access`, `member_access`, and `full_access` distinguish access to known entries, all actual members, and the entire module including additional services, respectively. Merely expanding the observer's call permissions leaves the behavior of a fixed procedure body unchanged.

## Theorem index

| Mathematical account | Main results in Rocq |
| --- | --- |
| Theorem 1 | `QuantumChannels`, `CoordinateChannels`, `PhysicalInstance`, and `all_routes_safe` cover elementary operations, sampling, measurement, partial trace, and trace bounds along paths. |
| Theorem 2 | `Operational.derives_iff`, `procedure_iff`, `branch_deterministic`, `Prefixes.returned_iff`, `EnvPreservation.command_compatible`, and `return_compatible` relate execution to finite records of returning computations, exit types, and freshness. |
| Theorem 3 | `Kernels.dual_bound` gives an equivalent characterization of (1). The results `state_countable`, `row_countable`, `mass_action`, `associative`, `left_unit`, `right_unit`, `upper`, `lub`, and `compose_sup` establish support properties, trace bounds, kernel algebra, and continuity. |
| Theorem 4 | `NativeContinuity.D_continuous`, `Psi_continuous`, and `Phi_continuous` establish continuity of the three maps. The results `loop_fixed`, `loop_least`, `NativeSemantics.procedure_fixed`, and `procedure_least` establish the fixed-point equations and leastness for loops and simultaneous recursion. `Boundary.phi_legal` proves preservation of the boundary conditions in Definition 16. |
| Theorem 5 | `NativeSemantics.command_step`, `procedure_step`, `command_commutes`, `Phi_commutes`, `iterateE`, `command_approximant`, and `substitution` cover arbitrary safe representations, unfolding, and substitution. `NativeContinuity.loop_interchange` proves that the two suprema can be taken in either order. `CQRecursion.interpret_cutoff` and `invoke_cutoff` characterize the depth of actual paths. |
| Theorem 6 | `TypedSemantics.command_correspondence`, `procedure_correspondence`, `CQComposition.mixed_operational_denotational`, `CQRecursion.command_limit`, and `procedure_limit` establish the correspondence between native paths and kernels. `CQHistory.history_equivalence`, `history_compose`, `mixed_history`, and `empty_history` cover arbitrary finite sequences of calls to actual members with specified return records. `Reference` handles an additional reference system. |
| Theorem 7 | `EventLaws.event_cptn`, `countable_additivity`, `expectation_summable`, and `return_cvg` cover kernels for return events, disjoint events, bounded rewards, and convergence of return probabilities. |
| Theorem 8 | `DefaultSemantics.command_joint`, `procedure_joint`, `command_frame`, `procedure_frame`, and `Programs.probability_provide` cover sums over paths on the joint system, preservation of private storage, and extension of that storage. |
| Theorem 9 | `PrivateServices.access_monotone`, `members_hide`, `Programs.fixed_code`, and `PrivateObservationExample.extra_distinguishes` distinguish an observer's access rights from the behavior of fixed code. |
| Theorem 10 | `Prefixes.call_edge`, `direct_targets`, `reachable_targets`, `every_edge`, and `first_external` apply to finite execution prefixes. |
| Theorem 11 | `FieldAccess.shared_field`, `FieldPrefix.prefix_field`, `QuantumCoverage.prefix_coverage`, `strict_quantum`, and `admitted_factor` connect runtime accesses to full effects, strict summary checks, and permissions on leaf factors. |
| Theorem 12 | `ReadFrame.prefix_preserves`, `run_agree`, `event_equal`, `project_branch`, `project_kernel`, `replace_branch`, and `replace_kernel` distinguish three restrictions on a field. The policy may forbid writes, forbid reads while allowing writes, or forbid both. |
| Theorem 13 | `HiddenBlocks.path_factorization`, `kernel_factorization`, `kernel_reduced`, `event_probability`, and `spectator` cover factorization along each path, reduction of individual blocks, return events, and preservation of the hidden marginal when the overall operation preserves trace. |
| Theorem 14 | `Adaptive.interactE` and `tree_indistinguishable` relate the semantics to actual interaction trees. The results `transitionE`, `project_transition`, `finite_records`, `stopping_records`, and `stopping_bound` cover adaptive interactions aggregated by visible outcome and the associated stopping events. |

## Native procedure environments and least fixed points

In Definition 16, an actual procedure, its classical arguments and quantum views, and the caller's configuration index determine a row. Each output index consists of the configuration after return and the return value. Programs can store arbitrary native values. To avoid placing all such values in a single MathComp `choiceType`, `CQPresent.Valid` requires each row to have completely positive blocks, a trace bound on every finite set of distinct outputs, and countable support. `CQPresent.present` represents any such kernel by a safe family of returns. The lemma `blocks_valid` proves the converse. `NativeOrder.score_order` groups paths by output configuration and return value, allowing different representations to split and enumerate paths differently.

In [Denotations.v](Denotations.v), `NativeSemantics.D` and `Phi` act directly on families of native kernels. The results `sequence`, `close`, `call`, and `unfold` give the blockwise equations for sequential composition, scope exit, (3), and (5), respectively. For any environment of procedure bodies whose call results satisfy the safety conditions, `Phi_commutes` shows that unfolding paths and then aggregating yields the same result as applying `Phi` once to the aggregated family of kernels. The theorem `procedure_step` also applies to an independently supplied safe family of returns. `KernelSemantics` gives separate parametric results for kernels over arbitrary small index spaces and elementary operations.

`CQUniform.EncodeAlong` represents an entire increasing chain using the support of its limit row. Each stage assigns zero to blocks that have yet to appear. `CQCvg.sum_limit` proves that blockwise limits commute with countable sums. For a fixed procedure environment, `NativeContinuity.loop_lub` takes the supremum over the number of guard tests. For a family of native kernels, `iterate_tends` takes the supremum over procedure call depth. These two bounds vary independently. `NativeSemantics.procedure_least` establishes leastness against every candidate kernel satisfying Φ(Q) ⊑ Q. The results `Programs.command_lfp` and `procedure_lfp` extend this solution to joint states with private storage.

`Boundary.Legal` imposes the boundary conditions of Definition 16 on well-typed procedures reachable from the entry point. Assuming consistent shared declarations, `phi_legal`, `iterate_legal`, `limit_legal`, and `solution_legal` prove that unfolding, iteration, passage to the limit, and the final solution preserve those conditions. `illegal` gives a zero row for an invalid input, and `compatible` establishes the exit conditions needed for a subsequent call. Entries of weight zero in an enumeration contribute no additional nonzero outputs.

## Hypotheses for permissions and quantum locality

- Theorem 11 uses the front end's contracts for abstract rows, summary checks, and compatibility with the static scan. Quantum entry points additionally require the actual argument views to agree with the interpretation of the summary. `strict_quantum` establishes authorization for the regions actually accessed on global roots and for their subfactors. `local_only` handles local allocation and release.
- `LayoutProjection.projection` proves the projection property for whole roots described in Remark 5. The result `projected_heap_laws` uses this proof. In [Locality.v](Locality.v), `Factors.mask` can also select leaves by root and projection path, so the two components of one quantum pair can have different visibility. On matrix units in the computational basis, reduction retains terms whose hidden components agree. `Marginal.reduction_kraus` gives a Kraus representation and `Factors.reduction_trace` proves trace preservation.
- Theorem 13 treats newly allocated local roots as visible. Resets, gates, and measurements in actual execution prefixes must act only on the visible subsystem. `HiddenBlocks` expresses the identity tensor factor using the matrix block for each pair of hidden basis indices. The input may be entangled. The result `spectator` guarantees that the hidden reduced state remains unchanged only when the overall visible operation preserves trace after outcomes are discarded.
- Theorem 14 fixes a single legal completion. Public labels may include the entire observed history and the observer's control state. Every permitted action, including additional services under full access, must satisfy the locality contract. After quantum factorization of each full output block, the public response obtained by aggregating over hidden outputs must be independent of the hidden input. `Adaptive.project_transition` uses these one-step conditions to prove that reduction to the visible subsystem commutes with the transition. The upper bound on the stopping probability uses the one-step bound on total trace.

## Regression examples

The public entry point includes a client that returns 13, a self-recursive procedure with no finite returning path, and mutually recursive procedures with base cases that compute the parity of a natural number. The file also gives a prefix in which a read of an unassigned field fails and an example in which an additional service lets an observer distinguish private bits.
