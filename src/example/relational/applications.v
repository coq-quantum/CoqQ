(**md**************************************************************************)
(* # Applications of the relational calculi                                  *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*     equality_predicate == equality assertion using symmetric support.      *)
(*               privacy == event-probability privacy for related marginals.  *)
(*         uniform_table == normalized sampling from a finite table.          *)
(*           qnn_program == initialized sampled unitary-loop program.         *)
(*                                                                            *)
(* POPL20_expectation, POPL20_projection, LICS25, LICS26, General             *)
(*                       == five application interfaces for the respective    *)
(*                          specialized and general proof systems.            *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* privacy_adjacency_encoding_statement                                       *)
(*                       == event privacy is characterized by relational      *)
(*                          judgments under stated bounds and AST.            *)
(* scalar_transport_reduction_statement                                       *)
(*                       == scalar quantum transport reduces to classical     *)
(*                          transport for admissible costs.                   *)
(* General.qnn_stability_derivability_statement                               *)
(*                       == QNN stability is derivable in the admissible      *)
(*                          partial-cost proof system.                        *)
(*                                                                            *)
(* Further applications cover uniformity, noninterference, trace distance,    *)
(* transport contraction, channel comparison and program equivalence.         *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences exp derive esum convex.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 lfpred purification superop
  quantum hspace summable qtype qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate.
From quantum.example.relational Require Import language assertion semantics coupling relational_judgment
  LICS26 POPL20_expectation POPL20_projection LICS25 relational_logic.

Import cqstate assertion coupling relational_judgment hermitian tensor2 superop qtype.
Import Order.TTheory Order.LTheory GRing.Theory Num.Def Num.Theory.
Import Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology.
Import numFieldNormedType.Exports DefaultQMem.Exports complex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

Local Notation store := (Countable.clone cmem _).

Definition unary_effect (M : unary_observable) : Prop := forall s, M s \is obslf.
Definition event_probability (M : unary_observable) (d : unary_state) : R :=
  Re (sum (fun s => \Tr (M s \o d s))).
Definition trace_distance (d e : unary_state) : R :=
  Re (sum (fun s => trfnorm (d s - e s))) / 2.
Definition related (X : projective_assertion) (d e : unary_state) : Prop :=
  exists g, exact_coupling d e g /\ supported X g.

Notation matrix_swap :=
  (fun H : chsType => @swapf H H (@default_tchsType H H) (@default_tchsType H H))
  (only parsing).
Definition matrix_symmetric_projection (H : chsType)
    : 'FP(tensor_space H H) :=
  xget (0%:VF : 'FP(tensor_space H H))
    [set D : 'FP(tensor_space H H) |
      (D : 'End(tensor_space H H)) =
        ((2 : R)^-1)%:C *: (\1 + matrix_swap H)].
Notation symmetric_projection := (matrix_symmetric_projection Hq) (only parsing).
Definition equality_predicate : projective_assertion :=
  fun st => if st.1 == st.2 then symmetric_projection else (0%:VF : 'FP(Hjoint)).

Definition programs_equal c1 c2 : Prop := forall d,
  state_wf d -> run c1 d = run c2 d.
(* LICS 2025 VIII.3: effects range over functions, not only constants. *)
Definition trace_distance_bound X c1 c2 (B1 B2 : unary_observable) : Prop :=
  forall d e, normalized d -> normalized e -> related X d e ->
  trace_distance (run c1 d) (run c2 e) <= event_probability B1 d + event_probability B2 e.
Definition trace_encoding_pre X B1 B2 : assertion :=
  quantum_guard X (shift 1 (split B1 B2)).
Definition trace_encoding_post (M : unary_observable) : assertion :=
  split M (fun s => \1 - M s).
Definition transport_contracts (Q : assertion) (a : R) c1 c2 : Prop :=
  forall d e, normalized d -> normalized e ->
    (transport Q (run c1 d) (run c2 e) <=
      a%:E * transport Q d e)%E.
(* General event comparison includes the actual cq classical outputs.
   A relational input restriction is a condition on the two marginal states,
   not a symmetric-support projector asserted to encode all such pairs. *)
Definition privacy (Adj : marginal_condition) (alpha delta : R) c : Prop :=
  forall d e, normalized d -> normalized e -> Adj d e ->
  forall M, unary_effect M ->
    event_probability M (run c d) <= alpha * event_probability M (run c e) + delta.
Definition privacy_judgments (Adj : marginal_condition) (alpha delta : R) c : Prop :=
  forall M, unary_effect M -> forall g,
    normalized g -> Adj (left g) (right g) ->
    exists out, exact_witness c c g out /\
      (expect (split M (fun s => alpha%:C *: (\1 - M s))) out <=
       expect (constant (alpha + delta)) g)%E.

Definition realizes_quantum_channel (c : command) (E : 'QC(Hq)) : Prop :=
  forall s (rho : 'End(Hq)), rho \is denlf ->
    sum (run c (point_state s rho)) = E rho.

(* VIII.9--VIII.13. Observers choose a permitted discrete POVM and any
   event of its outcome space, including the complementary event. *)
Definition discrete_povm (O : choiceType) (E : O -> 'End(Hq)) : Prop :=
  (forall o, E o \is psdlf) /\ summable E /\ sum E = \1.

Definition action_program {A C : Type} (act : A * C -> command)
    (actions : seq (A * C)) : command :=
  foldr (fun ac tail => Sequence (act ac) tail) Skip actions.

Definition purge_actions {A C : Type} (group : A -> bool) (removed : C -> bool)
    (actions : seq (A * C)) : seq (A * C) :=
  seq.filter (fun ac : A * C => ~~ (group ac.1 && removed ac.2)) actions.

Definition zero_input (s : store) : unary_state :=
  point_state s (outp (eb (Ordinal (@dim_proper Hq)) : Hq) (eb (Ordinal (@dim_proper Hq)) : Hq)).

Definition prepares_zero (reset : command) : Prop :=
  forall d, normalized d -> sum (run reset d) =
    outp (eb (Ordinal (@dim_proper Hq)) : Hq) (eb (Ordinal (@dim_proper Hq)) : Hq).

Definition event_noninterference {A C : Type} (act : A * C -> command)
    (group observers : A -> bool) (removed : C -> bool) (s : store)
    (allowed : A -> forall O : choiceType, (O -> 'End(Hq)) -> Prop) : Prop :=
  forall actions a, observers a -> forall (O : choiceType) (E : O -> 'End(Hq)),
    discrete_povm E -> allowed a O E -> forall T : pred O,
    let event : unary_observable := fun _ => sum (fun o => if T o then E o else 0) in
    event_probability event (run (action_program act actions) (zero_input s)) =
    event_probability event
      (run (action_program act (purge_actions group removed actions)) (zero_input s)).

Definition observer_judgments
    (J : assertion -> command -> command -> assertion -> Prop)
    {A C : Type} (act : A * C -> command) (reset : command)
    (group observers : A -> bool) (removed : C -> bool)
    (allowed : A -> forall O : choiceType, (O -> 'End(Hq)) -> Prop) : Prop :=
  forall actions a, observers a -> forall (O : choiceType) (E : O -> 'End(Hq)),
    discrete_povm E -> allowed a O E -> forall T : pred O,
    J (constant 1) (Sequence reset (action_program act actions))
      (Sequence reset (action_program act (purge_actions group removed actions)))
      (trace_encoding_post (fun _ => sum (fun o => if T o then E o else 0))).

(* VIII.14: discard exactly one named qubit of the complete register.
   Classical records are internal to its implementation; the privacy tests
   observe only the channel's output qubits. *)
Definition qubit_neighbors n (q : wf_qreg (QArray n QBool))
    (rho sigma : 'End(Hq)) : Prop :=
  exists i : 'I_n,
    ptraceso (mset (qreg_tuplei i q)) rho = ptraceso (mset (qreg_tuplei i q)) sigma.

Definition qubit_input_neighbors n (q : wf_qreg (QArray n QBool)) : marginal_condition :=
  fun d e => exists (s t : store) (rho sigma : 'End(Hq)),
    d = point_state s rho /\ e = point_state t sigma /\ qubit_neighbors q rho sigma.

Definition qubit_privacy n (q : wf_qreg (QArray n QBool))
    (alpha delta : R) (E : 'QC(Hq)) : Prop :=
  forall rho sigma, rho \is den1lf -> sigma \is den1lf -> qubit_neighbors q rho sigma ->
    forall M : 'End(Hq), M \is obslf ->
      Re (\Tr (M \o E rho)) <= alpha * Re (\Tr (M \o E sigma)) + delta.

(* Reuse the native stabilized trace norm of the channel difference.
   CoqQ proves finite ancillary-dimension stability for this norm.  The
   remaining target below additionally restricts the optimizer to density
   states for a difference of channels; it is not made definitional. *)
Definition diamond_difference (E F : 'QC(Hq)) : \bar R :=
  (Re (diamond_norm ((E : 'SO(Hq)) - (F : 'SO(Hq)))))%:E.
Definition finite_reference_difference (E F : 'QC(Hq)) : \bar R :=
  ereal_sup [set r | exists rho : 'End(Hjoint), rho \is den1lf /\
    r = (Re (trfnorm
      (tensor_map E (\:1 : 'SO(Hq)) rho -
       tensor_map F (\:1 : 'SO(Hq)) rho)))%:E].

(* Specialized stabilized transport from LICS 2025 Appendix G is deliberately
   a separate mathematics dependency in the report. The unassisted cost is
   NOT postulated to contract under all quantum channels. *)

(* Finite-quantum stabilized optimal transport, LICS 2025 IV.5--IV.6
   and Appendix G. These definitions use actual finite matrix couplings.
   Ancillary Hilbert spaces are finite chsType values; no infinite-dimensional
   memory or uninterpreted transport primitive is introduced. *)
Definition matrix_antisymmetric_cost (H : chsType)
    : 'End(tensor_space H H) :=
  ((2 : R)^-1)%:C *: (\1 - matrix_swap H).
Definition matrix_transport {H : chsType}
    (Q : 'End(tensor_space H H)) (rho sigma : 'End(H)) : \bar R :=
  ereal_inf [set r | exists g : 'End(tensor_space H H),
    matrix_exact rho sigma g /\ r = (Re (\Tr (Q \o g)))%:E].
Definition antisymmetric_transport {H : chsType} (rho sigma : 'End(H)) : \bar R :=
  matrix_transport (matrix_antisymmetric_cost H) rho sigma.
Definition stabilized_transport {H : chsType} (rho sigma : 'End(H)) : \bar R :=
  ereal_inf [set r | exists (K : chsType) (tau : 'End(K)),
    tau \is den1lf /\
    r = antisymmetric_transport (tensor_op rho tau)
                               (tensor_op sigma tau)].
Definition transport_qubit : chsType := 'Hs bool.
Definition maximally_mixed_qubit : 'End(transport_qubit) :=
  ((2 : R)^-1)%:C *: (\1 : 'End(transport_qubit)).
Definition qubit_stabilized_transport {H : chsType} (rho sigma : 'End(H)) : \bar R :=
  antisymmetric_transport (tensor_op rho maximally_mixed_qubit)
                          (tensor_op sigma maximally_mixed_qubit).
Definition matrix_channels_equal {H : chsType} (E F : 'QC(H)) : Prop :=
  forall rho : 'End(H), E rho = F rho.

(* IV.6 potentials act on H tensor qubit; partial trace removes that qubit.
   The factor two accounts for its normalized state I/2. *)
Definition stabilized_dual_feasible {H : chsType}
    (Y Z : 'End(tensor_space H transport_qubit)) : Prop :=
  Y \is psdlf /\ Z \is psdlf /\
  (2 : hermitian.C) *:
    (tensor_op Y (\1 : 'End(tensor_space H transport_qubit)) -
     tensor_op (\1 : 'End(tensor_space H transport_qubit)) Z) ⊑
  matrix_antisymmetric_cost (tensor_space H transport_qubit).

(* VIII.1 bounded-predicate equality encoding. For CQ implementations the
   channel is identified by forgetting final classical records, uniformly
   over every starting store. This is quantum-output channel equality; no
   equality of the retained classical output stores is asserted. *)
Definition equality_dual_feasible
    (Y Z : 'End(tensor_space Hq transport_qubit)) (n : nat) : Prop :=
  stabilized_dual_feasible Y Z /\
  (2 : hermitian.C) *: Z ⊑ n%:R *: (\1 : 'End(tensor_space Hq transport_qubit)).
Definition bounded_equivalence_pre (n : nat) : assertion :=
  embed (fun _ => n%:R *: (\1 : 'End(Hjoint)) + matrix_antisymmetric_cost Hq).
Definition bounded_equivalence_post
    (Y Z : 'End(tensor_space Hq transport_qubit)) (n : nat) : assertion :=
  split (fun _ => (@ptracef2 Hq Hq transport_qubit
      (@default_tchsType Hq transport_qubit) (@default_tchsType Hq transport_qubit)) Y)
        (fun _ => n%:R *: (\1 : 'End(Hq)) - (@ptracef2 Hq Hq transport_qubit
      (@default_tchsType Hq transport_qubit) (@default_tchsType Hq transport_qubit)) Z).
(* POPL 2020 Proposition 6.1, with AST stated to exclude the abort
   counterexample to the unqualified trace-loss formulation. The chosen basis ranges
   over all orthonormal bases of the finite memory; classical output is summed. *)
Definition uniform_quantum_output (basis : 'ONB(Hq)) (c : command) : Prop :=
  forall d, normalized d -> forall i : 'I_(dim Hq),
    event_probability (fun _ => outp (basis i) (basis i)) (run c d) =
    GRing.inv ((dim Hq)%:R : R).
(* POPL Proposition 6.1(3). Classical stores are superselection blocks:
   separation across the two runs means each joint block is a finite
   sum of positive product operators. *)
Definition separable_input (g : joint_state) : Prop :=
  forall st, exists (O : finType) (u v : O -> 'End(Hq)),
    (forall o, u o \is psdlf /\ v o \is psdlf) /\
    g st = \sum_o tensor_op (u o) (v o).

Definition bell_predicate (basis : 'ONB(Hq)) : 'End(Hjoint) :=
  let v : Hjoint := \sum_i @tenv Hq Hq (@default_tchsType Hq Hq) (basis i) (basis i) in
  (GRing.inv ((dim Hq)%:R : R))%:C *: outp v v.

(* VIII.5 at the finite-matrix interface. Each side's memory is
   Hq tensor Hq, with the second factor a reference on which the channel
   acts identically. These are concrete Hoare semantics over matrix
   couplings, not an assumption that the fixed CQ register language has
   already been instantiated with a larger reference memory. *)
Definition matrix_cost_valid {H K : chsType}
    (P : block (tensor_space H K))
    (E : 'End(H) -> 'End(H)) (F : 'End(K) -> 'End(K))
    (Q : block (tensor_space H K)) : Prop :=
  block_wf P /\ block_wf Q /\
  forall g : 'End(tensor_space H K), g \is den1lf ->
    exists out, matrix_exact (E ((@ptracef2 H H K (@default_tchsType H K) (@default_tchsType H K)) g))
                             (F ((@ptracef1 H K K (@default_tchsType H K) (@default_tchsType H K)) g)) out /\
      (block_expect Q out <= block_expect P g)%E.

Definition reference_lift (E : 'QC(Hq)) (rho : 'End(Hjoint)) : 'End(Hjoint) :=
  tensor_map E (\:1 : 'SO(Hq)) rho.
Definition diamond_matrix_pre (epsilon : R)
    : block (tensor_space Hjoint Hjoint) :=
  Block (matrix_symmetric_projection Hjoint) ((1 + epsilon)%:C *: \1).
Definition diamond_matrix_post (M : 'End(Hjoint))
    : block (tensor_space Hjoint Hjoint) :=
  block_embed (tensor_op M (\1 : 'End(Hjoint)) +
                tensor_op (\1 : 'End(Hjoint)) (\1 - M)).

(* VIII.6 at the command interface. The system/reference tensor product
   is identified unitarily with the actual program memory. Its classical
   records can be discarded: all observation effects below are constant. *)
Definition realizes_reference_channel (H : chsType)
    (U : 'FGI(tensor_space H H,Hq)) (cmd : command) (E : 'QC(H)) : Prop :=
  forall (s : store) (rho : 'End(tensor_space H H)), rho \is denlf ->
    sum (run cmd (point_state s (U \o rho \o U^A))) =
      U \o (tensor_map E (\:1 : 'SO(H)) rho) \o U^A.

Definition diamond_command_comparison
    (J : assertion -> command -> command -> assertion -> Prop)
    (c d : command) (epsilon : R) : Prop :=
  forall M : 'End(Hq), M \is obslf ->
    J (quantum_guard (fun _ => symmetric_projection) (constant (1 + epsilon))) c d
      (trace_encoding_post (fun _ => M)).

(* Classical specialization uses an actual one-dimensional Hilbert space.
   Scalar costs retain +infinity and may be signed with one uniform finite
   lower bound. No use of fine below assigns a finite meaning to +infinity;
   the infinity branch is the zero-domain extended operator. The excluded
   -infinity case is outside classical_cost_admissible. *)
Definition scalar_space : chsType := 'Hs unit.
Definition scalar_joint_space : chsType :=
  tensor_space scalar_space scalar_space.
Definition classical_state_wf {I : countType} (mu : I -> R) : Prop :=
  (forall i, 0 <= mu i) /\ summable mu /\ sum mu <= 1.
Definition classical_coupling {I J : countType}
    (mu : I -> R) (nu : J -> R) (pi : (I * J)%type -> R) : Prop :=
  classical_state_wf mu /\ classical_state_wf nu /\ classical_state_wf pi /\
  (forall i, sum (fun j => pi (i,j)) = mu i) /\
  (forall j, sum (fun i => pi (i,j)) = nu j).
Definition scalar_state {I : Type} (mu : I -> R) : I -> 'End(scalar_space) :=
  fun i => (mu i)%:C *: \1.
Definition scalar_joint {I J : Type} (pi : (I * J)%type -> R)
    : (I * J)%type -> 'End(scalar_joint_space) :=
  fun ij => (pi ij)%:C *: \1.
Definition scalar_readout {I : Type} {H : chsType} (d : I -> 'End(H)) : I -> R :=
  fun i => Re (\Tr (d i)).
Definition classical_cost_admissible {I : Type} (c : I -> \bar R) : Prop :=
  exists m : R, forall i, (m%:E <= c i)%E.
Definition classical_cost_bound {I : Type} (c : I -> \bar R) : R :=
  xget 0 [set m : R | forall i, (m%:E <= c i)%E].
Definition scalar_cost {I : Type} (c : I -> \bar R)
    : assertion.assertion I scalar_joint_space :=
  fun i => if c i == +oo%E then block_infinity
           else block_embed ((fine (c i))%:C *: \1).
Definition classical_expect {I : countType} (c : I -> \bar R) (mu : I -> R)
    : \bar R :=
  let m := classical_cost_bound c in
  ((m * sum mu)%:E + positive_esum
    (fun i => (mu i)%:E * (c i - m%:E)))%E.
Definition classical_transport {I J : countType}
    (c : (I * J)%type -> \bar R) (mu : I -> R) (nu : J -> R) : \bar R :=
  ereal_inf [set r | exists pi, classical_coupling mu nu pi /\
    r = classical_expect c pi].

(* The reference factor is an actual finite tensor factor.  This packed
   channel reuses CoqQ's tensor-channel theorem; its action is reference_lift. *)
Definition reference_channel (E : 'QC(Hq)) : 'QC(Hjoint) :=
  QChannel_Build (cptp_tens (@default_tchsType Hq Hq)
    (@default_tchsType Hq Hq) (is_cptp E) (idso_qc Hq)).

(* A finite uniform draw is pushed forward through a table. Repeated values
   receive the sum of their index weights. This realizes both the Bernoulli
   distribution and the uniform training-sample coupling. *)
Definition uniform_table_weights (I : choiceType) n (f : 'I_n.+1 -> I)
    : I -> hermitian.C :=
  (\sum_i (sunit_def (f i) ((n.+1%:R : hermitian.C)^-1) :
    {summable I -> hermitian.C}) : {summable I -> hermitian.C}).

Lemma uniform_table_summable (I : choiceType) n (f : 'I_n.+1 -> I) :
  summable (uniform_table_weights f).
Proof. by rewrite /uniform_table_weights; exact: summablefP. Qed.

HB.instance Definition _ (I : choiceType) n (f : 'I_n.+1 -> I) :=
  isSummable.Build I _ _ (uniform_table_weights f) (uniform_table_summable f).

Lemma uniform_table_positive (I : choiceType) n (f : 'I_n.+1 -> I) a :
  0 <= uniform_table_weights f a.
Proof.
rewrite /uniform_table_weights summable_sumE; apply: sumr_ge0=> i _.
change (0 <= sunit_def (f i) ((n.+1%:R : hermitian.C)^-1) a).
by rewrite /sunit_def; case: (a == f i); rewrite ?invr_ge0 ?ler0n.
Qed.

Lemma uniform_table_total (I : choiceType) n (f : 'I_n.+1 -> I) :
  sum (uniform_table_weights f) = 1.
Proof.
rewrite /uniform_table_weights summable_sum_sum.
under eq_bigr do rewrite sunit_sum.
by rewrite sumr_const card_ord -[X in X = 1]mulr_natr mulVf // pnatr_eq0.
Qed.

Lemma uniform_table_normalized (I : choiceType) n (f : 'I_n.+1 -> I) :
  `|sum (uniform_table_weights f)| = 1.
Proof. by rewrite uniform_table_total normr1. Qed.

Lemma uniform_table_sum_le1 (I : choiceType) n (f : 'I_n.+1 -> I) :
  `|sum (uniform_table_weights f)| <= 1.
Proof. by rewrite uniform_table_normalized. Qed.

HB.instance Definition _ (I : choiceType) n (f : 'I_n.+1 -> I) :=
  Summable_isVDistr.Build I R _ (uniform_table_weights f)
    (uniform_table_positive f) (uniform_table_sum_le1 f).

HB.instance Definition _ (I : choiceType) n (f : 'I_n.+1 -> I) :=
  VDistr_isNormalized.Build I R _ (uniform_table_weights f)
    (uniform_table_normalized f).

Definition uniform_table (I : choiceType) n (f : 'I_n.+1 -> I) : NDistr I :=
  uniform_table_weights f.

(* Figure 3 and Appendix F. The right-hand fresh classical bits store the
   outcomes of computational measurements on two |+> qubits. *)
Definition bern_program (x : cvar (QType QBool)) : command :=
  Random x (cst_ (uniform_table (fun i : 'I_4 => i == ord_max))).

Definition cq_fair_bit (q : wf_qreg QBool) (x : cvar (QType QBool)) : command :=
  Sequence (Initialize q (cst_ [NS of pmbasis false]))
    (Measure x q (cst_ [QM of @tmeas bool])).

Definition cq_unif_pair (q : wf_qreg (QPair QBool QBool))
    (x y : cvar (QType QBool)) : command :=
  Sequence
    (cq_fair_bit (WF_QReg (QRegAuto.valid_qreg_fst (qreg_is_valid q))) x)
    (cq_fair_bit (WF_QReg (QRegAuto.valid_qreg_snd (qreg_is_valid q))) y).

Definition bern_cq_post (x y z : cvar (QType QBool)) : assertion :=
  guard (fun st : store * store =>
    esem (var_ x) st.1 == (esem (var_ y) st.2 && esem (var_ z) st.2)) (constant 0).

(* Appendix G, finite-QNN case. The two injective tables enumerate
   equally sized datasets, agreeing except at the replaced record. *)
Definition neighboring_tables (I : eqType) n (X Y : 'I_n.+1 -> I) : Prop :=
  injective X /\ injective Y /\ exists k,
    X k != Y k /\ forall i, i != k -> X i = Y i.

Definition qnn_sample_coupling (I : choiceType) n (X Y : 'I_n.+1 -> I) :=
  uniform_table (fun i => (X i, Y i)).

Definition qnn_body {u v} (q : wf_qreg u) (t : cvar CNat) (x : cvar v) n
    (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)) : command :=
  Sequence (Random x (cst_ (uniform_table X)))
    (Sequence (Unitary q (app_ (cst_ U) (var_ x)))
      (Assign t (app_ (cst_ S) (var_ t)))).

Definition qnn_test (t : cvar CNat) (T : nat) : bexpr :=
  app_ (cst_ (fun i : nat => (i < T)%N)) (var_ t).

Definition qnn_program {u v} (q : wf_qreg u) (phi : 'NS('Ht u))
    (t : cvar CNat) (x : cvar v) T n
    (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)) : command :=
  Sequence (Initialize q (cst_ phi))
    (Sequence (Assign t (cst_ 0%N))
      (While (qnn_test t T) (qnn_body q t x X U))).

Definition qnn_post {u} (q : wf_qreg u) (P : 'FO('Ht u)) : assertion :=
  let A := liftf_lf (tf2f q q P) in split (fun _ => A) (fun _ => - A).

Definition qnn_invariant {u} (q : wf_qreg u) (P : 'FO('Ht u))
    (t : cvar CNat) (T : nat) (c : R) : assertion :=
  fun st => let i := esem (var_ t) st.1 in
    guard (fun _ : unit => (i == esem (var_ t) st.2) && (i <= T)%N)
      (fun _ => shift (((T - i)%N)%:R * 4 * c) (qnn_post q P) st) tt.

Definition qnn_stability
    (J : assertion -> command -> command -> assertion -> Prop) : Prop :=
  forall u v (q : wf_qreg u) (phi : 'NS('Ht u)) (t : cvar CNat) (x : cvar v)
    T n (X Y : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u))
    (P : 'FO('Ht u)) (c : R),
    key t != key x -> neighboring_tables X Y -> 0 <= c ->
    (forall a, opfnorm ((U a : 'End('Ht u)) - \1) <= c%:C) ->
    J (constant (4 * c * T%:R)) (qnn_program q phi t x T X U)
      (qnn_program q phi t x T Y U) (qnn_post q P).

Definition qnn_loop_step
    (J : assertion -> command -> command -> assertion -> Prop) : Prop :=
  forall u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v)
    T n (X Y : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u))
    (P : 'FO('Ht u)) (c : R),
    key t != key x -> neighboring_tables X Y -> 0 <= c ->
    (forall a, opfnorm ((U a : 'End('Ht u)) - \1) <= c%:C) ->
    let b := qnn_test t T in
    let inv := qnn_invariant q P t T c in
    J (guard (fun st => esem b st.1 && esem b st.2) inv)
      (qnn_body q t x X U) (qnn_body q t x Y U)
      (guard (fun st => esem b st.1 == esem b st.2) inv).

Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation S := (Countable.clone cmem _).

Local Lemma application_split_event_expect (A B : @unary_observable) g :
  unary_bounded A -> unary_bounded B -> state_wf g ->
  expect (split A B) g =
  (event_probability A (left g) +
  event_probability B (right g))%:E.
Proof.
move => ba bb wg;
  have[wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite (@split_pairing_statement A B g ba bb wg)
  /unary_expect /expect /unary_embed /left /right.
by rewrite (bounded_expect_statement ba wl) (bounded_expect_statement bb wr) - EFinD.
Qed.
Local Lemma application_constant_expect (r : R) (g : @joint_state) : normalized g ->
  expect (constant r) g = r%:E.
Proof.
move => ng;
  rewrite /expect (bounded_expect_statement (constant_observable_bounded _ _ r) ng.1).
change ((coupling.reward (fun _ => r%:C *: (\1 : 'End(Hjoint))) g)%:E = r%:E).
by rewrite (reward_constant r ng.1.2.1) ng.2 mulr1.
Qed.
(* ApplicationsMatrix *)

Lemma half_real : (((2 : R)^-1)%:C : C)^* = ((2 : R)^-1)%:C.
Proof.
apply: conj_Creal;
  apply/complex_realP;
  by exists ((2 : R)^-1)%R.
Qed.
Lemma half_twice : ((2 : R)^-1)%:C + ((2 : R)^-1)%:C = (1 : C).
Proof.
rewrite - rmorphD;
  congr (_%:C).
have two : (2 : R) != 0 by rewrite pnatr_eq0.
by rewrite - mulr2n - mulr_natr (mulVf two).
Qed.
Lemma involution_half_projection {U : chsType}(S : 'End(U)) :
  S^A = S -> S \o S = \1 -> (((2 : R)^-1)%:C *: (\1 + S)) \is projlf.
Proof.
move => sa ss;
  apply/projlfP;
  split.
- by rewrite adjfZ adjfD adjf1 sa half_real.
- rewrite - comp_lfunZl - comp_lfunZr scalerA comp_lfunDl !comp_lfunDr
  !comp_lfun1l !comp_lfun1r ss.
  have sumid : (\1 : 'End(U)) + S + (S + \1) = (1 + 1 : C) *: (\1 + S).
    by rewrite scalerDl !scale1r (addrC S (\1 : 'End(U))).
  rewrite sumid scalerA.
  congr (_ *: (\1 + S)).
  by rewrite - mulrA mulrDr !mulr1 half_twice mulr1.
Qed.
Lemma symmetric_formula_is_projection (H : chsType) :
  (((2 : R)^-1)%:C *: ((\1 : 'End(tensor_space H H)) + (@swapf H H (@default_tchsType H H) (@default_tchsType H H)))) \is projlf.
Proof.
apply: involution_half_projection.
- exact: swapf_adj.
- exact: swapfK.
Qed.
Lemma matrix_symmetric_projection_statement : (forall H : chsType,
  (matrix_symmetric_projection H : 'End(tensor_space H H)) =
    ((2 : R)^-1)%:C *: (\1 + matrix_swap H)).
Proof.
move => H;
  have p := symmetric_formula_is_projection H.
rewrite /matrix_symmetric_projection.
exact: (@xgetI _ (0%:VF : 'FP(tensor_space H H))
  [set D : 'FP(tensor_space H H)| (D : 'End(tensor_space H H)) =
  ((2 : R)^-1)%:C *: (\1 + @swapf H H (@default_tchsType H H)(@default_tchsType H H))]
  (ProjLf_Build p) (erefl _)).
Qed.
Lemma symmetric_projection_statement : ((symmetric_projection : 'End(Hjoint)) =
    ((2 : R)^-1)%:C *: (\1 + matrix_swap Hq)).
Proof.
exact: matrix_symmetric_projection_statement.
Qed.
Lemma matrix_antisymmetric_effect_statement : (forall H : chsType,
  matrix_antisymmetric_cost H \is obslf).
Proof.
move => H;
  apply: projlf_obs;
  apply: involution_half_projection.
- by rewrite adjfN swapf_adj.
- by rewrite comp_lfunNl comp_lfunNr opprK swapfK.
Qed.
Lemma maximally_mixed_qubit_statement : (maximally_mixed_qubit \is den1lf).
Proof.
apply/den1lfP;
  split.
- apply: psdlfZ;
    last exact: is_psdlf.
  by rewrite lecR invr_ge0.
- rewrite /maximally_mixed_qubit linearZ/= lftrace1.
  have dimq : dim transport_qubit = 2%N by rewrite /transport_qubit - ihb_dim_cast card_bool.
  by rewrite dimq mulr_natr mulr2n half_twice.
Qed.

(* ApplicationAssertionBounds *)

Lemma effect_cost (I : countType) (H : chsType) (A : I -> 'End(H)) :
  (forall i, A i \is obslf) -> nonnegative (assertion.embed A) /\ bounded (assertion.embed A).
Proof.
move => ea;
  exact: effect_embedding_statement (fun i => ObsLf_Build (ea i)).
Qed.
(* Reward assertions become costs by complementation. *)
Lemma complement_effect (I : countType) (H : chsType) (A : I -> 'End(H)) :
  (forall i, A i \is obslf) -> forall i, \1 - A i \is obslf.
Proof.
move => ea i;
  exact: (@cplmt_obs H (ObsLf_Build (ea i))).
Qed.
Lemma theory_trace_post_nonnegative M : unary_effect M ->
  nonnegative (trace_encoding_post M).
Proof.
move => em;
  apply: split_nonnegative.
- exact: (effect_cost em).1.
- exact: (effect_cost (complement_effect em)).1.
Qed.

Lemma trace_pre_nonnegative X B1 B2 :
  nonnegative (unary_embed B1) ->
  nonnegative (unary_embed B2) ->
  nonnegative (trace_encoding_pre X B1 B2).
Proof.
move => n1 n2;
  apply: guard_nonnegative;
  apply: shift_nonnegative.
- exact: ler01.
- exact: split_nonnegative n1 n2.
Qed.

Lemma bounded_pre_nonnegative n : nonnegative (bounded_equivalence_pre n).
Proof.
apply/(proj2 (embed_nonnegative _)) => st;
  apply: psdlfD.
- apply: psdlfZ;
    last exact: is_psdlf.
  exact: ler0n.
- exact: obslf_psd (matrix_antisymmetric_effect_statement _).
Qed.

Lemma bounded_post_nonnegative Y Z n : equality_dual_feasible Y Z n ->
  nonnegative (bounded_equivalence_post Y Z n).
Proof.
move => [feas zb];
  apply: split_nonnegative.
- apply/(proj2 (embed_nonnegative _)) => s;
    exact: ptrace_left_positive feas.1.
- apply/(proj2 (embed_nonnegative _)) => s.
  have diff : n%:R *: (\1 : 'End(tensor_space Hq transport_qubit)) -
      (2 : C) *: Z \is psdlf by rewrite psdlfE subv_ge0.
  have pt := ptrace_left_positive diff.
  have dimq : dim transport_qubit = 2%N.
    by rewrite /transport_qubit - ihb_dim_cast card_bool.
  have pi : (@ptracef2 Hq Hq transport_qubit _ _
    (\1 : 'End(tensor_space Hq transport_qubit))) = (2 : C) *: \1.
    by rewrite - tenf11 ptracef2_tens lftrace1 dimq.
  have pZ (a : C) (X : 'End(tensor_space Hq transport_qubit)) :
    (@ptracef2 Hq Hq transport_qubit _ _ (a *: X)) =
    a *: (@ptracef2 Hq Hq transport_qubit _ _ X).
    by rewrite linearZ.
  have pB (X W : 'End(tensor_space Hq transport_qubit)) :
    (@ptracef2 Hq Hq transport_qubit _ _ (X - W)) =
    (@ptracef2 Hq Hq transport_qubit _ _ X) -
    (@ptracef2 Hq Hq transport_qubit _ _ W).
    by rewrite linearB.
  rewrite pB !pZ pi scalerA in pt.
  have half0 : (0 : C) <= ((2 : R)^-1)%:C by rewrite lecR invr_ge0.
  have h := psdlfZ half0 pt.
  have two : ((2 : R)^-1)%:C * (2 : C) = 1.
    by rewrite mulr_natr mulr2n half_twice.
  move: h;
    by rewrite scalerBr !scalerA mulrA
    (mulrAC _ (n%:R : C) (2 : C)) two mul1r scale1r.
Qed.

Lemma theory_privacy_post_nonnegative M alpha : unary_effect M -> 0 <= alpha ->
  nonnegative (split M (fun s => alpha%:C *: (\1 - M s))).
Proof.
move => em a0;
  apply: split_nonnegative;
  first exact: (effect_cost em).1.
apply/(proj2 (embed_nonnegative _)) => s;
  apply: psdlfZ.
- by rewrite lecR.
- exact: obslf_psd (complement_effect em s).
Qed.
Lemma diamond_pre_nonnegative epsilon : 0 <= epsilon ->
  nonnegative (fun _ : unit * unit => diamond_matrix_pre epsilon).
Proof.
move => ep;
  apply: finite_part_nonnegative => i.
apply: psdlfZ;
  last exact: is_psdlf.
by rewrite lecR addr_ge0 //.
Qed.
Lemma diamond_post_nonnegative M : M \is obslf ->
  nonnegative (fun _ : unit * unit => diamond_matrix_post M).
Proof.
move => em;
  apply: finite_part_nonnegative => i;
  apply: psdlfD.
- apply: tenf_psd;
    first exact: obslf_psd em.
  exact: is_psdlf.
- apply: tenf_psd;
    first exact: is_psdlf.
  exact: obslf_psd (@cplmt_obs Hjoint (ObsLf_Build em)).
Qed.

(* ApplicationsEqualityMatrix *)

Section Matrix.
Context{H : chsType}.
Let HK := @default_tchsType H H.
Definition symmetric_coupling (rho : 'End(H)) : 'End(HK) :=
  sumoutp (eigenval rho) (fun i => @tenv H H HK (eigenvec rho i)(eigenvec rho i))
  (fun i => @tenv H H HK (eigenvec rho i)(eigenvec rho i)).
Lemma symmetric_coupling_psd (rho : 'End(H)) : rho \is psdlf -> symmetric_coupling rho \is psdlf.
Proof.
move => pr;
  rewrite /symmetric_coupling sumoutpE.
apply: psdlf_sum => i _.
have ep : (0 : C) <= eigenval rho i := @lfpred.eigenval_psd H rho pr i.
have vp : [> @tenv H H HK (eigenvec rho i)(eigenvec rho i);
  @tenv H H HK (eigenvec rho i)(eigenvec rho i) <] \is psdlf := outp_psd _.
exact (psdlfZ ep vp).
Qed.
Lemma symmetric_coupling_left (rho : 'End(H)) : rho \is psdlf ->
  @ptracef2 H H H HK HK (symmetric_coupling rho) = rho.
Proof.
move => pr;
  rewrite /symmetric_coupling sumoutpE linear_sum/=.
under eq_bigr do rewrite linearZ/= - tenf_out ptracef2_tens outp_trlf eigenvec_onb eqxx scale1r.
by rewrite - sumoutpE - (eigenP_herm (psdlf_herm pr)).
Qed.
Lemma symmetric_coupling_right (rho : 'End(H)) : rho \is psdlf ->
  @ptracef1 H H H HK HK (symmetric_coupling rho) = rho.
Proof.
move => pr;
  rewrite /symmetric_coupling sumoutpE linear_sum/=.
under eq_bigr do rewrite linearZ/= - tenf_out ptracef1_tens outp_trlf eigenvec_onb eqxx scale1r.
by rewrite - sumoutpE - (eigenP_herm (psdlf_herm pr)).
Qed.
Lemma symmetric_projector_tenv (v : H) :
  (matrix_symmetric_projection H)(@tenv H H HK v v) = @tenv H H HK v v.
Proof.
rewrite matrix_symmetric_projection_statement lfunE/= lfunE/= swapfE lfunE/= scalerDr - scalerDl half_twice scale1r.
by [].
Qed.
Lemma symmetric_coupling_supported (rho : 'End(H)) :
  matrix_symmetric_projection H \o symmetric_coupling rho \o
  matrix_symmetric_projection H = symmetric_coupling rho.
Proof.
rewrite /symmetric_coupling sumoutpE linear_sumr linear_suml.
apply: eq_bigr => i _.
change (comp_lfun (comp_lfun (matrix_symmetric_projection H)
  (eigenval rho i *: [> @tenv H H HK (eigenvec rho i)(eigenvec rho i); @tenv H H HK (eigenvec rho i)(eigenvec rho i)<]))
  (matrix_symmetric_projection H) =
  eigenval rho i *: [> @tenv H H HK (eigenvec rho i)(eigenvec rho i); @tenv H H HK (eigenvec rho i)(eigenvec rho i)<]).
rewrite - comp_lfunZr - comp_lfunZl outp_compr outp_compl hermf_adjE
  !symmetric_projector_tenv.
by [].
Qed.
Lemma swap_symmetric_left :
  @swapf H H HK HK \o matrix_symmetric_projection H =
  matrix_symmetric_projection H.
Proof.
rewrite matrix_symmetric_projection_statement - comp_lfunZr comp_lfunDr comp_lfun1r swapfK.
by rewrite addrC.
Qed.
Lemma swap_symmetric_right :
  matrix_symmetric_projection H \o @swapf H H HK HK =
  matrix_symmetric_projection H.
Proof.
rewrite matrix_symmetric_projection_statement - comp_lfunZl comp_lfunDl comp_lfun1l swapfK.
by rewrite addrC.
Qed.
Lemma symmetric_support_marginals (X : 'End(HK)) :
  matrix_symmetric_projection H \o X \o
  matrix_symmetric_projection H = X ->
  @ptracef2 H H H HK HK X = @ptracef1 H H H HK HK X.
Proof.
move => supp.
have sw : swapf \o X \o swapf = X.
  rewrite - {1}[X]supp !comp_lfunA swap_symmetric_left.
  rewrite - comp_lfunA swap_symmetric_right;
  exact: supp.
by rewrite (@ptracef1E2 H H H HK HK HK HK X) sw.
Qed.
End Matrix.

(* ApplicationsEquality *)

Section CQEquality.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Definition diagonal_embed (s : S) : S * S := (s, s).
Definition diagonal_decode (st : S * S) : option S := if st.1 == st.2 then Some st.1 else None.
Lemma diagonal_decodeK : pcancel diagonal_embed diagonal_decode.
Proof.
by move => s;
  rewrite /diagonal_embed /diagonal_decode eqxx.
Qed.
Lemma diagonal_embedK : ocancel diagonal_decode diagonal_embed.
Proof.
move => [s t];
  rewrite /diagonal_decode /=;
  case: eqP => eq /=.
- move: eq => /=eq;
    by rewrite /diagonal_embed /= eq.
- by [].
Qed.
Definition equality_coupling (d : unary_state) : joint_state :=
  fun st => if st.1 == st.2 then symmetric_coupling (d st.1) else 0.
Lemma equality_coupling_positive d : state_wf d -> forall st, equality_coupling d st \is psdlf.
Proof.
move => wd[s t];
  rewrite /equality_coupling;
  case: eqP => [eq|neq].
- exact: symmetric_coupling_psd (wd.1 s).
- exact: (@gef0_psd HK (0 : 'End(HK))(lexx _)).
Qed.
Lemma equality_coupling_diagonal d s : equality_coupling d (diagonal_embed s) = symmetric_coupling (d s).
Proof.
by rewrite /equality_coupling /diagonal_embed eqxx.
Qed.
Lemma equality_coupling_zero d st : diagonal_decode st = None -> equality_coupling d st = 0.
Proof.
by case: st => s t;
  rewrite /diagonal_decode /equality_coupling;
  case: eqP.
Qed.
Lemma equality_coupling_summable d : state_wf d -> summable (equality_coupling d).
Proof.
move => wd.
apply/(reindex_summableP diagonal_decodeK diagonal_embedK (equality_coupling_zero d)).
apply: (summable_norm_dom wd.2.1) => s.
rewrite /comp equality_coupling_diagonal !psd_trfnorm ?symmetric_coupling_psd ?wd.1//.
by rewrite trlf_ptrace2f symmetric_coupling_left ?wd.1.
Qed.
Lemma equality_coupling_left d : state_wf d -> left (equality_coupling d) = d.
Proof.
move => wd;
  apply/funext => s.
rewrite /left /marginal_left.
have hs t : t \notin [fset s]%fset -> @ptracef2 H H H HK HK (equality_coupling d (s, t)) = 0.
  move => nt;
  move: nt;
  rewrite in_fset1 => ts.
  by rewrite /equality_coupling eq_sym (negbTE ts) linear0.
by rewrite (fin_supp_sum hs) psum1 /equality_coupling eqxx symmetric_coupling_left ?wd.1.
Qed.
Lemma equality_coupling_right d : state_wf d -> right (equality_coupling d) = d.
Proof.
move => wd;
  apply/funext => s.
rewrite /right /marginal_right.
have hs t : t \notin [fset s]%fset -> @ptracef1 H H H HK HK (equality_coupling d (t, s)) = 0.
  move => nt;
  move: nt;
  rewrite in_fset1 => ts.
  by rewrite /equality_coupling (negbTE ts) linear0.
by rewrite (fin_supp_sum hs) psum1 /equality_coupling eqxx symmetric_coupling_right ?wd.1.
Qed.
Lemma equality_coupling_wf d : state_wf d -> state_wf (equality_coupling d).
Proof.
move => wd;
  split;
  first exact: equality_coupling_positive.
split;
  first exact: equality_coupling_summable.
have lm := @left_marginal_mass S S H H (equality_coupling d)
  (equality_coupling_positive wd)(equality_coupling_summable wd).
rewrite - lm.
change (mass (left (equality_coupling d)) <= 1).
by rewrite equality_coupling_left//;
  exact: wd.2.2.
Qed.
Lemma equality_coupling_supported d : supported equality_predicate (equality_coupling d).
Proof.
move => [s t];
  rewrite /equality_predicate /equality_coupling;
  case: eqP => [eq|neq].
- exact: symmetric_coupling_supported.
- by rewrite !comp_lfun0r.
Qed.
Lemma supported_equality_marginals (g : joint_state) :
  supported equality_predicate g -> left g = right g.
Proof.
move => supp.
have off (s t : S) : s != t -> g (s, t) = 0.
  move => ne;
  have su := supp (s, t).
  symmetry;
  move: su;
  by rewrite /equality_predicate (negbTE ne) comp_lfun0r.
apply/funext => s.
rewrite /left /right /marginal_left /marginal_right.
have sl : sum (fun t => @ptracef2 H H H HK HK (g (s, t))) = @ptracef2 H H H HK HK (g (s, s)).
  have hs t : t \notin [fset s]%fset -> @ptracef2 H H H HK HK (g (s, t)) = 0.
  move => nt;
  move: nt;
  rewrite in_fset1 => ts.
  by rewrite (off s t) ?linear0//;
  rewrite eq_sym.
  by rewrite (fin_supp_sum hs) psum1.
have sr : sum (fun t => @ptracef1 H H H HK HK (g (t, s))) = @ptracef1 H H H HK HK (g (s, s)).
  have hs t : t \notin [fset s]%fset -> @ptracef1 H H H HK HK (g (t, s)) = 0.
  move => nt;
  move: nt;
  rewrite in_fset1 => ts;
  by rewrite (off t s ts) linear0.
  by rewrite (fin_supp_sum hs) psum1.
rewrite sl sr;
  apply: symmetric_support_marginals.
move: (supp (s, s));
  by rewrite /equality_predicate eqxx.
Qed.
Lemma equality_lifting_statement : (forall d e,
  state_wf d -> state_wf e ->
  (related equality_predicate d e <-> d = e)).
Proof.
move => d e wd we;
  split.
- move => [g [ec su]].
  have ml := ec.2.2.2.1;
    have mr := ec.2.2.2.2.
  by rewrite - ml - mr;
    exact: supported_equality_marginals su.
- move => <- ;
    exists(equality_coupling d);
    split.
  + split;
      first exact: wd.
    split;
      first exact: wd.
    split;
      first exact: equality_coupling_wf.
    split;
      [exact: equality_coupling_left|exact: equality_coupling_right].
  + exact: equality_coupling_supported.
Qed.
Lemma optimalTransport_program_equivalence : (forall c1 c2,
  ast c1 -> ast c2 ->
  (programs_equal c1 c2 <-> projective_valid equality_predicate c1 c2 equality_predicate)).
Proof.
move => c1 c2 ac1 ac2;
  split.
- move => eqrun g wg su.
  have[wl wr] := @marginals_wf_statement S S H H g wg.
  have me := supported_equality_marginals su.
  have wrun := @run_preserves_state_statement c1 _ wl.
  have same : run c1 (left g) = run c2 (right g).
    rewrite - me;
    exact: eqrun _ wl.
  exists(equality_coupling (run c1 (left g)));
    split.
  + split;
      first exact: wrun.
    split;
      first by rewrite - same.
    split;
      first exact: equality_coupling_wf.
    split;
      first exact: equality_coupling_left.
    change (right (equality_coupling (run c1 (left g))) = run c2 (right g)).
    by rewrite equality_coupling_right// same.
  + exact: equality_coupling_supported.
- move => valid d wd.
  have eg := equality_coupling_wf wd.
  have[output[ew sup]] := valid (equality_coupling d) eg (equality_coupling_supported d).
  have oe := supported_equality_marginals sup.
  have ml : left output = run c1 (left (equality_coupling d)) := ew.2.2.2.1.
  have mr : right output = run c2 (right (equality_coupling d)) := ew.2.2.2.2.
  by rewrite ml mr !equality_coupling_left// !equality_coupling_right// in oe.
Qed.
End CQEquality.

(* ApplicationEmbeddings *)

Lemma program_equivalence : (forall c1 c2,
  ast c1 -> ast c2 ->
  (programs_equal c1 c2 <->
    valid_partial (projective equality_predicate) c1 c2
      (projective equality_predicate))).
Proof.
move => c1 c2 ac1 ac2.
have base := @optimalTransport_program_equivalence c1 c2 ac1 ac2.
have emb := @projective_extended_embedding_statement
  equality_predicate equality_predicate c1 c2 ac1 ac2.
split.
- move => h;
    exact: (proj1 emb (proj1 base h)).2.2.
- move => h;
    apply: (proj2 base);
    apply: (proj2 emb);
    split => //;
    by split.
Qed.

(* PrivacyApplications *)

Lemma theory_nonnegative_observable_scale_bounded (I : countType) (H : chsType)
  (A : I -> 'End(H)) (a : R) : 0 <= a ->
  bounded (assertion.embed A) ->
  bounded (assertion.embed (fun i => a%:C *: A i)).
Proof.
move => a0 [wf[M[m0 bd]]];
  split.
- move => i;
    split;
    last by[].
  have ar : (a%:C : C) \is Num.real by apply/complex_realP;
    exists a.
  by apply/hermlfP;
    rewrite adjfZ (conj_Creal ar) (hermlfP _ (wf i).1).
- exists (a * M);
    split;
    first exact: mulr_ge0 a0 m0.
  move => i;
    have ac : (0 : C) <= a%:C by rewrite lecR.
  have lo := lev_wpscale2l ac (bd i).1.
  have hi := lev_wpscale2l ac (bd i).2.
  split.
  + by move: lo;
      rewrite scalerA mulrN - rmorphM.
  + by move: hi;
      rewrite scalerA - rmorphM.
Qed.
Lemma theory_event_scale (I : countType) (H : chsType) (A : I -> 'End(H))
  (d : I -> 'End(H)) (a : R) :
  bounded (assertion.embed A) -> state_wf d ->
  coupling.reward (fun i => a%:C *: A i) d = a * coupling.reward A d.
Proof.
move => ba wd;
  have st := bounded_trace_summable ba wd.1 wd.2.1.
rewrite /coupling.reward.
have ef : (fun i => \Tr((a%:C *: A i) \o d i)) = a%:C *: Summable.build st.
  by apply/funext => i;
  rewrite summableE - comp_lfunZl linearZ.
rewrite ef summable_sumZ.
case: (sum (fun i => \Tr(A i \o d i))) => x y /=.
by rewrite mul0r subr0.
Qed.
Lemma theory_affine_event_ineq (x y alpha delta : R) :
  (x + alpha * (1 - y) <= alpha + delta) = (x <= alpha * y + delta).
Proof.
have eq : (x + alpha * (1 - y)) - (alpha + delta) = x - (alpha * y + delta) by ring.
by rewrite - [x + alpha * (1 - y) <= alpha + delta]subr_le0
  - [x <= alpha * y + delta]subr_le0 eq.
Qed.

Section Model.
Local Notation store := ((Countable.clone cmem _)).
Lemma theory_event_complement (M : @unary_observable) d :
  unary_effect M -> state_wf d ->
  event_probability (fun s => \1 - M s) d = mass d - event_probability M d.
Proof.
exact: complement_reward.
Qed.
Lemma theory_event_scale_model (A : @unary_observable) d a :
  unary_bounded A -> state_wf d ->
  event_probability (fun s => a%:C *: A s) d = a * event_probability A d.
Proof.
exact: theory_event_scale.
Qed.

Lemma theory_constant_admissible (r : R) : @admissible
  [the countType of (store * store)%type] Hjoint (constant r).
Proof.
exact: admissible_bounded_statement (constant_observable_bounded _ _ r).
Qed.
Lemma quantum_guard_application_constant_expect (X : @projective_assertion)
  (r : R) (g : @joint_state) : normalized g ->
  expect (quantum_guard X (constant r)) g =
  (expect (projective X) g + r%:E)%E.
Proof.
move => ng.
change (assertion.expect (add (projective X)
  (constant r)) g =
  (assertion.expect (projective X) g + r%:E)%E).
have cr : assertion.expect (constant r) g = r%:E := application_constant_expect r ng.
by rewrite (expect_add_statement
  (admissible_nonnegative_statement (projective_admissible_statement X)) (theory_constant_admissible r) ng.1) cr.
Qed.
(* This is the repaired adjacency condition on the two input marginals,
   not the erroneous projector characterization of VIII.15. *)
Lemma privacy_adjacency_encoding_statement : (forall Adj alpha delta c,
  1 <= alpha -> 0 <= delta -> ast c ->
  (privacy Adj alpha delta c <-> privacy_judgments Adj alpha delta c)).
Proof.
move => Adj alpha delta c al1 de0 ac.
have al0 : 0 <= alpha := le_trans ler01 al1.
have effects M (em : @unary_effect M) :
  unary_bounded M /\
  unary_bounded (fun s => alpha%:C *: (\1 - M s)).
  split;
  first exact: (relational_judgment.effect_cost em).2.
  exact: theory_nonnegative_observable_scale_bounded al0 (relational_judgment.effect_cost (relational_judgment.complement_effect em)).2.
have pair M (em : @unary_effect M) g (wg : state_wf g) :
  expect (split M (fun s => alpha%:C *: (\1 - M s))) g =
    (event_probability M (left g) + alpha * (mass g -
      event_probability M (right g)))%:E.
  have[ba bb] := effects M em.
  rewrite (application_split_event_expect ba bb wg).
  have[wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
  rewrite (@theory_event_scale_model (fun s => \1 - M s) (right g)
    alpha (relational_judgment.effect_cost (relational_judgment.complement_effect em)).2 wr).
  rewrite (theory_event_complement em wr).
  by rewrite (right_marginal_mass wg.1 wg.2.1).
split.
- move => priv M em g ng adj.
  have[out ew] := normalized_output_witness ac ac ng.
  have no := exact_witness_normalized ac ac ng ew.
  exists out;
    split;
    first exact: ew.
  rewrite (pair M em out no.1) (application_constant_expect _ ng) no.2 lee_fin.
  have[nl nr] := normalized_marginals ng.
  have h := priv _ _ nl nr adj M em.
  rewrite /left /right ew.2.2.2.1 ew.2.2.2.2.
  rewrite theory_affine_event_ineq;
    exact: h.
- move => jud d e nd ne adj M em.
  pose g := product_coupling d e.
  have eg := product_coupling_statement nd.1 ne.1 (eq_trans nd.2 (esym ne.2)).
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    by rewrite - (left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1) eg.2.2.2.1 nd.2.
  have ad : Adj (left g) (right g).
    by rewrite /left /right eg.2.2.2.1 eg.2.2.2.2.
  have[out[ew h]] := jud M em g ng ad.
  have no := exact_witness_normalized ac ac ng ew.
  rewrite (pair M em out no.1) (application_constant_expect _ ng) no.2 lee_fin in h.
  rewrite /left /right ew.2.2.2.1 ew.2.2.2.2 in h.
  rewrite /left /right eg.2.2.2.1 eg.2.2.2.2 in h.
  by move: h;
    rewrite theory_affine_event_ineq.
Qed.
End Model.

(* MatrixTransportBase *)

Section Matrix.
Context{H : chsType}.
Let HK := @default_tchsType H H.
Lemma matrix_exact_closed (rho sigma : 'End(H)) :
  closed[set X : 'End(HK)|matrix_exact rho sigma X].
Proof.
have eqs : [set X : 'End(HK)|matrix_exact rho sigma X] =
  [set X : 'End(HK)|X \is denlf] `&`
  ((@ptracef2 H H H HK HK) @^-1` [set rho] `&`
  (@ptracef1 H H H HK HK) @^-1` [set sigma]).
  by apply/funext => X;
  rewrite propeqE;
  split => [[p[l r]]|[p[l r]]];
  split => //;
  split.
rewrite eqs;
  apply: closedI;
  first exact: closed_denlf.
apply: closedI.
- apply: closed_comp;
    first by move => X _;
    exact: ptracef2_continuous.
  apply: closed1;
    exact: norm_hausdorff.
- apply: closed_comp;
    first by move => X _;
    exact: ptracef1_continuous.
  apply: closed1;
    exact: norm_hausdorff.
Qed.
Lemma matrix_exact_compact (rho sigma : 'End(H)) :
  compact[set X : 'End(HK)|matrix_exact rho sigma X].
Proof.
apply: (subclosed_compact _ (@compact_density_blocks H H));
  first exact: matrix_exact_closed.
by move => X [p _].
Qed.
Lemma matrix_exact_nonempty (rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf ->
  [set X : 'End(HK)|matrix_exact rho sigma X]!=set0.
Proof.
move => pr ps;
  exists(tensor_op rho sigma);
  split.
- apply: den1lf_den;
    exact: tenf_den1 pr ps.
- split.
  + by rewrite ptracef2_tens (den1lf_trlf ps) scale1r.
  + by rewrite ptracef1_tens (den1lf_trlf pr) scale1r.
Qed.
Lemma matrix_transport_attained (Q : 'End(HK))(rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf ->
  exists X, matrix_exact rho sigma X /\
  matrix_transport Q rho sigma =
  (Re (\Tr(Q \o X)))%:E.
Proof.
move => pr ps.
pose A := [set X : 'End(HK)|matrix_exact rho sigma X].
pose f (X : 'End(HK)) := Re (\Tr(Q \o X)).
have cf : continuous f.
  apply/continuous_comp_simp;
  last exact: re_continuous.
  apply/continuous_comp_simp;
  last exact: trlf_continuous.
  apply: linear_continuousP => a x y;
  by rewrite comp_lfunDr - comp_lfunZr.
have wcf : {within A, continuous f}.
  exact: continuous_subspaceT cf.
have[x ax minx] := @compact_EVT_min [the topologicalType of 'End(HK)] R f A
  (matrix_exact_nonempty pr ps)(@matrix_exact_compact rho sigma) wcf.
have axp : matrix_exact rho sigma x by move: ax;
  rewrite inE.
exists x;
  split;
  first exact: axp.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- apply: ereal_inf_lbound;
    exists x;
    split;
    first exact: axp.
  by [].
- apply/ereal_infP => r[y[ay -> ]].
  rewrite lee_fin;
    apply: minx;
    by rewrite inE.
Qed.
End Matrix.

(* ApplicationsMatrixTransport *)

Section Matrix.
Context{H : chsType}.
Let HK := @default_tchsType H H.
Lemma antisymmetric_complement :
  matrix_antisymmetric_cost H =
  cplmt (matrix_symmetric_projection H).
Proof.
rewrite /cplmt matrix_symmetric_projection_statement /matrix_antisymmetric_cost scalerBr scalerDr.
have one : ((2 : R)^-1)%:C *: (\1 : 'End(HK)) + ((2 : R)^-1)%:C *: (\1 : 'End(HK)) = \1.
  by rewrite - scalerDl half_twice scale1r.
have alg (u v w : 'End(HK)) : u + u = w -> u - v = w - (u + v).
  move => <- ;
  by rewrite opprD !addrA addrK.
exact: alg one.
Qed.
Lemma antisymmetric_transport_nonnegative (rho sigma : 'End(H)) :
  (0 <= antisymmetric_transport rho sigma)%E.
Proof.
apply/ereal_infP => r[X[[dx[ml mr]] -> ]].
rewrite lee_fin.
have cost0 : 0%:VF ⊑ matrix_antisymmetric_cost H.
  exact: psdlf_ge0 (obslf_psd (matrix_antisymmetric_effect_statement H)).
have tx := trlfM_ge0 cost0 (psdlf_ge0 (denlf_psd dx)).
by move: tx;
  rewrite lecE/= => /andP[].
Qed.
Lemma antisymmetric_zero_equality_at (rho sigma : 'End(H)) : rho \is den1lf -> sigma \is den1lf ->
  (antisymmetric_transport rho sigma = 0%E <-> rho = sigma).
Proof.
move => pr ps;
  split.
- move => eqzero.
  have[X[ex val]] := @matrix_transport_attained H (matrix_antisymmetric_cost H) rho sigma pr ps.
  have tracezero : Re (\Tr(matrix_antisymmetric_cost H \o X)) = 0.
    apply: EFin_inj.
    change (matrix_transport (matrix_antisymmetric_cost H) rho sigma = 0%E) in eqzero.
    by rewrite - val eqzero.
  have sup : matrix_symmetric_projection H \o X \o
    matrix_symmetric_projection H = X.
    apply: (@projector_complement_trace_zero HK (matrix_symmetric_projection H) X (denlf_psd ex.1)).1.
    by rewrite - antisymmetric_complement.
  by rewrite - ex.2.1 - ex.2.2;
    exact: symmetric_support_marginals sup.
- move => <- ;
    apply/eqP;
    rewrite eq_le;
    apply/andP;
    split;
    last exact: antisymmetric_transport_nonnegative.
  apply: (le_trans (y := (Re (\Tr(matrix_antisymmetric_cost H \o symmetric_coupling rho)))%:E)).
  + apply: ereal_inf_lbound;
      exists(symmetric_coupling rho);
      split;
      last by [].
    split.
    * apply/denlfP;
        split;
        first exact: symmetric_coupling_psd (den1lf_psd pr).
      rewrite trlf_ptrace2f (symmetric_coupling_left (den1lf_psd pr)) (den1lf_trlf pr).
      exact: lexx.
    * split;
        [exact: symmetric_coupling_left (den1lf_psd pr)|exact: symmetric_coupling_right (den1lf_psd pr)].
  + rewrite lee_fin.
    have tz : Re (\Tr(cplmt (matrix_symmetric_projection H) \o symmetric_coupling rho)) = 0.
      apply: (@projector_complement_trace_zero HK (matrix_symmetric_projection H) (symmetric_coupling rho) (symmetric_coupling_psd (den1lf_psd pr))).2.
      exact: symmetric_coupling_supported.
    by rewrite antisymmetric_complement tz.
Qed.
End Matrix.

Lemma antisymmetric_zero_equality_statement : (forall (H : chsType)
  (rho sigma : 'End(H)), rho \is den1lf -> sigma \is den1lf ->
  (antisymmetric_transport rho sigma = 0%E <-> rho = sigma)).
Proof.
move => H rho sigma pr ps;
  exact: (@antisymmetric_zero_equality_at H rho sigma pr ps).
Qed.

(* TensorParity *)

Section SwapTrace.
Context{H : chsType}.
Let HH := @default_tchsType H H.
Lemma ptrace2_swap : @ptracef2 H H H HH HH (@swapf H H HH HH) = \1.
Proof.
rewrite swapf.unlock !linear_sum/=.
transitivity (\sum_(i < dim H) [>(hermeb i : H); (hermeb i : H)<]);
  last exact: sumonb_out.
apply: eq_bigr => i _.
rewrite linear_sum/=.
under eq_bigr do rewrite ptracef2_outp onb_dot.
rewrite (bigD1 i)//= eqxx scale1r.
rewrite big1 => [j/negPf nj|];
  first by rewrite nj scale0r.
by rewrite addr0.
Qed.
Lemma ptrace1_swap : @ptracef1 H H H HH HH (@swapf H H HH HH) = \1.
Proof.
by rewrite (@ptracef1E2 H H H HH HH HH HH) swapfK comp_lfun1l ptrace2_swap.
Qed.
Lemma trace_swap : \Tr(@swapf H H HH HH) = (dim H)%:R.
Proof.
by rewrite trlf_ptrace2f ptrace2_swap lftrace1.
Qed.
Lemma ptrace2_symmetric :
  @ptracef2 H H H HH HH (matrix_symmetric_projection H) =
  ((2 : R)^-1)%:C *: (((dim H)%:R + 1) *: (\1 : 'End(H))).
Proof.
rewrite matrix_symmetric_projection_statement linearZ/= linearD/= ptrace2_swap.
rewrite - (@tenf11 H H HH) ptracef2_tens lftrace1.
by rewrite scalerDl scale1r.
Qed.
Lemma ptrace2_antisymmetric :
  @ptracef2 H H H HH HH (matrix_antisymmetric_cost H) =
  ((2 : R)^-1)%:C *: (((dim H)%:R - 1) *: (\1 : 'End(H))).
Proof.
rewrite /matrix_antisymmetric_cost linearZ/= linearB/= ptrace2_swap.
rewrite - (@tenf11 H H HH) ptracef2_tens lftrace1.
by rewrite scalerBl scale1r.
Qed.
End SwapTrace.

Definition qubit_even : 'End(tensor_space transport_qubit transport_qubit) :=
  ((3 : R)^-1)%:C *: (matrix_symmetric_projection transport_qubit : 'End(tensor_space transport_qubit transport_qubit)).
Definition qubit_odd : 'End(tensor_space transport_qubit transport_qubit) :=
  matrix_antisymmetric_cost transport_qubit.
Lemma qubit_dim : dim transport_qubit = 2%N.
Proof.
by rewrite /transport_qubit - ihb_dim_cast card_bool.
Qed.
Lemma qubit_even_psd : qubit_even \is psdlf.
Proof.
apply: psdlfZ;
  last exact: is_psdlf.
by rewrite lecR invr_ge0.
Qed.
Lemma qubit_odd_psd : qubit_odd \is psdlf.
Proof.
exact: obslf_psd (matrix_antisymmetric_effect_statement _).
Qed.
Lemma qubit_even_left :
  @ptracef2 transport_qubit transport_qubit transport_qubit
  (@default_tchsType transport_qubit transport_qubit)
  (@default_tchsType transport_qubit transport_qubit) qubit_even =
  maximally_mixed_qubit.
Proof.
rewrite /qubit_even linearZ/= ptrace2_symmetric qubit_dim !scalerA.
congr (_ *: (_ : 'End(transport_qubit))).
have three : (2 + 1 : C) = (3 : R)%:C by rewrite rmorph_nat;
  ring.
have threen : (3 : R) != 0 by rewrite pnatr_eq0.
by rewrite three mulrAC - rmorphM (mulVf threen) rmorph1 mul1r.
Qed.
Lemma qubit_odd_left :
  @ptracef2 transport_qubit transport_qubit transport_qubit
  (@default_tchsType transport_qubit transport_qubit)
  (@default_tchsType transport_qubit transport_qubit) qubit_odd =
  maximally_mixed_qubit.
Proof.
rewrite /qubit_odd ptrace2_antisymmetric qubit_dim scalerA.
congr (_ *: (_ : 'End(transport_qubit))).
have twone : (2 - 1 : C) = 1 by ring.
by rewrite twone mulr1.
Qed.
Lemma qubit_odd_right :
  @ptracef1 transport_qubit transport_qubit transport_qubit
  (@default_tchsType transport_qubit transport_qubit)
  (@default_tchsType transport_qubit transport_qubit) qubit_odd =
  maximally_mixed_qubit.
Proof.
rewrite (@ptracef1E2 transport_qubit transport_qubit transport_qubit (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit)).
have sw : (@swapf transport_qubit transport_qubit (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit)) \o qubit_odd \o swapf = qubit_odd.
  rewrite /qubit_odd antisymmetric_complement /cplmt comp_lfunDr comp_lfunNr comp_lfun1r.
  by rewrite comp_lfunDl comp_lfunNl swapfK
  (@swap_symmetric_left transport_qubit)
  (@swap_symmetric_right transport_qubit).
by rewrite sw qubit_odd_left.
Qed.
Lemma qubit_even_right :
  @ptracef1 transport_qubit transport_qubit transport_qubit
  (@default_tchsType transport_qubit transport_qubit)
  (@default_tchsType transport_qubit transport_qubit) qubit_even =
  maximally_mixed_qubit.
Proof.
rewrite (@ptracef1E2 transport_qubit transport_qubit transport_qubit (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit)).
have sw : (@swapf transport_qubit transport_qubit (@default_tchsType transport_qubit transport_qubit) (@default_tchsType transport_qubit transport_qubit)) \o qubit_even \o swapf = qubit_even.
  rewrite /qubit_even - comp_lfunZr - comp_lfunZl.
  by rewrite
  (@swap_symmetric_left transport_qubit)
  (@swap_symmetric_right transport_qubit).
by rewrite sw qubit_even_left.
Qed.
Lemma qubit_even_den1 : qubit_even \is den1lf.
Proof.
apply/den1lfP;
  split;
  first exact: qubit_even_psd.
by rewrite trlf_ptrace2f qubit_even_left den1lf_trlf ?maximally_mixed_qubit_statement.
Qed.
Lemma qubit_odd_den1 : qubit_odd \is den1lf.
Proof.
apply/den1lfP;
  split;
  first exact: qubit_odd_psd.
by rewrite trlf_ptrace2f qubit_odd_left den1lf_trlf ?maximally_mixed_qubit_statement.
Qed.
Lemma qubit_even_antisymmetric_cost :
  matrix_antisymmetric_cost transport_qubit \o qubit_even = 0.
Proof.
rewrite /qubit_even antisymmetric_complement - comp_lfunZr projf_cplmtMl scaler0.
by [].
Qed.
Lemma qubit_odd_antisymmetric_cost :
  matrix_antisymmetric_cost transport_qubit \o qubit_odd = qubit_odd.
Proof.
by rewrite /qubit_odd antisymmetric_complement projf_idem.
Qed.
Lemma qubit_even_symmetric_cost :
  (matrix_symmetric_projection transport_qubit) \o qubit_even = qubit_even.
Proof.
by rewrite /qubit_even - comp_lfunZr projf_idem.
Qed.
Lemma qubit_odd_symmetric_cost :
  (matrix_symmetric_projection transport_qubit) \o qubit_odd = 0.
Proof.
by rewrite /qubit_odd antisymmetric_complement projf_cplmtMr.
Qed.

(* AuxiliaryPinching *)

Lemma tensor_pair_trace {U V : chsType}{UV : U ⊗ V}
  (A X : 'End(U))(B Y : 'End(V)) :
  \Tr((@tenf U U V V UV UV A B) \o (@tenf U U V V UV UV X Y)) =
  \Tr(A \o X) * \Tr(B \o Y).
Proof.
rewrite (@tenf_comp U U U V V V UV UV UV).
exact: (@tenf_trlf U V UV (A \o X)(B \o Y)).
Qed.
Lemma tensor_parity_states_cost {U V : chsType}{UV : U ⊗ V}
  (A C X Y : 'End(U))(B D P Q : 'End(V)) :
  B \o P = P -> B \o Q = 0 -> D \o P = 0 -> D \o Q = Q -> \Tr P = 1 -> \Tr Q = 1 ->
  \Tr(((@tenf U U V V UV UV A B) + (@tenf U U V V UV UV C D)) \o
  ((@tenf U U V V UV UV X P) + (@tenf U U V V UV UV Y Q))) =
  \Tr(A \o X) + \Tr(C \o Y).
Proof.
move => bp bq dp dq tp tq.
rewrite comp_lfunDl !comp_lfunDr !linearD/=.
rewrite (@tensor_pair_trace U V UV A X B P)
  (@tensor_pair_trace U V UV A Y B Q)
  (@tensor_pair_trace U V UV C X D P)
  (@tensor_pair_trace U V UV C Y D Q).
by rewrite bp bq dp dq !linear0 tp tq !mulr0 !mulr1 addr0 add0r.
Qed.

Section Parts.
Context{H K : chsType}.
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Let T := @default_tchsType HH KK.
Definition parity_part (P : 'FP(KK))(W : 'End(T)) : 'End(HH) :=
  @ptracef2 HH HH KK T T
  ((@tenf HH HH KK KK T T \1 (P : 'End(KK))) \o W \o
  (@tenf HH HH KK KK T T \1 (P : 'End(KK)))).
Definition even_part (W : 'End(T)) := parity_part (matrix_symmetric_projection K)W.
Definition odd_part (W : 'End(T)) := parity_part (cplmt (matrix_symmetric_projection K))W.
Lemma parity_part_psd (P : 'FP(KK))(W : 'End(T)) :
  W \is psdlf -> parity_part P W \is psdlf.
Proof.
move => pw;
  apply: ptrace_left_positive.
rewrite psdlfE.
have f := @gef0_formfV T T W (@tenf HH HH KK KK T T \1 (P : 'End(KK))) (psdlf_ge0 pw).
by move: f;
  rewrite tenf_adj adjf1 (hermlf_adjE (is_hermlf P)).
Qed.
Lemma parity_parts_sum (W : 'End(T)) :
  even_part W + odd_part W = @ptracef2 HH HH KK T T W.
Proof.
rewrite /even_part /odd_part /parity_part - linearD.
exact: tensor_support.ptrace2_discarded_pinch.
Qed.
Lemma parity_cost_split (W : 'End(T)) :
  \Tr(((@tenf HH HH KK KK T T (matrix_antisymmetric_cost H)
  (matrix_symmetric_projection K)) +
  (@tenf HH HH KK KK T T (matrix_symmetric_projection H)
  (matrix_antisymmetric_cost K))) \o W) =
  \Tr((matrix_antisymmetric_cost H) \o even_part W) +
  \Tr((matrix_symmetric_projection H) \o odd_part W).
Proof.
rewrite comp_lfunDl linearD/= /even_part /odd_part /parity_part !tensor_support.ptrace2_projected_pairing.
rewrite (antisymmetric_complement (H := K)).
reflexivity.
Qed.
End Parts.

Section Rebuild.
Context {H : chsType}.
Let HH := @default_tchsType H H.
Let Q := transport_qubit.
Let QQ := @default_tchsType Q Q.
Let T := @default_tchsType HH QQ.
Definition qubit_rebuild (X Y : 'End(HH)) : 'End(T) :=
  (@tenf HH HH QQ QQ T T X qubit_even) + (@tenf HH HH QQ QQ T T Y qubit_odd).
Lemma qubit_rebuild_psd (X Y : 'End(HH)) : X \is psdlf -> Y \is psdlf -> qubit_rebuild X Y \is psdlf.
Proof.
move => px py;
  apply: psdlfD;
  [exact: tenf_psd px qubit_even_psd|exact: tenf_psd py qubit_odd_psd].
Qed.
Lemma qubit_rebuild_trace (X Y : 'End(HH)) :
  \Tr(qubit_rebuild X Y) = \Tr X + \Tr Y.
Proof.
by rewrite /qubit_rebuild linearD/= !tenf_trlf (den1lf_trlf qubit_even_den1) (den1lf_trlf qubit_odd_den1) !mulr1.
Qed.
Lemma qubit_rebuild_retained (X Y : 'End(HH)) :
  @ptracef2 HH HH QQ T T (qubit_rebuild X Y) = X + Y.
Proof.
by rewrite /qubit_rebuild linearD/= !ptracef2_tens (den1lf_trlf qubit_even_den1) (den1lf_trlf qubit_odd_den1) !scale1r.
Qed.
Lemma qubit_rebuild_parity_cost (X Y : 'End(HH)) :
  \Tr(((@tenf HH HH QQ QQ T T (matrix_antisymmetric_cost H)
  (matrix_symmetric_projection Q)) +
  (@tenf HH HH QQ QQ T T (matrix_symmetric_projection H)
  (matrix_antisymmetric_cost Q))) \o qubit_rebuild X Y) =
  \Tr((matrix_antisymmetric_cost H) \o X) +
  \Tr((matrix_symmetric_projection H) \o Y).
Proof.
rewrite /qubit_rebuild.
exact: (@tensor_parity_states_cost HH QQ T
  (matrix_antisymmetric_cost H)
  (matrix_symmetric_projection H) X Y
  (matrix_symmetric_projection Q)
  (matrix_antisymmetric_cost Q) qubit_even qubit_odd
  qubit_even_symmetric_cost qubit_odd_symmetric_cost
  qubit_even_antisymmetric_cost qubit_odd_antisymmetric_cost
  (den1lf_trlf qubit_even_den1)(den1lf_trlf qubit_odd_den1)).
Qed.
End Rebuild.

(* TensorParityDecomposition *)

Lemma additive_parity {V : zmodType}(a b c d : V) :
  (a + b - (c + d)) + (a - b + (c - d)) = (a - d) + (a - d).
Proof.
have h1 : (a + b) + (a - b) = a + a by rewrite addrACA subrr addr0.
have h2 : ( - c - d) + (c - d) = ( - d) + ( - d) by rewrite addrACA addNr add0r.
rewrite opprD (addrACA (a + b) ( - c - d) (a - b) (c - d)) h1 h2.
by rewrite (addrACA a ( - d) a ( - d)).
Qed.
Lemma additive_parity2 {V : zmodType}(a b c d : V) :
  (a + b - (c + d)) + (a + c - (b + d)) = (a - d) + (a - d).
Proof.
have e : a + c - (b + d) = a - b + (c - d) by rewrite opprD !addrA (addrAC a c ( - b)).
by rewrite e additive_parity.
Qed.

Section Parity.
Context {H K : chsType}.
Let HK := @default_tchsType H K.
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Let Source := @default_tchsType HK HK.
Let Target := @default_tchsType HH KK.
Let U := @tensor_support.regroup H K H K.
Lemma regroup_antisymmetric :
  U \o (matrix_antisymmetric_cost HK) \o U^A =
  (@tenf HH HH KK KK Target Target
  (matrix_antisymmetric_cost H)
  (matrix_symmetric_projection K)) +
  (@tenf HH HH KK KK Target Target
  (matrix_symmetric_projection H)
  (matrix_antisymmetric_cost K)).
Proof.
have gg : U^A \o U = \1 /\ U \o U^A = \1 := elimT (@gisolfP Source Target U) tensor_support.regroup_giso.
have sw : U \o (@swapf HK HK Source Source) \o U^A =
  @tenf HH HH KK KK Target Target (@swapf H H HH HH)(@swapf K K KK KK).
  by rewrite /U tensor_support.regroup_swap - comp_lfunA gg.2 comp_lfun1r.
rewrite /matrix_antisymmetric_cost
  - comp_lfunZr - comp_lfunZl comp_lfunDr comp_lfunNr comp_lfun1r
  comp_lfunDl comp_lfunNl gg.2 sw.
rewrite !matrix_symmetric_projection_statement !(@tenfZl HH HH KK KK Target Target) !(@tenfZr HH HH KK KK Target Target) !scalerA - scalerDr.
rewrite ?(@tenfBl HH HH KK KK Target Target) ?(@tenfBr HH HH KK KK Target Target) ?(@tenfDl HH HH KK KK Target Target) ?(@tenfDr HH HH KK KK Target Target).
rewrite additive_parity2 tenf11.
rewrite [RHS]scalerDr - scalerDl.
congr (_ *: _).
by rewrite - mulrDr half_twice mulr1.
Qed.
End Parity.

(* AuxiliaryCompression *)

Section GeneralRebuild.
Context{H K : chsType}.
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Let HK := @default_tchsType H K.
Let Source := @default_tchsType HH KK.
Let Target := @default_tchsType HK HK.
Variable U : 'FGI(Source, Target).
Hypothesis fid : @frame_identification H H K K U.
Lemma sum_rebuild_left (X Y : 'End(HH))(B D : 'End(KK))(J : 'End(K)) :
  @ptracef2 K K K KK KK B = J -> @ptracef2 K K K KK KK D = J ->
  @ptracef2 HK HK HK Target Target
  (U \o ((@tenf HH HH KK KK Source Source X B) + (@tenf HH HH KK KK Source Source Y D)) \o U^A) =
  @tenf H H K K HK HK (@ptracef2 H H H HH HH (X + Y))J.
Proof.
move => bj dj;
  rewrite comp_lfunDr comp_lfunDl linearD/=.
change (@mapL H H K K U B X + @mapL H H K K U D Y =
  @tenf H H K K HK HK (@ptracef2 H H H HH HH (X + Y))J).
rewrite (@frame_left H H K K U fid X B)(@frame_left H H K K U fid Y D).
rewrite /mapR bj dj.
by rewrite - tenfDl - linearD.
Qed.
Lemma sum_rebuild_right (X Y : 'End(HH))(B D : 'End(KK))(J : 'End(K)) :
  @ptracef1 K K K KK KK B = J -> @ptracef1 K K K KK KK D = J ->
  @ptracef1 HK HK HK Target Target
  (U \o ((@tenf HH HH KK KK Source Source X B) + (@tenf HH HH KK KK Source Source Y D)) \o U^A) =
  @tenf H H K K HK HK (@ptracef1 H H H HH HH (X + Y))J.
Proof.
move => bj dj;
  rewrite comp_lfunDr comp_lfunDl linearD/=.
change (@mapRL H H K K U B X + @mapRL H H K K U D Y =
  @tenf H H K K HK HK (@ptracef1 H H H HH HH (X + Y))J).
rewrite (@frame_right H H K K U fid X B)(@frame_right H H K K U fid Y D).
rewrite /mapRR bj dj.
by rewrite - tenfDl - linearD.
Qed.
End GeneralRebuild.

Section RebuildMarginal.
Context{H : chsType}.
Let HH := @default_tchsType H H.
Let Q := transport_qubit.
Let QQ := @default_tchsType Q Q.
Let HQ := @default_tchsType H Q.
Let New := @default_tchsType HQ HQ.
Let NewGrouped := @default_tchsType HH QQ.
Let U2 := @tensor_support.unregroup H Q H Q.
Lemma rebuild_left (X Y : 'End(HH)) :
  @ptracef2 HQ HQ HQ New New (U2 \o (@qubit_rebuild H X Y) \o U2^A) =
  @tenf H H Q Q HQ HQ (@ptracef2 H H H HH HH (X + Y))maximally_mixed_qubit.
Proof.
exact: (@sum_rebuild_left H Q U2 (@unregroup_frame_identification H Q H Q)
  X Y qubit_even qubit_odd maximally_mixed_qubit
  qubit_even_left qubit_odd_left).
Qed.
Lemma rebuild_right (X Y : 'End(HH)) :
  @ptracef1 HQ HQ HQ New New (U2 \o (@qubit_rebuild H X Y) \o U2^A) =
  @tenf H H Q Q HQ HQ (@ptracef1 H H H HH HH (X + Y))maximally_mixed_qubit.
Proof.
exact: (@sum_rebuild_right H Q U2 (@unregroup_frame_identification H Q H Q)
  X Y qubit_even qubit_odd maximally_mixed_qubit
  qubit_even_right qubit_odd_right).
Qed.
End RebuildMarginal.

Section Compress.
Context{H K : chsType}.
Let HH := @default_tchsType H H.
Let HK := @default_tchsType H K.
Let KK := @default_tchsType K K.
Let Old := @default_tchsType HK HK.
Let OldGrouped := @default_tchsType HH KK.
Let Q := transport_qubit.
Let QQ := @default_tchsType Q Q.
Let HQ := @default_tchsType H Q.
Let New := @default_tchsType HQ HQ.
Let NewGrouped := @default_tchsType HH QQ.
Let R1 : 'FGI(Old, OldGrouped) := GisoLf_Build (@tensor_support.regroup_giso H K H K).
Let R2 : 'FGI(New, NewGrouped) := GisoLf_Build (@tensor_support.regroup_giso H Q H Q).
Let U2 := @tensor_support.unregroup H Q H Q.
Definition grouped (W : 'End(Old)) : 'End(OldGrouped) := R1 \o W \o R1^A.
Definition compressed (W : 'End(Old)) : 'End(New) :=
  U2 \o (@qubit_rebuild H (@even_part H K (grouped W))(@odd_part H K (grouped W))) \o U2^A.
Lemma grouped_positive (W : 'End(Old)) : W \is psdlf -> grouped W \is psdlf.
Proof.
exact: tensor_support.isometric_conjugate_psd.
Qed.
Lemma compressed_positive (W : 'End(Old)) : W \is psdlf -> compressed W \is psdlf.
Proof.
move => pw;
  apply: tensor_support.isometric_conjugate_psd;
  apply: qubit_rebuild_psd;
  apply: parity_part_psd;
  exact: grouped_positive pw.
Qed.
Lemma compressed_trace (W : 'End(Old)) : \Tr(compressed W) = \Tr W.
Proof.
rewrite /compressed tensor_support.isometric_conjugate_trace qubit_rebuild_trace.
rewrite - linearD parity_parts_sum.
change (\Tr(@ptracef2 HH HH KK OldGrouped OldGrouped (grouped W)) = \Tr W).
rewrite - (@trlf_ptrace2f HH KK OldGrouped (grouped W)) /grouped tensor_support.isometric_conjugate_trace.
reflexivity.
Qed.
Lemma compressed_den1 (W : 'End(Old)) : W \is den1lf -> compressed W \is den1lf.
Proof.
move => dw;
  apply/den1lfP;
  split;
  first exact: compressed_positive (den1lf_psd dw).
by rewrite compressed_trace (den1lf_trlf dw).
Qed.
Lemma unregroup_qubit_cost :
  U2 \o ((@tenf HH HH QQ QQ NewGrouped NewGrouped
  (matrix_antisymmetric_cost H)(matrix_symmetric_projection Q)) +
  (@tenf HH HH QQ QQ NewGrouped NewGrouped
  (matrix_symmetric_projection H)(matrix_antisymmetric_cost Q))) \o U2^A =
  matrix_antisymmetric_cost HQ.
Proof.
change (R2^A \o ((@tenf HH HH QQ QQ NewGrouped NewGrouped
  (matrix_antisymmetric_cost H)(matrix_symmetric_projection Q)) +
  (@tenf HH HH QQ QQ NewGrouped NewGrouped
  (matrix_symmetric_projection H)(matrix_antisymmetric_cost Q))) \o (R2^A)^A =
  matrix_antisymmetric_cost HQ).
rewrite adjfK - (@regroup_antisymmetric H Q).
exact: (tensor_support.isometric_conjugate_cancel R2 _).
Qed.
Lemma compressed_cost (W : 'End(Old)) :
  \Tr((matrix_antisymmetric_cost HQ) \o compressed W) =
  \Tr((matrix_antisymmetric_cost HK) \o W).
Proof.
rewrite - unregroup_qubit_cost /compressed tensor_support.isometric_pairing qubit_rebuild_parity_cost.
rewrite - parity_cost_split - (@regroup_antisymmetric H K).
exact: (tensor_support.isometric_pairing R1 _ W).
Qed.
Lemma compressed_left (W : 'End(Old)) :
  @ptracef2 HQ HQ HQ New New (compressed W) =
  @tenf H H Q Q HQ HQ
  (@ptracef2 H H K HK HK (@ptracef2 HK HK HK Old Old W))
  maximally_mixed_qubit.
Proof.
rewrite /compressed rebuild_left parity_parts_sum.
rewrite /grouped /R1.
by rewrite (@tensor_support.regroup_retained_left H K W).
Qed.
Lemma compressed_right (W : 'End(Old)) :
  @ptracef1 HQ HQ HQ New New (compressed W) =
  @tenf H H Q Q HQ HQ
  (@ptracef2 H H K HK HK (@ptracef1 HK HK HK Old Old W))
  maximally_mixed_qubit.
Proof.
rewrite /compressed rebuild_right parity_parts_sum.
rewrite /grouped /R1.
by rewrite (@tensor_support.regroup_retained_right H K W).
Qed.
Lemma auxiliary_compression (W : 'End(Old)) : W \is den1lf ->
  exists W' : 'End(New), W' \is den1lf /\
  @ptracef2 HQ HQ HQ New New W' =
  @tenf H H Q Q HQ HQ (@ptracef2 H H K HK HK (@ptracef2 HK HK HK Old Old W))maximally_mixed_qubit /\
  @ptracef1 HQ HQ HQ New New W' =
  @tenf H H Q Q HQ HQ (@ptracef2 H H K HK HK (@ptracef1 HK HK HK Old Old W))maximally_mixed_qubit /\
  \Tr((matrix_antisymmetric_cost HQ) \o W') =
  \Tr((matrix_antisymmetric_cost HK) \o W).
Proof.
move => dw;
  exists(compressed W);
  split;
  first exact: compressed_den1 dw.
split;
  first exact: compressed_left.
split;
  [exact: compressed_right|exact: compressed_cost].
Qed.
End Compress.

(* MatrixIsometric *)

Section Isometry.
Context{H K : chsType}(f : 'FI(H, K)).
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Definition tensor_isometry : 'FI(HH, KK) := IsoLf_Build (@tenf_isof H K H K HH KK f f).
Definition lift_state (W : 'End(HH)) : 'End(KK) := tensor_isometry \o W \o tensor_isometry^A.
Lemma tensor_isometry_swap :
  @swapf K K KK KK \o tensor_isometry = tensor_isometry \o (@swapf H H HH HH).
Proof.
apply/(intro_onb (@tenv_onbasis H H HH _ _ eb eb)) => [[i j]].
by rewrite !lfunE/= /tensor_isometry /tenv_fun/= !tenf_apply !swapfE !tenf_apply.
Qed.
Lemma tensor_isometry_cost :
  tensor_isometry^A \o (matrix_antisymmetric_cost K) \o tensor_isometry =
  matrix_antisymmetric_cost H.
Proof.
rewrite /matrix_antisymmetric_cost.
rewrite - comp_lfunZr - comp_lfunZl.
rewrite !comp_lfunDr !comp_lfunDl !comp_lfunNr !comp_lfunNl ?comp_lfun1l ?comp_lfun1r.
rewrite - comp_lfunA tensor_isometry_swap comp_lfunA isofE comp_lfun1l.
reflexivity.
Qed.
Lemma lift_state_den1 W : W \is den1lf -> lift_state W \is den1lf.
Proof.
exact: tensor_support.isometric_conjugate_den1.
Qed.
Lemma lift_state_positive W : W \is psdlf -> lift_state W \is psdlf.
Proof.
exact: tensor_support.isometric_conjugate_psd.
Qed.
Lemma lift_state_cost (W : 'End(HH)) :
  \Tr((matrix_antisymmetric_cost K) \o lift_state W) =
  \Tr((matrix_antisymmetric_cost H) \o W).
Proof.
rewrite /lift_state (comp_lfunA _ _ tensor_isometry^A) lftraceC !comp_lfunA.
rewrite tensor_isometry_cost.
reflexivity.
Qed.
Lemma lift_state_elementary (A B : 'End(H)) :
  lift_state (@tenf H H H H HH HH A B) =
  @tenf K K K K KK KK (f \o A \o f^A)(f \o B \o f^A).
Proof.
rewrite /lift_state /tensor_isometry/= tenf_adj !tenf_comp;
  reflexivity.
Qed.
Lemma lift_state_left (W : 'End(HH)) :
  @ptracef2 K K K KK KK (lift_state W) = f \o (@ptracef2 H H H HH HH W) \o f^A.
Proof.
pose u (Z : 'End(HH)) := @ptracef2 K K K KK KK (lift_state Z).
pose v (Z : 'End(HH)) := f \o (@ptracef2 H H H HH HH Z) \o f^A.
have eq : u =1 v.
  apply: tensor_support.linear_tensor_extP => [r x y|r x y|A B].
- by rewrite /u /lift_state comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /v linearP comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl.
- by rewrite /u /v lift_state_elementary !ptracef2_tens tensor_support.isometric_conjugate_trace - comp_lfunZr - comp_lfunZl.
  exact: eq W.
Qed.
Lemma lift_state_right (W : 'End(HH)) :
  @ptracef1 K K K KK KK (lift_state W) = f \o (@ptracef1 H H H HH HH W) \o f^A.
Proof.
pose u (Z : 'End(HH)) := @ptracef1 K K K KK KK (lift_state Z).
pose v (Z : 'End(HH)) := f \o (@ptracef1 H H H HH HH Z) \o f^A.
have eq : u =1 v.
  apply: tensor_support.linear_tensor_extP => [r x y|r x y|A B].
- by rewrite /u /lift_state comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /v linearP comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl.
- by rewrite /u /v lift_state_elementary !ptracef1_tens tensor_support.isometric_conjugate_trace - comp_lfunZr - comp_lfunZl.
  exact: eq W.
Qed.
End Isometry.

(* StabilizedIdentity *)

Lemma matrix_exact_den1{H K : chsType}(rho : 'End(H))(sigma : 'End(K))
  (W : 'End(@default_tchsType H K)) :
  rho \is den1lf -> matrix_exact rho sigma W -> W \is den1lf.
Proof.
move => dr[dw[wl wr]];
  apply/den1lfP;
  split;
  first exact: denlf_psd dw.
by rewrite trlf_ptrace2f wl (den1lf_trlf dr).
Qed.
Lemma stabilized_qubit_identity_statement : (forall (H : chsType)
  (rho sigma : 'End(H)), rho \is den1lf -> sigma \is den1lf ->
  stabilized_transport rho sigma = qubit_stabilized_transport rho sigma).
Proof.
move => H rho sigma dr ds;
  apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- rewrite /stabilized_transport.
  apply: ereal_inf_lbound.
  exists transport_qubit, maximally_mixed_qubit.
  split;
    [exact: maximally_mixed_qubit_statement|reflexivity].
- rewrite /stabilized_transport.
  apply/ereal_infP => r[K[tau[dt -> ]]].
  rewrite /antisymmetric_transport /matrix_transport.
  apply/ereal_infP => z[W[ew -> ]].
  have dw : W \is den1lf := matrix_exact_den1 (tenf_den1 (@default_tchsType H K) dr dt)ew.
  have[W'[dw'[wl[wr cost]]]] := @auxiliary_compression H K W dw.
  apply: ereal_inf_lbound;
    exists W';
    split.
  + split;
      first exact: den1lf_den dw'.
    split.
    * rewrite wl ew.2.1 ptracef2_tens (den1lf_trlf dt)scale1r;
        reflexivity.
    * rewrite wr ew.2.2 ptracef2_tens (den1lf_trlf dt)scale1r;
        reflexivity.
  + by rewrite cost.
Qed.

(* CompressionContraction *)

Section Compression.
Context{A H K : chsType}.
Let HK := @default_tchsType H K.
Variable f : 'FI(A, HK).
Definition output_state (X : 'End(A)) : 'End(H) := @ptracef2 H H K HK HK (f \o X \o f^A).
Lemma compression_contraction (rho sigma : 'End(A)) :
  rho \is den1lf -> sigma \is den1lf ->
  (qubit_stabilized_transport (output_state rho)(output_state sigma) <=
  antisymmetric_transport rho sigma)%E.
Proof.
move => dr ds;
  rewrite/antisymmetric_transport/matrix_transport.
apply/ereal_infP => r[W[ew -> ]].
have dw : W \is den1lf := matrix_exact_den1 dr ew.
have dl : @lift_state A HK f W \is den1lf := lift_state_den1 f dw.
have[W'[dw'[wl[wr cost]]]] := @auxiliary_compression H K (@lift_state A HK f W)dl.
rewrite/qubit_stabilized_transport/antisymmetric_transport/matrix_transport.
apply: ereal_inf_lbound;
  exists W';
  split.
- split;
    first exact: den1lf_den dw'.
  split.
  + by rewrite wl lift_state_left ew.2.1.
  + by rewrite wr lift_state_right ew.2.2.
- by rewrite cost lift_state_cost.
Qed.
End Compression.

(* BoundedEquivalenceBase *)

Lemma theory_constant_reward (I : countType)(H : chsType)(A : 'End(H))(d : I -> 'End(H)) :
  summable d -> coupling.reward(fun _ => A)d = Re (\Tr(A \o sum d)).
Proof.
move => sd;
  rewrite /coupling.reward;
  congr Re;
  symmetry.
apply: (cvg_linearP_sum (f := fun X : 'End(H) => \Tr(A \o X)));
  first by move => a x y;
  rewrite linearPr/= linearP.
exact: norm_bounded_cvg sd.
Qed.
Lemma normalized_sum (I : countType)(H : chsType)(d : I -> 'End(H)) :
  normalized d -> sum d \is den1lf.
Proof.
move => nd;
  apply/den1lfP;
  split;
  first by rewrite psdlfE;
  exact: raw_positive_sum nd.1.1 nd.1.2.1.
have h := raw_trace_complex nd.1.1 nd.1.2.1.
by move: h;
  rewrite (raw_trace_sum nd.1.2.1)nd.2 rmorph1.
Qed.
Lemma marginal_den1 (H : chsType)(x : 'End(@default_tchsType H H)) :
  x \is den1lf ->
  (@ptracef2 H H H _ _ x) \is den1lf /\ (@ptracef1 H H H _ _ x) \is den1lf.
Proof.
move => dx;
  split;
  apply/den1lfP;
  split.
- exact: ptrace_left_positive (den1lf_psd dx).
- by rewrite - trlf_ptrace2f (den1lf_trlf dx).
- exact: ptrace_right_positive (den1lf_psd dx).
- by rewrite - trlf_ptrace1f (den1lf_trlf dx).
Qed.
Lemma stabilized_primal_bound (H : chsType)(rho sigma : 'End(H))
  (g : 'End(@default_tchsType H H)) :
  rho \is den1lf -> sigma \is den1lf -> matrix_exact rho sigma g ->
  (stabilized_transport rho sigma <=
  (Re (\Tr(matrix_antisymmetric_cost H \o g)))%:E)%E.
Proof.
move => dr ds eg.
pose K := transport_qubit.
pose u : 'NS(K) := [NS of default_eb K].
have ce := @compression_contraction H H K (@tensor_support.append_isometry H K u)rho sigma dr ds.
have oe (X : 'End(H)) : @output_state H H K (@tensor_support.append_isometry H K u)X = X.
  by rewrite /output_state /= tensor_support.append_conjugate ptracef2_tens outp_trlf ns_dot scale1r.
rewrite !oe - (stabilized_qubit_identity_statement dr ds) in ce.
apply: (le_trans ce).
rewrite /antisymmetric_transport/matrix_transport.
apply: ereal_inf_lbound;
  exists g;
  split;
  first exact: eg.
by [].
Qed.

Lemma ptrace_herm (X : 'End(@default_tchsType Hq transport_qubit)) :
  X \is hermlf -> (@ptracef2 Hq Hq transport_qubit _ _ X) \is hermlf.
Proof.
move => hx;
  apply/hermlfP;
  by rewrite - ptracef2_adj (hermlf_adjE hx).
Qed.
Lemma post_bounded Y Z n :
  Y \is hermlf -> Z \is hermlf ->
  bounded (@bounded_equivalence_post Y Z n).
Proof.
move => hy hz;
  apply: split_bounded.
- apply: singleton_bounded;
    exact: ptrace_herm hy.
- have bz := @singleton_bounded S Hq (@ptracef2 Hq Hq transport_qubit _ _ Z)(ptrace_herm hz).
  have h := affine_observable_bounded n%:R bz;
    by rewrite rmorph_nat in h.
Qed.
Lemma pre_bounded n : bounded (@bounded_equivalence_pre n).
Proof.
apply: singleton_bounded;
  apply: hermlfD;
  last exact: obslf_herm (matrix_antisymmetric_effect_statement Hq).
apply/hermlfP;
  by rewrite adjfZ adjf1 conj_Creal//.
Qed.
Lemma post_expect Y Z n (g : @joint_state) :
  Y \is hermlf -> Z \is hermlf -> normalized g ->
  expect (bounded_equivalence_post Y Z n)g =
  (Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Y) \o sum (left g))) +
  n%:R - Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Z) \o sum (right g))))%:E.
Proof.
move => hy hz ng;
  have[nl nr] := normalized_marginals ng.
have byy := @singleton_bounded S Hq (@ptracef2 Hq Hq transport_qubit _ _ Y)(ptrace_herm hy).
have bzz := @singleton_bounded S Hq (@ptracef2 Hq Hq transport_qubit _ _ Z)(ptrace_herm hz).
have bz := affine_observable_bounded n%:R bzz;
  rewrite rmorph_nat in bz.
rewrite /bounded_equivalence_post (application_split_event_expect byy bz ng.1).
have aff := reward_affine n%:R bzz nr.1.1 nr.1.2.1.
rewrite rmorph_nat in aff.
change ((coupling.reward(fun _ : S => @ptracef2 Hq Hq transport_qubit _ _ Y)(left g) +
  coupling.reward(fun _ : S => n%:R *: (\1 : 'End(Hq)) - @ptracef2 Hq Hq transport_qubit _ _ Z)(right g))%:E =
  (Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Y) \o sum (left g))) +
  n%:R - Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Z) \o sum (right g))))%:E).
rewrite aff nr.2 mulr1
  (@theory_constant_reward S Hq (@ptracef2 Hq Hq transport_qubit _ _ Y) _ nl.1.2.1)
  (@theory_constant_reward S Hq (@ptracef2 Hq Hq transport_qubit _ _ Z) _ nr.1.2.1).
congr EFin;
  ring.
Qed.
Lemma pre_point n (st : S * S) (rho : 'End(Hjoint)) :
  rho \is den1lf -> expect (@bounded_equivalence_pre n)(point_state st rho) =
  (n%:R + Re (\Tr(matrix_antisymmetric_cost Hq \o rho)))%:E.
Proof.
move => dr;
  rewrite /expect (@expect_point_raw _ Hjoint (@bounded_equivalence_pre n) st rho (admissible_bounded_statement (pre_bounded n))(den1lf_psd dr)).
rewrite /bounded_equivalence_pre /assertion.embed /block_embed
  /block_expect /domain /finite_part /= !comp_lfun1l comp_lfun1r eqxx.
rewrite comp_lfunDl linearD/= - comp_lfunZl comp_lfun1l linearZ/= (den1lf_trlf dr)mulr1 !raddfD/=.
by rewrite raddfMn/=.
Qed.

(* MatrixTransportDuality *)

Section Matrix.
Context{H : chsType}.
Local Notation HK := (@default_tchsType H H).
Lemma matrix_transport_duality (Q : 'End(HK))(rho sigma : 'End(H))(eps : R) :
  Q \is hermlf -> rho \is den1lf -> sigma \is den1lf ->
  (matrix_transport Q rho sigma <= eps%:E)%E <->
  forall A B : 'End(H), A \is hermlf -> B \is hermlf ->
  tensor_op A \1 + tensor_op \1 B ⊑ Q ->
  Re (\Tr(A \o rho)) + Re (\Tr(B \o sigma)) <= eps.
Proof.
move => hq pr ps;
  have[x[ex et]] := matrix_transport_attained Q pr ps.
rewrite et lee_fin;
  split.
- move => bound A B ha hb cover.
  have tr := lef_psdtr _ _ cover x (denlf_psd ex.1).
  rewrite tensor_pairing_statement ex.2.1 ex.2.2 in tr.
  have rr := tr;
    rewrite lecE !raddfD in rr;
    move/andP : rr => [_ rr].
  exact: le_trans rr bound.
- move => tests;
    case be : (Re (\Tr(Q \o x)) <= eps);
    first by[].
  exfalso;
    have bad : eps < Re (\Tr(Q \o x)) by rewrite ltNge be.
  have ep : 0 < (Re (\Tr(Q \o x)) - eps)/4 by rewrite divr_gt0// subr_gt0.
  pose d := fun _ : unit => rho;
    pose e := fun _ : unit => sigma.
  have nd := constant_normalized pr;
    have ne := constant_normalized ps.
  have bq : bounded (assertion.embed (fun _ : unit * unit => Q)) := @singleton_bounded _ HK Q hq.
  have[M[mp qb]] := bounded_positive_bound bq.
  pose a := (Re (\Tr(Q \o x)) + eps)/2.
  have lower (g : unit * unit -> 'End(HK))(eg : exact_coupling d e g) :
    a < coupling.reward (fun _ => Q)g.
    have mg := singleton_matrix_coupling eg.
    have mn : (matrix_transport Q rho sigma <=
    (Re (\Tr(Q \o g (tt, tt))))%:E)%E.
    apply: ereal_inf_lbound;
    exists(g (tt, tt));
    split;
    first exact: mg.
    by[].
    rewrite et lee_fin in mn.
    rewrite /coupling.reward sum_unit_pair.
    apply: (lt_le_trans _ mn).
    have ee : Re (\Tr(Q \o x)) - a = (Re (\Tr(Q \o x)) - eps)/2 by rewrite /a;
    field.
    by rewrite - subr_gt0 ee divr_gt0// subr_gt0.
  have[Y[Z[byy[bzz[cover obj]]]]] := @bounded_cost_certificate
    finite_packing_certificate
    Datatypes_unit__canonical__choice_Countable Datatypes_unit__canonical__choice_Countable H H (fun _ => Q)d e M a
    ((Re (\Tr(Q \o x)) - eps)/4)nd ne bq (ltW mp)qb ep lower.
  have t := tests (Y tt)(Z tt)((byy.1 tt).1)((bzz.1 tt).1)(cover (tt, tt)).
  rewrite /coupling.reward !sum_unit in obj.
  have ee : a - (Re (\Tr(Q \o x)) - eps)/4 = eps + (Re (\Tr(Q \o x)) - eps)/4 by rewrite /a;
    field.
  rewrite ee in obj.
  have mid : eps < eps + (Re (\Tr(Q \o x)) - eps)/4 by rewrite ltrDl.
  have contra : eps < eps := lt_le_trans (lt_trans mid obj)t.
  by move: contra;
    rewrite ltxx.
Qed.
Lemma matrix_transport_positive_duality (Q : 'End(HK))(rho sigma : 'End(H))(eps : R) :
  Q \is hermlf -> rho \is den1lf -> sigma \is den1lf ->
  (matrix_transport Q rho sigma <= eps%:E)%E <->
  forall Y Z : 'End(H), Y \is psdlf -> Z \is psdlf ->
  tensor_op Y \1 - tensor_op \1 Z ⊑ Q ->
  Re (\Tr(Y \o rho)) - Re (\Tr(Z \o sigma)) <= eps.
Proof.
move => hq pr ps;
  rewrite (matrix_transport_duality eps hq pr ps);
  split.
- move => tests Y Z py pz cover.
  have hn : - Z \is hermlf by rewrite hermlfN;
    exact: psdlf_herm pz.
  have h := tests Y ( - Z)(psdlf_herm py)hn.
  rewrite tenfNr comp_lfunNl linearN raddfN in h.
  exact: h cover.
- move => tests A B ha hb cover.
  have[ma[ap ab]] := bounded_positive_bound
    (@singleton_bounded Datatypes_unit__canonical__choice_Countable H A ha).
  have[mb[bp bb]] := bounded_positive_bound
    (@singleton_bounded Datatypes_unit__canonical__choice_Countable H B hb).
  pose r := ma + mb.
  pose Y := A + r%:C *: (\1 : 'End(H)).
  pose Z := r%:C *: (\1 : 'End(H)) - B.
  have mar : ma <= r.
    change (is_true (ma <= ma + mb)).
    by rewrite lerDl;
    exact: ltW bp.
  have mbr : mb <= r.
    change (is_true (mb <= ma + mb));
    by rewrite lerDr;
    exact: ltW ap.
  have py : Y \is psdlf.
    rewrite /Y psdlfE - levBlDr sub0r - scaleNr.
    apply: (le_trans _ (ab tt).1).
    rewrite !scaleNr levN2.
    exact: scalar_id_mono mar.
  have pz : Z \is psdlf.
    rewrite /Z psdlfE subv_ge0.
    apply: (le_trans (bb tt).2).
    exact: scalar_id_mono mbr.
  have cv : tensor_op Y \1 - tensor_op \1 Z ⊑ Q.
    rewrite /Y /Z tenfDl tenfBr tenfZl tenfZr !tenf11.
    have ee : tensor_op A \1 + r%:C *: (\1 : 'End(HK)) -
    (r%:C *: (\1 : 'End(HK)) - tensor_op \1 B) =
    tensor_op A \1 + tensor_op \1 B by rewrite opprB addrA [(_ + _) + _]addrAC addrK.
    by rewrite ee.
  have obj := tests Y Z py pz cv.
  rewrite /Y /Z !comp_lfunDl !comp_lfunNl !linearD/= !linearN/=
    - !comp_lfunZl !linearZ/= !comp_lfun1l (den1lf_trlf pr)(den1lf_trlf ps)
    !mulr1 !raddfD !raddfN/= in obj.
  have ee : forall x y a b : R, x + (a + b) + ( - a - b - - y) = x + y by move => x y a b;
    ring.
  by move: obj;
    rewrite ee.
Qed.
End Matrix.

(* StabilizedDuality *)

Section Pairing.
Context{H : chsType}.
Let Q := transport_qubit.
Let HQ := @default_tchsType H Q.
Lemma qubit_pairing (Y : 'End(HQ))(rho : 'End(H)) :
  \Tr((2 *: Y) \o (@tenf H H Q Q HQ HQ rho maximally_mixed_qubit)) =
  \Tr((@ptracef2 H H Q HQ HQ Y) \o rho).
Proof.
rewrite/maximally_mixed_qubit tenfZr - comp_lfunZr - comp_lfunZl scalerA.
have half : (2 : C) * ((2 : R)^-1)%:C = 1 by rewrite mulr_natl mulr2n half_twice.
rewrite (mulrC _ (2 : C)) half scale1r.
rewrite lftraceC trlf_ptrace2f ptracef2_comp1l lftraceC;
  reflexivity.
Qed.
Lemma qubit_half_pairing (Y : 'End(HQ))(rho : 'End(H)) :
  \Tr(Y \o (@tenf H H Q Q HQ HQ rho maximally_mixed_qubit)) =
  \Tr((@ptracef2 H H Q HQ HQ (((2 : R)^-1)%:C *: Y)) \o rho).
Proof.
rewrite - (qubit_pairing (((2 : R)^-1)%:C *: Y)rho)scalerA.
have half : (2 : C) * ((2 : R)^-1)%:C = 1 by rewrite mulr_natl mulr2n half_twice.
by rewrite half scale1r.
Qed.
End Pairing.

Lemma stabilized_duality_statement : (forall (H : chsType)
  (rho sigma : 'End(H)) (epsilon : R),
  rho \is den1lf -> sigma \is den1lf -> 0 <= epsilon ->
  ((stabilized_transport rho sigma <= epsilon%:E)%E <->
    forall Y Z, stabilized_dual_feasible Y Z ->
    Re (\Tr ((@ptracef2 H H transport_qubit
      (@default_tchsType H transport_qubit) (@default_tchsType H transport_qubit)) Y \o rho)) <=
    Re (\Tr ((@ptracef2 H H transport_qubit
      (@default_tchsType H transport_qubit) (@default_tchsType H transport_qubit)) Z \o sigma)) + epsilon)).
Proof.
move => H rho sigma epsilon dr ds ep.
pose Q := transport_qubit.
pose HQ := @default_tchsType H Q.
have drq := tenf_den1 HQ dr maximally_mixed_qubit_statement.
have dsq := tenf_den1 HQ ds maximally_mixed_qubit_statement.
rewrite (stabilized_qubit_identity_statement dr ds)/qubit_stabilized_transport/antisymmetric_transport.
have hc : matrix_antisymmetric_cost HQ \is hermlf := obslf_herm (matrix_antisymmetric_effect_statement HQ).
rewrite (@matrix_transport_positive_duality HQ _ _ _ epsilon hc drq dsq).
split.
- move => du Y Z[py[pz cover]].
  have py2 : 2 *: Y \is psdlf := psdlfZ (ler0n C 2) py.
  have pz2 : 2 *: Z \is psdlf := psdlfZ (ler0n C 2) pz.
  have cv : @tenf HQ HQ HQ HQ (@default_tchsType HQ HQ)(@default_tchsType HQ HQ)(2 *: Y)\1 -
  @tenf HQ HQ HQ HQ (@default_tchsType HQ HQ)(@default_tchsType HQ HQ)\1(2 *: Z) ⊑ matrix_antisymmetric_cost HQ.
  by rewrite tenfZl tenfZr - scalerBr.
  have v := du _ _ py2 pz2 cv.
  move: v;
    rewrite !qubit_pairing.
  rewrite lerBlDr;
    by rewrite addrC.
- move => du Y Z py pz cover.
  pose h : C := ((2 : R)^-1)%:C.
  have hn : 0 <= h by rewrite/h lecR invr_ge0;
    exact: ler0n.
  have pyh : h *: Y \is psdlf := psdlfZ hn py.
  have pzh : h *: Z \is psdlf := psdlfZ hn pz.
  have cv : stabilized_dual_feasible (h *: Y)(h *: Z).
  split;
    first exact: pyh;
    split;
    first exact: pzh.
  rewrite tenfZl tenfZr - scalerBr scalerA /h.
  have hh : (2 : C) * ((2 : R)^-1)%:C = 1 by rewrite mulr_natl mulr2n half_twice.
  by rewrite hh scale1r.
  have v := du _ _ cv.
  move: v;
    rewrite - !qubit_half_pairing.
  rewrite lerBlDr;
    by rewrite addrC.
Qed.

(* DilatedContraction *)

Section Dilation.
Context{H K L : chsType}.
Let KL := @default_tchsType K L.
Let Q := transport_qubit.
Let HQ := @default_tchsType H Q.
Let LQ := @default_tchsType L Q.
Let KLQ := @default_tchsType KL Q.
Let Target := @default_tchsType K LQ.
Variable f : 'FI(H, KL).
Definition tensor_reference : 'FI(HQ, KLQ) :=
  IsoLf_Build (@tenf_isof H KL Q Q HQ KLQ f (\1 : 'FI(Q))).
Definition reassociated : 'FI(HQ, Target) :=
  IsoLf_Build (isof_comp (@tensor_support.associator K L Q)tensor_reference).
Lemma reassociated_state (X : 'End(H))(B : 'End(Q)) :
  @output_state HQ K LQ reassociated (@tenf H H Q Q HQ HQ X B) =
  \Tr B *: (@ptracef2 K K L KL KL (f \o X \o f^A)).
Proof.
rewrite /output_state /reassociated/= - formlfE - formlf_comp !formlfE.
change (@ptracef2 K K LQ Target Target
  ((@tensor_support.associate K L Q) \o ((@tenf H KL Q Q HQ KLQ f \1) \o (@tenf H H Q Q HQ HQ X B) \o (@tenf H KL Q Q HQ KLQ f \1)^A) \o (@tensor_support.associate K L Q)^A) = \Tr B *: (@ptracef2 K K L KL KL (f \o X \o f^A))).
rewrite tenf_adj !tenf_comp adjf1 !comp_lfun1l !comp_lfun1r.
exact: tensor_support.associate_discard.
Qed.
Lemma dilated_contraction (rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf ->
  (qubit_stabilized_transport
  (@ptracef2 K K L KL KL (f \o rho \o f^A))
  (@ptracef2 K K L KL KL (f \o sigma \o f^A)) <=
  stabilized_transport rho sigma)%E.
Proof.
move => dr ds;
  rewrite (stabilized_qubit_identity_statement dr ds).
have ce := @compression_contraction HQ K LQ reassociated
  (@tenf H H Q Q HQ HQ rho maximally_mixed_qubit)
  (@tenf H H Q Q HQ HQ sigma maximally_mixed_qubit)
  (tenf_den1 HQ dr maximally_mixed_qubit_statement)(tenf_den1 HQ ds maximally_mixed_qubit_statement).
rewrite !reassociated_state (den1lf_trlf maximally_mixed_qubit_statement)!scale1r in ce.
exact: ce.
Qed.
End Dilation.

Lemma stabilized_channel_contraction_statement : (forall (H : chsType)
  (E : 'QC(H)) (rho sigma : 'End(H)), rho \is den1lf -> sigma \is den1lf ->
  (stabilized_transport (E rho) (E sigma) <= stabilized_transport rho sigma)%E).
Proof.
move => H E rho sigma dr ds.
have de := @dilated_contraction H H ('Hs ('I_(dim H * dim H).+1))
  (@tensor_support.isometry H H E)rho sigma dr ds.
rewrite !tensor_support.dilation_channel in de.
rewrite (stabilized_qubit_identity_statement (qc_den1lf E (Den1Lf_Build dr))(qc_den1lf E (Den1Lf_Build ds))).
exact: de.
Qed.

(* StabilizedZero *)

Lemma stabilized_nonnegative{H : chsType}(rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf -> (0 <= stabilized_transport rho sigma)%E.
Proof.
move => dr ds;
  rewrite (stabilized_qubit_identity_statement dr ds)/qubit_stabilized_transport.
exact: antisymmetric_transport_nonnegative.
Qed.
Lemma stabilized_zero{H : chsType}(rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf ->
  (stabilized_transport rho sigma = 0%E <-> rho = sigma).
Proof.
move => dr ds.
rewrite (stabilized_qubit_identity_statement dr ds)/qubit_stabilized_transport.
rewrite (antisymmetric_zero_equality_statement
  (tenf_den1 _ dr maximally_mixed_qubit_statement)(tenf_den1 _ ds maximally_mixed_qubit_statement)).
split;
  last by move => -> .
move => eq;
  have h := congr1 (@ptracef2 H H transport_qubit
  (@default_tchsType H transport_qubit)
  (@default_tchsType H transport_qubit))eq.
by move: h;
  rewrite !ptracef2_tens (den1lf_trlf maximally_mixed_qubit_statement)!scale1r.
Qed.
Lemma linear_density_ext{H K : chsType}(E F : 'SO(H, K)) :
  (forall X : 'End(H), X \is den1lf -> E X = F X) -> forall X : 'End(H), E X = F X.
Proof.
move => eqden.
have eqpsd : forall X : 'End(H), X \is psdlf -> E X = F X.
  move => X px;
  case tx : (\Tr X == 0).
  have x0 : X = 0 by apply/eqP/trlf0_eq0;
  split;
  [exact: psdlf_ge0 px|exact/eqP].
  by rewrite x0 !linear0.
  have tne : \Tr X != 0 by rewrite tx.
  have dx : (\Tr X)^-1 *: X \is den1lf.
  apply/den1lfP;
  split.
    apply: psdlfZ => //;
    rewrite invr_ge0;
    exact: psdlf_trlf px.
  by rewrite linearZ/= mulVf.
  have ee := eqden _ dx;
  rewrite !linearZ/= in ee.
  have se := congr1 (fun Y : 'End(K) => \Tr X *: Y)ee.
  by move: se;
  rewrite !scalerA mulfV// !scale1r.
move => X;
  have[A[B[C1[D[pa[pb[pc[pd -> ]]]]]]]] := lf_psd_decomp X.
by rewrite !(linearB, linearD, linearZ)/= (eqpsd A pa)(eqpsd B pb)(eqpsd C1 pc)(eqpsd D pd).
Qed.
Lemma stabilized_channel_equality_statement : (forall (H : chsType)
  (E F : 'QC(H)),
  (matrix_channels_equal E F <-> forall (rho sigma : 'End(H)),
    rho \is den1lf -> sigma \is den1lf ->
    (stabilized_transport (E rho) (F sigma) <= stabilized_transport rho sigma)%E)).
Proof.
move => H E F;
  split.
- move => eq rho sigma dr ds;
    rewrite - (eq sigma);
    exact: stabilized_channel_contraction_statement dr ds.
- move => contract;
    apply: linear_density_ext => rho dr.
  have er : E rho \is den1lf := qc_den1lf E (Den1Lf_Build dr).
  have fr : F rho \is den1lf := qc_den1lf F (Den1Lf_Build dr).
  apply: (stabilized_zero er fr).1.
  apply/le_anti/andP;
    split;
    last exact: stabilized_nonnegative er fr.
  have z : stabilized_transport rho rho = 0%E := (stabilized_zero dr dr).2 erefl.
  by move: (contract rho rho dr dr);
    rewrite z.
Qed.

(* BoundedEquivalenceSemantic *)

Lemma point_output_pairing c1 c2 (E F : 'QC(Hq))
  (Y Z : 'End(@default_tchsType Hq transport_qubit)) (n : nat)(st : S * S)
  (rho : 'End(Hjoint))(out : @joint_state) :
  @ast c1 -> @ast c2 ->
  @realizes_quantum_channel c1 E -> @realizes_quantum_channel c2 F ->
  Y \is hermlf -> Z \is hermlf -> rho \is den1lf ->
  exact_witness c1 c2 (point_state st rho)out ->
  expect (bounded_equivalence_post Y Z n)out =
  (Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Y) \o E (@ptracef2 Hq Hq Hq Hjoint Hjoint rho))) +
  n%:R - Re (\Tr((@ptracef2 Hq Hq transport_qubit _ _ Z) \o F (@ptracef1 Hq Hq Hq Hjoint Hjoint rho))))%:E.
Proof.
case: st => s t;
  move => ac1 ac2 r1 r2 hy hz dr ew.
have ng := @point_normalized _ Hjoint (s, t) rho dr.
have no := exact_witness_normalized ac1 ac2 ng ew.
rewrite (post_expect n hy hz no) /left /right ew.2.2.2.1 ew.2.2.2.2.
have[ml mr] := point_marginals s t rho.
have[dl du] := marginal_den1 dr.
rewrite /left /right ml mr (r1 _ _ (den1lf_den dl))(r2 _ _ (den1lf_den du));
  reflexivity.
Qed.
Lemma bounded_equivalence_encoding : (forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F ac1 ac2 r1 r2;
  split.
- move => eq Y Z n [feas zb].
  have hy := psdlf_herm feas.1;
    have hz := psdlf_herm feas.2.1.
  have ap := admissible_bounded_statement (@pre_bounded n).
  have aq := admissible_bounded_statement (@post_bounded Y Z n hy hz).
  have guardid : guard (fun _ => true)(bounded_equivalence_pre n) = bounded_equivalence_pre n.
    by rewrite /guard.
  change (@valid
    (guard (fun _ => true)(bounded_equivalence_pre n))c1 c2
    (bounded_equivalence_post Y Z n)).
  apply (proj2 (@guarded_singleton_characterization_statement
    (fun _ => true)(bounded_equivalence_pre n)(bounded_equivalence_post Y Z n)c1 c2 ap aq ac1 ac2)).
  move => st rho _ dr.
  have ng := @point_normalized _ Hjoint st rho dr.
  have[out ew] := normalized_output_witness ac1 ac2 ng.
  exists out;
    split;
    first exact: ew.
  rewrite - (@expect_point_raw _ Hjoint (bounded_equivalence_pre n)st rho ap (den1lf_psd dr)).
  rewrite - /(expect (bounded_equivalence_pre n)(point_state st rho)) (pre_point n st dr)(point_output_pairing n ac1 ac2 r1 r2 hy hz dr ew)lee_fin.
  have[dl du] := marginal_den1 dr.
  have ed := qc_den1lf E (Den1Lf_Build dl).
  have fd := qc_den1lf F (Den1Lf_Build du).
  pose b := Re (\Tr(matrix_antisymmetric_cost Hq \o rho)).
  have b0 : 0 <= b.
    have h := trlfM_ge0 (psdlf_ge0 (obslf_psd (matrix_antisymmetric_effect_statement Hq)))(psdlf_ge0 (den1lf_psd dr)).
    by move: h;
    rewrite lecE/= => /andP[].
  have ib : (stabilized_transport (@ptracef2 Hq Hq Hq Hjoint Hjoint rho)(@ptracef1 Hq Hq Hq Hjoint Hjoint rho) <= b%:E)%E.
    apply (@stabilized_primal_bound Hq _ _ rho dl du);
    split;
    first exact: den1lf_den dr.
    split;
    reflexivity.
  have ob : (stabilized_transport (E (@ptracef2 Hq Hq Hq Hjoint Hjoint rho))(F (@ptracef1 Hq Hq Hq Hjoint Hjoint rho)) <= b%:E)%E.
    rewrite - (eq (@ptracef1 Hq Hq Hq Hjoint Hjoint rho)).
    exact: le_trans (stabilized_channel_contraction_statement E dl du)ib.
  have test := (proj1 (stabilized_duality_statement ed fd b0)ob)Y Z feas.
  have alg : forall x y z : R, (x <= y + z) -> x + n%:R - y <= n%:R + z.
    move => x y z h.
    have ee : x + n%:R - y = n%:R + (x - y) by ring.
    by rewrite ee lerD2l lerBlDr addrC;
    exact: h.
  exact: alg test.
- move => tests;
    apply: linear_density_ext => rho dr.
  have ed := qc_den1lf E (Den1Lf_Build dr).
  have fd := qc_den1lf F (Den1Lf_Build dr).
  apply: (stabilized_zero ed fd).1.
  apply/le_anti/andP;
    split;
    last exact: stabilized_nonnegative ed fd.
  apply: (proj2 (stabilized_duality_statement ed fd (lexx (0 : R)))).
  move => Y Z feas.
  have hy := psdlf_herm feas.1;
    have hz := psdlf_herm feas.2.1.
  have[n zn] := real_natural_upper (2 * Re (opfnorm Z)).
  have zb : (2 : C) *: Z ⊑ (n%:R : C) *: (\1 : 'End(@default_tchsType Hq transport_qubit)).
    apply: (le_trans (lev_wpscale2l (ler0n C 2)(hermlf_ub 0 hz))).
    rewrite scalerA.
    have h := @scalar_id_mono
    (@default_tchsType Hq transport_qubit)(2 * Re (opfnorm Z))n%:R(ltW zn).
    have eqnorm : ((2 * Re (opfnorm Z))%:C : C) = (2 : C) * opfnorm Z.
    rewrite rmorphM rmorph_nat;
    congr (2 * _).
    exact (RRe_real (opfnorm_real Z)).
    rewrite eqnorm rmorph_nat in h;
    exact h.
  have v := tests Y Z n (conj feas zb).
  pose g := symmetric_coupling rho.
  have pg : g \is psdlf := symmetric_coupling_psd (den1lf_psd dr).
  have dg : g \is den1lf.
    apply/den1lfP;
    split;
    first exact: pg.
    by rewrite /g trlf_ptrace2f (symmetric_coupling_left (den1lf_psd dr))(den1lf_trlf dr).
  pose st := (@default_memory, @default_memory).
  have ng := @point_normalized _ Hjoint st g dg.
  have [_[_ hp]] := v.
  have [_[_ vv]] := (proj2 (@ast_exact_primary_statement _ _ c1 c2 hp.1 hp.2.1 ac1 ac2)) hp.
  have[out[ew cost]] := vv _ ng.
  rewrite (point_output_pairing n ac1 ac2 r1 r2 hy hz dg ew)(pre_point n st dg)
    /g !symmetric_coupling_left ?symmetric_coupling_right ?den1lf_psd// in cost.
  have tz : Re (\Tr(matrix_antisymmetric_cost Hq \o symmetric_coupling rho)) = 0.
    rewrite antisymmetric_complement.
    apply: (@projector_complement_trace_zero Hjoint
    (matrix_symmetric_projection Hq)(symmetric_coupling rho)pg).2.
    exact: symmetric_coupling_supported.
  move: cost;
    rewrite tz addr0 lee_fin.
  have alg : forall x y a : R, (x + a - y <= a) -> x <= y + 0.
    move => x y a;
    have ee : x + a - y - a = x - y by ring.
    by rewrite - [x + a - y <= a]subr_le0 ee subr_le0 addr0.
  exact: alg.
Qed.

(* TraceDistanceApplicationsSemantic *)

Lemma trace_distance_variational (d e : @unary_state) (a : R) :
  normalized d -> normalized e ->
  (trace_distance d e <= a <-> forall M, unary_effect M ->
  event_probability M d - event_probability M e <= a).
Proof.
move => nd ne.
exact: (@effect_variational S Hq d e nd.1.1 ne.1.1 nd.1.2.1 ne.1.2.1
  (eq_trans nd.2 (esym ne.2)) a).
Qed.
Lemma quantum_guard_expect (X : @projective_assertion)
  (P : @assertion) (g : @joint_state) : admissible P ->
  state_wf g ->
  expect (quantum_guard X P) g =
  (expect (projective X) g + expect P g)%E.
Proof.
move => ap wg;
  change (assertion.expect(add (projective X)P)g =
  (assertion.expect(projective X)g + assertion.expect P g)%E).
exact: expect_add_statement (admissible_nonnegative_statement (projective_admissible_statement X)) ap wg.
Qed.
Lemma shifted_split_expect (B1 B2 : @unary_observable) (g : @joint_state) :
  unary_bounded B1 -> unary_bounded B2 -> normalized g ->
  expect (shift 1 (split B1 B2)) g =
  (1 + event_probability B1 (left g) + event_probability B2 (right g))%:E.
Proof.
move => b1 b2 ng.
have bs := @split_bounded S S Hq Hq B1 B2 b1 b2.
have esh : expect (shift 1 (split B1 B2))g =
  (expect (split B1 B2)g + (1 * mass g)%:E)%E :=
  expect_shift_statement 1 (admissible_bounded_statement bs)ng.1.
rewrite esh (application_split_event_expect b1 b2 ng.1)ng.2 mul1r - EFinD.
congr EFin;
  ring.
Qed.
Lemma theory_trace_post_expect (M : @unary_observable) (g : @joint_state) :
  unary_effect M -> normalized g ->
  expect (trace_encoding_post M) g =
  (1 + event_probability M (left g) - event_probability M (right g))%:E.
Proof.
move => em ng;
  rewrite /trace_encoding_post
  (application_split_event_expect (relational_judgment.effect_cost em).2(relational_judgment.effect_cost(relational_judgment.complement_effect em)).2 ng.1)
  (theory_event_complement em (normalized_marginals ng).2.1)
  (right_marginal_mass ng.1.1 ng.1.2.1) ng.2.
congr EFin;
  ring.
Qed.
Lemma trace_distance_encoding : (forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
have bs := @split_bounded S S Hq Hq B1 B2 b1 b2.
have sp := admissible_bounded_statement bs.
have ap := quantum_guard_admissible_statement X (shift_admissible_statement 1 sp).
split.
- move => cont M em.
  split;
    first exact: ac1.
  split;
    first exact: ac2.
  apply/(proj1 (@ast_exact_primary_statement _ _ c1 c2 ap
    (admissible_bounded_statement (@split_bounded S S Hq Hq
      M (fun s => \1 - M s)(relational_judgment.effect_cost em).2(relational_judgment.effect_cost(relational_judgment.complement_effect em)).2)) ac1 ac2)).
  split;
    first exact: ap.
  split;
    first exact: admissible_bounded_statement (@split_bounded S S Hq Hq
    M (fun s => \1 - M s)(relational_judgment.effect_cost em).2(relational_judgment.effect_cost(relational_judgment.complement_effect em)).2).
  move => g ng;
    have[out ew] := normalized_output_witness ac1 ac2 ng.
  have no := exact_witness_normalized ac1 ac2 ng ew.
  exists out;
    split;
    first exact: ew.
  rewrite /trace_encoding_pre (quantum_guard_expect X (shift_admissible_statement 1 sp) ng.1)
    (shifted_split_expect b1 b2 ng) (theory_trace_post_expect em no).
  case: (@projective_expect_cases [the countType of (S * S)%type] Hjoint X g ng.1) => [zg|ig].
  + have supp := proj1 (@projective_zero_statement _ _ X g ng.1)zg.
    have[nl nr] := normalized_marginals ng.
    have rel : related X (left g)(right g).
      exists g;
      split;
      last exact: supp.
      split;
      first exact: nl.1.
      split;
      first exact: nr.1.
      split;
      first exact: ng.1.
      by split.
    have norml := run_normalized ac1 nl.
    have normr := run_normalized ac2 nr.
    have h := proj1 (@trace_distance_variational _ _ _ norml normr)
      (cont _ _ nl nr rel) M em.
    have zrel : expect (projective X)g = 0%E := zg.
    rewrite zrel add0e lee_fin.
    rewrite /left /right ew.2.2.2.1 ew.2.2.2.2.
    have hh := lerD h (lexx (1 : R)).
    have e1 : forall x y : R, (x - y) + 1 = 1 + x - y by move => x y;
      ring.
    have e2 : forall x y : R, (x + y) + 1 = 1 + x + y by move => x y;
      ring.
    by move: hh;
      rewrite e1 e2.
  + have irel : expect (projective X)g = +oo%E := ig.
    by rewrite irel addye // leey.
- move => jud d e nd ne [g[eg sg]].
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    by rewrite - (left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1) eg.2.2.2.1 nd.2.
  apply/(proj2 (@trace_distance_variational _ _ _ (run_normalized ac1 nd)(run_normalized ac2 ne))).
  move => M em;
    have [_[_ hp]] := jud M em.
  have [_[_ v]] := (proj2 (@ast_exact_primary_statement _ _ c1 c2 hp.1 hp.2.1 ac1 ac2)) hp.
  have[out[ew cost]] := v g ng.
  have no := exact_witness_normalized ac1 ac2 ng ew.
  have zrel : expect (projective X)g = 0%E :=
    proj2 (@projective_zero_statement _ _ X g ng.1)sg.
  rewrite /trace_encoding_pre (quantum_guard_expect X (shift_admissible_statement 1 sp) ng.1)
    (shifted_split_expect b1 b2 ng) (theory_trace_post_expect em no) zrel add0e lee_fin in cost.
  rewrite /left /right ew.2.2.2.1 ew.2.2.2.2 in cost.
  rewrite /left /right eg.2.2.2.1 eg.2.2.2.2 in cost.
  have alg : forall x y a b : R, (1 + x - y <= 1 + a + b) = (x - y <= a + b).
    move => x y a b;
    have ee : 1 + x - y = 1 + (x - y) by ring.
    by rewrite ee - addrA lerD2l.
  by move: cost;
    rewrite alg.
Qed.

(* TransportLipschitzSemantic *)

Lemma transport_lipschitz : (forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 nq a0 ac1 ac2.
have aq := admissible_nonnegative_statement nq.
have sa := scale_admissible_statement a0 aq.
split.
- move => cont;
    split;
    first exact: ac1.
  split;
    first exact: ac2.
  apply/(proj1 (@ast_exact_primary_statement _ _ c1 c2 sa aq ac1 ac2)).
  split;
    first exact: sa.
  split;
    first exact: aq.
  move => g ng.
  have[nl nr] := @normalized_marginals _ _ Hq Hq g ng.
  have ol := run_normalized ac1 nl.
  have orr := run_normalized ac2 nr.
  have[out[ew eq]] := @transport_attained_statement _ _ Hq Hq Q
    (run c1 (left g)) (run c2 (right g))
    aq ol.1 orr.1 (eq_trans ol.2 (esym orr.2)).
  exists out;
    split;
    first exact: ew.
  rewrite /expect eq (expect_scale_statement a0 aq ng.1).
  apply: (le_trans (cont _ _ nl nr)).
  apply: lee_wpmul2l;
    first by rewrite lee_fin.
  apply: ereal_inf_lbound;
    exists g;
    split;
    last by[].
  split;
    first exact: nl.1.
  split;
    first exact: nr.1.
  split;
    first exact: ng.1.
  by split.
- move => [_[_ hp]] d e nd ne.
  have [_[_ vv]] := (proj2 (@ast_exact_primary_statement _ _ c1 c2 sa aq ac1 ac2)) hp.
  have[g[eg eq]] := @transport_attained_statement _ _ Hq Hq Q d e
    aq nd.1 ne.1 (eq_trans nd.2 (esym ne.2)).
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    by rewrite - (@left_marginal_mass _ _ Hq Hq g eg.2.2.1.1 eg.2.2.1.2.1) eg.2.2.2.1 nd.2.
  have[out[ew cost]] := vv g ng.
  have bound : (transport Q (run c1 d) (run c2 e) <=
    assertion.expect Q out)%E.
    apply: ereal_inf_lbound;
    exists out;
    split;
    last by[].
    by move: ew;
    rewrite /exact_witness /left /right eg.2.2.2.1 eg.2.2.2.2.
  apply: (le_trans bound).
  by move: cost;
    rewrite /expect (expect_scale_statement a0 aq ng.1) eq.
Qed.

(* ApplicationSpecializations *)

Lemma general_trace_distance_encoding : (forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid_partial (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
have base := @trace_distance_encoding X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
split.
- move => h M em;
    exact: ((proj1 base h M em).2.2).
- move => h;
    apply: (proj2 base) => M em;
    split => //;
    split => //;
    exact: h M em.
Qed.
Lemma lics25_trace_distance_encoding : (forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid_partial_nonnegative (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
have base := @general_trace_distance_encoding X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
split.
- move => h M em;
    split;
    first exact: trace_pre_nonnegative n1 n2.
  split;
    first exact: theory_trace_post_nonnegative em.
  exact: proj1 base h M em.
- move => h;
    apply: (proj2 base) => M em;
    exact: (h M em).2.2.
Qed.
Lemma general_transport_lipschitz : (forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid_partial (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 nq a0 ac1 ac2.
have base := @transport_lipschitz Q a c1 c2 nq a0 ac1 ac2.
split.
- move => h;
    exact: (proj1 base h).2.2.
- move => h;
    apply: (proj2 base);
    split => //;
    by split.
Qed.
Lemma lics25_transport_lipschitz : (forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid_partial_nonnegative (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 nq a0 ac1 ac2.
have base := @general_transport_lipschitz Q a c1 c2 nq a0 ac1 ac2.
split.
- move => h;
    split;
    first exact: scale_nonnegative a0 nq.
  split => //;
    exact: proj1 base h.
- move => h;
    exact: proj2 base h.2.2.
Qed.
Lemma general_bounded_equivalence_encoding : (forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid_partial (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F ac1 ac2 r1 r2.
have base := @bounded_equivalence_encoding c1 c2 E F ac1 ac2 r1 r2.
split.
- move => h Y Z n feas;
    exact: ((proj1 base h Y Z n feas).2.2).
- move => h;
    apply: (proj2 base) => Y Z n feas;
    split => //;
    split => //;
    exact: h Y Z n feas.
Qed.

Lemma lics25_bounded_equivalence_encoding : (forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid_partial_nonnegative (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F ac1 ac2 r1 r2.
have base := @general_bounded_equivalence_encoding c1 c2 E F ac1 ac2 r1 r2.
split.
- move => h Y Z n feas;
    split;
    first exact: bounded_pre_nonnegative.
  split;
    first exact: bounded_post_nonnegative feas.
  exact (proj1 base h Y Z n feas).
- move => h;
    apply: (proj2 base) => Y Z n feas;
    exact: (h Y Z n feas).2.2.
Qed.

Lemma general_privacy_adjacency_encoding : (forall Adj alpha delta c,
  1 <= alpha -> 0 <= delta -> ast c ->
  (privacy Adj alpha delta c <-> forall M, unary_effect M ->
    partial_under (marginal_side Adj) (constant (alpha + delta)) c c
      (split M (fun s => alpha%:C *: (\1 - M s))))).
Proof.
move => Adj alpha delta c al1 de0 ac.
have a0 : 0 <= alpha := le_trans ler01 al1.
have np := constant_nonnegative (addr_ge0 a0 de0).
have base := @privacy_adjacency_encoding_statement Adj alpha delta c al1 de0 ac.
have witnesses (g : joint_state) : normalized g -> forall out,
  (partial_witness c c g out <-> exact_witness c c g out).
  move => ng out;
  have [nl nr] := normalized_marginals ng.
  exact: (@partial_exact_normalized_statement _ _ Hq Hq _ _ out (run_normalized ac nl) (run_normalized ac nr)).
split.
- move => h M em;
    split;
    first exact: admissible_nonnegative_statement np.
  split;
    first exact: admissible_nonnegative_statement (theory_privacy_post_nonnegative em a0).
  move => g ng adj;
    have [out[ew cost]] := proj1 base h M em g ng adj.
  exists out;
    split.
  + exact (proj2 (witnesses g ng out) ew).
  + exact cost.
- move => h;
    apply: (proj2 base) => M em g ng adj.
  have [out[pw cost]] := (h M em).2.2 g ng adj.
  exists out;
    split.
  + exact (proj1 (witnesses g ng out) pw).
  + exact cost.
Qed.
Lemma lics25_privacy_adjacency_encoding : (forall Adj alpha delta c,
  1 <= alpha -> 0 <= delta -> ast c ->
  (privacy Adj alpha delta c <-> forall M, unary_effect M ->
    cost_under (marginal_side Adj) (constant (alpha + delta)) c c
      (split M (fun s => alpha%:C *: (\1 - M s))))).
Proof.
move => Adj alpha delta c al1 de0 ac.
have a0 : 0 <= alpha := le_trans ler01 al1.
have np := constant_nonnegative (addr_ge0 a0 de0).
have base := @general_privacy_adjacency_encoding Adj alpha delta c al1 de0 ac.
split.
- move => h M em;
    split;
    first exact np.
  split;
    first exact: theory_privacy_post_nonnegative em a0.
  exact: (proj1 base h M em).2.2.
- move => h;
    apply: (proj2 base) => M em.
  have [np' [nq v]] := h M em.
  split;
    first exact: admissible_nonnegative_statement np'.
  split;
    first exact: admissible_nonnegative_statement nq.
  exact: v.
Qed.

(* BoundedEquivalence *)

Lemma bounded_equivalence_derivability : (forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> LICS26.derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F ac1 ac2 r1 r2.
rewrite (bounded_equivalence_encoding ac1 ac2 r1 r2).
split => tests Y Z n feas.
- apply: (proj2 (@LICS26.core_sound_complete_statement _ _ _ _));
    exact: tests Y Z n feas.
- apply: (proj1 (@LICS26.core_sound_complete_statement _ _ _ _));
    exact: tests Y Z n feas.
Qed.

(* DiamondMatrixBase *)

Lemma matrix_marginal_den1 (H : chsType) (x : 'End(tensor_space H H)) :
  x \is den1lf ->
  (@ptracef2 H H H _ _ x) \is den1lf /\ (@ptracef1 H H H _ _ x) \is den1lf.
Proof.
move => dx;
  split;
  apply/den1lfP;
  split.
- exact: ptrace_left_positive (den1lf_psd dx).
- by rewrite - trlf_ptrace2f (den1lf_trlf dx).
- exact: ptrace_right_positive (den1lf_psd dx).
- by rewrite - trlf_ptrace1f (den1lf_trlf dx).
Qed.

Section Finite.
Context{H : chsType}.
Lemma effect_difference_test (rho sigma : 'End(H))(eps : R) :
  rho \is den1lf -> sigma \is den1lf ->
  (Re (trfnorm (rho - sigma)) <= 2 * eps <-> forall M : 'End(H), M \is obslf ->
  Re (\Tr(M \o rho)) - Re (\Tr(M \o sigma)) <= eps).
Proof.
move => dr ds;
  have hr := den1lf_herm dr;
  have hs := den1lf_herm ds.
have hx : rho - sigma \is hermlf by rewrite hermlfE adjfB (hermlf_adjE hr) (hermlf_adjE hs).
have tz : Re (\Tr(rho - sigma)) = 0 by rewrite linearB/= !raddfB/= (den1lf_trlf dr)(den1lf_trlf ds)subrr.
have opt := positive_spectral_trace hx;
  rewrite tz addr0 in opt.
have diff M : Re (\Tr(M \o rho)) - Re (\Tr(M \o sigma)) =
  Re (\Tr(M \o (rho - sigma))) by rewrite linearBr linearB/= raddfB.
have two : 0 < (2 : R) by rewrite ltr0n.
split.
- move => bd M em;
    rewrite diff.
  apply: (le_trans (effect_trace_positive_bound hx em)).
  have h := bd;
    rewrite - opt in h;
    by move: h;
    rewrite ler_pM2l.
- move => test;
    have h := test _ (positive_spectral_effect_obs (rho - sigma)).
  rewrite diff in h;
    rewrite - opt;
    by rewrite ler_pM2l.
Qed.
Lemma symmetric_density (rho : 'End(H)) :
  rho \is den1lf -> symmetric_coupling rho \is den1lf.
Proof.
move => dr;
  apply/den1lfP;
  split;
  first exact: symmetric_coupling_psd (den1lf_psd dr).
by rewrite trlf_ptrace2f symmetric_coupling_left ?den1lf_psd// (den1lf_trlf dr).
Qed.
Lemma matrix_product_exact (rho sigma : 'End(H)) :
  rho \is den1lf -> sigma \is den1lf ->
  matrix_exact rho sigma (tensor_op rho sigma).
Proof.
move => dr ds;
  split;
  first exact: den1lf_den (tenf_den1 _ dr ds).
split.
- by rewrite ptracef2_tens (den1lf_trlf ds)scale1r.
- by rewrite ptracef1_tens (den1lf_trlf dr)scale1r.
Qed.
End Finite.

Section Model.

Local Notation W := (@default_tchsType Hjoint Hjoint).
Lemma reference_positive (E : 'QC(Hq))(rho : 'End(Hjoint)) :
  rho \is psdlf -> reference_lift E rho \is psdlf.
Proof.
move => pr.
have cp : tensor_map E (\:1 : 'SO(Hq)) \is cpmap.
  exact: (@cpmap_tens Hq Hq Hq Hq Hjoint Hjoint E (\:1 : 'SO(Hq))(@is_cpmap _ _ E)(@is_cpmap _ _ (\:1 : 'QC(Hq)))).
exact: (cp_psdP (CPMap_Build cp)pr).
Qed.
Lemma reference_density (E : 'QC(Hq))(rho : 'End(Hjoint)) :
  rho \is den1lf -> reference_lift E rho \is den1lf.
Proof.
move => dr;
  apply/den1lfP;
  split;
  first exact: reference_positive (den1lf_psd dr).
have tp : tensor_map E (\:1 : 'SO(Hq)) \is tpmap.
  exact (@tpmap_tens Hq Hq Hq Hq Hjoint Hjoint E (\:1 : 'SO(Hq)) (@is_tpmap Hq Hq E) (@is_tpmap Hq Hq (\:1 : 'QC(Hq)))).
move/tpmapP : tp => ht.
by rewrite /reference_lift ht (den1lf_trlf dr).
Qed.
Lemma diamond_pre_wf eps : block_wf (diamond_matrix_pre eps).
Proof.
rewrite /block_wf /diamond_matrix_pre /finite_part/=.
apply/hermlfP;
  rewrite adjfZ adjf1 conj_Creal//.
apply/complex_realP;
  exists(1 + eps);
  reflexivity.
Qed.
Lemma diamond_post_wf M : M \is obslf -> block_wf (diamond_matrix_post M).
Proof.
move => em.
change (((M \⊗ (\1 : 'End(Hjoint))) + ((\1 : 'End(Hjoint)) \⊗ (\1 - M)) : 'End(W)) \is hermlf).
have hi : (\1 : 'End(Hjoint)) \is hermlf by exact: is_hermlf.
have hm := obslf_herm em.
have hc : (\1 - M) \is hermlf by rewrite hermlfE adjfB adjf1 (hermlf_adjE hm).
exact (@hermlfD W _ _ (@tenf_herm Hjoint Hjoint W M \1 hm hi) (@tenf_herm Hjoint Hjoint W \1 (\1 - M) hi hc)).
Qed.
Lemma diamond_post_trace M rho sigma out :
  M \is obslf -> rho \is den1lf -> sigma \is den1lf ->
  matrix_exact rho sigma out ->
  block_expect (diamond_matrix_post M)out =
  (1 + Re (\Tr(M \o rho)) - Re (\Tr(M \o sigma)))%:E.
Proof.
move => em dr ds ex.
rewrite /diamond_matrix_post /block_embed
  /block_expect /domain /finite_part /=
  !comp_lfun1l comp_lfun1r eqxx.
rewrite tensor_pairing_statement ex.2.1 ex.2.2 linearBl linearB/= comp_lfun1l (den1lf_trlf ds) ?raddfD ?raddfB/=.
congr EFin;
  ring.
Qed.
Lemma diamond_pre_trace eps (g : 'End(W)) :
  g \is den1lf ->
  block_expect (diamond_matrix_pre eps)g =
  if matrix_symmetric_projection Hjoint \o g \o matrix_symmetric_projection Hjoint == g
  then (1 + eps)%:E else +oo%E.
Proof.
move => dg;
  rewrite /block_expect /diamond_matrix_pre
  /domain /finite_part/=.
case: ifP => //supp.
by rewrite - comp_lfunZl comp_lfun1l linearZ/=(den1lf_trlf dg)mulr1.
Qed.
Lemma finite_reference_effects E F eps :
  (finite_reference_difference E F <= (2 * eps)%:E)%E <->
  forall rho : 'End(Hjoint), rho \is den1lf -> forall M : 'End(Hjoint), M \is obslf ->
  Re (\Tr(M \o reference_lift E rho)) -
  Re (\Tr(M \o reference_lift F rho)) <= eps.
Proof.
split.
- move => bd rho dr;
    apply: (proj1 (effect_difference_test eps (reference_density E dr)(reference_density F dr))).
  have ub : ((Re (trfnorm (reference_lift E rho - reference_lift F rho)))%:E <= finite_reference_difference E F)%E.
    apply: ereal_sup_ubound;
    exists rho;
    split;
    first exact: dr.
    reflexivity.
  have h := le_trans ub bd;
    by move: h;
    rewrite lee_fin.
- move => tests;
    apply: ge_ereal_sup => r[rho[dr -> ]];
    rewrite lee_fin.
  exact: (proj2 (effect_difference_test eps (reference_density E dr)(reference_density F dr)))(tests rho dr).
Qed.
Lemma matrix_hoare_effects E F eps :
  (forall M : 'End(Hjoint), M \is obslf -> matrix_cost_valid (diamond_matrix_pre eps)
  (reference_lift E)(reference_lift F)(diamond_matrix_post M)) <->
  forall rho : 'End(Hjoint), rho \is den1lf -> forall M : 'End(Hjoint), M \is obslf ->
  Re (\Tr(M \o reference_lift E rho)) -
  Re (\Tr(M \o reference_lift F rho)) <= eps.
Proof.
split.
- move => valid rho dr M em.
  have[wp[wq v]] := valid M em.
  have dg := symmetric_density dr.
  have[out[ex cost]] := v (symmetric_coupling rho)dg.
  rewrite symmetric_coupling_left ?symmetric_coupling_right ?den1lf_psd// in ex.
  rewrite (diamond_post_trace em (reference_density E dr)(reference_density F dr)ex)
    (diamond_pre_trace eps dg)symmetric_coupling_supported eqxx lee_fin in cost.
  have alg : forall x y z : R, (1 + x - y <= 1 + z) -> x - y <= z.
    move => x y z;
    have ee : 1 + x - y = 1 + (x - y) by ring.
    by rewrite ee lerD2l.
  exact: alg cost.
- move => tests M em;
    split;
    first exact: diamond_pre_wf.
  split;
    first exact: diamond_post_wf em.
  move => g dg;
    have[dl dr] := matrix_marginal_den1 dg.
  have ed := reference_density E dl;
    have fd := reference_density F dr.
  exists(tensor_op (reference_lift E (@ptracef2 Hjoint Hjoint Hjoint W W g))
    (reference_lift F (@ptracef1 Hjoint Hjoint Hjoint W W g))).
  have ex := matrix_product_exact ed fd;
    split;
    first exact: ex.
  rewrite (diamond_post_trace em ed fd ex)(diamond_pre_trace eps dg).
  case: ifP => [supp|_];
    last exact: leey.
  have eqm := symmetric_support_marginals (eqP supp).
  rewrite - eqm lee_fin.
  have t := tests _ dl M em.
  have ee : forall x y : R, 1 + x - y = 1 + (x - y) by move => x y;
    ring.
  by rewrite ee lerD2l.
Qed.
End Model.

(* DiamondReference *)

Lemma diamond_finite_reference_statement : (forall E F,
  diamond_difference E F = finite_reference_difference E F).
Proof.
move => E F.
pose H := Hq.
pose D : 'SO(H) := (E : 'SO(H)) - (F : 'SO(H)).
have hp : forall X, D X^A = (D X)^A.
  move => X;
  rewrite/D!soE adjfB !tensor_support.cp_adjoint;
  reflexivity.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- have[rho[dr val]] := tensor_support.density_optimizer hp.
  rewrite/diamond_difference - val.
  apply: ereal_sup_ubound;
    exists rho;
    split;
    first exact: dr.
  by rewrite/D tensoBl !soE.
- apply/ereal_supP => r[rho[dr -> ]].
  rewrite/diamond_difference lee_fin.
  have bound := @stable_ipsonormTP 1 H H H D (@default_tchsType H H)(@default_tchsType H H) rho.
  rewrite (trfnorm_den1 dr)mulr1/D tensoBl !soE in bound.
  by move: bound;
    rewrite lecE/= => /andP[].
Qed.

(* DiamondMatrixHoare *)

Lemma diamond_matrix_hoare_encoding_statement : (forall E F epsilon,
  0 <= epsilon ->
  ((diamond_difference E F <= (2 * epsilon)%:E)%E <->
    forall M : 'End(Hjoint), M \is obslf ->
      matrix_cost_valid (diamond_matrix_pre epsilon)
        (reference_lift E) (reference_lift F) (diamond_matrix_post M))).
Proof.
move => E F eps ep.
rewrite diamond_finite_reference_statement.
exact: (iff_trans (finite_reference_effects E F eps)
  (iff_sym (matrix_hoare_effects E F eps))).
Qed.

(* UnitKernelMatrix *)

Lemma kernel_matrix_exact (H : chsType) (E F : 'QC(H))
  (P Q : block (tensor_space H H)) :
  admissible (fun _ : unit * unit => P) ->
  admissible (fun _ : unit * unit => Q) ->
  (matrix_cost_valid P E F Q <->
  kernel_partial_under (fun _ => True) (fun _ : unit * unit => P)
  (unit_kernel E) (unit_kernel F) (fun _ : unit * unit => Q)).
Proof.
move => ap aq;
  split.
- move => [wp[wq v]];
    split => //;
    split => // g ng _.
  have dg := pair_normalized_density ng.
  have [dl dr] := @relational_judgment.marginal_den1 _ (g (tt, tt)) dg.
  have el := qc_den1lf E (Den1Lf_Build dl).
  have fr := qc_den1lf F (Den1Lf_Build dr).
  have [out[ex cost]] := v (g (tt, tt)) dg.
  exists (fun _ : unit * unit => out);
    split.
  + rewrite unit_left unit_right !unit_kernel_run.
    apply: (proj2 (@partial_exact_normalized_statement _ _ H H _ _ _ (constant_normalized el) (constant_normalized fr))).
    exact: constant_exact_matrix el fr ex.
  + rewrite (pair_expect aq (pair_constant_wf ex.1)) (pair_expect ap ng.1).
    exact: cost.
- move => [_[_ v]];
    split;
    first exact: ap.1 (tt, tt).
  split;
    first exact: aq.1 (tt, tt).
  move => rho dg.
  have ng := pair_constant_normalized dg.
  have [out[pw cost]] := v (fun _ : unit * unit => rho) ng I.
  have [dl dr] := @relational_judgment.marginal_den1 _ rho dg.
  have el := qc_den1lf E (Den1Lf_Build dl).
  have fr := qc_den1lf F (Den1Lf_Build dr).
  rewrite unit_left unit_right !unit_kernel_run in pw.
  have ex : exact_coupling
      (fun _ : unit => E (@ptracef2 H H H _ _ rho))
      (fun _ : unit => F (@ptracef1 H H H _ _ rho)) out :=
    (proj1 (@partial_exact_normalized_statement _ _ H H _ _ _ (constant_normalized el) (constant_normalized fr))) pw.
  exists (out (tt, tt));
    split;
    first exact: singleton_matrix_coupling ex.
  rewrite (pair_expect aq ex.2.2.1) (pair_expect ap ng.1) in cost.
  exact: cost.
Qed.

(* DiamondSpecializations *)

Lemma general_diamond_matrix_hoare_encoding : (forall E F epsilon,
  0 <= epsilon ->
  ((diamond_difference E F <= (2 * epsilon)%:E)%E <->
    forall M : 'End(Hjoint), M \is obslf ->
      kernel_partial_under (fun _ => True)
        (fun _ : unit * unit => diamond_matrix_pre epsilon)
        (unit_kernel (reference_channel E)) (unit_kernel (reference_channel F))
        (fun _ : unit * unit => diamond_matrix_post M))).
Proof.
move => E F epsilon ep.
have np := diamond_pre_nonnegative ep.
have base := @diamond_matrix_hoare_encoding_statement E F epsilon ep.
split.
- move => h M em.
  apply: (proj1 (kernel_matrix_exact (reference_channel E)
    (reference_channel F) (admissible_nonnegative_statement np)
    (admissible_nonnegative_statement (diamond_post_nonnegative em)))).
  exact: proj1 base h M em.
- move => h;
    apply: (proj2 base) => M em.
  apply: (proj2 (kernel_matrix_exact (reference_channel E)
    (reference_channel F) (admissible_nonnegative_statement np)
    (admissible_nonnegative_statement (diamond_post_nonnegative em)))).
  exact: h M em.
Qed.
(* VIII.5 at the generic finite-reference kernel interface.  The
   two nonnegativity conjuncts restrict the same primary kernel judgment
   to this paper's nonnegative assertion class. *)
Lemma lics25_diamond_matrix_hoare_encoding : (forall E F epsilon,
  0 <= epsilon ->
  ((diamond_difference E F <= (2 * epsilon)%:E)%E <->
    forall M : 'End(Hjoint), M \is obslf ->
      nonnegative (fun _ : unit * unit => diamond_matrix_pre epsilon) /\
      nonnegative (fun _ : unit * unit => diamond_matrix_post M) /\
      kernel_partial_under (fun _ => True)
        (fun _ : unit * unit => diamond_matrix_pre epsilon)
        (unit_kernel (reference_channel E)) (unit_kernel (reference_channel F))
        (fun _ : unit * unit => diamond_matrix_post M))).
Proof.
move => E F epsilon ep.
have base := @general_diamond_matrix_hoare_encoding E F epsilon ep.
split.
- move => h M em;
    split;
    first exact: diamond_pre_nonnegative ep.
  split;
    first exact: diamond_post_nonnegative em.
  exact: proj1 base h M em.
- move => h;
    apply: (proj2 base) => M em;
    exact: (h M em).2.2.
Qed.

(* ScalarState *)

Lemma scalar_dim : dim scalar_space = 1%N.
Proof.
by rewrite /scalar_space - ihb_dim_cast card_unit.
Qed.
Lemma scalar_joint_dim : dim scalar_joint_space = 1%N.
Proof.
by rewrite /scalar_joint_space dim_prod !scalar_dim.
Qed.

Lemma dim_one_matrix (n : nat) (M : 'M[C]_n) : n = 1%N -> M = (\tr M) *: 1%:M.
Proof.
move => en;
  subst n.
by rewrite trace_mx11 [LHS]mx11_scalar scale_scalar_mx mulr1.
Qed.
Lemma dim_one_operator (H : chsType) (X : 'End(H)) :
  dim H = 1%N -> X = (\Tr X) *: \1.
Proof.
move => hd;
  apply/h2mx_inj;
  rewrite linearZ/= h2mx1 lftrace_ebE.
exact: dim_one_matrix.
Qed.
Lemma scalar_trace (H : chsType) (r : R) : dim H = 1%N ->
  \Tr (r%:C *: (\1 : 'End(H))) = r%:C.
Proof.
by move => hd;
  rewrite linearZ/= lftrace1 hd mulr1.
Qed.
Lemma scalar_norm (H : chsType) (r : R) : dim H = 1%N ->
  `|r%:C *: (\1 : 'End(H))| = `|r|%:C.
Proof.
by move => hd;
  rewrite normrZ trfnormE trfnorm1 hd mulr1 - realc_norm.
Qed.

Lemma scalar_psd (H : chsType) (r : R) : dim H = 1%N ->
  ((r%:C *: (\1 : 'End(H))) \is psdlf) = (0 <= r).
Proof.
move => hd;
  apply/idP/idP.
- move => p;
    have h := psdlf_trlf p;
    by move: h;
    rewrite (scalar_trace r hd) lecR.
- move => r0;
    apply: psdlfZ;
    first by rewrite lecR.
  exact: is_psdlf.
Qed.

Lemma scalar_summable (I : countType) (H : chsType) (mu : I -> R) :
  dim H = 1%N -> summable mu -> summable (fun i => (mu i)%:C *: (\1 : 'End(H))).
Proof.
move => hd sm;
  have [M M0 Mb] := summable_bounded (Summable.build sm).
apply/summableW;
  exists M%:C => F.
rewrite /psum;
  under eq_bigr do rewrite (scalar_norm _ hd).
by rewrite - rmorph_sum/= lecR;
  exact: Mb.
Qed.
Lemma scalar_raw_mass (I : countType) (H : chsType) (mu : I -> R) :
  dim H = 1%N -> summable mu ->
  raw_mass (fun i => (mu i)%:C *: (\1 : 'End(H))) = sum mu.
Proof.
move => hd sm;
  rewrite - (trace_weights_mass (scalar_summable hd sm)).
apply: eq_sum => i;
  by rewrite (scalar_trace _ hd).
Qed.
Lemma scalar_wf (I : countType) (H : chsType) (mu : I -> R) :
  dim H = 1%N ->
  (classical_state_wf mu <-> state_wf (fun i => (mu i)%:C *: (\1 : 'End(H)))).
Proof.
move => hd;
  split.
- move => [pos[sm mb]];
    split.
  + by move => i;
      rewrite (scalar_psd _ hd).
  + split;
      first exact: scalar_summable hd sm.
    by rewrite (scalar_raw_mass hd sm).
- move => [pos[sm mb]];
    have smu : summable mu.
    have h := trace_weights_summable sm.
    have eqf : (fun i => Re (\Tr ((mu i)%:C *: (\1 : 'End(H))))) = mu.
      apply/funext => i;
      by rewrite (scalar_trace _ hd).
    by rewrite eqf in h.
  split;
    first by move => i;
    move: pos => /(_ i);
    rewrite (scalar_psd _ hd).
  split;
    first exact smu.
  by move: mb;
    rewrite (scalar_raw_mass hd smu).
Qed.
Lemma scalar_state_wf_statement : (forall (I : countType) (mu : I -> R),
  classical_state_wf mu <-> state_wf (scalar_state mu)).
Proof.
move => I mu;
  exact: scalar_wf scalar_dim.
Qed.

Lemma real_complex_sum (I : countType) (mu : I -> R) : summable mu ->
  sum (fun i => (mu i)%:C) = (sum mu)%:C.
Proof.
move => sm;
  apply: cvg_lim;
  first exact: norm_hausdorff.
have cv : psum mu @ totally --> sum mu.
  exact/cvgP/(summable_cvg (f := Summable.build sm)).
have rc : (fun F => (psum mu F)%:C) @ totally --> (sum mu)%:C.
  apply: continuous_cvg => //;
  exact: rc_continuous.
have ep : (fun F => (psum mu F)%:C) = psum (fun i => (mu i)%:C).
  apply/funext => F;
  by rewrite /psum rmorph_sum.
by rewrite ep in rc.
Qed.
Lemma scalar_sum (I : countType) (H : chsType) (mu : I -> R) :
  dim H = 1%N -> summable mu ->
  sum (fun i => (mu i)%:C *: (\1 : 'End(H))) = (sum mu)%:C *: \1.
Proof.
move => hd sm;
  rewrite (dim_one_operator (sum (fun i => (mu i)%:C *: (\1 : 'End(H)))) hd).
congr (_ *: _);
  rewrite - (raw_trace_sum (scalar_summable hd sm)).
transitivity (sum (fun i => (mu i)%:C));
  last exact: real_complex_sum sm.
by apply: eq_sum => i;
  rewrite (scalar_trace _ hd).
Qed.
Lemma scalar_readout_psd (I : countType) (H : chsType) (d : I -> 'End(H)) :
  dim H = 1%N -> (forall i, d i \is psdlf) ->
  d = (fun i => (scalar_readout d i)%:C *: (\1 : 'End(H))).
Proof.
move => hd pd;
  apply/funext => i.
transitivity ((\Tr(d i)) *: (\1 : 'End(H)));
  first exact: dim_one_operator (d i) hd.
congr (_ *: _);
  symmetry;
  exact: RRe_real (ger0_real (psdlf_trlf (pd i))).
Qed.
Lemma scalar_ptrace_left (r : R) :
  @ptracef2 scalar_space scalar_space scalar_space
  scalar_joint_space scalar_joint_space (r%:C *: \1) = r%:C *: \1.
Proof.
rewrite linearZ/= - (@tenf11 scalar_space scalar_space scalar_joint_space).
by rewrite ptracef2_tens lftrace1 scalar_dim scale1r.
Qed.
Lemma scalar_ptrace_right (r : R) :
  @ptracef1 scalar_space scalar_space scalar_space
  scalar_joint_space scalar_joint_space (r%:C *: \1) = r%:C *: \1.
Proof.
rewrite linearZ/= - (@tenf11 scalar_space scalar_space scalar_joint_space).
by rewrite ptracef1_tens lftrace1 scalar_dim scale1r.
Qed.

Lemma scalar_marginals (I J : countType) (pi : I * J -> R) : summable pi ->
  marginal_left (scalar_joint pi) =
  scalar_state (fun i => sum (fun j => pi (i, j))) /\
  marginal_right (scalar_joint pi) =
  scalar_state (fun j => sum (fun i => pi (i, j))).
Proof.
move => sp.
have spc : summable (fun ij => (pi ij)%:C).
  have st := trace_summable (scalar_summable scalar_dim sp).
  have ef : (fun ij => \Tr((pi ij)%:C *: (\1 : 'End(scalar_space)))) = (fun ij => (pi ij)%:C).
    apply/funext => ij;
    exact: scalar_trace _ scalar_dim.
  by rewrite ef in st.
have rows i : summable (fun j => pi (i, j)).
  exact: real_part_summable ((summable_curry spc).1 i).
have cols j : summable (fun i => pi (i, j)).
  exact: real_part_summable ((summable_curry_swap spc).1 j).
split;
  apply/funext => i.
- rewrite /marginal_left.
  transitivity (sum (fun j => (pi (i, j))%:C *: (\1 : 'End(scalar_space)))).
  + apply: eq_sum => j;
      exact: scalar_ptrace_left.
  + exact (@scalar_sum J scalar_space (fun j => pi (i, j)) scalar_dim (rows i)).
- rewrite /marginal_right.
  transitivity (sum (fun j => (pi (j, i))%:C *: (\1 : 'End(scalar_space)))).
  + apply: eq_sum => j;
      exact: scalar_ptrace_right.
  + exact (@scalar_sum I scalar_space (fun j => pi (j, i)) scalar_dim (cols i)).
Qed.
Lemma scalar_state_injective (I : Type) : injective (@scalar_state I).
Proof.
move => mu nu eq;
  apply/funext => i.
have h := congr1 (fun d => Re (\Tr (d i))) eq.
by move: h;
  rewrite /scalar_state !(scalar_trace _ scalar_dim).
Qed.
Lemma scalar_coupling_statement : (forall (I J : countType)
  (mu : I -> R) (nu : J -> R) (pi : (I * J)%type -> R),
  classical_coupling mu nu pi <->
    exact_coupling (scalar_state mu) (scalar_state nu) (scalar_joint pi)).
Proof.
move => I J mu nu pi;
  split.
- move => [wm[wn[wp[ml mr]]]].
  have [el er] := scalar_marginals wp.2.1.
  split;
    first exact: (proj1 (@scalar_state_wf_statement I mu) wm).
  split;
    first exact: (proj1 (@scalar_state_wf_statement J nu) wn).
  split;
    first exact: (proj1 (@scalar_wf [the countType of (I * J)%type] scalar_joint_space pi scalar_joint_dim) wp).
  split.
  + rewrite el;
      congr scalar_state;
      apply/funext => i;
      exact: ml.
  + rewrite er;
      congr scalar_state;
      apply/funext => i;
      exact: mr.
- move => [wm[wn[wp[ml mr]]]].
  have wpi := (proj2 (@scalar_wf [the countType of (I * J)%type] scalar_joint_space pi scalar_joint_dim) wp).
  have [el er] := scalar_marginals wpi.2.1.
  split;
    first exact: (proj2 (@scalar_state_wf_statement I mu) wm).
  split;
    first exact: (proj2 (@scalar_state_wf_statement J nu) wn).
  split;
    first exact: wpi.
  split.
  + have eq : (fun i => sum (fun j => pi (i, j))) = mu.
      apply: scalar_state_injective;
      by rewrite - el.
    by move => i;
      rewrite - eq.
  + have eq : (fun j => sum (fun i => pi (i, j))) = nu.
      apply: scalar_state_injective;
      by rewrite - er.
    by move => i;
      rewrite - eq.
Qed.
Lemma scalar_coupling_exhaustive_statement : (forall (I J : countType)
  (mu : I -> R) (nu : J -> R) (g : (I * J)%type -> 'End(scalar_joint_space)),
  exact_coupling (scalar_state mu) (scalar_state nu) g ->
  g = scalar_joint (scalar_readout g) /\ classical_coupling mu nu (scalar_readout g)).
Proof.
move => I J mu nu g eg.
have eqg : g = scalar_joint (scalar_readout g).
  exact: scalar_readout_psd scalar_joint_dim eg.2.2.1.1.
split;
  first exact: eqg.
apply: (proj2 (@scalar_coupling_statement I J mu nu (scalar_readout g))).
by rewrite - eqg.
Qed.

(* ScalarApplications *)

Lemma scalar_cost_lower (I : countType) (c : I -> \bar R) (m : R) :
  (forall i, (m%:E <= c i)%E) -> lower_bound (scalar_cost c) m.
Proof.
move => lb i;
  rewrite /scalar_cost.
case ec : (c i) => [r| |];
  move: (lb i);
  rewrite ec ?lee_fin.
- move => mr;
    rewrite /block_lower_bound /assertion.compressed
    /block_embed /domain /finite_part /=
    !comp_lfun1l !comp_lfun1r.
  exact: scalar_identity_mono mr.
- move => _;
    by rewrite /block_lower_bound /assertion.compressed
    /block_infinity /domain /finite_part /=
    scaler0 !comp_lfun0l.
- by rewrite leeNy_eq.
Qed.
Lemma scalar_cost_admissible_statement : (forall (I : countType)
  (c : I -> \bar R), classical_cost_admissible c -> admissible (scalar_cost c)).
Proof.
move => I c [m lb];
  split.
- move => i;
    rewrite /scalar_cost;
    case: (c i == +oo%E).
  + exact: is_hermlf.
  + have hr : ((fine (c i))%:C : C) \is Num.real.
      by apply/complex_realP;
      exists (fine (c i)).
    by apply/hermlfP;
      rewrite /block_wf /finite_part
      /block_embed /= adjfZ adjf1 (conj_Creal hr).
- exists m;
    exact: scalar_cost_lower lb.
Qed.

Lemma scalar_embed_expect (H : chsType) (r u : R) : dim H = 1%N ->
  block_expect (block_embed (r%:C *: (\1 : 'End(H))))
  (u%:C *: \1) = (r * u)%:E.
Proof.
move => hd;
  rewrite /block_expect /domain
  /finite_part /block_embed /=
  comp_lfun1l comp_lfun1r eqxx - comp_lfunZl comp_lfun1l linearZ/=
  (scalar_trace _ hd) - rmorphM/=.
by [].
Qed.
Lemma scalar_shift_expect (I : Type) (c : I -> \bar R) (m u : R) (i : I) :
  (m%:E <= c i)%E -> 0 <= u ->
  block_expect (block_shift ( - m) (scalar_cost c i))
  (u%:C *: \1) = (u%:E * (c i - m%:E))%E.
Proof.
move => lb u0;
  rewrite /scalar_cost.
case ec : (c i) => [r| |];
  move: lb;
  rewrite ec ?lee_fin.
- move => mr;
    rewrite block_shift_expect (scalar_embed_expect _ _ scalar_joint_dim)
    (scalar_trace _ scalar_joint_dim) - EFinD - EFinB - EFinM.
  rewrite /=.
  congr EFin;
    ring.
- move => _;
    rewrite eqxx.
  case uz : (u == 0).
  + move/eqP : uz => -> ;
      by rewrite rmorph0 scale0r block_zero_trace_statement mul0e.
  + have up : 0 < u by rewrite lt0r uz u0.
    have nz : (u%:C *: (\1 : 'End(scalar_joint_space))) != 0.
      apply/eqP => eq0;
      have t := congr1 (fun X => Re (\Tr X)) eq0.
      move: t;
      rewrite (scalar_trace _ scalar_joint_dim) linear0 /= => eu.
      by move: uz;
      rewrite eu eqxx.
    by rewrite (shifted_infinity_expect _ nz) addye// muleC gt0_mulye// lte_fin.
- by rewrite leeNy_eq.
Qed.
Lemma scalar_expectation_statement : (forall (I J : countType)
  (c : (I * J)%type -> \bar R) (pi : (I * J)%type -> R),
  classical_cost_admissible c -> classical_state_wf pi ->
  assertion.expect (scalar_cost c) (scalar_joint pi) = classical_expect c pi).
Proof.
move => I J c pi ac wp.
have bp : forall i, ((classical_cost_bound c)%:E <= c i)%E.
  exact: xgetPex ac.
have aq := scalar_cost_admissible_statement ac.
have wr := (proj1 (@scalar_wf [the countType of (I * J)%type] scalar_joint_space pi scalar_joint_dim) wp).
rewrite (expect_reference aq wr (scalar_cost_lower bp))
  /expect_with /classical_expect
  (scalar_raw_mass scalar_joint_dim wp.2.1).
congr (_ + _)%E;
  apply: positive_esum_ext => i.
exact: scalar_shift_expect (bp i) (wp.1 i).
Qed.
Lemma scalar_transport_reduction_statement : (forall (I J : countType)
  (c : (I * J)%type -> \bar R) (mu : I -> R) (nu : J -> R),
  classical_cost_admissible c -> classical_state_wf mu -> classical_state_wf nu ->
  transport (scalar_cost c) (scalar_state mu) (scalar_state nu) =
    classical_transport c mu nu).
Proof.
move => I J c mu nu ac wm wn.
congr ereal_inf;
  apply/seteqP;
  split => r.
- move => [g[eg eqr]].
  have [eqg cp] := scalar_coupling_exhaustive_statement eg.
  exists (scalar_readout g);
    split;
    first exact: cp.
  rewrite eqr {1}eqg.
  exact: (@scalar_expectation_statement I J c (scalar_readout g) ac cp.2.2.1).
- move => [pi[cp eqr]].
  exists (scalar_joint pi);
    split;
    first exact: (proj1 (@scalar_coupling_statement I J mu nu pi) cp).
  rewrite eqr;
    exact: esym (@scalar_expectation_statement I J c pi ac cp.2.2.1).
Qed.

(* TraceDistanceApplications *)

Lemma trace_distance_derivability : (forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> LICS26.derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
rewrite (@trace_distance_encoding X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2).
split => all M em.
- apply/(proj2 (@LICS26.core_sound_complete_statement _ _ _ _));
    exact: all M em.
- apply/(proj1 (@LICS26.core_sound_complete_statement _ _ _ _));
    exact: all M em.
Qed.

(* TransportLipschitz *)

Lemma transport_lipschitz_derivability : (forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> LICS26.derives (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 nq a0 ac1 ac2.
rewrite (@LICS26.core_sound_complete_statement).
exact: transport_lipschitz nq a0 ac1 ac2.
Qed.

(* StabilizedTensor *)

Section AppendMixed.
Context{H K : chsType}.
Let HK := @default_tchsType H K.
Let KK := @default_tchsType K K.
Let Source := @default_tchsType HK K.
Let Target := @default_tchsType H KK.
Variable u : 'NS(KK).
Definition mixed_append : 'FI(H, Source) := IsoLf_Build (isof_comp (@tensor_support.unassociate H K K)(@tensor_support.append_isometry H KK u)).
Lemma mixed_append_state (X : 'End(H)) :
  @ptracef2 HK HK K Source Source (mixed_append \o X \o mixed_append^A) =
  @tenf H H K K HK HK X (@ptracef2 K K K KK KK[>u; u<]).
Proof.
rewrite/mixed_append/= - formlfE - formlf_comp !formlfE tensor_support.append_conjugate.
exact: tensor_support.unassociate_discard.
Qed.
End AppendMixed.

Lemma stabilized_tensor_invariance_statement : (forall (H K : chsType)
  (rho sigma : 'End(H)) (tau : 'End(K)),
  rho \is den1lf -> sigma \is den1lf -> tau \is den1lf ->
  stabilized_transport (tensor_op rho tau) (tensor_op sigma tau) =
  stabilized_transport rho sigma).
Proof.
move => H K rho sigma tau dr ds dt.
pose HK := @default_tchsType H K.
pose KK := @default_tchsType K K.
have drt : @tenf H H K K HK HK rho tau \is den1lf := tenf_den1 HK dr dt.
have dst : @tenf H H K K HK HK sigma tau \is den1lf := tenf_den1 HK ds dt.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- have[u pu] := purify_exists KK (PsdLf_Build (den1lf_psd dt)).
  have pp : @ptracef2 K K K KK KK[>u;
    u<] = tau := elimT (purifyP _ _)pu.
  have nu : [<u;
    u>] = 1 by rewrite - outp_trlf trlf_ptrace2f pp (den1lf_trlf dt).
  pose un := NS_Build nu.
  have ce := @dilated_contraction H HK K (@mixed_append H K un)rho sigma dr ds.
  rewrite !mixed_append_state pp in ce.
  by rewrite (stabilized_qubit_identity_statement drt dst);
    exact: ce.
- have ce := @dilated_contraction HK H K (\1 : 'FI(HK))
  (@tenf H H K K HK HK rho tau)(@tenf H H K K HK HK sigma tau)drt dst.
  rewrite !comp_lfun1l adjf1 !comp_lfun1r !ptracef2_tens (den1lf_trlf dt)!scale1r in ce.
  rewrite (stabilized_qubit_identity_statement dr ds);
    exact: ce.
Qed.

Section DiamondCommands.

Local Notation symmetric_support := (fun _ : S * S => symmetric_projection).
Local Notation cq_pre epsilon := (quantum_guard symmetric_support (constant (1 + epsilon))).

Lemma diamond_command_quantitative H (E F : 'QC(H)) (epsilon : R) :
  Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
    forall (rho : 'End(tensor_space H H)), rho \is den1lf ->
      forall M : 'End(tensor_space H H), M \is obslf ->
        Re (\Tr (M \o tensor_map E (\:1 : 'SO(H)) rho)) -
        Re (\Tr (M \o tensor_map F (\:1 : 'SO(H)) rho)) <= epsilon.
Proof.
pose DE := QChannel_Build (cptp_tens (@default_tchsType H H) (@default_tchsType H H)
  (is_cptp E) (idso_qc H)).
pose DF := QChannel_Build (cptp_tens (@default_tchsType H H) (@default_tchsType H H)
  (is_cptp F) (idso_qc H)).
pose D : 'SO(H) := (E : 'SO(H)) - (F : 'SO(H)).
have hp X : D X^A = (D X)^A by rewrite /D !soE adjfB !tensor_support.cp_adjoint.
have price rho : trfnorm (tensor_map D (\:1 : 'SO(H)) rho) = trfnorm (DE rho - DF rho).
  rewrite /D tensoBl !soE.
  reflexivity.
split.
- move => bound rho dr M em.
  have h := @stable_ipsonormTP 1 H H H D (@default_tchsType H H) (@default_tchsType H H) rho.
  rewrite (trfnorm_den1 dr) mulr1 price in h.
  have rbound : Re (trfnorm (DE rho - DF rho)) <= 2 * epsilon.
    apply: (le_trans _ bound).
    by move: h; rewrite lecE => /andP [].
  exact: (effect_difference_test epsilon (qc_den1lf DE (Den1Lf_Build dr))
    (qc_den1lf DF (Den1Lf_Build dr))).1 rbound M em.
- move => tests.
  have [rho [dr val]] := tensor_support.density_optimizer hp.
  rewrite -val price.
  apply: (effect_difference_test epsilon (qc_den1lf DE (Den1Lf_Build dr))
    (qc_den1lf DF (Den1Lf_Build dr))).2.
  exact: tests rho dr.
Qed.

Lemma reference_realization H (U : 'FGI(tensor_space H H, Hq)) c (E : 'QC(H)) :
  realizes_reference_channel U c E ->
  exists F : 'QC(Hq), realizes_quantum_channel c F /\
    forall rho, F (U \o rho \o U^A) = U \o (tensor_map E (\:1 : 'SO(H)) rho) \o U^A.
Proof.
move => realizes.
pose T := QChannel_Build (cptp_tens (@default_tchsType H H) (@default_tchsType H H)
  (is_cptp E) (idso_qc H)).
pose F : 'QC(Hq) := conjugate U T.
have put_get X : U \o (U^A \o X \o U) \o U^A = X.
  by rewrite !comp_lfunA gisofEr comp_lfun1l -comp_lfunA gisofEr comp_lfun1r.
have fp rho : F (U \o rho \o U^A) = U \o (T rho) \o U^A.
  by rewrite -!formsoE /F conjugate_apply.
exists F; split => // s rho dr.
have dg : U^A \o rho \o U \is denlf.
  pose inv := GisoLf_Build (gisof_adj U).
  pose Fback : 'QO(Hq, tensor_space H H) := formso inv.
  have h := qo_denlf Fback (DenLf_Build dr).
  by rewrite /Fback formsoE /inv /= adjfK in h.
have h := realizes s _ dg.
by rewrite put_get -(fp (U^A \o rho \o U)) put_get in h.
Qed.

Lemma diamond_cmd_tests (c d : command) (E F : 'QC(Hq)) epsilon :
  ast c -> ast d ->
  realizes_quantum_channel c E -> realizes_quantum_channel d F ->
  (diamond_command_comparison valid_partial c d epsilon <->
   forall rho, rho \is den1lf -> forall M, M \is obslf ->
     Re (\Tr (M \o E rho)) - Re (\Tr (M \o F rho)) <= epsilon).
Proof.
move => ac ad ec ed.
have ap := quantum_guard_admissible_statement symmetric_support (theory_constant_admissible (1 + epsilon)).
have point_test st (rho : 'End(Hjoint)) : rho \is den1lf ->
    block_expect ((cq_pre epsilon) st) rho =
    if symmetric_projection \o rho \o symmetric_projection == rho then (1 + epsilon)%:E else +oo%E.
  move => nrho.
  rewrite /quantum_guard /block_guard /constant /embed /block_add /block_embed
    /block_expect /domain /finite_part /= add0r.
  rewrite (@meet_support Hjoint symmetric_projection (\1 : 'FP(Hjoint)) rho (den1lf_herm nrho)).
  rewrite comp_lfun1l comp_lfun1r eqxx andbT.
  case: ifP => // _.
  by rewrite -comp_lfunZl comp_lfun1l linearZ /= (den1lf_trlf nrho) mulr1.
have post st (rho : 'End(Hjoint)) out (M : 'End(Hq)) :
    M \is obslf -> rho \is den1lf ->
    exact_witness c d (point_state st rho) out ->
    expect (trace_encoding_post (fun _ => M)) out =
    (1 + Re (\Tr (M \o E (@ptracef2 Hq Hq Hq _ _ rho))) -
      Re (\Tr (M \o F (@ptracef1 Hq Hq Hq _ _ rho))))%:E.
  move: st => [s t] em nr ew.
  have no := exact_witness_normalized ac ad (point_normalized (s, t) nr) ew.
  rewrite (theory_trace_post_expect (fun _ => em) no).
  have [nl nr'] := normalized_marginals no.
  change (event_probability (fun _ => M) (left out))
    with (coupling.reward (fun _ : S => M) (left out)).
  change (event_probability (fun _ => M) (right out))
    with (coupling.reward (fun _ : S => M) (right out)).
  rewrite (theory_constant_reward _ nl.1.2.1) (theory_constant_reward _ nr'.1.2.1).
  have [ml mr] := @point_marginals S S Hq Hq s t rho.
  have [nl' nr''] := matrix_marginal_den1 nr.
  rewrite /left /right ew.2.2.2.1 ew.2.2.2.2.
  by rewrite /left /right ml mr (ec _ _ (den1lf_den nl')) (ed _ _ (den1lf_den nr'')).
have alg (x y : R) : (1 + x - y <= 1 + epsilon) = (x - y <= epsilon).
  by rewrite -addrA lerD2l.
split.
- move => tests rho nr M em.
  pose s := default_memory.
  pose g := symmetric_coupling rho.
  have dr : g \is den1lf := symmetric_density nr.
  have ng := point_normalized (s, s) dr.
  have aq := admissible_nonnegative_statement (theory_trace_post_nonnegative (fun _ => em)).
  have [_ [_ v]] := (@ast_exact_primary_statement _ _ c d ap aq ac ad).2 (tests M em).
  have [out [ew cost]] := v _ ng.
  rewrite (@post (s, s) g out M em dr ew) /expect
    (expect_point_raw (s, s) ap (den1lf_psd dr)) (@point_test (s, s) g dr) /g
    symmetric_coupling_supported eqxx symmetric_coupling_left ?symmetric_coupling_right
    ?den1lf_psd // lee_fin alg in cost.
  exact: cost.
- move => tests M em.
  have aq := admissible_nonnegative_statement (theory_trace_post_nonnegative (fun _ => em)).
  have gact : guard (fun _ => true) (cq_pre epsilon) = cq_pre epsilon by [].
  have criterion := (@guarded_singleton_characterization_statement (fun _ => true) _
    (trace_encoding_post (fun _ => M)) c d ap aq ac ad).2.
  have v : valid (cq_pre epsilon) c d (trace_encoding_post (fun _ => M)).
    rewrite -gact; apply: criterion => st rho _ dr.
    have ng := point_normalized st dr.
    have [out ew] := normalized_output_witness ac ad ng.
    exists out; split; first exact: ew.
    rewrite (@post st rho out M em dr ew) (@point_test st rho dr).
    case: ifP => [/eqP support|_]; last exact: leey.
    rewrite lee_fin alg -(symmetric_support_marginals support).
    have [nl nr] := matrix_marginal_den1 dr.
    exact: tests _ nl M em.
  exact: v.2.2.
Qed.

Local Lemma unitary_reference_tests H
    (U : 'FGI(tensor_space H H, Hq)) (E F : 'QC(H)) (E' F' : 'QC(Hq)) (epsilon : R) :
  (forall rho, E' (U \o rho \o U^A) = U \o (tensor_map E (\:1 : 'SO(H)) rho) \o U^A) ->
  (forall rho, F' (U \o rho \o U^A) = U \o (tensor_map F (\:1 : 'SO(H)) rho) \o U^A) ->
  (forall (rho : 'End(tensor_space H H)), rho \is den1lf ->
    forall M : 'End(tensor_space H H), M \is obslf ->
      Re (\Tr (M \o tensor_map E (\:1 : 'SO(H)) rho)) -
      Re (\Tr (M \o tensor_map F (\:1 : 'SO(H)) rho)) <= epsilon) <->
  (forall rho, rho \is den1lf -> forall M, M \is obslf ->
    Re (\Tr (M \o E' rho)) - Re (\Tr (M \o F' rho)) <= epsilon).
Proof.
move => eE eF.
pose V := GisoLf_Build (gisof_adj U).
have put_get (X : 'End(Hq)) : U \o (V \o X \o V^A) \o U^A = X.
  rewrite /V /= adjfK.
  by rewrite !comp_lfunA gisofEr comp_lfun1l -comp_lfunA gisofEr comp_lfun1r.
have pairing (M : 'End(Hq)) (X : 'End(tensor_space H H)) :
    \Tr (M \o (U \o X \o U^A)) = \Tr ((V \o M \o V^A) \o X).
  rewrite -(tensor_support.conjugate_pairing U (V \o M \o V^A) X).
  by rewrite put_get.
split.
- move => tests rho dr M em.
  pose r := V \o rho \o V^A.
  pose m := V \o M \o V^A.
  have rd : r \is den1lf.
    have h := formlf_den1 V (Den1Lf_Build dr).
    by rewrite formlfE in h.
  have mo : m \is obslf.
    have h := formlf_obs V (ObsLf_Build em).
    by rewrite formlfE in h.
  have er : E' rho = U \o tensor_map E (\:1 : 'SO(H)) r \o U^A.
    transitivity (E' (U \o r \o U^A)).
    - by rewrite (put_get rho).
    - exact: eE.
  have fr : F' rho = U \o tensor_map F (\:1 : 'SO(H)) r \o U^A.
    transitivity (F' (U \o r \o U^A)).
    - by rewrite (put_get rho).
    - exact: eF.
  rewrite er fr !pairing.
  exact: tests r rd m mo.
- move => tests rho dr M em.
  have rd : U \o rho \o U^A \is den1lf.
    have h := formlf_den1 U (Den1Lf_Build dr).
    by rewrite formlfE in h.
  have mo : U \o M \o U^A \is obslf.
    have h := formlf_obs U (ObsLf_Build em).
    by rewrite formlfE in h.
  have test := tests _ rd _ mo.
  by rewrite eE eF !tensor_support.conjugate_pairing in test.
Qed.

Lemma diamond_command_validity H (U : 'FGI(tensor_space H H, Hq))
    (E F : 'QC(H)) c d epsilon :
  ast c -> ast d ->
  realizes_reference_channel U c E -> realizes_reference_channel U d F ->
  (Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
   diamond_command_comparison valid_partial c d epsilon).
Proof.
move => ac ad re rf.
have [E' [re' ee]] := reference_realization re.
have [F' [rf' ff]] := reference_realization rf.
etransitivity; first exact: diamond_command_quantitative.
etransitivity; first exact: unitary_reference_tests ee ff.
symmetry; exact: diamond_cmd_tests ac ad re' rf'.
Qed.

Lemma general_diamond_command_derivability : (forall (H : chsType)
  (U : 'FGI(tensor_space H H,Hq)) (E F : 'QC(H)) c d epsilon,
  0 <= epsilon -> ast c -> ast d ->
  realizes_reference_channel U c E -> realizes_reference_channel U d F ->
  (Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
   diamond_command_comparison derives c d epsilon)).
Proof.
move => H U E F c d epsilon ep ac ad re rf.
rewrite (@diamond_command_validity H U E F c d epsilon ac ad re rf).
split => tests M em.
- by apply: (proj2 (@core_sound_complete_statement _ _ _ _)); exact: tests M em.
- by apply: (proj1 (@core_sound_complete_statement _ _ _ _)); exact: tests M em.
Qed.

Lemma lics25_diamond_command_derivability : (forall (H : chsType)
  (U : 'FGI(tensor_space H H,Hq)) (E F : 'QC(H)) c d epsilon,
  0 <= epsilon -> ast c -> ast d ->
  translated_source_program c ->
  translated_source_program d ->
  realizes_reference_channel U c E -> realizes_reference_channel U d F ->
  (Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
   diamond_command_comparison partial_derives c d epsilon)).
Proof.
move => H U E F c d epsilon ep ac ad sc sd re rf.
rewrite (@diamond_command_validity H U E F c d epsilon ac ad re rf).
split => tests M em.
- have np : nonnegative (cq_pre epsilon).
    apply: guard_nonnegative.
    exact: constant_nonnegative (addr_ge0 ler01 ep).
  have nq := theory_trace_post_nonnegative (fun _ => em).
  have bq : bounded (trace_encoding_post (fun _ => M)).
    apply: split_bounded.
    - exact: (relational_judgment.effect_cost (fun _ => em)).2.
    - exact: (relational_judgment.effect_cost (relational_judgment.complement_effect (fun _ => em))).2.
  exact: (@partial_calculus_bounded_completeness_statement _ _ c d sc sd ac ad bq
    (conj np (conj nq (tests M em)))).
- exact: (@partial_calculus_soundness_statement _ _ _ _ (tests M em)).2.2.
Qed.

End DiamondCommands.

(* ApplicationGeneralDerivability *)

Lemma applicationGeneralDerivability_trace_distance_derivability : (forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
have base := @general_trace_distance_encoding X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
split.
- move => h M em;
    apply: (proj2 (@core_sound_complete_statement _ _ _ _));
    exact: proj1 base h M em.
- move => h;
    apply: (proj2 base) => M em;
    apply: (proj1 (@core_sound_complete_statement _ _ _ _));
    exact: h M em.
Qed.
Lemma applicationGeneralDerivability_transport_lipschitz_derivability : (forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> derives (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 nq a0 ac1 ac2.
have base := @general_transport_lipschitz Q a c1 c2 nq a0 ac1 ac2.
split.
- move => h;
    apply: (proj2 (@core_sound_complete_statement _ _ _ _));
    exact: proj1 base h.
- move => h;
    apply: (proj2 base);
    apply: (proj1 (@core_sound_complete_statement _ _ _ _));
    exact: h.
Qed.
Lemma applicationGeneralDerivability_bounded_equivalence_derivability : (forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F ac1 ac2 r1 r2.
have base := @general_bounded_equivalence_encoding c1 c2 E F ac1 ac2 r1 r2.
split.
- move => h Y Z n feas;
    apply: (proj2 (@core_sound_complete_statement _ _ _ _));
    exact ((proj1 base h) Y Z n feas).
- move => h;
    apply: (proj2 base) => Y Z n feas;
    apply: (proj1 (@core_sound_complete_statement _ _ _ _));
    exact (h Y Z n feas).
Qed.

(* ApplicationPaperDerivability *)

Lemma applicationPaperDerivability_trace_distance_derivability : (forall X c1 c2 B1 B2,
  translated_source_program c1 ->
  translated_source_program c2 ->
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> partial_derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M))).
Proof.
move => X c1 c2 B1 B2 tc1 tc2 ac1 ac2 b1 b2 n1 n2.
have base := @lics25_trace_distance_encoding X c1 c2 B1 B2 ac1 ac2 b1 b2 n1 n2.
split.
- move => h M em.
  apply: (partial_calculus_split_completeness_statement tc1 tc2 ac1 ac2
    (relational_judgment.effect_cost em).2 (relational_judgment.effect_cost (relational_judgment.complement_effect em)).2
    (relational_judgment.effect_cost em).1 (relational_judgment.effect_cost (relational_judgment.complement_effect em)).1).
  exact: proj1 base h M em.
- move => h;
    apply: (proj2 base) => M em.
  exact: partial_calculus_soundness_statement (h M em).
Qed.
Lemma applicationPaperDerivability_transport_lipschitz_derivability : (forall Q (a : R) c1 c2,
  translated_source_program c1 ->
  translated_source_program c2 -> bounded Q ->
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> partial_derives (scale a Q) c1 c2 Q)).
Proof.
move => Q a c1 c2 tc1 tc2 bq nq a0 ac1 ac2.
have base := @lics25_transport_lipschitz Q a c1 c2 nq a0 ac1 ac2.
split.
- move => h;
    apply: (partial_calculus_bounded_completeness_statement tc1 tc2 ac1 ac2 bq).
  exact: proj1 base h.
- move => h;
    exact: proj2 base (partial_calculus_soundness_statement h).
Qed.
Lemma applicationPaperDerivability_bounded_equivalence_derivability : (forall c1 c2
  (E F : 'QC(Hq)),
  translated_source_program c1 ->
  translated_source_program c2 ->
  ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> partial_derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n))).
Proof.
move => c1 c2 E F tc1 tc2 ac1 ac2 r1 r2.
have base := @lics25_bounded_equivalence_encoding c1 c2 E F ac1 ac2 r1 r2.
split.
- move => h Y Z n feas.
  apply: (partial_calculus_bounded_completeness_statement tc1 tc2 ac1 ac2
    (post_bounded n (psdlf_herm feas.1.1) (psdlf_herm feas.1.2.1))).
  exact ((proj1 base h) Y Z n feas).
- move => h;
    apply: (proj2 base) => Y Z n feas.
  exact: partial_calculus_soundness_statement (h Y Z n feas).
Qed.

Lemma basis_effect (H : chsType) (basis : 'ONB(H)) (i : 'I_(dim H)) :
  outp (basis i) (basis i) \is obslf.
Proof.
rewrite obslfE; apply/andP; split; first exact: outp_ge0.
apply: outp_le1.
by rewrite onb_dot eqxx.
Qed.
Lemma basis_probability_sum (I : countType) (H : chsType)
  (basis : 'ONB(H)) (d : I -> 'End(H)) :
  state_wf d ->
  \sum_(i : 'I_(dim H)) Re (sum (fun s => \Tr(outp (basis i)(basis i) \o d s))) =
  mass d.
Proof.
move => wd;
  rewrite - raddf_sum.
have sf i := bounded_trace_summable (relational_judgment.effect_cost(fun _ : I => basis_effect basis i)).2 wd.1 wd.2.1.
rewrite - (raw_sum_finite sf).
have eq : (fun s => \sum_(i : 'I_(dim H)) \Tr(outp (basis i)(basis i) \o d s)) =
  (fun s => \Tr(d s)).
  apply/funext => s;
  rewrite - linear_sum/=.
  have ee : (\sum_(i : 'I_(dim H)) (outp (basis i)(basis i) \o d s)) = d s.
  have h := congr1 (fun T : 'End(H) => T \o d s)(sumonb_out basis).
  by move: h;
  rewrite linear_suml/= comp_lfun1l.
  by rewrite ee.
by rewrite eq.
Qed.

Lemma uniformityApplications_uniformity_encoding : (forall (basis : 'ONB(Hq)) c, ast c ->
  (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    valid_rqpd
      (fun _ => (GRing.inv ((dim Hq)%:R : R))%:C *: (\1 : 'End(Hjoint))) c c
      (fun _ => tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq))))).
Proof.
move => basis c ac.
pose u : R := GRing.inv((dim Hq)%:R : R).
have dp : (0 : R) < (dim Hq)%:R by rewrite ltr0n dim_proper.
have dn : ((dim Hq)%:R : R) != 0 by rewrite (gt_eqF dp).
have u0 : 0 <= u by rewrite /u invr_ge0;
  exact: ltW dp.
have u1 : u <= 1.
  have un : ((dim Hq)%:R : R) \is a GRing.unit by rewrite unitfE.
  rewrite /u (invr_le1 un dp).
  by rewrite ler1n;
  exact: dim_proper.
pose A := fun _ : (S * S)%type => u%:C *: (\1 : 'End(Hjoint)).
pose B := fun (i : 'I_(dim Hq)) (_ : (S * S)%type) =>
  tensor_op (outp (basis i)(basis i)) (\1 : 'End(Hq)).
have ea : effect A.
  move => st;
  rewrite obslfE;
  apply/andP;
  split.
- have h := scalar_id_mono (H := Hjoint)u0.
    by move: h;
    rewrite rmorph0 scale0r.
- have h := scalar_id_mono (H := Hjoint)u1.
    by move: h;
    rewrite rmorph1 scale1r.
  have ebi i : effect (B i).
  move => st;
    exact: tenf_obs (basis_effect basis i) (is_obslf _).
  have pre (g : @joint_state) (wg : state_wf g) : reward_expect A g = u * mass g.
  change (coupling.reward(fun _ : (S * S)%type => u%:C *: (\1 : 'End(Hjoint)))g = u * raw_mass g).
  exact: (@reward_constant [the countType of(S * S)%type]Hjoint u g wg.2.1).
  have post i (g : @joint_state) (wg : state_wf g) : reward_expect (B i)g =
  event_probability (fun _ => outp (basis i)(basis i))(left g).
  rewrite /reward_expect /event_probability /left.
  congr Re;
    exact: left_trace_pairing (relational_judgment.effect_cost(fun _ : S => basis_effect basis i)).2 wg.
  split.
- move => uniform i;
    apply/(proj2 (@rqpd_complement_statement A (B i)c c ea (ebi i))).
  split;
    first exact: admissible_bounded_statement (relational_judgment.effect_cost(relational_judgment.complement_effect ea)).2.
  split;
    first exact: admissible_bounded_statement (relational_judgment.effect_cost(relational_judgment.complement_effect(ebi i))).2.
  move => g ng;
    have[out ew] := normalized_output_witness ac ac ng.
  have no := exact_witness_normalized ac ac ng ew.
  exists out;
    split;
    first exact: ew.
  rewrite /expect
  (bounded_expect_statement (relational_judgment.effect_cost(relational_judgment.complement_effect ea)).2 ng.1)
  (bounded_expect_statement (relational_judgment.effect_cost(relational_judgment.complement_effect(ebi i))).2 no.1) lee_fin.
  rewrite (complement_reward ea ng.1)(complement_reward (ebi i)no.1).
  change (mass out - reward_expect (B i)out <=
  mass g - reward_expect A g).
  rewrite (pre g ng.1)(post i out no.1) no.2 ng.2 mulr1.
  have[nl nr] := normalized_marginals ng.
  rewrite /left ew.2.2.2.1.
  by rewrite uniform.
- move => jud d nd.
  have lower i : u <= event_probability (fun _ => outp (basis i)(basis i))(run c d).
  pose g := product_coupling d d.
  have eg := product_coupling_statement nd.1 nd.1 (erefl _).
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    by rewrite - (left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1)eg.2.2.2.1 nd.2.
  have[_[_ v]] := jud i.
  have[out[ew rew]] := v g ng.1.
  have no := exact_witness_normalized ac ac ng ew.
  change (is_true (reward_expect A g <= reward_expect (B i)out +
    mass g - mass out)) in rew.
  rewrite (pre g ng.1)(post i out no.1)ng.2 no.2 mulr1 addrK in rew.
  by move: rew;
    rewrite /left ew.2.2.2.1 /left eg.2.2.2.1.
  have nr := run_normalized ac nd.
  have sum0 : (\sum_(i : 'I_(dim Hq))
  (event_probability (fun _ => outp (basis i)(basis i))(run c d) - u)) = 0.
  rewrite /event_probability big_split/= (basis_probability_sum basis nr.1) nr.2 sumr_const card_ord.
  by rewrite - mulr_natl mulrN /u mulfV// subrr.
  have nn : forall i : 'I_(dim Hq), true -> 0 <=
  event_probability (fun _ => outp (basis i)(basis i))(run c d) - u.
  move => i _;
    by rewrite subr_ge0;
    exact: lower.
  move => i;
    have z := psumr_eq0P nn sum0 (i := i) isT.
  by move/eqP : z;
    rewrite subr_eq0 => /eqP.
Qed.
Lemma applicationEmbeddings_uniformity_encoding : (forall (basis : 'ONB(Hq)) c, ast c ->
  (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    valid_partial
      (embed (fun _ => \1 -
        (GRing.inv ((dim Hq)%:R : R))%:C *: (\1 : 'End(Hjoint)))) c c
      (embed (fun _ => \1 -
        tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)))))).
Proof.
move => basis c ac.
pose u : R := GRing.inv ((dim Hq)%:R : R).
pose A : joint_observable := fun _ => u%:C *: (\1 : 'End(Hjoint)).
pose B : 'I_(dim Hq) -> joint_observable := fun i _ =>
  tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)).
have dp : (0 : R) < (dim Hq)%:R by rewrite ltr0n dim_proper.
have u0 : 0 <= u by rewrite /u invr_ge0;
  exact: ltW dp.
have u1 : u <= 1.
  have un : ((dim Hq)%:R : R) \is a GRing.unit by rewrite unitfE (gt_eqF dp).
  rewrite /u (invr_le1 un dp) ler1n;
  exact: dim_proper.
have ea : effect A.
  move => st;
  rewrite obslfE;
  apply/andP;
  split.
- have h := scalar_id_mono (H := Hjoint)u0.
    by move: h;
    rewrite rmorph0 scale0r.
- have h := scalar_id_mono (H := Hjoint)u1.
    by move: h;
    rewrite rmorph1 scale1r.
  have ebi i : effect (B i).
  move => st;
    apply: tenf_obs;
    [exact: basis_effect | exact: is_obslf].
  have ap := admissible_bounded_statement (relational_judgment.effect_cost (relational_judgment.complement_effect ea)).2.
  have aq i := admissible_bounded_statement (relational_judgment.effect_cost (relational_judgment.complement_effect (ebi i))).2.
  have base := @uniformityApplications_uniformity_encoding basis c ac.
  split.
- move => h i.
  apply: (proj1 (@ast_exact_primary_statement _ _ c c ap (aq i) ac ac)).
  exact: (proj1 (@rqpd_complement_statement A (B i) c c ea (ebi i))) (proj1 base h i).
- move => h;
    apply: (proj2 base) => i.
  apply: (proj2 (@rqpd_complement_statement A (B i) c c ea (ebi i))).
  exact: (proj2 (@ast_exact_primary_statement _ _ c c ap (aq i) ac ac)) (h i).
Qed.

Local Lemma observers_event_complement (M : @unary_observable) d :
  unary_effect M -> state_wf d ->
  event_probability (fun s => \1 - M s) d = mass d - event_probability M d.
Proof.
exact: complement_reward.
Qed.

Local Lemma observers_constant_admissible (r : R) : @admissible
  [the countType of (S * S)%type] Hjoint (constant r).
Proof.
exact: admissible_bounded_statement (constant_observable_bounded _ _ r).
Qed.

Local Lemma observers_constant_reward (I : countType)(H : chsType)(A : 'End(H))(d : I -> 'End(H)) :
  summable d -> coupling.reward(fun _ => A)d = Re (\Tr(A \o sum d)).
Proof.
move => sd;
  rewrite /coupling.reward;
  congr Re;
  symmetry.
apply: (cvg_linearP_sum (f := fun X : 'End(H) => \Tr(A \o X)));
  first by move => a x y;
  rewrite linearPr/= linearP.
exact: norm_bounded_cvg sd.
Qed.

Local Lemma split_event_expect (A B : @unary_observable) g :
  unary_bounded A -> unary_bounded B -> state_wf g ->
  expect (split A B) g =
  (event_probability A (left g) +
  event_probability B (right g))%:E.
Proof.
move => ba bb wg;
  have[wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite (@split_pairing_statement A B g ba bb wg)
  /unary_expect /expect /unary_embed /left /right.
by rewrite (bounded_expect_statement ba wl) (bounded_expect_statement bb wr) - EFinD.
Qed.

Local Lemma constant_expect (r : R) (g : @joint_state) : normalized g ->
  expect (constant r) g = r%:E.
Proof.
move => ng;
  rewrite /expect (bounded_expect_statement (constant_observable_bounded _ _ r) ng.1).
change ((coupling.reward (fun _ => r%:C *: (\1 : 'End(Hjoint))) g)%:E = r%:E).
by rewrite (reward_constant r ng.1.2.1) ng.2 mulr1.
Qed.

Section ObserverJudgments.

Local Lemma observers_trace_post_nonnegative M : unary_effect M ->
  nonnegative (trace_encoding_post M).
Proof.
move => em;
  apply: split_nonnegative.
- exact: (relational_judgment.effect_cost em).1.
- exact: (relational_judgment.effect_cost (relational_judgment.complement_effect em)).1.
Qed.

Local Lemma observers_trace_post_expect (M : @unary_observable) (g : @joint_state) :
  unary_effect M -> normalized g ->
  expect (trace_encoding_post M) g =
  (1 + event_probability M (left g) - event_probability M (right g))%:E.
Proof.
move => em ng;
  rewrite /trace_encoding_post
  (split_event_expect (relational_judgment.effect_cost em).2(relational_judgment.effect_cost(relational_judgment.complement_effect em)).2 ng.1)
  (observers_event_complement em (normalized_marginals ng).2.1)
  (right_marginal_mass ng.1.1 ng.1.2.1) ng.2.
congr EFin;
  ring.
Qed.

Lemma aggregate_run c (E : 'QC(Hq)) : realizes_quantum_channel c E ->
  forall d, state_wf d -> sum (run c d) = E (sum d).
Proof.
move => realizes d wd.
pose native := state_of_wf wd.
have rect : exists M, forall At B,
    psum (fun i => psum (fun j => `|denote c i j (d i)|) B) At <= M.
  exists `|native : {summable S -> 'End(Hq)}|.
  exact: (@rectangle_bound S S Hq (denote c) native).
rewrite /run /run_kernel -(pseries2_exchange_lim rect).
have comm : E (sum d) = sum (fun s => E (d s)).
  exact: (cvg_linearP_sum (f := fun X : 'End(Hq) => E X) (linearP E)
    (norm_bounded_cvg wd.2.1)).
rewrite comm.
apply: eq_sum => s.
have density : d s \is denlf := component_density native s.
rewrite -(realizes s _ density) /run /run_kernel.
apply: eq_sum => t.
exact: esym (@apply_point S S Hq (denote c) s (DenLf_Build density) t).
Qed.

Lemma observer_positive_series (O : choiceType) (f : O -> 'End(Hq)) :
  (forall o, f o \is psdlf) -> summable f -> 0%:VF ⊑ sum f.
Proof.
move => pos sf; apply/lim_gev_near; first exact: (summable_cvg (f := Summable.build sf)).
exists fset0 => // F _; rewrite /psum sumv_ge0 // => i _.
by rewrite -psdlfE; apply: pos.
Qed.

Lemma observer_effect_filter (O : choiceType) (A : O -> 'End(Hq)) (T : pred O) :
  discrete_povm A -> (sum (fun o => if T o then A o else 0)) \is obslf.
Proof.
move => [pos [summed identity]].
pose f o := if T o then A o else 0.
have sf : summable f.
  move: summed => /summableW [M bound].
  apply/summableW; exists M => F.
  apply: (le_trans _ (bound F)); apply: ler_sum => i _.
  by rewrite /f; case: (T (val i)); rewrite ?normr0 ?normr_ge0.
have pf o : f o \is psdlf by rewrite /f; case: (T o); [exact: pos|exact: is_psdlf].
have d o : f o ⊑ A o.
  rewrite /f; case: (T o); first exact: lexx.
  exact: psdlf_ge0 (pos o).
rewrite obslfE; apply/andP; split.
- exact: observer_positive_series pf sf.
- rewrite -identity.
  rewrite -subv_ge0.
  have ss : summable (fun o => A o - f o) := summablefP (Summable.build summed - Summable.build sf).
  have pp o : A o - f o \is psdlf by rewrite psdlfE subv_ge0; exact: d.
  have h := observer_positive_series pp ss.
  change (is_true (0%:VF ⊑ sum (Summable.build summed - Summable.build sf))) in h.
  by rewrite summable_sumB in h.
Qed.

Lemma observer_effect_complement (O : choiceType) (A : O -> 'End(Hq)) (T : pred O) :
  discrete_povm A ->
  sum (fun o => if ~~ T o then A o else 0) =
  \1 - sum (fun o => if T o then A o else 0).
Proof.
move => [_ [sa ida]].
pose f o := if T o then A o else 0.
pose g o := if ~~ T o then A o else 0.
have filtered (P : pred O) : summable (fun o => if P o then A o else 0).
  move: sa => /summableW [B bound].
  apply/summableW; exists B => F.
  apply: (le_trans _ (bound F)); apply: ler_sum => i _.
  by case: (P (val i)); rewrite ?normr0 ?normr_ge0.
have all : (fun o => f o + g o) = A.
  by apply/funext => o; rewrite /f /g; case: (T o); rewrite /= ?addr0 ?add0r.
have sums := raw_sum_add (filtered T) (filtered (fun o => ~~ T o)).
change (sum (fun o => f o + g o) = sum f + sum g) in sums.
rewrite all ida in sums.
change (sum g = (\1 : 'End(Hq)) - sum f).
have key := congr1 (fun M : 'End(Hq) => M - sum f) sums.
  by move: key; rewrite /= [sum f + sum g]addrC addrK => -> .
Qed.

Lemma observer_post_inequality c d M :
  ast c -> ast d -> unary_effect M ->
  (valid_partial (constant 1) c d (trace_encoding_post M) <->
   forall x y, normalized x -> normalized y ->
     event_probability M (run c x) <= event_probability M (run d y)).
Proof.
move => ac ad em.
have ap := observers_constant_admissible 1.
have aq := admissible_nonnegative_statement (observers_trace_post_nonnegative em).
have approx := @ast_exact_primary_statement (constant 1) (trace_encoding_post M) c d ap aq ac ad.
have alg (x y : R) : (1 + x - y <= 1) = (x <= y).
  have he : (1 + x - y) - 1 = x - y by ring.
  by rewrite -[1 + x - y <= 1]subr_le0 he subr_le0.
split.
- move => pr x y nx ny.
  pose g := product_coupling x y.
  have eg := product_coupling_statement nx.1 ny.1 (eq_trans nx.2 (esym ny.2)).
  have ng : normalized g.
    split; first exact: eg.2.2.1.
    by rewrite -(left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1) eg.2.2.2.1 nx.2.
  have [out [ew cost]] := (approx.2 pr).2.2 _ ng.
  have no := exact_witness_normalized ac ad ng ew.
  rewrite (observers_trace_post_expect em no) (constant_expect _ ng) lee_fin alg in cost.
  have ewl : left out = run c (left g) := ew.2.2.2.1.
  have ewr : right out = run d (right g) := ew.2.2.2.2.
  have gl : left g = x := eg.2.2.2.1.
  have gr : right g = y := eg.2.2.2.2.
  by move: cost; rewrite ewl ewr gl gr.
- move => leall.
  apply: approx.1; split; first exact: ap.
  split; first exact: aq.
  move => g ng.
  have [out ew] := normalized_output_witness ac ad ng.
  have no := exact_witness_normalized ac ad ng ew.
  have [nl nr] := normalized_marginals ng.
  exists out; split; first exact: ew.
  rewrite (observers_trace_post_expect em no) (constant_expect _ ng) lee_fin alg.
  have ewl : left out = run c (left g) := ew.2.2.2.1.
  have ewr : right out = run d (right g) := ew.2.2.2.2.
  rewrite ewl ewr.
  exact: leall (left g) (right g) nl nr.
Qed.

Lemma action_program_ast {A B : Type} (act : A * B -> command) :
  (forall ac, ast (act ac)) -> forall actions, ast (action_program act actions).
Proof.
move => asts; elim => [|a actions ih]; first exact: skip_ast.
exact: ast_sequence (asts a) ih.
Qed.

Lemma action_program_sum_agrees {A B : Type} (act : A * B -> command)
    (E : A * B -> 'QC(Hq)) (actions : seq (A * B)) :
  (forall a, realizes_quantum_channel (act a) (E a)) ->
  forall d e, state_wf d -> state_wf e -> sum d = sum e ->
  sum (run (action_program act actions) d) = sum (run (action_program act actions) e).
Proof.
move => channel; elim: actions => [|a acts ih] d e wd we equal.
- by rewrite /action_program /= (run_skip wd) (run_skip we).
- change (sum (run (Sequence (act a) (action_program act acts)) d) =
          sum (run (Sequence (act a) (action_program act acts)) e)).
  rewrite (@run_sequence (act a) (action_program act acts) d wd)
    (@run_sequence (act a) (action_program act acts) e we).
  apply: ih; try exact: run_preserves_state_statement.
  rewrite (@aggregate_run (act a) (E a) (channel a) d wd)
    (@aggregate_run (act a) (E a) (channel a) e we).
  by rewrite equal.
Qed.

Lemma observer_zero_normalized s : normalized (zero_input s).
Proof.
rewrite /zero_input; apply: point_normalized.
apply/den1lfP; split; first exact: outp_psd.
by rewrite outp_trlf eb_dot eqxx.
Qed.

Lemma observer_after_reset {A B : Type} (act : A * B -> command)
    (E : A * B -> 'QC(Hq)) reset s actions d M :
  prepares_zero reset -> (forall a, realizes_quantum_channel (act a) (E a)) ->
  normalized d ->
  event_probability (fun _ => M) (run (Sequence reset (action_program act actions)) d) =
  event_probability (fun _ => M) (run (action_program act actions) (zero_input s)).
Proof.
move => reset_zero realizes nd.
rewrite (run_sequence _ _ nd.1).
have wd := run_preserves_state_statement reset nd.1.
have wz := (observer_zero_normalized s).1.
have same : sum (run reset d) = sum (zero_input s).
  by rewrite (reset_zero _ nd) /zero_input /point_state sum_point_condition.
rewrite /event_probability.
change (coupling.reward (fun _ : S => M) (run (action_program act actions) (run reset d)) =
        coupling.reward (fun _ : S => M) (run (action_program act actions) (zero_input s))).
rewrite (observers_constant_reward M (run_preserves_state_statement _ wd).2.1)
  (observers_constant_reward M (run_preserves_state_statement _ wz).2.1).
by rewrite (@action_program_sum_agrees A B act E actions realizes _ _ wd wz same).
Qed.

Lemma general_noninterference_encoding : (forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid_partial act reset group observers removed allowed)).
Proof.
move => A C0 act E reset s group observers removed allowed reset_zero ar chan.
have aacts a := (chan a).1.
have realized a := (chan a).2.
have aseq actions := ast_sequence ar (action_program_ast aacts actions).
split.
- move => equal actions a oa O observations povm allow T.
  have eo : unary_effect (fun _ => sum (fun o => if T o then observations o else 0)).
    by move => _; apply: observer_effect_filter.
  apply: (observer_post_inequality (aseq actions) (aseq (purge_actions group removed actions)) eo).2.
  move => x y nx ny.
  rewrite (@observer_after_reset A C0 act E reset s actions x _ reset_zero realized nx)
    (@observer_after_reset A C0 act E reset s (purge_actions group removed actions)
      y _ reset_zero realized ny).
  by rewrite (equal actions a oa O observations povm allow T).
- move => jud actions a oa O observations povm allow T.
  pose M := sum (fun o => if T o then observations o else 0).
  have em : unary_effect (fun _ => M) by move => _; apply: observer_effect_filter.
  pose d := zero_input s.
  have nd := observer_zero_normalized s.
  have c1 := aseq actions.
  have c2 := aseq (purge_actions group removed actions).
  have get (U : pred O) :
    event_probability (fun _ => sum (fun o => if U o then observations o else 0))
      (run (action_program act actions) d) <=
    event_probability (fun _ => sum (fun o => if U o then observations o else 0))
      (run (action_program act (purge_actions group removed actions)) d).
    have ev : unary_effect (fun _ => sum (fun o => if U o then observations o else 0)).
      by move => _; apply: observer_effect_filter.
    have h := (observer_post_inequality c1 c2 ev).1 (jud actions a oa O observations povm allow U) d d nd nd.
    by rewrite (@observer_after_reset A C0 act E reset s actions d _ reset_zero realized nd)
      (@observer_after_reset A C0 act E reset s (purge_actions group removed actions)
        d _ reset_zero realized nd) in h.
  apply/eqP; rewrite eq_le; apply/andP; split; first exact: get T.
  have rev := get (fun o => ~~ T o).
  rewrite (observer_effect_complement T povm)
    (observers_event_complement em (run_normalized (action_program_ast aacts actions) nd).1)
    (observers_event_complement em (run_normalized (action_program_ast aacts _) nd).1)
    (run_normalized (action_program_ast aacts actions) nd).2
    (run_normalized (action_program_ast aacts _) nd).2 lerD2l lerN2 in rev.
  exact: rev.
Qed.

Lemma lics25_noninterference_encoding : (forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid_partial_nonnegative act reset group observers removed allowed)).
Proof.
move => A C0 act E reset s group observers removed allowed rz ar ch.
have base := @general_noninterference_encoding A C0 act E reset s group observers removed allowed rz ar ch.
split.
- move => h actions a oa O obs povm allow T.
  have effectM : unary_effect (fun _ => sum (fun o => if T o then obs o else 0)).
    by move => _; apply: observer_effect_filter.
  exact: (conj (@constant_nonnegative 1 ler01)
    (conj (observers_trace_post_nonnegative effectM) (base.1 h _ _ oa _ _ povm allow _))).
- move => h; apply: base.2 => actions a oa O obs povm allow T.
  exact: (h actions a oa O obs povm allow T).2.2.
Qed.

Lemma lics26_noninterference_encoding : (forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid act reset group observers removed allowed)).
Proof.
move => A C0 act E reset s group observers removed allowed rz ar ch.
have base := @general_noninterference_encoding A C0 act E reset s group observers removed allowed rz ar ch.
split.
- move => h actions a oa O obs povm allow T.
  have asts seq := ast_sequence ar (action_program_ast (fun ac => (ch ac).1) seq).
  exact: (conj (asts actions) (conj (asts (purge_actions group removed actions))
    (base.1 h _ _ oa _ _ povm allow _))).
- move => h; apply: base.2 => actions a oa O obs povm allow T.
  exact: (h actions a oa O obs povm allow T).2.2.
Qed.

End ObserverJudgments.

Section Bell.
Variable basis : 'ONB(Hq).

Local Notation T := (@default_tchsType Hq Hq).
Local Notation tv u v := (@tenv Hq Hq T u v).

Definition bell_vector : Hjoint := \sum_i tv (basis i) (basis i).

Lemma bell_vector_norm : dotp bell_vector bell_vector = (dim Hq)%:R.
Proof.
rewrite /bell_vector dotp_suml.
under eq_bigr do rewrite dotp_sumr.
transitivity (\sum_(i : 'I_(dim Hq)) (1 : C)).
- apply: eq_bigr => i _.
  rewrite (bigD1 i) //= tenv_dot !onb_dot eqxx mulr1.
  rewrite big1 ?addr0 // => j /negPf ne.
  by rewrite tenv_dot !onb_dot eq_sym ne mulr0.
- by rewrite sumr_const card_ord -mulr_natr mul1r.
Qed.

Lemma bell_predicate_effect : bell_predicate basis \is obslf.
Proof.
have dim0 : 0 < ((dim Hq)%:R : R) by rewrite ltr0n dim_proper.
pose a := GRing.inv ((dim Hq)%:R : R).
rewrite /bell_predicate -/bell_vector -/a.
have sat : (a%:C : C) * dotp bell_vector bell_vector = 1.
  have dim_cast : (((dim Hq)%:R : R)%:C : C) = (dim Hq)%:R by rewrite rmorph_nat.
  rewrite bell_vector_norm -dim_cast -rmorphM /a.
  by rewrite mulVf ?(gt_eqF dim0) ?rmorph1.
apply: projlf_obs; apply/projlfP; split.
- rewrite adjfZ adj_outp conj_Creal //; apply/complex_realP; by exists a.
- by rewrite -comp_lfunZl -comp_lfunZr outp_comp !scalerA -mulrA sat mulr1.
Qed.

Lemma bell_tensor_trace (B : 'End(Hq)) :
  \Tr (tensor_op (\1 : 'End(Hq)) B \o outp bell_vector bell_vector) = \Tr B.
Proof.
rewrite outp_compr outp_trlf /bell_vector dotp_suml.
under eq_bigr do rewrite linear_sum /= dotp_sumr.
rewrite (onb_trlf basis).
apply: eq_bigr => i _.
rewrite (bigD1 i) //= tenf_apply lfunE /= tenv_dot onb_dot eqxx mul1r.
rewrite big1 ?addr0 // => j /negPf ne.
by rewrite tenf_apply lfunE /= tenv_dot onb_dot eq_sym ne mul0r.
Qed.
Lemma bell_positive_product (A B : 'End(Hq)) :
  A \is psdlf -> B \is psdlf ->
  \Tr (bell_predicate basis \o tensor_op A B) <=
  (GRing.inv ((dim Hq)%:R : R))%:C * (\Tr A * \Tr B).
Proof.
move => pa pb.
have HA : A ⊑ (\Tr A) *: (\1 : 'End(Hq)).
  have op := hermlf_ub 0 (psdlf_herm pa).
  apply: (le_trans op); apply: lev_wpscale2r; first exact: lef01.
  by rewrite -(trfnorm_psd pa); exact: opfnorm_le_trf.
have AB : tensor_op A B ⊑ \Tr A *: tensor_op (\1 : 'End(Hq)) B.
  rewrite -tenfZl -subv_ge0 -tenfBl.
  apply: lfpred.tenf_ge0; first by rewrite subv_ge0.
  exact: psdlf_ge0 pb.
have t := (lef_psdtr _ _ AB) (bell_predicate basis) (obslf_psd bell_predicate_effect).
have right_value :
  \Tr ((\Tr A *: tensor_op (\1 : 'End(Hq)) B) \o bell_predicate basis) =
    (GRing.inv ((dim Hq)%:R : R))%:C * (\Tr A * \Tr B).
  rewrite /bell_predicate -/bell_vector -comp_lfunZl -comp_lfunZr.
  rewrite !linearZ /= bell_tensor_trace.
  by rewrite mulrCA.
rewrite [leLHS]lftraceC right_value in t.
exact: t.
Qed.

End Bell.

Section BellProduct.

Variable basis : 'ONB(Hq).

Local Notation T := (@default_tchsType Hq Hq).
Local Notation tv u v := (@tenv Hq Hq T u v).

Definition conjugate_in_basis (v : Hq) : Hq :=
  \sum_i (dotp (basis i) v)^* *: basis i.

Lemma conjugate_in_basis_coeff (v : Hq) i :
  dotp (basis i) (conjugate_in_basis v) = (dotp (basis i) v)^*.
Proof.
rewrite /conjugate_in_basis dotp_sumr (bigD1 i) //= dotpZr onb_dot eqxx mulr1.
rewrite big1 ?addr0 // => j /negPf ji.
by rewrite dotpZr onb_dot eq_sym ji mulr0.
Qed.

Lemma conjugate_in_basis_normal (v : 'NS(Hq)) :
  dotp (conjugate_in_basis (v : (Hq : hermitianType))) (conjugate_in_basis (v : (Hq : hermitianType))) = 1.
Proof.
rewrite {1}/conjugate_in_basis.
rewrite dotp_suml.
transitivity (\sum_i (dotp (basis i) (v : (Hq : hermitianType))) ^* * dotp (basis i) (v : (Hq : hermitianType))).
- apply: eq_bigr => i _.
  by rewrite dotpZl conjCK conjugate_in_basis_coeff mulrC.
- rewrite -[RHS](ns_dot v).
  have dd := congr1 (fun w : Hq => dotp (v : (Hq : hermitianType)) w)
    (onb_vec basis (v : (Hq : hermitianType))).
  rewrite /= dotp_sumr in dd.
  rewrite dd.
  by apply: eq_bigr => i _; rewrite dotpZr conj_dotp mulrC.
Qed.

Lemma bell_conjugate_overlap (v : 'NS(Hq)) :
  dotp (bell_vector basis) (tv (v : (Hq : hermitianType)) (conjugate_in_basis (v : (Hq : hermitianType)))) = 1.
Proof.
rewrite /bell_vector dotp_suml.
under eq_bigr do rewrite tenv_dot conjugate_in_basis_coeff mulrC.
have dd := congr1 (fun w : Hq => dotp (v : (Hq : hermitianType)) w)
  (onb_vec basis (v : (Hq : hermitianType))).
rewrite /= dotp_sumr in dd.
rewrite -[RHS](ns_dot v) dd.
by apply: eq_bigr => i _; rewrite dotpZr conj_dotp mulrC.
Qed.

Lemma bell_conjugate_reward (v : 'NS(Hq)) :
  \Tr (bell_predicate basis \o
    tensor_op (outp (v : (Hq : hermitianType)) v) (outp (conjugate_in_basis (v : (Hq : hermitianType))) (conjugate_in_basis (v : (Hq : hermitianType))))) =
  (GRing.inv ((dim Hq)%:R : R))%:C.
Proof.
rewrite -[tensor_op _ _]/((outp (v : (Hq : hermitianType)) v) \⊗ (outp (conjugate_in_basis (v : (Hq : hermitianType))) (conjugate_in_basis (v : (Hq : hermitianType))))).
have forward := bell_conjugate_overlap v.
have backward := congr1 (fun z : C => z^*) forward.
rewrite /= conj_dotp conjC1 in backward.
rewrite tenf_out /bell_predicate -/(bell_vector basis).
by rewrite -comp_lfunZl outp_comp linearZ /= linearZ /= outp_trlf
  forward backward !mulr1.
Qed.

End BellProduct.

Section BellSaturation.

Variable basis : 'ONB(Hq).
Local Notation T := (@default_tchsType Hq Hq).

Definition separable_block_lift (rho : 'End(Hq)) : 'End(Hjoint) :=
  \sum_i tensor_op
    (eigenval rho i *: outp (eigenvec rho i) (eigenvec rho i))
    (outp (conjugate_in_basis basis (eigenvec rho i))
          (conjugate_in_basis basis (eigenvec rho i))).

Lemma separable_block_lift_psd rho : rho \is psdlf -> separable_block_lift rho \is psdlf.
Proof.
move => pr; rewrite /separable_block_lift.
apply: psdlf_sum => i _.
apply: tenf_psd; last exact: outp_psd.
apply: psdlfZ; last exact: outp_psd.
exact: (@lfpred.eigenval_psd Hq rho pr i).
Qed.

Lemma separable_block_lift_left rho : rho \is psdlf ->
  @ptracef2 Hq Hq Hq T T (separable_block_lift rho) = rho.
Proof.
move => pr.
rewrite /separable_block_lift linear_sum /=.
transitivity (sumoutp (eigenval rho) (eigenvec rho) (eigenvec rho)).
- rewrite sumoutpE.
  apply: eq_bigr => i _.
  by rewrite ptracef2_tens outp_trlf conjugate_in_basis_normal scale1r.
- symmetry; exact: eigenP (psdlf_normal pr).
Qed.

Lemma separable_block_lift_reward rho : rho \is psdlf ->
  \Tr (bell_predicate basis \o separable_block_lift rho) =
  (GRing.inv ((dim Hq)%:R : R))%:C * \Tr rho.
Proof.
move => pr; rewrite /separable_block_lift linear_sumr linear_sum /=.
under eq_bigr do rewrite tenfZl -comp_lfunZr linearZ /= bell_conjugate_reward mulrC.
rewrite -mulr_sumr.
by rewrite (eigen_trlfP (psdlf_normal pr)).
Qed.

End BellSaturation.

Lemma separable_block_reward_le basis (X : 'End(Hjoint)) :
  (exists (O : finType) (a b : O -> 'End(Hq)),
    (forall o, a o \is psdlf /\ b o \is psdlf) /\
    X = \sum_o tensor_op (a o) (b o)) ->
  \Tr (bell_predicate basis \o X) <=
  (GRing.inv ((dim Hq)%:R : R))%:C * \Tr X.
Proof.
move => [O [a [b [ps -> ]]]].
rewrite linear_sumr !linear_sum /= mulr_sumr.
apply: ler_sum => i _.
rewrite tenf_trlf.
exact: bell_positive_product (ps i).1 (ps i).2.
Qed.

Section BellProgram.

Variable basis : 'ONB(Hq).
Local Notation T := (@default_tchsType Hq Hq).
Local Notation u := (GRing.inv ((dim Hq)%:R : R)).
Local Notation A := (fun _ : S * S => bell_predicate basis).

Definition bell_diagonal (s : S) : S * S := (s, s).
Definition bell_diagonal_decode (st : S * S) : option S :=
  if st.1 == st.2 then Some st.1 else None.

Local Lemma bell_diagonal_decodeK : pcancel bell_diagonal bell_diagonal_decode.
Proof. by move => s; rewrite /bell_diagonal /bell_diagonal_decode eqxx. Qed.

Local Lemma bell_diagonalK : ocancel bell_diagonal_decode bell_diagonal.
Proof.
move => [s t]; rewrite /bell_diagonal_decode /=.
by case: eqP => [ -> |].
Qed.

Definition bell_separable_state (d : unary_state) : joint_state :=
  fun st => if st.1 == st.2 then separable_block_lift basis (d st.1) else 0.

Local Lemma bell_state_zero d st : bell_diagonal_decode st = None -> bell_separable_state d st = 0.
Proof. by case: st => s t; rewrite /bell_diagonal_decode /bell_separable_state; case: eqP. Qed.

Local Lemma bell_state_separable d : state_wf d -> separable_input (bell_separable_state d).
Proof.
move => wd [s t]; rewrite /bell_separable_state.
case: ifP => _.
- exists [the finType of 'I_(dim Hq)],
    (fun i => eigenval (d s) i *: outp (eigenvec (d s) i) (eigenvec (d s) i)),
    (fun i => outp (conjugate_in_basis basis (eigenvec (d s) i))
      (conjugate_in_basis basis (eigenvec (d s) i))).
  split; last by [].
  move => i; split; last exact: outp_psd.
  apply: psdlfZ; last exact: outp_psd.
  exact: (@lfpred.eigenval_psd Hq (d s) (wd.1 s) i).
- exists [the finType of 'I_0], (fun _ => 0), (fun _ => 0).
  split; last by rewrite big_ord0.
  by move => i; case: i => [].
Qed.

Local Lemma bell_state_positive d : state_wf d -> forall st, bell_separable_state d st \is psdlf.
Proof.
move => wd [s t]; rewrite /bell_separable_state.
case: ifP => _; last exact: is_psdlf.
exact: separable_block_lift_psd (wd.1 s).
Qed.

Local Lemma bell_state_left d : state_wf d -> left (bell_separable_state d) = d.
Proof.
move => wd; apply/funext => s.
rewrite /left /marginal_left.
have e : (fun t => @ptracef2 Hq Hq Hq T T (bell_separable_state d (s, t))) =
    (fun t : S => if t == s then d s else 0).
  apply/funext => t; rewrite /bell_separable_state eq_sym /=.
  case: ifP => _; last by rewrite linear0.
  exact: separable_block_lift_left (wd.1 s).
by rewrite e sum_point_condition.
Qed.

Local Lemma bell_state_normalized d : normalized d -> normalized (bell_separable_state d).
Proof.
move => nd.
have pg := bell_state_positive nd.1.
have sg : summable (bell_separable_state d).
  apply/(reindex_summableP bell_diagonal_decodeK bell_diagonalK (bell_state_zero d)).
  apply: (summable_norm_dom nd.1.2.1) => s.
  rewrite /comp /bell_separable_state /bell_diagonal /= eqxx.
  rewrite !psd_trfnorm ?separable_block_lift_psd ?nd.1.1 //.
  by rewrite trlf_ptrace2f separable_block_lift_left ?nd.1.1.
have m : mass (bell_separable_state d) = 1.
  rewrite -(left_marginal_mass pg sg).
  change (mass (left (bell_separable_state d)) = 1).
  by rewrite (bell_state_left nd.1) nd.2.
split; last exact: m.
by split => //; split => //; rewrite m.
Qed.

Local Lemma bell_trace_scale (f : S * S -> C) : summable f ->
  sum (fun st => u%:C * f st) = u%:C * sum f.
Proof.
move => sf.
change (sum (u%:C *: Summable.build sf) = u%:C *: sum (Summable.build sf)).
exact: summable_sumZ.
Qed.

Local Lemma bell_real_scale (z : C) : Re (u%:C * z) = u * Re z.
Proof. by case: z => a b /=; rewrite mul0r subr0. Qed.

Local Lemma bell_reward_bound (g : joint_state) : state_wf g -> separable_input g ->
  reward_expect A g <= u * mass g.
Proof.
move => wg sg.
have a0 : (0 : R) <= u by rewrite invr_ge0 ler0n.
have sb : summable (fun st : S * S => \Tr (bell_predicate basis \o g st)).
  exact: bounded_trace_summable (relational_judgment.effect_cost (fun _ : S * S => bell_predicate_effect basis)).2 wg.1 wg.2.1.
have st := trace_family_summable wg.1 wg.2.1.
have ss := summable_funZ (u%:C : C) st.
have le := summable_sum_le sb ss (fun st => separable_block_reward_le basis (sg st)).
rewrite /reward_expect /mass /raw_mass /coupling.reward.
rewrite (bell_trace_scale st) in le.
move: le; rewrite lecE => /andP [_ le].
rewrite bell_real_scale in le.
exact: le.
Qed.

Local Lemma bell_state_reward d : normalized d -> reward_expect A (bell_separable_state d) = u.
Proof.
move => nd.
pose g := bell_separable_state d.
have ng : normalized g := bell_state_normalized nd.
have pt : forall st : S * S, \Tr (bell_predicate basis \o g st) = u%:C * \Tr (g st).
  move => [s t]; rewrite /g /bell_separable_state.
  case: ifP => _; last by rewrite comp_lfun0r linear0 mulr0.
  rewrite separable_block_lift_reward ?nd.1.1 //.
  by rewrite trlf_ptrace2f separable_block_lift_left ?nd.1.1.
rewrite /reward_expect /coupling.reward.
rewrite (eq_sum pt) (bell_trace_scale (trace_family_summable ng.1.1 ng.1.2.1)).
rewrite bell_real_scale.
by change (u * mass g = u); rewrite ng.2 mulr1.
Qed.

End BellProgram.

Local Lemma separable_normalization_closed : normalization_closed separable_input.
Proof.
move => g wg nz sg st.
have m0 : 0 <= mass g := raw_mass_ge0 wg.
have inv0 : (0 : C) <= ((mass g)^-1)%:C by rewrite lecR invr_ge0.
move: (sg st) => [I [a [b [positive eq]]]].
exists I, (fun i => ((mass g)^-1)%:C *: a i), b.
split.
- move => i; split; last exact: (positive i).2.
  exact: psdlfZ inv0 (positive i).1.
- rewrite /scale_state eq scaler_sumr.
  by apply: eq_bigr => i _; rewrite tenfZl.
Qed.

Lemma general_uniformity_separable_encoding : (forall (basis aux : 'ONB(Hq)) c,
  ast c -> (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    partial_under separable_input (embed (fun _ => \1 - bell_predicate aux)) c c
      (embed (fun _ => \1 - tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)))))).
Proof.
move => basis aux c ac.
pose A : joint_observable := fun _ => bell_predicate aux.
pose B (i : 'I_(dim Hq)) : joint_observable := fun _ =>
  tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)).
pose u : R := GRing.inv ((dim Hq)%:R : R).
have ea : effect A by move => st; exact: bell_predicate_effect.
have eb i : effect (B i) by move => st; exact: tenf_obs (basis_effect basis i) (is_obslf _).
have ce (P : joint_observable) g : effect P -> state_wf g ->
    expect (embed (complement P)) g = (mass g - reward_expect P g)%:E.
  move => ep wg.
  rewrite /expect (bounded_expect_statement (relational_judgment.effect_cost (relational_judgment.complement_effect ep)).2 wg).
  by congr EFin; exact: complement_reward ep wg.
have post i (g : joint_state) : state_wf g -> reward_expect (B i) g =
    event_probability (fun _ => outp (basis i) (basis i)) (left g).
  move => wg; rewrite /reward_expect /event_probability /left.
  congr Re.
  exact: left_trace_pairing (relational_judgment.effect_cost (fun _ : S => basis_effect basis i)).2 wg.
change (uniform_quantum_output basis c <->
    forall i, partial_under separable_input (embed (complement A)) c c (embed (complement (B i)))).
split.
- move => uni i; split; first exact: admissible_bounded_statement (relational_judgment.effect_cost (relational_judgment.complement_effect ea)).2.
  split; first exact: admissible_bounded_statement (relational_judgment.effect_cost (relational_judgment.complement_effect (eb i))).2.
  move => g ng sg.
  have [h ew] := normalized_output_witness ac ac ng.
  have nh := exact_witness_normalized ac ac ng ew.
  exists h; split; first exact: exact_is_partial ew.
  rewrite (ce _ _ (eb i) nh.1) (ce _ _ ea ng.1) lee_fin nh.2 ng.2.
  rewrite (post i h nh.1) /left ew.2.2.2.1 -/(left g).
  have [nl nr] := normalized_marginals ng.
  rewrite (uni (left g) nl i) lerD2l lerN2.
  have bound := @bell_reward_bound aux g ng.1 sg.
  by rewrite ng.2 mulr1 in bound.
- move => judgments d nd.
  have lower i : u <= event_probability (fun _ => outp (basis i) (basis i)) (run c d).
    pose g := bell_separable_state aux d.
    have ng := bell_state_normalized aux nd.
    have sg := bell_state_separable aux nd.1.
    have [h [pw co]] := (judgments i).2.2 g ng sg.
    have [nl nr] := normalized_marginals ng.
    have ew := (proj1 (@partial_exact_normalized_statement _ _ Hq Hq _ _ h
      (run_normalized ac nl) (run_normalized ac nr))) pw.
    have nh := exact_witness_normalized ac ac ng ew.
    rewrite (ce _ _ (eb i) nh.1) (ce _ _ ea ng.1) lee_fin nh.2 ng.2 in co.
    rewrite (bell_state_reward aux nd) (post i h nh.1) /left ew.2.2.2.1
      -/(left g) (bell_state_left aux nd.1) lerD2l lerN2 in co.
    exact: co.
  have nr := run_normalized ac nd.
  have sum0 : (\sum_(i : 'I_(dim Hq))
    (event_probability (fun _ => outp (basis i) (basis i)) (run c d) - u)) = 0.
    rewrite /event_probability big_split /= (basis_probability_sum basis nr.1) nr.2 sumr_const card_ord.
    have pd : dim Hq != 0%N by rewrite -lt0n dim_proper.
    by rewrite -mulr_natl mulrN /u mulfV ?subrr // pnatr_eq0 pd.
  have nn : forall i : 'I_(dim Hq), true -> 0 <=
      event_probability (fun _ => outp (basis i) (basis i)) (run c d) - u.
    by move => i _; rewrite subr_ge0; exact: lower.
  move => i; have z := psumr_eq0P nn sum0 (i := i) isT.
  by move/eqP : z; rewrite subr_eq0 => /eqP.
Qed.

Lemma popl_uniformity_separable_encoding : (forall (basis aux : 'ONB(Hq)) c,
  ast c -> (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    rqpd_under separable_input (fun _ => bell_predicate aux) c c
      (fun _ => tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq))))).
Proof.
move => basis aux c ac.
have base := @general_uniformity_separable_encoding basis aux c ac.
pose A : joint_observable := fun _ => bell_predicate aux.
pose B (i : 'I_(dim Hq)) : joint_observable := fun _ =>
  tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)).
have ea : effect A by move => st; exact: bell_predicate_effect.
have eb i : effect (B i) by move => st; exact: tenf_obs (basis_effect basis i) (is_obslf _).
have eqv i := @rqpd_under_ast_partial_statement separable_input A (B i) c c separable_normalization_closed ea (eb i) ac ac.
split.
- by move => h i; apply: (proj2 (eqv i)); exact: (proj1 base h i).
- by move => h; apply: (proj2 base) => i; exact: (proj1 (eqv i) (h i)).
Qed.

Local Lemma observers_privacy_post_nonnegative M alpha : unary_effect M -> 0 <= alpha ->
  nonnegative (split M (fun s => alpha%:C *: (\1 - M s))).
Proof.
move => em a0;
  apply: split_nonnegative;
  first exact: (relational_judgment.effect_cost em).1.
apply/(proj2 (embed_nonnegative _)) => s;
  apply: psdlfZ.
- by rewrite lecR.
- exact: obslf_psd (relational_judgment.complement_effect em s).
Qed.

Local Lemma observers_nonnegative_observable_scale_bounded (I : countType) (H : chsType)
  (A : I -> 'End(H)) (a : R) : 0 <= a ->
  bounded (assertion.embed A) ->
  bounded (assertion.embed (fun i => a%:C *: A i)).
Proof.
move => a0 [wf[M[m0 bd]]];
  split.
- move => i;
    split;
    last by[].
  have ar : (a%:C : C) \is Num.real by apply/complex_realP;
    exists a.
  by apply/hermlfP;
    rewrite adjfZ (conj_Creal ar) (hermlfP _ (wf i).1).
- exists (a * M);
    split;
    first exact: mulr_ge0 a0 m0.
  move => i;
    have ac : (0 : C) <= a%:C by rewrite lecR.
  have lo := lev_wpscale2l ac (bd i).1.
  have hi := lev_wpscale2l ac (bd i).2.
  split.
  + by move: lo;
      rewrite scalerA mulrN - rmorphM.
  + by move: hi;
      rewrite scalerA - rmorphM.
Qed.

Local Lemma observers_event_scale (I : countType) (H : chsType) (A : I -> 'End(H))
  (d : I -> 'End(H)) (a : R) :
  bounded (assertion.embed A) -> state_wf d ->
  coupling.reward (fun i => a%:C *: A i) d = a * coupling.reward A d.
Proof.
move => ba wd;
  have st := bounded_trace_summable ba wd.1 wd.2.1.
rewrite /coupling.reward.
have ef : (fun i => \Tr((a%:C *: A i) \o d i)) = a%:C *: Summable.build st.
  by apply/funext => i;
  rewrite summableE - comp_lfunZl linearZ.
rewrite ef summable_sumZ.
case: (sum (fun i => \Tr(A i \o d i))) => x y /=.
by rewrite mul0r subr0.
Qed.

Local Lemma observers_affine_event_ineq (x y alpha delta : R) :
  (x + alpha * (1 - y) <= alpha + delta) = (x <= alpha * y + delta).
Proof.
have eq : (x + alpha * (1 - y)) - (alpha + delta) = x - (alpha * y + delta) by ring.
by rewrite - [x + alpha * (1 - y) <= alpha + delta]subr_le0
  - [x <= alpha * y + delta]subr_le0 eq.
Qed.

Local Lemma observers_event_scale_model (A : @unary_observable) d a :
  unary_bounded A -> state_wf d ->
  event_probability (fun s => a%:C *: A s) d = a * event_probability A d.
Proof.
exact: observers_event_scale.
Qed.

Section QubitPrivacy.

Local Lemma point_state_density_from_normalized (s : S) (rho : 'End(Hq)) :
  normalized (point_state s rho) -> rho \is den1lf.
Proof.
move => [wf mass_one].
have p := wf.1 s.
rewrite /point_state eqxx in p.
have m : Re (\Tr rho) = 1 by move: mass_one; rewrite point_mass.
apply/den1lfP; split => //.
by rewrite -(RRe_real (ger0_real (psdlf_trlf p))) m rmorph1.
Qed.

Local Lemma quantum_privacy_post_price alpha c (E : 'QC(Hq)) M
    (realizes : realizes_quantum_channel c E) s t rho sigma (g h : joint_state) :
  0 <= alpha -> M \is obslf -> normalized h ->
  rho \is den1lf -> sigma \is den1lf ->
  left g = point_state s rho -> right g = point_state t sigma ->
  exact_witness c c g h ->
  expect (split (fun _ => M) (fun _ => alpha%:C *: (\1 - M))) h =
    (Re (\Tr (M \o E rho)) + alpha * (1 - Re (\Tr (M \o E sigma))))%:E.
Proof.
move => alpha0 em nh dr ds lg rg ew.
have wh := nh.1.
have em' : unary_effect (fun _ => M) by [].
have bl := (relational_judgment.effect_cost em').2.
have bc := (relational_judgment.effect_cost (relational_judgment.complement_effect em')).2.
have br := observers_nonnegative_observable_scale_bounded alpha0 bc.
rewrite (split_event_expect bl br wh).
have [wl wr] := marginals_wf_statement wh.
rewrite (@observers_event_scale_model (fun _ : S => \1 - M) (right h) alpha bc wr) (observers_event_complement em' wr).
have e1 := (normalized_marginals nh).2.2.
change ((
  coupling.reward (fun _ : S => M) (left h) +
  alpha * (mass (right h) - coupling.reward (fun _ : S => M) (right h)))%:E =
  (Re (\Tr (M \o E rho)) + alpha * (1 - Re (\Tr (M \o E sigma))))%:E).
rewrite e1 (observers_constant_reward M wl.2.1) (observers_constant_reward M wr.2.1).
have el : sum (left h) = E rho.
  have lh : left h = run c (left g) := ew.2.2.2.1.
  by rewrite lh lg
    (realizes s rho (den1lf_den dr)).
have er : sum (right h) = E sigma.
  have rh : right h = run c (right g) := ew.2.2.2.2.
  by rewrite rh rg
    (realizes t sigma (den1lf_den ds)).
change ((Re (\Tr (M \o sum (left h))) +
  alpha * (1 - Re (\Tr (M \o sum (right h)))))%:E =
  (Re (\Tr (M \o E rho)) + alpha * (1 - Re (\Tr (M \o E sigma))))%:E).
by rewrite el er.
Qed.

Lemma general_qubit_privacy_encoding : (forall n
  (q : wf_qreg (QArray n QBool)) (E : 'QC(Hq)) c epsilon delta,
  mset q = finset.setT -> 0 < epsilon -> 0 < delta -> ast c ->
  realizes_quantum_channel c E ->
  (qubit_privacy q (expR epsilon) delta E <-> forall M : 'End(Hq), M \is obslf ->
    partial_under (marginal_side (qubit_input_neighbors q)) (constant (expR epsilon + delta)) c c
      (split (fun _ => M) (fun _ => (expR epsilon)%:C *: (\1 - M))))).
Proof.
move => n q E c epsilon delta _ he hd ac realizes.
have alpha0 := expR_ge0 epsilon.
have ap := observers_constant_admissible (expR epsilon + delta).
have underlying : forall M : 'End(Hq), M \is obslf ->
    admissible (split (fun _ => M) (fun _ => (expR epsilon)%:C *: (\1 - M))).
  move => M em; exact: admissible_nonnegative_statement (observers_privacy_post_nonnegative (fun _ => em) alpha0).
have exact_partial g h : normalized g ->
    (partial_witness c c g h <-> exact_witness c c g h).
  move => ng; have [nl nr] := normalized_marginals ng.
  exact: (@partial_exact_normalized_statement _ _ Hq Hq _ _ h (run_normalized ac nl) (run_normalized ac nr)).
split.
- move => priv M em; split; first exact: ap.
  split; first exact: underlying.
  move => g ng [s [t [rho [sigma [lg [rg adjacent]]]]]].
  have [nl nr] := normalized_marginals ng.
  have dr : rho \is den1lf by apply: (@point_state_density_from_normalized s rho); by rewrite -lg.
  have ds : sigma \is den1lf by apply: (@point_state_density_from_normalized t sigma); by rewrite -rg.
  have [h ew] := normalized_output_witness ac ac ng.
  have nh := exact_witness_normalized ac ac ng ew.
  exists h; split; first exact: (exact_partial _ _ ng).2 ew.
  rewrite (quantum_privacy_post_price realizes alpha0 em nh dr ds lg rg ew)
    (constant_expect _ ng) lee_fin observers_affine_event_ineq.
  exact: priv rho sigma dr ds adjacent M em.
- move => jud rho sigma dr ds adjacent M em.
  pose s := default_memory.
  pose d := point_state s rho.
  pose e := point_state s sigma.
  pose g := product_coupling d e.
  have nd : normalized d := point_normalized s dr.
  have ne : normalized e := point_normalized s ds.
  have eg := product_coupling_statement nd.1 ne.1 (eq_trans nd.2 (esym ne.2)).
  have ng : normalized g.
    split; first exact: eg.2.2.1.
    by rewrite -(left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1) eg.2.2.2.1 nd.2.
  have lg : left g = d := eg.2.2.2.1.
  have rg : right g = e := eg.2.2.2.2.
  have side : marginal_side (qubit_input_neighbors q) g.
    by exists s, s, rho, sigma.
  have [h [pw cost]] := (jud M em).2.2 g ng side.
  have ew := (exact_partial _ _ ng).1 pw.
  have nh := exact_witness_normalized ac ac ng ew.
  by move: cost; rewrite (quantum_privacy_post_price realizes alpha0 em nh
    dr ds lg rg ew) (constant_expect _ ng) lee_fin observers_affine_event_ineq.
Qed.

Lemma lics25_qubit_privacy_encoding : (forall n
  (q : wf_qreg (QArray n QBool)) (E : 'QC(Hq)) c epsilon delta,
  mset q = finset.setT -> 0 < epsilon -> 0 < delta -> ast c ->
  realizes_quantum_channel c E ->
  (qubit_privacy q (expR epsilon) delta E <-> forall M : 'End(Hq), M \is obslf ->
    cost_under (marginal_side (qubit_input_neighbors q)) (constant (expR epsilon + delta)) c c
      (split (fun _ => M) (fun _ => (expR epsilon)%:C *: (\1 - M))))).
Proof.
move => n q E c epsilon delta complete he hd ac realizes.
have ap := constant_nonnegative (addr_ge0 (expR_ge0 epsilon) (ltW hd)).
have base := @general_qubit_privacy_encoding n q E c epsilon delta complete he hd ac realizes.
split.
- move => priv M em.
  split; first exact: ap.
  split; first exact: observers_privacy_post_nonnegative (fun _ => em) (expR_ge0 epsilon).
  exact: (proj1 base priv M em).2.2.
- move => jud; apply: (proj2 base) => M em.
  have [np [nq test]] := jud M em.
  exact: (conj (admissible_nonnegative_statement np) (conj (admissible_nonnegative_statement nq) test)).
Qed.

End QubitPrivacy.

Lemma application_general_noninterference_derivability : (forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments derives
     act reset group observers removed allowed)).
Proof.
move => A C0 act E reset s group observers removed allowed reset_zero ar channels.
have base := @general_noninterference_encoding A C0 act E reset s group observers removed allowed reset_zero ar channels.
split.
- move => equal actions a oa O M povm ok event.
  apply: (proj2 (@core_sound_complete_statement _ _ _ _)).
  exact: (proj1 base equal) actions a oa O M povm ok event.
- move => proofs; apply: (proj2 base) => actions a oa O M povm ok event.
  apply: (proj1 (@core_sound_complete_statement _ _ _ _)).
  exact: proofs actions a oa O M povm ok event.
Qed.

Local Lemma action_program_translated {A C : Type} (act : A * C -> command) :
  (forall a, translated_source_program (act a)) ->
  forall actions, translated_source_program (action_program act actions).
Proof.
move => tr; elim => [|a actions ih].
- exact: TSP_skip.
- exact: TSP_sequence (tr a) ih.
Qed.

Lemma application_lics25_noninterference_derivability : (forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  translated_source_program reset ->
  (forall ac, translated_source_program (act ac)) ->
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments partial_derives
     act reset group observers removed allowed)).
Proof.
move => A C0 act E reset s group observers removed allowed rt tr rz ar ch.
have base := @lics25_noninterference_encoding A C0 act E reset s group observers removed allowed rz ar ch.
have asts a := (ch a).1.
have tc actions := TSP_sequence rt (action_program_translated tr actions).
have ac actions := ast_sequence ar (action_program_ast asts actions).
split.
- move => equal actions a oa O M povm ok event.
  have obs := observer_effect_filter event povm.
  have em : unary_effect (fun _ => sum (fun o => if event o then M o else 0)) by [].
  apply: (partial_calculus_split_completeness_statement (tc _) (tc _) (ac _) (ac _)
    (relational_judgment.effect_cost em).2 (relational_judgment.effect_cost (relational_judgment.complement_effect em)).2
    (relational_judgment.effect_cost em).1 (relational_judgment.effect_cost (relational_judgment.complement_effect em)).1).
  exact: (proj1 base equal) actions a oa O M povm ok event.
- move => proofs; apply: (proj2 base) => actions a oa O M povm ok event.
  exact: partial_calculus_soundness_statement (proofs actions a oa O M povm ok event).
Qed.

Lemma uniform_table_row_conversion (I : choiceType) n
    (f : 'I_n.+1 -> I) (a : I) :
  uniform_table f a = uniform_table_weights f a.
Proof. exact: erefl. Qed.

Lemma qnn_sample_marginals_statement : (forall (I : choiceType) n
  (X Y : 'I_n.+1 -> I) a,
  sum (fun b => qnn_sample_coupling X Y (a,b)) = uniform_table X a /\
  sum (fun b => qnn_sample_coupling X Y (b,a)) = uniform_table Y a).
Proof.
move => I n X Y a.
change (sum (fun b => uniform_table (fun i => (X i, Y i)) (a, b)) = uniform_table X a /\
  sum (fun b => uniform_table (fun i => (X i, Y i)) (b, a)) = uniform_table Y a).
pose p := GRing.inv (n.+1%:R : C).
have rowL : forall (x y : I),
  sum (fun b => sunit_def (x, y) p (a, b)) = sunit_def x p a.
  move => x y.
  have e : (fun b => sunit_def (x, y) p (a, b)) =
      (if a == x then (sunit_def y p : I -> C) else fun _ => 0).
    apply/funext => b; rewrite !/sunit_def xpair_eqE /=.
    by case: (a == x).
  by rewrite e /sunit_def; case: (a == x); rewrite ?sunit_sum ?summable_sum_cst0.
have rowR : forall (x y : I),
  sum (fun b => sunit_def (x, y) p (b, a)) = sunit_def y p a.
  move => x y.
  have e : (fun b => sunit_def (x, y) p (b, a)) =
      (if a == y then (sunit_def x p : I -> C) else fun _ => 0).
    apply/funext => b; rewrite !/sunit_def xpair_eqE /=.
    by case: (a == y); rewrite ?andbT ?andbF.
  by rewrite e /sunit_def; case: (a == y); rewrite ?sunit_sum ?summable_sum_cst0.
have E (J : choiceType) (f : 'I_n.+1 -> J) (v : J) :
  uniform_table f v = \sum_i sunit_def (f i) p v.
  by rewrite uniform_table_row_conversion /uniform_table_weights summable_sumE.
split.
- under [LHS]eq_sum do rewrite E.
  pose rows i : {summable I -> C} := if a == X i then (sunit_def (Y i) p : {summable I -> C}) else 0.
  have eqrow i b : sunit_def (X i, Y i) p (a, b) = rows i b.
    rewrite /rows /sunit_def xpair_eqE /=.
    by case: (a == X i).
  have family : (fun b => \sum_i sunit_def (X i, Y i) p (a, b)) =
      ((\sum_i rows i) : {summable I -> C}).
    by apply/funext => b; rewrite summable_sumE; apply: eq_bigr => i _; apply: eqrow.
  rewrite family summable_sum_sum E.
  by apply: eq_bigr => i _; rewrite -(rowL (X i) (Y i)); apply: eq_sum => b; rewrite eqrow.
- under [LHS]eq_sum do rewrite E.
  pose rows i : {summable I -> C} := if a == Y i then (sunit_def (X i) p : {summable I -> C}) else 0.
  have eqrow i b : sunit_def (X i, Y i) p (b, a) = rows i b.
    rewrite /rows /sunit_def xpair_eqE /=.
    by case: (a == Y i); rewrite ?andbT ?andbF.
  have family : (fun b => \sum_i sunit_def (X i, Y i) p (b, a)) =
      ((\sum_i rows i) : {summable I -> C}).
    by apply/funext => b; rewrite summable_sumE; apply: eq_bigr => i _; apply: eqrow.
  rewrite family summable_sum_sum E.
  by apply: eq_bigr => i _; rewrite -(rowR (X i) (Y i)); apply: eq_sum => b; rewrite eqrow.
Qed.

Section BernoulliSampling.
Local Notation H := Hq.
Local Notation J := Hjoint.
Local Notation half := (GRing.inv (2%:R : C)).
Local Notation quarter := (GRing.inv (4%:R : C)).

Lemma fair_amplitude (b : bool) :
  [<t2tv b ; pmbasis false>] * ([<t2tv b ; pmbasis false>])^* = half.
Proof. by rewrite dotp_cbpm andbF ?expr0 ?div1r !divc_simp. Qed.

Definition fair_reset (q : wf_qreg QBool) (b : bool) : 'QC(H) :=
  [QC of liftfso (initialso [NS of tv2v q (t2tv b : ('Ht QBool : hermitianType))])].

Definition fair_initial (q : wf_qreg QBool) : 'SO(H) :=
  liftfso (initialso (tv2v q (pmbasis false))).

Definition fair_measure (q : wf_qreg QBool) (b : bool) : 'SO(H) :=
  liftfso (formso (tf2f q q (tmeas b))).

Lemma fair_resetE (q : wf_qreg QBool) b :
  fair_measure q b :o fair_initial q = half *: (fair_reset q b : 'SO(H)).
Proof.
rewrite /fair_measure /fair_initial /fair_reset /= -liftfso_comp formso_initial tf2f_apply.
rewrite tmeasE outpE -tv2vZ.
have e (U : chsType) (v : U) (a : C) :
    initialso (a *: v) = (a * a^*) *: initialso v.
  apply/superopP => rho.
  rewrite scale_soE !initialsoE outpZl outpZr !scalerA.
  congr (_ *: _); ring.
by rewrite e fair_amplitude linearZ.
Qed.

Lemma bern_weight (b : bool) :
  uniform_table (fun i : 'I_4 => i == ord_max) b = if b then quarter else 3%:R * quarter.
Proof.
have success : uniform_table (fun i : 'I_4 => i == ord_max) true = quarter.
  rewrite uniform_table_row_conversion /uniform_table_weights summable_sumE.
  rewrite (bigD1 ord_max) // /sunit_def eqxx /= big1 ?addr0 //.
  by move => i /negPf im; rewrite im.
case: b => //=.
have total := ndistr_sum (uniform_table (fun i : 'I_4 => i == ord_max)).
rewrite fin_dom_sum big_bool success in total.
have four : (1 + 3%:R : C) = 4%:R.
  change (((1 : nat)%:R + (3 : nat)%:R : C) = 4%:R).
  by rewrite -natrD.
have target : quarter + 3%:R * quarter = 1.
  by rewrite -{1}[quarter]mul1r -mulrDl four mulfV ?pnatr_eq0.
exact: (@addrI _ quarter _ _ (eq_trans total (esym target))).
Qed.

Lemma fair_bit_row (q : wf_qreg QBool) (x : cvar (QType QBool)) (s r : S) :
  denote (cq_fair_bit q x) s r =
  \sum_b sunit_def (s.[x <- b])%M (half *: (fair_reset q b : 'SO(H))) r.
Proof.
pose M := cst_ [QM of @tmeas bool].
change (denote (cq_fair_bit q x) s r) with
  (sum (fun m : S => denote (Measure x q M) m r :o sunit_def s (fair_initial q) m)).
rewrite (fin_supp_sum (S := [fset s]%fset)).
  move => m; rewrite inE /sunit_def => /negPf ns.
  by rewrite ns comp_so0r.
rewrite psum1 [sunit_def s _ s]/sunit_def eqxx.
change (denote (Measure x q M) s r) with
  (sum (fun b : bool => sunit_def (s.[x <- b])%M
    (@measurement_branches QBool QBool q M s b) r)).
rewrite fin_dom_sum linear_sumlz.
apply: eq_bigr => b _.
rewrite measurement_branchE -/(fair_measure q b) /sunit_def.
case: (r == (s.[x <- b])%M).
- exact: fair_resetE.
- exact: comp_so0l.
Qed.

Lemma sunit_compose_sum (O : finType) (route : O -> S) (A : O -> 'SO(H))
    (B : S -> 'SO(H)) :
  sum (fun m : S => B m :o (\sum_o sunit_def (route o) (A o) m)) =
  \sum_o (B (route o) :o A o).
Proof.
pose F o : {summable S -> 'SO(H)} := sunit_def (route o) (B (route o) :o A o).
transitivity (sum (\sum_o F o)).
  apply: eq_sum => m.
  rewrite summable_sumE linear_sumr.
  apply: eq_bigr => o _.
  change (B m :o sunit_def (route o) (A o) m = sunit_def (route o) (B (route o) :o A o) m).
  rewrite /sunit_def.
  case same : (m == route o).
  - move/eqP : same => -> .
    by rewrite ?eqxx.
  - by rewrite ?same comp_so0r.
rewrite summable_sum_sum.
by apply: eq_bigr => o _; rewrite /F sunit_sum.
Qed.

Section TwoFairBits.
Context (q : wf_qreg (QPair QBool QBool)) (y z : cvar (QType QBool)).
Let qy := WF_QReg (QRegAuto.valid_qreg_fst (qreg_is_valid q)).
Let qz := WF_QReg (QRegAuto.valid_qreg_snd (qreg_is_valid q)).
Local Notation O := ((bool * bool)%type).
Definition fair_store s (o : O) := (s.[y <- o.1].[z <- o.2])%M.
Definition fair_channel (o : O) : 'QC(H) := [QC of fair_reset qz o.2 :o fair_reset qy o.1].

Lemma fair_quarter : half * half = quarter.
Proof. by rewrite invcM -natrM. Qed.

Lemma fair_pair_row (s r : S) :
  denote (cq_unif_pair q y z) s r =
  \sum_o sunit_def (fair_store s o) (quarter *: (fair_channel o : 'SO(H))) r.
Proof.
change (denote (cq_unif_pair q y z) s r) with
  (sum (fun m : S => denote (cq_fair_bit qz z) m r :o denote (cq_fair_bit qy y) s m)).
transitivity (\sum_b (denote (cq_fair_bit qz z) (s.[y <- b])%M r :o (half *: (fair_reset qy b : 'SO(H))))).
  transitivity (sum (fun m : S => denote (cq_fair_bit qz z) m r :o
    (\sum_b sunit_def (s.[y <- b])%M (half *: (fair_reset qy b : 'SO(H))) m))).
    by apply: eq_sum => m; rewrite (fair_bit_row qy y s m).
  exact: sunit_compose_sum.
rewrite pair_bigV /=.
apply: eq_bigr => b _.
rewrite (fair_bit_row qz z) linear_sumlz.
apply: eq_bigr => d _.
rewrite /sunit_def /fair_store /fair_channel /=.
case: (r == _); last by rewrite comp_so0l.
by rewrite comp_soZl comp_soZr scalerA fair_quarter.
Qed.
End TwoFairBits.

Section BernoulliCoupling.
Variables (q : wf_qreg (QPair QBool QBool)) (x y z : cvar (QType QBool)).
Local Notation O := ((bool * bool)%type).
Local Notation T := ((S * S)%type).
Local Notation pre := (constant 0 : assertion).
Local Notation post := (bern_cq_post x y z).

Lemma quarter_ge0 : 0 <= quarter.
Proof. by rewrite invr_ge0 ler0n. Qed.

Definition quarter_weights : {summable O -> C} :=
  Summable.build (fin_dom_summable (fun _ : O => quarter)).

Lemma quarter_bound : `|sum quarter_weights| <= 1.
Proof.
change (`|sum (fun _ : O => quarter)| <= 1).
rewrite fin_dom_sum sumr_const card_prod !card_bool.
change (`|quarter *+ 4| <= 1).
have e : quarter * (4%:R : C) = quarter *+ 4 := mulr_natr _ _.
by rewrite -e mulVf ?normr1 ?pnatr_eq0.
Qed.

Definition quarter_dist : Distr (Choice.clone O _) :=
  VDistr.build (f := quarter_weights) (fun _ => quarter_ge0) quarter_bound.

Definition bern_route (st : T) (o : O) : T := ((st.1.[x <- o.1 && o.2])%M, fair_store y z st.2 o).

Definition bern_channel (o : O) : 'QC(J) :=
  QChannel_Build (cptp_tens J J (idso_qc H) (is_cptp (fair_channel q o))).

Definition bern_joint_kernel : semType (Choice.clone T _) (Choice.clone T _) J J :=
  SemType (fun st => slet (SemType (fun _ : unit => sdistr J quarter_dist))
    (sunit (fun o => [QO of bern_channel o]) (bern_route st)) tt).

Lemma bern_joint_row (st uv : T) :
  bern_joint_kernel st uv = \sum_o sunit_def (bern_route st o) (quarter *: (bern_channel o : 'SO(J))) uv.
Proof.
change (bern_joint_kernel st uv) with
  (sum (fun o : O => sunit_def (bern_route st o) (bern_channel o : 'SO(J)) uv :o (quarter *: (\:1 : 'SO(J))))).
rewrite fin_dom_sum; apply: eq_bigr => o _.
rewrite /sunit_def.
by case: (uv == _); rewrite ?comp_so0l ?comp_soZr ?comp_so1r.
Qed.

Lemma bern_row (s r : S) : denote (bern_program x) s r =
  \sum_o sunit_def (s.[x <- o.1 && o.2])%M (quarter *: (\:1 : 'SO(H))) r.
Proof.
rewrite /bern_program native_randomE fin_dom_sum pair_bigV !big_bool /=.
rewrite !bern_weight /sunit_def /=.
case: (r == (s.[x <- true])%M); case: (r == (s.[x <- false])%M);
  rewrite ?addr0 ?add0r -?scalerDl //=;
  congr (_ *: _); ring.
Qed.

Lemma bern_route_guard (st : T) (o : O) : cvname y != cvname z ->
  esem (var_ x) (bern_route st o).1 ==
  (esem (var_ y) (bern_route st o).2 && esem (var_ z) (bern_route st o).2).
Proof.
move => distinct; rewrite /bern_route /fair_store /= !get_set_eq.
have keep : esem (var_ y) ((st.2.[y <- o.1].[z <- o.2])%M) = o.1.
  by rewrite /= get_set_nex ?get_set_eq // eq_sym.
apply/eqP.
exact (esym (congr1 (fun b => b && o.2) keep)).
Qed.

Lemma bern_joint_support uv : cvname y != cvname z ->
  (esem (var_ x) uv.1 == (esem (var_ y) uv.2 && esem (var_ z) uv.2)) = false ->
  forall st, bern_joint_kernel st uv = 0.
Proof.
move => different bad st; rewrite bern_joint_row; apply: big1 => o _.
rewrite /sunit_def; case: eqP => // e.
by move: bad; rewrite e (bern_route_guard st o different).
Qed.

Lemma bern_left_term u st (o : O) (rho : 'End(J)) :
  (fun v : S => @ptracef2 H H H J J
       (sunit_def (bern_route st o) (quarter *: (bern_channel o : 'SO(J))) (u, v) rho)) =
  sunit_def (bern_route st o).2
    (if u == (bern_route st o).1 then quarter *: (@ptracef2 H H H J J rho) else 0).
Proof.
apply/funext => v; rewrite !/sunit_def xpair_eqE /=.
case: (u == _) ; case: (v == _) => //=; last 3 first.
  all : try by rewrite soE linear0.
rewrite scale_soE linearZ /bern_channel /= ptrace2_tenso_tp ?is_tpmap //.
by rewrite soE.
Qed.

Lemma bern_right_term v st (o : O) (rho : 'End(J)) :
  (fun u : S => @ptracef1 H H H J J
       (sunit_def (bern_route st o) (quarter *: (bern_channel o : 'SO(J))) (u, v) rho)) =
  sunit_def (bern_route st o).1
    (if v == (bern_route st o).2 then quarter *: (fair_channel q o (@ptracef1 H H H J J rho)) else 0).
Proof.
apply/funext => u; rewrite !/sunit_def xpair_eqE /=.
case: (u == _) ; case: (v == _) => //=; last 3 first.
  all : try by rewrite soE linear0.
by rewrite scale_soE linearZ /bern_channel /= ptrace1_tenso_tp ?is_tpmap.
Qed.

Lemma bern_left_row st u (rho : 'End(J)) :
  sum (fun v : S => @ptracef2 H H H J J (bern_joint_kernel st (u, v) rho)) =
  denote (bern_program x) st.1 u (@ptracef2 H H H J J rho).
Proof.
pose F o := sunit_def (bern_route st o).2
  (if u == (bern_route st o).1 then quarter *: (@ptracef2 H H H J J rho) else 0).
transitivity (sum (fun v : S => \sum_o F o v)).
  apply: eq_sum => v; rewrite bern_joint_row sum_soE linear_sum.
  apply: eq_bigr => o _.
  exact: (congr1 (fun f : S -> 'End(H) => f v) (bern_left_term u st o rho)).
rewrite (raw_sum_finite (fun o => summablefP (F o))) bern_row sum_soE.
apply: eq_bigr => o _.
rewrite /F sunit_sum /bern_route /sunit_def /=.
by case: (u == _); rewrite !soE.
Qed.

Lemma bern_right_row st v (rho : 'End(J)) :
  sum (fun u : S => @ptracef1 H H H J J (bern_joint_kernel st (u, v) rho)) =
  denote (cq_unif_pair q y z) st.2 v (@ptracef1 H H H J J rho).
Proof.
pose F o := sunit_def (bern_route st o).1
  (if v == (bern_route st o).2 then quarter *: (fair_channel q o (@ptracef1 H H H J J rho)) else 0).
transitivity (sum (fun u : S => \sum_o F o u)).
  apply: eq_sum => u; rewrite bern_joint_row sum_soE linear_sum.
  apply: eq_bigr => o _.
  exact: (congr1 (fun f : S -> 'End(H) => f u) (bern_right_term v st o rho)).
rewrite (raw_sum_finite (fun o => summablefP (F o))) fair_pair_row sum_soE.
apply: eq_bigr => o _.
rewrite /F sunit_sum /bern_route /sunit_def /=.
by case: (v == _); rewrite !soE.
Qed.

Lemma bern_pre_admissible : admissible pre.
Proof. exact: admissible_nonnegative_statement (constant_nonnegative (lexx (0 : R))). Qed.

Lemma bern_cq_primary : cvname y != cvname z ->
  valid_partial pre (bern_program x) (cq_unif_pair q y z) post.
Proof.
move => different; split; first exact: bern_pre_admissible.
split; first exact: guard_admissible_statement _ bern_pre_admissible.
move => g ng.
have wg := ng.1.
pose out := apply bern_joint_kernel (state_of_wf wg).
have wo : state_wf out := vdistr_state_wf out.
have ml := @coupled_apply_left (@denote (bern_program x)) g wg bern_joint_kernel
  (fun st u rho _ => bern_left_row st u rho).
have mr := @coupled_apply_right (@denote (cq_unif_pair q y z)) g wg bern_joint_kernel
  (fun st v rho _ => bern_right_row st v rho).
exists out; split.
  apply: exact_is_partial.
  exact: (conj (run_preserves_state_statement _ (marginals_wf_statement wg).1)
    (conj (run_preserves_state_statement _ (marginals_wf_statement wg).2) (conj wo (conj ml mr)))).
have supp uv : (esem (var_ x) uv.1 == (esem (var_ y) uv.2 && esem (var_ z) uv.2)) = false -> out uv = 0.
  move => bad; rewrite /out applyE.
  transitivity (sum (fun _ : T => (0 : 'End(J)))); last exact: summable_sum_cst0.
  by apply: eq_sum => st; rewrite (bern_joint_support different bad st) soE.
rewrite /bern_cq_post /expect (guard_expect_statement bern_pre_admissible wo supp).
have zpre : pre = (@zero T J) by apply/funext => st; rewrite /constant /embed /zero /block_zero rmorph0 scale0r.
by rewrite zpre (zero_expect wo) (zero_expect wg).
Qed.

Lemma bern_cq_uniform : cvname y != cvname z ->
  valid pre (bern_program x) (cq_unif_pair q y z) post.
Proof.
move => different; split; first exact: random_ast.
split; last exact: bern_cq_primary different.
have fair_ast (reg : wf_qreg QBool) (var : cvar (QType QBool)) :
    ast (cq_fair_bit reg var).
  rewrite /cq_fair_bit.
  apply: ast_sequence; first exact: initialize_ast.
  exact: measure_ast.
rewrite /cq_unif_pair.
by apply: ast_sequence; exact: fair_ast.
Qed.

Lemma bern_cq_uniform_derivability : cvname y != cvname z ->
  LICS26.derives pre (bern_program x) (cq_unif_pair q y z) post.
Proof. by move => different; exact: LICS26.core_completeness_statement (bern_cq_uniform different). Qed.

Lemma bern_cq_primary_derivability : cvname y != cvname z ->
  derives pre (bern_program x) (cq_unif_pair q y z) post.
Proof. by move => different; exact: core_completeness_statement (bern_cq_primary different). Qed.

Lemma bern_cq_split_obligation (A B : unary_observable) : cvname y != cvname z ->
  dual_feasible post A B -> le (split_wp (bern_program x) (cq_unif_pair q y z) A B) pre.
Proof.
move => different [ba [bb bound]].
have h := bern_cq_uniform different.
apply: (proj1 (@split_validity_statement pre (bern_program x) (cq_unif_pair q y z) A B
  bern_pre_admissible h.1 h.2.1 ba bb)).
split; first exact: h.1.
split; first exact: h.2.1.
split; first exact: bern_pre_admissible.
have aq := admissible_bounded_statement (bounded_split ba bb).
split; first exact: aq.
move => g ng; have [out [feasible smaller]] := h.2.2.2.2 g ng.
exists out; split; first exact: feasible.
apply: (le_trans _ smaller).
change (assertion.expect (split A B) out <= assertion.expect post out)%E.
exact (@expect_mono_statement [the countType of T] J (split A B) post out
  aq h.2.2.2.1 feasible.2.2.2.1 bound).
Qed.
End BernoulliCoupling.

End BernoulliSampling.

Lemma qnn_unitary_perturbation_statement : (forall (H : chsType)
  (P : 'FO(H)) (U : 'FU(H)) (c : R),
  0 <= c -> opfnorm ((U : 'End(H)) - \1) <= c%:C ->
  opfnorm (U \o P \o U^A - (P : 'End(H))) <= (2 * c)%:C).
Proof.
move => H P U c c0 near.
have p1 : opfnorm (P : 'End(H)) <= 1 := opfnorm_bound1 (obslf_bound1 (is_obslf P)).
have ua : opfnorm ((U : 'End(H))^A) = 1 by rewrite opfnorm_adj opfnorm_unitaryf.
have nearA : opfnorm ((U : 'End(H))^A - \1) <= c%:C.
  by rewrite -{1}adjf1 -adjfB opfnorm_adj.
have d :
    ((U : 'End(H)) \o P \o U^A) - (P : 'End(H)) =
    (((U : 'End(H)) - \1) \o P \o U^A) + (P \o (U^A - \1)).
  have Bl (X Y Z : 'End(H)) : (X - Y) \o Z = (X \o Z) - (Y \o Z).
        by rewrite comp_lfunDl comp_lfunNl.
  have Br (X Y Z : 'End(H)) : X \o (Y - Z) = (X \o Y) - (X \o Z).
    by rewrite !comp_lfunDr !comp_lfunNr.
  rewrite !Bl Br comp_lfun1l comp_lfun1r.
  by rewrite addrA subrK.
rewrite d; apply: (le_trans (opfnorm_triangle _ _) _).
have twice : (2 * c)%:C = (c%:C + c%:C : C) by rewrite rmorphM rmorph_nat mulrC mulr_natr mulr2n.
rewrite twice.
apply: lerD.
- apply: (le_trans (opfnormM _ _) _).
  rewrite ua mulr1.
  apply: (le_trans (opfnormM _ _) _).
  by apply: (le_trans (ler_wpM2l (opfnorm_ge0 _) p1)); rewrite mulr1.
- apply: (le_trans (opfnormM _ _) _).
  apply: (le_trans (ler_wpM2r (opfnorm_ge0 _) p1)); by rewrite mul1r.
Qed.

Lemma qnn_distinct_names v (t : cvar CNat) (x : cvar v) :
  key t != key x -> cvname t != cvname x.
Proof.
move => different; apply/eqP => same.
apply: (negP different); apply/eqP.
have types : CNat = v.
  apply: Some_inj.
  rewrite -(cvar_declared t) -(cvar_declared x).
  by rewrite same.
change ((CNat, cvname t) = (v, cvname x)).
exact: (congr2 pair types same).
Qed.

Lemma qnn_update_counter v (t : cvar CNat) (x : cvar v) (a : eval_ctype v) s :
  key t != key x ->
  esem (var_ t) (@cmset CNat (@cmset v s (cvname x) a) (cvname t) (Datatypes.S (esem (var_ t) s))) =
  Datatypes.S (esem (var_ t) s).
Proof.
by move => _; rewrite /= get_set_eq.
Qed.

Lemma qnn_sample_preserves_counter v (t : cvar CNat) (x : cvar v) (a : eval_ctype v) s :
  key t != key x ->
  esem (var_ t) (@cmset v s (cvname x) a) = esem (var_ t) s.
Proof.
move => hk; apply: get_set_nex.
by rewrite eq_sym qnn_distinct_names.
Qed.

Lemma qnn_body_ast u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v) n
    (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)) :
  ast (qnn_body q t x X U).
Proof.
rewrite /qnn_body; apply: ast_sequence; first exact: random_ast.
apply: ast_sequence; [exact: unitary_ast | exact: assign_ast].
Qed.

Lemma qnn_body_counter u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v) n
    (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)) :
  key t != key x -> forall s m,
  esem (var_ t) m != (esem (var_ t) s).+1 ->
  denote (qnn_body q t x X U) s m = 0.
Proof.
move => hd s m not_succ.
rewrite /qnn_body /= /slet /= /slet_def.
rewrite -[RHS](@summable_sum_cst0 S _ [the completeNormedModType C of 'SO(Hq)]).
apply: eq_sum => middle.
case: (eqVneq (esem (var_ t) middle) (esem (var_ t) s)) => [eqt|neqt].
- suff -> : denote
      (Sequence (Unitary q (app_ (cst_ U) (var_ x)))
        (Assign t (app_ (cst_ Datatypes.S) (var_ t)))) middle m = 0.
    by rewrite comp_so0l.
  rewrite /= /slet /= /slet_def.
  rewrite -[RHS](@summable_sum_cst0 S _ [the completeNormedModType C of 'SO(Hq)]).
  apply: eq_sum => mid.
  rewrite /unitary_sem /= /sunit_def.
  case: (eqVneq mid middle) => [ -> |/negPf neq].
  + have mm : m != @cmset CNat middle (cvname t) (esem (var_ t) middle).+1.
      apply/eqP => er.
      have e := congr1 (fun r => esem (var_ t) r) er.
      change (esem (var_ t) m = esem (var_ t) (middle.[t <- (esem (var_ t) middle).+1])%M) in e.
      by move: not_succ; rewrite e /= get_set_eq -/(esem (var_ t) middle) eqt eqxx.
    by rewrite /assign_sem /= /sunit_def (negPf mm) comp_so0l.
  + by rewrite ?neq comp_so0r.
- suff -> : denote (Random x (cst_ (uniform_table X))) s middle = 0.
    by rewrite comp_so0r.
  rewrite native_randomE.
  rewrite -[RHS](@summable_sum_cst0 (eval_ctype v) _ [the completeNormedModType C of 'SO(Hq)]).
  apply: eq_sum => a.
  have mm : middle != @cmset v s (cvname x) a.
    apply/eqP => er.
    have e := congr1 (fun r => esem (var_ t) r) er.
    by move: neqt; rewrite e (qnn_sample_preserves_counter a s hd) eqxx.
  by rewrite (negPf mm).
Qed.

Section RegisterCost.
Context u (q : wf_qreg u) (P : 'FO('Ht u)) (U : 'FU('Ht u)) (c : R).
Local Notation L A := (liftf_lf (tf2f q q A)).
Local Notation T := (U : 'End('Ht u)).

Lemma qnn_register_order (A B : 'End('Ht u)) : A ⊑ B -> L A ⊑ L B.
Proof. by rewrite liftf_lf_lef; exact: tf2f_lefP. Qed.

Lemma qnn_register_identity : L (\1 : 'End('Ht u)) = (\1 : 'End(Hq)).
Proof. by rewrite tf2f1 liftf_lf1. Qed.

Lemma qnn_register_drifts :
  0 <= c -> opfnorm (T - \1) <= c%:C ->
  (- (2 * c)%:C) *: (\1 : 'End(Hq)) ⊑ L ((U \o P \o U^A) - (P : 'End('Ht u))) /\
  L ((U \o P \o U^A) - (P : 'End('Ht u))) ⊑ (2 * c)%:C *: (\1 : 'End(Hq)).
Proof.
move => c0 near.
pose B := ((U \o P \o U^A) - (P : 'End('Ht u)) : 'End('Ht u)).
have hb : B \is hermlf.
  rewrite /B hermlfE adjfB !adjf_comp !adjfK -comp_lfunA.
  by rewrite (hermlf_adjE (obslf_herm (is_obslf P))).
have op : opfnorm B <= (2 * c)%:C := @qnn_unitary_perturbation_statement _ P U c c0 near.
have id_pos : (0 : 'End('Ht u)) ⊑ \1 := lef01.
have up : B ⊑ (2 * c)%:C *: (\1 : 'End('Ht u)).
  apply: (le_trans (hermlf_ub 0 hb)).
  rewrite -subv_ge0 -scalerBl.
  by apply: scalev_ge0; [rewrite subr_ge0 | exact: id_pos].
have low : (- (2 * c)%:C) *: (\1 : 'End('Ht u)) ⊑ B.
  apply: (le_trans _ (hermlf_lb 0 hb)).
  rewrite -subv_ge0 -scalerBl.
  by apply: scalev_ge0; [rewrite subr_ge0 lerN2 | exact: id_pos].
split.
- have h := qnn_register_order low.
  by rewrite -tf2fZ linearZ /= qnn_register_identity in h.
- have h := qnn_register_order up.
  by rewrite -tf2fZ linearZ /= qnn_register_identity in h.
Qed.
End RegisterCost.

Section RegisterPullback.
Context u (q : wf_qreg u) (P : 'FO('Ht u)) (U : 'FU('Ht u)) (c : R).
Local Notation L A := (liftf_lf (tf2f q q A)).
Local Notation T := (U : 'End('Ht u)).

Lemma qnn_register_pullback_drifts :
  0 <= c -> opfnorm (T - \1) <= c%:C ->
  let channel := liftfso (formso (tf2f q q U)) in
  let E := L (P : 'End('Ht u)) in
  (- (2 * c)%:C) *: (\1 : 'End(Hq)) ⊑ channel^*o E - E /\
  channel^*o E - E ⊑ (2 * c)%:C *: (\1 : 'End(Hq)).
Proof.
move => c0 near.
pose V := UnitaryLf_Build (unitaryf_adj U).
have vnear : opfnorm ((V : 'End('Ht u)) - \1) <= c%:C.
  by rewrite /V /= -[\1]adjf1 -adjfB opfnorm_adj.
have drift := @qnn_register_drifts u q P V c c0 vnear.
have pullback :
    (liftfso (formso (tf2f q q U)))^*o (L (P : 'End('Ht u))) - L (P : 'End('Ht u)) =
    L (U^A \o P \o U - (P : 'End('Ht u))).
  rewrite liftfso_formso dualso_formE -liftf_lf_adj tf2f_adj.
  by rewrite !linearB -!liftf_lf_comp !tf2f_comp.
rewrite /V /= adjfK in drift.
cbv zeta.
by rewrite pullback.
Qed.
End RegisterPullback.

Section FiniteCounterLoop.
Context (u : qType) (v : cType) (q : wf_qreg u) (t : cvar CNat) (x : cvar v).
Context (T n : nat) (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)).
Let body := qnn_body q t x X U.
Let test := qnn_test t T.
Let counter := fun s => esem (var_ t) s.
Local Notation K := (@denote).

Fixpoint counter_unroll k : command :=
  if k is j.+1 then Conditional test (Sequence body (counter_unroll j)) Skip
  else Skip.

Lemma counter_unroll_ast k : ast (counter_unroll k).
Proof.
elim: k => [|k ih] /=; first exact: skip_ast.
apply: conditional_ast; last exact: skip_ast.
by apply: ast_sequence; [exact: qnn_body_ast | exact: ih].
Qed.

Lemma qnn_loop_finite : key t != key x -> forall k s,
  (T - counter s <= k)%N -> K (While test body) s = K (counter_unroll k) s.
Proof.
move => distinct; elim => [s rest | k ih s rest].
- have stop : esem test s = false.
    change ((counter s < T)%N = false).
    by move: rest; rewrite leqn0 subn_eq0 leqNgt => /negPf.
  exact: denote_while_false stop.
- have unfold_loop := congr1 (fun f : kernel => f s) (denote_while_unfold test body).
  rewrite unfold_loop (denote_conditional test (Sequence body (While test body)) Skip s).
  change ((if esem test s then K (Sequence body (While test body)) s else K Skip s) =
    K (Conditional test (Sequence body (counter_unroll k)) Skip) s).
  rewrite (denote_conditional test (Sequence body (counter_unroll k)) Skip s).
  case: (esem test s) => //.
  apply/vdistrP => r.
  change (sum (fun m : S => K (While test body) m r :o K body s m) =
    sum (fun m : S => K (counter_unroll k) m r :o K body s m)).
  apply: eq_sum => m.
  case: (eqVneq (counter m) (counter s).+1) => [next | diverge].
  + have stop : (T - counter m <= k)%N.
      move: rest; rewrite next subnS.
      by case: (T - counter s)%N.
    by rewrite (ih m stop).
  + by rewrite (@qnn_body_counter u v q t x n X U distinct s m diverge) !comp_so0r.
Qed.

Lemma qnn_loop_ast : key t != key x -> ast (While test body).
Proof.
move => distinct; apply: total_rows_ast => s.
have fuel : (T - counter s <= T)%N by exact: leq_subr.
rewrite (qnn_loop_finite distinct fuel).
exact: (@ast_row_tp (counter_unroll T) (counter_unroll_ast T) s).
Qed.
End FiniteCounterLoop.

Lemma qnn_program_ast u v (q : wf_qreg u) (phi : 'NS('Ht u)) (t : cvar CNat)
  (x : cvar v) T n (X : 'I_n.+1 -> eval_ctype v) U :
  key t != key x -> ast (qnn_program q phi t x T X U).
Proof.
move => distinct; rewrite /qnn_program.
apply: ast_sequence; first exact: initialize_ast.
apply: ast_sequence; first exact: assign_ast.
exact: qnn_loop_ast distinct.
Qed.

Lemma qnn_joint_counter u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v) Tn
    (X Y : 'I_Tn.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u))
    (st uv : S * S) (rho : 'End(Hjoint)) :
  key t != key x ->
  ~~ ((esem (var_ t) uv.1 == (esem (var_ t) st.1).+1) &&
      (esem (var_ t) uv.2 == (esem (var_ t) st.2).+1)) ->
  joint_run (qnn_body q t x X U) (qnn_body q t x Y U) (point_state st rho) uv = 0.
Proof.
move => hd /nandP [nl | nr]; rewrite joint_run_point_raw.
- rewrite (@qnn_body_counter u v q t x Tn X U hd st.1 uv.1 nl).
  change (@tenso Hq Hq Hq Hq Hjoint Hjoint 0
    (denote (qnn_body q t x Y U) st.2 uv.2) rho = 0).
  by rewrite (@ten0so Hq Hq Hq Hq Hjoint Hjoint) soE.
- rewrite (@qnn_body_counter u v q t x Tn Y U hd st.2 uv.2 nr).
  change (@tenso Hq Hq Hq Hq Hjoint Hjoint
    (denote (qnn_body q t x X U) st.1 uv.1) 0 rho = 0).
  by rewrite (@tenso0 Hq Hq Hq Hq Hjoint Hjoint) soE.
Qed.

Lemma qnn_expect_support (I : countType) (H : chsType)
    (P Q : assertion.assertion I H) (g : I -> 'End(H)) :
  admissible P -> admissible Q -> state_wf g ->
  (forall i, g i != 0 -> P i = Q i) ->
  assertion.expect P g = assertion.expect Q g.
Proof.
move => ap aq wg same.
pose keep i := g i != 0.
have support i : keep i = false -> g i = 0.
  by rewrite /keep; move => /negbFE /eqP.
have equivalent : guard keep P = guard keep Q.
  apply/funext => i; rewrite /guard.
  by case present : (keep i); [apply: same; rewrite -/(keep i) present|].
rewrite -(@guard_expect_statement I H keep P g ap wg support) equivalent.
exact: (@guard_expect_statement I H keep Q g aq wg support).
Qed.

Lemma qnn_observable_bounded u (q : wf_qreg u) (P : 'FO('Ht u)) :
  let E := liftf_lf (tf2f q q P) in
  unary_bounded (fun _ => E) /\ unary_bounded (fun _ => - E).
Proof.
pose E := liftf_lf (tf2f q q P).
have eobs : E \is obslf by rewrite /E -liftf_lf_obsE; exact: tf2f_obs.
have psd := obslf_psd eobs.
have pos := psdlf_ge0 psd.
have le1 := obslf_le1 eobs.
cbv zeta.
split.
- change (bounded (@assertion.embed S Hq (fun _ => E))).
  split.
  + move => i; split; last reflexivity.
    exact (obslf_herm eobs).
  + exists 1; split; first exact: ler01.
    move => i.
    change ((- (1 : R)%:C) *: (\1 : 'End(Hq)) ⊑ E /\
      E ⊑ ((1 : R)%:C) *: (\1 : 'End(Hq))).
    rewrite rmorph1 scale1r scaleN1r.
    split; last exact le1.
    have npos : - (\1 : 'End(Hq)) ⊑ 0.
      rewrite -[leRHS]oppr0 levN2.
      exact (@lef01 Hq).
    exact (le_trans npos pos).
- change (bounded (@assertion.embed S Hq (fun _ => - E))).
  split.
  + move => i; split; last reflexivity.
    change (- E \is hermlf).
    by rewrite hermlfN; exact (obslf_herm eobs).
  + exists 1; split; first exact: ler01.
    move => i.
    change ((- (1 : R)%:C) *: (\1 : 'End(Hq)) ⊑ - E /\
      - E ⊑ ((1 : R)%:C) *: (\1 : 'End(Hq))).
    rewrite rmorph1 scale1r scaleN1r.
    split; first by rewrite levN2.
    have nle : - E ⊑ 0.
      rewrite -[leRHS]oppr0 levN2.
      exact pos.
    exact (le_trans nle (@lef01 Hq)).
Qed.

Lemma qnn_post_bounded u (q : wf_qreg u) (P : 'FO('Ht u)) :
  bounded (qnn_post q P).
Proof.
have [ba bb] := qnn_observable_bounded q P.
exact: bounded_split ba bb.
Qed.

Lemma qnn_invariant_admissible u (q : wf_qreg u) (P : 'FO('Ht u))
    (t : cvar CNat) T (c : R) :
  0 <= c -> admissible (qnn_invariant q P t T c).
Proof.
move => c0.
have [wf [m [m0 bounds]]] := qnn_post_bounded q P.
have bpost : lower_bound (qnn_post q P) (-m).
  move => uv; rewrite /block_lower_bound /assertion.compressed (wf uv).2
    !comp_lfun1l comp_lfun1r rmorphN.
  exact: (bounds uv).1.
pose r (uv : S * S) : R := ((T - esem (var_ t) uv.1)%N)%:R * 4 * c.
have r0 uv : 0 <= r uv by rewrite mulr_ge0 ?mulr_ge0 ?ler0n.
pose b (uv : S * S) := (esem (var_ t) uv.1 == esem (var_ t) uv.2) &&
  (esem (var_ t) uv.1 <= T)%N.
change (admissible (fun uv => guard b (shift (r uv) (qnn_post q P)) uv)).
split.
- move => uv.
  exact: (guard_admissible_statement b (shift_admissible_statement (r uv) (admissible_bounded_statement (qnn_post_bounded q P)))).1.
- exists (-m) => uv.
  have lo := lower_bound_shift (r uv) bpost.
  have lo' : lower_bound (shift (r uv) (qnn_post q P)) (-m).
    apply: (lower_bound_weaken _ lo).
    by rewrite lerDl.
  exact: (@guard_lower_bound _ _ b _ _ lo' uv).
Qed.

Section FiniteRows.
Local Notation H := Hq.
Context u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v).
Context n (X : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)).
Local Notation K := (@denote).
Local Notation w := (GRing.inv (n.+1%:R : C)).

Lemma qnn_sample_row (s r : S) :
  injective X ->
  K (Random x (cst_ (uniform_table X))) s r =
  \sum_i sunit_def (s.[x <- X i])%M (w *: (\:1 : 'SO(H))) r.
Proof.
move => inj.
have cover a : esem (cst_ (uniform_table X)) s a != 0 -> exists i, X i = a.
  move => nz.
  have [h|absent] := pselect (exists i : 'I_n.+1, X i = a); first exact: h.
  exfalso; move: nz.
  change (uniform_table X a != 0 -> False).
  suff -> : uniform_table X a = 0 by rewrite eqxx.
  rewrite uniform_table_row_conversion /uniform_table_weights summable_sumE.
  apply: big1 => i _.
  have ne : a != X i.
    apply/eqP => hi.
    exact (absent (ex_intro _ i (esym hi))).
  change (sunit_def (X i) w a = 0).
  by rewrite /sunit_def (negPf ne).
rewrite (@random_model_row v x (cst_ (uniform_table X)) [the choiceType of 'I_n.+1] X inj s r cover).
rewrite fin_dom_sum; apply: eq_bigr => i _.
rewrite /sunit_def; case: (r == (s.[x <- X i])%M) => //.
change (uniform_table X (X i) *: (\:1 : 'SO(H)) = w *: (\:1 : 'SO(H))).
congr (_ *: _).
rewrite uniform_table_row_conversion /uniform_table_weights summable_sumE (bigD1 i) //.
change (sunit_def (X i) w (X i) + \sum_(j | j != i) sunit_def (X j) w (X i) = w).
rewrite /sunit_def eqxx /= big1 ?addr0 //.
by move => j /negPf ne; rewrite (inj_eq inj) eq_sym ne.
Qed.

Lemma qnn_suffix_row (m r : S) :
  K (Sequence (Unitary q (app_ (cst_ U) (var_ x)))
    (Assign t (app_ (cst_ Datatypes.S) (var_ t)))) m r =
  sunit_def (m.[t <- (esem (var_ t) m).+1])%M
    (liftfso (formso (tf2f q q (U (esem (var_ x) m))))) r.
Proof.
change (sum (fun z : S =>
    sunit_def (z.[t <- (esem (var_ t) z).+1])%M (\:1 : 'SO(H)) r :o
    sunit_def m (liftfso (formso (tf2f q q (U (esem (var_ x) m))))) z) =
  sunit_def (m.[t <- (esem (var_ t) m).+1])%M
    (liftfso (formso (tf2f q q (U (esem (var_ x) m))))) r).
rewrite (fin_supp_sum (S := [fset m]%fset)).
- move => z; rewrite in_fset1 /sunit_def => /negPf nz.
  by rewrite nz comp_so0r.
- rewrite psum1 [sunit_def m _ m]/sunit_def eqxx.
  by rewrite /sunit_def; case: (r == _); rewrite ?comp_so1l ?comp_so0l.
Qed.

Definition qnn_outcome (s : S) (i : 'I_n.+1) :=
  let m := (s.[x <- X i])%M in (m.[t <- (esem (var_ t) m).+1])%M.

Definition qnn_unitary_kernel (i : 'I_n.+1) :=
  liftfso (formso (tf2f q q (U (X i)))).

Lemma qnn_body_row (s r : S) : injective X ->
  K (qnn_body q t x X U) s r =
  \sum_i sunit_def (qnn_outcome s i) (w *: qnn_unitary_kernel i) r.
Proof.
move => inj.
pose B (m : S) :=
  K (Sequence (Unitary q (app_ (cst_ U) (var_ x)))
    (Assign t (app_ (cst_ Datatypes.S) (var_ t)))) m r.
change (sum (fun m => B m :o K (Random x (cst_ (uniform_table X))) s m) =
  \sum_i sunit_def (qnn_outcome s i) (w *: qnn_unitary_kernel i) r).
transitivity (sum (fun m => B m :o
   (\sum_i sunit_def (s.[x <- X i])%M (w *: (\:1 : 'SO(H))) m))).
  by apply: eq_sum => m; rewrite qnn_sample_row.
rewrite sunit_compose_sum.
apply: eq_bigr => i _.
rewrite linearZ /= comp_so1r /B qnn_suffix_row /qnn_outcome.
have read_x : esem (var_ x) (s.[x <- X i])%M = X i.
  by rewrite /= get_set_eq.
rewrite read_x -/qnn_unitary_kernel -/qnn_outcome.
have scale_unit (target : S) (channel : 'SO(H)) :
  w *: sunit_def target channel r = sunit_def target (w *: channel) r.
  change (w *: (if r == target then channel else 0) =
    (if r == target then w *: channel else 0)).
  case: (r == target); first reflexivity.
  by rewrite scaler0.
exact: scale_unit.
Qed.

Lemma qnn_body_wp (A : 'End(H)) (s : S) : injective X ->
  wp (qnn_body q t x X U) (fun _ => A) s =
  \sum_i w *: (qnn_unitary_kernel i)^*o A.
Proof.
move => inj.
pose F i : {summable S -> 'End(H)} :=
  sunit_def (qnn_outcome s i) (w *: (qnn_unitary_kernel i)^*o A).
rewrite /wp.
transitivity (sum (\sum_i F i)).
  apply: eq_sum => r; rewrite summable_sumE (qnn_body_row s r inj) linear_sum /= sum_soE.
  apply: eq_bigr => i _.
  rewrite /F /sunit_def.
  by case: (r == qnn_outcome s i); rewrite ?linearZ ?linear0 !soE.
rewrite summable_sum_sum.
by apply: eq_bigr => i _; rewrite /F sunit_sum.
Qed.

Lemma qnn_body_wp_opp (A : 'End(H)) (s : S) : injective X ->
  wp (qnn_body q t x X U) (fun _ => - A) s =
  - wp (qnn_body q t x X U) (fun _ => A) s.
Proof.
move => inj; rewrite !qnn_body_wp // -sumrN.
by apply: eq_bigr => i _; rewrite linearN /= scalerN.
Qed.

Lemma qnn_scale_average (A : 'End(H)) :
  (\sum_(i : 'I_n.+1) w *: A) = A.
Proof. by rewrite sumr_const card_ord -scaler_nat scalerA mulfV ?pnatr_eq0 // scale1r. Qed.

End FiniteRows.

Section StepCosts.
Context u v (q : wf_qreg u) (t : cvar CNat) (x : cvar v) (T : nat).
Context n (X Y : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u)).
Context (P : 'FO('Ht u)) (c : R).
Let A := liftf_lf (tf2f q q P).
Let l := qnn_body q t x X U.
Let r := qnn_body q t x Y U.
Let negA := fun _ : S => - A.
Let posA := fun _ : S => A.
Let w := GRing.inv (n.+1%:R : C).
Let dA := (2 * c)%:C *: (\1 : 'End(Hq)).
Let b := qnn_test t T.
Let post := qnn_post q P.
Let inv := qnn_invariant q P t T c.
Let both (st : S * S) := esem b st.1 && esem b st.2.
Let agree (st : S * S) := esem b st.1 == esem b st.2.
Let charge (i : nat) := ((T - i)%N)%:R * 4 * c.
Let counter (s : S) := esem (var_ t) s.

Hypothesis c0 : 0 <= c.
Hypothesis near : forall a, opfnorm ((U a : 'End('Ht u)) - \1) <= c%:C.

Local Lemma qnn_wp_bounds (Z : 'I_n.+1 -> eval_ctype v) (s : S) : injective Z ->
  A - dA ⊑ wp (qnn_body q t x Z U) posA s /\
  wp (qnn_body q t x Z U) posA s ⊑ A + dA.
Proof.
move => inj.
rewrite (@qnn_body_wp u v q t x n Z U A s inj).
have w0 : 0 <= w by rewrite /w invr_ge0 ler0n.
have point i :
    A - dA ⊑ (@qnn_unitary_kernel u v q n Z U i)^*o A /\
    (@qnn_unitary_kernel u v q n Z U i)^*o A ⊑ A + dA.
  have [lo hi] := @qnn_register_pullback_drifts u q P (U (Z i)) c c0 (near (Z i)).
  rewrite scaleNr in lo.
  have blo := lef_add2rP A lo.
  have bhi := lef_add2rP A hi.
  rewrite subrK in blo bhi.
  split.
  - rewrite [A - dA]addrC.
    exact blo.
  - rewrite [A + dA]addrC.
    exact bhi.
split.
- rewrite -[leLHS](@qnn_scale_average n (A - dA)).
  apply: lev_sum => i _.
  change (w *: (A - dA) ⊑ w *: ((@qnn_unitary_kernel u v q n Z U i)^*o A)).
  exact (lev_wpscale2l w0 (point i).1).
- rewrite -[leRHS](@qnn_scale_average n (A + dA)).
  apply: lev_sum => i _.
  change (w *: ((@qnn_unitary_kernel u v q n Z U i)^*o A) ⊑ w *: (A + dA)).
  exact (lev_wpscale2l w0 (point i).2).
Qed.

Local Lemma qnn_wp_signed :
  injective X -> injective Y ->
  le (unary_embed (wp l posA)) (shift (2 * c) (unary_embed posA)) /\
  le (unary_embed (wp r negA)) (shift (2 * c) (unary_embed negA)).
Proof.
move => ix iy.
have bridge (W B : unary_observable) :
    (forall s, W s ⊑ B s + dA) ->
    le (unary_embed W) (shift (2 * c) (unary_embed B)).
  move => ordered s.
  rewrite /block_le /assertion.compressed /unary_embed /assertion.embed /block_embed /shift /block_shift
    /domain /finite_part /=.
  split; first by rewrite comp_lfun1l.
  by rewrite !comp_lfun1l !comp_lfun1r; exact: ordered.
split; apply: bridge => s.
- exact: (qnn_wp_bounds s ix).2.
- rewrite /r /negA (@qnn_body_wp_opp u v q t x n Y U A s iy).
  have lo := (qnn_wp_bounds s iy).1.
  rewrite /posA in lo.
  have hi : - wp (qnn_body q t x Y U) (fun _ => A) s ⊑ -(A - dA).
    by rewrite levN2.
  by rewrite opprB addrC in hi.
Qed.

Local Lemma qnn_body_post_drift (g out : joint_state) :
  injective X -> injective Y -> normalized g -> exact_witness l r g out ->
  (expect post out <= expect post g + (4 * c)%:E)%E.
Proof.
move => ix iy ng ew.
have [ba bb] := qnn_observable_bounded q P.
have ao := ew.2.2.1.
have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
have [ha hb] := qnn_wp_signed ix iy.
have xa := @wp_bounded_statement l posA ba.
have xb := @wp_bounded_statement r negA bb.
have aval := admissible_bounded_statement ba.
have bval := admissible_bounded_statement bb.
have ah := @expect_mono_statement S Hq _ _ (left g) (admissible_bounded_statement xa)
  (shift_admissible_statement (2 * c) aval) nl.1 ha.
have bh := @expect_mono_statement S Hq _ _ (right g) (admissible_bounded_statement xb)
  (shift_admissible_statement (2 * c) bval) nr.1 hb.
rewrite (expect_shift_statement (2*c) aval nl.1) nl.2 mulr1 in ah.
rewrite (expect_shift_statement (2*c) bval nr.1) nr.2 mulr1 in bh.
change (expect (split posA negA) out <= expect (split posA negA) g + (4 * c)%:E)%E.
have ol : left out = run l (left g) := ew.2.2.2.1.
have orr : right out = run r (right g) := ew.2.2.2.2.
rewrite (@split_pairing_statement posA negA out ba bb ao)
  (@split_pairing_statement posA negA g ba bb ng.1) ol orr.
rewrite -(@wp_duality_statement l posA (left g) ba nl.1)
  -(@wp_duality_statement r negA (right g) bb nr.1).
have total := leeD ah bh.
have four : 2 * c + 2 * c = 4 * c by ring.
have shuffle (a0 b0 k h : \bar R) : (a0 + k + (b0 + h) = a0 + b0 + (k + h))%E.
  by rewrite -!addeA (addeCA k b0).
pose xl := assertion.expect (unary_embed posA) (left g).
pose xr := assertion.expect (unary_embed negA) (right g).
have e4 : (((2 * c)%:E + (2 * c)%:E) = (4 * c)%:E)%E.
  by rewrite -EFinD four.
have ordered := shuffle xl xr (2 * c)%:E (2 * c)%:E.
change (is_true ((unary_expect (unary_embed (wp l posA)) (left g) +
    unary_expect (unary_embed (wp r negA)) (right g)) <=
  (xl + (2 * c)%:E) + (xr + (2 * c)%:E))%E) in total.
rewrite ordered e4 in total.
exact total.
Qed.

Lemma qnn_loop_step_valid : key t != key x -> injective X -> injective Y ->
  valid (guard both inv) l r (guard agree inv).
Proof.
move => distinct ix iy.
have al : ast l := qnn_body_ast q t x X U.
have ar : ast r := qnn_body_ast q t x Y U.
have ai := qnn_invariant_admissible q P t T c0.
have aq := guard_admissible_statement agree ai.
have bp := qnn_post_bounded q P.
have ap := admissible_bounded_statement bp.
apply: (proj2 (@guarded_singleton_characterization_statement both inv (guard agree inv) l r ai aq al ar)).
move => st rho htest dr.
pose g := point_state st rho.
pose out := joint_run l r g.
have ng : normalized g := point_normalized st dr.
have ew := @joint_run_witness_statement l r g al ar ng.
have no := exact_witness_normalized al ar ng ew.
exists out; split; first exact: ew.
case sync : (counter st.1 == counter st.2).
- have isync := eqP sync.
  have iact : (counter st.1 < T)%N := (andP htest).1.
  have next_bound : ((counter st.1).+1 <= T)%N := iact.
  pose next := (counter st.1).+1.
  change (is_true (next <= T)%N) in next_bound.
  have aff uv : out uv != 0 -> counter uv.1 = next /\ counter uv.2 = next.
    move => nz.
    have good : (counter uv.1 == (counter st.1).+1) && (counter uv.2 == (counter st.2).+1).
      apply/negPn/negP => bad.
      have h0 : out uv = 0 := @qnn_joint_counter u v q t x n X Y U st uv rho distinct bad.
      by move: nz; rewrite h0 eqxx.
    move/andP : good => [/eqP hl /eqP hr].
    by split; [exact: hl | rewrite hr -isync].
  have same uv : out uv != 0 -> guard agree inv uv = shift (charge next) post uv.
    move => /aff [hl hr].
    change ((if (counter uv.1 < T)%N == (counter uv.2 < T)%N then
       (if (counter uv.1 == counter uv.2) && (counter uv.1 <= T)%N then
          shift (charge (counter uv.1)) post uv
        else block_infinity)
       else block_infinity) = shift (charge next) post uv).
    by rewrite hl hr !eqxx next_bound.
  have he := @qnn_expect_support [the countType of (S*S)%type] Hjoint
    (guard agree inv) (shift (charge next) post) out aq (shift_admissible_statement (charge next) ap) no.1 same.
  have pre_eq : inv st = shift (charge (counter st.1)) post st.
    change ((if (counter st.1 == counter st.2) && (counter st.1 <= T)%N then
       shift (charge (counter st.1)) post st else block_infinity) = shift (charge (counter st.1)) post st).
    by rewrite sync (ltnW iact).
  pose before := assertion.expect post g.
  pose after := assertion.expect post out.
  have drift : (after <= before + (4 * c)%:E)%E :=
    qnn_body_post_drift ix iy ng ew.
  have gap := esym (@subnSK (counter st.1) T iact).
  have charge_step : 4 * c + charge next = charge (counter st.1).
    rewrite /charge /next gap -natr1; ring.
  have remaining : (before + (4 * c)%:E + (charge next)%:E =
      before + (charge (counter st.1))%:E)%E.
    by rewrite -addeA -EFinD charge_step.
  have chain := leeD drift (lexx (charge next)%:E).
  rewrite remaining in chain.
  have output_cost : assertion.expect (guard agree inv) out =
      (after + (charge next)%:E)%E.
    rewrite he (@expect_shift_statement _ Hjoint (charge next) post out ap no.1).
    have mass_out : raw_mass out = 1 := no.2.
    by rewrite mass_out mulr1.
  have at_point : before = block_expect (post st) rho :=
    @expect_point_raw _ Hjoint post st rho ap (den1lf_psd dr).
  have input_cost : block_expect (inv st) rho =
      (before + (charge (counter st.1))%:E)%E.
    by rewrite pre_eq /shift block_shift_expect (den1lf_trlf dr) /= mulr1 -at_point.
  change (assertion.expect (guard agree inv) out <= block_expect (inv st) rho)%E.
  rewrite output_cost input_cost.
  exact chain.
- have pre_inf : inv st = block_infinity.
    change ((if (counter st.1 == counter st.2) && (counter st.1 <= T)%N then
       shift (charge (counter st.1)) post st else block_infinity) = block_infinity).
    by rewrite sync.
  have nr : rho != 0.
    apply/eqP => z.
    by move: (den1lf_trlf dr); rewrite z linear0 => /eqP; rewrite eq_sym oner_eq0.
  by rewrite pre_inf (@infinity_nonzero_statement Hjoint rho (den1lf_psd dr) nr) leey.
Qed.

End StepCosts.

Lemma lics26_qnn_loop_step : (qnn_loop_step valid).
Proof.
move => u v q t x T n X Y U P c distinct [ix [iy _]] c0 near.
exact: (@qnn_loop_step_valid u v q t x T n X Y U P c c0 near distinct ix iy).
Qed.

Lemma general_qnn_loop_step : (qnn_loop_step valid_partial).
Proof.
move => u v q t x T n X Y U P c distinct neighbors c0 near.
exact: (@lics26_qnn_loop_step u v q t x T n X Y U P c distinct neighbors c0 near).2.2.
Qed.

Section QnnInitialization.
Local Notation ev t s := (esem (var_ t) s).
Local Notation post := qnn_post.
Local Notation inv := qnn_invariant.
Local Notation exit t T := (guards_exit (qnn_test t T) (qnn_test t T)).
Local Notation agree t T := (LICS26.guards_agree (qnn_test t T) (qnn_test t T)).

Local

Lemma counter_exit (H : chsType) (A : block H) (T i j : nat) (c : R) :
  block_le A
    (if ~~ (i < T)%N && ~~ (j < T)%N
     then if (i == j) && (i <= T)%N
          then block_shift (((T - i)%N)%:R * 4 * c) A
          else block_infinity
     else block_infinity).
Proof.
have top : block_le A block_infinity.
  by rewrite /block_le /block_infinity /assertion.compressed /=
    !comp_lfun0l ?comp_lfun0r lexx.
case gt : (~~ (i < T)%N && ~~ (j < T)%N); last exact: top.
case ij : ((i == j) && (i <= T)%N); last exact: top.
move/andP : gt => [geT _].
move/andP : ij => [_ leT].
have ge : (T <= i)%N by rewrite leqNgt.
have eqT : i = T by apply/eqP; rewrite eqn_leq leT ge.
rewrite eqT subnn /= !mul0r block_shift0.
split; [exact: projf_idem | exact: lexx].
Qed.

Lemma qnn_exit_consequence u (q : wf_qreg u) (P : 'FO('Ht u))
    (t : cvar CNat) T (c : R) :
  le (post q P) (guard (exit t T) (inv q P t T c)).
Proof.
move => st.
exact (@counter_exit Hjoint (post q P st) T (ev t st.1) (ev t st.2) c).
Qed.

Definition qnn_prefix u (q : wf_qreg u) (phi : 'NS('Ht u)) (t : cvar CNat) :=
  Sequence (Initialize q (cst_ phi)) (Assign t (cst_ 0%N)).

Lemma qnn_prefix_ast u (q : wf_qreg u) (phi : 'NS('Ht u)) (t : cvar CNat) :
  ast (qnn_prefix q phi t).
Proof.
apply: ast_sequence; [exact: initialize_ast | exact: assign_ast].
Qed.

Local Lemma sunit_dual_const (I : choiceType) (H : chsType) (i : I)
    (A : 'SO(H)) (E : 'End(H)) :
  (fun j => dualso (sunit_def i A j) E) = sunit_def i (dualso A E).
Proof.
apply/funext => j; rewrite /sunit_def.
by case: (j == i); rewrite ?dualso0 ?soE.
Qed.

Local Lemma sunit_composition_left (I : choiceType) (H : chsType)
    (s : I) (A : 'SO(H)) (k : I -> 'SO(H)) :
  (fun i => k i :o sunit_def s A i) = sunit_def s (k s :o A).
Proof.
apply/funext => i; rewrite /sunit_def.
by case: (eqVneq i s) => [ -> | _]; rewrite ?comp_so0r.
Qed.

Lemma qnn_prefix_row u (q : wf_qreg u) (phi : 'NS('Ht u))
    (t : cvar CNat) (s : S) :
  (fun m : S => denote (qnn_prefix q phi t) s m) =
  sunit_def (@cmset CNat s (cvname t) 0%N)
    (liftfso (initialso (tv2v q (phi : ('Ht u : hermitianType)))) : 'SO(Hq)).
Proof.
apply/funext => m.
pose i : S := @cmset CNat s (cvname t) 0%N.
pose k := liftfso (initialso (tv2v q (phi : ('Ht u : hermitianType)))).
pose a (h : S) : 'SO(Hq) := sunit_def (@cmset CNat h (cvname t) 0%N) \:1 m.
change (sum (fun h : S => a h :o sunit_def s k h) = sunit_def i k m).
rewrite sunit_composition_left sunit_sum /a /i /sunit_def.
by case: (m == @cmset CNat s (cvname t) 0%N); rewrite ?comp_so1l ?comp_so0l.
Qed.

Lemma qnn_prefix_support u (q : wf_qreg u) (phi : 'NS('Ht u))
    (t : cvar CNat) (s m : S) :
  ev t m != 0%N -> denote (qnn_prefix q phi t) s m = 0.
Proof.
move => nz.
pose i : S := @cmset CNat s (cvname t) 0%N.
pose k := liftfso (initialso (tv2v q (phi : ('Ht u : hermitianType)))).
have row : denote (qnn_prefix q phi t) s m = sunit_def i k m :=
  congr1 (fun f : S -> 'SO(Hq) => f m) (qnn_prefix_row q phi t s).
have ne : m != i.
  apply/negP => /eqP e.
  have i0 : ev t i = 0%N := @get_set_eq CNat s t 0%N.
  have m0 := etrans (congr1 (fun h : S => ev t h) e) i0.
  exact: ((elimT negP nz) (introT eqP m0)).
by rewrite row /sunit_def (negPf ne).
Qed.

Local Lemma qnn_prefix_const_wp u (q : wf_qreg u) (phi : 'NS('Ht u))
    (t : cvar CNat) (x : 'End(Hq)) (s : S) :
  wp (qnn_prefix q phi t) (fun _ => x) s =
    dualso (liftfso (initialso (tv2v q (phi : ('Ht u : hermitianType))))) x.
Proof.
pose i : S := @cmset CNat s (cvname t) 0%N.
pose k := liftfso (initialso (tv2v q (phi : ('Ht u : hermitianType)))).
pose F (f : S -> 'SO(Hq)) := fun m => dualso (f m) x.
have de : (fun m => dualso (denote (qnn_prefix q phi t) s m) x) =
    sunit_def i (dualso k x) :=
  etrans (congr1 F (qnn_prefix_row q phi t s)) (sunit_dual_const i k x).
change (sum (fun m : S => dualso (denote (qnn_prefix q phi t) s m) x) =
  dualso k x).
by rewrite de sunit_sum.
Qed.

Local Notation qnn_initial_value u phi P :=
  ([<(phi : ('Ht u : hermitianType)) ; P (phi : ('Ht u : hermitianType))>]).

Lemma qnn_prefix_wp u (q : wf_qreg u) (phi : 'NS('Ht u))
    (P : 'FO('Ht u)) (t : cvar CNat) :
  wp (qnn_prefix q phi t) (fun _ => liftf_lf (tf2f q q P)) =
    (fun _ => qnn_initial_value u phi P *: (\1 : 'End(Hq))).
Proof.
apply/funext => s.
by rewrite qnn_prefix_const_wp liftfso_dual liftfsoEf dualso_initialE linearZ /=
  liftf_lf1 tf2f_apply tv2v_dot.
Qed.

Lemma qnn_prefix_wp_opp u (q : wf_qreg u) (phi : 'NS('Ht u))
    (P : 'FO('Ht u)) (t : cvar CNat) :
  wp (qnn_prefix q phi t) (fun _ => - liftf_lf (tf2f q q P)) =
    (fun _ => (- qnn_initial_value u phi P) *: (\1 : 'End(Hq))).
Proof.
apply/funext => s.
pose A : unary_observable := fun _ => liftf_lf (tf2f q q P).
have v : wp (qnn_prefix q phi t) A s = qnn_initial_value u phi P *: \1 :=
  congr1 (fun f : unary_observable => f s) (qnn_prefix_wp q phi P t).
rewrite qnn_prefix_const_wp linearN /=.
rewrite -(@qnn_prefix_const_wp u q phi t (A s) s).
by rewrite v scaleNr.
Qed.

Lemma qnn_prefix_joint_support u (q : wf_qreg u) (phi : 'NS('Ht u))
    (t : cvar CNat) (g : joint_state) (uv : S * S) :
  ~~ ((ev t uv.1 == 0%N) && (ev t uv.2 == 0%N)) ->
  joint_run (qnn_prefix q phi t) (qnn_prefix q phi t) g uv = 0.
Proof.
move => /nandP [nl | nr]; rewrite /joint_run
  -[RHS](@summable_sum_cst0 (S * S)%type _ [the completeNormedModType C of 'End(Hjoint)]).
all : apply: eq_sum => st.
- rewrite (@qnn_prefix_support u q phi t st.1 uv.1 nl).
  change (@tenso Hq Hq Hq Hq Hjoint Hjoint 0
    (denote (qnn_prefix q phi t) st.2 uv.2) (g st) = 0).
  by rewrite (@ten0so Hq Hq Hq Hq Hjoint Hjoint) soE.
- rewrite (@qnn_prefix_support u q phi t st.2 uv.2 nr).
  change (@tenso Hq Hq Hq Hq Hjoint Hjoint
    (denote (qnn_prefix q phi t) st.1 uv.1) 0 (g st) = 0).
  by rewrite (@tenso0 Hq Hq Hq Hq Hjoint Hjoint) soE.
Qed.

Local Lemma normalized_constant_expect (I : countType) (H : chsType)
    (r : R) (g : I -> 'End(H)) :
  normalized g -> assertion.expect (constant r) g = r%:E.
Proof.
move => [wf hm].
rewrite /constant (bounded_expect_statement (constant_observable_bounded I H r) wf).
change ((coupling.reward (fun _ => r%:C *: (\1 : 'End(H))) g)%:E = r%:E).
by rewrite (reward_constant r wf.2.1) hm mulr1.
Qed.

Lemma qnn_prefix_cost u (q : wf_qreg u) (phi : 'NS('Ht u))
    (P : 'FO('Ht u)) (t : cvar CNat) :
  let E := liftf_lf (tf2f q q P) in
  unary_bounded (fun _ => E) -> unary_bounded (fun _ => - E) ->
  forall g, normalized g ->
  let p := qnn_prefix q phi t in
  let out := joint_run p p g in
  normalized out /\ expect (post q P) out = 0%E.
Proof.
pose A : unary_observable := fun _ => liftf_lf (tf2f q q P).
pose B : unary_observable := fun _ => - liftf_lf (tf2f q q P).
pose p := qnn_prefix q phi t.
move => /= ba bb g ng.
pose out := joint_run p p g.
change (normalized out /\ expect (split A B) out = 0%E).
have la : ast p := qnn_prefix_ast q phi t.
have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
have nlo := @run_normalized p (left g) la nl.
have [wo [lo ro]] := (@joint_run_witness_statement p p g la la ng).2.2.
change (state_wf out) in wo.
change (left out = run p (left g)) in lo.
change (right out = run p (right g)) in ro.
split.
- split => //.
  have ml := (@marginals_mass_statement _ _ Hq Hq out wo).1.
  change (raw_mass (left out) = raw_mass out) in ml.
  by rewrite -ml lo nlo.2.
- rewrite (@split_pairing_statement A B out ba bb wo) lo ro.
  rewrite -(@wp_duality_statement p A (left g) ba nl.1) -(@wp_duality_statement p B (right g) bb nr.1).
  have wa : wp p A = (fun _ => [<(phi : ('Ht u : hermitianType)) ; P (phi : ('Ht u : hermitianType))>] *: (\1 : 'End(Hq))) :=
    qnn_prefix_wp q phi P t.
  have wb : wp p B = (fun _ => (- [<(phi : ('Ht u : hermitianType)) ; P (phi : ('Ht u : hermitianType))>]) *: (\1 : 'End(Hq))) :=
    qnn_prefix_wp_opp q phi P t.
  pose w : C := [<(phi : ('Ht u : hermitianType)) ; P (phi : ('Ht u : hermitianType))>].
  pose r : R := Re w.
  have w0 : 0 <= w.
    have wproof := (elimT (@obslf_dotP ('Ht u) (P : 'End('Ht u))) (is_obslf P))
      (phi : ('Ht u : hermitianType)).
    exact: (andP wproof).1.
  have rw : (r%:C : C) = w := RRe_real (ger0_real w0).
  have rmN : ((- r)%:C : C) = - (r%:C : C).
    change (((- r) +i* 0)%C = ((- r) +i* (- 0))%C).
    by rewrite oppr0.
  have rwN : - w = ((- r)%:C : C) := esym (etrans rmN (congr1 GRing.opp rw)).
  change (wp p A = (fun _ => w *: (\1 : 'End(Hq)))) in wa.
  change (wp p B = (fun _ => (- w) *: (\1 : 'End(Hq)))) in wb.
  pose W (a : C) : unary_observable := fun _ => a *: (\1 : 'End(Hq)).
  have wpA : wp p A = W r%:C := etrans wa (congr1 W (esym rw)).
  have wpB : wp p B = W ((- r)%:C) := etrans wb (congr1 W rwN).
  have Eleft : unary_expect (unary_embed (wp p A)) (left g) = r%:E :=
    etrans (congr1 (fun K => unary_expect (unary_embed K) (left g)) wpA)
      (normalized_constant_expect r nl).
  have Eright : unary_expect (unary_embed (wp p B)) (right g) = (- r)%:E :=
    etrans (congr1 (fun K => unary_expect (unary_embed K) (right g)) wpB)
      (normalized_constant_expect (- r) nr).
  have zero : (r%:E + (- r)%:E = 0)%E by rewrite -EFinD addrN.
  exact: (etrans (congr2 adde Eleft Eright) zero).
Qed.

Local Lemma counter_zero (H : chsType) (A : block H) (T i j : nat) (c : R) :
  i = 0%N -> j = 0%N ->
  (if (i < T)%N == (j < T)%N
   then if (i == j) && (i <= T)%N
        then block_shift (((T - i)%N)%:R * 4 * c) A
        else block_infinity
   else block_infinity) = block_shift (4 * c * T%:R) A.
Proof.
move => -> -> .
rewrite !eqxx leq0n /= ?subn0.
congr (block_shift _ A).
ring.
Qed.

Lemma qnn_zero_invariant u (q : wf_qreg u) (P : 'FO('Ht u))
    (t : cvar CNat) T (c : R) (uv : S * S) :
  ev t uv.1 = 0%N -> ev t uv.2 = 0%N ->
  guard (agree t T) (inv q P t T c) uv =
    shift (4 * c * T%:R) (post q P) uv.
Proof.
exact: (@counter_zero Hjoint (post q P uv) T (ev t uv.1) (ev t uv.2) c).
Qed.

Lemma qnn_init_valid u (q : wf_qreg u) (phi : 'NS('Ht u))
    (P : 'FO('Ht u)) (t : cvar CNat) T (c : R) :
  let E := liftf_lf (tf2f q q P) in
  unary_bounded (fun _ => E) -> unary_bounded (fun _ => - E) ->
  admissible (inv q P t T c) ->
  (forall (A B : assertion) (g : joint_state),
    admissible A -> admissible B -> state_wf g ->
    (forall i, g i != 0 -> A i = B i) ->
    expect A g = expect B g) ->
  valid (constant (4 * c * T%:R)) (qnn_prefix q phi t)
    (qnn_prefix q phi t) (guard (agree t T) (inv q P t T c)).
Proof.
move => /= ba bb ai expect_support.
pose p := qnn_prefix q phi t.
pose r : R := 4 * c * T%:R.
pose Q := guard (agree t T) (inv q P t T c).
have aq : admissible Q := guard_admissible_statement (agree t T) ai.
have ap : admissible (constant r) :=
  admissible_bounded_statement (constant_observable_bounded (S * S)%type Hjoint r).
have apost : admissible (post q P) := admissible_bounded_statement (bounded_split ba bb).
have aa : ast p := qnn_prefix_ast q phi t.
change (valid (constant r) p p Q).
split; first exact: aa.
split; first exact: aa.
apply: (proj1 (ast_exact_primary_statement ap aq aa aa)).
split; first exact: ap.
split; first exact: aq.
move => g ng.
pose out := joint_run p p g.
exists out; split; first exact: (@joint_run_witness_statement p p g aa aa ng).
have [no post_cost] := @qnn_prefix_cost u q phi P t ba bb g ng.
change (normalized out) in no.
change (expect (post q P) out = 0%E) in post_cost.
have supp uv : out uv != 0 -> Q uv = shift r (post q P) uv.
  move => nz.
  have z : (ev t uv.1 == 0%N) && (ev t uv.2 == 0%N).
    apply/negPn/negP => nzctr.
    have ou := @qnn_prefix_joint_support u q phi t g uv nzctr.
    exact: ((elimT negP nz) (introT eqP ou)).
  move/andP : z => [/eqP l /eqP rr].
  exact: (@qnn_zero_invariant u q P t T c uv l rr).
have sup := expect_support Q (shift r (post q P)) out aq (shift_admissible_statement r apost) no.1 supp.
change (assertion.expect Q out = assertion.expect (shift r (post q P)) out) in sup.
change (assertion.expect (post q P) out = 0%E) in post_cost.
change (assertion.expect Q out <= assertion.expect (constant r) g)%E.
have sh := expect_shift_statement r apost no.1.
have zero (a : \bar R) (m : R) : a = 0%E -> m = 1 -> (a + (r * m)%:E = r%:E)%E.
  by move => -> -> ; rewrite mulr1 add0e.
have l := etrans sup (etrans sh (zero _ _ post_cost no.2)).
have rr := normalized_constant_expect r ng.
have ee := etrans l (esym rr).
by rewrite ee lexx.
Qed.

Local Lemma denotation_valid c1 c2 d1 d2 (P Q : assertion) :
  denote c1 = denote d1 ->
  denote c2 = denote d2 ->
  valid P c1 c2 Q -> valid P d1 d2 Q.
Proof.
pose run_of (k : kernel) (d : unary_state) :=
  run_kernel (fun s t => k s t) d.
move => e1 e2 [ac1 [ac2 [ap [aq w]]]].
have r1 : run c1 = run d1 := congr1 run_of e1.
have r2 : run c2 = run d2 := congr1 run_of e2.
split.
- move => d wd; rewrite -r1; exact: ac1 d wd.
split.
- move => d wd; rewrite -r2; exact: ac2 d wd.
split; first exact: ap.
split; first exact: aq.
move => g ng.
have [out [pw cost]] := w g ng.
exists out; split; last exact: cost.
by rewrite /partial_witness -r1 -r2.
Qed.

Lemma qnn_stability_from_initialization u v (q : wf_qreg u)
    (phi : 'NS('Ht u)) (t : cvar CNat) (x : cvar v)
    T n (X Y : 'I_n.+1 -> eval_ctype v) (U : eval_ctype v -> 'FU('Ht u))
    (P : 'FO('Ht u)) (c : R) :
  let loop k := While (qnn_test t T) (qnn_body q t x k U) in
  let I := inv q P t T c in
  let A := guard (agree t T) I in
  let Pre := constant (4 * c * T%:R) in
  admissible I -> admissible (post q P) ->
  ast (loop X) -> ast (loop Y) ->
  valid Pre (qnn_prefix q phi t) (qnn_prefix q phi t) A ->
  valid
    (guard (guards_active (qnn_test t T) (qnn_test t T)) I)
    (qnn_body q t x X U) (qnn_body q t x Y U) A ->
  valid Pre (qnn_program q phi t x T X U)
    (qnn_program q phi t x T Y U) (post q P).
Proof.
move => /=.
pose b := qnn_test t T.
pose c1 := qnn_body q t x X U.
pose c2 := qnn_body q t x Y U.
pose I := inv q P t T c.
pose A := guard (LICS26.guards_agree b b) I.
pose Pre : assertion := constant (4 * c * T%:R).
pose p := qnn_prefix q phi t.
move => ai apo tl1 tl2 init step.
have loop := @while_sync_lower_bounded_statement b b c1 c2 I
  ai step.1 step.2.1 tl1 tl2 step.
have finish :=
  @LICS26.consequence_statement A A (guard (guards_exit b b) I) (post q P)
    (While b c1) (While b c2) loop.2.2.1 apo
    (le_refl_statement A) loop (qnn_exit_consequence q P t T c).
have seq := @LICS26.sequence_statement Pre A (post q P) p p (While b c1) (While b c2) init finish.
have dl : denote (Sequence p (While b c1)) =
  denote (qnn_program q phi t x T X U) :=
  denote_sequenceA (Initialize q (cst_ phi)) (Assign t (cst_ 0%N)) (While b c1).
have dr : denote (Sequence p (While b c2)) =
  denote (qnn_program q phi t x T Y U) :=
  denote_sequenceA (Initialize q (cst_ phi)) (Assign t (cst_ 0%N)) (While b c2).
exact: denotation_valid dl dr seq.
Qed.
End QnnInitialization.

Lemma lics26_qnn_stability : (qnn_stability valid).
Proof.
move => u v q phi t x T n X Y U P c different neighbors c0 near.
have ai := @qnn_invariant_admissible u q P t T c c0.
have apo := admissible_bounded_statement (@qnn_post_bounded u q P).
have [ba bb] := @qnn_observable_bounded u q P.
have tl1 := @qnn_loop_ast u v q t x T n X U different.
have tl2 := @qnn_loop_ast u v q t x T n Y U different.
have same (A B : assertion) (g : joint_state) := @qnn_expect_support _ _ A B g.
have init := @qnn_init_valid u q phi P t T c ba bb ai same.
have step := @lics26_qnn_loop_step u v q t x T n X Y U P c different neighbors c0 near.
exact (@qnn_stability_from_initialization u v q phi t x T n X Y U P c ai apo tl1 tl2 init step).
Qed.

Lemma general_qnn_stability : (qnn_stability valid_partial).
Proof.
move => u v q phi t x T n X Y U P c different neighbors c0 near.
exact (@lics26_qnn_stability u v q phi t x T n X Y U P c different neighbors c0 near).2.2.
Qed.

Lemma lics26_qnn_stability_derivability : (qnn_stability LICS26.derives).
Proof.
move => u v q phi t x T n X Y U P c different neighbors c0 near.
apply: LICS26.core_completeness_statement.
exact (@lics26_qnn_stability u v q phi t x T n X Y U P c different neighbors c0 near).
Qed.

Lemma general_qnn_stability_derivability : (qnn_stability derives).
Proof.
move => u v q phi t x T n X Y U P c different neighbors c0 near.
apply: core_completeness_statement.
exact (@general_qnn_stability u v q phi t x T n X Y U P c different neighbors c0 near).
Qed.

(* POPL 2020 quantitative reward logic, Proposition 6.1. *)
Module POPL20_expectation.

Lemma uniformity_encoding_statement :
  forall (basis : 'ONB(Hq)) c, ast c ->
  (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    valid_rqpd
      (fun _ => (GRing.inv ((dim Hq)%:R : R))%:C *: (\1 : 'End(Hjoint))) c c
      (fun _ => tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)))).
Proof.
exact: uniformityApplications_uniformity_encoding.
Qed.

Lemma uniformity_separable_encoding_statement :
  forall (basis aux : 'ONB(Hq)) c,
  ast c -> (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    rqpd_under separable_input (fun _ => bell_predicate aux) c c
      (fun _ => tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq)))).
Proof.
exact: popl_uniformity_separable_encoding.
Qed.

End POPL20_expectation.

(* POPL 2020 qualitative/projective relational logic, program equality. *)
Module POPL20_projection.

Lemma program_equivalence_statement :
  forall c1 c2,
  ast c1 -> ast c2 ->
  (programs_equal c1 c2 <-> projective_valid equality_predicate c1 c2 equality_predicate).
Proof.
exact: optimalTransport_program_equivalence.
Qed.

End POPL20_projection.

(* LICS 2025 nonnegative partial-cost logic. The derivability equivalences
   use AST commands in the translated source fragment. *)
Module LICS25.

Lemma trace_distance_encoding_statement :
  forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid_partial_nonnegative (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: lics25_trace_distance_encoding.
Qed.

Lemma trace_distance_derivability_statement :
  forall X c1 c2 B1 B2,
  translated_source_program c1 ->
  translated_source_program c2 ->
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> partial_derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: applicationPaperDerivability_trace_distance_derivability.
Qed.

Lemma transport_lipschitz_statement :
  forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid_partial_nonnegative (scale a Q) c1 c2 Q).
Proof.
exact: lics25_transport_lipschitz.
Qed.

Lemma transport_lipschitz_derivability_statement :
  forall Q (a : R) c1 c2,
  translated_source_program c1 ->
  translated_source_program c2 -> bounded Q ->
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> partial_derives (scale a Q) c1 c2 Q).
Proof.
exact: applicationPaperDerivability_transport_lipschitz_derivability.
Qed.

Lemma noninterference_encoding_statement :
  forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid_partial_nonnegative act reset group observers removed allowed).
Proof.
exact: lics25_noninterference_encoding.
Qed.

Lemma noninterference_derivability_statement :
  forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  translated_source_program reset ->
  (forall ac, translated_source_program (act ac)) ->
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments partial_derives
     act reset group observers removed allowed).
Proof.
exact: application_lics25_noninterference_derivability.
Qed.

Lemma bounded_equivalence_encoding_statement :
  forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid_partial_nonnegative (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: lics25_bounded_equivalence_encoding.
Qed.

Lemma bounded_equivalence_derivability_statement :
  forall c1 c2
  (E F : 'QC(Hq)),
  translated_source_program c1 ->
  translated_source_program c2 ->
  ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> partial_derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: applicationPaperDerivability_bounded_equivalence_derivability.
Qed.

Lemma privacy_adjacency_encoding_statement :
  forall Adj alpha delta c,
  1 <= alpha -> 0 <= delta -> ast c ->
  (privacy Adj alpha delta c <-> forall M, unary_effect M ->
    cost_under (marginal_side Adj) (constant (alpha + delta)) c c
      (split M (fun s => alpha%:C *: (\1 - M s)))).
Proof.
exact: lics25_privacy_adjacency_encoding.
Qed.

Lemma qubit_privacy_encoding_statement :
  forall n
  (q : wf_qreg (QArray n QBool)) (E : 'QC(Hq)) c epsilon delta,
  mset q = finset.setT -> 0 < epsilon -> 0 < delta -> ast c ->
  realizes_quantum_channel c E ->
  (qubit_privacy q (expR epsilon) delta E <-> forall M : 'End(Hq), M \is obslf ->
    cost_under (marginal_side (qubit_input_neighbors q)) (constant (expR epsilon + delta)) c c
      (split (fun _ => M) (fun _ => (expR epsilon)%:C *: (\1 - M)))).
Proof.
exact: lics25_qubit_privacy_encoding.
Qed.

Lemma diamond_matrix_hoare_encoding_statement :
  forall E F epsilon,
  0 <= epsilon ->
  ((diamond_difference E F <= (2 * epsilon)%:E)%E <->
    forall M : 'End(Hjoint), M \is obslf ->
      nonnegative (fun _ : unit * unit => diamond_matrix_pre epsilon) /\
      nonnegative (fun _ : unit * unit => diamond_matrix_post M) /\
      kernel_partial_under (fun _ => True)
        (fun _ : unit * unit => diamond_matrix_pre epsilon)
        (unit_kernel (reference_channel E)) (unit_kernel (reference_channel F))
        (fun _ : unit * unit => diamond_matrix_post M)).
Proof.
exact: lics25_diamond_matrix_hoare_encoding.
Qed.

Lemma diamond_command_derivability_statement :
  forall (H : chsType)
  (U : 'FGI(tensor_space H H,Hq)) (E F : 'QC(H)) c d epsilon,
  0 <= epsilon -> ast c -> ast d ->
  translated_source_program c ->
  translated_source_program d ->
  realizes_reference_channel U c E -> realizes_reference_channel U d F ->
  (Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
   diamond_command_comparison partial_derives c d epsilon).
Proof.
exact: lics25_diamond_command_derivability.
Qed.

End LICS25.

(* AST admissible-cost logic. The initial reductions instantiate LICS 2025
   Section VIII. Bern/CQUnif² and QNN stability are LICS 2026 Section 7
   examples, with the split and invariant obligations of Appendices F and G. *)
Module LICS26.

Lemma trace_distance_encoding_statement :
  forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: trace_distance_encoding.
Qed.

Lemma trace_distance_derivability_statement :
  forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> LICS26.derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: trace_distance_derivability.
Qed.

Lemma transport_lipschitz_statement :
  forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid (scale a Q) c1 c2 Q).
Proof.
exact: transport_lipschitz.
Qed.

Lemma transport_lipschitz_derivability_statement :
  forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> LICS26.derives (scale a Q) c1 c2 Q).
Proof.
exact: transport_lipschitz_derivability.
Qed.

Lemma noninterference_encoding_statement :
  forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid act reset group observers removed allowed).
Proof.
exact: lics26_noninterference_encoding.
Qed.

Lemma bounded_equivalence_encoding_statement :
  forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: bounded_equivalence_encoding.
Qed.

Lemma bounded_equivalence_derivability_statement :
  forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> LICS26.derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: bounded_equivalence_derivability.
Qed.

Lemma bern_cq_uniform_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z,
  cvname y != cvname z ->
  valid (constant 0) (bern_program x) (cq_unif_pair q y z) (bern_cq_post x y z).
Proof.
exact: bern_cq_uniform.
Qed.

Lemma bern_cq_uniform_derivability_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z,
  cvname y != cvname z ->
  LICS26.derives (constant 0) (bern_program x) (cq_unif_pair q y z) (bern_cq_post x y z).
Proof.
exact: bern_cq_uniform_derivability.
Qed.

Lemma bern_cq_split_obligation_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z A B,
  cvname y != cvname z -> dual_feasible (bern_cq_post x y z) A B ->
  le (split_wp (bern_program x) (cq_unif_pair q y z) A B) (constant 0).
Proof.
exact: bern_cq_split_obligation.
Qed.

Lemma qnn_stability_statement :
  qnn_stability valid.
Proof.
exact: lics26_qnn_stability.
Qed.

Lemma qnn_stability_derivability_statement :
  qnn_stability LICS26.derives.
Proof.
exact: lics26_qnn_stability_derivability.
Qed.

Lemma qnn_loop_step_statement :
  qnn_loop_step valid.
Proof.
exact: lics26_qnn_loop_step.
Qed.

End LICS26.

(* All logical examples, in the single admissible partial-cost
   semantics.  AST is retained where it is required by the observational
   equivalence, rather than built into the judgment.  Pure mathematics,
   including the scalar classical-transport reduction, is shared once. *)
Module General.

Lemma program_equivalence_statement :
  forall c1 c2,
  ast c1 -> ast c2 ->
  (programs_equal c1 c2 <->
    valid_partial (projective equality_predicate) c1 c2
      (projective equality_predicate)).
Proof.
exact: program_equivalence.
Qed.

Lemma uniformity_encoding_statement :
  forall (basis : 'ONB(Hq)) c, ast c ->
  (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    valid_partial
      (embed (fun _ => \1 -
        (GRing.inv ((dim Hq)%:R : R))%:C *: (\1 : 'End(Hjoint)))) c c
      (embed (fun _ => \1 -
        tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq))))).
Proof.
exact: applicationEmbeddings_uniformity_encoding.
Qed.

Lemma trace_distance_encoding_statement :
  forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M ->
      valid_partial (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: general_trace_distance_encoding.
Qed.

Lemma trace_distance_derivability_statement :
  forall X c1 c2 B1 B2,
  ast c1 -> ast c2 -> unary_bounded B1 -> unary_bounded B2 ->
  nonnegative (unary_embed B1) -> nonnegative (unary_embed B2) ->
  (trace_distance_bound X c1 c2 B1 B2 <->
    forall M, unary_effect M -> derives
      (trace_encoding_pre X B1 B2) c1 c2 (trace_encoding_post M)).
Proof.
exact: applicationGeneralDerivability_trace_distance_derivability.
Qed.

Lemma transport_lipschitz_statement :
  forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> valid_partial (scale a Q) c1 c2 Q).
Proof.
exact: general_transport_lipschitz.
Qed.

Lemma transport_lipschitz_derivability_statement :
  forall Q (a : R) c1 c2,
  nonnegative Q -> 0 <= a -> ast c1 -> ast c2 ->
  (transport_contracts Q a c1 c2 <-> derives (scale a Q) c1 c2 Q).
Proof.
exact: applicationGeneralDerivability_transport_lipschitz_derivability.
Qed.

Lemma noninterference_encoding_statement :
  forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments valid_partial act reset group observers removed allowed).
Proof.
exact: general_noninterference_encoding.
Qed.

Lemma noninterference_derivability_statement :
  forall (A C : Type)
  (act : A * C -> command) (E : A * C -> 'QC(Hq)) reset s group observers removed allowed,
  prepares_zero reset -> ast reset ->
  (forall ac, ast (act ac) /\ realizes_quantum_channel (act ac) (E ac)) ->
  (event_noninterference act group observers removed s allowed <->
   observer_judgments derives
     act reset group observers removed allowed).
Proof.
exact: application_general_noninterference_derivability.
Qed.

Lemma bounded_equivalence_encoding_statement :
  forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n ->
    valid_partial (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: general_bounded_equivalence_encoding.
Qed.

Lemma bounded_equivalence_derivability_statement :
  forall c1 c2
  (E F : 'QC(Hq)), ast c1 -> ast c2 ->
  realizes_quantum_channel c1 E -> realizes_quantum_channel c2 F ->
  (matrix_channels_equal E F <-> forall Y Z n,
    equality_dual_feasible Y Z n -> derives
      (bounded_equivalence_pre n) c1 c2 (bounded_equivalence_post Y Z n)).
Proof.
exact: applicationGeneralDerivability_bounded_equivalence_derivability.
Qed.

Lemma privacy_adjacency_encoding_statement :
  forall Adj alpha delta c,
  1 <= alpha -> 0 <= delta -> ast c ->
  (privacy Adj alpha delta c <-> forall M, unary_effect M ->
    partial_under (marginal_side Adj) (constant (alpha + delta)) c c
      (split M (fun s => alpha%:C *: (\1 - M s)))).
Proof.
exact: general_privacy_adjacency_encoding.
Qed.

Lemma qubit_privacy_encoding_statement :
  forall n
  (q : wf_qreg (QArray n QBool)) (E : 'QC(Hq)) c epsilon delta,
  mset q = finset.setT -> 0 < epsilon -> 0 < delta -> ast c ->
  realizes_quantum_channel c E ->
  (qubit_privacy q (expR epsilon) delta E <-> forall M : 'End(Hq), M \is obslf ->
    partial_under (marginal_side (qubit_input_neighbors q)) (constant (expR epsilon + delta)) c c
      (split (fun _ => M) (fun _ => (expR epsilon)%:C *: (\1 - M)))).
Proof.
exact: general_qubit_privacy_encoding.
Qed.

Lemma diamond_matrix_hoare_encoding_statement :
  forall E F epsilon,
  0 <= epsilon ->
  ((diamond_difference E F <= (2 * epsilon)%:E)%E <->
    forall M : 'End(Hjoint), M \is obslf ->
      kernel_partial_under (fun _ => True)
        (fun _ : unit * unit => diamond_matrix_pre epsilon)
        (unit_kernel (reference_channel E)) (unit_kernel (reference_channel F))
        (fun _ : unit * unit => diamond_matrix_post M)).
Proof.
exact: general_diamond_matrix_hoare_encoding.
Qed.

Lemma bern_cq_uniform_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z,
  cvname y != cvname z ->
  valid_partial (constant 0) (bern_program x) (cq_unif_pair q y z) (bern_cq_post x y z).
Proof.
exact: bern_cq_primary.
Qed.

Lemma bern_cq_uniform_derivability_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z,
  cvname y != cvname z ->
  derives (constant 0) (bern_program x) (cq_unif_pair q y z) (bern_cq_post x y z).
Proof.
exact: bern_cq_primary_derivability.
Qed.

Lemma bern_cq_split_obligation_statement :
  forall (q : wf_qreg (QPair QBool QBool)) x y z A B,
  cvname y != cvname z -> dual_feasible (bern_cq_post x y z) A B ->
  le (split_wp (bern_program x) (cq_unif_pair q y z) A B) (constant 0).
Proof.
exact: bern_cq_split_obligation.
Qed.

Lemma qnn_stability_statement :
  qnn_stability valid_partial.
Proof.
exact: general_qnn_stability.
Qed.

Lemma qnn_stability_derivability_statement :
  qnn_stability derives.
Proof.
exact: general_qnn_stability_derivability.
Qed.

Lemma qnn_loop_step_statement :
  qnn_loop_step valid_partial.
Proof.
exact: general_qnn_loop_step.
Qed.

Lemma diamond_command_derivability_statement :
  forall (H : chsType)
  (U : 'FGI(tensor_space H H,Hq)) (E F : 'QC(H)) c d epsilon,
  0 <= epsilon -> ast c -> ast d ->
  realizes_reference_channel U c E -> realizes_reference_channel U d F ->
  (Re (diamond_norm ((E : 'SO(H)) - (F : 'SO(H)))) <= 2 * epsilon <->
   diamond_command_comparison derives c d epsilon).
Proof.
exact: general_diamond_command_derivability.
Qed.

Lemma uniformity_separable_encoding_statement :
  forall (basis aux : 'ONB(Hq)) c,
  ast c -> (uniform_quantum_output basis c <-> forall i : 'I_(dim Hq),
    partial_under separable_input (embed (fun _ => \1 - bell_predicate aux)) c c
      (embed (fun _ => \1 - tensor_op (outp (basis i) (basis i)) (\1 : 'End(Hq))))).
Proof.
exact: general_uniformity_separable_encoding.
Qed.

End General.
