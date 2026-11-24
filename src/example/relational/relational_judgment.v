(**md**************************************************************************)
(* # Relational judgments and semantic relationships                         *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*                   run c == raw execution of a command on a cq-state.       *)
(*                  wp c A == raw observable backward transformer.            *)
(*                     ast == mass preservation on well-formed input states.  *)
(*             valid_exact == admissible cost validity with exact couplings.  *)
(*           valid_partial == admissible cost validity with budget-one        *)
(*                            partial output couplings and normalized inputs. *)
(*              valid_rqpd == effect rewards with trace-loss allowance.       *)
(*        projective_valid == relational validity expressed by support.       *)
(*        partial_dual_pre == input assertion of a partial dual test.         *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(*    wp_duality_statement == bounded expectations are dual to execution.     *)
(* ast_exact_primary_statement                                                *)
(*                        == exact and partial validity coincide under AST   *)
(*                           for admissible assertions.                       *)
(* partial_dual_characterization_statement                                    *)
(*                        == partial validity is characterized by feasible    *)
(*                           partial transport dual tests.                    *)
(* projective_ast_partial_statement                                           *)
(*                        == support validity embeds into partial costs       *)
(*                           when both commands are AST.                      *)
(*                                                                            *)
(* Proof-system syntax is defined in the corresponding logic files.           *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences derive.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 purification lfpred superop quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate.
From quantum.example.relational Require Import language assertion semantics coupling.

Import hermitian tensor2 superop lfpred cqstate language semantics coupling Order.TTheory assertion.
Import Order.LTheory GRing.Theory Num.Def Num.Theory DefaultQMem.Exports.
Import Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology.
Import numFieldNormedType.Exports complex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope complex_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.
Local Notation S := (Countable.clone cmem _).

Definition Hq : chsType := 'H[msys]_finset.setT.
Definition Hjoint : chsType := tensor_space Hq Hq.
(* Raw application is shared by countable instruments and the direct
   context-indexed denotation. No correctness proof is hidden here. *)
Definition run_kernel {I J : choiceType} {H K : chsType}
    (k : I -> J -> 'SO(H,K)) (d : I -> 'End(H)) : J -> 'End(K) :=
  fun t => sum (fun s => k s t (d s)).

Local Notation store := (Countable.clone cmem _).
Local Notation eval := esem.
Definition unary_state := store -> 'End(Hq).
Definition joint_state := (store * store)%type -> 'End(Hjoint).
Definition unary_observable := store -> 'End(Hq).
Definition joint_observable := (store * store)%type -> 'End(Hjoint).
Definition unary_assertion := assertion store Hq.
Definition assertion := assertion (store * store)%type Hjoint.
Definition embed (A : joint_observable) : assertion := embed A.
Definition unary_embed (A : unary_observable) : unary_assertion := assertion.embed A.
Definition unary_bounded (A : unary_observable) : Prop :=
  bounded (unary_embed A).
Definition joint_bounded (A : joint_observable) : Prop := bounded (embed A).
Definition left (g : joint_state) : unary_state :=
  @marginal_left store store Hq Hq g.
Definition right (g : joint_state) : unary_state :=
  @marginal_right store store Hq Hq g.
Definition expect (P : assertion) (g : joint_state) : \bar R := expect P g.
Definition unary_expect (P : unary_assertion) (d : unary_state) : \bar R :=
  assertion.expect P d.

(* Total raw functions; properties are stated only on state_wf inputs.
   This exposes every sum without requiring a proof to construct its output. *)
Definition run (c : command) (d : unary_state) : unary_state :=
  run_kernel (fun s t => denote c s t) d.
Definition ast (c : command) : Prop := forall d,
  state_wf d -> mass (run c d) = mass d.
Definition joint_run (c1 c2 : command) (g : joint_state) : joint_state :=
  fun uv => sum (fun st => tensor_map
    (denote c1 st.1 uv.1)
    (denote c2 st.2 uv.2) (g st)).
Definition wp (c : command) (A : unary_observable) : unary_observable :=
  fun s => sum (fun t => (denote c s t)^*o (A t)).
Definition joint_wp (c1 c2 : command) (A : joint_observable) : joint_observable :=
  fun st => sum (fun uv => tensor_map
    (dualso (denote c1 st.1 uv.1))
    (dualso (denote c2 st.2 uv.2)) (A uv)).
Definition split_raw (A B : unary_observable) : joint_observable :=
  @transport_split store store Hq Hq A B.
Definition split (A B : unary_observable) : assertion := embed (split_raw A B).
Definition split_wp (c1 c2 : command) (A B : unary_observable) : assertion :=
  split (wp c1 A) (wp c2 B).
Definition dual_feasible (Q : assertion) (A B : unary_observable) : Prop :=
  transport_feasible Q A B.

Definition exact_witness (c1 c2 : command) (g out : joint_state) : Prop :=
  exact_coupling (run c1 (left g)) (run c2 (right g)) out.
Definition partial_witness (c1 c2 : command) (g out : joint_state) : Prop :=
  partial_coupling 1 (run c1 (left g)) (run c2 (right g)) out.

(* The exact-coupling exception permits divergence while requiring equal
   output termination masses. It is retained separately from primary
   partial-cost validity; equality of subnormalized masses alone does not
   make deficient output witnesses exact. *)
Definition valid_exact (P : assertion) (c1 c2 : command) (Q : assertion) : Prop :=
  admissible P /\ admissible Q /\
  forall g, normalized g ->
    exists out, exact_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.

(* Primary validity: admissible extended costs, normalized inputs and
   budget-one partial output couplings. Signed costs are permitted with a
   uniform finite lower bound; divergence need not preserve common shifts. *)
Definition valid_partial (P : assertion) (c1 c2 : command) (Q : assertion) : Prop :=
  admissible P /\ admissible Q /\
  forall g, normalized g ->
    exists out, partial_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.

(* The LICS 2025 assertion class is the nonnegative restriction of the
   primary semantics. Source-specific calculus contracts retain this view. *)
Definition valid_partial_nonnegative (P : assertion)
    (c1 c2 : command) (Q : assertion) : Prop :=
  nonnegative P /\ nonnegative Q /\
  valid_partial P c1 c2 Q.

(* The AST specialization of primary validity. Its correspondence with the
   former exact-coupling presentation is an explicit proposition below. *)
Definition valid (P : assertion) (c1 c2 : command) (Q : assertion) : Prop :=
  ast c1 /\ ast c2 /\ valid_partial P c1 c2 Q.
Definition valid_ast := valid.

Definition effect (A : joint_observable) : Prop :=
  forall st, A st \is obslf.
Definition reward_expect (A : joint_observable) (g : joint_state) : R :=
  Re (sum (fun st => \Tr (A st \o g st))).

(* POPL 2020 Def 5.1: all subnormalized inputs, exact output coupling,
   and explicit trace-loss allowance. *)
Definition valid_rqpd (A : joint_observable) (c1 c2 : command)
    (B : joint_observable) : Prop :=
  effect A /\ effect B /\ forall g, state_wf g ->
    exists out, exact_witness c1 c2 g out /\
      reward_expect A g <= reward_expect B out + mass g - mass out.
Definition complement (A : joint_observable) : joint_observable := fun st => \1 - A st.

Record hoare_triple := HoareTriple {
  precondition : assertion;
  left_program : command;
  right_program : command;
  postcondition : assertion
}.
(* A triple has the primary admissible partial-cost meaning.  Other
   paper judgments are named separately and related below. *)
Definition triple_valid (t : hoare_triple) : Prop :=
  valid_partial (precondition t) (left_program t)
    (right_program t) (postcondition t).

Definition unary_valid (P : unary_assertion) (c : command) (Q : unary_assertion) : Prop :=
  admissible P /\ admissible Q /\ ast c /\
  forall d, normalized d -> (unary_expect Q (run c d) <= unary_expect P d)%E.

(* LICS 2025 Def. VII.5 quantifies over subdensities. Its cost predicates
   are nonnegative and may take value +infinity. *)
Definition iqhl_valid (P : unary_assertion) (c : command) (Q : unary_assertion) : Prop :=
  nonnegative P /\ nonnegative Q /\
  forall d, state_wf d -> (unary_expect Q (run c d) <= unary_expect P d)%E.

(* Explicit logical parameters, universally quantified, never program variables. *)
Definition parameterized_valid (Z : Type) (P Q : Z -> assertion) c1 c2 : Prop :=
  forall z, valid (P z) c1 c2 (Q z).
Definition parameterized_partial (Z : Type) (P Q : Z -> assertion) c1 c2 : Prop :=
  forall z, valid_partial (P z) c1 c2 (Q z).

Definition classical_guard (b : bexpr) (d : unary_state) : unary_state :=
  fun s => if eval b s then d s else 0.
Definition joint_guard (b : store -> store -> bool) (g : joint_state) : joint_state :=
  fun st => if b st.1 st.2 then g st else 0.
Definition guards_agree (b1 b2 : bexpr) : store -> store -> bool :=
  fun s t => eval b1 s == eval b2 t.
Definition both_true (b1 b2 : bexpr) : store -> store -> bool :=
  fun s t => eval b1 s && eval b2 t.
Definition both_false (b1 b2 : bexpr) : store -> store -> bool :=
  fun s t => ~~ eval b1 s && ~~ eval b2 t.

(* Raw semantic interfaces still require these mathematical properties. *)

(* Distribution execution applies the same context-indexed denotation;
   there is no native-store zero extension or endpoint restriction. *)

(* These are proposition definitions for the later proof pass. They do not
   assert equivalences or transfer a source calculus's completeness theorem. *)

(* LICS 2026 Proposition 86. Guarded validity may be checked on finite-cost
   inputs, on joint singleton stores, or on pairs of singleton marginals.
   The latter uses an actual infimum over input couplings, not a selected
   tensor-product input. These are semantic characterizations, not axioms. *)
Definition guarded_finite_cost_valid (b : store * store -> bool)
    (P : assertion) c1 c2 (Q : assertion) : Prop :=
  forall g, normalized g ->
    (expect (guard b P) g < +oo)%E ->
    exists out, exact_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.
Definition guarded_singleton_valid (b : store * store -> bool)
    (P : assertion) c1 c2 (Q : assertion) : Prop :=
  forall st (rho : 'End(Hjoint)), b st -> rho \is den1lf ->
    exists out, exact_witness c1 c2 (point_state st rho) out /\
      (expect Q out <= block_expect (P st) rho)%E.
Definition guarded_marginal_singleton_valid (b : store * store -> bool)
    (P : assertion) c1 c2 (Q : assertion) : Prop :=
  forall s t (rho sigma : 'End(Hq)), b (s,t) ->
    rho \is den1lf -> sigma \is den1lf ->
    exists out, exact_coupling
      (run c1 (point_state s rho))
      (run c2 (point_state t sigma)) out /\
      (expect Q out <= transport P
        (point_state s rho) (point_state t sigma))%E.

(* Shared judgment vocabulary, moved from paper_rules.v.  Each paper
   calculus below uses only its designated validity. *)
Definition side_condition := joint_state -> Prop.

Definition marginal_condition := unary_state -> unary_state -> Prop.

Definition true_side : side_condition := fun _ => True.

Definition marginal_side (G : marginal_condition) : side_condition := fun g => G (left g) (right g).

Definition side_implies (G D : side_condition) : Prop := forall g, G g -> D g.

Definition coupling_entails (G D : side_condition) c1 c2 : Prop :=
  forall g out, state_wf g -> G g -> exact_witness c1 c2 g out -> D out.

Definition marginal_entails (G D : marginal_condition) c1 c2 : Prop :=
  forall d e, normalized d -> normalized e -> G d e ->
    D (run c1 d) (run c2 e).

Definition cost_under (G : side_condition) P c1 c2 Q : Prop :=
  nonnegative P /\ nonnegative Q /\
  forall g, normalized g -> G g ->
    exists out, partial_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.

Definition rqpd_under (G : side_condition) A c1 c2 B : Prop :=
  effect A /\ effect B /\ forall g, state_wf g -> G g ->
    exists out, exact_witness c1 c2 g out /\
    reward_expect A g <= reward_expect B out + mass g - mass out.

Definition ghost_cost_under (Z : Type) (G : Z -> side_condition)
    (P Q : Z -> assertion) c1 c2 : Prop := forall z, cost_under (G z) (P z) c1 c2 (Q z).

Definition projective_assertion := qualitative_predicate (store * store)%type Hjoint.

Definition supported (X : projective_assertion) (g : joint_state) : Prop :=
  forall st, X st \o g st \o X st = g st.

Definition projective_valid (X : projective_assertion) c1 c2 (Y : projective_assertion) : Prop :=
  forall g, state_wf g -> supported X g ->
  exists out, exact_witness c1 c2 g out /\ supported Y out.

Definition unary_projective_assertion := store -> 'FP(Hq).

Definition unary_supported (X : unary_projective_assertion) (d : unary_state) : Prop :=
  forall s, X s \o d s \o X s = d s.

Definition unary_projective_valid (X : unary_projective_assertion) c
    (Y : unary_projective_assertion) : Prop :=
  forall d, state_wf d -> unary_supported X d -> unary_supported Y (run c d).

(* The same primary judgment under a predicate on input couplings.  A
   general state predicate cannot in general be encoded by a storewise
   assertion.  This retains the POPL side-condition interface explicitly. *)
Definition partial_under (G : side_condition) P c1 c2 Q : Prop :=
  admissible P /\ admissible Q /\
  forall g, normalized g -> G g ->
    exists out, partial_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.

Definition normalization_closed (G : side_condition) : Prop :=
  forall g, state_wf g -> mass g <> 0 -> G g ->
    G (scale_state ((mass g)^-1) g).

(* Signed, potentially diverging partial transport has a different dual
   from the AST exact case.  Negative marginal potentials price the two
   marginal upper bounds; lambda prices the mass-defect lower bound.
   These are independent mathematical targets, not assumptions or proofs. *)
Definition nonpositive_observable (A : unary_observable) : Prop :=
  forall s, A s ⊑ (0 : 'End(Hq)).
Definition partial_dual_feasible (Q : assertion)
    (A B : unary_observable) (lambda : R) : Prop :=
  partial_transport_feasible Q A B lambda.
Definition partial_dual_value (d e : unary_state)
    (A B : unary_observable) (lambda : R) : \bar R :=
  partial_transport_dual_value d e A B lambda.
Definition partial_dual_pre (c1 c2 : command)
    (A B : unary_observable) (lambda : R) : assertion :=
  shift (-lambda) (split_wp c1 c2
    (fun s => A s + lambda%:C *: (\1 : 'End(Hq)))
    (fun s => B s + lambda%:C *: (\1 : 'End(Hq)))).

(* Generic primary validity on actual semType kernels. No arbitrary framed
   Hilbert space is claimed to be representable by the fixed program Hq. *)
Definition kernel_partial_under {I J : countType} {H K : chsType}
    (G : ((I * J)%type -> 'End(tensor_space H K)) -> Prop)
    (P : assertion.assertion (I * J)%type (tensor_space H K))
    (E : semType I I H H) (F : semType J J K K)
    (Q : assertion.assertion (I * J)%type (tensor_space H K)) : Prop :=
  admissible P /\ admissible Q /\
  forall g, normalized g -> G g -> exists out,
    partial_coupling 1
      (run_kernel (fun s t => E s t) (@marginal_left I J H K g))
      (run_kernel (fun s t => F s t) (@marginal_right I J H K g)) out /\
    (assertion.expect Q out <= assertion.expect P g)%E.
(* Tensoring each block with the identity channel preserves the kernel's
   normalization bound, including on entangled input. *)

Definition kernel_ast {I : countType} {H : chsType}
    (E : semType I I H H) : Prop :=
  forall d, state_wf d -> mass (run_kernel (fun s t => E s t) d) = mass d.
Definition kernel_normalization_closed {I J : countType} {H K : chsType}
    (G : ((I * J)%type -> 'End(tensor_space H K)) -> Prop) : Prop :=
  forall g, state_wf g -> mass g <> 0 -> G g ->
    G (scale_state ((mass g)^-1) g).
Definition kernel_complement {I : countType} {H : chsType}
    (A : I -> 'End(H)) : assertion.assertion I H :=
  assertion.embed (fun i => \1 - A i).
Definition unit_kernel {H : chsType} (E : 'QO(H)) : semType unit unit H H :=
  sunit (fun _ : unit => E) (fun x : unit => x).
Definition unit_side {H K : chsType} (G : 'End(tensor_space H K) -> Prop)
    (g : (unit * unit)%type -> 'End(tensor_space H K)) : Prop := G (g (tt,tt)).

(* Shared instrument execution, command realization and frame data.
   These semantic contracts serve every paper presentation and the general
   logic, so they live beside the common relational judgments. *)
Definition apply_kernel {I J : choiceType} {H K : chsType}
    (k : semType I J H K) (d : I -> 'End(H)) : J -> 'End(K) :=
  run_kernel (fun s t => k s t) d.

Definition lift_left (K : semantics.kernel) (g : joint_state) : joint_state :=
  fun uv => sum (fun s => tensor_map (K s uv.1) (\:1 : 'SO(Hq)) (g (s,uv.2))).

Definition lift_right (K : semantics.kernel) (g : joint_state) : joint_state :=
  fun uv => sum (fun t => tensor_map (\:1 : 'SO(Hq)) (K t uv.2) (g (uv.1,t))).

Definition kernel_pullback_left (K : semantics.kernel) (A : joint_observable)
    : joint_observable :=
  fun st => sum (fun u => tensor_map (dualso (K st.1 u)) (\:1 : 'SO(Hq)) (A (u,st.2))).

Definition kernel_pullback_right (K : semantics.kernel) (A : joint_observable)
    : joint_observable :=
  fun st => sum (fun v => tensor_map (\:1 : 'SO(Hq)) (dualso (K st.2 v)) (A (st.1,v))).

Definition sum_unary {O : finType} (d : O -> unary_state) : unary_state :=
  fun s => \sum_o d o s.

Definition complete_instrument {O : finType} (M : O -> semantics.kernel) : Prop :=
  forall d, state_wf d ->
  mass (sum_unary (fun o => apply_kernel (M o) d)) = mass d.

Definition case_realizes {O : finType} (c : command)
    (M : O -> semantics.kernel) (body : O -> command) : Prop :=
  forall d, state_wf d ->
  run c d = sum_unary (fun o => run (body o) (apply_kernel (M o) d)).

Definition measurement_agreement {O : finType}
    (M N : O -> semantics.kernel) : marginal_condition :=
  fun d e => forall o, mass (apply_kernel (M o) d) =
                          mass (apply_kernel (N o) e).

Fixpoint live_state (K : semantics.kernel) (c : command)
    (n : nat) (d : unary_state) : unary_state :=
  match n with
  | 0%N => d
  | n'.+1 => run c (apply_kernel K (live_state K c n' d))
  end.

Definition loop_output (M : bool -> semantics.kernel) (c : command)
    (d : unary_state) : unary_state :=
  fun s => sum (fun n => apply_kernel (M false) (live_state (M true) c n d) s).

Definition loop_realizes (loop : command) (M : bool -> semantics.kernel)
    (body : command) : Prop :=
  forall d, state_wf d -> run loop d = loop_output M body d.

Definition loop_measurement_agreement (M N : bool -> semantics.kernel)
    (c1 c2 : command) : marginal_condition := fun d e => forall n,
  mass (apply_kernel (M false) (live_state (M true) c1 n d)) =
  mass (apply_kernel (N false) (live_state (N true) c2 n e)).

Definition matrix_exact {H K : chsType} (a : 'End(H)) (b : 'End(K))
    (x : 'End(tensor_space H K)) : Prop :=
  x \is denlf /\
  @ptracef2 H H K (H ⊗d K) (H ⊗d K) x = a /\
  @ptracef1 H K K (H ⊗d K) (H ⊗d K) x = b.

Section SeparableFrame.
Context {H K V W : chsType}.
Local Notation Active := (tensor_space H K).
Local Notation Frame := (tensor_space V W).
Local Notation Grouped := (tensor_space Active Frame).
Local Notation Full := (tensor_space
  (tensor_space H V) (tensor_space K W)).

Definition frame_identification (U : 'FGI(Grouped,Full)) : Prop :=
  forall (a : 'End(H)) (b : 'End(K)) (f : 'End(V)) (g : 'End(W)),
  U \o tensor_op (tensor_op a b) (tensor_op f g) \o U^A =
    tensor_op (tensor_op a f) (tensor_op b g).

Definition framed_operator (U : 'FGI(Grouped,Full)) (A : 'End(Active)) (F : 'End(Frame))
    : 'End(Full) := U \o tensor_op A F \o U^A.

Definition frame_separable (U : 'FGI(Grouped,Full)) (G : 'End(Active) -> Prop) (x : 'End(Full)) : Prop :=
  exists (O : finType) (a : O -> 'End(Active)) (b : O -> 'End(Frame)),
    (forall o, a o \is denlf /\ b o \is denlf /\ G (a o)) /\
    x = \sum_o framed_operator U (a o) (b o).

Definition cq_frame_decomposition (U : 'FGI(Grouped,Full))
    (G : ((store * store)%type -> 'End(Active)) -> Prop)
    (g : (store * store)%type -> 'End(Full)) : Prop :=
  exists (O : countType) (a : O -> (store * store)%type -> 'End(Active))
    (b : O -> 'End(Frame)),
    (forall o, state_wf (a o) /\ b o \is denlf /\ G (a o)) /\
    summable (fun o => mass (a o) * Re (\Tr (b o))) /\
    sum (fun o => mass (a o) * Re (\Tr (b o))) <= 1 /\
    forall st, g st = sum (fun o => framed_operator U (a o st) (b o)).

End SeparableFrame.

Lemma finite_summable (O : finType) (I : choiceType) (V : completeNormedModType C)
  (f : O -> I -> V) :
  (forall o, summable (f o)) -> summable (fun i => \sum_o f o i).
Proof.
move => sf.
have e : (fun i => \sum_o f o i) = (\sum_o Summable.build (sf o) : {summable I -> V}).
  by apply/funext => i;
  rewrite summable_sumE.
rewrite e;
  exact: summablefP.
Qed.
Lemma raw_sum_finite (O : finType) (I : choiceType) (V : completeNormedModType C)
  (f : O -> I -> V) :
  (forall o, summable (f o)) -> sum (fun i => \sum_o f o i) = \sum_o sum (f o).
Proof.
move => sf.
have e : (fun i => \sum_o f o i) = (\sum_o Summable.build (sf o) : {summable I -> V}).
  by apply/funext => i;
  rewrite summable_sumE.
by rewrite e summable_sum_sum.
Qed.
Lemma finite_positive (O : finType) (I : Type) (H : chsType)
  (f : O -> I -> 'End(H)) :
  (forall o i, f o i \is psdlf) -> forall i, (\sum_o f o i) \is psdlf.
Proof.
move => pf i;
  rewrite psdlfE;
  apply: sumv_ge0 => o _.
by rewrite - psdlfE;
  exact: pf.
Qed.
Lemma raw_mass_finite (O : finType) (I : countType) (H : chsType)
  (f : O -> I -> 'End(H)) :
  (forall o, summable (f o)) -> raw_mass (fun i => \sum_o f o i) = \sum_o raw_mass (f o).
Proof.
move => sf;
  rewrite /raw_mass (raw_trace_sum (finite_summable sf)) (raw_sum_finite sf).
by rewrite linear_sum/= raddf_sum;
  apply: eq_bigr => o _;
  rewrite (raw_trace_sum (sf o)).
Qed.
Lemma finite_state_wf (O : finType) (I : countType) (H : chsType)
  (f : O -> I -> 'End(H)) :
  (forall o, state_wf (f o)) -> \sum_o raw_mass (f o) <= 1 -> state_wf (fun i => \sum_o f o i).
Proof.
move => wf mb;
  split;
  first exact: finite_positive (fun o => (wf o).1).
split;
  first exact: finite_summable (fun o => (wf o).2.1).
by rewrite raw_mass_finite//;
  move => o;
  exact: (wf o).2.1.
Qed.
Lemma marginals_finite (O : finType) (I J : countType) (H K : chsType)
  (g : O -> I * J -> 'End(tensor_space H K)) :
  (forall o, summable (g o)) ->
  marginal_left (fun st => \sum_o g o st) = (fun s => \sum_o marginal_left (g o) s) /\
  marginal_right (fun st => \sum_o g o st) = (fun s => \sum_o marginal_right (g o) s).
Proof.
move => sg;
  split;
  apply/funext => s.
- change (left_summable (Summable.build (finite_summable sg)) s = \sum_o left_summable (Summable.build (sg o)) s).
  have e : Summable.build (finite_summable sg) = \sum_o Summable.build (sg o).
    by apply/summableP => st;
    rewrite summable_sumE.
  by rewrite e linear_sum/= summable_sumE.
- change (right_summable (Summable.build (finite_summable sg)) s = \sum_o right_summable (Summable.build (sg o)) s).
  have e : Summable.build (finite_summable sg) = \sum_o Summable.build (sg o).
    by apply/summableP => st;
    rewrite summable_sumE.
  by rewrite e linear_sum/= summable_sumE.
Qed.
Lemma finite_exact_coupling (O : finType) (I J : countType) (H K : chsType)
  (d : O -> I -> 'End(H)) (e : O -> J -> 'End(K))
  (g : O -> I * J -> 'End(tensor_space H K)) :
  (forall o, exact_coupling (d o) (e o) (g o)) ->
  state_wf (fun i => \sum_o d o i) -> state_wf (fun j => \sum_o e o j) ->
  exact_coupling (fun i => \sum_o d o i) (fun j => \sum_o e o j) (fun st => \sum_o g o st).
Proof.
move => ec wd we.
have wg o := (ec o).2.2.1.
have em : \sum_o raw_mass (g o) = raw_mass (fun i => \sum_o d o i).
  rewrite (raw_mass_finite (fun o => (ec o).1.2.1)).
  apply: eq_bigr => o _.
  have h := (@marginals_mass_statement I J H K (g o) (wg o)).1.
  by rewrite (ec o).2.2.2.1 in h;
  symmetry.
have wf : state_wf (fun st => \sum_o g o st).
  apply: (@finite_state_wf O [the countType of (I * J)%type] (tensor_space H K) g).
- exact: wg.
- by rewrite em;
    exact: wd.2.2.
  have [ml mr] := @marginals_finite O I J H K g (fun o => (wg o).2.1).
  split;
    first exact: wd.
  split;
    first exact: we.
  split;
    first exact: wf.
  split.
- rewrite ml;
    apply/funext => i;
    apply: eq_bigr => o _;
    by rewrite (ec o).2.2.2.1.
- rewrite mr;
    apply/funext => j;
    apply: eq_bigr => o _;
    by rewrite (ec o).2.2.2.2.
Qed.

Section Model.
Let store := (Countable.clone cmem _).
Lemma run_finite (O : finType) c (d : O -> store -> 'End(Hq)) :
  (forall o, state_wf (d o)) ->
  run c (fun s => \sum_o d o s) = (fun s => \sum_o run c (d o) s).
Proof.
move => wd;
  apply/funext => j;
  rewrite /run /run_kernel.
under eq_sum do rewrite linear_sum/=.
apply: raw_sum_finite => o.
exact: (@columns_summable _ _ Hq (@denote c) (state_of_wf (wd o)) j).
Qed.
Lemma apply_kernel_wf (K : kernel) d :
  state_wf d -> state_wf (apply_kernel K d).
Proof.
move => wd;
  change (state_wf (apply K (state_of_wf wd))).
exact: vdistr_state_wf.
Qed.
Lemma supported_finite (O : finType) (X : @projective_assertion)
  (g : O -> @joint_state) :
  (forall o, supported X (g o)) ->
  supported X (fun st => \sum_o g o st).
Proof.
move => sp st;
  rewrite linear_sum/= linear_suml/=.
apply: eq_bigr => o _;
  exact: sp.
Qed.
End Model.

(* KernelWeakestPreconditions *)

Section BoundedWP.
Context {I J : choiceType} {H : chsType}.
Variable (k : semType I J H H) (A : J -> 'End(H)) (M : R).
Hypothesis Mpos : 0 < M.
Hypothesis bounds : forall j, ( - (M%:C : C)) *: (\1 : 'End(H)) ⊑ A j /\
  A j ⊑ (M%:C : C) *: (\1 : 'End(H)).
Definition normalized_effect j : 'FO(H) :=
  ObsLf_Build (normalize_observable Mpos (bounds j).1 (bounds j).2).
Lemma normalized_effect_reconstruct j :
  A j = (2 * M)%:C *: (normalized_effect j : 'End(H)) - M%:C *: \1.
Proof.
have cpos : (0 : C) < (2 * M)%:C by rewrite ltcR mulr_gt0.
have cnz := lt0r_neq0 cpos.
by rewrite /normalized_effect /= scalerA (mulfV cnz) scale1r addrK.
Qed.
Lemma bounded_wp_row_summable i : summable (fun j => (k i j)^*o (A j)).
Proof.
have hE := term_summable k normalized_effect i.
have hT := term_summable k semantic_top i.
have eqf : (fun j => (k i j)^*o (A j)) =
  (fun j => (2 * M)%:C *: (k i j)^*o (normalized_effect j) -
    M%:C *: (k i j)^*o (\1 : 'End(H))).
  apply/funext => j;
  rewrite {1}(normalized_effect_reconstruct j) linearB/= !linearZ/=.
  by rewrite !scalerA mulrC.
rewrite eqf;
  apply: summable_funD;
  first exact: summable_funZ _ hE.
exact: summable_funN (summable_funZ _ hT).
Qed.
Lemma bounded_wp_row i :
  sum (fun j => (k i j)^*o (A j)) =
  (2 * M)%:C *: (semantics.wp k normalized_effect i : 'End(H)) -
  M%:C *: (semantics.wp k semantic_top i : 'End(H)).
Proof.
have hE := term_summable k normalized_effect i.
have hT := term_summable k semantic_top i.
have eqf : (fun j => (k i j)^*o (A j)) =
  (fun j => (2 * M)%:C *: (k i j)^*o (normalized_effect j) -
    M%:C *: (k i j)^*o (\1 : 'End(H))).
  apply/funext => j;
  rewrite {1}(normalized_effect_reconstruct j) linearB/= !linearZ/=.
  by rewrite !scalerA mulrC.
rewrite eqf.
change (sum ((2 * M)%:C *: Summable.build hE - M%:C *: Summable.build hT) =
  (2 * M)%:C *: sum (Summable.build hE) - M%:C *: sum (Summable.build hT)).
by rewrite summable_sumB !summable_sumZ.
Qed.
Lemma bounded_wp_hermitian i : sum (fun j => (k i j)^*o (A j)) \is hermlf.
Proof.
rewrite bounded_wp_row;
  apply/hermlfP.
rewrite adjfB !adjfZ !hermf_adjE.
have mr : M%:C \is Num.real by apply/complex_realP;
  exists M.
have cr : (2 * M)%:C \is Num.real by apply/complex_realP;
  exists (2 * M).
by rewrite (conj_Creal mr) (conj_Creal cr).
Qed.
Lemma bounded_wp_limits i :
  ( - (2 * M)%:C : C) *: (\1 : 'End(H)) ⊑ sum (fun j => (k i j)^*o (A j)) /\
  sum (fun j => (k i j)^*o (A j)) ⊑ (2 * M)%:C *: (\1 : 'End(H)).
Proof.
rewrite bounded_wp_row.
have mge0 : (0 : C) <= M%:C by rewrite lecR;
  exact: ltW Mpos.
have cge0 : (0 : C) <= (2 * M)%:C by rewrite lecR mulr_ge0 ?(ltW Mpos).
have epos : 0%:VF ⊑ (2 * M)%:C *: (semantics.wp k normalized_effect i : 'End(H)).
  apply: scalev_ge0;
  [exact: cge0 | exact: obsf_ge0].
have fpos : 0%:VF ⊑ M%:C *: (semantics.wp k semantic_top i : 'End(H)).
  apply: scalev_ge0;
  [exact: mge0 | exact: obsf_ge0].
have eupper := lev_wpscale2l cge0 (obsf_le1 (semantics.wp k normalized_effect i)).
have fupper := lev_wpscale2l mge0 (obsf_le1 (semantics.wp k semantic_top i)).
split.
- apply: (le_trans (y := - (M%:C : C) *: (\1 : 'End(H)))).
  + rewrite !scaleNr levN2.
    apply: scalar_id_mono;
      by rewrite mulrC mulr_natr mulr2n lerDl;
      exact: ltW Mpos.
  + have hh := levB epos fupper.
    by move: hh;
      rewrite sub0r scaleNr.
- have hh := levB eupper fpos.
  by move: hh;
    rewrite subr0.
Qed.
End BoundedWP.

Lemma wp_bounded_statement :
  forall c A,
  unary_bounded A -> unary_bounded (wp c A).
Proof.
move => c A [wf [M [M0 b]]].
pose N := M + 1.
have Npos : 0 < N.
  rewrite /N;
  apply: (lt_le_trans (y := 1));
  first exact: ltr01.
  by rewrite - [leLHS]add0r lerD2r.
have MN : M <= N by rewrite /N lerDl.
have bb : forall j, ( - (N%:C : C)) *: (\1 : 'End(Hq)) ⊑ A j /\
    A j ⊑ (N%:C : C) *: (\1 : 'End(Hq)).
  move => j;
  have bj := b j.
  change (( - (M%:C : C)) *: (\1 : 'End(Hq)) ⊑ A j /\
    A j ⊑ (M%:C : C) *: (\1 : 'End(Hq))) in bj.
  split.
- apply: (le_trans _ bj.1);
    rewrite !scaleNr levN2;
    exact: scalar_id_mono MN.
- apply: (le_trans bj.2);
    exact: scalar_id_mono MN.
  split.
- move => i;
    split;
    last by [].
  exact: (@bounded_wp_hermitian ((Countable.clone cmem _)) ((Countable.clone cmem _))
    Hq (@denote c) A N Npos bb i).
- exists (2 * N);
    split;
    first by rewrite mulr_ge0 ?(ltW Npos).
  move => i;
    exact: (@bounded_wp_limits ((Countable.clone cmem _)) ((Countable.clone cmem _))
    Hq (@denote c) A N Npos bb i).
Qed.

(* SemanticBase *)

Lemma run_preserves_state_statement :
  forall c d,
  state_wf d -> state_wf (run c d).
Proof.
move => c d wf.
pose kd := @apply _ _ Hq (denote c) (state_of_wf wf).
change (state_wf kd).
exact: vdistr_state_wf.
Qed.

Lemma run_existing_semantics_statement :
  forall c d s,
  state_wf d ->
  run c d s = sum (fun t => denote c t s (d t)).
Proof.
by move => c d s wf.
Qed.

(* NativeComposition *)

Lemma model_sequence c d :
  denote (Sequence c d) = slet (denote c) (denote d).
Proof.
by [].
Qed.
Lemma run_sequence c d (g : unary_state) :
  state_wf g ->
  run (Sequence c d) g = run d (run c g).
Proof.
move => wg.
change ((apply (denote (Sequence c d)) (state_of_wf wg) :
  cmem -> 'End(Hq)) =
  run d (run c g)).
by rewrite model_sequence apply_sequence.
Qed.
Lemma ast_sequence c d : ast c -> ast d ->
  ast (Sequence c d).
Proof.
move => ac ad g wg;
  rewrite (@run_sequence c d g wg) (ad _ (run_preserves_state_statement c wg)).
exact: ac g wg.
Qed.

(* NativeKernelBase *)

Lemma psum_injective_image (I J : choiceType) (V : zmodType)
  (h : I -> J) (hinj : injective h) (f : J -> V) (A : {fset I}) :
  psum (fun i => f (h i)) A = psum f (h @` A)%fset.
Proof.
symmetry;
  rewrite !psum_seq_fsetE big_imfset //.
by move => i j _ _;
  exact: hinj.
Qed.

Lemma summable_injective_restrict (I J : choiceType)
  (V : completeNormedModType C) (h : I -> J) (hinj : injective h)
  (f : J -> V) : summable f -> summable (fun i => f (h i)).
Proof.
move => /summableW [M HM].
apply: psum_ubounded_summable;
  exists M => A.
change (psum (fun i => `|f (h i)|) A <= M).
by rewrite (@psum_injective_image I J C h hinj (fun j => `|f j|) A);
  exact: HM.
Qed.

Section RestrictKernel.
Context {I J : choiceType} {U V : chsType}.
Variable (h : I -> J) (hinj : injective h).
Variable (f : {vdistr J -> 'SO(U, V)}).
Lemma restricted_sum_le : sum (fun i => f (h i)) ⊑ sum f.
Proof.
apply: lim_lev_near.
- apply: norm_bounded_cvg;
    exact: (summable_injective_restrict hinj (vdistr_summable f)).
- apply: nearW => A.
  by rewrite (psum_injective_image hinj);
    exact: psum_vdistr_lev_sum.
Qed.
Lemma restricted_sum_positive : (0 : 'SO(U, V)) ⊑ sum (fun i => f (h i)).
Proof.
apply: lim_gev_near.
- apply: norm_bounded_cvg;
    exact: (summable_injective_restrict hinj (vdistr_summable f)).
- apply: nearW => A;
    apply: sumv_ge0 => i _;
    exact: vdistr_ge0.
Qed.
Definition restrict_summable := Summable.build (summable_injective_restrict hinj (vdistr_summable f)).
Lemma restricted_sum_bound : `|sum restrict_summable| <= 1.
Proof.
apply: (le_trans _ (vdistr_sum_le1 (s := f))).
apply: itnorm_ge0_le;
  first exact: restricted_sum_positive.
exact: restricted_sum_le.
Qed.
Definition restrict_vdistr : {vdistr I -> 'SO(U, V)} :=
  VDistr.build (f := restrict_summable) (fun i => vdistr_ge0 (s := f) (h i)) restricted_sum_bound.
Lemma restrict_vdistrE i : restrict_vdistr i = f (h i).
Proof.
by [].
Qed.
End RestrictKernel.

Definition restrict_kernel {I J K L : choiceType} {U V : chsType}
  (encode_in : I -> J) (encode_out : K -> L) (inj_out : injective encode_out)
  (k : semType J L U V) : semType I K U V :=
  SemType (fun i => restrict_vdistr inj_out (k (encode_in i))).
Lemma restrict_kernelE {I J K L : choiceType} {U V : chsType}
  (encode_in : I -> J) (encode_out : K -> L) (inj_out : injective encode_out)
  (k : semType J L U V) i j :
  restrict_kernel encode_in inj_out k i j = k (encode_in i) (encode_out j).
Proof.
by [].
Qed.

(* NativeProductKernel *)

Section TensorOrder.
Context {H K : chsType}.
Let HK := @default_tchsType H K.
Lemma tenso_positive (E : 'SO(H)) (F : 'SO(K)) :
  (0 : 'SO(H)) ⊑ E -> (0 : 'SO(K)) ⊑ F ->
  (0 : 'SO(HK)) ⊑ tenso HK HK E F.
Proof.
by rewrite !geso0_cpE;
  exact: cpmap_tens.
Qed.
Lemma tenso_mono (E E' : 'SO(H)) (F F' : 'SO(K)) :
  (0 : 'SO(H)) ⊑ E -> (0 : 'SO(K)) ⊑ F -> E ⊑ E' -> F ⊑ F' ->
  tenso HK HK E F ⊑ tenso HK HK E' F'.
Proof.
move => e0 f0 ee ff.
apply: (le_trans (y := tenso HK HK E' F)).
- rewrite lesoE - (@tensoBl H H K K HK HK F E' E).
  have ec : E' - E \is cpmap by move: ee;
    rewrite lesoE.
  have fc : F \is cpmap := geso0_cp f0.
  exact: (@cpmap_tens H H K K HK HK (E' - E) F ec fc).
- rewrite lesoE - (@tensoBr H H K K HK HK E' F' F).
  have ep : (0 : 'SO(H)) ⊑ E' := le_trans e0 ee.
  have ec : E' \is cpmap := geso0_cp ep.
  have fc : F' - F \is cpmap by move: ff;
    rewrite lesoE.
  exact: (@cpmap_tens H H K K HK HK E' (F' - F) ec fc).
Qed.
End TensorOrder.

Section PositiveSummability.
Context {I : choiceType} {H : chsType}.
Lemma positive_so_summable (f : I -> 'SO(H)) (T : 'SO(H)) :
  (forall i, (0 : 'SO(H)) ⊑ f i) -> (forall S, psum f S ⊑ T) -> summable f.
Proof.
move => pos bound.
move: (normv_lbounded (@choinorm H H)) => [c c0 cc].
apply: psum_ubounded_summable;
  exists (choinorm T / c) => S.
rewrite ler_pdivlMr// /psum mulr_suml.
apply: (le_trans (y := \sum_(i : S) choinorm (f (val i)))).
- apply: ler_sum => i _;
    rewrite mulrC;
    exact: cc.
- rewrite - choinorm_ge0_sum;
    first by move => i;
    exact: pos.
  apply: choinorm_ge0_le;
    last exact: bound.
  by apply: sumv_ge0 => i _;
    exact: pos.
Qed.
End PositiveSummability.

Section ProductRow.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Variable (E : {vdistr I -> 'SO(H)}) (F : {vdistr J -> 'SO(K)}).
Definition product_row (ij : I * J) : 'SO(HK) := tenso HK HK (E ij.1) (F ij.2).
Lemma product_row_positive ij : (0 : 'SO(HK)) ⊑ product_row ij.
Proof.
rewrite /product_row;
  exact: (@tenso_positive H K (E ij.1) (F ij.2) (vdistr_ge0 (s := E) ij.1) (vdistr_ge0 (s := F) ij.2)).
Qed.
Lemma product_row_rectangle S T :
  psum product_row [fset ((i, j) : I * J) | i in S, j in T]%fset =
  tenso HK HK (psum E S) (psum F T).
Proof.
rewrite psum_rect /psum tenso_suml;
  apply: eq_bigr => i _.
by rewrite tenso_sumr.
Qed.
Lemma product_row_bound A : psum product_row A ⊑ tenso HK HK (sum E) (sum F).
Proof.
pose S := (fst @` A)%fset;
  pose T := (snd @` A)%fset.
pose R := [fset ((i, j) : I * J) | i in S, j in T]%fset.
have ar : (A `<=` R)%fset.
  apply/fsubsetP => [[i j] ij];
  rewrite !inE;
  apply/andP;
  split;
  apply/imfsetP;
  by exists (i, j).
have step : psum product_row A ⊑ psum product_row R.
  rewrite - (fsetUD_sub ar) psumU ?fdisjointXD// levDl.
  by apply: sumv_ge0 => i _;
  exact: product_row_positive.
apply: (le_trans step);
  rewrite /R product_row_rectangle.
exact: (@tenso_mono H K (psum E S) (sum E) (psum F T) (sum F)
  (psum_vdistr_ge0 E S) (psum_vdistr_ge0 F T)
  (psum_vdistr_lev_sum E S) (psum_vdistr_lev_sum F T)).
Qed.
Lemma product_row_summable : summable product_row.
Proof.
exact: (@positive_so_summable _ _ product_row _ product_row_positive product_row_bound).
Qed.
Lemma product_row_sum : sum product_row = tenso HK HK (sum E) (sum F).
Proof.
rewrite (sum_curry product_row_summable).
transitivity (sum (fun i => tenso HK HK (E i) (sum F))).
- apply: eq_sum => i;
    symmetry.
  apply: (cvg_linearP_sum (f := tenso HK HK (E i))).
  + exact: linear_tenso.
  + exact: summable_cvg.
- symmetry;
    apply: (cvg_linearP_sum (f := (tenso HK HK)^~ (sum F))).
  + exact: linear_tensor.
  + exact: summable_cvg.
Qed.
Definition product_summable := Summable.build product_row_summable.
Lemma product_sum_bound : `|sum product_summable| <= 1.
Proof.
rewrite /product_summable /= product_row_sum.
have ec := @sum_dso_cptn I H H E.
have fc := @sum_dso_cptn J K K F.
have cp := @cptn_tens H H K K HK HK (sum E) (sum F) ec fc.
exact: (@itnorm_qoP HK HK (tenso HK HK (sum E) (sum F)) cp).
Qed.
Definition product_vdistr : {vdistr I * J -> 'SO(HK)} :=
  VDistr.build (f := product_summable) product_row_positive product_sum_bound.
Lemma product_vdistrE ij : product_vdistr ij = tenso HK HK (E ij.1) (F ij.2).
Proof.
by [].
Qed.
End ProductRow.

Definition product_kernel {I J L M : countType} {H K : chsType}
  (k : semType I J H H) (l : semType L M K K) :
  semType (I * L)%type (J * M)%type (@default_tchsType H K) (@default_tchsType H K) :=
  SemType (fun il => product_vdistr (k il.1) (l il.2)).
Lemma product_kernelE {I J L M : countType} {H K : chsType}
  (k : semType I J H H) (l : semType L M K K) il jm :
  product_kernel k l il jm = tenso _ _ (k il.1 jm.1) (l il.2 jm.2).
Proof.
by [].
Qed.

(* NativeProductMarginals *)

Lemma ptrace2_tenso_tp
  (U V W T : chsType) (UW : U ⊗ W) (VT : V ⊗ T)
  (E : 'SO(U, V)) (F : 'SO(W, T)) :
  F \is tpmap -> forall X : 'End(UW),
  @ptracef2 V V T VT VT (tenso UW VT E F X) =
  E (@ptracef2 U U W UW UW X).
Proof.
move => /tpmapP PF X.
rewrite (onb_lfun2id (tenv_onbasis UW eb eb) X).
rewrite pair_big/= !linear_sum;
  apply eq_bigr => [[[i1 i2] [j1 j2]]] _ /=.
rewrite !linearZ/=;
  f_equal.
by rewrite /tenv_fun/= - tenf_out tenso_apply !ptracef2_tens PF linearZ.
Qed.

Lemma ptrace1_tenso_tp
  (U V W T : chsType) (UW : U ⊗ W) (VT : V ⊗ T)
  (E : 'SO(U, V)) (F : 'SO(W, T)) :
  E \is tpmap -> forall X : 'End(UW),
  @ptracef1 V T T VT VT (tenso UW VT E F X) =
  F (@ptracef1 U W W UW UW X).
Proof.
move => /tpmapP PE X.
rewrite (onb_lfun2id (tenv_onbasis UW eb eb) X).
rewrite pair_big/= !linear_sum;
  apply eq_bigr => [[[i1 i2] [j1 j2]]] _ /=.
rewrite !linearZ/=;
  f_equal.
by rewrite /tenv_fun/= - tenf_out tenso_apply !ptracef1_tens PE linearZ.
Qed.

(* NativeRunLinearity *)

Lemma raw_sum_add (I : choiceType) (V : completeNormedModType C) (f g : I -> V) :
  summable f -> summable g -> sum (fun i => f i + g i) = sum f + sum g.
Proof.
move => sf sg;
  change (sum (Summable.build sf + Summable.build sg) =
  sum (Summable.build sf) + sum (Summable.build sg));
  exact: summable_sumD.
Qed.

Lemma marginals_add (I J : countType) (H K : chsType)
  (g h : I * J -> 'End(tensor_space H K)) :
  summable g -> summable h ->
  marginal_left (fun st => g st + h st) = (fun s => marginal_left g s + marginal_left h s) /\
  marginal_right (fun st => g st + h st) = (fun s => marginal_right g s + marginal_right h s).
Proof.
move => sg sh;
  split;
  apply/funext => s.
- change ((left_summable (Summable.build sg + Summable.build sh)) s =
    left_summable (Summable.build sg) s + left_summable (Summable.build sh) s).
  by rewrite linearD.
- change ((right_summable (Summable.build sg + Summable.build sh)) s =
    right_summable (Summable.build sg) s + right_summable (Summable.build sh) s).
  by rewrite linearD.
Qed.

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.
Let Hj := Hjoint.

Lemma run_add c (d e : store -> 'End(Hq)) :
  state_wf d -> state_wf e ->
  @run c (fun s => d s + e s) =
  (fun s => run c d s + run c e s).
Proof.
move => wd we;
  apply/funext => j;
  rewrite /run /run_kernel.
under eq_sum do rewrite linearD/=.
apply: raw_sum_add.
- exact: (@columns_summable _ _ Hq (@denote c) (state_of_wf wd) j).
- exact: (@columns_summable _ _ Hq (@denote c) (state_of_wf we) j).
Qed.

End Model.

(* NativeSwapState *)

Lemma pair_swap_inj (I J : Type) : injective (fun ij : I * J => (ij.2, ij.1)).
Proof.
by move => [i j][k l]/=[] -> -> .
Qed.
Lemma summable_swap (I J : choiceType)(V : completeNormedModType C)(f : I * J -> V) :
  summable f -> summable (fun ji : J * I => f (ji.2, ji.1)).
Proof.
move => sf;
  exact: (@summable_injective_restrict [the choiceType of(J * I)%type] [the choiceType of(I * J)%type] V (fun ji => (ji.2, ji.1)) (@pair_swap_inj J I) f sf).
Qed.
Lemma sum_swap (I J : choiceType)(V : completeNormedModType C)(f : I * J -> V) :
  summable f -> sum (fun ji : J * I => f (ji.2, ji.1)) = sum f.
Proof.
move => sf;
  rewrite (sum_curry (summable_swap sf))(sum_curry_swap sf).
by apply: eq_sum => j;
  apply: eq_sum => i.
Qed.

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Definition swap_state (g : @joint_state) : @joint_state :=
  fun st => @swapf H H HK HK \o g (st.2, st.1) \o @swapf H H HK HK.
Lemma swap_stateK g : swap_state (swap_state g) = g.
Proof.
apply/funext => [[s t]];
  by rewrite/swap_state/= !comp_lfunA swapfKl swapfKr.
Qed.
Lemma swap_positive g : (forall st, g st \is psdlf) -> forall st, swap_state g st \is psdlf.
Proof.
move => pg st;
  rewrite/swap_state psdlfE.
have h := @gef0_formfV HK HK (g (st.2, st.1))(@swapf H H HK HK)(psdlf_ge0 (pg (st.2, st.1))).
by rewrite swapf_adj in h.
Qed.
Lemma swap_summable g : summable g -> summable (swap_state g).
Proof.
move => sg;
  have[sb hb0 hb] := summable_bounded (Summable.build(summable_swap sg)).
apply/summableW;
  exists sb => F.
change (psum (fun st => `|swap_state g st|)F <= sb).
have ne st : `|swap_state g st| = `|g (st.2, st.1)|.
  change (\Tr|@swapf H H HK HK \o g (st.2, st.1) \o @swapf H H HK HK| = \Tr|g (st.2, st.1)|).
  exact: trfnorm_swap.
rewrite /psum;
  under eq_bigr do rewrite ne.
exact: hb.
Qed.
Lemma swap_mass g : summable g -> raw_mass (swap_state g) = raw_mass g.
Proof.
move => sg;
  rewrite/raw_mass;
  congr Re.
have te st : \Tr(swap_state g st) = \Tr(g (st.2, st.1)).
  rewrite/swap_state (lftraceC (@swapf H H HK HK \o g (st.2, st.1))(@swapf H H HK HK)).
  by rewrite comp_lfunA swapfK comp_lfun1l.
rewrite (eq_sum te);
  exact: sum_swap (trace_summable sg).
Qed.
Lemma swap_wf g : state_wf g -> state_wf (swap_state g).
Proof.
move => wg;
  split;
  first exact: swap_positive wg.1.
split;
  first exact: swap_summable wg.2.1.
by rewrite (swap_mass wg.2.1);
  exact: wg.2.2.
Qed.
Lemma swap_normalized g : normalized g -> normalized (swap_state g).
Proof.
move => [wg mg];
  split;
  first exact: swap_wf wg.
by rewrite (swap_mass wg.2.1).
Qed.
Lemma swap_left g : left (swap_state g) = right g.
Proof.
apply/funext => s;
  apply: eq_sum => t.
change (@ptracef2 H H H HK HK (@swapf H H HK HK \o g (t, s) \o @swapf H H HK HK) = @ptracef1 H H H HK HK (g (t, s))).
exact: esym (@ptracef1E2 H H H HK HK HK HK (g (t, s))).
Qed.
Lemma swap_right g : right (swap_state g) = left g.
Proof.
apply/funext => s;
  apply: eq_sum => t.
change (@ptracef1 H H H HK HK (@swapf H H HK HK \o g (s, t) \o @swapf H H HK HK) = @ptracef2 H H H HK HK (g (s, t))).
exact: esym (@ptracef2E1 H H H HK HK HK HK (g (s, t))).
Qed.
Lemma swap_exact c1 c2 g out : @exact_witness c1 c2 g out ->
  exact_witness c2 c1 (swap_state g)(swap_state out).
Proof.
move => [wl[wr[wo[ml mr]]]];
  rewrite /exact_witness swap_left swap_right.
split;
  first exact: wr.
split;
  first exact: wl.
split;
  first exact: swap_wf wo.
split.
- change (left (swap_state out) = run c2 (right g));
    by rewrite swap_left.
- change (right (swap_state out) = run c1 (left g));
    by rewrite swap_right.
Qed.
Lemma swap_partial c1 c2 g out : partial_witness c1 c2 g out ->
  partial_witness c2 c1 (swap_state g) (swap_state out).
Proof.
move => [b [wd [we [wo [md [me [ml [mr defect]]]]]]]].
rewrite /partial_witness /partial_coupling swap_left swap_right.
split;
  first exact: b.
split;
  first exact: we.
split;
  first exact: wd.
split;
  first exact: swap_wf wo.
split;
  first exact: me.
split;
  first exact: md.
split.
- change (state_le (left (swap_state out)) (run c2 (right g))).
  rewrite swap_left;
    exact: mr.
  split.
- change (state_le (right (swap_state out)) (run c1 (left g))).
  rewrite swap_right;
    exact: ml.
  rewrite (swap_mass wo.2.1) addrC;
    exact: defect.
Qed.
End Model.

(* SemanticTermination *)

Lemma raw_native_mass {I : countType} {H : chsType} (d : @state I H) :
  (raw_mass d)%:C = cqstate.mass d.
Proof.
rewrite /raw_mass - /(cqstate.mass d).
exact: RRe_real (ger0_real (mass_ge0 d)).
Qed.
Lemma native_mass_expect {I : choiceType} {H : chsType} (d : @state I H) :
  cqstate.mass d = effect_expect semantic_top d.
Proof.
rewrite /cqstate.mass /effect_expect /expect_term.
by apply: eq_sum => i;
  rewrite /semantic_top comp_lfun1l.
Qed.
Lemma kernel_mass_wp {I J : choiceType} {H : chsType}
  (k : semType I J H H) (d : @state I H) :
  cqstate.mass (apply k d) =
  effect_expect (semantics.wp k semantic_top) d.
Proof.
by rewrite native_mass_expect expect_wp.
Qed.

Lemma wp_identity_statement :
  forall c,
  (ast c <-> wp c (fun _ => \1) = (fun _ => \1)).
Proof.
move => c;
  split.
- move => preserves;
    apply/funext => s.
  change ((semantics.wp (@denote c) semantic_top s : 'End(Hq)) = \1).
  apply: congr1;
    apply: effect_eq => rho.
  rewrite comp_lfun1l wp_point.
  have eqm := preserves (cqstate.point s rho) (vdistr_state_wf (cqstate.point s rho)).
  have ceqm := congr1 (fun r : R => r%:C) eqm.
  change ((raw_mass (apply (@denote c) (cqstate.point s rho)))%:C =
    (raw_mass (cqstate.point s rho))%:C) in ceqm.
  by rewrite !raw_native_mass cqstate.point_mass native_mass_expect in ceqm.
- move => wp_eq d wf.
  suff ceq : (raw_mass (run c d))%:C = (raw_mass d)%:C.
    move: (congr1 (@Re R) ceq);
    by [].
  change ((raw_mass (apply (@denote c) (state_of_wf wf)))%:C =
    (raw_mass (state_of_wf wf))%:C).
  rewrite !raw_native_mass kernel_mass_wp.
  have native_wp : semantics.wp (@denote c) semantic_top =
    semantic_top.
    apply/funext => s;
    apply/val_inj.
    exact: (congr1 (fun f => f s) wp_eq).
  by rewrite native_wp - native_mass_expect.
Qed.
Lemma trace_eq_of_normalized {H : chsType} (A B : 'End(H)) :
  (forall rho : 'FD(H), \Tr rho = 1 -> \Tr (A \o rho) = \Tr (B \o rho)) ->
  forall rho : 'FD(H), \Tr (A \o rho) = \Tr (B \o rho).
Proof.
move => test rho;
  case rz : (\Tr rho == 0).
- have rzero : (rho : 'End(H)) = 0.
    apply/eqP/trlf0_eq0;
    split;
    first exact: denf_ge0.
    exact: eqP rz.
  by rewrite rzero !comp_lfun0r !linear0.
- have trnz : \Tr rho != 0 by rewrite rz.
  have trge0 : 0 <= \Tr rho := psdlf_trlf (is_psdlf rho).
  have rnpsd : (\Tr rho)^-1 *: (rho : 'End(H)) \is psdlf.
    apply: psdlfZ;
    last exact: is_psdlf.
    by rewrite invr_ge0.
  have rntrace : \Tr ((\Tr rho)^-1 *: (rho : 'End(H))) = 1.
    by rewrite linearZ/= mulVf.
  have rnden : (\Tr rho)^-1 *: (rho : 'End(H)) \is denlf.
    by apply/denlfP;
    split => //;
    rewrite rntrace.
  have hn := test (DenLf_Build rnden) rntrace.
  change (\Tr (A \o ((\Tr rho)^-1 *: (rho : 'End(H)))) =
    \Tr (B \o ((\Tr rho)^-1 *: (rho : 'End(H))))) in hn.
  rewrite - !comp_lfunZr !linearZ/= in hn.
  apply: (mulfI (x := (\Tr rho)^-1));
    first by rewrite invr_eq0.
  exact: hn.
Qed.

Lemma ast_singleton_statement :
  forall c,
  (ast c <-> forall s (rho : 'FD(Hq)), \Tr rho = 1 ->
    mass (run c (point_state s (rho : 'End(Hq)))) = 1).
Proof.
move => c;
  split.
- move => preserve s rho tr1.
  have hp := preserve (cqstate.point s rho) (vdistr_state_wf (cqstate.point s rho)).
  change (raw_mass (run c (point_state s (rho : 'End(Hq)))) =
    raw_mass (cqstate.point s rho)) in hp.
  move: hp;
    rewrite /raw_mass - /(cqstate.mass (cqstate.point s rho)) cqstate.point_mass tr1.
  by [].
- move => single;
    apply: (proj2 (@wp_identity_statement c)).
  apply/funext => s.
  change ((semantics.wp (@denote c) semantic_top s : 'End(Hq)) = \1).
  apply: congr1;
    apply: effect_eq.
  apply: trace_eq_of_normalized => rho tr1.
  rewrite wp_point - native_mass_expect comp_lfun1l tr1.
  have hs := single s rho tr1.
  have ceq := congr1 (fun r : R => r%:C) hs.
  change ((raw_mass (apply (@denote c) (cqstate.point s rho)))%:C = 1) in ceq.
  by rewrite raw_native_mass in ceq.
Qed.

(* PrimitiveTermination *)

Lemma total_rows_ast c : (forall s : cmem, sum (denote c s) \is tpmap) ->
  @ast c.
Proof.
move => total.
apply: (proj2 (@wp_identity_statement c)).
have Hrows s : sum (@denote c s) \is tpmap.
  exact: total.
have Hwp := wp_top Hrows.
apply/funext => s.
change ((semantics.wp (@denote c) semantic_top s : 'End(Hq)) = \1).
by rewrite Hwp.
Qed.

Lemma assign_ast t (x : cvar t) e :
  @ast (Assign x e).
Proof.
apply: total_rows_ast => s.
rewrite /denote /assign_sem /sunit /= sunit_sum.
exact: is_tpmap.
Qed.

Lemma random_ast t (x : cvar t) p :
  @ast (Random x p).
Proof.
apply: total_rows_ast;
  exact: random_complete.
Qed.

Lemma initialize_ast t (q : wf_qreg t) phi :
  @ast (Initialize q phi).
Proof.
apply: total_rows_ast => s.
rewrite /denote /initial_sem /sunit /= sunit_sum.
pose v := [NS of tv2v q (esem phi s : ('Ht t : hermitianType))].
have tp := @liftso_tp _ _ _ _ _ [QC of initialso v].
exact: tp.
Qed.

Lemma unitary_ast t (q : wf_qreg t) U :
  @ast (Unitary q U).
Proof.
apply: total_rows_ast => s.
rewrite /denote /unitary_sem /sunit /= sunit_sum.
exact: liftso_tp.
Qed.

Lemma measure_ast t u (x : cvar (QType t)) (q : wf_qreg u) M :
  @ast (Measure x q M).
Proof.
apply: total_rows_ast;
  exact: measurement_tp_complete.
Qed.

(* RelationalInterfaces *)

Lemma exact_is_partial {I J : countType} {H K : chsType}
  (d : I -> 'End(H)) (e : J -> 'End(K)) g :
  exact_coupling d e g -> partial_coupling 1 d e g.
Proof.
move => [wd [we [wg [ml mr]]]].
have [mml mmr] := marginals_mass_statement wg.
have md : raw_mass d = raw_mass g by rewrite - mml ml.
have me : raw_mass e = raw_mass g by rewrite - mmr mr.
split;
  first exact: ler01.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wg.
split;
  first exact: wd.2.2.
split;
  first exact: we.2.2.
split;
  first by rewrite ml => i;
  exact: lexx.
split;
  first by rewrite mr => i;
  exact: lexx.
by rewrite md me lerD2r;
  exact: wg.2.2.
Qed.
Lemma exact_to_partial_statement :
  forall P Q c1 c2,
  valid_exact P c1 c2 Q -> valid_partial P c1 c2 Q.
Proof.
move => P Q c1 c2 [aP [aQ valid]];
  split => //;
  split => // g ng.
have [out [ew cost]] := valid g ng.
exists out;
  split => //;
  exact: exact_is_partial ew.
Qed.
Lemma partial_under_true_statement :
  forall P Q c1 c2,
  partial_under true_side P c1 c2 Q <-> valid_partial P c1 c2 Q.
Proof.
move => P Q c1 c2;
  split.
- move => [aP [aQ valid]];
    split => //;
    split => // g ng;
    exact: valid g ng I.
- move => [aP [aQ valid]];
    split => //;
    split => // g ng _;
    exact: valid g ng.
Qed.
Lemma kernel_primary_specialization_statement :
  forall G P Q c1 c2,
  kernel_partial_under G P (denote c1) (denote c2) Q <->
  partial_under G P c1 c2 Q.
Proof.
by [].
Qed.

(* SamplingWeights *)

Section InjectiveSupport.
Context {I J : choiceType} {V : completeNormedModType C}.
Variable (h : I -> J) (hinj : injective h).
Definition support_inverse (j : J) : option I :=
  match pselect (exists i : I, h i = j) with
  | Specif.left ex => Some (proj1_sig (cid ex))
  | Specif.right _ => None
  end.
Lemma support_inverseK : pcancel h support_inverse.
Proof.
move => i;
  rewrite /support_inverse.
case: pselect => ex.
- congr Some;
    apply: hinj;
    exact: proj2_sig (cid ex).
- exfalso;
    apply: ex;
    by exists i.
Qed.
Lemma support_inverseKV : ocancel support_inverse h.
Proof.
move => j;
  rewrite /support_inverse.
case: pselect => ex;
  last by [].
exact: proj2_sig (cid ex).
Qed.
Lemma sum_injective_support (f : J -> V) :
  summable f -> (forall j, f j != 0 -> exists i, h i = j) ->
  sum (fun i => f (h i)) = sum f.
Proof.
move => sf cov.
apply: (sum_reindexV support_inverseK support_inverseKV).
- move => j hj;
    case: (eqVneq (f j) 0) => [//|nz].
  have[i hi] := cov j nz.
  by move: hj;
    rewrite - hi support_inverseK.
- exact: sf.
Qed.
End InjectiveSupport.

(* SamplingKernel *)

(* SamplingPushforward *)

Section Push.
Context {I J K : choiceType}{V : completeNormedModType C}.
Variable (f : I -> J)(g : J -> K)(a : {summable I -> V}).
Definition push := @sdlet_def I J V f a.
Lemma push_summable : summable push.
Proof.
exact: sdlet_summable_subproof.
Qed.
Lemma mask_summable (b : I -> bool) : summable (fun i => if b i then a i else 0).
Proof.
apply: (summable_norm_dom (summablefP a)) => i.
by case: (b i);
  rewrite ?normr0// normr_ge0.
Qed.
Lemma push_comp k :
  @sdlet_def J K V g (Summable.build push_summable) k =
  @sdlet_def I K V (fun i => g (f i)) a k.
Proof.
pose b i := k == g (f i).
pose ab := Summable.build(mask_summable b).
have e j : (if k == g j then push j else 0) = @sdlet_def I J V f ab j.
  rewrite /push /sdlet_def.
  case: ifP => h.
- apply: eq_sum => i;
    rewrite /sunit_def /ab /= /b.
    case: eqP => [e | _];
    first by rewrite - e h.
    by [].
- symmetry;
    transitivity (sum (fun _ : I => (0 : V)));
    last exact: summable_sum0.
    apply: eq_sum => i;
    rewrite /sunit_def /ab /= /b.
    case: eqP => [e | //];
    by rewrite - e h.
  change (sum (fun j => if k == g j then push j else 0) = sum (fun i => if k == g (f i)then a i else 0)).
  rewrite (eq_sum e) sdlet_sum;
    by [].
Qed.
End Push.

Section Projection.
Context {I J : choiceType}{V : completeNormedModType C}.
Variable a : {summable I * J -> V}.
Lemma push_fst i :
  @sdlet_def [the choiceType of(I * J)%type] I V fst a i = sum (fun j => a (i, j)).
Proof.
rewrite /sdlet_def.
have inj : injective (fun j : J => (i, j)) by move => j k /= [ -> ].
have sf : summable (fun ij : I * J => if i == ij.1 then a ij else 0).
  apply: (summable_norm_dom (summablefP a)) => ij.
  by case: (i == ij.1);
  rewrite ?normr0// normr_ge0.
have cv : forall ij : I * J, (if i == ij.1 then a ij else 0) != 0 -> exists j, (i, j) = ij.
  move => [u v]/=;
  case: ifP => [/eqP e _ | _];
  last by rewrite eqxx.
  rewrite e.
  by exists v.
have hh := @sum_injective_support J [the choiceType of(I * J)%type] V (fun j => (i, j)) inj _ sf cv.
move: hh;
  under eq_sum do rewrite eqxx.
by [].
Qed.
End Projection.

(* SamplingRandomKernel *)

Section Model.
Let S := (Countable.clone cmem _).
Let Hq := Hq.
Lemma memory_update_injective t (x : cvar t) (s : cmem) :
  injective (fun v : eval_ctype t => (s.[x <- v])%M).
Proof.
move => a b e;
  have h := congr1 (fun m : cmem => (m.[x])%M)e.
by rewrite !get_set_eq in h.
Qed.
Lemma native_randomE t (x : cvar t) (p : ndexpr (eval_ctype t)) s r :
  denote (Random x p) s r =
  sum (fun v : eval_ctype t => if r == (s.[x <- v])%M then
  esem p s v *: (\:1 : 'SO(Hq)) else 0).
Proof.
by [].
Qed.
Lemma native_random_at_update t (x : cvar t) (p : ndexpr (eval_ctype t)) s v :
  denote (Random x p) s (s.[x <- v])%M =
  esem p s v *: (\:1 : 'SO(Hq)).
Proof.
rewrite native_randomE.
have hs : forall w, w \notin [fset v]%fset ->
  (if (s.[x <- v])%M == (s.[x <- w])%M then esem p s w *: (\:1 : 'SO(Hq)) else 0) = 0.
  move => w;
  rewrite !inE => /negPf wv.
  by rewrite (inj_eq (@memory_update_injective t x s)) eq_sym wv.
by rewrite (fin_supp_sum hs)psum1 eqxx.
Qed.
Lemma random_model_row t (x : cvar t) (p : ndexpr (eval_ctype t))
  (O : choiceType)(vl : O -> eval_ctype t)(inj : injective vl) s r :
  (forall v, esem p s v != 0 -> exists i, vl i = v) ->
  @denote (Random x p) s r =
  sum (fun i => if r == (s.[x <- (vl i)])%M then
  esem p s (vl i) *: (\:1 : 'SO(Hq)) else 0).
Proof.
move => cov;
  rewrite native_randomE.
pose f := fun v : eval_ctype t =>
  if r == (s.[x <- v])%M then
  esem p s v *: (\:1 : 'SO(Hq)) else 0.
have sf : summable f.
  pose mu := esem p s.
  have ss : summable (fun v => mu v *: (\:1 : 'SO(Hq))) := vdistr_summable (sdistr Hq mu).
  have[M HM] := proj1 (summableW _) ss.
  apply: psum_ubounded_summable;
  exists M => A.
  apply: (le_trans _ (HM A));
  rewrite /psum;
  apply: ler_sum => v _.
  change (`|f (val v)| <= `|mu (val v) *: (\:1 : 'SO(Hq))|).
  rewrite /f /mu;
  case: ifP => _;
  first exact: lexx.
  by rewrite normr0;
  exact: normr_ge0.
have covf : forall v, f v != 0 -> exists i, vl i = v.
  move => v;
  rewrite /f;
  case: ifP => _;
  last by rewrite eqxx.
  move => nz;
  apply: cov.
  apply/negP => /eqP z;
  move: nz;
  by rewrite z scale0r eqxx.
rewrite - (sum_injective_support inj sf covf).
by apply: eq_sum => i.
Qed.
End Model.

(* SamplingRowMarginals *)

Lemma masked_scalar_summable (I : choiceType)(a : I -> C)(b : I -> bool) :
  summable a -> summable (fun i => if b i then a i else 0).
Proof.
move => sa;
  apply: (summable_norm_dom sa) => i.
by case: (b i);
  rewrite ?normr0// normr_ge0.
Qed.
Lemma masked_identity_sum (I : choiceType)(H : chsType)(a : I -> C)(b : I -> bool) :
  summable a ->
  sum (fun i => if b i then a i *: (\:1 : 'SO(H)) else 0) =
  (sum (fun i => if b i then a i else 0)) *: (\:1 : 'SO(H)).
Proof.
move => sa.
have ee i : (if b i then a i *: (\:1 : 'SO(H)) else 0) =
  (if b i then a i else 0) *: (\:1 : 'SO(H)) by case: (b i);
  rewrite ?scale0r.
rewrite (eq_sum ee);
  symmetry.
apply: (cvg_linearP_sum (f := fun z : C => z *: (\:1 : 'SO(H))));
  first by move => r x y;
  rewrite scalerDl scalerA.
apply: norm_bounded_cvg;
  exact: masked_scalar_summable sa.
Qed.
Lemma push_snd (I J : choiceType)(V : completeNormedModType C)
  (a : {summable I * J -> V}) j :
  @sdlet_def (I * J)%type J V snd a j = sum (fun i => a (i, j)).
Proof.
rewrite /sdlet_def /sunit_def.
have inj : injective (fun i : I => (i, j)) by move => i k [];
  by [].
have sf : summable (fun ij : I * J => if j == ij.2 then a ij else 0).
  apply: (summable_norm_dom (summablefP a)) => ij.
  by case: (j == ij.2);
  rewrite ?normr0// normr_ge0.
have cv : forall ij : I * J, (if j == ij.2 then a ij else 0) != 0 -> exists i, (i, j) = ij.
  move => [u v]/=;
  case: ifP => [/eqP <- _|];
  last by rewrite eqxx.
  by exists u.
have hh := @sum_injective_support I [the choiceType of(I * J)%type] V (fun i => (i, j)) inj _ sf cv.
move: hh;
  under eq_sum do rewrite eqxx.
by [].
Qed.

(* SemanticCouplings *)

Lemma run_normalized c (d : unary_state) :
  @ast c -> normalized d -> normalized (run c d).
Proof.
move => ast [wd md];
  split;
  first exact: (@run_preserves_state_statement c d wd).
by rewrite (ast d wd) md.
Qed.
Lemma normalized_marginals {I J : countType} {H K : chsType}
  (g : I * J -> 'End(@default_tchsType H K)) :
  normalized g ->
  normalized (marginal_left g) /\
  normalized (marginal_right g).
Proof.
move => [wg mg];
  have [wl wr] := @marginals_wf_statement I J H K g wg.
have [ml mr] := @marginals_mass_statement I J H K g wg.
by split;
  split => //;
  rewrite ?ml ?mr mg.
Qed.
Lemma ast_exact_primary_statement :
  forall P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid_exact P c1 c2 Q <-> valid_partial P c1 c2 Q).
Proof.
move => P Q c1 c2 aP aQ ac1 ac2.
have witness (g : joint_state) : normalized g -> forall out,
  (exact_witness c1 c2 g out <-> partial_witness c1 c2 g out).
  move => ng out;
  have [nl nr] := normalized_marginals ng.
  symmetry;
  exact (@partial_exact_normalized_statement _ _ Hq Hq
    (run c1 (left g))
    (run c2 (right g)) out
    (@run_normalized c1 _ ac1 nl) (@run_normalized c2 _ ac2 nr)).
split.
- move => [ap [aq valid]];
    split => //;
    split => // g ng.
  have [out [ew cost]] := valid g ng.
  exists out;
    split => //;
    exact: (proj1 (witness g ng out) ew).
- move => [ap [aq valid]];
    split => //;
    split => // g ng.
  have [out [pw cost]] := valid g ng.
  exists out;
    split => //;
    exact: (proj2 (witness g ng out) pw).
Qed.
Lemma ast_exact_partial_statement :
  forall P Q c1 c2,
  nonnegative P -> nonnegative Q -> ast c1 -> ast c2 ->
  (valid_exact P c1 c2 Q <-> valid_partial P c1 c2 Q).
Proof.
move => P Q c1 c2 nP nQ ac1 ac2.
exact: ast_exact_primary_statement (admissible_nonnegative_statement nP) (admissible_nonnegative_statement nQ) ac1 ac2.
Qed.
Lemma ast_admissible_partial_statement :
  forall P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid P c1 c2 Q <-> valid_partial P c1 c2 Q).
Proof.
by move => P Q c1 c2 aP aQ ac1 ac2;
  split => [[_ [_ H]]|H] //;
  split.
Qed.
Lemma partial_nonnegative_specialization_statement :
  forall P Q c1 c2,
  (valid_partial_nonnegative P c1 c2 Q <->
    nonnegative P /\ nonnegative Q /\
    forall g, normalized g ->
      exists out, partial_witness c1 c2 g out /\ (expect Q out <= expect P g)%E).
Proof.
move => P Q c1 c2;
  split.
- by move => [np [nq [_ [_ H]]]];
    split => //;
    split.
- move => [np [nq H]];
    split => //;
    split => //;
    split.
  + exact: admissible_nonnegative_statement np.
  + by split;
      [exact: admissible_nonnegative_statement nq | exact: H].
Qed.

(* SplitPairing *)

Lemma split_pairing_statement :
  forall A B g,
  unary_bounded A -> unary_bounded B -> state_wf g ->
  expect (split A B) g =
    (unary_expect (unary_embed A) (left g) + unary_expect (unary_embed B) (right g))%E.
Proof.
move => A B g ba bb wg.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
have bs := @split_bounded _ _ Hq Hq A B ba bb.
change (assertion.expect (assertion.embed (raw_split A B)) g =
  (assertion.expect (assertion.embed A) (marginal_left g) +
  assertion.expect (assertion.embed B) (marginal_right g)))%E.
rewrite (bounded_expect_statement bs wg) (bounded_expect_statement ba wl) (bounded_expect_statement bb wr) - EFinD.
congr EFin.
rewrite (split_trace_pairing ba bb wg).
exact: raddfD.
Qed.

(* StateNormalization *)

Lemma run_scale c (g : @unary_state) (a : R) :
  state_wf g -> run c (scale_state a g) =
  scale_state a (run c g).
Proof.
move => wg;
  apply/funext => t;
  rewrite /run /run_kernel /scale_state.
under eq_sum do rewrite linearZ/=.
exact: raw_sumZ _ (@columns_summable ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq (@denote c) (state_of_wf wg) t).
Qed.

(* AssertionNonnegative *)

Lemma split_nonnegative (A B : unary_observable) :
  nonnegative (unary_embed A) ->
  nonnegative (unary_embed B) ->
  nonnegative (split A B).
Proof.
move => na nb;
  apply/(proj2 (embed_nonnegative _)) => [[s t]].
apply: psdlfD.
- apply: tenf_psd;
    last exact: is_psdlf.
  exact: (proj1 (embed_nonnegative _)na s).
- apply: tenf_psd;
    first exact: is_psdlf.
  exact: (proj1 (embed_nonnegative _)nb t).
Qed.
Lemma constant_nonnegative (r : R) :
  0 <= r -> nonnegative (constant r : assertion).
Proof.
move => r0;
  apply/(proj2 (embed_nonnegative _)) => i.
apply: psdlfZ;
  last exact: is_psdlf.
by rewrite lecR.
Qed.

(* TransportDuality *)

Lemma cq_transport_duality_statement :
  forall (Q : assertion) (d e : unary_state),
  admissible Q -> normalized d -> normalized e ->
  transport Q d e = ereal_sup [set v | exists A B, transport_feasible Q A B /\
    v = (assertion.expect (assertion.embed A) d + assertion.expect (assertion.embed B) e)%E].
Proof.
move => Q d e aq nd ne.
exact (@admissible_transport_duality ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq Hq
  finite_packing_certificate Q d e aq nd ne).
Qed.

(* AdmissiblePartialDuality *)

Lemma admissible_partial_duality_statement :
  forall (Q : assertion) (d e : unary_state),
  admissible Q -> state_wf d -> state_wf e ->
  partial_transport Q 1 d e = ereal_sup [set v | exists A B lambda,
    partial_transport_feasible Q A B lambda /\ v = partial_transport_dual_value d e A B lambda].
Proof.
move => Q d e aq wd we.
exact: admissible_partial_duality_generic aq wd we.
Qed.

(* SemanticDuality *)

Section BoundedPairing.
Context {I J : countType} {H : chsType}.
Variable (k : semType I J H H) (A : J -> 'End(H)) (d : @state I H).
Variable M : R.
Hypothesis Mpos : 0 < M.
Hypothesis Aherm : forall j, A j \is hermlf.
Hypothesis Abound : forall j, ( - (M%:C : C)) *: (\1 : 'End(H)) ⊑ A j /\
  A j ⊑ (M%:C : C) *: (\1 : 'End(H)).
Lemma bounded_pair_rectangle : exists B, forall S T,
  psum (fun i => psum (fun j => `|\Tr (A j \o k i j (d i))|) T) S <= B.
Proof.
exists (M%:C * `|d : {summable I -> 'End(H)}|) => S T.
apply: (le_trans (y := M%:C * psum (fun i => psum (fun j => `|k i j (d i)|) T) S)).
- rewrite /psum mulr_sumr;
    apply: ler_sum => i _;
    rewrite mulr_sumr;
    apply: ler_sum => j _.
  rewrite trfnormE.
  have pr : k (val i) (val j) (d (val i)) \is psdlf.
    by rewrite psdlfE;
    exact: branch_positive.
  exact (@hermitian_psd_trace_bound H (A (val j)) (k (val i) (val j) (d (val i))) M (Aherm (val j)) pr (Abound (val j)).1 (Abound (val j)).2).
- apply: ler_wpM2l;
    last exact: rectangle_bound.
  by rewrite lecR;
    exact: ltW Mpos.
Qed.
Lemma bounded_kernel_pairing :
  sum (fun i => \Tr (sum (fun j => (k i j)^*o (A j)) \o d i)) =
  sum (fun j => \Tr (A j \o apply k d j)).
Proof.
transitivity (sum (fun i => sum (fun j => \Tr (A j \o k i j (d i))))).
- apply: eq_sum => i.
  rewrite (cvg_linearP_sum (f := fun X : 'End(H) => \Tr (X \o d i))).
  + by move => a x y;
      rewrite linearPl/= linearP.
  + apply: norm_bounded_cvg;
      exact: bounded_wp_row_summable Mpos Abound i.
  + by apply: eq_sum => j;
      rewrite /= dualso_trlfEV.
- rewrite (pseries2_exchange_lim bounded_pair_rectangle).
  apply: eq_sum => j;
    rewrite applyE.
  symmetry;
    apply: (cvg_linearP_sum (f := fun X : 'End(H) => \Tr (A j \o X))).
  + by move => a x y;
      rewrite linearPr/= linearP.
  + apply: norm_bounded_cvg;
      exact: columns_summable.
Qed.
End BoundedPairing.

Lemma bounded_positive_bound {J : countType} {H : chsType} (A : J -> 'End(H)) :
  bounded (assertion.embed A) ->
  exists M : R, 0 < M /\ forall j,
  ( - (M%:C : C)) *: (\1 : 'End(H)) ⊑ A j /\ A j ⊑ M%:C *: (\1 : 'End(H)).
Proof.
move => [_ [M [M0 b]]];
  exists (M + 1);
  split.
- apply: (lt_le_trans (y := 1));
    first exact: ltr01.
  by rewrite - [leLHS]add0r lerD2r.
- have MN : M <= M + 1 by rewrite lerDl.
  move => j;
    have bj := b j;
    split.
  + apply: (le_trans _ bj.1);
      rewrite !scaleNr levN2;
      exact: scalar_id_mono MN.
  + apply: (le_trans bj.2);
      exact: scalar_id_mono MN.
Qed.
Lemma wp_duality_statement :
  forall c A d,
  unary_bounded A -> state_wf d ->
  unary_expect (unary_embed (wp c A)) d = unary_expect (unary_embed A) (run c d).
Proof.
move => c A d bA wd.
have bwp := @wp_bounded_statement c A bA.
have wrun := @run_preserves_state_statement c d wd.
change (assertion.expect (assertion.embed (wp c A)) d =
  assertion.expect (assertion.embed A) (run c d)).
rewrite (bounded_expect_statement bwp wd) (bounded_expect_statement bA wrun).
congr EFin;
  congr (Re _).
have [M [Mpos bb]] := bounded_positive_bound bA.
exact: (@bounded_kernel_pairing ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq (@denote c) A (state_of_wf wd) M Mpos
  (fun j => (bA.1 j).1) bb).
Qed.

(* UnitMatrix *)

Section Matrix.
Context {H : chsType}.
Local Notation HK := (@default_tchsType H H).
Lemma singleton_matrix_coupling (rho sigma : 'End(H))(g : unit * unit -> 'End(HK)) :
  exact_coupling (fun _ : unit => rho)(fun _ : unit => sigma)g ->
  matrix_exact rho sigma (g (tt, tt)).
Proof.
move => eg;
  split.
- apply/denlfP;
    split;
    first exact: (eg.2.2.1.1(tt, tt)).
  rewrite - (RRe_real (hermlf_trlf (psdlf_herm (eg.2.2.1.1(tt, tt))))).
  change (is_true ((Re (\Tr(g (tt, tt))))%:C <= (1 : R)%:C)).
  rewrite lecR.
  have h := eg.2.2.1.2.2;
    by move: h;
    rewrite /raw_mass sum_unit_pair.
- split.
  + have h := congr1 (fun f => f tt)eg.2.2.2.1.
    by move: h;
      rewrite /marginal_left sum_unit.
  + have h := congr1 (fun f => f tt)eg.2.2.2.2.
    by move: h;
      rewrite /marginal_right sum_unit.
Qed.

End Matrix.

(* AdmissiblePartialMath *)

Lemma admissible_partial_attainment_statement :
  forall (Q : assertion) (d e : unary_state),
  admissible Q -> state_wf d -> state_wf e ->
  exists g, partial_coupling 1 d e g /\
    assertion.expect Q g = partial_transport Q 1 d e.
Proof.
move => Q d e aq wd we.
exact: admissible_partial_attained aq wd we.
Qed.

Lemma spectator_kernel_exists_statement :
  forall (I J : countType) (H K V : chsType) (E : semType I J H K),
  exists full : semType I J (tensor_space H V) (tensor_space K V),
    forall s t x, full s t x = tensor_map (E s t) (\:1 : 'SO(V)) x.
Proof.
move => I J H K V E.
pose HV := tensor_space H V.
pose KV := tensor_space K V.
pose frame := fun A : 'SO(H, K) => tenso HV KV A (\:1 : 'SO(V)).
have lin : linear frame := linear_tensor _ _ _.
have sd s : summable (fun t => frame (E s t)).
  pose L := (HB.pack frame (GRing.isLinear.Build C _ _ _ frame lin) :
    {linear 'SO(H, K) -> 'SO(HV, KV)}).
  have [bound [bound_pos bound_le]] := linear_bounded L.
  have [M M0 hM] := summable_bounded (Summable.build (vdistr_summable (E s))).
  apply/summableW; exists (bound * M) => F.
  apply: (le_trans (y := bound * psum (fun t => `|E s t|) F)).
  - rewrite /psum mulr_sumr.
    exact: ler_sum (fun t _ => bound_le (E s (val t))).
  - apply: ler_wpM2l; first exact: ltW bound_pos.
    exact: hM F.
pose row := fun s => Summable.build (sd s).
have pos s t : 0 ⊑ row s t.
  rewrite geso0_cpE.
  have cp := geso0_cp (vdistr_ge0 (s := E s) t).
  exact: (@cpmap_tens H K V V HV KV (E s t) (\:1 : 'SO(V)) cp (@is_cpmap V V (\:1 : 'QC(V)))).
have bound s : `|sum (row s)| <= 1.
  have es : sum (row s) = frame (sum (E s)).
    symmetry.
    apply: (cvg_linearP_sum (f := frame)); first exact: lin.
    exact: norm_bounded_cvg (vdistr_summable (E s)).
  rewrite es.
  apply: itnorm_qoP.
  exact: (@cptn_tens H K V V HV KV (sum (E s)) (\:1 : 'SO(V))
    (@sum_dso_cptn J H K (E s)) (cptp_cptn (@is_cptp V V (\:1 : 'QC(V))))).
exists (SemType (fun s => VDistr.build (f := row s) (pos s) (bound s))).
by [].
Qed.

Lemma run_zero c : @run c (fun => 0) = fun => 0.
Proof.
apply/funext => i;
  rewrite /run /run_kernel.
under eq_sum do rewrite linear0.
exact: summable_sum_cst0.
Qed.
Lemma witness_scale c1 c2 (g out : @joint_state) (a : R) :
  0 <= a -> a <= 1 -> state_wf g -> exact_witness c1 c2 g out ->
  exact_witness c1 c2 (scale_state a g) (scale_state a out).
Proof.
move => a0 a1 wg ew;
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
have [l r] := @marginals_scale _ _ Hq Hq a g wg.
rewrite /exact_witness /left /right l r (run_scale c1 a wl) (run_scale c2 a wr).
exact: exact_coupling_scale a0 a1 ew.
Qed.
Lemma valid_subnormalized_statement :
  forall P Q c1 c2,
  valid P c1 c2 Q -> forall g, state_wf g ->
  exists out, exact_witness c1 c2 g out /\ (expect Q out <= expect P g)%E.
Proof.
move => P Q c1 c2 [ac1 [ac2 [ap [aq vp]]]] g wg.
have [ap0 [aq0 v]] := proj2 (ast_exact_primary_statement ap aq ac1 ac2) (conj ap (conj aq vp)).
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
    exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
  exists (fun => 0);
    split.
  + rewrite gz /exact_witness /left /right.
    have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
    rewrite zl zr !run_zero.
    have [wl wr] := @marginals_wf_statement _ _ Hq Hq _ wz.
    rewrite zl zr in wl wr.
    by split => //;
      split => //;
      split => //;
      split.
  + by rewrite gz /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have [out [ew cost]] := v n nn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  exists (scale_state (mass g) out);
    split.
  + have h := witness_scale m0 wg.2.2 nn.1 ew.
    by rewrite back in h.
  + have me0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l me0 cost.
    rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq ew.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.

(* ExactValidity *)

Lemma exact_subnormalized (P Q : @assertion) c1 c2 :
  valid_exact P c1 c2 Q -> forall g, state_wf g ->
  exists out, exact_witness c1 c2 g out /\
  (expect Q out <= expect P g)%E.
Proof.
move => [ap [aq v]] g wg.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
    exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
  exists (fun => 0);
    split.
  + rewrite gz /exact_witness /left /right.
    have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
    rewrite zl zr !run_zero.
    have [wl wr] := @marginals_wf_statement _ _ Hq Hq _ wz.
    rewrite zl zr in wl wr.
    by split => //;
      split => //;
      split => //;
      split.
  + by rewrite gz /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have [out [ew cost]] := v n nn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  exists (scale_state (mass g) out);
    split.
  + have h := witness_scale m0 wg.2.2 nn.1 ew.
    by rewrite back in h.
  + have me0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l me0 cost.
    rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq ew.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.
Lemma exact_under_subnormalized (G : side_condition)
  (P Q : assertion) c1 c2 :
  normalization_closed G -> admissible P -> admissible Q ->
  (forall n, normalized n -> G n -> exists out,
  exact_witness c1 c2 n out /\
  (expect Q out <= expect P n)%E) ->
  forall g, state_wf g -> G g ->
  exists out, exact_witness c1 c2 g out /\
  (expect Q out <= expect P g)%E.
Proof.
move => closed ap aq v g wg gg.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
    exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
  exists (fun => 0);
    split.
  + rewrite gz /exact_witness /left /right.
    have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
    rewrite zl zr !run_zero.
    have [wl wr] := @marginals_wf_statement _ _ Hq Hq _ wz.
    rewrite zl zr in wl wr.
    by split => //;
      split => //;
      split => //;
      split.
  + by rewrite gz /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have nz : mass g <> 0 by apply/eqP.
  have gn : G n := closed g wg nz gg.
  have [out [ew cost]] := v n nn gn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  exists (scale_state (mass g) out);
    split.
  + have h := witness_scale m0 wg.2.2 nn.1 ew.
    by rewrite back in h.
  + have me0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l me0 cost.
    rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq ew.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.

(* ValidityAlgebra *)

Lemma expectation_scale_le (I : countType) (H : chsType)
  (P Q : assertion.assertion I H) (g out : I -> 'End(H)) (r : R) :
  0 <= r -> admissible P -> admissible Q ->
  state_wf g -> state_wf out ->
  (assertion.expect Q out <= assertion.expect P g)%E ->
  (assertion.expect (scale r Q) out <=
  assertion.expect (scale r P) g)%E.
Proof.
move => Hr ap aq wg wo cost.
rewrite (@expect_scale_statement I H r Q out Hr aq wo)
  (@expect_scale_statement I H r P g Hr ap wg).
have Hre : (0 <= r%:E)%E by rewrite lee_fin.
exact: (lee_wpmul2l Hre cost).
Qed.

Section Model.
Local Notation store := ((Countable.clone cmem _)).
Local Notation joint_index := [the countType of (store * store)%type].

Lemma exact_witness_normalized c1 c2 (g out : @joint_state) :
  @ast c1 -> @ast c2 ->
  normalized g -> @exact_witness c1 c2 g out ->
  normalized out.
Proof.
move => ac1 ac2 ng ew;
  split;
  first exact: ew.2.2.1.
have [wl wr] := marginals_wf_statement ng.1.
have [ml mr] := marginals_mass_statement ng.1.
have [mo _] := marginals_mass_statement ew.2.2.1.
have h := congr1 (@mass _ _) ew.2.2.2.1.
rewrite mo (ac1 _ wl) ml in h.
by rewrite h ng.2.
Qed.

Lemma partial_witness_normalized c1 c2 (g out : joint_state) :
  ast c1 -> ast c2 ->
  normalized g -> partial_witness c1 c2 g out ->
  normalized out.
Proof.
move => ac1 ac2 ng pw;
  have [nl nr] := normalized_marginals ng.
apply: (exact_witness_normalized ac1 ac2 ng).
exact: (proj1 (@partial_exact_normalized_statement _ _
  Hq Hq _ _ out
  (run_normalized ac1 nl) (run_normalized ac2 nr)) pw).
Qed.

Lemma shift_cancel (P : @assertion) (r : R) :
  shift ( - r) (shift r P) = P.
Proof.
apply/funext => i;
  by rewrite /shift block_shift_add addNr block_shift0.
Qed.

Lemma valid_shift_forward (P Q : @assertion) c1 c2 (r : R) :
  valid P c1 c2 Q ->
  valid (shift r P) c1 c2 (shift r Q).
Proof.
move => [ac1 [ac2 [ap [aq valid]]]].
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: (@shift_admissible_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint r P ap).
split;
  first exact: (@shift_admissible_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint r Q aq).
move => g ng;
  have [out [ew cost]] := valid g ng.
have no := partial_witness_normalized ac1 ac2 ng ew.
exists out;
  split;
  first exact: ew.
rewrite /expect (expect_shift_statement r aq no.1) (expect_shift_statement r ap ng.1) no.2 ng.2.
apply: leeD => //.
Qed.

Lemma scale_cancel (P : @assertion) (r : R) :
  r != 0 -> scale (r^-1)%R (scale r P) = P.
Proof.
move => Hr;
  apply/funext => i.
rewrite /scale /block_scale
  (negbTE Hr) invr_eq0 (negbTE Hr) /domain /finite_part /=.
rewrite scalerA - rmorphM mulVf// rmorph1 scale1r.
by case: (P i).
Qed.

Lemma valid_scale_forward (P Q : @assertion) c1 c2 (r : R) :
  0 <= r -> valid P c1 c2 Q ->
  valid (scale r P) c1 c2 (scale r Q).
Proof.
move => Hr [ac1 [ac2 [ap [aq valid]]]].
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: scale_admissible_statement Hr ap.
split;
  first exact: scale_admissible_statement Hr aq.
move => g ng;
  have [out [ew cost]] := valid g ng.
exists out;
  split;
  first exact: ew.
exact: (@expectation_scale_le joint_index Hjoint P Q g out r Hr ap aq ng.1 ew.2.2.2.1 cost).
Qed.

Lemma valid_assertion_ext (P P' Q Q' : @assertion) c1 c2 :
  P = P' -> Q = Q' -> valid P c1 c2 Q -> valid P' c1 c2 Q'.
Proof.
by move => -> -> .
Qed.

Lemma ereal_convex_above_min (r : R) (a b : \bar R) :
  0 <= r -> r <= 1 ->
  (mine a b <= r%:E * a + (1 - r)%:E * b)%E.
Proof.
move => Hr Hr1;
  have Hs : 0 <= 1 - r by rewrite subr_ge0.
have Hre : (0 <= r%:E)%E by rewrite lee_fin.
have Hse : (0 <= (1 - r)%:E)%E by rewrite lee_fin.
have Hsum : r + (1 - r) = 1 by rewrite addrC subrK.
have Hsame (x : \bar R) : (r%:E * x + (1 - r)%:E * x)%E = x.
  by rewrite - ge0_muleDl// - EFinD Hsum mul1e.
rewrite - (Hsame (mine a b)).
apply: leeD.
- apply: lee_wpmul2l => //;
    by rewrite ge_min lexx.
- apply: lee_wpmul2l => //;
    by rewrite ge_min lexx orbT.
Qed.

Lemma expectation_convex_above_min (I : countType) (H : chsType)
  (P1 P2 : assertion.assertion I H) (g : I -> 'End(H)) (r : R) :
  0 <= r -> r <= 1 -> admissible P1 -> admissible P2 ->
  state_wf g ->
  (mine (assertion.expect P1 g) (assertion.expect P2 g) <=
  assertion.expect (add (scale r P1)
  (scale (1 - r) P2)) g)%E.
Proof.
move => Hr Hr1 ap1 ap2 wg;
  have Hs : 0 <= 1 - r by rewrite subr_ge0.
rewrite (@expect_add_statement I H _ _ g (scale_admissible_statement Hr ap1) (scale_admissible_statement Hs ap2) wg)
  (@expect_scale_statement I H r P1 g Hr ap1 wg)
  (@expect_scale_statement I H (1 - r) P2 g Hs ap2 wg).
exact: ereal_convex_above_min Hr Hr1.
Qed.

End Model.

(* GuardShiftValidity *)

Lemma guard_shift_equiv (I : countType) (H : chsType) (g : I -> bool) (P : assertion.assertion I H) r :
  forall i, block_equiv (guard g (shift r P) i) (shift r (guard g P) i).
Proof.
move => i;
  rewrite /guard /shift;
  case: (g i).
- split;
    split;
    first exact: projf_idem.
  + exact: lexx.
  + exact: projf_idem.
  + exact: lexx.
- rewrite /block_equiv /block_le /compressed /block_shift /block_infinity /domain /finite_part /=.
  by rewrite ?comp_lfun0l ?comp_lfun0r;
    repeat split.
Qed.
Lemma expect_guard_shift (I : countType) (H : chsType) (g : I -> bool) (P : assertion.assertion I H) r rho :
  admissible P -> state_wf rho ->
  assertion.expect (guard g (shift r P)) rho = (assertion.expect (guard g P) rho + (r * raw_mass rho)%:E)%E.
Proof.
move => ap wr.
have ags := guard_admissible_statement g (shift_admissible_statement r ap).
have asg := shift_admissible_statement r (guard_admissible_statement g ap).
have h := guard_shift_equiv g P r.
have es : assertion.expect (guard g (shift r P)) rho = assertion.expect (shift r (guard g P)) rho.
  apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- exact: expect_mono_statement ags asg wr (fun i => (h i).1).
- exact: expect_mono_statement asg ags wr (fun i => (h i).2).
  by rewrite es (expect_shift_statement r (guard_admissible_statement g ap) wr).
Qed.
Lemma shift_to_nonnegative (I : countType) (H : chsType) (P : assertion.assertion I H) :
  admissible P -> nonnegative (shift ( - chosen_lower_bound P) P).
Proof.
move => ap;
  split;
  first exact: (shift_admissible_statement _ ap).1.
move => i;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP ap i).
Qed.

Lemma guarded_valid_shift (P : @assertion) a e c1 c2 r :
  admissible P -> valid (guard a P) c1 c2 (guard e P) ->
  valid (guard a (shift r P)) c1 c2 (guard e (shift r P)).
Proof.
move => ap [ac1 [ac2 [ag [eg valid]]]].
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: (@guard_admissible_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint a _ (shift_admissible_statement r ap)).
split;
  first exact: (@guard_admissible_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint e _ (shift_admissible_statement r ap)).
move => g ng;
  have [out [ew cost]] := valid g ng.
have no := partial_witness_normalized ac1 ac2 ng ew.
exists out;
  split;
  first exact: ew.
change (assertion.expect (guard e (shift r P)) out <= assertion.expect (guard a (shift r P)) g)%E.
rewrite (expect_guard_shift e r ap no.1) (expect_guard_shift a r ap ng.1) no.2 ng.2.
exact: leeD cost (lexx _).
Qed.
Lemma guarded_valid_shift_iff (P : @assertion) a e c1 c2 r :
  admissible P ->
  (valid (guard a P) c1 c2 (guard e P) <->
  valid (guard a (shift r P)) c1 c2 (guard e (shift r P))).
Proof.
move => ap;
  split;
  first exact: guarded_valid_shift ap.
move => v;
  have h := @guarded_valid_shift (shift r P) a e c1 c2 ( - r) (shift_admissible_statement r ap) v.
by rewrite !shift_cancel in h.
Qed.

(* NativeProductSemantics *)

Definition joint_kernel c1 c2 := product_kernel (@denote c1) (@denote c2).
Lemma joint_runE c1 c2 g (wg : state_wf g) :
  @joint_run c1 c2 g = apply (joint_kernel c1 c2) (state_of_wf wg).
Proof.
by [].
Qed.
Lemma joint_wpE c1 c2 A st :
  @joint_wp c1 c2 A st =
  sum (fun uv => (joint_kernel c1 c2 st uv)^*o (A uv)).
Proof.
apply: eq_sum => uv;
  rewrite /joint_kernel product_kernelE dualso_tens;
  by [].
Qed.
Lemma joint_run_wf c1 c2 g : state_wf g ->
  state_wf (@joint_run c1 c2 g).
Proof.
move => wg;
  rewrite (joint_runE c1 c2 wg).
exact: vdistr_state_wf.
Qed.
Lemma joint_wp_bounded c1 c2 A : @joint_bounded A ->
  bounded (assertion.embed (joint_wp c1 c2 A)).
Proof.
move => ba;
  have [M [mp bb]] := bounded_positive_bound ba.
split.
- move => st;
    split;
    last by [].
  change (joint_wp c1 c2 A st \is hermlf).
  rewrite joint_wpE.
  exact: (@bounded_wp_hermitian _ _ Hjoint (joint_kernel c1 c2) A M mp bb st).
- exists (2 * M);
    split;
    first by rewrite mulr_ge0 ?(ltW mp).
  move => st;
    change (( - (2 * M)%:C : C) *: (\1 : 'End(Hjoint)) ⊑ joint_wp c1 c2 A st /\ joint_wp c1 c2 A st ⊑ (2 * M)%:C *: \1).
  rewrite !joint_wpE.
  exact: (@bounded_wp_limits _ _ Hjoint (joint_kernel c1 c2) A M mp bb st).
Qed.
Lemma joint_wp_duality_statement :
  forall c1 c2 A g,
  joint_bounded A -> state_wf g ->
  expect (embed (joint_wp c1 c2 A)) g = expect (embed A) (joint_run c1 c2 g).
Proof.
move => c1 c2 A g ba wg;
  have bw := joint_wp_bounded c1 c2 ba.
have wo := joint_run_wf c1 c2 wg.
rewrite /expect (bounded_expect_statement bw wg) (bounded_expect_statement ba wo).
congr EFin;
  congr (Re _).
have [M [mp bb]] := bounded_positive_bound ba.
transitivity (sum (fun st => \Tr (sum (fun uv => (joint_kernel c1 c2 st uv)^*o (A uv)) \o g st))).
- by apply: eq_sum => st;
    rewrite joint_wpE.
- exact: (@bounded_kernel_pairing _ _ Hjoint (joint_kernel c1 c2) A (state_of_wf wg) M mp (fun st => (ba.1 st).1) bb).
Qed.

(* NativeProductRows *)

Section Rows.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Variable (E : 'SO(H)) (F : {vdistr J -> 'SO(K)}).
Lemma product_row_ptrace2 (X : 'End(HK)) : sum F \is tpmap ->
  sum (fun j => @ptracef2 H H K HK HK (tenso HK HK E (F j) X)) =
  E (@ptracef2 H H K HK HK X).
Proof.
move => tp;
  rewrite - (@ptrace2_tenso_tp H H K K HK HK E (sum F) tp X).
symmetry;
  apply: (cvg_linearP_sum (f := fun G : 'SO(K) => @ptracef2 H H K HK HK (tenso HK HK E G X)) ).
- move => a x y.
  rewrite (@tensoPr H H K K HK HK E a x y).
  rewrite (@add_soE HK HK (a *: tenso HK HK E x) (tenso HK HK E y) X).
  rewrite (@scale_soE HK HK a (tenso HK HK E x) X).
  exact: (@ptracef2_linear H H K HK HK a (tenso HK HK E x X) (tenso HK HK E y X)).
- exact: summable_cvg.
Qed.
End Rows.

Lemma ast_row_tp c : @ast c -> forall s,
  sum (@denote c s) \is tpmap.
Proof.
move => ac s;
  have wpi := proj1 (@wp_identity_statement c) ac.
have one : sum (fun t => ((@denote c s t)^*o (\1 : 'End(Hq)))) = \1.
  have vv := congr1 (fun f : unary_observable => f s) wpi.
  exact: vv.
apply/tpmapP => X.
rewrite - [sum (@denote c s) X]comp_lfun1l dualso_trlfEV.
rewrite (cvg_linearP_sum (f := fun E : 'SO(Hq) => E^*o (\1 : 'End(Hq)))).
- by move => a x y;
    rewrite linearP/= !soE.
- exact: summable_cvg.
- by rewrite one comp_lfun1l.
Qed.
Lemma ast_joint_row_tp c1 c2 : @ast c1 -> @ast c2 -> forall st,
  sum (@joint_kernel c1 c2 st) \is tpmap.
Proof.
move => ac1 ac2 [s t].
change (sum (@product_vdistr ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq (@denote c1 s) (@denote c2 t)) \is tpmap).
rewrite /product_vdistr /= product_row_sum.
exact: (@tpmap_tens Hq Hq Hq Hq Hjoint Hjoint _ _ (ast_row_tp ac1 s) (ast_row_tp ac2 t)).
Qed.

(* ProductExecution *)

Section MarginalRun.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (c1 c2 : command) (g : joint_state).
Hypothesis wg : state_wf g.
Let k := @joint_kernel c1 c2.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef2 H H H HK HK (k st uv (g st)).
Lemma productExecution_left_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_left_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma productExecution_left_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?productExecution_left_term_positive// /term - trlf_ptrace2f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma productExecution_left_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (u, v)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in [fset u], j in T]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect psum1.
  by apply: ler_sum => v _;
    rewrite productExecution_left_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in [fset u], j in T]%fset).
Qed.
Lemma product_run_left : @ast c2 ->
  @marginal_left S S H H out = run c1 (left g).
Proof.
move => ac2;
  apply/funext => u.
change (sum (fun v => @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st)))) = run c1 (left g) u).
have swap v : @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st))) =
  sum (fun st => term st (u, v)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (u, v)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (productExecution_left_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (u, v)) =
  (@denote c1 st.1 u) (@ptracef2 H H H HK HK (g st)).
  case: st => s t;
  rewrite /term /k /joint_kernel.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace2 S H H (@denote c1 s u)
    (@denote c2 t) (g (s, t)) (@ast_row_tp c2 ac2 t)).
have sf : summable (fun st : S * S => (@denote c1 st.1 u) (@ptracef2 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (productExecution_left_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (@denote c1 st.1 u) (@ptracef2 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (u, v))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry sf).
apply: eq_sum => s.
change (sum (fun t => (@denote c1 s u) (@ptracef2 H H H HK HK (g (s, t)))) =
  (@denote c1 s u) (sum (fun t => @ptracef2 H H H HK HK (g (s, t))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRun.

Section RightRow.
Context {J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Lemma product_row_ptrace1 (E : {vdistr J -> 'SO(H)}) (F : 'SO(K)) (X : 'End(HK)) :
  sum E \is tpmap ->
  sum (fun j => @ptracef1 H K K HK HK (tenso HK HK (E j) F X)) =
  F (@ptracef1 H K K HK HK X).
Proof.
move => tp;
  rewrite - (@ptrace1_tenso_tp H H K K HK HK (sum E) F tp X).
symmetry;
  apply: (cvg_linearP_sum (f := fun G : 'SO(H) => @ptracef1 H K K HK HK (tenso HK HK G F X))).
- move => a x y.
  rewrite (@tensoPl H H K K HK HK F a x y).
  rewrite (@add_soE HK HK (a *: tenso HK HK x F) (tenso HK HK y F) X).
  rewrite (@scale_soE HK HK a (tenso HK HK x F) X).
  exact: (@ptracef1_linear H K K HK HK a (tenso HK HK x F X) (tenso HK HK y F X)).
- exact: summable_cvg.
Qed.
End RightRow.

Section MarginalRunRight.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (c1 c2 : command) (g : joint_state).
Hypothesis wg : state_wf g.
Let k := @joint_kernel c1 c2.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef1 H H H HK HK (k st uv (g st)).
Lemma productExecution_right_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_right_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma productExecution_right_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?productExecution_right_term_positive// /term - trlf_ptrace1f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma productExecution_right_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (v, u)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect.
  by apply: ler_sum => v _;
    rewrite psum1 productExecution_right_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset).
Qed.
Lemma product_run_right : @ast c1 ->
  @marginal_right S S H H out = run c2 (right g).
Proof.
move => ac1;
  apply/funext => u.
change (sum (fun v => @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st)))) = run c2 (right g) u).
have swap v : @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st))) =
  sum (fun st => term st (v, u)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (v, u)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (productExecution_right_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (v, u)) =
  (@denote c2 st.2 u) (@ptracef1 H H H HK HK (g st)).
  case: st => s t;
  rewrite /term /k /joint_kernel.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace1 S H H (@denote c1 s)
    (@denote c2 t u) (g (s, t)) (@ast_row_tp c1 ac1 s)).
have sf : summable (fun st : S * S => (@denote c2 st.2 u) (@ptracef1 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (productExecution_right_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (@denote c2 st.2 u) (@ptracef1 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (v, u))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry_swap sf).
apply: eq_sum => s.
change (sum (fun t => (@denote c2 s u) (@ptracef1 H H H HK HK (g (t, s)))) =
  (@denote c2 s u) (sum (fun t => @ptracef1 H H H HK HK (g (t, s))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRunRight.

Lemma joint_run_witness_statement :
  forall c1 c2 g,
  ast c1 -> ast c2 -> normalized g ->
  exact_witness c1 c2 g (joint_run c1 c2 g).
Proof.
move => c1 c2 g ac1 ac2 ng.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
split;
  first exact: (@run_preserves_state_statement c1 _ wl).
split;
  first exact: (@run_preserves_state_statement c2 _ wr).
split;
  first exact: (@joint_run_wf c1 c2 g ng.1).
split.
- change (@marginal_left ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq Hq (apply (@joint_kernel c1 c2) (state_of_wf ng.1)) = run c1 (left g)).
  exact: (@product_run_left c1 c2 g ng.1 ac2).
- change (@marginal_right ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq Hq (apply (@joint_kernel c1 c2) (state_of_wf ng.1)) = run c2 (right g)).
  exact: (@product_run_right c1 c2 g ng.1 ac1).
Qed.

(* GuardedValidity *)

Lemma guarded_finite_cost_characterization_statement :
  forall b P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid (guard b P) c1 c2 Q <-> guarded_finite_cost_valid b P c1 c2 Q).
Proof.
move => b P Q c1 c2 ap aq ac1 ac2;
  split.
- move => v g ng finite.
  have [ap0 [aq0 valid]] := v.2.2.
  have vex := proj2 (ast_exact_primary_statement ap0 aq0 ac1 ac2) v.2.2.
  have [_ [_ ve]] := vex.
  have [out [ew cost]] := ve g ng.
  exists out;
    split;
    first exact: ew.
  have fin : assertion.expect (guard b P) g <> +oo%E.
    by move => e;
    move: finite;
    rewrite /expect e ltxx.
  have support := @guard_finite_support_statement _ _ b P g ap ng.1 fin.
  by move: cost;
    rewrite /expect (@guard_expect_statement _ _ b P g ap ng.1 support).
- move => v;
    split;
    first exact: ac1.
  split;
    first exact: ac2.
      split;
      first exact: @guard_admissible_statement _ _ b P ap.
  split;
    first exact: aq.
  move => g ng;
    case: (boolP (assertion.expect (guard b P) g < +oo)%E) => [finite|inf].
  + have [out [ew cost]] := v g ng finite.
    exists out;
      split;
      first exact: exact_is_partial ew.
    have fin : assertion.expect (guard b P) g <> +oo%E.
      by move => e;
      move: finite;
      rewrite e ltxx.
    have support := @guard_finite_support_statement _ _ b P g ap ng.1 fin.
    by rewrite /expect (@guard_expect_statement _ _ b P g ap ng.1 support).
  + exists (joint_run c1 c2 g);
      split.
      apply: exact_is_partial.
      exact: @joint_run_witness_statement c1 c2 g ac1 ac2 ng.
    have e : assertion.expect (guard b P) g = +oo%E.
      apply/eqP;
      rewrite - leye_eq.
      by move: inf;
      rewrite ltNge negbK.
    by rewrite /expect e leey.
Qed.

(* KernelOrder *)

Section Kernel.
Context {I J : countType}{H : chsType}.
Variable K : semType I J H H.
Lemma apply_mass_le (d : I -> 'End(H)) : state_wf d -> raw_mass (apply_kernel K d) <= raw_mass d.
Proof.
move => wd;
  have wo := vdistr_state_wf (apply K (state_of_wf wd)).
have h := @apply_mass I J H K (state_of_wf wd).
rewrite - (lecR (raw_mass (apply_kernel K d)) (raw_mass d)).
change ((raw_mass (apply K (state_of_wf wd)))%:C <= (raw_mass d)%:C).
rewrite (raw_mass_norm wo.1 wo.2.1) (raw_mass_norm wd.1 wd.2.1).
by move: h;
  rewrite !mass_norm.
Qed.
Lemma apply_mono (d e : I -> 'End(H)) : state_wf d -> state_wf e -> state_le d e ->
  state_le (apply_kernel K d) (apply_kernel K e).
Proof.
move => wd we de t;
  rewrite /apply_kernel /run_kernel /sum.
apply: lev_lim.
- exact: (norm_bounded_cvg (@columns_summable I J H K (state_of_wf wd) t)).
- exact: (norm_bounded_cvg (@columns_summable I J H K (state_of_wf we) t)).
- move => F;
    apply: lev_sum => i _.
  have cp := geso0_cp (vdistr_ge0 (s := K (val i)) t).
  change (K (val i)t (d (val i)) ⊑ K (val i)t (e (val i))).
  rewrite (CPMap_BuildE cp);
    exact: cp_preserve_order (de (val i)).
Qed.
Lemma apply_add (d e : I -> 'End(H)) : state_wf d -> state_wf e ->
  apply_kernel K (fun i => d i + e i) =
  (fun j => apply_kernel K d j + apply_kernel K e j).
Proof.
move => wd we;
  apply/funext => j;
  rewrite /apply_kernel /run_kernel.
under eq_sum do rewrite linearD/=.
exact: (summable_sumD (Summable.build (@columns_summable I J H K (state_of_wf wd) j))
  (Summable.build (@columns_summable I J H K (state_of_wf we) j))).
Qed.
Lemma apply_residual_mass (d0 d : I -> 'End(H)) : state_wf d0 -> state_wf d -> state_le d0 d ->
  raw_mass (apply_kernel K d) - raw_mass (apply_kernel K d0) <= raw_mass d - raw_mass d0.
Proof.
move => w0 wd dd;
  have wr := residual_wf wd w0 dd.
have eqd : (fun i => d0 i + (d i - d0 i)) = d by apply/funext => i;
  rewrite addrC subrK.
have h := apply_mass_le wr;
  have er := apply_add w0 wr.
rewrite eqd in er.
have wm := vdistr_state_wf (apply K (state_of_wf w0)).
have wn := vdistr_state_wf (apply K (state_of_wf wr)).
have mass := congr1 (@mass J H) er.
rewrite (raw_mass_add wm.2.1 wn.2.1) in mass.
rewrite (raw_mass_difference w0.2.1 wd.2.1) in h.
by rewrite mass addrAC subrr add0r.
Qed.
End Kernel.

(* ExtendedBackwardForms *)

(* NativeExtendedPairing *)

Lemma so_apply_summable (I : countType) (H : chsType)
  (E : I -> 'SO(H)) (rho : 'End(H)) :
  summable E -> summable (fun i => E i rho).
Proof.
move => se;
  have [M M0 Mb] := summable_bounded (Summable.build se).
apply/summableW;
  exists (M * `|rho|) => F.
apply: (le_trans (y := psum (fun i => `|E i|) F * `|rho|)).
- rewrite /psum mulr_suml;
    apply: ler_sum => i _;
    exact: itnormP.
- apply: ler_wpM2r;
    [exact: normr_ge0|exact: Mb].
Qed.

Lemma tensor_krausE (H K : chsType) (E : 'CP(H)) (F : 'CP(K))
  (rho : 'End(@default_tchsType H K)) :
  tensor_map E F rho =
  \sum_(ij : 'I_(dim H * dim H) * 'I_(dim K * dim K))
  (tensor_op (krausop E ij.1) (krausop F ij.2) \o rho \o
  (tensor_op (krausop E ij.1) (krausop F ij.2))^A).
Proof.
rewrite - [in LHS](krausopK E) - [in LHS](krausopK F).
rewrite tenso_opsum opsumsoE.
by [].
Qed.

Lemma block_expect_tensor_kraus (H K : chsType)
  (A : block (@default_tchsType H K)) (E : 'CP(H)) (F : 'CP(K))
  (rho : 'End(@default_tchsType H K)) :
  block_nonnegative A -> rho \is psdlf ->
  block_expect A (tensor_map E F rho) =
  positive_esum (fun ij : 'I_(dim H * dim H) * 'I_(dim K * dim K) =>
  block_expect (block_pullback (tensor_op (krausop E ij.1) (krausop F ij.2)) A) rho).
Proof.
move => pa pr;
  rewrite tensor_krausE;
  exact: block_expect_opsum pa pr.
Qed.

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.
Let Hj := Hjoint.

Lemma joint_run_point_raw c1 c2 (st : store * store) (rho : 'End(Hj)) uv :
  @joint_run c1 c2 (point_state st rho) uv =
  tensor_map (denote c1 st.1 uv.1)
  (denote c2 st.2 uv.2) rho.
Proof.
rewrite /joint_run (fin_supp_sum (S := [fset st]%fset)).
- by move => s;
    rewrite in_fset1 /point_state => /negPf -> ;
    rewrite linear0.
- by rewrite psum1 /point_state eqxx.
Qed.

Lemma joint_point_positive c1 c2 (st : store * store) (rho : 'End(Hj)) :
  rho \is psdlf -> forall uv,
  @joint_run c1 c2 (point_state st rho) uv \is psdlf.
Proof.
move => pr uv;
  rewrite joint_run_point_raw.
rewrite psdlfE;
  exact: (@tensor_map_positive_statement Hq Hq _ _ rho (psdlf_ge0 pr)).
Qed.

Lemma joint_point_summable c1 c2 (st : store * store) (rho : 'End(Hj)) :
  summable (@joint_run c1 c2 (point_state st rho)).
Proof.
have he : @joint_run c1 c2 (point_state st rho) =
  (fun uv => joint_kernel c1 c2 st uv rho).
  by apply/funext => uv;
  rewrite joint_run_point_raw.
rewrite he;
  apply: so_apply_summable;
  exact: vdistr_summable.
Qed.

Lemma joint_point_mass c1 c2 (st : store * store) (rho : 'End(Hj)) :
  @ast c1 -> @ast c2 ->
  raw_mass (@joint_run c1 c2 (point_state st rho)) =
  Re (\Tr rho).
Proof.
move => ac1 ac2.
have he : @joint_run c1 c2 (point_state st rho) =
  (fun uv => joint_kernel c1 c2 st uv rho).
  by apply/funext => uv;
  rewrite joint_run_point_raw.
rewrite /raw_mass he (raw_trace_sum
  (so_apply_summable rho (vdistr_summable (joint_kernel c1 c2 st)))).
rewrite - (sum_summable_soE rho (summable_cvg (f := joint_kernel c1 c2 st))).
have tp := @ast_joint_row_tp c1 c2 ac1 ac2 st.
by move/tpmapP : tp => -> .
Qed.

End Model.

(* NativeKernelMarginals *)

Section MarginalRun.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (k1 k2 : semType S S H H) (g : joint_state).
Hypothesis wg : state_wf g.
Let k := product_kernel k1 k2.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef2 H H H HK HK (k st uv (g st)).
Lemma nativeKernelMarginals_left_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_left_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma nativeKernelMarginals_left_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?nativeKernelMarginals_left_term_positive// /term - trlf_ptrace2f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma nativeKernelMarginals_left_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (u, v)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in [fset u], j in T]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect psum1.
  by apply: ler_sum => v _;
    rewrite nativeKernelMarginals_left_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in [fset u], j in T]%fset).
Qed.
Lemma product_apply_left : (forall t, sum (k2 t) \is tpmap) ->
  @marginal_left S S H H out = run_kernel (fun s t => k1 s t) (left g).
Proof.
move => ac2;
  apply/funext => u.
change (sum (fun v => @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st)))) = run_kernel (fun s t => k1 s t) (left g) u).
have swap v : @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st))) =
  sum (fun st => term st (u, v)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (u, v)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (nativeKernelMarginals_left_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (u, v)) =
  (k1 st.1 u) (@ptracef2 H H H HK HK (g st)).
  case: st => s t;
  rewrite /term /k.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace2 S H H (k1 s u)
    (k2 t) (g (s, t)) (ac2 t)).
have sf : summable (fun st : S * S => (k1 st.1 u) (@ptracef2 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (nativeKernelMarginals_left_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (k1 st.1 u) (@ptracef2 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (u, v))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry sf).
apply: eq_sum => s.
change (sum (fun t => (k1 s u) (@ptracef2 H H H HK HK (g (s, t)))) =
  (k1 s u) (sum (fun t => @ptracef2 H H H HK HK (g (s, t))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRun.

Section MarginalRunRight.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (k1 k2 : semType S S H H) (g : joint_state).
Hypothesis wg : state_wf g.
Let k := product_kernel k1 k2.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef1 H H H HK HK (k st uv (g st)).
Lemma nativeKernelMarginals_right_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_right_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma nativeKernelMarginals_right_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?nativeKernelMarginals_right_term_positive// /term - trlf_ptrace1f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma nativeKernelMarginals_right_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (v, u)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect.
  by apply: ler_sum => v _;
    rewrite psum1 nativeKernelMarginals_right_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset).
Qed.
Lemma product_apply_right : (forall s, sum (k1 s) \is tpmap) ->
  @marginal_right S S H H out = run_kernel (fun s t => k2 s t) (right g).
Proof.
move => ac1;
  apply/funext => u.
change (sum (fun v => @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st)))) = run_kernel (fun s t => k2 s t) (right g) u).
have swap v : @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st))) =
  sum (fun st => term st (v, u)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (v, u)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (nativeKernelMarginals_right_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (v, u)) =
  (k2 st.2 u) (@ptracef1 H H H HK HK (g st)).
  case: st => s t;
  rewrite /term /k.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace1 S H H (k1 s)
    (k2 t u) (g (s, t)) (ac1 s)).
have sf : summable (fun st : S * S => (k2 st.2 u) (@ptracef1 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (nativeKernelMarginals_right_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (k2 st.2 u) (@ptracef1 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (v, u))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry_swap sf).
apply: eq_sum => s.
change (sum (fun t => (k2 s u) (@ptracef1 H H H HK HK (g (t, s)))) =
  (k2 s u) (sum (fun t => @ptracef1 H H H HK HK (g (t, s))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRunRight.

(* NativeLifts *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Lemma skip_row_tp (s : S) : sum (@skip_sem S H s) \is tpmap.
Proof.
have e : sum (@skip_sem S H s) = (\:1 : 'SO(H)).
  rewrite (fin_supp_sum (S := [fset s]%fset));
  last by rewrite psum1 skip_semE eqxx.
  by move => t;
  rewrite in_fset1 => nt;
  rewrite skip_semE (negbTE nt).
by rewrite e;
  exact: is_tpmap.
Qed.
Lemma lift_left_apply (K : semType S S H H) g (wg : state_wf g) :
  lift_left K g = apply (product_kernel K (@skip_sem S H)) (state_of_wf wg).
Proof.
apply/funext => [[u v]];
  symmetry;
  rewrite applyE
  (sum_curry (@columns_summable _ _ HK (product_kernel K (@skip_sem S H)) (state_of_wf wg) (u, v))).
apply: eq_sum => s;
  rewrite /lift_left /=.
change (sum (fun t => tenso HK HK (K s u) (@skip_sem S H t v) (g (s, t))) = tenso HK HK (K s u) (\:1 : 'SO(H)) (g (s, v))).
under eq_sum do rewrite skip_semE.
rewrite (fin_supp_sum (S := [fset v]%fset)).
- move => t;
    rewrite in_fset1 => nt;
    by rewrite eq_sym (negbTE nt) tenso0 soE.
- by rewrite psum1 eqxx.
Qed.
Lemma lift_right_apply (K : semType S S H H) g (wg : state_wf g) :
  lift_right K g = apply (product_kernel (@skip_sem S H) K) (state_of_wf wg).
Proof.
apply/funext => [[u v]];
  symmetry;
  rewrite applyE
  (sum_curry_swap (@columns_summable _ _ HK (product_kernel (@skip_sem S H) K) (state_of_wf wg) (u, v))).
apply: eq_sum => s;
  rewrite /lift_right /=.
change (sum (fun t => tenso HK HK (@skip_sem S H t u) (K s v) (g (t, s))) = tenso HK HK (\:1 : 'SO(H)) (K s v) (g (u, s))).
under eq_sum do rewrite skip_semE.
rewrite (fin_supp_sum (S := [fset u]%fset)).
- move => t;
    rewrite in_fset1 => nt;
    by rewrite eq_sym (negbTE nt) ten0so soE.
- by rewrite psum1 eqxx.
Qed.
Lemma lift_left_wf (K : semType S S H H) g : state_wf g ->
  state_wf (lift_left K g).
Proof.
move => wg;
  rewrite (lift_left_apply K wg);
  exact: vdistr_state_wf.
Qed.
Lemma lift_right_wf (K : semType S S H H) g : state_wf g ->
  state_wf (lift_right K g).
Proof.
move => wg;
  rewrite (lift_right_apply K wg);
  exact: vdistr_state_wf.
Qed.
Lemma lift_left_marginal (K : semType S S H H) g (wg : state_wf g) :
  left (lift_left K g) = apply_kernel K (left g).
Proof.
rewrite (lift_left_apply K wg).
exact: (@product_apply_left K (@skip_sem S H) g wg skip_row_tp).
Qed.
Lemma lift_right_marginal (K : semType S S H H) g (wg : state_wf g) :
  right (lift_right K g) = apply_kernel K (right g).
Proof.
rewrite (lift_right_apply K wg).
exact: (@product_apply_right (@skip_sem S H) K g wg skip_row_tp).
Qed.
End Model.

(* ProjectiveInterfaces *)

Lemma projective_finite_supported (I : countType) (H : chsType)
  (X : I -> 'FP(H)) (g : I -> 'End(H)) : state_wf g ->
  assertion.expect (projective X) g <> +oo%E -> forall i, X i \o g i \o X i = g i.
Proof.
move => wg finite i;
  apply/eqP;
  apply/negPn/negP => bad.
apply: finite;
  rewrite (expect_nonnegative_sum (projective_admissible_statement X) wg).
apply: (positive_esum_pinf (j := i)).
by rewrite /projective block_projective_expect (negbTE bad).
Qed.
Lemma projective_expect_cases (I : countType) (H : chsType)
  (X : I -> 'FP(H)) (g : I -> 'End(H)) : state_wf g ->
  assertion.expect (projective X) g = 0%E \/ assertion.expect (projective X) g = +oo%E.
Proof.
move => wg;
  case: (eqVneq (assertion.expect (projective X) g) +oo%E) => [e|ne];
  first by right.
left;
  apply/(proj2 (@projective_zero_statement I H X g wg));
  apply: (@projective_finite_supported I H X g wg).
by move => e;
  move: ne;
  rewrite e eqxx.
Qed.

Lemma projective_extended_embedding_statement :
  forall X Y c1 c2,
  ast c1 -> ast c2 ->
  (projective_valid X c1 c2 Y <->
    valid (projective X) c1 c2 (projective Y)).
Proof.
move => X Y c1 c2 ac1 ac2;
  split.
- move => v;
    split;
    first exact: ac1.
  split;
    first exact: ac2.
  split;
    first exact: admissible_nonnegative_statement (projective_admissible_statement X).
  split;
    first exact: admissible_nonnegative_statement (projective_admissible_statement Y).
  move => g ng;
    have [zero|inf] := @projective_expect_cases _ _ X g ng.1.
  + have sx : supported X g := proj1 (@projective_zero_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint X g ng.1) zero.
    have [out [ew sy]] := v g ng.1 sx.
    exists out;
      split;
      first exact: exact_is_partial ew.
    by rewrite /expect (proj2 (@projective_zero_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint Y out ew.2.2.1) sy) zero.
  + exists (joint_run c1 c2 g);
      split.
      apply: exact_is_partial.
      exact: @joint_run_witness_statement c1 c2 g ac1 ac2 ng.
    by rewrite /expect inf leey.
- move => valid g wg sx.
  have ex := proj2 (ast_exact_primary_statement valid.2.2.1 valid.2.2.2.1 ac1 ac2) valid.2.2.
  have [out [ew cost]] := @exact_subnormalized _ _ c1 c2 ex g wg.
  exists out;
    split;
    first exact: ew.
  apply/(proj1 (@projective_zero_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint Y out ew.2.2.1)).
  have zx := proj2 (@projective_zero_statement [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint X g wg) sx.
  have nn := expect_nonnegative_statement (projective_admissible_statement Y) ew.2.2.1.
  apply/eqP;
    rewrite eq_le nn andbT.
  by move: cost;
    rewrite /expect zx.
Qed.

(* RewardEffects *)

Lemma effect_cost (I : countType) (H : chsType) (A : I -> 'End(H)) :
  (forall i, A i \is obslf) ->
  nonnegative (assertion.embed A) /\ bounded (assertion.embed A).
Proof.
move => ea;
  have h := @effect_embedding_statement I H (fun i => ObsLf_Build (ea i)).
exact: h.
Qed.
Lemma complement_effect (I : countType) (H : chsType) (A : I -> 'End(H)) :
  (forall i, A i \is obslf) -> forall i, \1 - A i \is obslf.
Proof.
move => ea i;
  exact: (@cplmt_obs H (ObsLf_Build (ea i))).
Qed.
Lemma complement_reward (I : countType) (H : chsType) (A : I -> 'End(H)) (g : I -> 'End(H)) :
  (forall i, A i \is obslf) -> state_wf g ->
  Re (sum (fun i => \Tr ((\1 - A i) \o g i))) =
  raw_mass g - Re (sum (fun i => \Tr (A i \o g i))).
Proof.
move => ea wg.
have h := @expect_complement I H (fun i => ObsLf_Build (ea i)) (state_of_wf wg).
have e : effect_expect (assertion.complement (fun i => ObsLf_Build (ea i))) (state_of_wf wg) =
  sum (fun i => \Tr ((\1 - A i) \o g i)) by [].
rewrite e in h;
  rewrite h raddfB /=.
congr (_ - _).
by rewrite - (raw_trace_sum wg.2.1).
Qed.

Lemma reward_scale (A : @joint_observable) g a :
  effect A -> state_wf g ->
  reward_expect A (scale_state a g) = a * reward_expect A g.
Proof.
move => ea wg;
  have ba := (effect_cost ea).2.
have ss := bounded_trace_summable ba wg.1 wg.2.1.
rewrite /reward_expect.
have e : (fun i => \Tr (A i \o scale_state a g i)) = a%:C *: Summable.build ss.
  by apply/funext => i;
  rewrite summableE /scale_state - comp_lfunZr linearZ.
rewrite e summable_sumZ.
by case: (sum (fun i => \Tr(A i \o g i))) => u v /=;
  rewrite mul0r subr0.
Qed.
Lemma complement_cost_order (x y m n : R) :
  x <= y + m - n <-> n - y <= m - x.
Proof.
split => h.
- have hh := lerD h (lexx (n - y - x)).
  have e1 : x + (n - y - x) = n - y by ring.
  have e2 : y + m - n + (n - y - x) = m - x by ring.
  by move: hh;
    rewrite e1 e2.
- have hh := lerD h (lexx (x + y - n)).
  have e1 : n - y + (x + y - n) = x by ring.
  have e2 : m - x + (x + y - n) = y + m - n by ring.
  by move: hh;
    rewrite e1 e2.
Qed.
Lemma rqpd_complement_statement :
  forall A B c1 c2,
  effect A -> effect B ->
  (valid_rqpd A c1 c2 B <-> valid_exact (embed (complement A)) c1 c2 (embed (complement B))).
Proof.
move => A B c1 c2 ea eb;
  have eca := complement_effect ea;
  have ecb := complement_effect eb.
have ca := (effect_cost eca).2;
  have cb := (effect_cost ecb).2.
have ap := admissible_bounded_statement ca;
  have aq := admissible_bounded_statement cb.
have costE C (d : @joint_state) : effect C -> state_wf d ->
  expect (embed (complement C)) d =
  (mass d - reward_expect C d)%:E.
  move => ec wd;
  rewrite /expect (bounded_expect_statement (effect_cost (complement_effect ec)).2 wd).
  congr EFin;
  exact: complement_reward ec wd.
split.
- move => [_ [_ v]];
  split;
    first exact: ap.
  split;
    first exact: aq.
  move => g ng;
    have [out [ew rew]] := v g ng.1.
  exists out;
    split;
    first exact: ew.
  rewrite (costE _ _ eb ew.2.2.1) (costE _ _ ea ng.1) lee_fin.
  exact: (proj1 (complement_cost_order _ _ _ _) rew).
- move => valid;
  split;
    first exact: ea.
  split;
    first exact: eb.
  move => g wg;
    have [out [ew cost]] := @exact_subnormalized _ _ c1 c2 valid g wg.
  exists out;
    split;
    first exact: ew.
  move: cost;
    rewrite (costE _ _ eb ew.2.2.1) (costE _ _ ea wg) lee_fin.
  exact: (proj2 (complement_cost_order _ _ _ _)).
Qed.

(* PaperInterfaces *)

(* A normalized input satisfying G already qualifies for the reward
   judgment. Its exact witness is also feasible at partial budget one. *)
Lemma rqpd_under_to_partial_statement :
  forall G A B c1 c2,
  rqpd_under G A c1 c2 B ->
  partial_under G (embed (complement A)) c1 c2 (embed (complement B)).
Proof.
move => G A B c1 c2 [ea [eb valid]].
have ba := (effect_cost (complement_effect ea)).2.
have bb := (effect_cost (complement_effect eb)).2.
split; first exact: admissible_bounded_statement ba.
split; first exact: admissible_bounded_statement bb.
move => g ng gg.
have [out [ew rew]] := valid g ng.1 gg.
exists out; split; first exact: exact_is_partial ew.
rewrite /expect (bounded_expect_statement bb ew.2.2.1) (bounded_expect_statement ba ng.1).
rewrite (complement_reward eb ew.2.2.1) (complement_reward ea ng.1) lee_fin.
exact: (proj1 (complement_cost_order _ _ _ _) rew).
Qed.

Lemma rqpd_to_partial_statement :
  forall A B c1 c2,
  valid_rqpd A c1 c2 B ->
  valid_partial (embed (complement A)) c1 c2 (embed (complement B)).
Proof.
move => A B c1 c2 v.
exact: (@exact_to_partial_statement _ _ c1 c2
  (proj1 (@rqpd_complement_statement A B c1 c2 v.1 v.2.1) v)).
Qed.
Lemma rqpd_ast_partial_equivalence_statement :
  forall A B c1 c2,
  effect A -> effect B -> ast c1 -> ast c2 ->
  (valid_rqpd A c1 c2 B <->
   valid_partial (embed (complement A)) c1 c2 (embed (complement B))).
Proof.
move => A B c1 c2 ea eb ac1 ac2.
have ap := admissible_bounded_statement (effect_cost (complement_effect ea)).2.
have aq := admissible_bounded_statement (effect_cost (complement_effect eb)).2.
split => v.
- exact: rqpd_to_partial_statement v.
- apply: (proj2 (@rqpd_complement_statement A B c1 c2 ea eb)).
  exact: (proj2 (@ast_exact_primary_statement _ _ c1 c2 ap aq ac1 ac2) v).
Qed.
Lemma projective_ast_partial_statement :
  forall X Y c1 c2,
  ast c1 -> ast c2 ->
  (projective_valid X c1 c2 Y <->
   valid_partial (projective X) c1 c2 (projective Y)).
Proof.
move => X Y c1 c2 ac1 ac2;
  split => v.
- exact: (proj1 (@projective_extended_embedding_statement X Y c1 c2 ac1 ac2) v).2.2.
- apply: (proj2 (@projective_extended_embedding_statement X Y c1 c2 ac1 ac2)).
  exact: (conj ac1 (conj ac2 v)).
Qed.
Lemma rqpd_under_ast_partial_statement :
  forall G A B c1 c2,
  normalization_closed G -> effect A -> effect B -> ast c1 -> ast c2 ->
  (rqpd_under G A c1 c2 B <->
   partial_under G (embed (complement A)) c1 c2 (embed (complement B))).
Proof.
move => G A B c1 c2 closed ea eb ac1 ac2.
have ap := admissible_bounded_statement (effect_cost (complement_effect ea)).2.
have aq := admissible_bounded_statement (effect_cost (complement_effect eb)).2.
have costE C (d : joint_state) : effect C -> state_wf d ->
  expect (embed (complement C)) d =
  (mass d - reward_expect C d)%:E.
  move => ec wd;
  rewrite /expect (bounded_expect_statement (effect_cost (complement_effect ec)).2 wd).
  congr EFin;
  exact: complement_reward ec wd.
split.
- move => [_ [_ v]];
    split;
    first exact: ap.
  split;
    first exact: aq.
  move => g ng gg.
  have [out [ew rew]] := v g ng.1 gg.
  exists out;
    split;
    first exact: exact_is_partial ew.
  rewrite (costE _ _ eb ew.2.2.1) (costE _ _ ea ng.1) lee_fin.
  exact: (proj1 (complement_cost_order _ _ _ _) rew).
- move => [_ [_ v]];
    split;
    first exact: ea.
  split;
    first exact: eb.
  move => g wg gg.
  have ex n (nn : normalized n) (gn : G n) :
    exists out, exact_witness c1 c2 n out /\
    (expect (embed (complement B)) out <=
      expect (embed (complement A)) n)%E.
    have [out [pw cost]] := v n nn gn.
    have [nl nr] := normalized_marginals nn.
    exists out;
    split;
    last exact: cost.
    exact: (proj1 (@partial_exact_normalized_statement _ _
      Hq Hq _ _ out
      (run_normalized ac1 nl) (run_normalized ac2 nr)) pw).
  have [out [ew cost]] := @exact_under_subnormalized G _ _ c1 c2 closed ap aq ex g wg gg.
  exists out;
    split;
    first exact: ew.
  move: cost;
    rewrite (costE _ _ eb ew.2.2.1) (costE _ _ ea wg) lee_fin.
  exact: (proj2 (complement_cost_order _ _ _ _)).
Qed.

(* PartialNormalization *)

Lemma state_le_scale (I : countType) (H : chsType) (a : R) (d e : I -> 'End(H)) :
  0 <= a -> state_le d e ->
  state_le (scale_state a d) (scale_state a e).
Proof.
move => a0 de i;
  rewrite /scale_state - subv_ge0 - scalerBr - psdlfE.
apply: psdlfZ;
  first by rewrite ler0c.
by rewrite psdlfE subv_ge0;
  exact: de.
Qed.

Section CouplingScale.
Context {I J : countType} {H K : chsType}.
Lemma partial_coupling_scale (a : R) (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(@default_tchsType H K)) :
  0 <= a -> a <= 1 -> partial_coupling 1 d e g ->
  partial_coupling a (scale_state a d) (scale_state a e)
  (scale_state a g).
Proof.
move => a0 a1 [_ [wd [we [wg [md [me [ml [mr defect]]]]]]]].
have wscale (T : countType) (V : chsType) (f : T -> 'End(V)) (wf : state_wf f) :
  state_wf (scale_state a f).
  apply: scale_state_wf => //;
  apply: (le_trans (ler_wpM2l a0 wf.2.2));
  by rewrite mulr1.
split;
  first exact: a0.
split;
  first exact: wscale wd.
split;
  first exact: wscale we.
split;
  first exact: wscale wg.
split;
  first by rewrite scale_state_mass//;
  apply: (le_trans (ler_wpM2l a0 md));
  rewrite mulr1.
split;
  first by rewrite scale_state_mass//;
  apply: (le_trans (ler_wpM2l a0 me));
  rewrite mulr1.
have [l r] := marginals_scale a wg.
split;
  first by rewrite l;
  exact: state_le_scale a0 ml.
split;
  first by rewrite r;
  exact: state_le_scale a0 mr.
rewrite !scale_state_mass//.
have h := ler_wpM2l a0 defect.
by move: h;
  rewrite !mulrDr mulr1.
Qed.
Lemma partial_enlarge (a : R) (d0 d : I -> 'End(H)) (e0 e : J -> 'End(K))
  (g : I * J -> 'End(@default_tchsType H K)) :
  partial_coupling a d0 e0 g -> state_wf d -> state_wf e ->
  state_le d0 d -> state_le e0 e ->
  (mass d - mass d0) + (mass e - mass e0) <= 1 - a ->
  partial_coupling 1 d e g.
Proof.
move => [_ [wd0 [we0 [wg [_ [_ [ml [mr defect]]]]]]]] wd we ld re residual.
split;
  first exact: ler01.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wg.
split;
  first exact: wd.2.2.
split;
  first exact: we.2.2.
split;
  first by move => i;
  exact: le_trans (ml i) (ld i).
split;
  first by move => j;
  exact: le_trans (mr j) (re j).
have h := lerD defect residual.
have el : (mass d0 + mass e0) +
  ((mass d - mass d0) + (mass e - mass e0)) =
  mass d + mass e by ring.
have er : (a + mass g) + (1 - a) = 1 + mass g by ring.
by move: h;
  rewrite el er.
Qed.
End CouplingScale.

Lemma run_mass_le c (d : @unary_state) :
  state_wf d -> mass (run c d) <= mass d.
Proof.
move => wd;
  have h := @apply_mass ((Countable.clone cmem _)) ((Countable.clone cmem _))
  Hq (@denote c) (state_of_wf wd).
rewrite - (lecR (mass (run c d)) (mass d)).
change ((mass (run c d))%:C <= (mass d)%:C).
have wl := run_preserves_state_statement c wd.
rewrite (raw_mass_norm wl.1 wl.2.1) (raw_mass_norm wd.1 wd.2.1).
by move: h;
  rewrite !mass_norm.
Qed.
Lemma run_mono c (d e : @unary_state) :
  state_wf d -> state_wf e -> state_le d e ->
  state_le (run c d) (run c e).
Proof.
move => wd we de t;
  rewrite /run /run_kernel /sum.
apply: lev_lim.
- exact: (norm_bounded_cvg (@columns_summable _ _ Hq (@denote c) (state_of_wf wd) t)).
- exact: (norm_bounded_cvg (@columns_summable _ _ Hq (@denote c) (state_of_wf we) t)).
- move => F;
    apply: lev_sum => i _.
  have cp := geso0_cp (vdistr_ge0 (s := @denote c (val i)) t).
  change (@denote c (val i) t (d (val i)) ⊑ @denote c (val i) t (e (val i))).
  rewrite (CPMap_BuildE cp).
  exact: cp_preserve_order (de (val i)).
Qed.
Lemma run_residual_mass c (d0 d : @unary_state) :
  state_wf d0 -> state_wf d -> state_le d0 d ->
  mass (run c d) - mass (run c d0) <=
  mass d - mass d0.
Proof.
move => w0 wd dd.
have wr := residual_wf wd w0 dd.
have eqd : (fun i => d0 i + (d i - d0 i)) = d by apply/funext => i;
  rewrite addrC subrK.
have h := run_mass_le c wr.
have er := @run_add c d0 (fun i => d i - d0 i) w0 wr.
rewrite eqd in er.
have wm := run_preserves_state_statement c w0.
have wn := run_preserves_state_statement c wr.
have mass := congr1 (@mass _ _) er.
rewrite (raw_mass_add wm.2.1 wn.2.1) in mass.
rewrite (raw_mass_difference w0.2.1 wd.2.1) in h.
by rewrite mass addrAC subrr add0r.
Qed.
Lemma admissible_partial_normalization P Q c1 c2 :
  valid_partial P c1 c2 Q -> forall d e g,
  partial_coupling 1 d e g ->
  exists out, partial_coupling 1 (run c1 d)
  (run c2 e) out /\
  (expect Q out <= expect P g)%E.
Proof.
move => [ap [aq v]] d e g pw.
have [_ [wd [we [wg [md [me [ml [mr defect]]]]]]]] := pw.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
have [massl massr] := @marginals_mass_statement _ _ Hq Hq g wg.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- exists (fun => 0);
    split.
  + have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
    have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
      exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
    have wdc := run_preserves_state_statement c1 wd.
    have wec := run_preserves_state_statement c2 we.
    split;
      first exact: ler01.
    split;
      first exact: wdc.
    split;
      first exact: wec.
    split;
      first exact: wz.
    split;
      first exact: wdc.2.2.
    split;
      first exact: wec.2.2.
    split;
      first by rewrite /left zl => i;
      rewrite - psdlfE;
      exact: wdc.1.
    split;
      first by rewrite /right zr => i;
      rewrite - psdlfE;
      exact: wec.1.
    rewrite mass_zero_state addr0.
    apply: (le_trans (lerD (run_mass_le c1 wd) (run_mass_le c2 we))).
    by move: defect;
      rewrite mz addr0.
  + by rewrite (raw_mass0 wg mz) /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have [out [po cost]] := v n nn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  pose out' := scale_state (mass g) out.
  have scaled := @partial_coupling_scale _ _ Hq Hq
    (mass g) _ _ out m0 wg.2.2 po.
  have [ln rn] := @marginals_scale _ _ Hq Hq (mass g) n nn.1.
  rewrite - (@run_scale c1 _ (mass g) (marginals_wf_statement nn.1).1)
    - (@run_scale c2 _ (mass g) (marginals_wf_statement nn.1).2) in scaled.
  change (partial_coupling (mass g)
    (run c1 (scale_state (mass g) (marginal_left n)))
    (run c2 (scale_state (mass g) (marginal_right n))) out') in scaled.
  rewrite - ln - rn back in scaled.
  have rd := run_residual_mass c1 wl wd ml.
  have re := run_residual_mass c2 wr we mr.
  rewrite massl in rd;
    rewrite massr in re.
  have residual : (mass (run c1 d) - mass (run c1 (left g))) +
    (mass (run c2 e) - mass (run c2 (right g))) <= 1 - mass g.
    apply: (le_trans (lerD rd re)).
    have h := lerD defect (lexx ( - (mass g + mass g))).
    have el : mass d + mass e + - (mass g + mass g) =
      (mass d - mass g) + (mass e - mass g) by ring.
    have er : (1 + mass g) + - (mass g + mass g) = 1 - mass g by ring.
    by move: h;
    rewrite el er.
  exists out';
    split.
  + exact: (partial_enlarge scaled (run_preserves_state_statement c1 wd) (run_preserves_state_statement c2 we)
      (run_mono c1 wl wd ml) (run_mono c2 wr we mr) residual).
  + have mE : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l mE cost.
    rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq po.2.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.

(* PartialMassValidity *)

Lemma partial_subnormalized_budget (P Q : @assertion) c1 c2 :
  valid_partial_nonnegative P c1 c2 Q -> forall g, state_wf g ->
  exists out, partial_coupling (mass g)
  (run c1 (left g)) (run c2 (right g)) out /\
  (expect Q out <= expect P g)%E.
Proof.
move => [np [nq [ap [aq v]]]] g wg.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
    exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
  have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq _ wz.
  rewrite zl zr in wl wr.
  exists (fun => 0);
    split.
  + rewrite mz gz /left /right zl zr !run_zero.
    split;
      first exact: lexx.
    split;
      first exact: wl.
    split;
      first exact: wr.
    split;
      first exact: wz.
    split;
      first by rewrite mass_zero_state.
    split;
      first by rewrite mass_zero_state.
    split;
      first by rewrite zl => i.
    split;
      first by rewrite zr => i.
    by rewrite !mass_zero_state add0r.
  + by rewrite gz /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have [out [po cost]] := v n nn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  pose out' := scale_state (mass g) out.
  have scaled := @partial_coupling_scale _ _ Hq Hq
    (mass g) _ _ out m0 wg.2.2 po.
  have [ln rn] := @marginals_scale _ _ Hq Hq (mass g) n nn.1.
  rewrite - (@run_scale c1 _ (mass g) (marginals_wf_statement nn.1).1)
    - (@run_scale c2 _ (mass g) (marginals_wf_statement nn.1).2) in scaled.
  change (partial_coupling (mass g)
    (run c1 (scale_state (mass g) (marginal_left n)))
    (run c2 (scale_state (mass g) (marginal_right n))) out') in scaled.
  rewrite - ln - rn back in scaled.
  exists out';
    split;
    first exact: scaled.
  have mE : (0 <= (mass g)%:E)%E by rewrite lee_fin.
  have h := lee_wpmul2l mE cost.
  rewrite - (@expect_state_scale _ _ (mass g) Q out m0 (admissible_nonnegative_statement nq) po.2.2.2.1)
    - (@expect_state_scale _ _ (mass g) P n m0 (admissible_nonnegative_statement np) nn.1) back in h.
  exact: h.
Qed.

(* ProductPartialExecution *)

Lemma qo_dual_top_bound {U : chsType} (F : 'SO(U)) : F \is cptn -> F^*o (\1 : 'End(U)) ⊑ \1.
Proof.
move => fc.
apply/lef_psdtr => X px.
rewrite - dualso_trlfEV !comp_lfun1l.
exact: (@qo_trlfE U U (@QOperation_Build U U F fc) X px).
Qed.

Section MatrixMarginal.
Context {H K : chsType}.
Let HK := @default_tchsType H K.
Lemma ptrace2_tenso_tni (E : 'SO(H)) (F : 'SO(K)) (X : 'End(HK)) :
  E \is cpmap -> F \is cptn -> X \is psdlf ->
  @ptracef2 H H K HK HK (tenso HK HK E F X) ⊑ E (@ptracef2 H H K HK HK X).
Proof.
move => ec fc px;
  apply/lef_psdtr => B pb.
have ed : E^*o \is cpmap by rewrite dualso_cpE.
have eb : 0%:VF ⊑ E^*o B := cp_ge0 (CPMap_Build ed) (psdlf_ge0 pb).
have fb := qo_dual_top_bound fc.
have ord : tensor_op (E^*o B) (F^*o (\1 : 'End(K))) ⊑
            tensor_op (E^*o B) (\1 : 'End(K)).
  rewrite - subv_ge0 - tenfBr.
  apply: tenf_ge0;
  first exact: eb.
  by rewrite subv_ge0.
have tr := (lef_psdtr _ _ ord) X px.
rewrite [leLHS]lftraceC [leRHS]lftraceC.
rewrite - (@left_pair H K B (tenso HK HK E F X))
  dualso_trlfEV dualso_tens
  tenso_apply ?dualso_trlfEV - (@left_pair H K (E^*o B) X).
exact: tr.
Qed.
Lemma ptrace1_tenso_tni (E : 'SO(H)) (F : 'SO(K)) (X : 'End(HK)) :
  E \is cptn -> F \is cpmap -> X \is psdlf ->
  @ptracef1 H K K HK HK (tenso HK HK E F X) ⊑ F (@ptracef1 H K K HK HK X).
Proof.
move => ec fc px;
  apply/lef_psdtr => B pb.
have fd : F^*o \is cpmap by rewrite dualso_cpE.
have fb : 0%:VF ⊑ F^*o B := cp_ge0 (CPMap_Build fd) (psdlf_ge0 pb).
have eb : E^*o (\1 : 'End(H)) ⊑ \1.
  exact: (@qo_dual_top_bound H E ec).
have ord : tensor_op (E^*o (\1 : 'End(H))) (F^*o B) ⊑
            tensor_op (\1 : 'End(H)) (F^*o B).
  rewrite - subv_ge0 - tenfBl.
  apply: tenf_ge0;
  last exact: fb.
  by rewrite subv_ge0.
have tr := (lef_psdtr _ _ ord) X px.
rewrite [leLHS]lftraceC [leRHS]lftraceC.
rewrite - (@right_pair H K B (tenso HK HK E F X))
  dualso_trlfEV dualso_tens
  tenso_apply ?dualso_trlfEV - (@right_pair H K (F^*o B) X).
exact: tr.
Qed.
End MatrixMarginal.

Lemma positive_sum_mono {I : countType}{U : chsType} (f g : I -> 'End(U)) :
  summable f -> summable g -> (forall i, f i ⊑ g i) -> sum f ⊑ sum g.
Proof.
move => sf sg fg;
  rewrite - subv_ge0.
have sd : summable (fun i => g i - f i) := summablefP (Summable.build sg - Summable.build sf).
have pos i : g i - f i \is psdlf by rewrite psdlfE subv_ge0;
  exact: fg.
have p := raw_positive_sum pos sd.
change (is_true (0%:VF ⊑ sum (Summable.build sg - Summable.build sf))) in p.
by rewrite summable_sumB in p.
Qed.
Lemma qo_contract {U : chsType}(E : 'SO(U))(X : 'End(U)) :
  E \is cptn -> `|E X| <= `|X|.
Proof.
move => ec;
  apply: (le_trans (itnormP E X)).
by rewrite - [leRHS]mul1r;
  apply: ler_wpM2r;
  [exact: normr_ge0|exact: itnorm_qoP].
Qed.

Section RowMarginal.
Context {J : countType}{H K : chsType}.
Let HK := @default_tchsType H K.
Lemma product_row_ptrace2_le (E : 'SO(H))(F : {vdistr J -> 'SO(K)})(X : 'End(HK)) :
  E \is cpmap -> X \is psdlf ->
  sum (fun j => @ptracef2 H H K HK HK (tenso HK HK E (F j) X)) ⊑
  E (@ptracef2 H H K HK HK X).
Proof.
move => ec px.
have eqs : sum (fun j => @ptracef2 H H K HK HK (tenso HK HK E (F j) X)) =
  @ptracef2 H H K HK HK (tenso HK HK E (sum F) X).
  symmetry;
  apply: (cvg_linearP_sum (f := fun G : 'SO(K) => @ptracef2 H H K HK HK (tenso HK HK E G X))).
- move => a x y;
    rewrite (@tensoPr H H K K HK HK E a x y).
    rewrite (@add_soE HK HK (a *: tenso HK HK E x)(tenso HK HK E y) X).
    rewrite (@scale_soE HK HK a (tenso HK HK E x) X).
    exact: (@ptracef2_linear H H K HK HK a (tenso HK HK E x X)(tenso HK HK E y X)).
- exact: summable_cvg.
  rewrite eqs;
    exact: (ptrace2_tenso_tni ec (@sum_dso_cptn J K K F) px).
Qed.
Lemma product_row_ptrace1_le (E : {vdistr J -> 'SO(H)})(F : 'SO(K))(X : 'End(HK)) :
  F \is cpmap -> X \is psdlf ->
  sum (fun j => @ptracef1 H K K HK HK (tenso HK HK (E j) F X)) ⊑
  F (@ptracef1 H K K HK HK X).
Proof.
move => fc px.
have eqs : sum (fun j => @ptracef1 H K K HK HK (tenso HK HK (E j) F X)) =
  @ptracef1 H K K HK HK (tenso HK HK (sum E) F X).
  symmetry;
  apply: (cvg_linearP_sum (f := fun G : 'SO(H) => @ptracef1 H K K HK HK (tenso HK HK G F X))).
- move => a x y;
    rewrite (@tensoPl H H K K HK HK F a x y).
    rewrite (@add_soE HK HK (a *: tenso HK HK x F)(tenso HK HK y F) X).
    rewrite (@scale_soE HK HK a (tenso HK HK x F) X).
    exact: (@ptracef1_linear H K K HK HK a (tenso HK HK x F X)(tenso HK HK y F X)).
- exact: summable_cvg.
  rewrite eqs;
    exact: (ptrace1_tenso_tni (@sum_dso_cptn J H H E) fc px).
Qed.
End RowMarginal.

Section MarginalRun.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable(c1 c2 : command)(g : joint_state).
Hypothesis wg : state_wf g.
Let k := @joint_kernel c1 c2.
Let d := state_of_wf wg.
Let out := apply k d.
Lemma product_run_left_le : state_le (marginal_left out)
  (run c1 (left g)).
Proof.
move => u.
change (sum (fun v => @ptracef2 H H H HK HK (sum (fun st => k st (u, v)(g st)))) ⊑
  run c1 (left g) u).
have swap v : @ptracef2 H H H HK HK (sum (fun st => k st (u, v)(g st))) =
  sum (fun st => @ptracef2 H H H HK HK (k st (u, v)(g st))).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (u, v)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (@productExecution_left_rectangle c1 c2 g wg u)).
pose rhs (st : S * S) := (@denote c1 st.1 u)(@ptracef2 H H H HK HK (g st)).
have sr : summable rhs.
  apply: (summable_norm_dom (left_map_summable wg.1 wg.2.1)) => st.
  apply: qo_contract;
  exact: (@dso_cptn S H H (@denote c1 st.1) u).
have sl : summable (fun st : S * S => sum (fun v => @ptracef2 H H H HK HK (k st (u, v)(g st)))).
  exact: (pseries_ubounded_cvg (@productExecution_left_rectangle c1 c2 g wg u)).2.2.1.
have row (st : S * S) : sum (fun v => @ptracef2 H H H HK HK (k st (u, v)(g st))) ⊑ rhs st.
  case: st => s t;
  rewrite /rhs /k /joint_kernel.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace2_le S H H (@denote c1 s u)
  (@denote c2 t) (g (s, t))
  (@cptn_cpmap H H _ (@dso_cptn S H H (@denote c1 s) u)) (wg.1(s, t))).
have bound := positive_sum_mono sl sr row.
suff er : sum rhs = run c1 (left g) u by rewrite - er;
  exact: bound.
rewrite (sum_curry sr).
apply: eq_sum => s.
change (sum (fun t => (@denote c1 s u)(@ptracef2 H H H HK HK (g (s, t)))) =
  (@denote c1 s u)(sum (fun t => @ptracef2 H H H HK HK (g (s, t))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 s).
Qed.
Lemma product_run_right_le : state_le (marginal_right out)
  (run c2 (right g)).
Proof.
move => u.
change (sum (fun v => @ptracef1 H H H HK HK (sum (fun st => k st (v, u)(g st)))) ⊑
  run c2 (right g) u).
have swap v : @ptracef1 H H H HK HK (sum (fun st => k st (v, u)(g st))) =
  sum (fun st => @ptracef1 H H H HK HK (k st (v, u)(g st))).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (v, u)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (@productExecution_right_rectangle c1 c2 g wg u)).
pose rhs (st : S * S) := (@denote c2 st.2 u)(@ptracef1 H H H HK HK (g st)).
have sr : summable rhs.
  apply: (summable_norm_dom (right_map_summable wg.1 wg.2.1)) => st.
  apply: qo_contract;
  exact: (@dso_cptn S H H (@denote c2 st.2) u).
have sl : summable (fun st : S * S => sum (fun v => @ptracef1 H H H HK HK (k st (v, u)(g st)))).
  exact: (pseries_ubounded_cvg (@productExecution_right_rectangle c1 c2 g wg u)).2.2.1.
have row (st : S * S) : sum (fun v => @ptracef1 H H H HK HK (k st (v, u)(g st))) ⊑ rhs st.
  case: st => s t;
  rewrite /rhs /k /joint_kernel.
  under eq_sum do rewrite product_kernelE.
  exact: (@product_row_ptrace1_le S H H (@denote c1 s)
  (@denote c2 t u) (g (s, t))
  (@cptn_cpmap H H _ (@dso_cptn S H H (@denote c2 t) u)) (wg.1(s, t))).
have bound := positive_sum_mono sl sr row.
suff er : sum rhs = run c2 (right g) u by rewrite - er;
  exact: bound.
rewrite (sum_curry_swap sr).
apply: eq_sum => s.
change (sum (fun t => (@denote c2 s u)(@ptracef1 H H H HK HK (g (t, s)))) =
  (@denote c2 s u)(sum (fun t => @ptracef1 H H H HK HK (g (t, s))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRun.

Lemma wp_top_row {I J : choiceType}{U : chsType}(k : semType I J U U) i :
  (semantics.wp k semantic_top i : 'End(U)) = (sum (k i))^*o (\1 : 'End(U)).
Proof.
rewrite wpE;
  symmetry.
apply: (cvg_linearP_sum (f := fun E : 'SO(U) => E^*o(\1 : 'End(U)))).
- by move => a x y;
    rewrite linearP/= !soE.
- exact: summable_cvg.
Qed.
Lemma effect_embed_bounded {I : countType}{U : chsType}(A : I -> 'FO(U)) :
  bounded (assertion.embed (fun i => (A i : 'End(U)))).
Proof.
split;
  first by move => i;
  split;
  [exact: is_hermlf|].
exists 1;
  split;
  first exact: ler01.
move => i;
  rewrite rmorph1 scale1r scaleN1r;
  split;
  last exact: obsf_le1.
apply: (le_trans (y := 0%:VF));
  last exact: obsf_ge0.
by rewrite - [0%:VF]oppr0 levN2;
  exact: lef01.
Qed.
Lemma effect_tensor_defect {U V : chsType}(A : 'FO(U))(B : 'FO(V)) :
  tensor_op (A : 'End(U)) (\1 : 'End(V)) +
  tensor_op (\1 : 'End(U)) (B : 'End(V)) ⊑
  (\1 : 'End(@default_tchsType U V)) + tensor_op (A : 'End(U))(B : 'End(V)).
Proof.
have aa : 0%:VF ⊑ (\1 : 'End(U)) - (A : 'End(U)) by rewrite subv_ge0;
  exact: obsf_le1.
have bb : 0%:VF ⊑ (\1 : 'End(V)) - (B : 'End(V)) by rewrite subv_ge0;
  exact: obsf_le1.
have h : 0%:VF ⊑ tensor_op ((\1 : 'End(U)) - (A : 'End(U))) ((\1 : 'End(V)) - (B : 'End(V))).
  exact: tenf_ge0 aa bb.
have heq : tensor_op ((\1 : 'End(U)) - (A : 'End(U))) ((\1 : 'End(V)) - (B : 'End(V))) =
  (\1 : 'End(@default_tchsType U V)) + tensor_op (A : 'End(U))(B : 'End(V)) -
  (tensor_op (A : 'End(U))(\1 : 'End(V)) + tensor_op (\1 : 'End(U))(B : 'End(V))).
  rewrite tenfBl !tenfBr tenf11 opprB opprD !addrA.
  by rewrite (addrAC (\1 : 'End(@default_tchsType U V))
  ( - tensor_op (\1 : 'End(U))(B : 'End(V)))
  (tensor_op (A : 'End(U))(B : 'End(V))))
  (addrAC ((\1 : 'End(@default_tchsType U V)) + tensor_op (A : 'End(U))(B : 'End(V)))
  ( - tensor_op (\1 : 'End(U))(B : 'End(V)))
  ( - tensor_op (A : 'End(U))(\1 : 'End(V)))).
by rewrite - subv_ge0 - heq.
Qed.

Section MassDefect.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variables (c1 c2 : command)(g : joint_state).
Hypothesis wg : state_wf g.
Let k1 := @denote c1.
Let k2 := @denote c2.
Let k := @joint_kernel c1 c2.
Let E := semantics.wp k1 semantic_top.
Let F := semantics.wp k2 semantic_top.
Let G := semantics.wp k semantic_top.
Let d := state_of_wf wg.
Lemma joint_top_effect (st : S * S) : (G st : 'End(HK)) =
  tensor_op (E st.1 : 'End(H))(F st.2 : 'End(H)).
Proof.
rewrite /G /E /F !wp_top_row.
change ((sum (@product_vdistr S S H H (k1 st.1)(k2 st.2)))^*o(\1 : 'End(HK)) =
  tensor_op ((sum (k1 st.1))^*o(\1 : 'End(H)))((sum (k2 st.2))^*o(\1 : 'End(H)))).
rewrite /product_vdistr /= product_row_sum dualso_tens - tenf11 tenso_apply.
by [].
Qed.
Lemma product_run_mass_defect :
  mass (run c1 (left g)) +
  mass (run c2 (right g)) <=
  mass g + mass (joint_run c1 c2 g).
Proof.
have[wl wr] := @marginals_wf_statement S S H H g wg.
pose dl := state_of_wf wl;
  pose dr := state_of_wf wr.
have mm1 : (mass (run c1 (left g)))%:C = effect_expect E dl.
  change ((mass (apply k1 dl))%:C = effect_expect E dl).
  by rewrite raw_native_mass kernel_mass_wp.
have mm2 : (mass (run c2 (right g)))%:C = effect_expect F dr.
  change ((mass (apply k2 dr))%:C = effect_expect F dr).
  by rewrite raw_native_mass kernel_mass_wp.
have mmg : (mass (joint_run c1 c2 g))%:C = effect_expect G d.
  change ((mass (apply k d))%:C = effect_expect G d).
  by rewrite raw_native_mass kernel_mass_wp.
have se := effect_embed_bounded E;
  have sf := effect_embed_bounded F.
have sa := bounded_trace_summable (@split_bounded S S H H _ _ se sf) wg.1 wg.2.1.
have st := trace_family_summable wg.1 wg.2.1.
have sg := expect_summable G d.
have sumineq : sum (fun ij => \Tr(raw_split (fun i => (E i : 'End(H)))(fun i => (F i : 'End(H))) ij \o g ij)) <=
  sum (Summable.build st + Summable.build sg).
  apply: summable_sum_le;
  [exact: sa|exact: summablefP|].
  move => ij;
  change (\Tr(raw_split (fun i => (E i : 'End(H)))(fun i => (F i : 'End(H))) ij \o g ij) <=
  \Tr(g ij) + \Tr(G ij \o g ij)).
  have oo : raw_split (fun i => (E i : 'End(H)))(fun i => (F i : 'End(H))) ij ⊑ (\1 : 'End(HK)) + (G ij : 'End(HK)).
    rewrite /raw_split joint_top_effect;
    exact: effect_tensor_defect.
  have tr := (lef_psdtr _ _ oo)(g ij)(wg.1 ij).
  have trsum : \Tr(((\1 : 'End(HK)) + (G ij : 'End(HK))) \o g ij) = \Tr(g ij) + \Tr(G ij \o g ij).
    by rewrite comp_lfunDl comp_lfun1l linearD.
  rewrite - trsum;
  exact: tr.
rewrite summable_sumD (@split_trace_pairing S S H H _ _ g se sf wg) in sumineq.
change (is_true (effect_expect E dl + effect_expect F dr <= cqstate.mass d + effect_expect G d)) in sumineq.
move: sumineq;
  rewrite - mm1 - mm2 - mmg - raw_native_mass - !rmorphD.
by rewrite lecR.
Qed.
End MassDefect.

Lemma joint_run_partial_witness (c1 c2 : command)(g : joint_state) :
  normalized g -> partial_witness c1 c2 g (joint_run c1 c2 g).
Proof.
move => ng;
  have[wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
have w1 := @run_preserves_state_statement c1 _ wl.
have w2 := @run_preserves_state_statement c2 _ wr.
have wo := @joint_run_wf c1 c2 g ng.1.
split;
  first exact: ler01.
split;
  first exact: w1.
split;
  first exact: w2.
split;
  first exact: wo.
split;
  first exact: w1.2.2.
split;
  first exact: w2.2.2.
split;
  first exact: (@product_run_left_le c1 c2 g ng.1).
split;
  first exact: (@product_run_right_le c1 c2 g ng.1).
by move: (@product_run_mass_defect c1 c2 g ng.1);
  rewrite ng.2.
Qed.

(* ProjectiveCost *)

Lemma projection_zero_trace (H : chsType) (D : 'FP(H)) (rho : 'End(H)) :
  rho \is psdlf ->
  (Re (\Tr ((\1 - (D : 'End(H))) \o rho)) = 0 <-> D \o rho \o D = rho).
Proof.
exact: (@projector_complement_trace_zero H D rho).
Qed.
Lemma projective_complement_zero (I : countType) (H : chsType)
  (D : I -> 'FP(H)) (g : I -> 'End(H)) : state_wf g ->
  (assertion.expect (assertion.embed (fun i => \1 - (D i : 'End(H)))) g = 0%E <->
  forall i, D i \o g i \o D i = g i).
Proof.
move => wg.
have ef i : \1 - (D i : 'End(H)) \is obslf := cplmt_obs (D i).
have np := (effect_cost ef).1.
rewrite (expect_nonnegative_sum np wg).
have nn i : (0 <= block_expect (assertion.embed (fun j => (\1 - (D j : 'End(H)))%R) i) (g i))%E.
  exact: block_expect_nonnegative (np.2 i) (wg.1 i).
rewrite (positive_esum_eq0 nn);
  split => h i.
- apply/(proj1 (@projection_zero_trace H (D i) (g i) (wg.1 i))).
  have hi := h i;
    move: hi;
    rewrite /assertion.embed block_embed_expect.
  move => ee;
    exact: EFin_inj ee.
- have hi := proj2 (@projection_zero_trace H (D i) (g i) (wg.1 i)) (h i).
  by rewrite /assertion.embed block_embed_expect hi.
Qed.

(* On unsupported inputs the pre-cost is infinite and an arbitrary partial
   witness suffices. On supported inputs use the exact supported witness. *)
Lemma projective_to_partial_statement :
  forall X Y c1 c2,
  projective_valid X c1 c2 Y ->
  valid_partial (projective X) c1 c2 (projective Y).
Proof.
move => X Y c1 c2 valid.
split; first exact: admissible_nonnegative_statement (projective_admissible_statement X).
split; first exact: admissible_nonnegative_statement (projective_admissible_statement Y).
move => g ng.
have [prezero | preinf] := @projective_expect_cases _ _ X g ng.1.
- have sx := (proj1 (@projective_zero_statement _ _ X g ng.1)) prezero.
  have [out [ew sy]] := valid g ng.1 sx.
  exists out; split; first exact: exact_is_partial ew.
  by rewrite /expect ((proj2 (@projective_zero_statement _ _ Y out ew.2.2.1)) sy) prezero.
- exists (joint_run c1 c2 g); split; first exact: joint_run_partial_witness ng.
  by rewrite /expect preinf leey.
Qed.

(* LICS 2025 Thm. VII.6 uses the finite complementary post-projector. *)
Lemma projective_embedding_statement :
  forall X Y c1 c2,
  ast c1 -> ast c2 ->
  (projective_valid X c1 c2 Y <->
    valid_partial_nonnegative (projective X) c1 c2
      (embed (fun st => \1 - (Y st : 'End(Hjoint))))).
Proof.
move => X Y c1 c2 ac1 ac2.
have ef st : (\1 - (Y st : 'End(Hjoint))) \is obslf := cplmt_obs (Y st).
have nq := (effect_cost ef).1.
have np := projective_admissible_statement X.
split.
- move => v;
    split;
    first exact: np.
  split;
    first exact: nq.
  split;
    first exact: admissible_nonnegative_statement np.
  split;
    first exact: admissible_nonnegative_statement nq.
  move => g ng;
    have [zero|inf] := @projective_expect_cases _ _ X g ng.1.
  + have sx := proj1 (@projective_zero_statement _ _ X g ng.1) zero.
    have [out [ew sy]] := v g ng.1 sx.
    exists out;
      split.
    * have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
      exact: (proj2 (@partial_exact_normalized_statement _ _ Hq Hq _ _ out
        (run_normalized ac1 nl) (run_normalized ac2 nr)) ew).
    * by rewrite /expect (proj2 (@projective_complement_zero _ _ Y out ew.2.2.1) sy) zero.
  + exists (joint_run c1 c2 g);
      split.
    * have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
      exact: (proj2 (@partial_exact_normalized_statement _ _ Hq Hq _ _ _
        (run_normalized ac1 nl) (run_normalized ac2 nr))
        (@joint_run_witness_statement c1 c2 g ac1 ac2 ng)).
    * by rewrite /expect inf leey.
- move => vp;
    have ex := proj2 (@ast_exact_partial_statement _ _ c1 c2 np nq ac1 ac2) vp.2.2.
  move => g wg sx;
    have [out [ew cost]] := @exact_subnormalized _ _ c1 c2 ex g wg.
  exists out;
    split;
    first exact: ew.
  apply/(proj1 (@projective_complement_zero _ _ Y out ew.2.2.1)).
  have zx := proj2 (@projective_zero_statement _ _ X g wg) sx.
  have nn := expect_nonnegative_statement nq ew.2.2.1.
  apply/eqP;
    rewrite eq_le nn andbT.
  by move: cost;
    rewrite /expect zx.
Qed.
Lemma rqpd_projective_implication_statement :
  forall (X Y : projective_assertion) c1 c2,
  valid_rqpd (fun st => (X st : 'End(Hjoint))) c1 c2 (fun st => (Y st : 'End(Hjoint))) ->
  projective_valid X c1 c2 Y.
Proof.
move => X Y c1 c2 [ex [ey v]].
move => g wg sx;
  have [out [ew cost]] := v g wg.
exists out;
  split;
  first exact: ew.
apply/(proj1 (@projective_complement_zero _ _ Y out ew.2.2.1)).
have cr := @complement_reward _ _ (fun st => (Y st : 'End(Hjoint))) out ey ew.2.2.1.
have bound : (expect (embed (fun st => (\1 - (Y st : 'End(Hjoint)))%R)) out <= 0)%E.
  have wgX : reward_expect (fun st => (X st : 'End(Hjoint))) g = mass g.
  rewrite /reward_expect /mass /raw_mass.
  congr Re;
  apply: eq_sum => st.
  have da : X st \o g st = g st by rewrite - (sx st) !comp_lfunA projf_idem.
  by rewrite da.
  rewrite /expect (bounded_expect_statement (effect_cost (complement_effect ey)).2 ew.2.2.1) cr.
  rewrite lee_fin.
  have h := cost;
  rewrite wgX in h.
  have hh := proj1 (@complement_cost_order
    (mass g) (reward_expect (fun st => (Y st : 'End(Hjoint))) out)
    (mass g) (mass out)) h.
  by move: hh;
  rewrite subrr.
have nn := expect_nonnegative_statement (effect_cost (complement_effect ey)).1 ew.2.2.1.
apply/eqP;
  by rewrite eq_le bound nn.
Qed.

(* RawStateAlgebra *)

Section RawStateAlgebra.

Local Notation restrict_state := coupling.mask (only parsing).
Lemma restrict_positive (I : countType) (H : chsType) (b : I -> bool)
  (rho : I -> 'End(H)) : (forall i, rho i \is psdlf) ->
  forall i, restrict_state b rho i \is psdlf.
Proof.
exact: mask_positive.
Qed.

Lemma validity_restrict_summable (I : countType) (H : chsType) (b : I -> bool)
  (rho : I -> 'End(H)) : summable rho -> summable (restrict_state b rho).
Proof.
exact: coupling.mask_summable.
Qed.

Lemma restrict_mass_le (I : countType) (H : chsType) (b : I -> bool)
  (rho : I -> 'End(H)) : (forall i, rho i \is psdlf) -> summable rho ->
  raw_mass (restrict_state b rho) <= raw_mass rho.
Proof.
move => pr sr;
  rewrite /raw_mass.
have h := @summable_sum_le I (fun i => \Tr(restrict_state b rho i)) (fun i => \Tr(rho i))
  (trace_summable (validity_restrict_summable b sr)) (trace_summable sr).
have hl : forall i, \Tr(restrict_state b rho i) <= \Tr(rho i).
  move => i;
  apply: lef_trlf;
  rewrite /restrict_state;
  case: (b i) => //.
  by rewrite - psdlfE;
  exact: pr.
move: (h hl);
  by rewrite lecE/= => /andP[_].
Qed.
Lemma restrict_wf (I : countType) (H : chsType) (b : I -> bool)
  (rho : I -> 'End(H)) : state_wf rho -> state_wf (restrict_state b rho).
Proof.
exact: mask_wf.
Qed.

Lemma restrict_complement (I : countType) (H : chsType) (b : I -> bool)
  (rho : I -> 'End(H)) :
  (fun i => restrict_state b rho i + restrict_state (fun j => ~~b j) rho i) = rho.
Proof.
apply/funext => i;
  rewrite /restrict_state;
  by case: (b i);
  rewrite /= ?addr0 ?add0r.
Qed.

Lemma block_expect_add_state (H : chsType) (A : block H) (rho sigma : 'End(H)) :
  block_nonnegative A -> rho \is psdlf -> sigma \is psdlf ->
  block_expect A (rho + sigma) = (block_expect A rho + block_expect A sigma)%E.
Proof.
move => pa pr ps.
have pf : forall b : bool, (if b then rho else sigma) \is psdlf.
  by case => //.
have h := @block_expect_positive_finsum bool H A (fun b => if b then rho else sigma) pa pf.
by rewrite !big_bool/= in h.
Qed.

Lemma expect_add_state_positive (I : countType) (H : chsType)
  (P : assertion.assertion I H) (rho sigma : I -> 'End(H)) :
  nonnegative P -> (forall i, rho i \is psdlf) -> (forall i, sigma i \is psdlf) ->
  summable rho -> summable sigma ->
  assertion.expect P (fun i => rho i + sigma i) = (assertion.expect P rho + assertion.expect P sigma)%E.
Proof.
move => np pr ps sr ss.
have pa : forall i, rho i + sigma i \is psdlf.
  move => i;
  exact: psdlfD (pr i) (ps i).
rewrite (expect_nonnegative_raw np pa (summable_funD sr ss))
  (expect_nonnegative_raw np pr sr) (expect_nonnegative_raw np ps ss).
under eq_fun do rewrite (block_expect_add_state (conj (np.1 _) (np.2 _)) (pr _) (ps _)).
apply: positive_esum_add => i;
  exact: block_expect_nonnegative (np.2 i) (pr i) || exact: block_expect_nonnegative (np.2 i) (ps i).
Qed.

Lemma expect_add_state (I : countType) (H : chsType)
  (P : assertion.assertion I H) (rho sigma : I -> 'End(H)) :
  admissible P -> (forall i, rho i \is psdlf) -> (forall i, sigma i \is psdlf) ->
  summable rho -> summable sigma ->
  assertion.expect P (fun i => rho i + sigma i) = (assertion.expect P rho + assertion.expect P sigma)%E.
Proof.
move => ap pr ps sr ss.
pose m := chosen_lower_bound P;
  pose P0 := shift ( - m) P.
have np : nonnegative P0.
  split;
  first exact: (shift_admissible_statement ( - m) ap).1.
  move => i;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP ap i).
have hc : shift m P0 = P.
  by apply/funext => i;
  rewrite /P0 /shift block_shift_add addrN block_shift0.
have pa : forall i, rho i + sigma i \is psdlf by move => i;
  exact: psdlfD (pr i) (ps i).
rewrite - hc (expect_shift_raw m (admissible_nonnegative_statement np) pa (summable_funD sr ss))
  (expect_shift_raw m (admissible_nonnegative_statement np) pr sr)
  (expect_shift_raw m (admissible_nonnegative_statement np) ps ss)
  (expect_add_state_positive np pr ps sr ss) (raw_mass_add sr ss) mulrDr EFinD.
by rewrite addeACA.
Qed.

End RawStateAlgebra.

(* RealSeries *)

Section Series.
Context {I : countType}.
Lemma summable_dom (f g : I -> R) : summable g -> (forall i, 0 <= f i) -> (forall i, f i <= g i) -> summable f.
Proof.
move => sg f0 fg;
  have [M M0 b] := summable_bounded (Summable.build sg).
apply/summableW;
  exists M => A.
apply: (le_trans (y := psum (fun i => `|g i|) A));
  last exact: b.
rewrite /psum;
  apply: ler_sum => i _;
  rewrite /normf ger0_norm//.
exact: le_trans (fg _) (ler_norm _).
Qed.
End Series.

(* RewardConvex *)

Lemma effect_convex (O : finType) (I : countType) (H : chsType)
  (w : O -> R) (A : O -> I -> 'End(H)) :
  (forall o, 0 <= w o) -> \sum_o w o = 1 ->
  (forall o i, A o i \is obslf) -> forall i, (\sum_o (w o)%:C *: A o i) \is obslf.
Proof.
move => w0 sw ea i;
  rewrite obslfE;
  apply/andP;
  split.
- apply: sumv_ge0 => o _;
    apply: scalev_ge0;
    first by rewrite lecR.
  exact: obsf_ge0 (ObsLf_Build (ea o i)).
- have upper : (\sum_o (w o)%:C *: A o i) ⊑ (\sum_o (w o)%:C *: (\1 : 'End(H))).
    apply: lev_sum => o _;
    apply: lev_wpscale2l;
    first by rewrite lecR.
    exact: obsf_le1 (ObsLf_Build (ea o i)).
  by move: upper;
    rewrite - scaler_suml - rmorph_sum sw rmorph1 scale1r.
Qed.
Lemma reward_observable_finite (O : finType) (I : countType) (H : chsType)
  (w : O -> R) (A : O -> I -> 'End(H)) (g : I -> 'End(H)) :
  (forall o i, A o i \is obslf) -> state_wf g ->
  Re (sum (fun i => \Tr ((\sum_o (w o)%:C *: A o i) \o g i))) =
  \sum_o w o * Re (sum (fun i => \Tr (A o i \o g i))).
Proof.
move => ea wg.
have ss o := bounded_trace_summable (effect_cost (ea o)).2 wg.1 wg.2.1.
have ee : (fun i => \Tr ((\sum_o (w o)%:C *: A o i) \o g i)) =
  (fun i => \sum_o (w o)%:C * \Tr (A o i \o g i)).
  by apply/funext => i;
  rewrite linear_suml/= linear_sum/=;
  apply: eq_bigr => o _;
  rewrite - comp_lfunZl linearZ.
rewrite ee (raw_sum_finite (fun o => summable_funZ (w o)%:C (ss o))) raddf_sum.
apply: eq_bigr => o _.
have zz : sum (fun i => (w o)%:C * \Tr (A o i \o g i)) = (w o)%:C * sum (fun i => \Tr (A o i \o g i)).
  change (sum ((w o)%:C *: Summable.build (ss o)) = (w o)%:C * sum (Summable.build (ss o))).
  exact: summable_sumZ.
by rewrite zz;
  case: (sum (fun i => \Tr(A o i \o g i))) => u v /=;
  rewrite mul0r subr0.
Qed.

(* SamplingGlobalMarginals *)

Section MarginalRun.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (k1 k2 : semType S S H H) (g : joint_state).
Hypothesis wg : state_wf g.
Variable k : semType (S * S)%type (S * S)%type HK HK.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef2 H H H HK HK (k st uv (g st)).
Lemma samplingGlobalMarginals_left_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_left_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma samplingGlobalMarginals_left_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?samplingGlobalMarginals_left_term_positive// /term - trlf_ptrace2f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma samplingGlobalMarginals_left_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (u, v)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in [fset u], j in T]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect psum1.
  by apply: ler_sum => v _;
    rewrite samplingGlobalMarginals_left_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in [fset u], j in T]%fset).
Qed.
Hypothesis row_left : forall st u (rho : 'End(HK)), rho \is psdlf ->
  sum (fun v => @ptracef2 H H H HK HK (k st (u, v)rho)) = k1 st.1 u (@ptracef2 H H H HK HK rho).
Lemma coupled_apply_left :
  @marginal_left S S H H out = run_kernel (fun s t => k1 s t) (left g).
Proof.
apply/funext => u.
change (sum (fun v => @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st)))) = run_kernel (fun s t => k1 s t) (left g) u).
have swap v : @ptracef2 H H H HK HK (sum (fun st => k st (u, v) (g st))) =
  sum (fun st => term st (u, v)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (u, v)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (samplingGlobalMarginals_left_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (u, v)) =
  (k1 st.1 u) (@ptracef2 H H H HK HK (g st)).
  exact: (row_left st u (wg.1 st)).
have sf : summable (fun st : S * S => (k1 st.1 u) (@ptracef2 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (samplingGlobalMarginals_left_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (k1 st.1 u) (@ptracef2 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (u, v))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry sf).
apply: eq_sum => s.
change (sum (fun t => (k1 s u) (@ptracef2 H H H HK HK (g (s, t)))) =
  (k1 s u) (sum (fun t => @ptracef2 H H H HK HK (g (s, t))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRun.

Section MarginalRunRight.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Variable (k1 k2 : semType S S H H) (g : joint_state).
Hypothesis wg : state_wf g.
Variable k : semType (S * S)%type (S * S)%type HK HK.
Let d := state_of_wf wg.
Let out := apply k d.
Let term (st : S * S) (uv : S * S) := @ptracef1 H H H HK HK (k st uv (g st)).
Lemma samplingGlobalMarginals_right_term_positive st uv : term st uv \is psdlf.
Proof.
apply: ptrace_right_positive;
  rewrite psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma samplingGlobalMarginals_right_term_norm st uv : `|term st uv| = `|k st uv (g st)|.
Proof.
rewrite psd_trfnorm ?samplingGlobalMarginals_right_term_positive// /term - trlf_ptrace1f.
rewrite psd_trfnorm// psdlfE.
exact: (@branch_positive _ _ HK k d st uv).
Qed.
Lemma samplingGlobalMarginals_right_rectangle u : exists B, forall A T,
  psum (fun st => psum (fun v => `|term st (v, u)|) T) A <= B.
Proof.
exists `|d : {summable (S * S)%type -> 'End(HK)}| => A T.
apply: (le_trans (y := psum (fun st => psum (fun uv => `|k st uv (g st)|)
  [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset) A)).
- apply: ler_sum => st _;
    rewrite psum_rect.
  by apply: ler_sum => v _;
    rewrite psum1 samplingGlobalMarginals_right_term_norm.
- exact: (@rectangle_bound _ _ HK k d A [fset ((i, j) : S * S) | i in T, j in [fset u]]%fset).
Qed.
Hypothesis row_right : forall st u (rho : 'End(HK)), rho \is psdlf ->
  sum (fun v => @ptracef1 H H H HK HK (k st (v, u)rho)) = k2 st.2 u (@ptracef1 H H H HK HK rho).
Lemma coupled_apply_right :
  @marginal_right S S H H out = run_kernel (fun s t => k2 s t) (right g).
Proof.
apply/funext => u.
change (sum (fun v => @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st)))) = run_kernel (fun s t => k2 s t) (right g) u).
have swap v : @ptracef1 H H H HK HK (sum (fun st => k st (v, u) (g st))) =
  sum (fun st => term st (v, u)).
  apply: cvg_linearP_sum;
  first exact: linearP.
  apply: norm_bounded_cvg;
  exact: (@columns_summable _ _ HK k d (v, u)).
under eq_sum do rewrite swap.
rewrite - (pseries2_exchange_lim (samplingGlobalMarginals_right_rectangle u)).

have rowE (st : S * S) : sum (fun v => term st (v, u)) =
  (k2 st.2 u) (@ptracef1 H H H HK HK (g st)).
  exact: (row_right st u (wg.1 st)).
have sf : summable (fun st : S * S => (k2 st.2 u) (@ptracef1 H H H HK HK (g st))).
  have te := (pseries_ubounded_cvg (samplingGlobalMarginals_right_rectangle u)).2.2.1.
  have eqf : (fun st : S * S => (k2 st.2 u) (@ptracef1 H H H HK HK (g st))) =
    (fun st => sum (fun v => term st (v, u))).
    by apply/funext => st;
    rewrite rowE.
  by rewrite eqf.
under eq_sum do rewrite rowE.
rewrite (sum_curry_swap sf).
apply: eq_sum => s.
change (sum (fun t => (k2 s u) (@ptracef1 H H H HK HK (g (t, s)))) =
  (k2 s u) (sum (fun t => @ptracef1 H H H HK HK (g (t, s))))).
symmetry;
  apply: cvg_linearP_sum;
  first exact: linearP.
apply: norm_bounded_cvg.
exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 s).
Qed.
End MarginalRunRight.

(* TraceDistanceMath *)

Definition positive_spectral_effect (H : chsType) (X : 'End(H)) : 'End(H) :=
  sumoutp (fun i => ((0 < Re (eigenval X i))%R)%:R)
  (eigenvec X) (eigenvec X).
Lemma positive_spectral_effect_obs (H : chsType) (X : 'End(H)) :
  positive_spectral_effect X \is obslf.
Proof.
apply: sumoutp_obs => i.
case: (0 < Re (eigenval X i));
  by rewrite /= !ler01 !lexx.
Qed.
Lemma real_positive_part (x : R) :
  2 * (((0 < x)%R)%:R * x) = `|x| + x.
Proof.
case: (ltP (0 : R) x) => [xp|xn].
- rewrite /= mul1r (ger0_norm (ltW xp));
    ring.
- rewrite /= mul0r mulr0 (ler0_norm xn);
    ring.
Qed.
Lemma positive_spectral_trace (H : chsType) (X : 'End(H)) :
  X \is hermlf ->
  2 * Re (\Tr(positive_spectral_effect X \o X)) =
  Re (trfnorm X) + Re (\Tr X).
Proof.
move => hx;
  have hn := hermlf_normal hx.
have ex := eigenP_herm hx.
have ep := congr1 (fun T => positive_spectral_effect X \o T) ex.
rewrite ep /positive_spectral_effect sumoutp_comp sumoutp_trlf
  (eigenval_trfnormP hn) (eigen_trlfP hn)
  !raddf_sum - big_split/= mulr_sumr.
apply: eq_bigr => i _.
have er := eigenval_herm hx i.
rewrite - (RRe_real er) /= /Normc.normc /= ?expr0n ?addr0 sqrtr_sqr.
have h := real_positive_part (Re (eigenval X i)).
case: (0 < Re (eigenval X i))%R in h * ;
rewrite /= ?mul1r ?mul0r ?mulr0 ?subr0 ?addr0 in h * .
all : rewrite ?mulr0;
  exact: h.
Qed.

Definition positive_spectral_operator (H : chsType) (X : 'End(H)) : 'End(H) :=
  sumoutp (fun i => ((0 < Re (eigenval X i))%R)%:R * eigenval X i)
  (eigenvec X) (eigenvec X).
Lemma positive_spectral_pair (H : chsType) (X : 'End(H)) :
  X \is hermlf -> positive_spectral_effect X \o X = positive_spectral_operator X.
Proof.
move => hx;
  have ep := congr1 (fun T => positive_spectral_effect X \o T) (eigenP_herm hx).
by rewrite ep /positive_spectral_effect /positive_spectral_operator sumoutp_comp.
Qed.
Lemma positive_spectral_psd (H : chsType) (X : 'End(H)) :
  X \is hermlf -> positive_spectral_operator X \is psdlf.
Proof.
move => hx;
  apply: sumoutp_psd => i.
case: (ltP (0 : R) (Re (eigenval X i))) => h.
- rewrite /= mul1r - (RRe_real (eigenval_herm hx i)) lecR.
  exact: ltW h.
- by rewrite /= mul0r.
Qed.
Lemma positive_spectral_dominates (H : chsType) (X : 'End(H)) :
  X \is hermlf -> X ⊑ positive_spectral_operator X.
Proof.
move => hx;
  rewrite - subv_ge0 - psdlfE.
have eq : positive_spectral_operator X - X =
  sumoutp (fun i => ((0 < Re (eigenval X i))%R)%:R * eigenval X i -
    eigenval X i) (eigenvec X) (eigenvec X).
  have ep := congr1 (fun T => positive_spectral_operator X - T) (eigenP_herm hx).
  rewrite ep /positive_spectral_operator !sumoutpE - sumrB.
  by apply: eq_bigr => i _;
  rewrite scalerBl.
rewrite eq;
  apply: sumoutp_psd => i.
case: (ltP (0 : R) (Re (eigenval X i))) => h;
  first by rewrite /= mul1r subrr.
rewrite /= mul0r sub0r oppr_ge0 - (RRe_real (eigenval_herm hx i)) lecR.
exact: h.
Qed.
Lemma effect_trace_positive_bound (H : chsType) (X M : 'End(H)) :
  X \is hermlf -> M \is obslf ->
  Re (\Tr(M \o X)) <= Re (\Tr(positive_spectral_effect X \o X)).
Proof.
move => hx hm.
have pos := positive_spectral_psd hx.
have lower := (lef_psdtr _ _ (positive_spectral_dominates hx)) M (obslf_psd hm).
have upper := (lef_psdtr _ _ (obsf_le1 (ObsLf_Build hm)))
  (positive_spectral_operator X) pos.
rewrite comp_lfun1l in upper.
rewrite (lftraceC (positive_spectral_operator X) M) in lower.
have h := le_trans lower upper.
rewrite (lftraceC X M) in h.
rewrite positive_spectral_pair//.
by move: h;
  rewrite lecE => /andP[].
Qed.
Lemma real_series_le (I : choiceType) (f g : I -> R) :
  summable f -> summable g -> (forall i, f i <= g i) -> sum f <= sum g.
Proof.
move => sf sg bound;
  rewrite /sum;
  apply: ler_etlim.
- exact: (summable_cvg (f := Summable.build sf)).
- exact: (summable_cvg (f := Summable.build sg)).
- move => F;
    rewrite /psum;
    apply: ler_sum => i _;
    exact: bound.
Qed.
Lemma effect_trace_summable (I : countType) (H : chsType)
  (M : I -> 'End(H)) (f : I -> 'End(H)) :
  (forall i, M i \is obslf) -> summable f ->
  summable (fun i => \Tr(M i \o f i)).
Proof.
move => em sf;
  have[B B0 bd] := summable_bounded (Summable.build sf).
apply/summableW;
  exists B => F.
apply: (le_trans (y := psum (fun i => `|f i|) F));
  last exact: bd.
rewrite /psum;
  apply: ler_sum => i _.
apply: (le_trans (opfnormM_ge _ _)).
rewrite trfnormE - [leRHS]mul1r.
apply: ler_wpM2r;
  first exact: trfnorm_ge0.
exact: opfnorm_bound1 (obslf_bound1 (em (val i))).
Qed.
Lemma real_sum_scale (I : choiceType) (f : I -> R) (a : R) :
  summable f -> sum (fun i => a * f i) = a * sum f.
Proof.
move => sf;
  change (sum (a *: Summable.build sf) = a * sum f).
exact: summable_sumZ.
Qed.
Lemma real_sum_add (I : choiceType) (f g : I -> R) :
  summable f -> summable g -> sum (fun i => f i + g i) = sum f + sum g.
Proof.
move => sf sg;
  change (sum (Summable.build sf + Summable.build sg) = sum f + sum g).
exact: summable_sumD.
Qed.
Lemma real_sum_sub (I : choiceType) (f g : I -> R) :
  summable f -> summable g -> sum (fun i => f i - g i) = sum f - sum g.
Proof.
move => sf sg;
  change (sum (Summable.build sf - Summable.build sg) = sum f - sum g).
exact: summable_sumB.
Qed.
Definition generic_event (I : countType) (H : chsType)
  (M : I -> 'End(H)) (d : I -> 'End(H)) :=
  Re (sum (fun i => \Tr(M i \o d i))).
Definition generic_trace_distance (I : countType) (H : chsType)
  (d e : I -> 'End(H)) := Re (sum (fun i => trfnorm (d i - e i)))/2.
Lemma summable_funB (I : choiceType)(V : completeNormedModType C)(f g : I -> V) :
  summable f -> summable g -> summable (fun i => f i - g i).
Proof.
move => sf sg;
  exact: summable_funD sf (summable_funN sg).
Qed.
Lemma event_difference (I : countType) (H : chsType) (M : I -> 'End(H))
  (d e : I -> 'End(H)) : (forall i, M i \is obslf) -> summable d -> summable e ->
  generic_event M d - generic_event M e =
  sum (fun i => Re (\Tr(M i \o (d i - e i)))).
Proof.
move => em sd se;
  rewrite /generic_event.
rewrite (real_sum (effect_trace_summable em (summable_funB sd se))).
have ee : (fun i => \Tr(M i \o (d i - e i))) =
    Summable.build(effect_trace_summable em sd) - Summable.build(effect_trace_summable em se).
  by apply/funext => i;
  rewrite summableE comp_lfunDr comp_lfunNr linearB.
rewrite ee.
by rewrite summable_sumB raddfB.
Qed.
Lemma raw_mass_difference (I : countType) (H : chsType)
  (d e : I -> 'End(H)) : summable d -> summable e ->
  raw_mass (fun i => d i - e i) =
  raw_mass d - raw_mass e.
Proof.
move => sd se;
  rewrite /raw_mass.
have ee : (fun i => \Tr(d i - e i)) =
  Summable.build(trace_summable sd) - Summable.build(trace_summable se).
  by apply/funext => i;
  rewrite summableE linearB.
by rewrite ee summable_sumB raddfB.
Qed.
Lemma effect_variational (I : countType) (H : chsType) (d e : I -> 'End(H)) :
  (forall i, d i \is psdlf) -> (forall i, e i \is psdlf) -> summable d -> summable e ->
  raw_mass d = raw_mass e -> forall a : R,
  (generic_trace_distance d e <= a <-> forall M : I -> 'End(H),
  (forall i, M i \is obslf) -> generic_event M d - generic_event M e <= a).
Proof.
move => pd pe sd se masses a.
pose f := fun i => d i - e i.
have sf := summable_funB sd se.
have hf i : f i \is hermlf by rewrite /f;
  apply: hermlfD;
  [exact: psdlf_herm (pd i)|by rewrite hermlfN; exact: psdlf_herm (pe i)].
have sc : summable (fun i => trfnorm (f i)).
  have nn : (fun i => trfnorm (f i)) = (fun i => `|f i|) by apply/funext => i;
  rewrite trfnormE.
  by rewrite nn;
  exact: summable_fun_norm sf.
have sn := real_part_summable sc.
have st := trace_weights_summable sf.
have tm : sum (fun i => Re (\Tr(f i))) = 0.
  rewrite (trace_weights_mass sf) /f (raw_mass_difference sd se) masses subrr.
  by [].
have norms : sum (fun i => Re (trfnorm (f i))) = 2 * generic_trace_distance d e.
  rewrite /generic_trace_distance - (real_sum sc).
  by rewrite /f;
  field.
have upper M (em : forall i, M i \is obslf) :
  generic_event M d - generic_event M e <= generic_trace_distance d e.
  have sm := real_part_summable (effect_trace_summable em sf).
  have hr : sum (fun i => 2 * Re (\Tr(M i \o f i))) <=
    sum (fun i => Re (trfnorm (f i)) + Re (\Tr(f i))).
  apply: real_series_le.
- change (summable ((2 : R) *: Summable.build sm));
    exact: summablefP.
- exact: summable_funD sn st.
  move => i;
    rewrite - (positive_spectral_trace (hf i)).
  apply: ler_wpM2l;
    first exact: ler0n.
  exact: effect_trace_positive_bound (hf i) (em i).
  rewrite (real_sum_scale 2 sm) (real_sum_add sn st) tm addr0 norms
    - (event_difference em sd se) in hr.
  by move: hr;
    rewrite ler_pM2l// ltr0n.
  have attain :
  generic_event (fun i => positive_spectral_effect (f i)) d -
  generic_event (fun i => positive_spectral_effect (f i)) e = generic_trace_distance d e.
  have em i := positive_spectral_effect_obs (f i).
  have sm := real_part_summable (effect_trace_summable em sf).
  have ee : (fun i => 2 * Re (\Tr(positive_spectral_effect (f i) \o f i))) =
  (fun i => Re (trfnorm (f i)) + Re (\Tr(f i))).
  apply/funext => i;
    exact: positive_spectral_trace (hf i).
  have ss := congr1 (fun f : I -> R => sum f) ee.
  rewrite (real_sum_scale 2 sm) (real_sum_add sn st) tm addr0 norms
    - (event_difference em sd se) in ss.
  have two_ne : (2 : R) != 0 by rewrite pnatr_eq0.
  exact: (mulfI two_ne ss).
  split.
- move => bound M em;
    exact: le_trans (upper M em)bound.
- move => all;
    have h := all _ (fun i => positive_spectral_effect_obs (f i)).
  by move: h;
    rewrite attain.
Qed.

(* GeneralDualPairing *)

Lemma shifted_unary_bounded (A : unary_observable) r :
  unary_bounded A ->
  unary_bounded (fun s => A s + r%:C *: (\1 : 'End(Hq))).
Proof.
exact: bounded_shift.
Qed.
Lemma partial_dual_pre_bounded c1 c2 A B lambda :
  unary_bounded A -> unary_bounded B ->
  bounded (partial_dual_pre c1 c2 A B lambda).
Proof.
move => bA bB;
  apply: bounded_shift.
apply: split_bounded;
  apply: wp_bounded_statement;
  exact: shifted_unary_bounded.
Qed.

(* SplitValidity *)

Lemma bounded_split A B : unary_bounded A -> unary_bounded B ->
  bounded (@split A B).
Proof.
exact: split_bounded.
Qed.
Lemma split_witness_pairing A B c1 c2 g out :
  unary_bounded A -> unary_bounded B ->
  @exact_witness c1 c2 g out -> state_wf g ->
  expect (split A B) out =
  expect (split_wp c1 c2 A B) g.
Proof.
move => ba bb [wl [wr [wo [ml mr]]]] wg.
have [gl gr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite (@split_pairing_statement A B out ba bb wo).
rewrite /left /right ml mr.
rewrite - (@wp_duality_statement c1 A (left g) ba gl).
rewrite - (@wp_duality_statement c2 B (right g) bb gr).
symmetry;
  exact: (@split_pairing_statement (wp c1 A) (wp c2 B) g
  (@wp_bounded_statement c1 A ba) (@wp_bounded_statement c2 B bb) wg).
Qed.
Lemma normalized_output_witness c1 c2 (g : joint_state) : @ast c1 -> @ast c2 ->
  normalized g -> exists out, @exact_witness c1 c2 g out.
Proof.
move => ac1 ac2 ng;
  have [nl nr] := normalized_marginals ng.
have ol := @run_normalized c1 _ ac1 nl.
have ou_r := @run_normalized c2 _ ac2 nr.
apply: (proj2 (@exact_exists_statement _ _ Hq Hq _ _ ol.1 ou_r.1)).
by rewrite ol.2 ou_r.2.
Qed.
Lemma split_validity_statement :
  forall P c1 c2 A B,
  admissible P -> ast c1 -> ast c2 ->
  unary_bounded A -> unary_bounded B ->
  (valid P c1 c2 (split A B) <-> le (split_wp c1 c2 A B) P).
Proof.
move => P c1 c2 A B ap ac1 ac2 ba bb.
have aq := admissible_bounded_statement (bounded_split ba bb).
have bp := bounded_split (@wp_bounded_statement c1 A ba) (@wp_bounded_statement c2 B bb).
have aw := admissible_bounded_statement bp.
split.
- move => [_ [_ [_ [_ valid]]]].
  apply: (proj2 (@expect_separates_statement _ _ _ P aw ap)) => g wg mg.
  have [out [pw cost]] := valid g (conj wg mg).
  have [nl nr] := normalized_marginals (conj wg mg).
  have ew := proj1 (@partial_exact_normalized_statement _ _
    Hq Hq _ _ out
    (run_normalized ac1 nl) (run_normalized ac2 nr)) pw.
  change (expect (split_wp c1 c2 A B) g <= expect P g)%E.
  rewrite - (split_witness_pairing ba bb ew wg);
    exact: cost.
- move => le;
    split;
    first exact: ac1.
  split;
    first exact: ac2.
  split;
    first exact: ap.
  split;
    first exact: aq.
  move => g ng;
    have [out ew] := normalized_output_witness ac1 ac2 ng.
  exists out;
    split;
    first exact: exact_is_partial ew.
  rewrite (split_witness_pairing ba bb ew ng.1).
  exact: (@expect_mono_statement _ _ _ _ g aw ap ng.1 le).
Qed.

(* Dual descriptions of relational validity *)

Lemma partial_dual_pre_pairing_statement :
  forall c1 c2 A B lambda g,
  unary_bounded A -> unary_bounded B -> normalized g ->
  expect (partial_dual_pre c1 c2 A B lambda) g =
    partial_dual_value (run c1 (left g)) (run c2 (right g)) A B lambda.
Proof.
move => c1 c2 A B lambda g bA bB ng.
pose Al := fun s => A s + lambda%:C *: (\1 : 'End(Hq)).
pose Bl := fun s => B s + lambda%:C *: (\1 : 'End(Hq)).
have bAl : unary_bounded Al := shifted_unary_bounded lambda bA.
have bBl : unary_bounded Bl := shifted_unary_bounded lambda bB.
have [wl wr] := normalized_marginals ng.
have wo1 := run_preserves_state_statement c1 wl.1.
have wo2 := run_preserves_state_statement c2 wr.1.
have bS := split_bounded (wp_bounded_statement c1 bAl) (wp_bounded_statement c2 bBl).
change (assertion.expect (shift ( - lambda)
  (split_wp c1 c2 Al Bl)) g = partial_dual_value (run c1 (left g))
  (run c2 (right g)) A B lambda).
rewrite (expect_shift_statement ( - lambda) (admissible_bounded_statement bS) ng.1) ng.2 mulr1.
change ((expect (split
  (wp c1 Al) (wp c2 Bl)) g + ( - lambda)%:E)%E = partial_dual_value (run c1 (left g))
  (run c2 (right g)) A B lambda).
rewrite (@split_pairing_statement (wp c1 Al) (wp c2 Bl)
  g (wp_bounded_statement c1 bAl) (wp_bounded_statement c2 bBl) ng.1).
rewrite (wp_duality_statement c1 bAl wl.1) (wp_duality_statement c2 bBl wr.1).
change ((assertion.expect (shift lambda (assertion.embed A))
  (run c1 (left g)) +
  assertion.expect (shift lambda (assertion.embed B))
  (run c2 (right g)) + ( - lambda)%:E)%E = partial_dual_value (run c1 (left g))
  (run c2 (right g)) A B lambda).
rewrite (expect_shift_statement lambda (admissible_bounded_statement bA) wo1)
  (expect_shift_statement lambda (admissible_bounded_statement bB) wo2)
  /partial_dual_value /partial_transport_dual_value /unary_expect
  (bounded_expect_statement bA wo1) (bounded_expect_statement bB wo2) - !EFinD.
congr EFin;
  ring.
Qed.

(* GeneralDuality *)

Lemma partial_dual_characterization_statement :
  forall P Q c1 c2,
  admissible P -> admissible Q ->
  (valid_partial P c1 c2 Q <->
   forall A B lambda, partial_dual_feasible Q A B lambda ->
     le (partial_dual_pre c1 c2 A B lambda) P).
Proof.
move => P Q c1 c2 ap aq;
  split.
- move => [_ [_ vp]] A B lambda feas.
  have ab := admissible_bounded_statement (@partial_dual_pre_bounded c1 c2 A B lambda feas.1 feas.2.1).
  apply: (proj2 (expect_separates_statement ab ap)) => g wg mg.
  have ng : normalized g := conj wg mg.
  change (expect (partial_dual_pre c1 c2 A B lambda) g <= expect P g)%E.
  rewrite (@partial_dual_pre_pairing_statement c1 c2 A B lambda g feas.1 feas.2.1 ng).
  have [out [pw cost]] := vp g ng.
  apply: (le_trans _ cost).
  exact: (partial_weak_duality
    aq feas.1 feas.2.1 feas.2.2.1 feas.2.2.2.1 feas.2.2.2.2.1
    feas.2.2.2.2.2 pw).
- move => tests;
    split;
    first exact: ap.
  split;
    first exact: aq.
  move => g ng.
  have [nl nr] := normalized_marginals ng.
  have wd := run_preserves_state_statement c1 nl.1.
  have we := run_preserves_state_statement c2 nr.1.
  have [out [pw attained]] := admissible_partial_attainment_statement aq wd we.
  exists out;
    split;
    first exact: pw.
  change (assertion.expect Q out <= assertion.expect P g)%E.
  rewrite attained (admissible_partial_duality_statement aq wd we).
  apply: ge_ereal_sup => v [A [B [lambda [feas -> ]]]].
  change (partial_dual_value (run c1 (left g)) (run c2 (right g)) A B lambda <= assertion.expect P g)%E.
  change (partial_dual_value (run c1 (left g)) (run c2 (right g)) A B lambda <= expect P g)%E.
  rewrite - (@partial_dual_pre_pairing_statement c1 c2 A B lambda g feas.1 feas.2.1 ng).
  exact: expect_mono_statement (admissible_bounded_statement
    (@partial_dual_pre_bounded c1 c2 A B lambda feas.1 feas.2.1)) ap ng.1 (tests A B lambda feas).
Qed.

(* StructuralRulesProofs *)

Lemma skip_kernel : denote Skip =
  @skip_sem (Countable.clone cmem _) Hq.
Proof.
by [].
Qed.
Lemma run_skip d : state_wf d ->
  run Skip d = d.
Proof.
move => wd.
change ((apply (denote Skip) (state_of_wf wd) :
  cmem -> 'End(Hq)) = d).
by rewrite skip_kernel apply_skip.
Qed.
Lemma skip_ast : ast Skip.
Proof.
by move => d wd;
  rewrite run_skip.
Qed.
Lemma skip_witness g : state_wf g ->
  exact_witness Skip Skip g g.
Proof.
move => wg;
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite /exact_witness (run_skip wl) (run_skip wr).
by split => //;
  split => //;
  split.
Qed.
Lemma skip_partial_witness g : normalized g ->
  partial_witness Skip Skip g g.
Proof.
move => ng.
have [nl nr] := @normalized_marginals _ _
  Hq Hq g ng.
apply: (proj2 (@partial_exact_normalized_statement _ _ Hq Hq
  (run Skip (left g))
  (run Skip (right g)) g _ _)).
- by rewrite run_skip //;
    exact: nl.1.
- by rewrite run_skip //;
    exact: nr.1.
- exact: skip_witness ng.1.
Qed.

(* ChannelImage *)

Lemma compressed_support (H : chsType) (A : 'End(H)) (D : 'FP(H)) :
  A \is hermlf -> (D \o A \o D = A <-> (supph A `<=` HSType D)%HS).
Proof.
move => ha;
  split.
- move => eq;
    apply/lehP => x /memh_suppP[y -> ].
  apply/memhP;
    rewrite hsE.
  have da : D \o A = A.
    by rewrite - {1}eq !comp_lfunA projf_idem.
  by rewrite (hermlf_adjE ha) - comp_lfunE da.
- move => le.
  have da : D \o A = A.
    apply/lfunP => x;
    rewrite comp_lfunE;
    have hx : A x \in supph A.
      apply/memh_suppP;
      exists x;
      by rewrite (hermlf_adjE ha).
    have := (lehP _ _ le (A x) hx).
    by rewrite memhE hsE => /eqP.
  have ad : A \o D = A.
    move: (congr1 (fun f : 'End(H) => f^A) da).
    by rewrite adjf_comp hermf_adjE (hermlf_adjE ha).
  by rewrite da ad.
Qed.

(* ConditionalSemantics *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.
Let Hj := Hjoint.

Lemma conditional_modelE b ct cf s r :
  @denote (Conditional b ct cf) s r =
  if esem b s then denote ct s r else denote cf s r.
Proof.
rewrite /denote if_semE.
by case: (esem b s).
Qed.

Lemma conditional_ast b ct cf :
  @ast ct -> @ast cf ->
  @ast (Conditional b ct cf).
Proof.
move => act acf;
  apply: (proj2 (@wp_identity_statement _)).
have Hrows s : sum (@denote (Conditional b ct cf) s) \is tpmap.
  have e : (@denote (Conditional b ct cf) s : store -> 'SO(Hq)) =
  if esem b s then @denote ct s else @denote cf s.
  apply/funext => r;
  rewrite conditional_modelE;
  by case: (esem b s).
  rewrite e;
  case: (esem b s).
- exact: (@ast_row_tp ct act s).
- exact: (@ast_row_tp cf acf s).
  have Hwp := wp_top Hrows.
  apply/funext => s.
  change ((semantics.wp (@denote (Conditional b ct cf)) semantic_top s : 'End(Hq)) = \1).
  by rewrite Hwp.
Qed.

Lemma run_conditional b ct cf (d : store -> 'End(Hq)) : state_wf d ->
  @run (Conditional b ct cf) d =
  (fun s => run ct (coupling.mask (esem b) d) s +
  run cf (coupling.mask (fun u => ~~esem b u) d) s).
Proof.
move => wd;
  apply/funext => j;
  rewrite /run /run_kernel.
transitivity (sum (fun s => denote ct s j (coupling.mask (esem b) d s) +
  denote cf s j (coupling.mask (fun u => ~~esem b u) d s))).
- apply: eq_sum => s;
    rewrite conditional_modelE /coupling.mask.
  by case: (esem b s) => /=;
    rewrite linear0 ?addr0 ?add0r.
- apply: raw_sum_add.
  + exact: (@columns_summable _ _ Hq (@denote ct)
    (state_of_wf (@restrict_wf _ _ (esem b) d wd)) j).
  + exact: (@columns_summable _ _ Hq (@denote cf)
    (state_of_wf (@restrict_wf _ _ (fun u => ~~esem b u) d wd)) j).
Qed.

Lemma left_restrict (b : store -> bool) (g : store * store -> 'End(Hj)) :
  left (coupling.mask (fun st => b st.1) g) =
  coupling.mask b (left g).
Proof.
apply/funext => s;
  rewrite /left /marginal_left /coupling.mask.
case: (b s) => /=.
- exact: eq_sum (fun _ => erefl _).
- under eq_sum do rewrite linear0.
  exact: summable_sum_cst0.
Qed.
Lemma right_restrict (b : store -> bool) (g : store * store -> 'End(Hj)) :
  right (coupling.mask (fun st => b st.2) g) =
  coupling.mask b (right g).
Proof.
apply/funext => s;
  rewrite /right /marginal_right /coupling.mask.
case: (b s) => /=.
- exact: eq_sum (fun _ => erefl _).
- under eq_sum do rewrite linear0.
  exact: summable_sum_cst0.
Qed.

Lemma exact_witness_mass c1 c2 (g out : store * store -> 'End(Hj)) :
  @ast c1 -> state_wf g -> @exact_witness c1 c2 g out ->
  raw_mass out = raw_mass g.
Proof.
move => ac wg ew.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
have [mg _] := @marginals_mass_statement _ _ Hq Hq g wg.
have [mo _] := @marginals_mass_statement _ _ Hq Hq out ew.2.2.1.
have h := congr1 (@raw_mass _ Hq) ew.2.2.2.1.
by rewrite mo (ac _ wl) mg in h.
Qed.
End Model.

(* ConditionalRules *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.
Let Hj := Hjoint.

Lemma false_guard_valid (P Q : @assertion) c1 c2 :
  admissible P -> admissible Q -> @ast c1 -> @ast c2 ->
  valid (guard (fun _ => false) P) c1 c2 Q.
Proof.
move => ap aq ac1 ac2.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: guard_admissible_statement _ ap.
split;
  first exact: aq.
move => g ng;
  exists (joint_run c1 c2 g);
  split.
- apply: exact_is_partial.
  exact: (@joint_run_witness_statement c1 c2 g ac1 ac2 ng).
- have hi : assertion.expect (guard (fun _ => false) P) g = +oo%E.
    apply: contrapT => hn.
    have hs := @guard_finite_support_statement _ Hj (fun _ => false) P g ap ng.1 hn.
    have gz : g = fun => 0 by apply/funext => st;
    exact: hs st (erefl false).
    have h := ng.2;
    rewrite gz mass_zero_state in h.
    by move/eqP : h;
    rewrite eq_sym oner_eq0.
  change (assertion.expect Q (joint_run c1 c2 g) <= assertion.expect (guard (fun _ => false) P) g)%E.
  by rewrite hi leey.
Qed.

End Model.

(* CostSequenceSide *)

(* FinitePartialBudget *)

Lemma finite_partial_budget (O : finType) (I J : countType) (H K : chsType)
  (budget : O -> R) (d : O -> I -> 'End(H)) (e : O -> J -> 'End(K))
  (g : O -> I * J -> 'End(tensor_space H K)) :
  (forall o, partial_coupling (budget o) (d o) (e o) (g o)) ->
  state_wf (fun i => \sum_o d o i) -> state_wf (fun j => \sum_o e o j) ->
  forall b, \sum_o budget o = b ->
  partial_coupling b (fun i => \sum_o d o i) (fun j => \sum_o e o j) (fun st => \sum_o g o st).
Proof.
move => pc wd we b sb.
have wg o : state_wf (g o) := (pc o).2.2.2.1.
have wdl o : state_wf (d o) := (pc o).2.1.
have wdr o : state_wf (e o) := (pc o).2.2.1.
have [ml mr] := @marginals_finite O I J H K g (fun o => (wg o).2.1).
have leftle : state_le (marginal_left (fun st => \sum_o g o st)) (fun i => \sum_o d o i).
  rewrite ml => i;
  apply: lev_sum => o _;
  exact: (pc o).2.2.2.2.2.2.1.
have rightle : state_le (marginal_right (fun st => \sum_o g o st)) (fun i => \sum_o e o i).
  rewrite mr => i;
  apply: lev_sum => o _;
  exact: (pc o).2.2.2.2.2.2.2.1.
have massg : raw_mass (fun st => \sum_o g o st) <= 1.
  rewrite (raw_mass_finite (fun o => (wg o).2.1)).
  apply: (le_trans (y := \sum_o raw_mass (d o)));
  last by rewrite - (raw_mass_finite (fun o => (wdl o).2.1));
  exact: wd.2.2.
  apply: ler_sum => o _.
  have wl := (@marginals_wf_statement I J H K (g o) (wg o)).1.
  have mm := (@marginals_mass_statement I J H K (g o) (wg o)).1.
  rewrite - mm;
  exact: state_le_mass wl (wdl o) (pc o).2.2.2.2.2.2.1.
have masssum : \sum_o raw_mass (g o) <= 1.
  by rewrite - (raw_mass_finite (fun o => (wg o).2.1)).
have wf := finite_state_wf wg masssum.
split;
  first (rewrite - sb; apply: sumr_ge0 => o _; exact: (pc o).1).
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wf.
split;
  first (rewrite (raw_mass_finite (fun o => (wdl o).2.1)) - sb; apply: ler_sum => o _; exact: (pc o).2.2.2.2.1).
split;
  first (rewrite (raw_mass_finite (fun o => (wdr o).2.1)) - sb; apply: ler_sum => o _; exact: (pc o).2.2.2.2.2.1).
split;
  first exact: leftle.
split;
  first exact: rightle.
rewrite !(raw_mass_finite (fun o => (wdl o).2.1)) !(raw_mass_finite (fun o => (wdr o).2.1))
  !(raw_mass_finite (fun o => (wg o).2.1)) - sb - !big_split.
apply: ler_sum => o _;
  exact: (pc o).2.2.2.2.2.2.2.2.
Qed.

(* FinitePartialSums *)

Lemma finite_partial_coupling (O : finType) (I J : countType) (H K : chsType)
  (budget : O -> R) (d : O -> I -> 'End(H)) (e : O -> J -> 'End(K))
  (g : O -> I * J -> 'End(tensor_space H K)) :
  (forall o, partial_coupling (budget o) (d o) (e o) (g o)) ->
  state_wf (fun i => \sum_o d o i) -> state_wf (fun j => \sum_o e o j) ->
  \sum_o budget o = 1 ->
  partial_coupling 1 (fun i => \sum_o d o i) (fun j => \sum_o e o j) (fun st => \sum_o g o st).
Proof.
move => pc wd we sb.
have wg o : state_wf (g o) := (pc o).2.2.2.1.
have wdl o : state_wf (d o) := (pc o).2.1.
have wdr o : state_wf (e o) := (pc o).2.2.1.
have [ml mr] := @marginals_finite O I J H K g (fun o => (wg o).2.1).
have leftle : state_le (marginal_left (fun st => \sum_o g o st)) (fun i => \sum_o d o i).
  rewrite ml => i;
  apply: lev_sum => o _;
  exact: (pc o).2.2.2.2.2.2.1.
have rightle : state_le (marginal_right (fun st => \sum_o g o st)) (fun i => \sum_o e o i).
  rewrite mr => i;
  apply: lev_sum => o _;
  exact: (pc o).2.2.2.2.2.2.2.1.
have massg : raw_mass (fun st => \sum_o g o st) <= 1.
  rewrite (raw_mass_finite (fun o => (wg o).2.1)).
  apply: (le_trans (y := \sum_o raw_mass (d o)));
  last by rewrite - (raw_mass_finite (fun o => (wdl o).2.1));
  exact: wd.2.2.
  apply: ler_sum => o _.
  have wl := (@marginals_wf_statement I J H K (g o) (wg o)).1.
  have mm := (@marginals_mass_statement I J H K (g o) (wg o)).1.
  rewrite - mm;
  exact: state_le_mass wl (wdl o) (pc o).2.2.2.2.2.2.1.
have masssum : \sum_o raw_mass (g o) <= 1.
  by rewrite - (raw_mass_finite (fun o => (wg o).2.1)).
have wf := finite_state_wf wg masssum.
split;
  first exact: ler01.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wf.
split;
  first exact: wd.2.2.
split;
  first exact: we.2.2.
split;
  first exact: leftle.
split;
  first exact: rightle.
rewrite !(raw_mass_finite (fun o => (wdl o).2.1)) !(raw_mass_finite (fun o => (wdr o).2.1))
  !(raw_mass_finite (fun o => (wg o).2.1)) - sb - !big_split.
apply: ler_sum => o _;
  exact: (pc o).2.2.2.2.2.2.2.2.
Qed.
Lemma expect_finite_state_sum (O : finType) (I : countType) (H : chsType)
  (Q : assertion.assertion I H) (g : O -> I -> 'End(H)) : nonnegative Q ->
  (forall o, state_wf (g o)) ->
  assertion.expect Q (fun i => \sum_o g o i) = (\sum_o assertion.expect Q (g o))%E.
Proof.
move => nq wg.
have pg := finite_positive (fun o => (wg o).1).
have sg := finite_summable (fun o => (wg o).2.1).
rewrite (expect_nonnegative_raw nq pg sg).
under eq_fun do rewrite (@block_expect_positive_finsum O H _ _
  (conj (nq.1 _) (nq.2 _)) (fun o => (wg o).1 _)).
have nn i o : (0 <= block_expect (Q i) (g o i))%E := block_expect_nonnegative (nq.2 i) ((wg o).1 i).
rewrite (positive_esum_sum nn).
apply: eq_bigr => o _;
  symmetry;
  exact: expect_nonnegative_sum nq (wg o).
Qed.

(* GuardedSingletonBridge *)

Lemma point_normalized (I : countType) (H : chsType) (i : I) (rho : 'End(H)) :
  rho \is den1lf -> normalized (point_state i rho).
Proof.
move => dr;
  have pr := den1lf_psd dr.
have mass : raw_mass (point_state i rho) = 1 by rewrite point_mass (den1lf_trlf dr).
split;
  last exact: mass.
split;
  first exact: (@point_positive I H i rho pr).
split;
  first exact: (@point_summable I H i rho).
by rewrite mass.
Qed.

Lemma guarded_singleton_from_valid (b : ((Countable.clone cmem _) * (Countable.clone cmem _))%type -> bool)
  (P Q : @assertion) c1 c2 :
  valid (guard b P) c1 c2 Q -> guarded_singleton_valid b P c1 c2 Q.
Proof.
move => v st rho bs dr.
have ag := v.2.2.1.
have vex := proj2 (ast_exact_primary_statement ag v.2.2.2.1 v.1 v.2.1) v.2.2.
have n := point_normalized st dr.
have [out [ew cost]] := vex.2.2 _ n.
exists out;
  split;
  first exact: ew.
by move: cost;
  rewrite /expect (@expect_point_raw _ _ (guard b P) st rho ag (den1lf_psd dr)) /guard bs.
Qed.
Lemma guarded_singleton_characterization_from_duality :
  (forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, (fun (Q : assertion) (B1 : unary_observable) (B2 : unary_observable) => (fun (B : unary_observable) => bounded (assertion.embed B)) B1 /\ (fun (B : unary_observable) => bounded (assertion.embed B)) B2 /\ le (split B1 B2) Q) Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q) ->
  (forall b P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid (guard b P) c1 c2 Q <-> guarded_singleton_valid b P c1 c2 Q)).
Proof.
move => duality b P Q c1 c2 ap aq ac1 ac2;
  split;
  first exact: guarded_singleton_from_valid.
move => single.
have ag := @guard_admissible_statement _ _ b P ap.
apply: (duality (guard b P) c1 c2 Q ag aq ac1 ac2).
move => X Y [bx [byx feasible]].
have bw := bounded_split (@wp_bounded_statement c1 X bx) (@wp_bounded_statement c2 Y byx).
apply/(proj2 (@split_validity_statement (guard b P) c1 c2 X Y ag ac1 ac2 bx byx)).
move => st;
  apply: (@block_order_normalized Hjoint _ _ (bw.1 st).1 (ag.1 st)) => u.
case bs : (b st).
- pose rho := ([> (u : (Hjoint : hermitianType)); (u : (Hjoint : hermitianType)) <] : 'FD(Hjoint)).
  have dr : (rho : 'End(Hjoint)) \is den1lf.
    apply/den1lfP;
    split;
    first exact: is_psdlf.
    by rewrite /rho outp_trlf ns_dot.
  have [out [ew cost]] := single st rho bs dr.
  have n := point_normalized st dr.
  have leq := @expect_mono_statement _ _ (split X Y) Q out
    (admissible_bounded_statement (bounded_split bx byx)) aq ew.2.2.1 feasible.
  have hh := le_trans leq cost.
  change (is_true (expect (split X Y) out <= block_expect (P st) rho)%E) in hh.
  rewrite (split_witness_pairing bx byx ew n.1) /expect
    (@expect_point_raw _ _ (split_wp c1 c2 X Y) st rho (admissible_bounded_statement bw) (den1lf_psd dr)) /rho !block_expect_outp in hh.
  by rewrite /guard bs.
- rewrite /guard bs /block_form /block_infinity /domain /finite_part /= lfunE.
  have unz := ns_neq0 u.
  by rewrite !lfunE /= eq_sym (negbTE unz) leey.
Qed.

(* GuardedMarginalBridge *)

Lemma sum_point_condition (I : countType) (V : completeNormedModType C) (i : I) (x : V) :
  sum (fun j => if j == i then x else 0) = x.
Proof.
rewrite (fin_supp_sum (S := [fset i]%fset)).
- by move => j;
    rewrite in_fset1 => /negPf -> .
- by rewrite psum1 eqxx.
Qed.
Lemma point_marginals (I J : countType) (H K : chsType) (i : I) (j : J)
  (rho : 'End(tensor_space H K)) :
  marginal_left (point_state (i, j) rho) = point_state i (trace_right rho) /\
  marginal_right (point_state (i, j) rho) = point_state j (trace_left rho).
Proof.
split;
  apply/funext => s.
- rewrite /marginal_left /point_state.
  case eqs : (s == i).
  + under eq_sum do rewrite xpair_eqE eqs /=;
      under eq_sum do rewrite fun_if linear0.
    exact: sum_point_condition.
  + under eq_sum do rewrite xpair_eqE eqs /= linear0.
    exact: summable_sum_cst0.
- rewrite /marginal_right /point_state.
  case eqs : (s == j).
  + under eq_sum do rewrite xpair_eqE eqs andbT;
      under eq_sum do rewrite fun_if linear0.
    exact: sum_point_condition.
  + under eq_sum do rewrite xpair_eqE eqs andbF linear0.
    exact: summable_sum_cst0.
Qed.
Lemma point_coupling_support (I J : countType) (H K : chsType) (i : I) (j : J)
  (rho : 'End(H)) (sigma : 'End(K)) g :
  exact_coupling (point_state i rho) (point_state j sigma) g ->
  forall s t, s != i -> g (s, t) = 0.
Proof.
move => eg s t ne;
  apply/eqP/trlf0_eq0;
  split;
  first exact: psdlf_ge0 (eg.2.2.1.1 (s, t)).
apply/eqP;
  rewrite eq_le (psdlf_trlf (eg.2.2.1.1 (s, t))) andbT.
have h := @marginal_left_component_trace I J H K g eg.2.2.1 s t.
by move: h;
  rewrite eg.2.2.2.1 /point_state (negbTE ne) linear0.
Qed.
Lemma point_coupling_support_right (I J : countType) (H K : chsType) (i : I) (j : J)
  (rho : 'End(H)) (sigma : 'End(K)) g :
  exact_coupling (point_state i rho) (point_state j sigma) g ->
  forall s t, t != j -> g (s, t) = 0.
Proof.
move => eg s t ne;
  apply/eqP/trlf0_eq0;
  split;
  first exact: psdlf_ge0 (eg.2.2.1.1 (s, t)).
apply/eqP;
  rewrite eq_le (psdlf_trlf (eg.2.2.1.1 (s, t))) andbT.
have h := @marginal_right_component_trace I J H K g eg.2.2.1 s t.
by move: h;
  rewrite eg.2.2.2.2 /point_state (negbTE ne) linear0.
Qed.

Lemma guarded_marginal_from_valid (b : ((Countable.clone cmem _) * (Countable.clone cmem _))%type -> bool)
  (P Q : @assertion) c1 c2 :
  @valid (guard b P) c1 c2 Q -> admissible P ->
  guarded_marginal_singleton_valid b P c1 c2 Q.
Proof.
move => v ap s t rho sigma bs dr ds.
have nd := point_normalized s dr;
  have ne := point_normalized t ds.
have [g [eg cg]] := @transport_attained_statement _ _ Hq Hq P _ _ ap nd.1 ne.1
  (eq_trans nd.2 (esym ne.2)).
have ng : normalized g.
  split;
  first exact: eg.2.2.1.
  have [ml _] := @marginals_mass_statement _ _ Hq Hq g eg.2.2.1.
  by rewrite - ml eg.2.2.2.1 nd.2.
have support : forall st, b st = false -> g st = 0.
  move => [u z] bad;
  case: (eqVneq u s) => [us|us].
- subst u;
    case: (eqVneq z t) => [zt|zt].
  + subst z;
      exfalso;
      by move: bad;
      rewrite bs.
  + exact: (@point_coupling_support_right _ _ Hq Hq s t rho sigma g eg s z zt).
- exact: (@point_coupling_support _ _ Hq Hq s t rho sigma g eg u z us).
  have vex := proj2 (ast_exact_primary_statement v.2.2.1 v.2.2.2.1 v.1 v.2.1) v.2.2.
  have [out [ew cost]] := vex.2.2 g ng.
  exists out;
    split.
- by move: ew;
    rewrite /exact_witness /left /right eg.2.2.2.1 eg.2.2.2.2.
- by move: cost;
    rewrite /expect (@guard_expect_statement _ _ b P g ap ng.1 support) cg.
Qed.
Lemma guarded_marginal_singleton_characterization_from_duality :
  (forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, (fun (Q : assertion) (B1 : unary_observable) (B2 : unary_observable) => (fun (B : unary_observable) => bounded (assertion.embed B)) B1 /\ (fun (B : unary_observable) => bounded (assertion.embed B)) B2 /\ le (split B1 B2) Q) Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q) ->
  (forall b P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid (guard b P) c1 c2 Q <-> guarded_marginal_singleton_valid b P c1 c2 Q)).
Proof.
move => duality b P Q c1 c2 ap aq ac1 ac2;
  split.
- move => v;
    exact: guarded_marginal_from_valid v ap.
- move => marginal.
  apply: (proj2 (@guarded_singleton_characterization_from_duality duality b P Q c1 c2 ap aq ac1 ac2)).
  move => [s t] rho bs dr.
  have pr := den1lf_psd dr.
  have dl : trace_right rho \is den1lf.
    apply/den1lfP;
    split;
    first exact: ptrace_left_positive pr.
    by rewrite - trlf_ptrace2f (den1lf_trlf dr).
  have de : trace_left rho \is den1lf.
    apply/den1lfP;
    split;
    first exact: ptrace_right_positive pr.
    by rewrite - trlf_ptrace1f (den1lf_trlf dr).
  have [out [ew cost]] := marginal s t _ _ bs dl de.
  have ng := point_normalized (s, t) dr.
  have [ml mr] := @point_marginals _ _ Hq Hq s t rho.
  have e : exact_witness c1 c2 (point_state (s, t) rho) out.
    by rewrite /exact_witness /left /right ml mr.
  exists out;
    split;
    first exact: e.
  have bound : (transport P (point_state s (trace_right rho))
    (point_state t (trace_left rho)) <= expect P (point_state (s, t) rho))%E.
    apply: ereal_inf_lbound;
    exists(point_state (s, t) rho);
    split;
    last by [].
    split;
    first exact: (point_normalized s dl).1.
    split;
    first exact: (point_normalized t de).1.
    split;
    first exact: ng.1.
    by split.
  have h := le_trans cost bound.
  by move: h;
    rewrite /expect (@expect_point_raw _ _ P (s, t) rho ap pr).
Qed.

(* InstrumentKernel *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Lemma program_apply_kernel_wf (K : semType S S H H) d : state_wf d ->
  state_wf (apply_kernel K d).
Proof.
move => wd;
  exact: (vdistr_state_wf (apply K (state_of_wf wd))).
Qed.
Lemma complete_instrument_wp (O : finType) (M : O -> semType S S H H) :
  complete_instrument M -> forall s,
  (\sum_o (semantics.wp (M o) semantic_top s : 'End(H))) = \1.
Proof.
move => cm s;
  have test (rho : 'FD(H)) :
  \Tr ((\sum_o (semantics.wp (M o) semantic_top s : 'End(H))) \o rho) = \Tr rho.
  rewrite linear_suml linear_sum/=.
  under eq_bigr do rewrite wp_point - native_mass_expect.
  have w o := vdistr_state_wf (apply (M o) (cqstate.point s rho)).
  have h := cm (cqstate.point s rho) (vdistr_state_wf (cqstate.point s rho)).
  rewrite /sum_unary (raw_mass_finite (fun o => (w o).2.1)) in h.
  have hc := congr1 (fun r : R => r%:C) h.
  rewrite rmorph_sum in hc.
  have em o : (raw_mass (apply_kernel (M o) (cqstate.point s rho)))%:C =
    cqstate.mass (apply (M o) (cqstate.point s rho)).
    exact: (@raw_native_mass S H (apply (M o) (cqstate.point s rho))).
  have es : (\sum_o (raw_mass (apply_kernel (M o) (cqstate.point s rho)))%:C) =
    \sum_o cqstate.mass (apply (M o) (cqstate.point s rho)).
    apply: eq_bigr => o _;
    exact: em o.
  rewrite es in hc.
  by move: hc;
  rewrite raw_native_mass cqstate.point_mass.
apply/le_anti/andP;
  split;
  apply/lef_trden => rho;
  by rewrite test comp_lfun1l.
Qed.

Section Aggregate.
Variable (O : finType) (M : O -> semType S S H H).
Hypothesis cm : complete_instrument M.
Lemma instrument_row_tp s : (\sum_o sum (M o s)) \is tpmap.
Proof.
apply/tpmapP => X.
rewrite - [ (\sum_o sum (M o s)) X]comp_lfun1l dualso_trlfEV linear_sum/= soE.
have ee : (\sum_o (sum (M o s))^*o (\1 : 'End(H))) = \1.
  under eq_bigr do rewrite - wp_top_row.
  exact: complete_instrument_wp cm s.
by rewrite ee comp_lfun1l.
Qed.
Lemma instrument_row_summable s : summable (fun t => \sum_o M o s t).
Proof.
exact: (finite_summable (fun o => vdistr_summable (M o s))).
Qed.
Definition instrument_row_sum s := Summable.build (instrument_row_summable s).
Lemma instrument_row_positive s t : (0 : 'SO(H)) ⊑ instrument_row_sum s t.
Proof.
apply: sumv_ge0 => o _;
  exact: vdistr_ge0.
Qed.
Lemma instrument_row_bound s : `|sum (instrument_row_sum s)| <= 1.
Proof.
rewrite /instrument_row_sum/= (raw_sum_finite (fun o => vdistr_summable (M o s))).
apply: itnorm_qoP;
  apply: cptp_cptn;
  apply: cpmap_tpmap_cptp;
  last exact: instrument_row_tp.
rewrite - geso0_cpE;
  apply: sumv_ge0 => o _;
  exact: vdistr_sum_ge0.
Qed.
Definition instrument_row s : {vdistr S -> 'SO(H)} :=
  VDistr.build (f := instrument_row_sum s) (instrument_row_positive s) (instrument_row_bound s).
Definition instrument_kernel : semType S S H H := SemType instrument_row.
Lemma instrument_kernelE s t : instrument_kernel s t = \sum_o M o s t.
Proof.
by [].
Qed.
Lemma instrument_kernel_tp s : sum (instrument_kernel s) \is tpmap.
Proof.
change (sum (fun t => \sum_o M o s t) \is tpmap).
rewrite (raw_sum_finite (fun o => vdistr_summable (M o s))).
exact: instrument_row_tp.
Qed.
Lemma instrument_left_sum g (wg : state_wf g) :
  lift_left instrument_kernel g = (fun st => \sum_o lift_left (M o) g st).
Proof.
apply/funext => [[u v]];
  rewrite /lift_left.
under eq_sum do rewrite instrument_kernelE tenso_suml sum_soE.
apply: raw_sum_finite => o.

have inj : injective (fun s : S => (s, v)) by move => a b [] -> .
have h := @columns_summable _ _ Hjoint
    (product_kernel (M o) (@skip_sem S H)) (state_of_wf wg) (u, v).
have sh := summable_injective_restrict inj h.
have e : (fun s : S => product_kernel (M o) (@skip_sem S H) (s, v) (u, v) (g (s, v))) =
  (fun s : S => tenso Hjoint Hjoint (M o s u) (\:1 : 'SO(H)) (g (s, v))).
  by apply/funext => s;
  rewrite product_kernelE skip_semE eqxx.
by rewrite e in sh.
Qed.
Lemma instrument_right_sum g (wg : state_wf g) :
  lift_right instrument_kernel g = (fun st => \sum_o lift_right (M o) g st).
Proof.
apply/funext => [[u v]];
  rewrite /lift_right.
under eq_sum do rewrite instrument_kernelE tenso_sumr sum_soE.
apply: raw_sum_finite => o.
have inj : injective (fun s : S => (u, s)) by move => a b [] -> .
have h := @columns_summable _ _ Hjoint
    (product_kernel (@skip_sem S H) (M o)) (state_of_wf wg) (u, v).
have sh := summable_injective_restrict inj h.
have e : (fun s : S => product_kernel (@skip_sem S H) (M o) (u, s) (u, v) (g (u, s))) =
  (fun s : S => tenso Hjoint Hjoint (\:1 : 'SO(H)) (M o s v) (g (u, s))).
  by apply/funext => s;
  rewrite product_kernelE skip_semE eqxx.
by rewrite e in sh.
Qed.
Lemma instrument_left_idle g (wg : state_wf g) :
  (fun s => \sum_o right (lift_left (M o) g) s) = right g.
Proof.
have wf o := lift_left_wf (M o) wg.
have mf := @marginals_finite O S S H H (fun o => lift_left (M o) g) (fun o => (wf o).2.1).
rewrite - mf.2 - (instrument_left_sum wg) (lift_left_apply instrument_kernel wg).
rewrite (@product_apply_right instrument_kernel (@skip_sem S H) g wg instrument_kernel_tp).
have wr := (marginals_wf_statement wg).2.
change ((apply (@skip_sem S H) (state_of_wf wr) : S -> 'End(H)) = (state_of_wf wr : S -> 'End(H))).
by rewrite apply_skip.
Qed.
Lemma instrument_right_idle g (wg : state_wf g) :
  (fun s => \sum_o left (lift_right (M o) g) s) = left g.
Proof.
have wf o := lift_right_wf (M o) wg.
have mf := @marginals_finite O S S H H (fun o => lift_right (M o) g) (fun o => (wf o).2.1).
rewrite - mf.1 - (instrument_right_sum wg) (lift_right_apply instrument_kernel wg).
rewrite (@product_apply_left (@skip_sem S H) instrument_kernel g wg instrument_kernel_tp).
have wl := (marginals_wf_statement wg).1.
change ((apply (@skip_sem S H) (state_of_wf wl) : S -> 'End(H)) = (state_of_wf wl : S -> 'End(H))).
by rewrite apply_skip.
Qed.
End Aggregate.

End Model.

(* IndependentInstrument *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Definition mid (K L : kernel) g (wg : state_wf g) :=
  apply (product_kernel K L) (state_of_wf wg).
Lemma mid_wf K L g (wg : state_wf g) : state_wf (mid K L wg).
Proof.
exact: vdistr_state_wf.
Qed.
Lemma mids_sum_right (T : finType) (K : kernel)
  (N : T -> kernel) (cn : complete_instrument N) g (wg : state_wf g) :
  (fun uv => \sum_t mid K (N t) wg uv) = mid K (@instrument_kernel T N cn) wg.
Proof.
apply/funext => uv;
  rewrite /mid applyE.
symmetry;
  under eq_sum do rewrite product_kernelE instrument_kernelE tenso_sumr sum_soE.
apply: raw_sum_finite => t.
exact: (@columns_summable _ _ HK (product_kernel K (N t)) (state_of_wf wg) uv).
Qed.
Lemma mids_sum_left (O : finType) (M : O -> kernel)
  (L : kernel) (cm : complete_instrument M) g (wg : state_wf g) :
  (fun uv => \sum_o mid (M o) L wg uv) = mid (@instrument_kernel O M cm) L wg.
Proof.
apply/funext => uv;
  rewrite /mid applyE.
symmetry;
  under eq_sum do rewrite product_kernelE instrument_kernelE tenso_suml sum_soE.
apply: raw_sum_finite => o.
exact: (@columns_summable _ _ HK (product_kernel (M o) L) (state_of_wf wg) uv).
Qed.
Lemma mids_left (T : finType) (K : kernel)
  (N : T -> kernel) (cn : complete_instrument N)
  g (wg : state_wf g) :
  (fun s => \sum_t left (mid K (N t) wg) s) = apply_kernel K (left g).
Proof.
have mf := @marginals_finite T S S H H (fun t => mid K (N t) wg) (fun t => (mid_wf K (N t) wg).2.1).
rewrite - mf.1 (@mids_sum_right T K N cn g wg).
exact: (@product_apply_left K (@instrument_kernel T N cn) g wg (@instrument_kernel_tp T N cn)).
Qed.
Lemma mids_right (O : finType) (M : O -> kernel)
  (L : kernel) (cm : complete_instrument M)
  g (wg : state_wf g) :
  (fun s => \sum_o right (mid (M o) L wg) s) = apply_kernel L (right g).
Proof.
have mf := @marginals_finite O S S H H (fun o => mid (M o) L wg) (fun o => (mid_wf (M o) L wg).2.1).
rewrite - mf.2 (@mids_sum_left O M L cm g wg).
exact: (@product_apply_right (@instrument_kernel O M cm) L g wg (@instrument_kernel_tp O M cm)).
Qed.
Lemma mids_mass (O T : finType) (M : O -> kernel)
  (N : T -> kernel)
  (cm : complete_instrument M) (cn : complete_instrument N)
  g (wg : state_wf g) :
  \sum_o \sum_t raw_mass (mid (M o) (N t) wg) = raw_mass g.
Proof.
transitivity (\sum_o raw_mass (apply_kernel (M o) (left g))).
- apply: eq_bigr => o _.
  have e := @mids_left T (M o) N cn g wg.
  rewrite - e (@raw_mass_finite T S H (fun t => left (mid (M o) (N t) wg)) (fun t => (marginals_wf_statement (mid_wf (M o) (N t) wg)).1.2.1)).
  apply: eq_bigr => t _;
    exact: esym (marginals_mass_statement (mid_wf (M o) (N t) wg)).1.
- rewrite - (raw_mass_finite (fun o => (@program_apply_kernel_wf (M o) _ (marginals_wf_statement wg).1).2.1)).
  have e := @cm (left g) (marginals_wf_statement wg).1.
  rewrite e;
    exact: (marginals_mass_statement wg).1.
Qed.
End Model.

(* LocalKernelRewards *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Lemma left_wpE (K : kernel)
  (A : @joint_observable) (ea : effect A) st :
  kernel_pullback_left K A st =
  (semantics.wp (product_kernel K (@skip_sem S H)) (fun uv => ObsLf_Build (ea uv)) st : 'End(HK)).
Proof.
rewrite wpE.
rewrite (sum_curry (@term_summable _ _ HK (product_kernel K (@skip_sem S H)) (fun uv => ObsLf_Build (ea uv)) st)).
apply: eq_sum => u.
rewrite (fin_supp_sum (S := [fset st.2]%fset)).
- move => v;
    rewrite in_fset1 => nv.
  rewrite /term product_kernelE skip_semE (negbTE nv) dualso_tens dualso0 tenso0 soE;
    by [].
- rewrite psum1 /term product_kernelE skip_semE eqxx dualso_tens dualso1.
  by [].
Qed.
Lemma right_wpE (K : kernel)
  (A : @joint_observable) (ea : effect A) st :
  kernel_pullback_right K A st =
  (semantics.wp (product_kernel (@skip_sem S H) K) (fun uv => ObsLf_Build (ea uv)) st : 'End(HK)).
Proof.
rewrite wpE.
rewrite (sum_curry_swap (@term_summable _ _ HK (product_kernel (@skip_sem S H) K) (fun uv => ObsLf_Build (ea uv)) st)).
apply: eq_sum => v.
rewrite (fin_supp_sum (S := [fset st.1]%fset)).
- move => u;
    rewrite in_fset1 => nu.
  rewrite /term product_kernelE skip_semE (negbTE nu) dualso_tens dualso0 ten0so soE;
    by [].
- rewrite psum1 /term product_kernelE skip_semE eqxx dualso_tens dualso1.
  by [].
Qed.
Lemma left_effect (K : kernel) (A : @joint_observable) : effect A ->
  effect (kernel_pullback_left K A).
Proof.
move => ea st;
  rewrite (left_wpE K ea st);
  exact: is_obslf.
Qed.
Lemma right_effect (K : kernel) (A : @joint_observable) : effect A ->
  effect (kernel_pullback_right K A).
Proof.
move => ea st;
  rewrite (right_wpE K ea st);
  exact: is_obslf.
Qed.
Lemma left_pairing (K : kernel) (A : @joint_observable) g : effect A -> state_wf g ->
  reward_expect (kernel_pullback_left K A) g =
  reward_expect A (lift_left K g).
Proof.
move => ea wg;
  rewrite /reward_expect.
under eq_sum do rewrite (left_wpE K ea).
rewrite (lift_left_apply K wg).
have h := @expect_wp _ _ HK (product_kernel K (@skip_sem S H))
  (fun uv => ObsLf_Build (ea uv)) (state_of_wf wg).
exact (congr1 (fun z : C => Re z) h).
Qed.
Lemma right_pairing (K : kernel) (A : @joint_observable) g : effect A -> state_wf g ->
  reward_expect (kernel_pullback_right K A) g =
  reward_expect A (lift_right K g).
Proof.
move => ea wg;
  rewrite /reward_expect.
under eq_sum do rewrite (right_wpE K ea).
rewrite (lift_right_apply K wg).
have h := @expect_wp _ _ HK (product_kernel (@skip_sem S H) K)
  (fun uv => ObsLf_Build (ea uv)) (state_of_wf wg).
exact (congr1 (fun z : C => Re z) h).
Qed.
Lemma right_row_summable (K : kernel)
  (A : @joint_observable) (ea : effect A) st :
  summable (fun v => tenso HK HK (\:1 : 'SO(H)) (dualso (K st.2 v)) (A (st.1, v))).
Proof.
have inj : injective (fun v : S => (st.1, v)) by move => a b [] -> .
have h := @term_summable _ _ HK (product_kernel (@skip_sem S H) K) (fun uv => ObsLf_Build (ea uv)) st.
have sh := summable_injective_restrict inj h.
have e : (fun v : S => term (product_kernel (@skip_sem S H) K) (fun uv => ObsLf_Build (ea uv)) st (st.1, v)) =
  (fun v => tenso HK HK (\:1 : 'SO(H)) (dualso (K st.2 v)) (A (st.1, v))).
  by apply/funext => v;
  rewrite /term product_kernelE skip_semE eqxx dualso_tens dualso1.
by rewrite e in sh.
Qed.
Lemma pair_wpE (K L : kernel)
  (A : @joint_observable) (ea : effect A) st :
  kernel_pullback_left K (kernel_pullback_right L A) st =
  (semantics.wp (product_kernel K L) (fun uv => ObsLf_Build (ea uv)) st : 'End(HK)).
Proof.
rewrite wpE (sum_curry (@term_summable _ _ HK (product_kernel K L) (fun uv => ObsLf_Build (ea uv)) st)).
apply: eq_sum => u;
  rewrite /kernel_pullback_right.
rewrite (cvg_linearP_sum (f := fun X : 'End(HK) => tenso HK HK (dualso (K st.1 u)) (\:1 : 'SO(H)) X)).
- by move => a x y;
    rewrite linearP.
- exact: norm_bounded_cvg (right_row_summable L ea (u, st.2)).
- apply: eq_sum => v;
    rewrite /term product_kernelE dualso_tens.
  change (tenso HK HK (dualso (K st.1 u)) (\:1 : 'SO(H)) (tenso HK HK (\:1 : 'SO(H)) (dualso (L st.2 v)) (A (u, v))) = tenso HK HK (dualso (K st.1 u)) (dualso (L st.2 v)) (A (u, v))).
  by rewrite - comp_soE tenso_comp comp_so1l comp_so1r.
Qed.
Lemma pair_effect (K L : kernel)
  (A : @joint_observable) : effect A ->
  effect (kernel_pullback_left K (kernel_pullback_right L A)).
Proof.
move => ea st;
  rewrite (pair_wpE K L ea st);
  exact: is_obslf.
Qed.
Lemma pair_pairing (K L : kernel)
  (A : @joint_observable) g (ea : effect A) (wg : state_wf g) :
  reward_expect (kernel_pullback_left K (kernel_pullback_right L A)) g =
  reward_expect A (apply (product_kernel K L) (state_of_wf wg)).
Proof.
rewrite /reward_expect.
under eq_sum do rewrite (pair_wpE K L ea).
have h := @expect_wp _ _ HK (product_kernel K L) (fun uv => ObsLf_Build (ea uv)) (state_of_wf wg).
exact (congr1 (fun z : C => Re z) h).
Qed.
End Model.

(* ProjectiveCases *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Lemma complete_instrument_inhabited (O : finType) (M : O -> kernel) :
  complete_instrument M -> exists o : O, True.
Proof.
move => cm;
  case: (pselect (exists o : O, True)) => [h//|nh].
exfalso.
have no (o : O) : False by apply: nh;
  exists o.
pose v0 := @eb Hq (cast_ord dim_proper_cast ord0).
have nv : [<v0;
  v0>] = 1 by rewrite /v0 eb_dot eqxx.
pose v : 'NS(Hq) := NS_Build nv.
pose d := cqstate.point (@default_memory) ([>v; v<] : 'FD(Hq)).
have md : raw_mass d = 1.
  by rewrite /raw_mass - /(cqstate.mass d) /d cqstate.point_mass outp_trlf ns_dot.
have eq0 : sum_unary (fun o => apply_kernel (M o) d) = (fun => 0).
  apply/funext => st;
  rewrite /sum_unary;
  apply: big1 => o _;
  exfalso;
  exact: no o.
have z : raw_mass (fun _ : store => (0 : 'End(Hq))) = 0.
  rewrite /raw_mass;
  under eq_sum do rewrite linear0.
  by rewrite summable_sum_cst0 raddf0.
have h := cm d (vdistr_state_wf d).
by move: h;
  rewrite eq0 md z => /eqP;
  rewrite eq_sym oner_eq0.
Qed.

End Model.

(* RewardCases *)

Lemma effect_bounded (I : countType) (H : chsType) (A : I -> 'End(H)) :
  (forall i, A i \is obslf) -> bounded (assertion.embed A).
Proof.
move => ea;
  exact: (@effect_embedding_statement I H (fun i => ObsLf_Build (ea i))).2.
Qed.
Lemma reward_finite (O : finType) (I : countType) (H : chsType)
  (A : I -> 'End(H)) (f : O -> I -> 'End(H)) :
  (forall i, A i \is obslf) -> (forall o, state_wf (f o)) ->
  Re (sum (fun i => \Tr (A i \o (\sum_o f o i)))) =
  \sum_o Re (sum (fun i => \Tr (A i \o f o i))).
Proof.
move => ea wf.
under eq_sum do rewrite linear_sumr/= linear_sum/=.
rewrite (raw_sum_finite (fun o => bounded_trace_summable (effect_bounded ea) (wf o).1 (wf o).2.1)).
exact: raddf_sum.
Qed.

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Lemma measurement_mass_sum (O : finType) (M : O -> kernel)
  g (mid : O -> @joint_state) :
  complete_instrument M -> state_wf g -> (forall o, state_wf (mid o)) ->
  (forall o, left (mid o) = apply_kernel (M o) (left g)) ->
  \sum_o raw_mass (mid o) = raw_mass g.
Proof.
move => cm wg wm ml.
have wl := (marginals_wf_statement wg).1.
have h := @cm _ wl;
  rewrite /sum_unary (raw_mass_finite (fun o => (apply_kernel_wf (M o) wl).2.1)) in h.
have em o : raw_mass (apply_kernel (M o) (left g)) = raw_mass (mid o).
  have t := (@marginals_mass_statement store store Hq Hq _ (wm o)).1.
  by rewrite - ml.
have e : \sum_o raw_mass (apply_kernel (M o) (left g)) = \sum_o raw_mass (mid o).
  by apply: eq_bigr => o _;
  exact: em.
by rewrite e (@marginals_mass_statement store store Hq Hq g wg).1 in h.
Qed.

End Model.

(* RewardRules *)

Lemma effect_reward_order (I : countType) (H : chsType) (A B : I -> 'End(H)) g :
  (forall i, A i \is obslf) -> (forall i, B i \is obslf) -> state_wf g ->
  (forall i, A i ⊑ B i) ->
  Re (sum (fun i => \Tr (A i \o g i))) <= Re (sum (fun i => \Tr (B i \o g i))).
Proof.
move => ea eb wg ab;
  have ba := (effect_cost ea).2;
  have bb := (effect_cost eb).2.
have order : le (assertion.embed A) (assertion.embed B).
  move => i;
  split;
  first by rewrite /assertion.embed /block_embed /domain /= comp_lfun1l.
  by rewrite /assertion.embed /block_embed /domain /finite_part /compressed /= !comp_lfun1l !comp_lfun1r.
have h := @expect_mono_statement I H (assertion.embed A) (assertion.embed B) g
  (admissible_bounded_statement ba) (admissible_bounded_statement bb) wg order.
by move: h;
  rewrite (bounded_expect_statement ba wg) (bounded_expect_statement bb wg) lee_fin.
Qed.

Lemma joint_wp_effect c1 c2 (A : @joint_observable) :
  effect A -> effect (joint_wp c1 c2 A).
Proof.
move => ea st;
  rewrite (@joint_wpE c1 c2 A st).
change ((semantics.wp (joint_kernel c1 c2) (fun i => ObsLf_Build (ea i)) st : 'End(Hjoint)) \is obslf).
exact: is_obslf.
Qed.
Lemma joint_witness_sub c1 c2 (g : @joint_state) :
  @ast c1 -> @ast c2 -> state_wf g ->
  exact_witness c1 c2 g (joint_run c1 c2 g).
Proof.
move => ac1 ac2 wg;
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
split;
  first exact: @run_preserves_state_statement c1 _ wl.
split;
  first exact: @run_preserves_state_statement c2 _ wr.
split;
  first exact: @joint_run_wf c1 c2 g wg.
split;
  first exact: @product_run_left c1 c2 g wg ac2.
exact: @product_run_right c1 c2 g wg ac1.
Qed.

(* IndependentRewardCases *)

(* MeasurementProperty *)

(* PositiveBoundedWP *)

Lemma embed_positive (I : countType) (H : chsType) (A : I -> 'End(H)) :
  nonnegative (assertion.embed A) <-> forall i, A i \is psdlf.
Proof.
split.
- move => [wa na] i;
    move: (na i).
  by rewrite /lower_bound /block_lower_bound /compressed /assertion.embed /block_embed /domain /finite_part /=
    rmorph0 scale0r comp_lfun1l comp_lfun1r psdlfE.
- move => pa;
    split.
  + move => i;
      exact: psdlf_herm (pa i).
  + move => i;
      rewrite /lower_bound /block_lower_bound /compressed /assertion.embed /block_embed /domain /finite_part /=
    rmorph0 scale0r comp_lfun1l comp_lfun1r - psdlfE.
    exact: pa.
Qed.

Lemma joint_wp_nonnegative c1 c2 (A : @joint_observable) :
  joint_bounded A -> nonnegative (assertion.embed A) ->
  nonnegative (assertion.embed (joint_wp c1 c2 A)).
Proof.
move => ba na;
  apply/(proj2 (embed_positive _));
  move => i.
have pa := proj1 (embed_positive _) na.
have [M [mp bounds]] := bounded_positive_bound ba.
rewrite joint_wpE psdlfE.
apply: raw_positive_sum.
- move => j;
    rewrite psdlfE.
  apply: cp_ge0.
  by rewrite - psdlfE;
    exact: pa.
- exact: (@bounded_wp_row_summable _ _ Hjoint (joint_kernel c1 c2) A M mp bounds i).
Qed.

(* PartialBudgetAlgebra *)

Section Pair.
Context {I J : countType}{H K : chsType}.
Let HK := @default_tchsType H K.
Lemma exact_partial_mass (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  exact_coupling d e g -> partial_coupling (raw_mass g) d e g.
Proof.
move => [wd[we[wg[ml mr]]]].
have [lm rm] := @marginals_mass_statement I J H K g wg;
  rewrite ml in lm;
  rewrite mr in rm.
split;
  first exact: raw_mass_ge0 wg.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wg.
split;
  first by rewrite lm.
split;
  first by rewrite rm.
split;
  first by rewrite ml => i.
split;
  first by rewrite mr => i.
by rewrite lm rm.
Qed.
Lemma partial_zero (b : R) : 0 <= b -> partial_coupling b
  (fun _ : I => (0 : 'End(H))) (fun _ : J => (0 : 'End(K))) (fun _ : I * J => (0 : 'End(HK))).
Proof.
move => b0;
  have wd := vdistr_state_wf (@bottom I H).
have we := vdistr_state_wf (@bottom J K).
have wg := vdistr_state_wf (@bottom [the countType of (I * J)%type] HK).
have [zl zr] := @marginals_zero I J H K.
split;
  first exact: b0.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wg.
split;
  first by rewrite mass_zero_state.
split;
  first by rewrite mass_zero_state.
split;
  first by rewrite zl => i.
split;
  first by rewrite zr => i.
by rewrite !mass_zero_state add0r addr0.
Qed.
Lemma partial_enlarge_budget (a b : R)(d0 d : I -> 'End(H))(e0 e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling a d0 e0 g -> state_wf d -> state_wf e -> 0 <= b ->
  raw_mass d <= b -> raw_mass e <= b ->
  state_le d0 d -> state_le e0 e ->
  (raw_mass d - raw_mass d0) + (raw_mass e - raw_mass e0) <= b - a ->
  partial_coupling b d e g.
Proof.
move => [_[wd0[we0[wg[_[_[ml[mr defect]]]]]]]] wd we b0 md me ld re residual.
split;
  first exact: b0.
split;
  first exact: wd.
split;
  first exact: we.
split;
  first exact: wg.
split;
  first exact: md.
split;
  first exact: me.
split;
  first by move => i;
  exact: le_trans (ml i)(ld i).
split;
  first by move => j;
  exact: le_trans (mr j)(re j).
have h := lerD defect residual.
have el : (raw_mass d0 + raw_mass e0) + ((raw_mass d - raw_mass d0) + (raw_mass e - raw_mass e0)) = raw_mass d + raw_mass e by ring.
have er : (a + raw_mass g) + (b - a) = b + raw_mass g by ring.
by move: h;
  rewrite el er.
Qed.
Lemma partial_add (a b : R)(d1 d2 : I -> 'End(H))(e1 e2 : J -> 'End(K))(g1 g2 : I * J -> 'End(HK)) :
  partial_coupling a d1 e1 g1 -> partial_coupling b d2 e2 g2 ->
  state_wf (fun i => d1 i + d2 i) -> state_wf (fun j => e1 j + e2 j) ->
  partial_coupling (a + b) (fun i => d1 i + d2 i)(fun j => e1 j + e2 j)(fun st => g1 st + g2 st).
Proof.
move => pa pb wd we.
have pc (o : bool) : partial_coupling (if o then a else b) (if o then d1 else d2) (if o then e1 else e2) (if o then g1 else g2) by case: o;
  [exact: pa | exact: pb].
have wdl : state_wf (fun i => \sum_o (if o then d1 else d2)i) by under eq_fun do rewrite big_bool/=.
have wer : state_wf (fun j => \sum_o (if o then e1 else e2)j) by under eq_fun do rewrite big_bool/=.
have sb : \sum_o (if o then a else b) = a + b by rewrite big_bool.
have h := @finite_partial_budget bool I J H K (fun o => if o then a else b)
  (fun o => if o then d1 else d2)(fun o => if o then e1 else e2)(fun o => if o then g1 else g2)
  pc wdl wer (a + b) sb.
have ed : (fun i => \sum_o (if o then d1 else d2) i) = (fun i => d1 i + d2 i) by apply/funext => i;
  rewrite big_bool.
have ee : (fun j => \sum_o (if o then e1 else e2) j) = (fun j => e1 j + e2 j) by apply/funext => i;
  rewrite big_bool.
have eg : (fun st => \sum_o (if o then g1 else g2) st) = (fun st => g1 st + g2 st) by apply/funext => i;
  rewrite big_bool.
by move: h;
  rewrite ed ee eg.
Qed.
End Pair.

(* PartialMeasurementCases *)

(* PartialOneSidedCases *)

(* PartialRules *)

Lemma program_run_abort (d : @unary_state) :
  run Abort d = fun => 0.
Proof.
apply/funext => t;
  rewrite /run /run_kernel /denote /=.
under eq_sum do rewrite abort_semE soE.
exact: summable_sum_cst0.
Qed.
Lemma zero_nonnegative : @nonnegative
  [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint zero.
Proof.
split;
  first by move => i;
  exact: is_hermlf.
move => i;
  rewrite /lower_bound /block_lower_bound /compressed
  /zero /block_zero /block_embed /domain /finite_part /=
  rmorph0 scale0r comp_lfun0r comp_lfun0l.
exact: le_refl _.
Qed.
Lemma partial_zero_left (d : @unary_state) : state_wf d ->
  @partial_coupling ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq 1 (fun => 0) d (fun => 0).
Proof.
move => wd;
  have wz : state_wf (fun _ : ((Countable.clone cmem _) * (Countable.clone cmem _))%type => (0 : 'End(Hjoint))).
  exact: vdistr_state_wf (@bottom [the countType of ((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint).
have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq _ wz.
rewrite zl zr in wl wr.
split;
  first exact: ler01.
split;
  first exact: wl.
split;
  first exact: wd.
split;
  first exact: wz.
split;
  first by rewrite mass_zero_state.
split;
  first exact: wd.2.2.
split;
  first by rewrite zl => i.
split;
  first by rewrite zr => i;
  rewrite - psdlfE;
  exact: wd.1.
rewrite !mass_zero_state add0r addr0.
exact: wd.2.2.
Qed.
Lemma partial_zero_right (d : @unary_state) : state_wf d ->
  @partial_coupling ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq 1 d (fun => 0) (fun => 0).
Proof.
move => wd;
  have h := partial_zero_left wd.
have [b [wz [_ [wj [mz [md [ml [mr defect]]]]]]]] := h.
have [zl zr] := @marginals_zero ((Countable.clone cmem _)) ((Countable.clone cmem _)) Hq Hq.
split;
  first exact: b.
split;
  first exact: wd.
split;
  first exact: wz.
split;
  first exact: wj.
split;
  first exact: md.
split;
  first exact: mz.
split;
  first by rewrite zl => i;
  rewrite - psdlfE;
  exact: wd.1.
split;
  first by rewrite zr => i.
by rewrite [X in X <= _]addrC.
Qed.

(* ProductBackwardRules *)

(* PrimitiveRules *)

(* SamplingRules *)

Lemma apply_kernel_zero (I J : choiceType) (H K : chsType) (k : semType I J H K) :
  apply_kernel k (fun => 0) = (fun => 0).
Proof.
apply/funext => j;
  rewrite /apply_kernel /run_kernel.
under eq_sum do rewrite linear0.
exact: summable_sum_cst0.
Qed.
Lemma apply_kernel_scale (I J : countType) (H : chsType) (k : semType I J H H)
  (d : I -> 'End(H)) (a : R) : state_wf d ->
  apply_kernel k (scale_state a d) = scale_state a (apply_kernel k d).
Proof.
move => wd;
  apply/funext => j;
  rewrite /apply_kernel /run_kernel /scale_state.
under eq_sum do rewrite linearZ/=.
exact: raw_sumZ _ (@columns_summable I J H k (state_of_wf wd) j).
Qed.

(* SequenceRules *)

Lemma compose_witness c1 c2 d1 d2 (g out mid : @joint_state) :
  state_wf g -> exact_witness c1 c2 g mid ->
  exact_witness d1 d2 mid out ->
  exact_witness (Sequence c1 d1) (Sequence c2 d2) g out.
Proof.
move => wg em eo.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite /exact_witness (@run_sequence c1 d1 (left g) wl) (@run_sequence c2 d2 (right g) wr).
rewrite - em.2.2.2.1 - em.2.2.2.2.
exact: eo.
Qed.

(* UnaryProjective *)

Lemma unary_subnormalized (P Q : @unary_assertion) c :
  unary_valid P c Q -> forall d, state_wf d ->
  (unary_expect Q (run c d) <= unary_expect P d)%E.
Proof.
move => [ap [aq [ac v]]] d wd.
have m0 := raw_mass_ge0 wd.
case: (eqVneq (mass d) 0) => [mz|mnz].
- have dz : d = fun => 0 := raw_mass0 wd mz.
  by rewrite dz run_zero /unary_expect !expect_zero_state.
- have mp : 0 < mass d by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass d)^-1)%R d.
  have nn : normalized n := normalize_state wd mp.
  have cost := v n nn.
  have back : scale_state (mass d) n = d.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  have me0 : (0 <= (mass d)%:E)%E by rewrite lee_fin.
  have h := lee_wpmul2l me0 cost.
  rewrite /unary_expect
    - (@expect_state_scale _ _ (mass d) Q (run c n) m0 aq (run_preserves_state_statement c nn.1))
    - (@expect_state_scale _ _ (mass d) P n m0 ap nn.1) back in h.
  by rewrite - (run_scale c (mass d) nn.1) back in h.
Qed.
Lemma unary_projective_embedding_statement :
  forall X Y c, ast c ->
  (unary_projective_valid X c Y <->
   unary_valid (projective X) c
     (unary_embed (fun s => \1 - (Y s : 'End(Hq))))).
Proof.
move => X Y c ac.
have ef s : (\1 - (Y s : 'End(Hq))) \is obslf := cplmt_obs (Y s).
have nq := (effect_cost ef).1.
have ap := admissible_nonnegative_statement (projective_admissible_statement X).
have aq := admissible_nonnegative_statement nq.
split.
- move => v;
    split;
    first exact: ap.
  split;
    first exact: aq.
  split;
    first exact: ac.
  move => d nd;
    have [z|inf] := @projective_expect_cases _ _ X d nd.1.
  + have sx := proj1 (@projective_zero_statement _ _ X d nd.1) z.
    have sy := v d nd.1 sx.
    by rewrite /unary_expect (proj2 (@projective_complement_zero _ _ Y _ (run_preserves_state_statement c nd.1)) sy) z.
  + by rewrite /unary_expect inf leey.
- move => u;
  move => d wd sx.
  have h := @unary_subnormalized _ _ c u d wd.
  apply/(proj1 (@projective_complement_zero _ _ Y _ (run_preserves_state_statement c wd))).
  have z := proj2 (@projective_zero_statement _ _ X d wd) sx.
  have nn := expect_nonnegative_statement nq (run_preserves_state_statement c wd).
  apply/eqP;
    rewrite eq_le nn andbT.
  by move: h;
    rewrite /unary_expect z.
Qed.
Lemma iqhl_ast_unary_statement :
  forall P Q c,
  nonnegative P -> nonnegative Q -> ast c ->
  (iqhl_valid P c Q <-> unary_valid P c Q).
Proof.
move => P Q c np nq ac; split.
- move => [_ [_ H]].
  split; first exact: admissible_nonnegative_statement np.
  split; first exact: admissible_nonnegative_statement nq.
  split => // d nd.
  exact: H d nd.1.
- move => u.
  split => //; split => //.
  exact: (@unary_subnormalized P Q c u).
Qed.

Lemma iqhl_projective_embedding_statement :
  forall X Y c,
  ast c -> (unary_projective_valid X c Y <->
    iqhl_valid (projective X) c (unary_embed (fun s => \1 - (Y s : 'End(Hq))))).
Proof.
move => X Y c ac.
have ef s : (\1 - (Y s : 'End(Hq))) \is obslf := cplmt_obs (Y s).
apply: iff_trans (@unary_projective_embedding_statement X Y c ac) _.
symmetry.
exact: (@iqhl_ast_unary_statement _ _ c (projective_admissible_statement X) (effect_cost ef).1 ac).
Qed.

Section Limits.
Context {I : countType} {H : chsType}.
Variable good : (I -> 'End(H)) -> Prop.
Variables exit step : (I -> 'End(H)) -> I -> 'End(H).
Hypotheses (good_wf : forall g, good g -> state_wf g)
  (step_good : forall g, good g -> good (step g))
  (exit_wf : forall g, good g -> state_wf (exit g))
  (mass_split : forall g, good g -> raw_mass (exit g) + raw_mass (step g) <= raw_mass g).
Fixpoint positiveExitLimits_cut n (g : I -> 'End(H)) : I -> 'End(H) :=
  match n with 0 => fun => 0 | n.+1 => fun i => exit g i + positiveExitLimits_cut n (step g) i end.
Lemma cut_positive n g : good g -> forall i, positiveExitLimits_cut n g i \is psdlf.
Proof.
elim: n g => [g gg i|n IH g gg i];
  first exact: is_psdlf.
apply: psdlfD;
  first exact: (exit_wf gg).1.
exact: IH _ (step_good gg) i.
Qed.
Lemma cut_summable n g : good g -> summable (positiveExitLimits_cut n g).
Proof.
elim: n g => [g gg|n IH g gg];
  first exact: summable_zero_subproof.
exact: summable_funD (exit_wf gg).2.1 (IH _ (step_good gg)).
Qed.
Lemma positiveExitLimits_cut_mass n g : good g -> raw_mass (positiveExitLimits_cut n g) <= raw_mass g.
Proof.
elim: n g => [g gg|n IH g gg].
- have z : raw_mass (positiveExitLimits_cut 0 g) = 0.
    rewrite /raw_mass /positiveExitLimits_cut;
    under eq_sum do rewrite linear0.
    by rewrite summable_sum_cst0 raddf0.
  rewrite z;
    exact: raw_mass_ge0 (good_wf gg).
- have e : raw_mass (positiveExitLimits_cut n.+1 g) = raw_mass (exit g) + raw_mass (positiveExitLimits_cut n (step g)).
    exact: (@raw_mass_add I H (exit g) (positiveExitLimits_cut n (step g)) (exit_wf gg).2.1 (@cut_summable n (step g) (step_good gg))).
  rewrite e;
    exact: le_trans (lerD (lexx _) (IH _ (step_good gg))) (mass_split gg).
Qed.
Lemma positiveExitLimits_cut_wf n g : good g -> state_wf (positiveExitLimits_cut n g).
Proof.
move => gg;
  split;
  first exact: cut_positive gg.
split;
  first exact: cut_summable gg.
exact: le_trans (@positiveExitLimits_cut_mass n g gg) (good_wf gg).2.2.
Qed.
Lemma cut_monotone n g : good g -> forall i, positiveExitLimits_cut n g i ⊑ positiveExitLimits_cut n.+1 g i.
Proof.
elim: n g => [g gg i|n IH g gg i].
- rewrite /= addr0 - psdlfE;
    exact: (exit_wf gg).1.
- exact: levD (lexx _) (IH _ (step_good gg) i).
Qed.
Lemma cut_nondecreasing g (gg : good g) : nondecreasing_seq (fun n => state_of_wf (@positiveExitLimits_cut_wf n g gg)).
Proof.
apply/nondecreasing_seqP => n;
  apply/levdP => i;
  exact: @cut_monotone n g gg i.
Qed.
Definition output g (gg : good g) := chain_sup (fun n => state_of_wf (@positiveExitLimits_cut_wf n g gg)).
Lemma output_wf g (gg : good g) : state_wf (output gg).
Proof.
exact: vdistr_state_wf.
Qed.
Lemma output_cvg g (gg : good g) :
  (state_of_wf (@positiveExitLimits_cut_wf n g gg) : {summable I -> 'End(H)}) @[n --> \oo] -->
  (output gg : {summable I -> 'End(H)}).
Proof.
rewrite /output /chain_sup vdlimE.
- exact: cvgP (chain_converges (cut_nondecreasing gg)).
- exact: chain_converges (cut_nondecreasing gg).
Qed.
Variable X : I -> 'FP(H).
Hypothesis exit_supported : forall g, good g -> forall i, X i \o exit g i \o X i = exit g i.
Lemma cut_supported n g : good g -> forall i, X i \o positiveExitLimits_cut n g i \o X i = positiveExitLimits_cut n g i.
Proof.
elim: n g => [g gg i|n IH g gg i];
  first by rewrite /positiveExitLimits_cut !comp_lfun0r comp_lfun0l.
by rewrite /positiveExitLimits_cut - /positiveExitLimits_cut comp_lfunDr comp_lfunDl (exit_supported gg) (IH _ (step_good gg)).
Qed.
Lemma output_supported g (gg : good g) : forall i, X i \o output gg i \o X i = output gg i.
Proof.
move => i;
  apply: (closed_cvg _ (@block_support_closed I H i (X i)) _ _ (@output_cvg g gg)).
apply: nearW => n;
  exact: @cut_supported n g gg i.
Qed.
End Limits.

(* ExitCostLimits *)

Section Cost.
Context {I : countType} {H : chsType}.
Variable good : (I -> 'End(H)) -> Prop.
Variables exit step : (I -> 'End(H)) -> I -> 'End(H).
Hypotheses (good_wf : forall g, good g -> state_wf g)
  (step_good : forall g, good g -> good (step g))
  (exit_wf : forall g, good g -> state_wf (exit g))
  (mass_split : forall g, good g -> raw_mass (exit g) + raw_mass (step g) <= raw_mass g).
Variables P Q : assertion.assertion I H.
Hypotheses (np : nonnegative P) (nq : nonnegative Q)
  (cost_step : forall g, good g -> (assertion.expect Q (exit g) + assertion.expect P (step g) <= assertion.expect P g)%E).
Lemma cut_cost n g : good g -> (assertion.expect Q (positiveExitLimits_cut exit step n g) <= assertion.expect P g)%E.
Proof.
elim: n g => [g gg|n IH g gg].
- rewrite /= expect_zero_state;
    exact: expect_nonnegative_statement np (good_wf gg).
- have we := exit_wf gg.
  have wc := @positiveExitLimits_cut_wf I H good exit step good_wf step_good exit_wf mass_split n (step g) (step_good gg).
  change (is_true (assertion.expect Q (fun i => (exit g i + positiveExitLimits_cut exit step n (step g) i)%R) <= assertion.expect P g)%E).
  rewrite (expect_add_state (admissible_nonnegative_statement nq) we.1 wc.1 we.2.1 wc.2.1).
  exact: le_trans (leeD (lexx _) (IH _ (step_good gg))) (cost_step gg).
Qed.
Lemma output_cost g (gg : good g) :
  (assertion.expect Q (@output I H good exit step good_wf step_good exit_wf mass_split g gg) <= assertion.expect P g)%E.
Proof.
change ([set rho : {summable I -> 'End(H)} | (assertion.expect Q rho <= assertion.expect P g)%E]
  (@output I H good exit step good_wf step_good exit_wf mass_split g gg : {summable I -> 'End(H)})).
refine (@closed_cvg nat _ _ _
  (fun n => (state_of_wf (@positiveExitLimits_cut_wf I H good exit step good_wf step_good exit_wf mass_split n g gg) : {summable I -> 'End(H)})) _
  (@expectation_sublevel_closed I H Q (assertion.expect P g)) _
  (@output I H good exit step good_wf step_good exit_wf mass_split g gg : {summable I -> 'End(H)})
  (@output_cvg I H good exit step good_wf step_good exit_wf mass_split g gg)).
apply: nearW => n;
  exact: @cut_cost n g gg.
Qed.
End Cost.

Section RestrictionCost.

Let store := (Countable.clone cmem _).
Let Hj := Hjoint.

Lemma positive_restrict_expect_le (P : @assertion) b
  (g : store * store -> 'End(Hj)) :
  nonnegative P -> state_wf g -> (assertion.expect P (coupling.mask b g) <= assertion.expect P g)%E.
Proof.
move => np wg.
have wt := @restrict_wf _ Hj b g wg.
have wf := @restrict_wf _ Hj (fun st => ~~b st) g wg.
have hf := @expect_nonnegative_statement _ Hj P _ np wf.
have e : (fun st => coupling.mask b g st + coupling.mask (fun st => ~~b st) g st) = g := restrict_complement b g.
have he := expect_add_state (admissible_nonnegative_statement np) wt.1 wf.1 wt.2.1 wf.2.1.
rewrite e in he;
  rewrite he.
exact: leeDl hf.
Qed.

End RestrictionCost.

(* ExitCutConstruction *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Variables (c1 c2 : command).
Variable active : store * store -> bool.
Variable Inv : @assertion.
Let exit := fun st => ~~ active st.
Definition exitCutConstruction_loop_good (g : store * store -> 'End(Hj)) : Prop :=
  state_wf g /\ (assertion.expect Inv g < +oo)%E.
Definition exitCutConstruction_step_relation (g h : store * store -> 'End(Hj)) : Prop :=
  exact_witness c1 c2 (coupling.mask active g) h /\
  (assertion.expect Inv h <= assertion.expect Inv (coupling.mask active g))%E.
Definition exitCutConstruction_loop_step (g : store * store -> 'End(Hj)) :=
  xget (fun _ : store * store => (0 : 'End(Hj))) [set h | exitCutConstruction_step_relation g h].
Hypothesis ni : nonnegative Inv.
Hypothesis body : valid (guard active Inv) c1 c2 Inv.
Lemma exitCutConstruction_loop_stepP g : exitCutConstruction_loop_good g -> exitCutConstruction_step_relation g (exitCutConstruction_loop_step g).
Proof.
move => gg;
  apply: xgetPex.
have wa := @restrict_wf _ Hj active g gg.1.
have [h [wh hc]] := @valid_subnormalized_statement _ _ _ _ body _ wa.
have sa : forall st, active st = false -> coupling.mask active g st = 0.
  by move => st he;
  rewrite /coupling.mask he.
change (is_true (assertion.expect Inv h <= assertion.expect (guard active Inv) (coupling.mask active g))%E) in hc.
rewrite (@guard_expect_statement _ Hj active Inv _ (admissible_nonnegative_statement ni) wa sa) in hc.
by exists h;
  split.
Qed.
Lemma exitCutConstruction_loop_step_good g : exitCutConstruction_loop_good g -> exitCutConstruction_loop_good (exitCutConstruction_loop_step g).
Proof.
move => gg;
  have sp := exitCutConstruction_loop_stepP gg;
  split;
  first exact: sp.1.2.2.1.
apply: (le_lt_trans sp.2).
exact: le_lt_trans (@positive_restrict_expect_le Inv active g ni gg.1) gg.2.
Qed.
Lemma exitCutConstruction_loop_step_mass g : exitCutConstruction_loop_good g -> raw_mass (exitCutConstruction_loop_step g) = raw_mass (coupling.mask active g).
Proof.
move => gg;
  have sp := exitCutConstruction_loop_stepP gg.
exact: (@exact_witness_mass c1 c2 _ _ body.1 (@restrict_wf _ Hj active g gg.1) sp.1).
Qed.
Fixpoint exitCutConstruction_loop_cut n (g : store * store -> 'End(Hj)) : store * store -> 'End(Hj) :=
  match n with
  | 0 => fun => 0
  | n.+1 => fun st => coupling.mask exit g st + exitCutConstruction_loop_cut n (exitCutConstruction_loop_step g) st
  end.
Lemma exitCutConstruction_loop_cut_positive n g : exitCutConstruction_loop_good g -> forall st, exitCutConstruction_loop_cut n g st \is psdlf.
Proof.
elim: n g => [g gg st|n IH g gg st];
  first exact: is_psdlf.
apply: psdlfD;
  first exact: (@restrict_positive _ Hj exit g gg.1.1 st).
exact: IH _ (exitCutConstruction_loop_step_good gg) st.
Qed.
Lemma exitCutConstruction_loop_cut_summable n g : exitCutConstruction_loop_good g -> summable (exitCutConstruction_loop_cut n g).
Proof.
elim: n g => [g gg|n IH g gg];
  first exact: summable_zero_subproof.
apply: summable_funD;
  first exact: (@validity_restrict_summable _ Hj exit g gg.1.2.1).
exact: IH _ (exitCutConstruction_loop_step_good gg).
Qed.
Lemma exitCutConstruction_loop_cut_mass n g : exitCutConstruction_loop_good g -> raw_mass (exitCutConstruction_loop_cut n g) <= raw_mass g.
Proof.
elim: n g => [g gg|n IH g gg].
- rewrite /= mass_zero_state;
    exact: raw_mass_ge0 gg.1.
- change (raw_mass (fun st => (coupling.mask exit g st + exitCutConstruction_loop_cut n (exitCutConstruction_loop_step g) st)%R) <= raw_mass g).
  rewrite (raw_mass_add (@validity_restrict_summable _ Hj exit g gg.1.2.1) (@exitCutConstruction_loop_cut_summable n (exitCutConstruction_loop_step g) (exitCutConstruction_loop_step_good gg))).
  apply: (le_trans (lerD (lexx _) (IH _ (exitCutConstruction_loop_step_good gg)))).
  rewrite (exitCutConstruction_loop_step_mass gg).
  have hm := @raw_mass_add _ Hj _ _ (@validity_restrict_summable _ Hj active g gg.1.2.1)
    (@validity_restrict_summable _ Hj exit g gg.1.2.1).
  rewrite (restrict_complement active g) in hm.
  by rewrite addrC - hm.
Qed.
Lemma exitCutConstruction_loop_cut_wf n g : exitCutConstruction_loop_good g -> state_wf (exitCutConstruction_loop_cut n g).
Proof.
move => gg;
  split;
  first exact: (@exitCutConstruction_loop_cut_positive n g gg).
split;
  first exact: (@exitCutConstruction_loop_cut_summable n g gg).
exact: le_trans (@exitCutConstruction_loop_cut_mass n g gg) gg.1.2.2.
Qed.
Lemma exitCutConstruction_loop_cut_support n g : exitCutConstruction_loop_good g -> forall st, exit st = false -> exitCutConstruction_loop_cut n g st = 0.
Proof.
elim: n g => [g|n IH g].
- by [].
- move => gg st hx.
  rewrite /exitCutConstruction_loop_cut - /exitCutConstruction_loop_cut /coupling.mask hx add0r.
  exact: IH _ (exitCutConstruction_loop_step_good gg) st hx.
Qed.
Lemma exitCutConstruction_loop_cut_expect n g : exitCutConstruction_loop_good g -> (assertion.expect Inv (exitCutConstruction_loop_cut n g) <= assertion.expect Inv g)%E.
Proof.
elim: n g => [g gg|n IH g gg].
- rewrite /= expect_zero_state;
    exact: expect_nonnegative_statement ni gg.1.
- change (assertion.expect Inv (fun st => (coupling.mask exit g st + exitCutConstruction_loop_cut n (exitCutConstruction_loop_step g) st)%R) <= assertion.expect Inv g)%E.
  have we := @restrict_wf _ Hj exit g gg.1.
  have wc := @exitCutConstruction_loop_cut_wf n (exitCutConstruction_loop_step g) (exitCutConstruction_loop_step_good gg).
  rewrite (expect_add_state (admissible_nonnegative_statement ni) we.1 wc.1 we.2.1 wc.2.1).
  apply: (le_trans (leeD (lexx _) (IH _ (exitCutConstruction_loop_step_good gg)))).
  apply: (le_trans (leeD (lexx _) (exitCutConstruction_loop_stepP gg).2)).
  have wa := @restrict_wf _ Hj active g gg.1.
  have he := expect_add_state (admissible_nonnegative_statement ni) wa.1 we.1 wa.2.1 we.2.1.
  rewrite (restrict_complement active g) in he.
  by rewrite addeC - he.
Qed.
Lemma exitCutConstruction_loop_cut_monotone n g : exitCutConstruction_loop_good g -> forall st, exitCutConstruction_loop_cut n g st ⊑ exitCutConstruction_loop_cut n.+1 g st.
Proof.
elim: n g => [g gg st|n IH g gg st].
- change (0%:VF ⊑ exitCutConstruction_loop_cut 1 g st);
    rewrite - psdlfE;
    exact: (@exitCutConstruction_loop_cut_positive 1 g gg st).
- change (coupling.mask exit g st + exitCutConstruction_loop_cut n (exitCutConstruction_loop_step g) st ⊑
  coupling.mask exit g st + exitCutConstruction_loop_cut n.+1 (exitCutConstruction_loop_step g) st).
  exact: levD (lexx _) (IH _ (exitCutConstruction_loop_step_good gg) st).
Qed.

Lemma exitCutConstruction_loop_cut_nondecreasing g (gg : exitCutConstruction_loop_good g) :
  nondecreasing_seq (fun n => state_of_wf (@exitCutConstruction_loop_cut_wf n g gg)).
Proof.
apply/nondecreasing_seqP => n;
  apply/levdP => st.
exact: @exitCutConstruction_loop_cut_monotone n g gg st.
Qed.
Definition exitCutConstruction_loop_limit g (gg : exitCutConstruction_loop_good g) :=
  chain_sup (fun n => state_of_wf (@exitCutConstruction_loop_cut_wf n g gg)).
Lemma exitCutConstruction_loop_limit_wf g (gg : exitCutConstruction_loop_good g) : state_wf (exitCutConstruction_loop_limit gg).
Proof.
exact: vdistr_state_wf.
Qed.
Lemma exitCutConstruction_loop_limit_cvg g (gg : exitCutConstruction_loop_good g) :
  (state_of_wf (@exitCutConstruction_loop_cut_wf n g gg) : {summable (store * store)%type -> 'End(Hj)}) @[n --> \oo] -->
  (exitCutConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hj)}).
Proof.
rewrite /exitCutConstruction_loop_limit /chain_sup vdlimE.
- exact: cvgP (chain_converges (exitCutConstruction_loop_cut_nondecreasing gg)).
- exact: chain_converges (exitCutConstruction_loop_cut_nondecreasing gg).
Qed.
Lemma exitCutConstruction_loop_limit_cost g (gg : exitCutConstruction_loop_good g) :
  (assertion.expect (guard exit Inv) (exitCutConstruction_loop_limit gg) <= assertion.expect Inv g)%E.
Proof.
change ([set rho : {summable (store * store)%type -> 'End(Hj)} | (assertion.expect (guard exit Inv) rho <= assertion.expect Inv g)%E] (exitCutConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hj)})).
refine (@closed_cvg nat _ _ _ (fun n => (state_of_wf (@exitCutConstruction_loop_cut_wf n g gg) : {summable (store * store)%type -> 'End(Hj)})) _ (@expectation_sublevel_closed [the countType of (store * store)%type] Hj (guard exit Inv) (assertion.expect Inv g)) _ (exitCutConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hj)}) (@exitCutConstruction_loop_limit_cvg g gg)).
apply: nearW => n.
change (is_true (assertion.expect (guard exit Inv) (exitCutConstruction_loop_cut n g) <= assertion.expect Inv g)%E).
have he := @guard_expect_statement _ Hj exit Inv (exitCutConstruction_loop_cut n g) (admissible_nonnegative_statement ni) (@exitCutConstruction_loop_cut_wf n g gg) (@exitCutConstruction_loop_cut_support n g gg).
rewrite he;
  exact: @exitCutConstruction_loop_cut_expect n g gg.
Qed.

End Model.

(* ExitSeriesRepresentation *)

Section Representation.
Context {I : countType} {H : chsType}.
Variable good : (I -> 'End(H)) -> Prop.
Variables exit step : (I -> 'End(H)) -> I -> 'End(H).
Hypotheses (good_wf : forall g, good g -> state_wf g)
  (step_good : forall g, good g -> good (step g))
  (exit_wf : forall g, good g -> state_wf (exit g))
  (mass_split : forall g, good g -> raw_mass (exit g) + raw_mass (step g) <= raw_mass g).
Let cuts := @positiveExitLimits_cut I H exit step.
Lemma good_iter k g : good g -> good (iter k step g).
Proof.
elim: k => [//|k IH gg];
  exact: step_good (IH gg).
Qed.
Lemma cut_prefix n g : cuts n g = (fun i => \sum_(k < n) exit (iter k step g) i).
Proof.
elim: n g => [g|n IH g];
  apply/funext => i;
  first by rewrite /cuts /positiveExitLimits_cut big_ord0.
change (exit g i + cuts n (step g) i = \sum_(k < n.+1) exit (iter k step g) i).
rewrite IH big_ord_recl.
congr (_ + _);
  apply: eq_bigr => k _;
  by rewrite iterSr.
Qed.
Definition term g (gg : good g) k : @state I H :=
  state_of_wf (exit_wf (good_iter k gg)).
Lemma term_prefix n g (gg : good g) :
  (\sum_(k < n) (term gg k : {summable I -> 'End(H)})) =
  (state_of_wf (@positiveExitLimits_cut_wf I H good exit step good_wf step_good exit_wf mass_split n g gg) : {summable I -> 'End(H)}).
Proof.
apply/summableP => i;
  rewrite summable_sumE.
change (\sum_(k < n) exit (iter k step g) i = cuts n g i).
by rewrite cut_prefix.
Qed.
Lemma terms_summable g (gg : good g) : summable (fun k => (term gg k : {summable I -> 'End(H)})).
Proof.
apply: (@prefix_summable {summable I -> 'End(H)} _ 1) => n.
have et k : `|term gg k : {summable I -> 'End(H)}| = (raw_mass (exit (iter k step g)))%:C.
  rewrite - mass_l1 mass_norm.
  exact: esym (raw_mass_norm (exit_wf (good_iter k gg)).1 (exit_wf (good_iter k gg)).2.1).
under eq_bigr do rewrite et.
rewrite - rmorph_sum/= - (@raw_mass_finite [the finType of 'I_n] I H (fun k => exit (iter k step g)) (fun k => (exit_wf (good_iter k gg)).2.1)).
rewrite - cut_prefix lecR;
  exact: (@positiveExitLimits_cut_wf I H good exit step good_wf step_good exit_wf mass_split n g gg).2.2.
Qed.
Lemma output_series g (gg : good g) :
  (@output I H good exit step good_wf step_good exit_wf mass_split g gg : {summable I -> 'End(H)}) =
  sum (fun k => (term gg k : {summable I -> 'End(H)})).
Proof.
have hc := @output_cvg I H good exit step good_wf step_good exit_wf mass_split g gg.
have hs := prefix_cvg (terms_summable gg).
move: hs;
  under eq_cvg do rewrite term_prefix;
  move => hs.
exact: cvg_unique hc hs.
Qed.
Lemma linear_terms_summable (W : completeNormedModType C)
  (f : {linear {summable I -> 'End(H)} -> W})
  (bf : forall x, `|f x| <= `|x|) g (gg : good g) :
  summable (fun k => f (term gg k : {summable I -> 'End(H)})).
Proof.
apply: (summable_norm_dom (terms_summable gg)) => k;
  exact: bf.
Qed.
Lemma output_linear_series (W : completeNormedModType C)
  (f : {linear {summable I -> 'End(H)} -> W})
  (bf : forall x, `|f x| <= `|x|) g (gg : good g) :
  f (@output I H good exit step good_wf step_good exit_wf mass_split g gg : {summable I -> 'End(H)}) =
  sum (fun k => f (term gg k : {summable I -> 'End(H)})).
Proof.
rewrite output_series.
change (f (sum (Summable.build (terms_summable gg))) =
  sum (f \o Summable.build (terms_summable gg))%FUN).
apply: summable_linear_sumG;
  exists 1;
  split;
  first exact: ltr01.
by move => x;
  rewrite mul1r;
  exact: bf.
Qed.
End Representation.

(* FiniteLoopAgreement *)

Section LinearObservation.
Context{V : vectType C}.
Variable F : 'End(V).
Variable x : V.
Fixpoint orbit_seq n : seq V := if n is k.+1 then iter k F x::orbit_seq k else [::].
Lemma orbit_seq_size n : size (orbit_seq n) = n.
Proof.
by elim: n => //=n -> .
Qed.
Lemma orbit_seq_mem n v : v \in orbit_seq n <-> exists k, (k < n)%N /\ v = iter k F x.
Proof.
elim: n v => [|n IH]v/=.
- split;
    first by rewrite in_nil.
  by move => [k[]];
    rewrite ltn0.
- rewrite in_cons;
    split.
  + move/orP => [/eqP -> |/IH[k[kn -> ]]].
    * by exists n;
        split;
        first exact: ltnSn.
    * exists k;
        split => //;
        exact: ltnW kn.
  + move => [k[kn -> ]];
      case: (ltngtP k n) => [lt|gt|eq].
    * apply/orP;
        right;
        apply/IH;
        by exists k.
    * by move: kn;
        rewrite ltnS leqNgt gt.
    * by subst k;
        rewrite eqxx.
Qed.
Lemma orbit_dependence : exists k, (k <= dim V)%N /\ iter k F x \in <<orbit_seq k>>%VS.
Proof.
case: (pselect (exists k, (k <= dim V)%N /\ iter k F x \in <<orbit_seq k>>%VS)) => // ne.
have ind n : (n <= (dim V).+1)%N -> free (orbit_seq n).
  elim: n => [|n IH]le;
  first exact: nil_free.
  rewrite /=free_cons;
  apply/andP;
  split.
- apply/negP => dep;
    apply: ne;
    exists n;
    split;
    last exact: dep.
    by move: le;
    rewrite ltnS.
- apply: IH;
    exact: leq_trans (leqnSn n)le.
  have fr := ind (dim V).+1(leqnn _).
  have di := dimvS (subvf (<<orbit_seq (dim V).+1>>%VS)).
  move: fr;
    rewrite /free orbit_seq_size => /eqP df.
  by move: di;
    rewrite df dimvf ltnn.
Qed.
Lemma orbit_span_stable k : iter k F x \in <<orbit_seq k>>%VS ->
  (F @: <<orbit_seq k>> <= <<orbit_seq k>>)%VS.
Proof.
move => dep;
  rewrite limg_span;
  apply/span_subvP => v/mapP[u /orbit_seq_mem[j[jk -> ]] -> ].
rewrite - iterS;
  case: (ltngtP j.+1 k) => [lt|gt|eq].
- apply: memv_span;
    apply/orbit_seq_mem;
    by exists j.+1.
- have kj : (k <= j)%N by move: gt;
    rewrite ltnS.
  by have := leq_ltn_trans kj jk;
    rewrite ltnn.
- by rewrite eq.
Qed.
Lemma orbit_span_all k : iter k F x \in <<orbit_seq k>>%VS ->
  forall n, iter n F x \in <<orbit_seq k>>%VS.
Proof.
move => dep;
  have stable := orbit_span_stable dep.
have base : x \in <<orbit_seq k>>%VS.
  case: k dep stable => [|k]dep stable;
  first exact: dep.
  apply: memv_span;
  apply/orbit_seq_mem;
  exists 0%N;
  by split.
elim => [|n IH]//;
  apply: (subvP stable);
  exact: memv_img IH.
Qed.
Lemma linear_observation_finite (ell : 'Hom(V, C)) :
  (forall n, (n < dim V)%N -> ell (iter n F x) = 0) -> forall n, ell (iter n F x) = 0.
Proof.
move => initial;
  have[k[kdim dep]] := orbit_dependence.
have zero : {in <<orbit_seq k>>%VS, ell =1 (0 : 'Hom(V, C))}.
  apply/(span_lfunP _ _ _) => v /orbit_seq_mem[j[jk -> ]].
  rewrite lfunE;
  apply: initial;
  exact: leq_trans jk kdim.
move => n;
  have zn := zero _ (orbit_span_all dep n);
  by rewrite lfunE in zn.
Qed.
End LinearObservation.

Section QuantumLoop.
Context{H K : chsType}.
Variable M : 'QM(bool; H).
Variable N : 'QM(bool; K).
Variable E : 'QO(H).
Variable F : 'QO(K).
Local Notation V := ('End(H) * 'End(K))%type.
Definition finiteLoopAgreement_loop_step (z : V) : V :=
  (E (M true \o z.1 \o (M true)^A), F (N true \o z.2 \o (N true)^A)).
Lemma loop_step_linear : linear finiteLoopAgreement_loop_step.
Proof.
move => a[x y][u v];
  rewrite /finiteLoopAgreement_loop_step/=.
by rewrite !comp_lfunDr !comp_lfunDl - !comp_lfunZr - !comp_lfunZl !linearP.
Qed.
HB.instance Definition _ := GRing.isLinear.Build C V V *:%R finiteLoopAgreement_loop_step loop_step_linear.
Definition loop_observation (z : V) : C :=
  \Tr(M false \o z.1 \o (M false)^A) - \Tr(N false \o z.2 \o (N false)^A).
Lemma loop_observation_linear : linear loop_observation.
Proof.
move => a[x y][u v];
  rewrite /loop_observation/=.
rewrite !comp_lfunDr !comp_lfunDl - !comp_lfunZr - !comp_lfunZl !linearP/=.
rewrite /GRing.scale/=.
by ring.
Qed.
HB.instance Definition _ := GRing.isLinear.Build C V C *:%R loop_observation loop_observation_linear.
Lemma loop_step_iter n (rho : 'End(H))(sigma : 'End(K)) :
  iter n (vector.linfun finiteLoopAgreement_loop_step)(rho, sigma) =
  (iter n (fun x => E (M true \o x \o (M true)^A))rho,
  iter n (fun x => F (N true \o x \o (N true)^A))sigma).
Proof.
by elim: n => [|n IH]//=;
  rewrite lfunE IH.
Qed.
Lemma quantum_loop_observation_finite (rho : 'End(H))(sigma : 'End(K)) :
  (forall n, (n < (dim H)^2 + (dim K)^2)%N ->
  \Tr(M false \o iter n (fun x => E (M true \o x \o (M true)^A))rho \o (M false)^A) =
  \Tr(N false \o iter n (fun x => F (N true \o x \o (N true)^A))sigma \o (N false)^A)) ->
  forall n,
  \Tr(M false \o iter n (fun x => E (M true \o x \o (M true)^A))rho \o (M false)^A) =
  \Tr(N false \o iter n (fun x => F (N true \o x \o (N true)^A))sigma \o (N false)^A).
Proof.
move => initial.
have dv : dim V = ((dim H)^2 + (dim K)^2)%N.
  by rewrite /=!expnS expn0 !muln1.
have z : forall n, vector.linfun loop_observation (iter n (vector.linfun finiteLoopAgreement_loop_step)(rho, sigma)) = 0.
  apply: linear_observation_finite => n;
  rewrite dv => hn.
  rewrite loop_step_iter lfunE.
  change (\Tr(M false \o iter n (fun x => E (M true \o x \o (M true)^A))rho \o (M false)^A) - \Tr(N false \o iter n (fun x => F (N true \o x \o (N true)^A))sigma \o (N false)^A) = 0).
  by rewrite (initial n hn) subrr.
move => n;
  have zn := z n.
rewrite loop_step_iter lfunE in zn.
change (\Tr(M false \o iter n (fun x => E (M true \o x \o (M true)^A))rho \o (M false)^A) - \Tr(N false \o iter n (fun x => F (N true \o x \o (N true)^A))sigma \o (N false)^A) = 0) in zn.
by move/eqP : zn;
  rewrite subr_eq0 => /eqP.
Qed.
End QuantumLoop.

(* UnaryLoopCuts *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Variable M : bool -> kernel.
Variable body : command.
Hypothesis cm : complete_instrument M.
Definition exit (d : S -> 'End(H)) := apply_kernel (M false) d.
Definition unaryLoopCuts_next (d : S -> 'End(H)) := run body (apply_kernel (M true) d).
Lemma unaryLoopCuts_next_wf d : state_wf d -> state_wf (unaryLoopCuts_next d).
Proof.
move => wd;
  exact: (@run_preserves_state_statement body _ (apply_kernel_wf (M true) wd)).
Qed.
Lemma exit_wf d : state_wf d -> state_wf (exit d).
Proof.
exact: apply_kernel_wf.
Qed.
Lemma instrument_mass d : state_wf d -> raw_mass (exit d) + raw_mass (apply_kernel (M true) d) = raw_mass d.
Proof.
move => wd;
  have h := @cm d wd.
rewrite /sum_unary (raw_mass_finite (fun o => (apply_kernel_wf (M o) wd).2.1)) big_bool in h.
by rewrite /exit addrC.
Qed.
Lemma mass_split d : state_wf d -> raw_mass (exit d) + raw_mass (unaryLoopCuts_next d) <= raw_mass d.
Proof.
move => wd;
  apply: (le_trans (lerD (lexx _) (@run_mass_le body _ (apply_kernel_wf (M true) wd)))).
by rewrite instrument_mass.
Qed.
Definition unaryLoopCuts_cut := @positiveExitLimits_cut S H exit unaryLoopCuts_next.
Lemma unaryLoopCuts_cut_wf n d : state_wf d -> state_wf (unaryLoopCuts_cut n d).
Proof.
exact: (@positiveExitLimits_cut_wf S H state_wf exit unaryLoopCuts_next (fun d wd => wd) unaryLoopCuts_next_wf exit_wf mass_split n d).
Qed.
Lemma unaryLoopCuts_cut_mass n d : state_wf d -> raw_mass (unaryLoopCuts_cut n d) <= raw_mass d.
Proof.
exact: (@positiveExitLimits_cut_mass S H state_wf exit unaryLoopCuts_next (fun d wd => wd) unaryLoopCuts_next_wf exit_wf mass_split n d).
Qed.
Lemma next_add d e : state_wf d -> state_wf e -> unaryLoopCuts_next (fun s => d s + e s) = (fun s => unaryLoopCuts_next d s + unaryLoopCuts_next e s).
Proof.
move => wd we;
  rewrite /unaryLoopCuts_next (apply_add (M true) wd we).
exact: (@run_add body _ _ (apply_kernel_wf (M true) wd) (apply_kernel_wf (M true) we)).
Qed.
Lemma next_mono d e : state_wf d -> state_wf e -> state_le d e -> state_le (unaryLoopCuts_next d)(unaryLoopCuts_next e).
Proof.
move => wd we de;
  exact: (@run_mono body _ _ (apply_kernel_wf (M true) wd) (apply_kernel_wf (M true) we) (apply_mono (M true) wd we de)).
Qed.
Lemma cut_add n d e : state_wf d -> state_wf e -> unaryLoopCuts_cut n (fun s => d s + e s) = (fun s => unaryLoopCuts_cut n d s + unaryLoopCuts_cut n e s).
Proof.
elim: n d e => [d e wd we|n IH d e wd we];
  first by apply/funext => s;
  rewrite /unaryLoopCuts_cut/= addr0.
change ((fun s => exit (fun t => d t + e t)s + unaryLoopCuts_cut n (unaryLoopCuts_next (fun t => d t + e t))s) = (fun s => (exit d s + unaryLoopCuts_cut n (unaryLoopCuts_next d)s) + (exit e s + unaryLoopCuts_cut n (unaryLoopCuts_next e)s))).
rewrite /exit (apply_add (M false) wd we) (next_add wd we) (IH _ _ (unaryLoopCuts_next_wf wd) (unaryLoopCuts_next_wf we)).
by apply/funext => s;
  rewrite addrACA.
Qed.
Lemma cut_mono n d e : state_wf d -> state_wf e -> state_le d e -> state_le (unaryLoopCuts_cut n d)(unaryLoopCuts_cut n e).
Proof.
elim: n d e => [d e wd we de s|n IH d e wd we de s];
  first exact: lexx.
change (exit d s + unaryLoopCuts_cut n (unaryLoopCuts_next d)s ⊑ exit e s + unaryLoopCuts_cut n (unaryLoopCuts_next e)s).
apply: levD;
  first exact: (@apply_mono S S H (M false) d e wd we de s).
exact: IH _ _ (unaryLoopCuts_next_wf wd) (unaryLoopCuts_next_wf we) (next_mono wd we de) s.
Qed.
Lemma cut_residual_mass n d0 d : state_wf d0 -> state_wf d -> state_le d0 d ->
  raw_mass (unaryLoopCuts_cut n d) - raw_mass (unaryLoopCuts_cut n d0) <= raw_mass d - raw_mass d0.
Proof.
move => w0 wd dd;
  have wr := residual_wf wd w0 dd.
have eqd : (fun i => d0 i + (d i - d0 i)) = d by apply/funext => i;
  rewrite addrC subrK.
have h := unaryLoopCuts_cut_mass n wr;
  have er := cut_add n w0 wr;
  rewrite eqd in er.
have wm := unaryLoopCuts_cut_wf n w0;
  have wn := unaryLoopCuts_cut_wf n wr.
have mass := congr1 (@mass S H) er;
  rewrite (raw_mass_add wm.2.1 wn.2.1) in mass.
rewrite (coupling.raw_mass_difference w0.2.1 wd.2.1) in h;
  by rewrite mass addrAC subrr add0r.
Qed.
End Model.

(* UnaryLoopLimits *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Variables (M : bool -> kernel)(body loop : command).
Hypotheses (cm : complete_instrument M)(rl : loop_realizes loop M body).
Lemma iter_live n (d : S -> 'End(H)) :
  iter n (@unaryLoopCuts_next M body) d = live_state (M true)body n d.
Proof.
elim: n => [//|n IH];
  by rewrite iterS /= IH.
Qed.
Definition limit d (wd : state_wf d) :=
  @output S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd.
Lemma limit_run d (wd : state_wf d) :
  (limit wd : S -> 'End(H)) = run loop d.
Proof.
have he := @output_series S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd.
have ss := @terms_summable S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd.
apply/funext => s;
  rewrite (@rl d wd) /loop_output.
change ((limit wd : {summable S -> 'End(H)}) s = sum (fun n => apply_kernel (M false)(live_state (M true)body n d)s)).
rewrite /limit he (sum_summableE s (summable_cvg (f := Summable.build ss))).
apply: eq_sum => n.
change (apply_kernel (M false)(iter n (@unaryLoopCuts_next M body) d)s = apply_kernel (M false)(live_state (M true)body n d)s).
by rewrite iter_live.
Qed.
Lemma cut_run_cvg d (wd : state_wf d) :
  (state_of_wf (@unaryLoopCuts_cut_wf M body cm n d wd) : {summable S -> 'End(H)}) @[n-->\oo] -->
  (state_of_wf (@run_preserves_state_statement loop d wd) : {summable S -> 'End(H)}).
Proof.
have hh := @output_cvg S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd.
have e : (limit wd : {summable S -> 'End(H)}) = (state_of_wf (@run_preserves_state_statement loop d wd) : {summable S -> 'End(H)}).
  apply/summableP => s;
  change (limit wd s = run loop d s).
  exact (congr1 (fun f : S -> 'End(H) => f s) (@limit_run d wd)).
have ec n : (state_of_wf (@unaryLoopCuts_cut_wf M body cm n d wd) : {summable S -> 'End(H)}) =
  (state_of_wf (@positiveExitLimits_cut_wf S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) n d wd) : {summable S -> 'End(H)}).
  by apply/summableP => s.
under eq_cvg do rewrite ec.
rewrite - e;
  exact: hh.
Qed.
Lemma cut_run_le n d (wd : state_wf d) :
  state_le (@unaryLoopCuts_cut M body n d) (run loop d).
Proof.
have hu := chain_sup_upper
  (@cut_nondecreasing S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd) n.
move => s;
  have h := levdP1 hu s.
change (is_true (@unaryLoopCuts_cut M body n d s ⊑ limit wd s)) in h.
rewrite - (@limit_run d wd);
  exact: h.
Qed.
End Model.

(* UnaryAstLoops *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Variables (M : bool -> kernel) (body loop : command).
Hypotheses (cm : complete_instrument M) (rl : loop_realizes loop M body)
  (al : @ast loop).
Lemma loop_unfold d (wd : state_wf d) :
  run loop d = (fun s => exit M d s + run loop (unaryLoopCuts_next M body d) s).
Proof.
have wn := @unaryLoopCuts_next_wf M body d wd.
have wd1 := @cut_run_cvg M body loop cm rl d wd.
have wn1 := @cut_run_cvg M body loop cm rl _ wn.
move: wd1;
  rewrite - cvg_shiftS => wd1.
apply/funext => s.
have hd : (unaryLoopCuts_cut M body n.+1 d s) @[n-->\oo] --> run loop d s.
  exact: (@summableE_cvg S R C [the normedModType C of 'End(H)] nat \oo eventually_filter _ _ wd1 s).
have hn : (exit M d s + unaryLoopCuts_cut M body n (unaryLoopCuts_next M body d) s) @[n-->\oo] --> exit M d s + run loop (unaryLoopCuts_next M body d) s.
  apply: cvgD;
  first exact: cvg_cst.
  exact: (@summableE_cvg S R C [the normedModType C of 'End(H)] nat \oo eventually_filter _ _ wn1 s).
exact: cvg_unique hd hn.
Qed.
Lemma body_range_mass d (wd : state_wf d) :
  raw_mass (unaryLoopCuts_next M body d) = raw_mass (apply_kernel (M true) d).
Proof.
have wn := @unaryLoopCuts_next_wf M body d wd.
have we := @exit_wf M d wd.
have wr := @run_preserves_state_statement loop (unaryLoopCuts_next M body d) wn.
have h := congr1 (@raw_mass S H) (@loop_unfold d wd).
rewrite (raw_mass_add we.2.1 wr.2.1) (@al d wd) (@al _ wn) in h.
have ins := @instrument_mass M cm d wd.
have he := congr1 (fun x => x - raw_mass (exit M d)) (eq_trans (esym h) (esym ins)).
have cancel (x y : R) : (x + y) - x = y by ring.
by rewrite !cancel in he.
Qed.
Lemma body_dominated_mass d e (wd : state_wf d) (we : state_wf e)
  (ed : state_le e (apply_kernel (M true) d)) :
  raw_mass (run body e) = raw_mass e.
Proof.
have wm := @apply_kernel_wf (M true) d wd.
have h := @run_residual_mass body e (apply_kernel (M true) d) we wm ed.
have em := @body_range_mass d wd.
change (is_true (raw_mass (run body (apply_kernel (M true) d)) - raw_mass (run body e) <= raw_mass (apply_kernel (M true) d) - raw_mass e)) in h.
rewrite em lerD2l lerN2 in h.
apply/le_anti/andP;
  split;
  last exact: h.
exact: run_mass_le we.
Qed.
Lemma finite_mass n d (wd : state_wf d) :
  raw_mass (unaryLoopCuts_cut M body n d) + raw_mass (iter n (unaryLoopCuts_next M body) d) = raw_mass d.
Proof.
elim: n d wd => [d wd|n IH d wd].
- have z : raw_mass (unaryLoopCuts_cut M body 0 d) = 0.
    rewrite /unaryLoopCuts_cut/= /raw_mass;
    under eq_sum do rewrite linear0.
    by rewrite summable_sum_cst0.
  by rewrite z add0r.
- have wn := @unaryLoopCuts_next_wf M body d wd.
  have we := @exit_wf M d wd.
  have wc := @unaryLoopCuts_cut_wf M body cm n (unaryLoopCuts_next M body d) wn.
  change (raw_mass (fun s => exit M d s + unaryLoopCuts_cut M body n (unaryLoopCuts_next M body d)s) + raw_mass (iter n.+1(unaryLoopCuts_next M body)d) = raw_mass d).
  rewrite (raw_mass_add we.2.1 wc.2.1) - addrA iterSr (IH _ wn) (body_range_mass wd).
  exact: (@instrument_mass M cm d wd).
Qed.
Lemma unaryAstLoops_live_mass_cvg d (wd : state_wf d) :
  (raw_mass (live_state (M true) body n d)) @[n-->\oo] --> 0.
Proof.
have hc := @cut_run_cvg M body loop cm rl d wd.
have hm : (raw_mass (unaryLoopCuts_cut M body n d)) @[n-->\oo] --> raw_mass d.
  have h := @continuous_cvg nat _ _ \oo eventually_filter
    (fun n => (state_of_wf (@unaryLoopCuts_cut_wf M body cm n d wd) : {summable S -> 'End(H)}))
    (fun rho : {summable S -> 'End(H)} => raw_mass rho)
    (state_of_wf (@run_preserves_state_statement loop d wd) : {summable S -> 'End(H)})
    (@raw_mass_continuous S H _) hc.
  by rewrite (@al d wd) in h.
have he n : raw_mass (live_state (M true) body n d) = raw_mass d - raw_mass (unaryLoopCuts_cut M body n d).
  have h := finite_mass n wd;
  rewrite (@iter_live M body n d) in h.
  by rewrite - h addrAC subrr add0r.
under eq_cvg do rewrite he.
have h : (raw_mass d - raw_mass (unaryLoopCuts_cut M body n d)) @[n-->\oo] --> raw_mass d - raw_mass d.
  exact: cvgB (cvg_cst _) hm.
by rewrite subrr in h.
Qed.
End Model.

Section Limit.
Context {I : countType}{H : chsType}.
Variable good : (I -> 'End(H)) -> Prop.
Variables exit step : (I -> 'End(H)) -> I -> 'End(H).
Hypotheses (gwf : forall g, good g -> state_wf g)
  (sg : forall g, good g -> good (step g)) (ew : forall g, good g -> state_wf (exit g))
  (ms : forall g, good g -> raw_mass (exit g) + raw_mass (step g) <= raw_mass g).
Variables P Q : I -> 'End(H).
Hypotheses (ep : forall i, P i \is obslf)(eq : forall i, Q i \is obslf).
Local Notation rew := (@reward I H).
Hypothesis rs : forall g, good g -> rew P g <= rew Q (exit g) + rew P (step g).
Lemma reward_mass A g : (forall i, A i \is obslf) -> state_wf g -> rew A g <= raw_mass g.
Proof.
move => ea wg.
have ub i : A i ⊑ (1 : R)%:C *: \1 by rewrite rmorph1 scale1r;
  exact: obslf_le1.
have h := @reward_mass_bound I H A g 1 (effect_cost ea).2 ub wg.1 wg.2.1.
by rewrite mul1r in h.
Qed.
Lemma finite_reward n g : good g -> rew P g <= rew Q (positiveExitLimits_cut exit step n g) + rew P (iter n step g).
Proof.
elim: n g => [g gg|n IH g gg].
- have z : rew Q (positiveExitLimits_cut exit step 0 g) = 0.
    rewrite /reward/=;
    under eq_sum do rewrite comp_lfun0r linear0.
    by rewrite summable_sum_cst0 raddf0.
  by rewrite z add0r.
- have we := ew gg.
  have wc := @positiveExitLimits_cut_wf I H good exit step gwf sg ew ms n (step g)(sg gg).
  change (rew P g <= rew Q (fun i => exit g i + positiveExitLimits_cut exit step n (step g)i) + rew P (iter n.+1 step g)).
  rewrite (@reward_add I H Q _ _ (effect_cost eq).2 we.1 wc.1 we.2.1 wc.2.1) - addrA iterSr.
  exact: le_trans (rs gg) (lerD (lexx _) (IH _ (sg gg))).
Qed.
Lemma output_reward g (gg : good g)
  (vanish : (raw_mass (iter n step g)) @[n-->\oo] --> 0) :
  rew P g <= rew Q (@output I H good exit step gwf sg ew ms g gg).
Proof.
pose out := @output I H good exit step gwf sg ew ms g gg.
pose cuts n := state_of_wf (@positiveExitLimits_cut_wf I H good exit step gwf sg ew ms n g gg).
have hc := @output_cvg I H good exit step gwf sg ew ms g gg.
have hq := @expect_cvg I H (fun i => ObsLf_Build (eq i)) cuts out hc.
have hr : (rew Q (positiveExitLimits_cut exit step n g)) @[n-->\oo] --> rew Q out.
  apply: continuous_cvg;
  first exact: re_continuous.
  exact: hq.
have hsum : (rew Q (positiveExitLimits_cut exit step n g) + raw_mass (iter n step g)) @[n-->\oo] --> rew Q out + 0.
  exact: cvgD hr vanish.
rewrite addr0 in hsum.
apply: (@closed_cvg nat _ \oo eventually_filter (fun n => rew Q (positiveExitLimits_cut exit step n g) + raw_mass (iter n step g)) [set x : R | rew P g <= x] (@closed_ge R (rew P g)) _ _ hsum).
apply: nearW => n.
have gi := @good_iter I H good step sg n g gg.
exact: le_trans (finite_reward n gg) (lerD (lexx _) (reward_mass ep (gwf gi))).
Qed.
End Limit.

(* IndependentLoopConstruction *)
(* ModelWhileLimits *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.

Lemma model_unroll_increasing b c s :
  nondecreasing_seq (fun n => @denote (unroll b c n) s).
Proof.
move => m n mn;
  apply/levdP => t.
change (denote (unroll b c m) s t ⊑
  denote (unroll b c n) s t).
rewrite !denote_unroll.
have h := @while_sem_iter_homo Hq b (denote c) s m n mn.
exact: (levdP1 h t).
Qed.
Lemma model_unroll_upper b c n s :
  @denote (unroll b c n) s ⊑ @denote (While b c) s.
Proof.
apply/levdP => t.
have h := denote_while_unroll_le b c n s.
exact: (levdP1 h t).
Qed.
Lemma model_unroll_pointwise b c s t :
  (@denote (unroll b c n) s t) @[n --> \oo] -->
  @denote (While b c) s t.
Proof.
under eq_cvg do rewrite denote_unroll.
rewrite /= - while_sem_limEE.
apply: summableE_is_cvg;
  exact: while_sem_is_cvg.
Qed.
Lemma model_unroll_apply_cvg b c (rho : @state store Hq) :
  (apply (@denote (unroll b c n)) rho : {summable store -> 'End(Hq)}) @[n --> \oo] -->
  (apply (@denote (While b c)) rho : {summable store -> 'End(Hq)}).
Proof.
apply: apply_cvg_monotone.
- exact: model_unroll_increasing.
- exact: model_unroll_upper.
- exact: model_unroll_pointwise.
Qed.
End Model.

(* NativeWhileUnroll *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hq := Hq.
Lemma run_abort (g : store -> 'End(Hq)) :
  @run Abort g = fun => 0.
Proof.
apply/funext => s;
  rewrite /run /run_kernel.
under eq_sum do rewrite /denote abort_semE soE.
exact: summable_sum_cst0.
Qed.
Lemma run_unrollS b c n (g : store -> 'End(Hq)) :
  state_wf g ->
  @run (unroll b c n.+1) g =
  (fun s => coupling.mask (fun u => ~~esem b u) g s +
  run (unroll b c n)
  (run c (coupling.mask (esem b) g)) s).
Proof.
move => wg.
change (run (Conditional b (Sequence c (unroll b c n)) Skip) g = (fun s => coupling.mask (fun u => ~~esem b u) g s + run (unroll b c n) (run c (coupling.mask (esem b) g)) s)).
rewrite (@run_conditional b _ _ g wg)
  (@run_sequence c _ _ (@restrict_wf _ Hq (esem b) g wg))
  (@run_skip _ (@restrict_wf _ Hq (fun u => ~~esem b u) g wg)).
by apply/funext => s;
  rewrite addrC.
Qed.
End Model.

(* LeftLoopConstruction *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Variables (b : bexpr) (c : command).
Variable Inv : @assertion.
Let active := fun st : store * store => esem b st.1.
Let exit := fun st : store * store => ~~active st.
Hypothesis ni : nonnegative Inv.
Hypothesis body : valid (guard active Inv) c Skip Inv.
Let good := @exitCutConstruction_loop_good Inv.
Let step := @exitCutConstruction_loop_step c Skip active Inv.
Let cut := @exitCutConstruction_loop_cut c Skip active Inv.
Lemma left_cut_marginals n g : good g ->
  left (cut n g) = run (unroll b c n) (left g) /\
  state_le (right (cut n g)) (right g).
Proof.
elim: n g => [g gg|n IH g gg].
- split.
  + have [zl zr] := @marginals_zero store store Hq Hq.
    by rewrite /cut /exitCutConstruction_loop_cut /left zl run_abort.
  + move => s;
      change (marginal_right (fun _ : store * store => (0 : 'End(Hj))) s ⊑ right g s).
    have [zl zr] := @marginals_zero store store Hq Hq.
    rewrite zr - psdlfE;
      exact: (marginals_wf_statement gg.1).2.1.
- have sg := @exitCutConstruction_loop_step_good c Skip active Inv ni body g gg.
  have [il ir] := IH _ sg.
  have wg := @exitCutConstruction_loop_cut_wf c Skip active Inv ni body n (step g) sg.
  have we := @restrict_wf _ Hj exit g gg.1.
  have wa := @restrict_wf _ Hj active g gg.1.
  have [ml mr] := @marginals_add store store Hq Hq
    (coupling.mask exit g) (cut n (step g)) we.2.1 wg.2.1.
  have sp := @exitCutConstruction_loop_stepP c Skip active Inv ni body g gg.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g gg.1.
  split.
  + change (marginal_left (fun st => coupling.mask exit g st + cut n (step g) st) = run (unroll b c n.+1) (left g)).
    have el := sp.1.2.2.2.1.
    rewrite /left in il el.
    rewrite ml il el.
    rewrite (@run_unrollS b c n _ wl).
    rewrite /exit /active.
    have lr1 := @left_restrict (esem b) g.
    have lr0 := @left_restrict (fun s => ~~esem b s) g.
    rewrite /left in lr1 lr0.
    by rewrite lr1 lr0.
  + move => s.
    change (marginal_right (fun st => coupling.mask exit g st + cut n (step g) st) s ⊑ right g s).
    rewrite mr.
    apply: (le_trans (levD (lexx _) (ir s))).
    rewrite /right sp.1.2.2.2.2 (@run_skip _ (marginals_wf_statement wa).2).
    have he := @marginals_add store store Hq Hq
      (coupling.mask active g) (coupling.mask exit g) wa.2.1 we.2.1.
    have er := he.2.
    rewrite (restrict_complement active g) in er.
    have ers := congr1 (fun f : store -> 'End(Hq) => f s) er.
    change (marginal_right g s = marginal_right (coupling.mask active g) s + marginal_right (coupling.mask exit g) s) in ers.
    by rewrite addrC - ers.
Qed.
Lemma left_limit_marginals g (gg : good g) :
  left (@exitCutConstruction_loop_limit c Skip active Inv ni body g gg) =
  run (While b c) (left g) /\
  state_le (right (@exitCutConstruction_loop_limit c Skip active Inv ni body g gg)) (right g).
Proof.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g gg.1.
have cc := @exitCutConstruction_loop_limit_cvg c Skip active Inv ni body g gg.
pose out := @exitCutConstruction_loop_limit c Skip active Inv ni body g gg.
split.
- have cl : (left_summable (state_of_wf (@exitCutConstruction_loop_cut_wf c Skip active Inv ni body n g gg))) @[n --> \oo] -->
  left_summable out.
  apply: continuous_cvg _ cc;
    exact: left_summable_continuous.
  have en n : left_summable (state_of_wf (@exitCutConstruction_loop_cut_wf c Skip active Inv ni body n g gg)) =
    (apply (@denote (unroll b c n)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    apply/summableP => st;
    rewrite left_summableE.
    change (left (cut n g) st = run (unroll b c n) (left g) st).
    by rewrite (@left_cut_marginals n g gg).1.
  move: cl;
    under eq_cvg do rewrite en;
    move => cl.
  have e : left_summable out =
    (apply (@denote (While b c)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    exact: cvg_unique cl (@model_unroll_apply_cvg b c (state_of_wf wl)).
  apply/funext => st;
    have h := congr1 (fun f : {summable store -> 'End(Hq)} => f st) e.
  by rewrite left_summableE in h.
- move => s.
  have cr : (right_summable (state_of_wf (@exitCutConstruction_loop_cut_wf c Skip active Inv ni body n g gg)) s) @[n --> \oo] -->
    right_summable out s.
    apply: summableE_cvg.
    apply: continuous_cvg _ cc;
    exact: right_summable_continuous.
  apply: (closed_cvg _ (@closed_lef Hq (right g s)) _ _ cr).
  apply: nearW => n;
    rewrite right_summableE.
  exact: (@left_cut_marginals n g gg).2.
Qed.
Lemma left_limit_exact g (gg : good g) : @ast (While b c) ->
  exact_witness (While b c) Skip g
  (@exitCutConstruction_loop_limit c Skip active Inv ni body g gg).
Proof.
move => aw.
have wo := @exitCutConstruction_loop_limit_wf c Skip active Inv ni body g gg.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g gg.1.
have [le re] := @left_limit_marginals g gg.
have [wlo wro] := @marginals_wf_statement _ _ Hq Hq _ wo.
have [mlo mro] := @marginals_mass_statement _ _ Hq Hq _ wo.
have [mlg mrg] := @marginals_mass_statement _ _ Hq Hq g gg.1.
rewrite /left /right in le re.
have em : raw_mass (right (@exitCutConstruction_loop_limit c Skip active Inv ni body g gg)) = raw_mass (right g).
  rewrite mro - mlo le (@aw _ wl) mlg - mrg;
  reflexivity.
have er := state_le_mass_eq wro wr re em.
split;
  first exact: run_preserves_state_statement wl.
split;
  first exact: run_preserves_state_statement wr.
split;
  first exact: wo.
split;
  first exact: le.
by rewrite (@run_skip _ wr) er.
Qed.
End Model.

(* NativeLocalSemantics *)

Lemma superop_denP (H K : chsType)(E F : 'SO(H, K)) :
  (forall rho : 'FD(H), E rho = F rho) -> E = F.
Proof.
move => test;
  apply/(proj1 (@so_psdP H K E F)) => rho pr.
case z : (\Tr rho == 0).
- have rz : rho = 0 by apply/eqP/trlf0_eq0;
    split;
    [by rewrite - psdlfE|exact: eqP z].
  by rewrite rz !linear0.
- have nz : \Tr rho != 0 by rewrite z.
  have pos : 0 <= \Tr rho := psdlf_trlf pr.
  have ps : (\Tr rho)^-1 *: rho \is psdlf.
    apply: psdlfZ;
    last exact: pr.
    by rewrite invr_ge0.
  have tr : \Tr ((\Tr rho)^-1 *: rho) = 1 by rewrite linearZ/= mulVf.
  have dn : (\Tr rho)^-1 *: rho \is denlf by apply/denlfP;
    split => //;
    rewrite tr.
  have h := test (DenLf_Build dn).
  change (E ((\Tr rho)^-1 *: rho) = F ((\Tr rho)^-1 *: rho)) in h.
  rewrite !linearZ/= in h.
  have ni : ((\Tr rho : C)^-1 != 0)%R by rewrite invr_eq0.
  exact (@scalerI C [the lmodType C of 'End(K)] _ ni _ _ h).
Qed.

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let HK := Hjoint.
Lemma product_slet_left (K L : kernel) :
  product_kernel (slet K L)(@skip_sem S H) = slet (product_kernel K (@skip_sem S H))(product_kernel L (@skip_sem S H)).
Proof.
apply/semtypeP => [[s t]];
  apply/vdistrP => [[u v]].
change (tenso HK HK (sum (fun i => L i u :o K s i)) (skip_sem t v) =
  sum (fun ij : S * S => product_kernel L (@skip_sem S H)ij (u, v) :o product_kernel K (@skip_sem S H)(s, t)ij)).
have ss := @composition_kernel_summable (S * S)%type (S * S)%type (S * S)%type HK
  (product_kernel K (@skip_sem S H))(product_kernel L (@skip_sem S H))(s, t)(u, v).
rewrite (cvg_linearP_sum (f := (tenso HK HK)^~(skip_sem t v))).
- exact: linear_tensor.
- exact: norm_bounded_cvg (@composition_kernel_summable S S S H K L s u).
- rewrite (sum_curry ss);
    apply: eq_sum => i.
  rewrite (fin_supp_sum (S := [fset t]%fset)).
  + move => j;
      rewrite in_fset1 => nj.
    by rewrite !product_kernelE !skip_semE /= (negbTE nj) tenso0 comp_so0r.
  + rewrite psum1 !product_kernelE !skip_semE /= eqxx.
    case tv : (v == t).
    * by rewrite tenso_comp comp_so1r.
    * by rewrite !tenso0 comp_so0l.
Qed.
Lemma product_slet_right (K L : kernel) :
  product_kernel (@skip_sem S H)(slet K L) = slet (product_kernel (@skip_sem S H) K)(product_kernel (@skip_sem S H) L).
Proof.
apply/semtypeP => [[s t]];
  apply/vdistrP => [[u v]].
change (tenso HK HK (skip_sem s u)(sum (fun i => L i v :o K t i)) =
  sum (fun ij : S * S => product_kernel (@skip_sem S H) L ij (u, v) :o product_kernel (@skip_sem S H) K (s, t)ij)).
have ss := @composition_kernel_summable (S * S)%type (S * S)%type (S * S)%type HK
  (product_kernel (@skip_sem S H) K)(product_kernel (@skip_sem S H) L)(s, t)(u, v).
rewrite (cvg_linearP_sum (f := tenso HK HK (skip_sem s u))).
- exact: linear_tenso.
- exact: norm_bounded_cvg (@composition_kernel_summable S S S H K L t v).
- rewrite (sum_curry_swap ss);
    apply: eq_sum => i.
  rewrite (fin_supp_sum (S := [fset s]%fset)).
  + move => j;
      rewrite in_fset1 => nj.
    by rewrite !product_kernelE !skip_semE /= (negbTE nj) ten0so comp_so0r.
  + rewrite psum1 !product_kernelE !skip_semE /= eqxx.
    case tv : (u == s).
    * by rewrite tenso_comp comp_so1r.
    * by rewrite !ten0so comp_so0l.
Qed.
Lemma case_kernel (O : finType)(M : O -> kernel)(body : O -> command)c :
  case_realizes c M body -> forall s t,
  @denote c s t = \sum_o (slet (M o)(@denote (body o)))s t.
Proof.
move => rc s t;
  apply: superop_denP => rho.
rewrite sum_soE.
pose d := cqstate.point s rho.
have wd : state_wf d := vdistr_state_wf d.
have h := congr1 (fun f : S -> 'End(H) => f t)(rc d wd).
change (apply (@denote c)d t = \sum_o apply (@denote (body o))(apply (M o)d)t) in h.
rewrite apply_point in h.
have he o : apply (@denote (body o))(apply (M o)d)t =
  (slet (M o)(@denote (body o)))s t rho.
  by rewrite - apply_sequence apply_point.
have hf : (\sum_o apply (@denote (body o))(apply (M o)d)t) =
  \sum_o (slet (M o)(@denote (body o)))s t rho by apply: eq_bigr => o _;
  exact: he.
rewrite hf in h.
exact: h.
Qed.
Lemma loop_kernel (M : bool -> kernel)body loop :
  complete_instrument M -> loop_realizes loop M body -> forall s t,
  @denote loop s t = M false s t + (slet (slet (M true)(@denote body))(@denote loop))s t.
Proof.
move => cm rl s t;
  apply: superop_denP => rho.
rewrite add_soE.
pose d := cqstate.point s rho.
have wd : state_wf d := vdistr_state_wf d.
have h := congr1 (fun f : S -> 'End(H) => f t)(@loop_unfold M body loop cm rl d wd).
change (apply (@denote loop)d t = apply (M false)d t +
  apply (@denote loop)(apply (@denote body)(apply (M true)d))t) in h.
have e : apply (slet (slet (M true)(@denote body))(@denote loop))d t =
  apply (@denote loop)(apply (@denote body)(apply (M true)d))t.
  by rewrite !apply_sequence.
rewrite - e !apply_point in h.
exact: h.
Qed.
Lemma lift_left_sequence (K L : kernel)g (wg : state_wf g) :
  lift_left (slet K L)g = lift_left L (lift_left K g).
Proof.
rewrite (lift_left_apply _ wg) product_slet_left.
have h := @apply_sequence (S * S)%type (S * S)%type (S * S)%type HK
  (product_kernel K (@skip_sem S H))(product_kernel L (@skip_sem S H))(state_of_wf wg).
rewrite h.
rewrite (lift_left_apply _ (lift_left_wf K wg)).
have ee : apply (product_kernel K (@skip_sem S H)) (state_of_wf wg) = state_of_wf (lift_left_wf K wg).
  apply/vdistrP => x;
  exact: esym (congr1 (fun f : S * S -> 'End(HK) => f x)(lift_left_apply K wg)).
by rewrite ee.
Qed.
Lemma lift_right_sequence (K L : kernel)g (wg : state_wf g) :
  lift_right (slet K L)g = lift_right L (lift_right K g).
Proof.
rewrite (lift_right_apply _ wg) product_slet_right.
have h := @apply_sequence (S * S)%type (S * S)%type (S * S)%type HK
  (product_kernel (@skip_sem S H) K)(product_kernel (@skip_sem S H) L)(state_of_wf wg).
rewrite h.
rewrite (lift_right_apply _ (lift_right_wf K wg)).
have ee : apply (product_kernel (@skip_sem S H) K) (state_of_wf wg) = state_of_wf (lift_right_wf K wg).
  apply/vdistrP => x;
  exact: esym (congr1 (fun f : S * S -> 'End(HK) => f x)(lift_right_apply K wg)).
by rewrite ee.
Qed.

Lemma lift_left_columns (K : kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) u v :
  summable (fun s => tenso HK HK (K s u)(\:1 : 'SO(H))(g (s, v))).
Proof.
have inj : injective (fun s : S => (s, v)) by move => a b [] -> .
have h := @columns_summable _ _ HK
  (product_kernel K (@skip_sem S H))(state_of_wf wg)(u, v).
have sh := summable_injective_restrict inj h.
have e : (fun s : S => product_kernel K (@skip_sem S H)(s, v)(u, v)(g (s, v))) =
  (fun s : S => tenso HK HK (K s u)(\:1 : 'SO(H))(g (s, v))).
  by apply/funext => s;
  rewrite product_kernelE skip_semE eqxx.
by rewrite e in sh.
Qed.
Lemma lift_right_columns (K : kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) u v :
  summable (fun s => tenso HK HK (\:1 : 'SO(H))(K s v)(g (u, s))).
Proof.
have inj : injective (fun s : S => (u, s)) by move => a b [] -> .
have h := @columns_summable _ _ HK
  (product_kernel (@skip_sem S H) K)(state_of_wf wg)(u, v).
have sh := summable_injective_restrict inj h.
have e : (fun s : S => product_kernel (@skip_sem S H) K (u, s)(u, v)(g (u, s))) =
  (fun s : S => tenso HK HK (\:1 : 'SO(H))(K s v)(g (u, s))).
  by apply/funext => s;
  rewrite product_kernelE skip_semE eqxx.
by rewrite e in sh.
Qed.
Lemma lift_left_finite (O : finType)(K : kernel)(L : O -> kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  (forall s t, K s t = \sum_o L o s t) ->
  lift_left K g = (fun st => \sum_o lift_left (L o)g st).
Proof.
move => ke;
  apply/funext => [[u v]];
  rewrite /lift_left.
under eq_sum do rewrite ke tenso_suml sum_soE.
apply: raw_sum_finite => o.
exact: lift_left_columns.
Qed.
Lemma lift_right_finite (O : finType)(K : kernel)(L : O -> kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  (forall s t, K s t = \sum_o L o s t) ->
  lift_right K g = (fun st => \sum_o lift_right (L o)g st).
Proof.
move => ke;
  apply/funext => [[u v]];
  rewrite /lift_right.
under eq_sum do rewrite ke tenso_sumr sum_soE.
apply: raw_sum_finite => o.
exact: lift_right_columns.
Qed.
Lemma lift_left_add (K L N : kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  (forall s t, K s t = L s t + N s t) ->
  lift_left K g = (fun st => lift_left L g st + lift_left N g st).
Proof.
move => ke;
  apply/funext => [[u v]];
  rewrite /lift_left.
under eq_sum do rewrite ke tensoDl add_soE.
apply: raw_sum_add;
  exact: lift_left_columns.
Qed.
Lemma lift_right_add (K L N : kernel) (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  (forall s t, K s t = L s t + N s t) ->
  lift_right K g = (fun st => lift_right L g st + lift_right N g st).
Proof.
move => ke;
  apply/funext => [[u v]];
  rewrite /lift_right.
under eq_sum do rewrite ke tensoDr add_soE.
apply: raw_sum_add;
  exact: lift_right_columns.
Qed.
Lemma case_left (O : finType)(M : O -> kernel)(body : O -> command)c (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  case_realizes c M body ->
  lift_left (@denote c)g =
  (fun st => \sum_o lift_left (@denote (body o))(lift_left (M o)g)st).
Proof.
move => rc;
  rewrite (@lift_left_finite O _ (fun o => slet (M o)(@denote (body o))) g wg (case_kernel rc)).
by apply/funext => st;
  apply: eq_bigr => o _;
  rewrite lift_left_sequence.
Qed.
Lemma case_right (O : finType)(M : O -> kernel)(body : O -> command)c (g : (S * S)%type -> 'End(HK)) (wg : state_wf g) :
  case_realizes c M body ->
  lift_right (@denote c)g =
  (fun st => \sum_o lift_right (@denote (body o))(lift_right (M o)g)st).
Proof.
move => rc;
  rewrite (@lift_right_finite O _ (fun o => slet (M o)(@denote (body o))) g wg (case_kernel rc)).
by apply/funext => st;
  apply: eq_bigr => o _;
  rewrite lift_right_sequence.
Qed.
Lemma loop_left (M : bool -> kernel) body loop (g : (S * S)%type -> 'End(HK))(wg : state_wf g) :
  complete_instrument M -> loop_realizes loop M body ->
  lift_left (@denote loop)g =
  (fun st => lift_left (M false)g st +
  lift_left (@denote loop)(lift_left (@denote body)(lift_left (M true)g))st).
Proof.
move => cm rl;
  rewrite (@lift_left_add _ _ _ g wg (loop_kernel cm rl)).
by rewrite !lift_left_sequence.
Qed.
Lemma loop_right (M : bool -> kernel) body loop (g : (S * S)%type -> 'End(HK))(wg : state_wf g) :
  complete_instrument M -> loop_realizes loop M body ->
  lift_right (@denote loop)g =
  (fun st => lift_right (M false)g st +
  lift_right (@denote loop)(lift_right (@denote body)(lift_right (M true)g))st).
Proof.
move => cm rl;
  rewrite (@lift_right_add _ _ _ g wg (loop_kernel cm rl)).
by rewrite !lift_right_sequence.
Qed.
Lemma joint_run_left c (g : (S * S)%type -> 'End(HK))(wg : state_wf g) :
  @joint_run c Skip g = lift_left (@denote c)g.
Proof.
rewrite joint_runE.
rewrite /joint_kernel skip_kernel.
by rewrite lift_left_apply.
Qed.
Lemma joint_run_right c (g : (S * S)%type -> 'End(HK))(wg : state_wf g) :
  @joint_run Skip c g = lift_right (@denote c)g.
Proof.
rewrite joint_runE.
rewrite /joint_kernel skip_kernel.
by rewrite lift_right_apply.
Qed.
End Model.

Section InstrumentBranchMarginals.

Let S := (Countable.clone cmem _).
Let H := Hq.
Variables (M N : bool -> kernel).
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N).

Definition independentLoopStep_measured (g : @joint_state) o t :=
  fun uv => sum (fun st => product_kernel (M o) (N t) st uv (g st)).
Lemma measuredE g (wg : state_wf g) o t : independentLoopStep_measured g o t = mid (M o) (N t) wg.
Proof.
by [].
Qed.
Lemma independentLoopStep_measured_wf g o t : state_wf g -> state_wf (independentLoopStep_measured g o t).
Proof.
move => wg;
  rewrite (measuredE wg);
  exact: mid_wf.
Qed.
Lemma measured_left g (wg : state_wf g) o t :
  state_le (left (independentLoopStep_measured g o t)) (apply_kernel (M o) (left g)).
Proof.
move => s;
  have h := @mids_left [the finType of (bool : Type)] (M o) N cn g wg.
have hs := congr1 (fun f : S -> 'End(H) => f s) h;
  rewrite big_bool in hs.
rewrite (measuredE wg) - hs.
case: t.
- rewrite - subv_ge0 addrAC subrr add0r - psdlfE.
  exact: (marginals_wf_statement (mid_wf (M o) (N false) wg)).1.1.
- rewrite - subv_ge0 addrK - psdlfE.
  exact: (marginals_wf_statement (mid_wf (M o) (N true) wg)).1.1.
Qed.
Lemma measured_right g (wg : state_wf g) o t :
  state_le (right (independentLoopStep_measured g o t)) (apply_kernel (N t) (right g)).
Proof.
move => s;
  have h := @mids_right [the finType of (bool : Type)] M (N t) cm g wg.
have hs := congr1 (fun f : S -> 'End(H) => f s) h;
  rewrite big_bool in hs.
rewrite (measuredE wg) - hs.
case: o.
- rewrite - subv_ge0 addrAC subrr add0r - psdlfE.
  exact: (marginals_wf_statement (mid_wf (M false) (N t) wg)).2.1.
- rewrite - subv_ge0 addrK - psdlfE.
  exact: (marginals_wf_statement (mid_wf (M true) (N t) wg)).2.1.
Qed.

End InstrumentBranchMarginals.

Lemma state_trans (I : countType)(H : chsType)(f g h : I -> 'End(H)) : state_le f g -> state_le g h -> state_le f h.
Proof.
by move => fg gh i;
  exact: le_trans (fg i)(gh i).
Qed.

Lemma unary_iter_wf K b n d : state_wf d -> state_wf (iter n (@unaryLoopCuts_next K b) d).
Proof.
elim: n => [//|n IH wd];
  rewrite iterS;
  exact: unaryLoopCuts_next_wf (IH wd).
Qed.

(* PartialCoupledLoop *)

Section Model.
Let S := (Countable.clone cmem _).
Let H := Hq.
Let Hj := Hjoint.
Lemma cut_mass_nondecreasing M body (cm : complete_instrument M) d (wd : state_wf d) :
  nondecreasing_seq(fun n => raw_mass (@unaryLoopCuts_cut M body n d)).
Proof.
move => n m nm.
have inc := @cut_nondecreasing S H state_wf (@exit M) (@unaryLoopCuts_next M body)
  (fun _ h => h) (@unaryLoopCuts_next_wf M body) (@exit_wf M) (@mass_split M body cm) d wd.
have hd : state_le (@unaryLoopCuts_cut M body n d)(@unaryLoopCuts_cut M body m d).
  by move => s;
  exact: (levdP1 (inc n m nm) s).
exact: state_le_mass (@unaryLoopCuts_cut_wf M body cm n d wd)(@unaryLoopCuts_cut_wf M body cm m d wd)hd.
Qed.
Lemma cut_mass_run_cvg M body loop (cm : complete_instrument M) (rl : loop_realizes loop M body) d (wd : state_wf d) :
  (fun n => raw_mass (@unaryLoopCuts_cut M body n d)) @ \oo --> raw_mass (run loop d).
Proof.
have hc := @cut_run_cvg M body loop cm rl d wd.
have h : (fun n => raw_mass (state_of_wf (@unaryLoopCuts_cut_wf M body cm n d wd) : {summable S -> 'End(H)})) @ \oo -->
  raw_mass (state_of_wf (@run_preserves_state_statement loop d wd) : {summable S -> 'End(H)}).
  have cont := @raw_mass_continuous S H.
  exact (@continuous_cvg nat _ _ _ eventually_filter _
  (fun x : {summable S -> 'End(H)} => raw_mass x) _ (cont _) hc).
exact: h.
Qed.

End Model.

Section PartialPrefixLimit.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (tensor_space H K).
Local Notation l1joint := {summable (I * J)%type -> 'End(HK)}.

Lemma partial_prefix_limit (d : I -> 'End(H)) (e : J -> 'End(K))
    (Q : assertion.assertion (I * J)%type HK) (cost : \bar R)
    (a : nat -> R) :
  state_wf d -> state_wf e -> admissible Q ->
  nondecreasing_seq a -> a @ \oo --> (mass d + mass e - 1) ->
  (forall eps : R, 0 < eps -> forall n,
    exists h : l1joint, finite_dominated d e h /\
      (assertion.expect Q h <= cost + eps%:E)%E /\ a n <= mass h) ->
  exists h, partial_coupling 1 d e h /\ (assertion.expect Q h <= cost)%E.
Proof.
move => wd we aq increasing converge approximate.
have [h [coupled opt]] := @partial_transport_attained_statement I J H K Q d e aq wd we.
exists h; split; first exact: coupled.
apply/lee_addgt0Pr => eps heps.
have [x [dom [bound mx]]] := @compact_mass_limit
  [the ptopologicalType of l1joint] [set x | finite_dominated d e x]
  (fun x => assertion.expect Q x) (fun x => mass x) a
  (mass d + mass e - 1) (cost + eps%:E)%E
  (compact_dominated_l1 wd we) (@expectation_sublevel_closed _ _ Q _)
  (@raw_mass_continuous [the countType of (I * J)%type] HK)
  increasing converge (approximate eps heps).
have xcoupled : partial_coupling 1 d e x.
  change ([set y : l1joint | partial_coupling 1 d e y] x).
  rewrite (@partial_feasible_set I J H K d e wd we).
  exact: conj dom mx.
rewrite opt.
apply: (le_trans _ bound); apply: ereal_inf_lbound.
by exists x.
Qed.
End PartialPrefixLimit.

Lemma residual_inequality (x y z t : R) : x + y <= t + z -> (x - z) + (y - z) <= t - z.
Proof.
move => h;
  have hh := lerD h (lexx ( - (z + z))).
have el : x + y + - (z + z) = (x - z) + (y - z) by ring.
have er : t + z + - (z + z) = t - z by ring.
by move: hh;
  rewrite el er.
Qed.

(* FrameProducts *)

Section Four.
Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Grouped := @default_tchsType Active Frame.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(Grouped, Full).
Definition frame (A : 'End(Active)) (B : 'End(Frame)) := framed_operator U A B.
Lemma frame_trace A B : \Tr(frame A B) = \Tr A * \Tr B.
Proof.
by rewrite /frame /framed_operator lftraceC comp_lfunA gisofEl comp_lfun1l tenf_trlf.
Qed.
Lemma frame_positive A B : A \is psdlf -> B \is psdlf -> frame A B \is psdlf.
Proof.
move => pa pb;
  rewrite psdlfE /frame /framed_operator.
apply: gef0_formfV;
  by rewrite - psdlfE;
  apply: tenf_psd.
Qed.
Lemma frame_den A B : A \is denlf -> B \is denlf -> frame A B \is denlf.
Proof.
move => da db;
  apply/denlfP;
  split;
  first exact: frame_positive (denlf_psd da) (denlf_psd db).
rewrite frame_trace;
  apply: (le_trans (ler_wpM2r (psdlf_trlf (denlf_psd db)) (denlf_trlf da))).
by rewrite mul1r;
  exact: denlf_trlf db.
Qed.
Lemma frame_comp A B C D : frame A B \o frame C D = frame (A \o C) (B \o D).
Proof.
rewrite /frame /framed_operator - !comp_lfunA.
rewrite (comp_lfunA U^A U ((C \⊗ D) \o U^A)) gisofEl comp_lfun1l.
by rewrite (comp_lfunA (A \⊗ B) (C \⊗ D) U^A) tenf_comp.
Qed.
Lemma frame_pairing A B C D :
  \Tr(frame A B \o frame C D) = \Tr(A \o C) * \Tr(B \o D).
Proof.
by rewrite frame_comp frame_trace.
Qed.
Lemma frame_linear B : linear (fun A => frame A B).
Proof.
move => a x y;
  by rewrite /frame /framed_operator tenfPl comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl.
Qed.
Lemma frame_linearR A : linear (fun B => frame A B).
Proof.
move => a x y;
  by rewrite /frame /framed_operator tenfPr comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl.
Qed.
End Four.

Section MatrixReward.
Context {T : chsType}.
Lemma trace_pos (A B : 'End(T)) : A \is obslf -> B \is psdlf -> 0 <= \Tr(A \o B).
Proof.
move => ea pb;
  apply: trlfM_ge0;
  [exact: psdlf_ge0 (obslf_psd ea)|exact: psdlf_ge0 pb].
Qed.
Lemma trace_upper (A B : 'End(T)) : A \is obslf -> B \is psdlf -> \Tr(A \o B) <= \Tr B.
Proof.
move => ea pb;
  have h := lef_psdtr _ _ (obslf_le1 ea) B pb;
  by rewrite comp_lfun1l in h.
Qed.
Lemma Re_mul_real (x y : C) : y \is Num.real -> Re (x * y) = Re x * Re y.
Proof.
move => hy;
  rewrite - (RRe_real hy);
  case: x => u v/=;
  ring.
Qed.
End MatrixReward.

(* FiniteFrame *)

Section Four.
Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Lemma weighted_reward (p q m n w v : R) :
  p <= q + m - n -> n <= m -> 0 <= w -> w <= v ->
  p * w <= q * w + m * v - n * v.
Proof.
move => pq nm w0 wv.
have h1 := ler_wpM2r w0 pq.
have mn0 : 0 <= m - n by rewrite subr_ge0.
have h2 := ler_wpM2l mn0 wv.
have e1 : (q + m - n) * w = q * w + (m - n) * w by ring.
have e2 : q * w + (m - n) * v = q * w + m * v - n * v by ring.
rewrite e1 in h1;
  rewrite - e2.
exact: le_trans h1 (lerD (lexx _) h2).
Qed.

End Four.

(* CountableStateSums *)

Section PositiveNorm.
Context {I : countType}{H : chsType}.
Lemma positive_l1_norm (d : I -> 'End(H)) (pd : forall i, d i \is psdlf)(sd : summable d) :
  `|Summable.build sd| = (raw_mass d)%:C.
Proof.
change (sum (fun i => `|d i|) = (raw_mass d)%:C).
under eq_sum do rewrite psd_trfnorm//.
exact: raw_trace_complex pd sd.
Qed.
End PositiveNorm.

Section Lifts.
Context {I : countType}.
Lemma real_embedding_summable (a : I -> R) :
  (forall i, 0 <= a i) -> summable a -> summable (fun i => (a i)%:C : C).
Proof.
move => a0 sa;
  have [M M0 b] := summable_bounded (Summable.build sa).
apply/summableW;
  exists M%:C => A.
rewrite /psum;
  under eq_bigr do rewrite /normf ger0_norm ?ler0c//.
rewrite - rmorph_sum lecR.
have h := b A;
  move: h;
  rewrite /psum.
by under eq_bigr do rewrite /normf ger0_norm//.
Qed.
End Lifts.

Section Series.
Context {O I : countType}{H : chsType}.
Variable d : O -> I -> 'End(H).
Hypotheses (pd : forall o i, d o i \is psdlf)(sd : forall o, summable (d o))
  (sm : summable (fun o => raw_mass (d o))).
Definition terms (o : O) : {summable I -> 'End(H)} := Summable.build(sd o).
Lemma frame_terms_summable : summable terms.
Proof.
have pm o : 0 <= raw_mass (d o).
  rewrite - ler0c (raw_mass_norm (pd o) (sd o));
  exact: normr_ge0.
have sc := real_embedding_summable pm sm.
apply: (summable_norm_dom sc) => o.
by rewrite /terms positive_l1_norm ?ger0_norm ?ler0c//.
Qed.
Definition countableStateSums_output : {summable I -> 'End(H)} := sum (Summable.build frame_terms_summable).
Lemma outputE i : countableStateSums_output i = sum (fun o => d o i).
Proof.
rewrite /countableStateSums_output sum_summableE;
  first exact: summable_cvg.
by [].
Qed.
Lemma output_positive i : countableStateSums_output i \is psdlf.
Proof.
rewrite psdlfE outputE;
  apply: raw_positive_sum;
  first by move => o;
  exact: pd.
apply: (summable_norm_dom frame_terms_summable) => o.
have h := psum_norm_ler_norm (terms o) [fset i]%fset.
by rewrite psum1 in h.
Qed.
Lemma output_mass :
  raw_mass countableStateSums_output = sum (fun o => raw_mass (d o)).
Proof.
have trmap_linear : linear (fun (x : {summable I -> 'End(H)}) => \Tr(sum x)).
  move => a x y;
  by rewrite summable_sumD summable_sumZ linearP/=.
have bound (x : {summable I -> 'End(H)}) : `|\Tr(sum x)| <= `|x|.
  apply: (le_trans (trfnorm_ge_trlf (sum x))).
  apply: (le_trans (summable_sum_ler_norm x)).
  by rewrite - summable_norm_sumE.
have er : \Tr(sum countableStateSums_output) = sum (fun o => \Tr(sum (terms o))).
  rewrite /countableStateSums_output.
  change ((fun x : {summable I -> 'End(H)} => \Tr(sum x)) (sum (Summable.build frame_terms_summable)) =
  sum ((fun x : {summable I -> 'End(H)} => \Tr(sum x)) \o Summable.build frame_terms_summable)%FUN).
  rewrite (linearlfE trmap_linear).
  apply: summable_linear_sumG;
  exists 1;
  split;
  first exact: ltr01.
  move => x;
  rewrite mul1r - linearlfE;
  exact: bound.
rewrite (@raw_mass_sum I H countableStateSums_output) er.
have st : summable (fun o => \Tr(sum (terms o))).
  apply: (summable_norm_dom frame_terms_summable) => o;
  exact: bound.
rewrite - (@real_sum O _ st).
apply: eq_sum => o;
  rewrite /terms.
symmetry;
  exact (@raw_mass_sum I H (Summable.build(sd o))).
Qed.
Lemma countableStateSums_output_wf : sum (fun o => raw_mass (d o)) <= 1 -> state_wf countableStateSums_output.
Proof.
move => mb;
  split;
  first exact: output_positive.
split;
  first exact: summablefP.
by rewrite output_mass.
Qed.
End Series.

(* FrameAlgebra *)

Section Four.
Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Grouped := @default_tchsType Active Frame.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(Grouped, Full).
Hypothesis fid : @frame_identification H K V W U.

Let HV := @default_tchsType H V.
Definition mapL B (A : 'End(Active)) := @ptracef2 HV HV (@default_tchsType K W) Full Full (framed_operator U A B).
Definition mapR B (A : 'End(Active)) := @tenf H H V V HV HV (@ptracef2 H H K Active Active A) (@ptracef2 V V W Frame Frame B).
Lemma mapL_linear B : linear (mapL B).
Proof.
move => a x y;
  by rewrite /mapL /framed_operator tenfPl comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl linearD/= linearZ.
Qed.
Lemma mapR_linear B : linear (mapR B).
Proof.
move => a x y;
  by rewrite /mapR linearP/= tenfPl.
Qed.
Definition mapLB A (B : 'End(Frame)) := mapL B A.
Definition mapRB A (B : 'End(Frame)) := mapR B A.
Lemma mapLB_linear A : linear (mapLB A).
Proof.
move => a x y;
  by rewrite /mapLB /mapL /framed_operator tenfPr comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl linearD/= linearZ.
Qed.
Lemma mapRB_linear A : linear (mapRB A).
Proof.
move => a x y;
  by rewrite /mapRB /mapR linearP/= tenfPr.
Qed.
Lemma frame_left_tensor (a : 'End(H)) (b : 'End(K)) (B : 'End(Frame)) :
  mapL B (tensor_op a b) = mapR B (tensor_op a b).
Proof.
move: B;
  apply: (@tensor_support.linear_tensor_extP V W Frame _
  (mapLB (tensor_op a b)) (mapRB (tensor_op a b))
  (mapLB_linear (tensor_op a b)) (mapRB_linear (tensor_op a b))).
move => f g;
  rewrite /mapLB /mapRB /mapL /mapR /framed_operator fid !ptracef2_tens.
by rewrite tenfZl tenfZr scalerA tenf_trlf.
Qed.
Lemma frame_left (A : 'End(Active)) (B : 'End(Frame)) :
  mapL B A = mapR B A.
Proof.
move: A;
  apply: (@tensor_support.linear_tensor_extP H K Active _
  (mapL B) (mapR B) (mapL_linear B) (mapR_linear B)).
move => a b;
  exact (@frame_left_tensor a b B).
Qed.
Let KW := @default_tchsType K W.
Definition mapRL B (A : 'End(Active)) := @ptracef1 HV KW KW Full Full (framed_operator U A B).
Definition mapRR B (A : 'End(Active)) := @tenf K K W W KW KW (@ptracef1 H K K Active Active A) (@ptracef1 V W W Frame Frame B).
Lemma mapRL_linear B : linear (mapRL B).
Proof.
move => a x y;
  by rewrite /mapRL /framed_operator tenfPl comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl linearD/= linearZ.
Qed.
Lemma mapRR_linear B : linear (mapRR B).
Proof.
move => a x y;
  by rewrite /mapRR linearP/= tenfPl.
Qed.
Definition mapRLB A (B : 'End(Frame)) := mapRL B A.
Definition mapRRB A (B : 'End(Frame)) := mapRR B A.
Lemma mapRLB_linear A : linear (mapRLB A).
Proof.
move => a x y;
  by rewrite /mapRLB /mapRL /framed_operator tenfPr comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl linearD/= linearZ.
Qed.
Lemma mapRRB_linear A : linear (mapRRB A).
Proof.
move => a x y;
  by rewrite /mapRRB /mapRR linearP/= tenfPr.
Qed.
Lemma frame_right_tensor (a : 'End(H)) (b : 'End(K)) (B : 'End(Frame)) :
  mapRL B (tensor_op a b) = mapRR B (tensor_op a b).
Proof.
move: B;
  apply: (@tensor_support.linear_tensor_extP V W Frame _
  (mapRLB (tensor_op a b)) (mapRRB (tensor_op a b))
  (mapRLB_linear (tensor_op a b)) (mapRRB_linear (tensor_op a b))).
move => f g;
  rewrite /mapRLB /mapRRB /mapRL /mapRR /framed_operator fid !ptracef1_tens.
by rewrite tenfZl tenfZr scalerA tenf_trlf.
Qed.
Lemma frame_right (A : 'End(Active)) (B : 'End(Frame)) :
  mapRL B A = mapRR B A.
Proof.
move: A;
  apply: (@tensor_support.linear_tensor_extP H K Active _
  (mapRL B) (mapRR B) (mapRL_linear B) (mapRR_linear B)).
move => a b;
  exact (@frame_right_tensor a b B).
Qed.
End Four.

(* FrameMarginals *)

Section Four.
Context {I J : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(@default_tchsType Active Frame, Full).
Hypothesis fid : @frame_identification H K V W U.
Lemma tensor_sum_left (T : countType) (A : T -> 'End(H)) (B : 'End(V)) :
  summable A -> sum (fun i => @tenf H H V V (@default_tchsType H V) (@default_tchsType H V) (A i) B) = tensor_op (sum A) B.
Proof.
move => sa;
  symmetry.
have lin : linear (fun (x : 'End(H)) => @tenf H H V V (@default_tchsType H V) (@default_tchsType H V) x B).
  by move => a x y;
  rewrite tenfPl.
exact: (cvg_linearP_sum lin (norm_bounded_cvg sa)).
Qed.
Lemma tensor_sum_right (T : countType) (A : T -> 'End(K)) (B : 'End(W)) :
  summable A -> sum (fun i => @tenf K K W W (@default_tchsType K W) (@default_tchsType K W) (A i) B) = tensor_op (sum A) B.
Proof.
move => sa;
  symmetry.
have lin : linear (fun (x : 'End(K)) => @tenf K K W W (@default_tchsType K W) (@default_tchsType K W) x B).
  by move => a x y;
  rewrite tenfPl.
exact: (cvg_linearP_sum lin (norm_bounded_cvg sa)).
Qed.
Lemma frame_left_state (a : (I * J)%type -> 'End(Active)) (b : 'End(Frame)) :
  (forall ij, a ij \is psdlf) -> summable a -> forall i,
  marginal_left (fun ij => frame U (a ij) b)i =
  tensor_op (marginal_left a i)(@ptracef2 V V W Frame Frame b).
Proof.
move => pa sa i;
  rewrite /marginal_left.
under eq_sum do rewrite - /(mapL U _ _) (frame_left fid) /mapR.
apply: tensor_sum_left;
  exact: ((summable_curry (left_map_summable pa sa)).1 i).
Qed.
Lemma frame_right_state (a : (I * J)%type -> 'End(Active)) (b : 'End(Frame)) :
  (forall ij, a ij \is psdlf) -> summable a -> forall j,
  marginal_right (fun ij => frame U (a ij) b)j =
  tensor_op (marginal_right a j)(@ptracef1 V W W Frame Frame b).
Proof.
move => pa sa j;
  rewrite /marginal_right.
under eq_sum do rewrite - /(mapRL U _ _) (frame_right fid) /mapRR.
apply: tensor_sum_right;
  exact: ((summable_curry_swap (right_map_summable pa sa)).1 j).
Qed.
End Four.

(* FrameLocalKernel *)

Section Locality.
Context {I J : countType}{H V : chsType}.
Let HV := @default_tchsType H V.
Variables (E : semType I J H H)(F : semType I J HV HV).
Hypothesis loc : forall s t X, F s t X = tensor_map (E s t)(\:1 : 'SO(V))X.
Lemma apply_local d (wd : state_wf d) (B : 'End(V)) t :
  apply_kernel F (fun s => tensor_op (d s) B)t =
  tensor_op (apply_kernel E d t)B.
Proof.
rewrite /apply_kernel /run_kernel.
under eq_sum do rewrite loc tenso_apply soE.
apply: tensor_sum_left.
exact: (@columns_summable I J H E (state_of_wf wd)t).
Qed.
End Locality.

(* FrameState *)

Section Four.
Context {I : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Grouped := @default_tchsType Active Frame.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(Grouped, Full).
Lemma frame_summable (a : I -> 'End(Active)) (b : 'End(Frame)) :
  (forall i, a i \is psdlf) -> summable a -> b \is psdlf -> summable (fun i => frame U (a i) b).
Proof.
move => pa sa pb.
apply: (summable_same_norm (summable_funZ (\Tr b) sa)) => i.
rewrite (psd_trfnorm (frame_positive U (pa i) pb)) frame_trace normrZ (psd_trfnorm (pa i)).
by rewrite ger0_norm ?psdlf_trlf// mulrC.
Qed.
Lemma frame_mass (a : I -> 'End(Active)) (b : 'End(Frame)) :
  (forall i, a i \is psdlf) -> summable a -> b \is psdlf ->
  raw_mass (fun i => frame U (a i) b) = raw_mass a * Re (\Tr b).
Proof.
move => pa sa pb;
  rewrite /raw_mass.
under eq_sum do rewrite frame_trace mulrC.
have st := trace_summable sa.
have e : sum (fun i => \Tr b * \Tr(a i)) = \Tr b * sum (fun i => \Tr(a i)).
  change (sum (\Tr b *: Summable.build st) = \Tr b * sum (Summable.build st)).
  exact: summable_sumZ.
rewrite e (raw_trace_complex pa sa).
by case: (\Tr b) => u v/=;
  rewrite mulr0 subr0 mulrC.
Qed.
Lemma frame_wf (a : I -> 'End(Active)) (b : 'End(Frame)) :
  state_wf a -> b \is denlf -> state_wf (fun i => frame U (a i) b).
Proof.
move => wa db;
  split;
  first by move => i;
  exact (frame_positive U (wa.1 i) (denlf_psd db)).
split;
  first exact: frame_summable wa.1 wa.2.1 (denlf_psd db).
rewrite (@frame_mass a b wa.1 wa.2.1 (denlf_psd db)).
have b0 : 0 <= Re (\Tr b) by move: (psdlf_trlf (denlf_psd db));
  rewrite lecE/= => /andP[_].
have b1 : Re (\Tr b) <= 1 by move: (denlf_trlf db);
  rewrite lecE/= => /andP[_].
apply: (le_trans (ler_wpM2r b0 wa.2.2));
  by rewrite mul1r.
Qed.
End Four.

(* FrameComponentCoupling *)

Section Four.
Context {S : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let HV := @default_tchsType H V.
Let KW := @default_tchsType K W.
Let Full := @default_tchsType HV KW.
Variable U : 'FGI(@default_tchsType Active Frame, Full).
Hypothesis fid : @frame_identification H K V W U.
Variables (E : semType S S H H)(F : semType S S K K)
  (Efull : semType S S HV HV)(Ffull : semType S S KW KW).
Hypothesis eE : forall s t X, Efull s t X = tensor_map (E s t)(\:1 : 'SO(V))X.
Hypothesis eF : forall s t X, Ffull s t X = tensor_map (F s t)(\:1 : 'SO(W))X.
Lemma component_exact a r b :
  state_wf a -> b \is denlf ->
  exact_coupling (apply_kernel E (marginal_left a))
  (apply_kernel F (marginal_right a))r ->
  exact_coupling
  (apply_kernel Efull (marginal_left (fun st => frame U (a st)b)))
  (apply_kernel Ffull (marginal_right (fun st => frame U (a st)b)))
  (fun st => frame U (r st)b).
Proof.
move => wa db ec.
have wf := frame_wf U wa db.
have wr := frame_wf U ec.2.2.1 db.
have [wl wright] := marginals_wf_statement wf.
have [wal war] := marginals_wf_statement wa.
split;
  first exact: vdistr_state_wf (apply Efull (state_of_wf wl)).
split;
  first exact: vdistr_state_wf (apply Ffull (state_of_wf wright)).
split;
  first exact: wr.
split;
  apply/funext => s.
- rewrite (frame_left_state fid b ec.2.2.1.1 ec.2.2.1.2.1) ec.2.2.2.1.
  have el : marginal_left (fun st => frame U (a st)b) =
    (fun s => tensor_op (marginal_left a s)(@ptracef2 V V W Frame Frame b)).
    by apply/funext => i;
    exact (frame_left_state fid b wa.1 wa.2.1 i).
  by rewrite el (apply_local eE wal).
- rewrite (frame_right_state fid b ec.2.2.1.1 ec.2.2.1.2.1) ec.2.2.2.2.
  have er : marginal_right (fun st => frame U (a st)b) =
    (fun s => tensor_op (marginal_right a s)(@ptracef1 V W W Frame Frame b)).
    by apply/funext => i;
    exact (frame_right_state fid b wa.1 wa.2.1 i).
  by rewrite er (apply_local eF war).
Qed.
End Four.

(* FrameSeries *)

Section Four.
Context {O I : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(@default_tchsType Active Frame, Full).
Variable a : O -> I -> 'End(Active).
Variable b : O -> 'End(Frame).
Hypotheses (wa : forall o, state_wf (a o))(db : forall o, b o \is denlf).
Hypotheses (sm : summable (fun o => raw_mass (a o) * Re (\Tr(b o))))
  (mb : sum (fun o => raw_mass (a o) * Re (\Tr(b o))) <= 1).
Definition component (o : O)(i : I) := frame U (a o i)(b o).
Lemma component_wf o : state_wf (component o).
Proof.
exact: (frame_wf U (wa o)(db o)).
Qed.
Lemma component_mass o : raw_mass (component o) = raw_mass (a o) * Re (\Tr(b o)).
Proof.
exact: (frame_mass U (wa o).1 (wa o).2.1 (denlf_psd (db o))).
Qed.
Lemma mass_summable : summable (fun o => raw_mass (component o)).
Proof.
have e : (fun o => raw_mass (component o)) = (fun o => raw_mass (a o) * Re (\Tr(b o))) by apply/funext => o;
  exact: component_mass.
by rewrite e.
Qed.
Lemma frameSeries_packed_summable : summable (fun o => Summable.build(component_wf o).2.1).
Proof.
exact (@frame_terms_summable O I Full component (fun o => (component_wf o).1) (fun o => (component_wf o).2.1) mass_summable).
Qed.
Definition result := @countableStateSums_output O I Full component (fun o => (component_wf o).1)(fun o => (component_wf o).2.1) mass_summable.
Lemma resultE i : result i = sum (fun o => component o i).
Proof.
exact: outputE.
Qed.
Lemma result_mass : raw_mass result = sum (fun o => raw_mass (a o) * Re (\Tr(b o))).
Proof.
rewrite /result output_mass;
  apply: eq_sum => o;
  exact: component_mass.
Qed.
Lemma result_wf : state_wf result.
Proof.
split;
  first exact: output_positive.
split;
  first exact: summablefP.
by rewrite result_mass.
Qed.
End Four.

(* KernelStateSums *)

Section Kernels.
Context {O I J : countType}{H : chsType}.
Variable K : semType I J H H.
Variable d : O -> I -> 'End(H).
Hypothesis wd : forall o, state_wf (d o).
Hypothesis sm : summable (fun o => raw_mass (d o)).
Let ds (o : O) := state_of_wf (wd o).
Lemma kernelStateSums_packed_summable : summable (fun o => (ds o : {summable I -> 'End(H)})).
Proof.
exact: (@frame_terms_summable O I H d (fun o => (wd o).1)(fun o => (wd o).2.1) sm).
Qed.
Lemma apply_series d0 (w0 : state_wf d0) :
  (forall i, d0 i = sum (fun o => d o i)) ->
  forall j, apply_kernel K d0 j = sum (fun o => apply_kernel K (d o) j).
Proof.
move => de j.
have se : weighted_input (fun _ : O => (1 : C)) ds = (fun o => (ds o : {summable I -> 'End(H)})).
  by apply/funext => o;
  rewrite /weighted_input scale1r.
have sw : summable (weighted_input (fun _ : O => (1 : C)) ds) by rewrite se;
  exact: kernelStateSums_packed_summable.
have de0 : (state_of_wf w0 : {summable I -> 'End(H)}) = sum (weighted_input (fun _ : O => (1 : C)) ds).
  apply/summableP => i;
  rewrite se sum_summableE;
  first exact: norm_bounded_cvg kernelStateSums_packed_summable.
  exact: de.
have h := @apply_weighted_sum I J O H K (fun _ : O => (1 : C)) ds (state_of_wf w0) sw de0.
have hj := congr1 (fun x : {summable J -> 'End(H)} => x j)h.
move: hj;
  rewrite sum_summableE;
  first exact: norm_bounded_cvg (weighted_output_summable K sw).
under eq_sum do rewrite /weighted_output summableE scale1r.
by [].
Qed.
End Kernels.

(* MarginalStateSums *)

Section Marginals.
Context {O I J : countType}{H K : chsType}.
Variable d : O -> (I * J)%type -> 'End(@default_tchsType H K).
Hypothesis sd : forall o, summable (d o).
Hypothesis sl : summable (fun o => Summable.build(sd o)).
Lemma series_left st :
  marginal_left (fun ij => sum (fun o => d o ij)) st =
  sum (fun o => marginal_left (d o) st).
Proof.
pose f (o : O) : {summable (I * J)%type -> 'End(@default_tchsType H K)} := Summable.build(sd o).
have es : (fun ij => sum (fun o => d o ij)) = (sum (Summable.build sl) : {summable (I * J)%type -> 'End(@default_tchsType H K)}).
  apply/funext => ij;
  symmetry;
  rewrite sum_summableE;
  first exact: summable_cvg.
by [].
rewrite es - left_summableE.
have he : left_summable (sum (Summable.build sl)) = sum (fun o => left_summable (f o)).
  apply: summable_linear_sumG;
  exists 1;
  split;
  first exact: ltr01.
  move => x;
  rewrite mul1r;
  exact: left_summable_contraction.
rewrite he sum_summableE.
- apply: norm_bounded_cvg;
    apply: (summable_norm_dom sl) => o;
    exact: left_summable_contraction.
- by apply: eq_sum => o;
    rewrite left_summableE.
Qed.
Lemma series_right st :
  marginal_right (fun ij => sum (fun o => d o ij)) st =
  sum (fun o => marginal_right (d o) st).
Proof.
pose f (o : O) : {summable (I * J)%type -> 'End(@default_tchsType H K)} := Summable.build(sd o).
have es : (fun ij => sum (fun o => d o ij)) = (sum (Summable.build sl) : {summable (I * J)%type -> 'End(@default_tchsType H K)}).
  apply/funext => ij;
  symmetry;
  rewrite sum_summableE;
  first exact: summable_cvg.
by [].
rewrite es - right_summableE.
have he : right_summable (sum (Summable.build sl)) = sum (fun o => right_summable (f o)).
  apply: summable_linear_sumG;
  exists 1;
  split;
  first exact: ltr01.
  move => x;
  rewrite mul1r;
  exact: right_summable_contraction.
rewrite he sum_summableE.
- apply: norm_bounded_cvg;
    apply: (summable_norm_dom sl) => o;
    exact: right_summable_contraction.
- by apply: eq_sum => o;
    rewrite right_summableE.
Qed.
End Marginals.

(* FrameCoupling *)

Section Four.
Context {O S : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let HV := @default_tchsType H V.
Let KW := @default_tchsType K W.
Let Full := @default_tchsType HV KW.
Variable U : 'FGI(@default_tchsType Active Frame, Full).
Hypothesis fid : @frame_identification H K V W U.
Variables (E : semType S S H H)(F : semType S S K K)
  (Efull : semType S S HV HV)(Ffull : semType S S KW KW).
Hypothesis eE : forall s t X, Efull s t X = tensor_map (E s t)(\:1 : 'SO(V))X.
Hypothesis eF : forall s t X, Ffull s t X = tensor_map (F s t)(\:1 : 'SO(W))X.
Variables (a r : O -> (S * S)%type -> 'End(Active))(b : O -> 'End(Frame)).
Hypotheses (wa : forall o, state_wf (a o))(db : forall o, b o \is denlf).
Hypothesis ec : forall o, exact_coupling (apply_kernel E (marginal_left (a o)))
  (apply_kernel F (marginal_right (a o)))(r o).
Hypotheses (sm : summable (fun o => raw_mass (a o) * Re (\Tr(b o))))
  (mb : sum (fun o => raw_mass (a o) * Re (\Tr(b o))) <= 1).
Lemma out_mass_le o : raw_mass (r o) <= raw_mass (a o).
Proof.
have ml := (marginals_mass_statement (ec o).2.2.1).1.
rewrite (ec o).2.2.2.1 in ml.
rewrite - ml - (marginals_mass_statement (wa o)).1.
exact: apply_mass_le (marginals_wf_statement (wa o)).1.
Qed.
Lemma out_weight_pos o : 0 <= raw_mass (r o) * Re (\Tr(b o)).
Proof.
apply: mulr_ge0;
  first exact: raw_mass_ge0 (ec o).2.2.1.
by move: (psdlf_trlf (denlf_psd (db o)));
  rewrite lecE/= => /andP[_].
Qed.
Lemma out_weight_le o :
  raw_mass (r o) * Re (\Tr(b o)) <= raw_mass (a o) * Re (\Tr(b o)).
Proof.
apply: ler_wpM2r;
  last exact: out_mass_le.
by move: (psdlf_trlf (denlf_psd (db o)));
  rewrite lecE/= => /andP[_].
Qed.
Lemma out_weight_summable : summable (fun o => raw_mass (r o) * Re (\Tr(b o))).
Proof.
exact: summable_dom sm out_weight_pos out_weight_le.
Qed.
Lemma out_weight_bound : sum (fun o => raw_mass (r o) * Re (\Tr(b o))) <= 1.
Proof.
exact: le_trans (real_series_le out_weight_summable sm out_weight_le) mb.
Qed.
Let wr (o : O) := (ec o).2.2.1.
Definition input := @result O [the countType of(S * S)%type] H K V W U a b wa db sm.
Definition frameCoupling_output := @result O [the countType of(S * S)%type] H K V W U r b wr db out_weight_summable.
Lemma input_wf : state_wf input.
Proof.
exact: result_wf mb.
Qed.
Lemma frameCoupling_output_wf : state_wf frameCoupling_output.
Proof.
exact: result_wf out_weight_bound.
Qed.
Let ai (o : O)(st : S * S) := frame U (a o st)(b o).
Let ri (o : O)(st : S * S) := frame U (r o st)(b o).
Lemma ai_wf o : state_wf (ai o).
Proof.
exact: (frame_wf U (wa o)(db o)).
Qed.
Lemma ri_wf o : state_wf (ri o).
Proof.
exact: (frame_wf U (wr o)(db o)).
Qed.
Lemma ai_mass_summable : summable (fun o => raw_mass (ai o)).
Proof.
exact: mass_summable sm.
Qed.
Lemma ri_mass_summable : summable (fun o => raw_mass (ri o)).
Proof.
exact: mass_summable out_weight_summable.
Qed.
Lemma ai_packed : summable (fun o => Summable.build(ai_wf o).2.1).
Proof.
exact: (@frame_terms_summable O _ Full ai (fun o => (ai_wf o).1)(fun o => (ai_wf o).2.1) ai_mass_summable).
Qed.
Lemma ri_packed : summable (fun o => Summable.build(ri_wf o).2.1).
Proof.
exact: (@frame_terms_summable O _ Full ri (fun o => (ri_wf o).1)(fun o => (ri_wf o).2.1) ri_mass_summable).
Qed.
Lemma components_exact o : exact_coupling
  (apply_kernel Efull (marginal_left (ai o)))
  (apply_kernel Ffull (marginal_right (ai o)))(ri o).
Proof.
exact: (component_exact fid eE eF (wa o)(db o)(ec o)).
Qed.
Lemma full_exact : exact_coupling
  (apply_kernel Efull (marginal_left input))
  (apply_kernel Ffull (marginal_right input))frameCoupling_output.
Proof.
have [wl wright] := marginals_wf_statement input_wf.
split;
  first exact: vdistr_state_wf (apply Efull (state_of_wf wl)).
split;
  first exact: vdistr_state_wf (apply Ffull (state_of_wf wright)).
split;
  first exact: frameCoupling_output_wf.
split;
  apply/funext => s.
- have ie : (input : (S * S)%type -> 'End(Full)) = (fun st => sum (fun o => ai o st)) by apply/funext => st;
    exact: resultE.
  have oe : (frameCoupling_output : (S * S)%type -> 'End(Full)) = (fun st => sum (fun o => ri o st)) by apply/funext => st;
    exact: resultE.
  rewrite oe (series_left ri_packed).
  under eq_sum do rewrite (components_exact _).2.2.2.1.
  have im : summable (fun o => raw_mass (marginal_left (ai o))).
    have e : (fun o => raw_mass (marginal_left (ai o))) = (fun o => raw_mass (ai o)).
    by apply/funext => o;
    exact: (marginals_mass_statement (ai_wf o)).1.
    rewrite e;
    exact: ai_mass_summable.
  symmetry;
    apply: (@apply_series O S S HV Efull (fun o => marginal_left (ai o)) (fun o => (marginals_wf_statement (ai_wf o)).1) im _ wl).
  move => i;
    rewrite ie;
    exact (@series_left O S S HV KW ai (fun o => (ai_wf o).2.1) ai_packed i).
- have ie : (input : (S * S)%type -> 'End(Full)) = (fun st => sum (fun o => ai o st)) by apply/funext => st;
    exact: resultE.
  have oe : (frameCoupling_output : (S * S)%type -> 'End(Full)) = (fun st => sum (fun o => ri o st)) by apply/funext => st;
    exact: resultE.
  rewrite oe (series_right ri_packed).
  under eq_sum do rewrite (components_exact _).2.2.2.2.
  have im : summable (fun o => raw_mass (marginal_right (ai o))).
    have e : (fun o => raw_mass (marginal_right (ai o))) = (fun o => raw_mass (ai o)).
    by apply/funext => o;
    exact: (marginals_mass_statement (ai_wf o)).2.
    rewrite e;
    exact: ai_mass_summable.
  symmetry;
    apply: (@apply_series O S S KW Ffull (fun o => marginal_right (ai o)) (fun o => (marginals_wf_statement (ai_wf o)).2) im _ wright).
  move => i;
    rewrite ie;
    exact (@series_right O S S HV KW ai (fun o => (ai_wf o).2.1) ai_packed i).
Qed.
End Four.

(* FrameReward *)

Section Four.
Context {I : countType}{H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Variable U : 'FGI(@default_tchsType Active Frame, Full).
Lemma frame_effect A B : A \is obslf -> B \is obslf -> frame U A B \is obslf.
Proof.
move => ea eb;
  rewrite obslfE;
  apply/andP;
  split.
- rewrite - psdlfE;
    exact (frame_positive U (obslf_psd ea) (obslf_psd eb)).
- have h := lef_formV U (obslf_le1 (tenf_obs (@default_tchsType Active Frame) ea eb)).
  by rewrite comp_lfun1r gisofEr in h.
Qed.
Lemma frame_reward (A : I -> 'End(Active)) (C : 'End(Frame)) (a : I -> 'End(Active)) (b : 'End(Frame)) :
  (forall i, A i \is obslf) -> C \is obslf -> state_wf a -> b \is denlf ->
  Re (sum (fun i => \Tr(frame U (A i)C \o frame U (a i)b))) =
  Re (sum (fun i => \Tr(A i \o a i))) * Re (\Tr(C \o b)).
Proof.
move => ea ec wa db.
under eq_sum do rewrite frame_pairing mulrC.
have st := effect_trace_summable ea wa.2.1.
have e : sum (fun i => \Tr(C \o b) * \Tr(A i \o a i)) = \Tr(C \o b) * sum (fun i => \Tr(A i \o a i)).
  change (sum (\Tr(C \o b) *: Summable.build st) = \Tr(C \o b) * sum (Summable.build st)).
  exact: summable_sumZ.
have hc : \Tr(C \o b) \is Num.real.
  exact (ger0_real (@trace_pos Frame C b ec (denlf_psd db))).
rewrite e mulrC;
  exact (@Re_mul_real (sum (fun i => \Tr(A i \o a i))) (\Tr(C \o b)) hc).
Qed.
End Four.

(* RewardStateSums *)

Section Series.
Context {O I : countType}{H : chsType}.
Variable d : O -> I -> 'End(H).
Hypothesis sd : forall o, summable (d o).
Hypothesis sl : summable (fun o => Summable.build(sd o)).
Variable A : I -> 'End(H).
Hypothesis ea : forall i, A i \is obslf.
Let P (i : I) : 'FO(H) := ObsLf_Build (ea i).
Let ts (o : O) : {summable I -> 'End(H)} := Summable.build(sd o).
Lemma reward_series d0 (s0 : summable d0) :
  (forall i, d0 i = sum (fun o => d o i)) ->
  Re (sum (fun i => \Tr(A i \o d0 i))) = sum (fun o => Re (sum (fun i => \Tr(A i \o d o i)))).
Proof.
move => de.
have e : (Summable.build s0 : {summable I -> 'End(H)}) = sum (Summable.build sl).
  apply/summableP => i;
  rewrite sum_summableE;
  first exact: summable_cvg.
  exact: de.
change (Re (pairing P (Summable.build s0)) = sum (fun o => Re (pairing P (ts o)))).
rewrite e pairing_sum.
symmetry;
  apply: real_sum.
apply: (summable_norm_dom sl) => o;
  exact: pairing_bound.
Qed.
End Series.

(* RewardSummability *)

Section Series.
Context {O I : countType}{H : chsType}.
Variable d : O -> I -> 'End(H).
Hypothesis sd : forall o, summable (d o).
Hypothesis sl : summable (fun o => Summable.build(sd o)).
Variable A : I -> 'End(H).
Hypothesis ea : forall i, A i \is obslf.
Let P (i : I) : 'FO(H) := ObsLf_Build (ea i).
Let ts (o : O) : {summable I -> 'End(H)} := Summable.build(sd o).
Lemma reward_summable :
  summable (fun o => Re (sum (fun i => \Tr(A i \o d o i)))).
Proof.
change (summable (fun o => Re (pairing P (ts o)))).
apply: real_part_summable.
apply: (summable_norm_dom sl) => o;
  exact: pairing_bound.
Qed.
Lemma point_summable i : summable (fun o => d o i).
Proof.
apply: (summable_norm_dom sl) => o.
have h := psum_norm_ler_norm (ts o) [fset i]%fset.
by rewrite psum1 in h.
Qed.
End Series.

(* CountableFrameReward *)

(* CountableProjectiveFrame *)

(* FrameProjectiveDomain *)

Section Four.
Context{H K V W : chsType}.
Let Active := tensor_space H K.
Let Frame := tensor_space V W.
Let Grouped := tensor_space Active Frame.
Let Full := tensor_space (tensor_space H V)(tensor_space K W).
Variable U : 'FGI(Grouped, Full).
Lemma framed_kernel_support (X : 'FP(Active))(C : 'FP(Frame))(rho : 'End(Full)) :
  rho \is psdlf ->
  (kerh ((\1 - tensor_op X C) \o U^A) \o rho \o kerh ((\1 - tensor_op X C) \o U^A) = rho <->
  framed_operator U X C \o rho \o framed_operator U X C = rho).
Proof.
move => pr.
pose T : 'FP(Grouped) := X \⊗ C.
have h := @pullback_support Full Grouped T U^A rho pr.
rewrite adjfK in h.
change ((kerh ((\1 - tensor_op X C) \o U^A) \o rho \o kerh ((\1 - tensor_op X C) \o U^A) == rho) =
  (T \o (U^A \o rho \o U) \o T == U^A \o rho \o U)) in h.
split => s.
- have ht : T \o (U^A \o rho \o U) \o T = U^A \o rho \o U.
    by apply/eqP;
    rewrite - h;
    apply/eqP.
  have hh := congr1 (fun z : 'End(Grouped) => U \o z \o U^A)ht.
  move: hh;
    by rewrite /T /framed_operator - !comp_lfunA gisofEr comp_lfun1r (comp_lfunA U U^A rho) gisofEr comp_lfun1l.
- have hh := congr1 (fun z : 'End(Full) => U^A \o z \o U)s.
  have ht : T \o (U^A \o rho \o U) \o T = U^A \o rho \o U.
    move: hh;
    by rewrite /T /framed_operator !comp_lfunA gisofEl comp_lfun1l
      - [X in X = U^A \o rho \o U]comp_lfunA gisofEl comp_lfun1r.
  apply/eqP;
    rewrite h;
    exact/eqP.
Qed.
End Four.

(* KernelFrameInterfaces *)

Section Generic.
Context {I J : countType} {H K : chsType}.
Lemma kernel_run_wf (E : semType I I H H) (d : I -> 'End(H)) :
  state_wf d -> state_wf (run_kernel (fun s t => E s t) d).
Proof.
move => wd;
  have h := vdistr_state_wf (apply E (state_of_wf wd)).
exact: h.
Qed.
Lemma kernel_run_normalized (E : semType I I H H) d :
  kernel_ast E -> normalized d -> normalized (run_kernel (fun s t => E s t) d).
Proof.
move => ae [wd md];
  split;
  first exact: kernel_run_wf wd.
by rewrite (ae d wd) md.
Qed.
Lemma kernel_run_scale (E : semType I I H H) d a :
  state_wf d -> run_kernel (fun s t => E s t) (scale_state a d) =
  scale_state a (run_kernel (fun s t => E s t) d).
Proof.
move => wd;
  apply/funext => t;
  rewrite /run_kernel /scale_state.
under eq_sum do rewrite linearZ/=.
exact: raw_sumZ _ (@columns_summable I I H E (state_of_wf wd) t).
Qed.
Lemma kernel_run_zero (E : semType I I H H) :
  run_kernel (fun s t => E s t) (fun => 0) = (fun => 0).
Proof.
apply/funext => t;
  rewrite /run_kernel.
under eq_sum do rewrite linear0.
exact: summable_sum_cst0.
Qed.
End Generic.

Section Generic.
Context {I J : countType} {H K : chsType}.
Definition kernel_exact (E : semType I I H H) (F : semType J J K K)
  (g out : I * J -> 'End(tensor_space H K)) :=
  exact_coupling (run_kernel (fun s t => E s t) (marginal_left g))
  (run_kernel (fun s t => F s t) (marginal_right g)) out.
Lemma kernel_witness_scale (E : semType I I H H) (F : semType J J K K) g out a :
  0 <= a -> a <= 1 -> state_wf g -> kernel_exact E F g out ->
  kernel_exact E F (scale_state a g) (scale_state a out).
Proof.
move => a0 a1 wg ew;
  have [wl wr] := marginals_wf_statement wg.
have [ml mr] := marginals_scale a wg.
rewrite /kernel_exact ml mr (kernel_run_scale E a wl) (kernel_run_scale F a wr).
exact: (@exact_coupling_scale I J H K a _ _ out a0 a1 ew).
Qed.
Lemma kernel_exact_subnormalized
  (G : (I * J -> 'End(tensor_space H K)) -> Prop)
  (P Q : assertion.assertion (I * J)%type (tensor_space H K))
  (E : semType I I H H) (F : semType J J K K) :
  kernel_normalization_closed G -> admissible P -> admissible Q ->
  (forall n, normalized n -> G n -> exists out,
  kernel_exact E F n out /\ (assertion.expect Q out <= assertion.expect P n)%E) ->
  forall g, state_wf g -> G g -> exists out,
  kernel_exact E F g out /\ (assertion.expect Q out <= assertion.expect P g)%E.
Proof.
move => closed ap aq v g wg gg.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = (fun => 0) := raw_mass0 wg mz.
  have wz : state_wf (fun _ : I * J => (0 : 'End(tensor_space H K))).
    exact: vdistr_state_wf (@bottom [the countType of(I * J)%type] (tensor_space H K)).
  exists(fun => 0);
    split.
  + rewrite gz /kernel_exact.
    have [zl zr] := @marginals_zero I J H K.
    rewrite zl zr !kernel_run_zero.
    have [wl wr] := marginals_wf_statement wz;
      rewrite zl zr in wl wr.
    by split => //;
      split => //;
      split => //;
      split.
  + by rewrite gz !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have nz : mass g <> 0 by apply/eqP.
  have gn : G n := closed g wg nz gg.
  have [out[ew cost]] := v n nn gn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  exists(scale_state (mass g)out);
    split.
  + have h := kernel_witness_scale m0 wg.2.2 nn.1 ew.
    by rewrite back in h.
  + have me0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l me0 cost.
    rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq ew.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.
Lemma kernel_partial_exact_under
  (G : (I * J -> 'End(tensor_space H K)) -> Prop)
  (P Q : assertion.assertion (I * J)%type (tensor_space H K))
  (E : semType I I H H) (F : semType J J K K) :
  kernel_ast E -> kernel_ast F -> kernel_normalization_closed G ->
  kernel_partial_under G P E F Q ->
  forall g, state_wf g -> G g -> exists out,
  kernel_exact E F g out /\ (assertion.expect Q out <= assertion.expect P g)%E.
Proof.
move => ae af closed [ap[aq v]].
apply: kernel_exact_subnormalized closed ap aq _.
move => n nn gn;
  have [out[pw cost]] := v n nn gn.
have [nl nr] := normalized_marginals nn.
exists out;
  split => //.
exact: (proj1 (@partial_exact_normalized_statement _ _ H K _ _ out
  (kernel_run_normalized ae nl) (kernel_run_normalized af nr)) pw).
Qed.
End Generic.

(* KernelFrameRewards *)

Section Generic.
Context {I J : countType} {H K : chsType}.
Definition reward (A g : I * J -> 'End(tensor_space H K)) :=
  Re (sum (fun i => \Tr(A i \o g i))).
Lemma kernel_complement_admissible (A : I * J -> 'End(tensor_space H K)) :
  (forall i, A i \is obslf) -> admissible (kernel_complement A).
Proof.
move => ea;
  exact: admissible_bounded_statement (effect_cost (complement_effect ea)).2.
Qed.
Lemma kernel_complement_expect (A g : I * J -> 'End(tensor_space H K)) :
  (forall i, A i \is obslf) -> state_wf g ->
  assertion.expect (kernel_complement A)g = (mass g - reward A g)%:E.
Proof.
move => ea wg;
  rewrite /kernel_complement (bounded_expect_statement (effect_cost (complement_effect ea)).2 wg).
congr EFin;
  exact: complement_reward ea wg.
Qed.
Lemma kernel_partial_reward
  (G : (I * J -> 'End(tensor_space H K)) -> Prop)
  (A B : I * J -> 'End(tensor_space H K))
  (E : semType I I H H) (F : semType J J K K) :
  (forall i, A i \is obslf) -> (forall i, B i \is obslf) ->
  kernel_ast E -> kernel_ast F -> kernel_normalization_closed G ->
  kernel_partial_under G (kernel_complement A) E F (kernel_complement B) ->
  forall g, state_wf g -> G g -> exists out, kernel_exact E F g out /\
  reward A g <= reward B out + mass g - mass out.
Proof.
move => ea eb ae af closed v g wg gg.
have [out[ew cost]] := kernel_partial_exact_under ae af closed v wg gg.
exists out;
  split => //.
move: cost;
  rewrite (kernel_complement_expect eb ew.2.2.1)(kernel_complement_expect ea wg) lee_fin.
exact: (proj2 (complement_cost_order _ _ _ _)).
Qed.
Lemma kernel_reward_partial
  (G : (I * J -> 'End(tensor_space H K)) -> Prop)
  (A B : I * J -> 'End(tensor_space H K))
  (E : semType I I H H) (F : semType J J K K) :
  (forall i, A i \is obslf) -> (forall i, B i \is obslf) ->
  (forall g, state_wf g -> G g -> exists out, kernel_exact E F g out /\
  reward A g <= reward B out + mass g - mass out) ->
  kernel_partial_under G (kernel_complement A) E F (kernel_complement B).
Proof.
move => ea eb v;
  split;
  first exact: kernel_complement_admissible ea.
split;
  first exact: kernel_complement_admissible eb.
move => g ng gg;
  have [out[ew rew]] := v g ng.1 gg.
exists out;
  split;
  first exact: exact_is_partial ew.
rewrite (kernel_complement_expect eb ew.2.2.1)(kernel_complement_expect ea ng.1) lee_fin.
exact: (proj1 (complement_cost_order _ _ _ _) rew).
Qed.
End Generic.

(* KernelProjectiveInterfaces *)

Section Generic.
Context {I J : countType} {H K : chsType}.
Lemma kernel_partial_projective (X Y : I * J -> 'FP(tensor_space H K))
  (E : semType I I H H) (F : semType J J K K) :
  kernel_ast E -> kernel_ast F ->
  kernel_partial_under (fun _ => True)(projective X) E F (projective Y) ->
  forall g, state_wf g -> (forall i, X i \o g i \o X i = g i) ->
  exists out, kernel_exact E F g out /\ forall i, Y i \o out i \o Y i = out i.
Proof.
move => ae af v g wg sx.
have closed : kernel_normalization_closed (fun _ : I * J -> 'End(tensor_space H K) => True) by [].
have [out[ew cost]] := kernel_partial_exact_under ae af closed v wg Logic.I.
exists out;
  split => //.
apply/(proj1 (@projective_zero_statement _ _ Y out ew.2.2.1)).
have zx := proj2 (@projective_zero_statement _ _ X g wg)sx.
have nn := expect_nonnegative_statement (projective_admissible_statement Y)ew.2.2.1.
apply/eqP;
  rewrite eq_le nn andbT.
by move: cost;
  rewrite zx.
Qed.
End Generic.

(* UnitKernelMatrix *)

Lemma pair_constant_wf (H : chsType) (rho : 'End(H)) :
  rho \is denlf -> state_wf (fun _ : unit * unit => rho).
Proof.
move => dr.
have eqr : (fun _ : unit * unit => rho) = cqstate.point (tt, tt) (DenLf_Build dr).
  by apply/funext => [[] []].
rewrite eqr;
  exact: vdistr_state_wf.
Qed.
Lemma pair_constant_normalized (H : chsType) (rho : 'End(H)) :
  rho \is den1lf -> normalized (fun _ : unit * unit => rho).
Proof.
move => dr;
  split;
  first exact: pair_constant_wf (den1lf_den dr).
by rewrite /mass /raw_mass sum_unit_pair (den1lf_trlf dr).
Qed.
Lemma pair_normalized_density (H : chsType) (g : unit * unit -> 'End(H)) :
  normalized g -> g (tt, tt) \is den1lf.
Proof.
move => [wg mg];
  apply/den1lfP;
  split;
  first exact: wg.1.
have h := raw_trace_complex wg.1 wg.2.1.
by rewrite sum_unit_pair mg rmorph1 in h.
Qed.
Lemma pair_expect (H : chsType) (P : assertion.assertion (unit * unit)%type H)
  (g : unit * unit -> 'End(H)) :
  admissible P -> state_wf g -> assertion.expect P g = block_expect (P (tt, tt)) (g (tt, tt)).
Proof.
move => ap wg.
have dr : g (tt, tt) \is denlf.
  apply/denlfP;
  split;
  first exact: wg.1.
  have mg := wg.2.2;
  rewrite /mass /raw_mass sum_unit_pair in mg.
  by rewrite - [\Tr(g (tt, tt))](RRe_real (ger0_real (psdlf_trlf (wg.1 (tt, tt))))) lecR.
have eqr : g = cqstate.point (tt, tt) (DenLf_Build dr).
  by apply/funext => x;
  case: x => a b;
  case: a;
  case: b.
rewrite eqr;
  exact: extended_expect_point ap.
Qed.
Lemma unit_kernel_run (H : chsType) (E : 'QO(H)) (d : unit -> 'End(H)) :
  run_kernel (fun s t => unit_kernel E s t) d = fun _ => E (d tt).
Proof.
apply/funext => t;
  case: t;
  rewrite /run_kernel sum_unit /unit_kernel /sunit
  /sunit_vdistr /sunit_def /=.
by [].
Qed.
Lemma unit_left (H : chsType) (g : unit * unit -> 'End(tensor_space H H)) :
  marginal_left g = fun _ : unit => @ptracef2 H H H _ _ (g (tt, tt)).
Proof.
apply/funext => t;
  case: t;
  by rewrite /marginal_left sum_unit.
Qed.
Lemma unit_right (H : chsType) (g : unit * unit -> 'End(tensor_space H H)) :
  marginal_right g = fun _ : unit => @ptracef1 H H H _ _ (g (tt, tt)).
Proof.
apply/funext => t;
  case: t;
  by rewrite /marginal_right sum_unit.
Qed.
Lemma marginal_den1 (H : chsType) (x : 'End(tensor_space H H)) :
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
Lemma matrix_exact_density (H : chsType) (rho sigma : 'End(H))
  (out : 'End(tensor_space H H)) :
  rho \is den1lf -> matrix_exact rho sigma out -> out \is den1lf.
Proof.
move => dr [dw[ml mr]];
  apply/den1lfP;
  split;
  first exact: denlf_psd dw.
by rewrite trlf_ptrace2f ml (den1lf_trlf dr).
Qed.
Lemma constant_exact_matrix (H : chsType) (rho sigma : 'End(H))
  (out : 'End(tensor_space H H)) : rho \is den1lf -> sigma \is den1lf ->
  matrix_exact rho sigma out ->
  exact_coupling (fun _ : unit => rho) (fun _ : unit => sigma) (fun _ : unit * unit => out).
Proof.
move => dr ds ex;
  split;
  first exact: (constant_normalized dr).1.
split;
  first exact: (constant_normalized ds).1.
split;
  first exact: pair_constant_wf ex.1.
split;
  apply/funext => t;
  case: t;
  rewrite ?unit_left ?unit_right;
  exact: ex.2.1 || exact: ex.2.2.
Qed.

(* InverseRegrouping *)

Section Four.
Context{H K V W : chsType}.
Let HK := @default_tchsType H K.
Let VW := @default_tchsType V W.
Let HV := @default_tchsType H V.
Let KW := @default_tchsType K W.
Let Source := @default_tchsType HK VW.
Let Target := @default_tchsType HV KW.
Let U := @tensor_support.regroup H K V W.
Lemma unregroup_frame_identification :
  @frame_identification H V K W tensor_support.unregroup.
Proof.
move => a c b d;
  exact: tensor_support.unregroup_elementary.
Qed.

End Four.

(* Signed frame costs *)

Section GeneralFrameCost.
Context {I : countType} {H K V W : chsType}.
Local Notation Ac := (tensor_space H K).
Local Notation Sp := (tensor_space V W).
Local Notation Full := (tensor_space (tensor_space H V) (tensor_space K W)).
Variable U : 'FGI(tensor_space Ac Sp, Full).
Variable Cframe : 'End(Sp).
Hypothesis pc : Cframe \is psdlf.
Variable A : I -> 'End(Ac).
Hypothesis aa : admissible (kernel_complement A).

Let A0 := fun i => \1 - A i.
Let full := kernel_complement (fun i => frame U (A i) Cframe).
Let m := chosen_lower_bound (kernel_complement A).
Let C0 := (\1 : 'End(Sp)) + (m - 1)%:C *: Cframe.
Let shifted_cost := fun i => frame U (A0 i - m%:C *: (\1 : 'End(Ac))) Cframe.
Let correction := frame U (\1 : 'End(Ac)) C0.

Local Lemma frame_one : frame U (\1 : 'End(Ac)) (\1 : 'End(Sp)) = (\1 : 'End(Full)).
Proof. by rewrite /frame /framed_operator tenf11 comp_lfun1r gisofEr. Qed.

Local Lemma tensor_shifted_cost_psd i : shifted_cost i \is psdlf.
Proof.
apply: frame_positive; last exact: pc.
have h := chosen_lower_boundP aa i.
rewrite /kernel_complement /block_lower_bound /compressed /domain /finite_part /= comp_lfun1l comp_lfun1r in h.
by rewrite /shifted_cost /A0 psdlfE subv_ge0.
Qed.

Local Lemma correction_bounded : bounded (assertion.embed (fun _ : I => correction)).
Proof.
have hc : C0 \is hermlf.
  apply/hermlfP; rewrite /C0 adjfD adjf1 adjfZ conj_Creal.
    by apply/complex_realP; exists (m - 1).
  by rewrite (hermlfP _ (psdlf_herm pc)).
have cq : correction \is hermlf.
  by apply/hermlfP; rewrite /correction /frame /framed_operator !adjf_comp
    adjfK tenf_adj adjf1 (hermlfP _ hc) comp_lfunA.
exact: singleton_bounded cq.
Qed.

Local Lemma framed_cost_sum : full = add (assertion.embed shifted_cost) (assertion.embed (fun _ : I => correction)).
Proof.
apply/funext => i.
rewrite /full /add /block_add /kernel_complement /assertion.embed /block_embed
  /domain /finite_part /= caphE caphh hspace_of_proj.unlock /=.
congr (Block _ _).
have hl s (x y : 'End(Ac)) : frame U (s *: x + y) Cframe =
    s *: frame U x Cframe + frame U y Cframe := frame_linear U Cframe s x y.
have hr s (x y : 'End(Sp)) : frame U (\1 : 'End(Ac)) (s *: x + y) =
    s *: frame U (\1 : 'End(Ac)) x + frame U (\1 : 'End(Ac)) y := frame_linearR U _ s x y.
have hsub (x y : 'End(Ac)) : frame U (x - y) Cframe = frame U x Cframe - frame U y Cframe.
  by rewrite /frame /framed_operator tenfBl comp_lfunDr comp_lfunNr comp_lfunDl comp_lfunNl.
rewrite /shifted_cost /A0 /correction /C0
  (addrC (\1 : 'End(Sp)) ((m - 1)%:C *: Cframe)).
rewrite !hsub hr frame_one.
have hz z : frame U (z *: (\1 : 'End(Ac))) Cframe = z *: frame U (\1 : 'End(Ac)) Cframe.
  move: (hl z (\1 : 'End(Ac)) 0).
  have f0 : frame U (0 : 'End(Ac)) Cframe = 0 by rewrite /frame /framed_operator ten0f !comp_lfun0r comp_lfun0l.
  by rewrite f0 !addr0.
rewrite hz rmorphB scalerBl scale1r.
set T := frame U (\1 : 'End(Ac)) Cframe.
set D := frame U (A i) Cframe.
set S := m%:C *: T.
have cancel : - S + (S - T + \1) = - T + \1.
  by rewrite !addrA addNr add0r.
by rewrite -addrA cancel addrA [T - D]addrC -(addrA (- D) T (- T)) addrN addr0 addrC.
Qed.

Lemma signed_frame_admissible : admissible full.
Proof.
rewrite framed_cost_sum.
apply: add_admissible_statement.
- exact: admissible_nonnegative_statement ((proj2 (embed_nonnegative shifted_cost)) tensor_shifted_cost_psd).
- exact: admissible_bounded_statement correction_bounded.
Qed.
Lemma signed_frame_expectation a b :
  state_wf a -> b \is denlf ->
  let r := Re (\Tr (Cframe \o b)) in
  let q := Re (\Tr b) in
  (assertion.expect full (fun i => frame U (a i) b) =
    r%:E * assertion.expect (kernel_complement A) a + ((q - r) * mass a)%R%:E)%E.
Proof.
move => wa db r q.
have pb := denlf_psd db.
have wf := frame_wf U wa db.
have nonneg := (proj2 (embed_nonnegative shifted_cost)) tensor_shifted_cost_psd.
have aP := admissible_nonnegative_statement nonneg.
have aC := admissible_bounded_statement correction_bounded.
have rp : 0 <= r by
  move: (psdlf_TrM pc pb); rewrite lecE /= => /andP[].
have nn : nonnegative (shift (- m) (kernel_complement A)).
  split; first exact: (shift_admissible_statement (- m) aa).1.
  move => i; exact: block_shift_nonnegative_bound (chosen_lower_boundP aa i).
have p1 i : (0 <= block_expect ((shift (- m) (kernel_complement A)) i) (a i))%E.
  exact: block_expect_nonnegative (nn.2 i) (wa.1 i).
have fp i : block_expect (assertion.embed shifted_cost i) (frame U (a i) b) =
  (r%:E * block_expect ((shift (- m) (kernel_complement A)) i) (a i))%E.
  have cr := ger0_real (psdlf_TrM pc pb).
  rewrite /assertion.embed /shifted_cost block_embed_expect frame_pairing (@Re_mul_real _ _ cr).
  rewrite /shift /block_shift /kernel_complement /assertion.embed /finite_part /domain /=.
  by rewrite /block_expect comp_lfun1l comp_lfun1r eqxx rmorphN scaleNr -EFinM mulrC.
have paired : assertion.expect (assertion.embed shifted_cost) (fun i => frame U (a i) b) =
    (r%:E * assertion.expect (shift (- m) (kernel_complement A)) a)%E.
  rewrite (expect_nonnegative_sum nonneg wf) (expect_nonnegative_sum nn wa).
  by rewrite (positive_esum_ext fp) (positive_esum_scale p1 rp).
have remainder : assertion.expect (assertion.embed (fun _ : I => correction)) (fun i => frame U (a i) b) =
  ((q + (m - 1) * r) * mass a)%:E.
  rewrite (bounded_expect_statement correction_bounded wf).
  congr EFin.
  have htrace i : \Tr (correction \o frame U (a i) b) = \Tr (C0 \o b) * \Tr (a i).
    by rewrite /correction frame_pairing comp_lfun1l mulrC.
  rewrite (eq_sum htrace).
  have st := trace_summable wa.2.1.
  have sq : sum (fun i => \Tr (C0 \o b) * \Tr (a i)) =
      \Tr (C0 \o b) * sum (fun i => \Tr (a i)).
    change (sum (\Tr (C0 \o b) *: Summable.build st) = \Tr (C0 \o b) * sum (Summable.build st)).
    exact: summable_sumZ.
  have ram : (mass a)%:C \is Num.real by apply/complex_realP; exists (mass a).
  rewrite sq (raw_trace_complex wa.1 wa.2.1) (@Re_mul_real _ _ ram).
  have rr : ((m - 1)%:C : C) \is Num.real by apply/complex_realP; exists (m - 1).
  congr (_ * _).
  rewrite /C0 comp_lfunDl comp_lfun1l -comp_lfunZl linearD linearZ raddfD.
  change (q + Re (((m - 1)%:C : C) * \Tr (Cframe \o b)) = q + (m - 1) * r).
  rewrite (mulrC ((m - 1)%:C : C)) (Re_mul_real _ rr).
  change (q + r * (m - 1) = q + (m - 1) * r).
  by rewrite (mulrC r).
refine (eq_trans (congr1 (fun F => assertion.expect F (fun i => frame U (a i) b)) framed_cost_sum) _).
refine (eq_trans (expect_add_statement aP aC wf) _).
refine (eq_trans (f_equal2 +%E paired remainder) _).
pose k := ((q + (m - 1) * r) * mass a)%:E.
have ee := expect_shift_statement (- m) aa wa.
refine (eq_trans (congr1 (fun z => (r%:E * z + k)%E) ee) _).
set c := assertion.expect (kernel_complement A) a.
set w := mass a.
have both_defined : (c +? ((- m) * w)%:E)%E.
  apply: fin_num_adde_defl; by [].
rewrite (muleDr _ both_defined) // -addeA -EFinM /k -/w -EFinD.
congr (_ + _)%E.
congr EFin.
ring.
Qed.
End GeneralFrameCost.

(* Projective frame rule *)

Section PartialKernelBudget.
Context {I J : countType} {H K : chsType}.
Local Notation Joint := (I * J -> 'End(tensor_space H K)).
Variables (E : semType I I H H) (F : semType J J K K).
Local Notation EL g := (apply_kernel E (marginal_left g)).
Local Notation FR g := (apply_kernel F (marginal_right g)).
Variables (G : Joint -> Prop) (P Q : assertion.assertion (I * J)%type (tensor_space H K)).

Lemma factor_partial_witness :
  kernel_partial_under G P E F Q ->
  forall g : Joint, state_wf g ->
    (mass g <> 0 -> G (scale_state ((mass g)^-1)%R g)) ->
  exists out, partial_coupling (mass g) (EL g) (FR g) out /\ (assertion.expect Q out <= assertion.expect P g)%E.
Proof.
move => [ap [aq valid]] g wg allowed.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz | nz].
- have gz := raw_mass0 wg mz.
  have wz : state_wf (fun _ : I * J => (0 : 'End(tensor_space H K))).
    exact: vdistr_state_wf (@bottom [the countType of (I * J)%type] (tensor_space H K)).
  have [zl zr] := @marginals_zero I J H K.
  have [wl wr] := marginals_wf_statement wz.
  rewrite zl zr in wl wr.
  exists (fun => 0); split; last by rewrite gz !expect_zero_state.
  rewrite mz gz zl zr /apply_kernel !kernel_run_zero.
  split => //; split => //; split => //; split => //.
  rewrite !mass_zero_state.
  by split => //; split => //; split; [rewrite zl | split; [rewrite zr | rewrite add0r]].
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym nz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have ne : mass g <> 0 by apply/eqP.
  have [out [coupled cost]] := valid n nn (allowed ne).
  have back : scale_state (mass g) n = g.
    by apply/funext => i; rewrite /scale_state /n scalerA -rmorphM mulfV // rmorph1 scale1r.
  exists (scale_state (mass g) out); split.
  + have scaled := @partial_coupling_scale I J H K (mass g) _ _ out m0 wg.2.2 coupled.
    have [nl nr] := marginals_wf_statement nn.1.
    have [ml mr] := marginals_scale (mass g) nn.1.
    rewrite - (kernel_run_scale E (mass g) nl) - (kernel_run_scale F (mass g) nr) in scaled.
    change (partial_coupling (mass g) (apply_kernel E (scale_state (mass g) (marginal_left n)))
      (apply_kernel F (scale_state (mass g) (marginal_right n))) (scale_state (mass g) out)) in scaled.
    by rewrite -ml -mr back in scaled.
  + have mE : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have hh := lee_wpmul2l mE cost.
    by rewrite - (@expect_state_scale _ _ (mass g) Q out m0 aq coupled.2.2.2.1)
      - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in hh.
Qed.
End PartialKernelBudget.

Section ComponentBudget.
Context {I J : countType} {H K V W : chsType}.
Local Notation Ac := (tensor_space H K).
Local Notation Sp := (tensor_space V W).
Local Notation HV := (tensor_space H V).
Local Notation KW := (tensor_space K W).
Local Notation Full := (tensor_space HV KW).
Variable U : 'FGI(tensor_space Ac Sp, Full).
Hypothesis idU : @frame_identification H K V W U.
Variables (E : semType I I H H) (F : semType J J K K).
Variables (Efull : semType I I HV HV) (Ffull : semType J J KW KW).
Hypothesis eE : forall s t X, Efull s t X = tensor_map (E s t) (\:1 : 'SO(V)) X.
Hypothesis eF : forall s t X, Ffull s t X = tensor_map (F s t) (\:1 : 'SO(W)) X.

Let framed (a : I * J -> 'End(Ac)) (b : 'End(Sp)) :=
  fun st => frame U (a st) b.

Local Lemma tensor_fixed_mass (T : countType) (B D : chsType)
    (d : T -> 'End(B)) (x : 'End(D)) :
  summable d -> x \is psdlf ->
  mass (fun i => tensor_op (d i) x) = mass d * Re (\Tr x).
Proof.
move => sd px; rewrite /raw_mass.
under eq_sum do rewrite tenf_trlf mulrC.
have st := trace_summable sd.
have e : sum (fun i => \Tr x * \Tr (d i)) = \Tr x * sum (fun i => \Tr (d i)).
  change (sum (\Tr x *: Summable.build st) = \Tr x * sum (Summable.build st)).
  exact: summable_sumZ.
rewrite e mulrC.
exact: Re_mul_real (ger0_real (psdlf_trlf px)).
Qed.

Lemma framed_component_witness a r b :
  state_wf a -> b \is denlf ->
  partial_coupling (mass a) (apply_kernel E (marginal_left a))
    (apply_kernel F (marginal_right a)) r ->
  partial_coupling (mass (framed a b)) (apply_kernel Efull (marginal_left (framed a b)))
    (apply_kernel Ffull (marginal_right (framed a b))) (framed r b).
Proof.
move => wa db part.
have [ba [wd [we [wr [ld [le [ml [mr defect]]]]]]]] := part.
have wa' := frame_wf U wa db.
have wr' := frame_wf U wr db.
have [wl wright] := marginals_wf_statement wa'.
have [wal war] := marginals_wf_statement wa.
pose bv := @ptracef2 V V W Sp Sp b.
pose bw := @ptracef1 V W W Sp Sp b.
have bvP : bv \is psdlf := ptrace_left_positive (denlf_psd db).
have bwP : bw \is psdlf := ptrace_right_positive (denlf_psd db).
have eL : apply_kernel Efull (marginal_left (framed a b)) =
  (fun s => tensor_op (apply_kernel E (marginal_left a) s) bv).
  have eqL : marginal_left (framed a b) = (fun s => tensor_op (marginal_left a s) bv).
    by apply/funext => i; exact: @frame_left_state I J H K V W U idU a b wa.1 wa.2.1 i.
  rewrite eqL; apply/funext => i.
  exact: (@apply_local I I H V E Efull eE (marginal_left a) wal bv i).
have eR : apply_kernel Ffull (marginal_right (framed a b)) =
  (fun s => tensor_op (apply_kernel F (marginal_right a) s) bw).
  have eqR : marginal_right (framed a b) = (fun s => tensor_op (marginal_right a s) bw).
    by apply/funext => j; exact: @frame_right_state I J H K V W U idU a b wa.1 wa.2.1 j.
  rewrite eqR; apply/funext => j.
  exact: (@apply_local J J K W F Ffull eF (marginal_right a) war bw j).
have qb : 0 <= Re (\Tr b) := trace_weight_nonnegative (denlf_psd db).
have mL : mass (apply_kernel Efull (marginal_left (framed a b))) =
    mass (apply_kernel E (marginal_left a)) * Re (\Tr b).
  rewrite eL (tensor_fixed_mass wd.2.1 bvP) /bv.
  by rewrite -trlf_ptrace2f.
have mR : mass (apply_kernel Ffull (marginal_right (framed a b))) =
    mass (apply_kernel F (marginal_right a)) * Re (\Tr b).
  rewrite eR (tensor_fixed_mass we.2.1 bwP) /bw.
  by rewrite -trlf_ptrace1f.
have mf0 : mass (framed a b) = mass a * Re (\Tr b) :=
  frame_mass U wa.1 wa.2.1 (denlf_psd db).
have mf1 : mass (framed r b) = mass r * Re (\Tr b) :=
  frame_mass U wr.1 wr.2.1 (denlf_psd db).
split; first exact: raw_mass_ge0 wa'.
split; first exact: kernel_run_wf wl.
split; first exact: kernel_run_wf wright.
split; first exact: wr'.
split; first by rewrite mL mf0; apply: ler_wpM2r.
split; first by rewrite mR mf0; apply: ler_wpM2r.
split.
- move => i; rewrite eL /framed (@frame_left_state I J H K V W U idU r b wr.1 wr.2.1).
  rewrite -subv_ge0 -tenfBl.
  by apply: tenf_ge0; [rewrite subv_ge0; apply: ml | rewrite -psdlfE].
split.
- move => j; rewrite eR /framed (@frame_right_state I J H K V W U idU r b wr.1 wr.2.1).
  rewrite -subv_ge0 -tenfBl.
  by apply: tenf_ge0; [rewrite subv_ge0; apply: mr | rewrite -psdlfE].
rewrite mL mR mf0 mf1 -!mulrDl.
by apply: ler_wpM2r.
Qed.
End ComponentBudget.

Section SumBudgets.
Context {O I J : countType} {H K : chsType}.
Local Notation Joint := (I * J -> 'End(tensor_space H K)).
Variables (E : semType I I H H) (F : semType J J K K).
Variable (a r : O -> Joint).

Let L (g : Joint) := apply_kernel E (marginal_left g).
Let Rr (g : Joint) := apply_kernel F (marginal_right g).
Hypothesis wa : forall o, state_wf (a o).
Hypothesis pc : forall o, partial_coupling (mass (a o)) (L (a o)) (Rr (a o)) (r o).
Hypothesis sa : summable (fun o => mass (a o)).
Variable g : Joint.
Hypothesis ng : normalized g.
Hypothesis ga : forall st, g st = sum (fun o => a o st).

Local Lemma mass_of_state_series (T : countType) (V : chsType)
    (f : O -> T -> 'End(V)) (s : T -> 'End(V)) (w : forall o, state_wf (f o)) :
  summable (fun o => mass (f o)) ->
  (forall i, s i = sum (fun o => f o i)) ->
  mass s = sum (fun o => mass (f o)).
Proof.
move => sf eqs.
have -> : s = @countableStateSums_output O T V f (fun o => (w o).1)
    (fun o => (w o).2.1) sf.
  by apply/funext => i; rewrite eqs outputE.
exact: output_mass.
Qed.

Lemma frame_input_series_mass : sum (fun o => mass (a o)) = 1.
Proof. by rewrite -(mass_of_state_series wa sa ga) ng.2. Qed.

Let wr o := (pc o).2.2.2.1.

Lemma frame_output_mass_le o : mass (r o) <= mass (a o).
Proof.
have [rl _] := marginals_wf_statement (wr o).
have [ml _] := marginals_mass_statement (wr o).
by rewrite -ml; exact: le_trans (state_le_mass rl (pc o).2.1 (pc o).2.2.2.2.2.2.1)
  (pc o).2.2.2.2.1.
Qed.

Lemma frame_output_series_summable : summable (fun o => mass (r o)).
Proof.
exact: summable_dom sa (fun o => raw_mass_ge0 (wr o)) frame_output_mass_le.
Qed.

Definition frame_output_series := @countableStateSums_output O [the countType of (I * J)%type]
  (tensor_space H K) r (fun o => (wr o).1) (fun o => (wr o).2.1) frame_output_series_summable.

Lemma frame_output_series_wf : state_wf frame_output_series.
Proof.
apply: countableStateSums_output_wf.
rewrite - frame_input_series_mass.
exact: real_series_le frame_output_series_summable sa frame_output_mass_le.
Qed.

Lemma frame_output_series_partial :
  partial_coupling 1 (L g) (Rr g) frame_output_series.
Proof.
have wg := ng.1.
have [lwg rwg] := marginals_wf_statement wg.
have wl := kernel_run_wf E lwg.
have wRight := kernel_run_wf F rwg.
have ml_s : summable (fun o => mass (marginal_left (a o))).
  under eq_fun do rewrite (marginals_mass_statement (wa _)).1.
  exact: sa.
have mr_s : summable (fun o => mass (marginal_right (a o))).
  under eq_fun do rewrite (marginals_mass_statement (wa _)).2.
  exact: sa.
have lw o := (pc o).2.1.
have rw o := (pc o).2.2.1.
have ls : summable (fun o => mass (L (a o))).
  exact: summable_dom sa (fun o => raw_mass_ge0 (lw o)) (fun o => (pc o).2.2.2.2.1).
have rs : summable (fun o => mass (Rr (a o))).
  exact: summable_dom sa (fun o => raw_mass_ge0 (rw o)) (fun o => (pc o).2.2.2.2.2.1).
have ap := frame_terms_summable (fun o => (wa o).1) (fun o => (wa o).2.1) sa.
have rp := frame_terms_summable (fun o => (wr o).1) (fun o => (wr o).2.1) frame_output_series_summable.
have el i : L g i = sum (fun o => L (a o) i).
  apply: (@apply_series O I I H E (fun o => marginal_left (a o))
    (fun o => (marginals_wf_statement (wa o)).1) ml_s _ lwg).
  move => s; have -> : g = (fun st => sum (fun o => a o st)) := funext ga.
  exact: (@series_left O I J H K a (fun o => (wa o).2.1) ap s).
have er j : Rr g j = sum (fun o => Rr (a o) j).
  apply: (@apply_series O J J K F (fun o => marginal_right (a o))
    (fun o => (marginals_wf_statement (wa o)).2) mr_s _ rwg).
  move => s; have -> : g = (fun st => sum (fun o => a o st)) := funext ga.
  exact: (@series_right O I J H K a (fun o => (wa o).2.1) ap s).
have sL i : summable (fun o => L (a o) i) :=
  @point_summable O I H (fun o => L (a o)) (fun o => (lw o).2.1)
    (frame_terms_summable (fun o => (lw o).1) (fun o => (lw o).2.1) ls) i.
have sR j : summable (fun o => Rr (a o) j) :=
  @point_summable O J K (fun o => Rr (a o)) (fun o => (rw o).2.1)
    (frame_terms_summable (fun o => (rw o).1) (fun o => (rw o).2.1) rs) j.
have swl o := (marginals_wf_statement (wr o)).1.
have swr o := (marginals_wf_statement (wr o)).2.
have swlm : summable (fun o => mass (marginal_left (r o))).
  under eq_fun do rewrite (marginals_mass_statement (wr _)).1.
  exact: frame_output_series_summable.
have swrm : summable (fun o => mass (marginal_right (r o))).
  under eq_fun do rewrite (marginals_mass_statement (wr _)).2.
  exact: frame_output_series_summable.
have oo : (frame_output_series : Joint) = fun st => sum (fun o => r o st).
  by apply/funext => st; exact: outputE.
split => //; split => //; split => //.
split; first exact: frame_output_series_wf.
split; first exact: wl.2.2.
split; first exact: wRight.2.2.
split.
- move => i; rewrite oo (series_left rp) el.
  have sr : summable (fun o => marginal_left (r o) i).
    exact: (@point_summable O I H (fun o => marginal_left (r o))
      (fun o => (swl o).2.1)
      (frame_terms_summable (fun o => (swl o).1) (fun o => (swl o).2.1) swlm) i).
  rewrite -subv_ge0.
  change (0 ⊑ sum (Summable.build (sL i)) - sum (Summable.build sr)).
  rewrite -summable_sumB.
  apply: raw_positive_sum; last exact: summablefP.
  move => o; by rewrite psdlfE subv_ge0; exact: (pc o).2.2.2.2.2.2.1 i.
split.
- move => j; rewrite oo (series_right rp) er.
  have sr : summable (fun o => marginal_right (r o) j).
    exact: (@point_summable O J K (fun o => marginal_right (r o))
      (fun o => (swr o).2.1)
      (frame_terms_summable (fun o => (swr o).1) (fun o => (swr o).2.1) swrm) j).
  rewrite -subv_ge0.
  change (0 ⊑ sum (Summable.build (sR j)) - sum (Summable.build sr)).
  rewrite -summable_sumB.
  apply: raw_positive_sum; last exact: summablefP.
  move => o; by rewrite psdlfE subv_ge0; exact: (pc o).2.2.2.2.2.2.2.1 j.
rewrite (mass_of_state_series lw ls el) (mass_of_state_series rw rs er)
  /frame_output_series output_mass -frame_input_series_mass
  -(real_sum_add ls rs) -(real_sum_add sa frame_output_series_summable).
apply: real_series_le.
- exact: (summable_funD ls rs).
- exact: (summable_funD sa frame_output_series_summable).
- exact: (fun o => (pc o).2.2.2.2.2.2.2.2).
Qed.
End SumBudgets.

(* Separable frame rule *)

Section FrameExpectation.
Context {O I : countType} {H : chsType}.
Variables (f : O -> I -> 'End(H)) (s : I -> 'End(H)).
Hypotheses (wf : forall o, state_wf (f o)) (ws : state_wf s)
  (sf : summable (fun o => mass (f o))) (e : forall i, s i = sum (fun o => f o i)).

Lemma shifted_series_expectation (P : assertion.assertion I H) m :
  admissible P -> lower_bound P m ->
  positive_esum (fun o => assertion.expect (shift (- m) P) (f o)) =
  assertion.expect (shift (- m) P) s.
Proof.
move => aP mP.
have nn : nonnegative (shift (- m) P).
  split; first exact: (shift_admissible_statement (- m) aP).1.
  by move => i; exact: block_shift_nonnegative_bound (mP i).
have sp := frame_terms_summable (fun o => (wf o).1) (fun o => (wf o).2.1) sf.
have e1 o := expect_nonnegative_sum nn (wf o).
have e2 i : block_expect (shift (- m) P i) (s i) =
    positive_esum (fun o => block_expect (shift (- m) P i) (f o i)).
  rewrite (e i).
  exact: (@block_expect_positive_sum O H _ _ (conj (nn.1 i) (nn.2 i)) (fun o => (wf o).1 i)
    (@point_summable O I H f (fun o => (wf o).2.1) sp i)).
rewrite (positive_esum_ext e1) (expect_nonnegative_sum nn ws) (positive_esum_ext e2).
apply: positive_esum_exchange => o i.
exact: block_expect_nonnegative (nn.2 i) ((wf o).1 i).
Qed.
End FrameExpectation.

(* PartialLeftLoopStep *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Variables (M : bool -> kernel)
  (b : command) (P Inv A : @assertion).
Hypotheses (cm : complete_instrument M)
  (body : valid_partial_nonnegative A b Skip Inv)
  (meas : forall g, state_wf g ->
  (expect P (lift_left (M false) g) + expect A (lift_left (M true) g) <= expect Inv g)%E).
Definition partialLeftLoopStep_measured g o := lift_left (M o) g.
Definition partialLeftLoopStep_good (g : @joint_state) := state_wf g.
Lemma partialLeftLoopStep_measured_wf g o : partialLeftLoopStep_good g -> state_wf (partialLeftLoopStep_measured g o).
Proof.
move => gg;
  exact: (@lift_left_wf (M o) g gg).
Qed.
Definition partialLeftLoopStep_nextP g (h : @joint_state) : Prop :=
  partial_coupling (raw_mass (partialLeftLoopStep_measured g true))
  (run b (left (partialLeftLoopStep_measured g true)))
  (run Skip (right (partialLeftLoopStep_measured g true))) h /\
  (expect Inv h <= expect A (partialLeftLoopStep_measured g true))%E.
Definition partialLeftLoopStep_next g := xget (fun _ => (0 : 'End(Hj))) [set h | partialLeftLoopStep_nextP g h].
Lemma partialLeftLoopStep_nextP_holds g : partialLeftLoopStep_good g -> partialLeftLoopStep_nextP g (partialLeftLoopStep_next g).
Proof.
move => gg;
  rewrite /partialLeftLoopStep_next;
  apply: xgetPex.
exact: (@partial_subnormalized_budget A Inv b Skip body (partialLeftLoopStep_measured g true) (@partialLeftLoopStep_measured_wf g true gg)).
Qed.
Lemma partialLeftLoopStep_next_good g : partialLeftLoopStep_good g -> partialLeftLoopStep_good (partialLeftLoopStep_next g).
Proof.
move => gg;
  exact: (partialLeftLoopStep_nextP_holds gg).1.2.2.2.1.
Qed.
Definition partialLeftLoopStep_terminated g := partialLeftLoopStep_measured g false.
Lemma partialLeftLoopStep_terminated_wf g : partialLeftLoopStep_good g -> state_wf (partialLeftLoopStep_terminated g).
Proof.
exact: partialLeftLoopStep_measured_wf.
Qed.
Lemma partialLeftLoopStep_next_active g : partialLeftLoopStep_good g ->
  left (partialLeftLoopStep_next g) = run b (left (partialLeftLoopStep_measured g true)).
Proof.
move => gg;
  have pc := (partialLeftLoopStep_nextP_holds gg).1.
have [mb [wd [we [wh [md [me [ml [mr defect]]]]]]]] := pc.
have [wl wr] := marginals_wf_statement wh.
have [ol or] := marginals_mass_statement wh.
have wmid := partialLeftLoopStep_measured_wf true gg.
have [il ir] := marginals_mass_statement wmid.
rewrite (@run_skip _ (marginals_wf_statement wmid).2) ir in defect.
have d_le : raw_mass (run b (left (partialLeftLoopStep_measured g true))) <= raw_mass (partialLeftLoopStep_next g).
  by move: defect;
  rewrite [X in X <= _]addrC lerD2l.
have o_le := state_le_mass wl wd ml;
  rewrite ol in o_le.
apply: (@state_le_mass_eq store Hq _ _ wl wd ml).
rewrite ol;
  apply: le_anti;
  apply/andP;
  exact: conj o_le d_le.
Qed.
Lemma partialLeftLoopStep_next_idle g : partialLeftLoopStep_good g -> state_le (right (partialLeftLoopStep_next g)) (right (partialLeftLoopStep_measured g true)).
Proof.
move => gg;
  have h := (partialLeftLoopStep_nextP_holds gg).1.2.2.2.2.2.2.2.1.
by rewrite (@run_skip _ (marginals_wf_statement (partialLeftLoopStep_measured_wf true gg)).2) in h.
Qed.
Lemma partialLeftLoopStep_idle_partition g : partialLeftLoopStep_good g -> forall s,
  right (partialLeftLoopStep_terminated g) s + right (partialLeftLoopStep_next g) s ⊑ right g s.
Proof.
move => gg s;
  apply: (le_trans (levD (lexx _) (partialLeftLoopStep_next_idle gg s))).
have h := @instrument_left_idle [the finType of (bool : Type)] M cm g gg.
have hs := congr1 (fun f : store -> 'End(Hq) => f s) h.
by move: hs;
  rewrite big_bool/= addrC => -> .
Qed.
Lemma partialLeftLoopStep_exit_next_mass g : partialLeftLoopStep_good g -> raw_mass (partialLeftLoopStep_terminated g) + raw_mass (partialLeftLoopStep_next g) <= raw_mass g.
Proof.
move => gg;
  have wt := partialLeftLoopStep_terminated_wf gg;
  have wn := partialLeftLoopStep_next_good gg;
  have wm := partialLeftLoopStep_measured_wf true gg.
have [tl tr] := marginals_mass_statement wt;
  have [nl nr] := marginals_mass_statement wn.
have [ml mr] := marginals_mass_statement wm;
  have [gl gr] := marginals_mass_statement gg.
have le := state_le_mass (marginals_wf_statement wn).2 (marginals_wf_statement wm).2 (partialLeftLoopStep_next_idle gg).
rewrite nr mr in le.
apply: (le_trans (lerD (lexx _) le)).
have h := @instrument_left_idle [the finType of (bool : Type)] M cm g gg.
have em : (fun s => right (partialLeftLoopStep_terminated g) s + right (partialLeftLoopStep_measured g true) s) = right g.
  apply/funext => s;
  have hs := congr1 (fun f : store -> 'End(Hq) => f s) h.
  by move: hs;
  rewrite big_bool/= addrC.
have mass := @raw_mass_add store Hq
  (right (partialLeftLoopStep_terminated g)) (right (partialLeftLoopStep_measured g true))
  (marginals_wf_statement wt).2.2.1 (marginals_wf_statement wm).2.2.1.
by rewrite em tr mr gr in mass;
  rewrite - mass.
Qed.
Lemma partialLeftLoopStep_iter_good n g : partialLeftLoopStep_good g -> partialLeftLoopStep_good (iter n partialLeftLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: partialLeftLoopStep_next_good (IH gg).
Qed.
Lemma partialLeftLoopStep_next_marginal g : partialLeftLoopStep_good g -> left (partialLeftLoopStep_next g) = run b (apply_kernel (M true) (left g)).
Proof.
move => gg.
exact (eq_trans (partialLeftLoopStep_next_active gg)
  (congr1 (run b) (@lift_left_marginal (M true) g gg))).
Qed.
Lemma partialLeftLoopStep_iter_marginal n g : partialLeftLoopStep_good g -> left (iter n partialLeftLoopStep_next g) = live_state (M true) b n (left g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (partialLeftLoopStep_next_marginal (partialLeftLoopStep_iter_good n gg)) /= IH.
Qed.
Lemma partialLeftLoopStep_terminated_iter_marginal n g : partialLeftLoopStep_good g ->
  left (partialLeftLoopStep_terminated (iter n partialLeftLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (left g)).
Proof.
move => gg;
  rewrite /partialLeftLoopStep_terminated /partialLeftLoopStep_measured (lift_left_marginal (M false) (partialLeftLoopStep_iter_good n gg)).
by rewrite (partialLeftLoopStep_iter_marginal n gg).
Qed.
Lemma partialLeftLoopStep_cost_step g : partialLeftLoopStep_good g -> (expect P (partialLeftLoopStep_terminated g) + expect Inv (partialLeftLoopStep_next g) <= expect Inv g)%E.
Proof.
move => gg;
  have h := (partialLeftLoopStep_nextP_holds gg).2.
change (is_true (expect P (partialLeftLoopStep_measured g false) + expect Inv (partialLeftLoopStep_next g) <= expect Inv g)%E).
exact (le_trans (leeD (lexx _) h) (@meas g gg)).
Qed.
End Model.

(* PartialRightLoopStep *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Variables (M : bool -> kernel)
  (b : command) (P Inv A : @assertion).
Hypotheses (cm : complete_instrument M)
  (body : valid_partial_nonnegative A Skip b Inv)
  (meas : forall g, state_wf g ->
  (expect P (lift_right (M false) g) + expect A (lift_right (M true) g) <= expect Inv g)%E).
Definition partialRightLoopStep_measured g o := lift_right (M o) g.
Definition partialRightLoopStep_good (g : @joint_state) := state_wf g.
Lemma partialRightLoopStep_measured_wf g o : partialRightLoopStep_good g -> state_wf (partialRightLoopStep_measured g o).
Proof.
move => gg;
  exact: (@lift_right_wf (M o) g gg).
Qed.
Definition partialRightLoopStep_nextP g (h : @joint_state) : Prop :=
  partial_coupling (raw_mass (partialRightLoopStep_measured g true))
  (run Skip (left (partialRightLoopStep_measured g true)))
  (run b (right (partialRightLoopStep_measured g true))) h /\
  (expect Inv h <= expect A (partialRightLoopStep_measured g true))%E.
Definition partialRightLoopStep_next g := xget (fun _ => (0 : 'End(Hj))) [set h | partialRightLoopStep_nextP g h].
Lemma partialRightLoopStep_nextP_holds g : partialRightLoopStep_good g -> partialRightLoopStep_nextP g (partialRightLoopStep_next g).
Proof.
move => gg;
  rewrite /partialRightLoopStep_next;
  apply: xgetPex.
exact: (@partial_subnormalized_budget A Inv Skip b body (partialRightLoopStep_measured g true) (@partialRightLoopStep_measured_wf g true gg)).
Qed.
Lemma partialRightLoopStep_next_good g : partialRightLoopStep_good g -> partialRightLoopStep_good (partialRightLoopStep_next g).
Proof.
move => gg;
  exact: (partialRightLoopStep_nextP_holds gg).1.2.2.2.1.
Qed.
Definition partialRightLoopStep_terminated g := partialRightLoopStep_measured g false.
Lemma partialRightLoopStep_terminated_wf g : partialRightLoopStep_good g -> state_wf (partialRightLoopStep_terminated g).
Proof.
exact: partialRightLoopStep_measured_wf.
Qed.
Lemma partialRightLoopStep_next_active g : partialRightLoopStep_good g ->
  right (partialRightLoopStep_next g) = run b (right (partialRightLoopStep_measured g true)).
Proof.
move => gg;
  have pc := (partialRightLoopStep_nextP_holds gg).1.
have [mb [wd [we [wh [md [me [ml [mr defect]]]]]]]] := pc.
have [wl wr] := marginals_wf_statement wh.
have [ol or] := marginals_mass_statement wh.
have wmid := partialRightLoopStep_measured_wf true gg.
have [il ir] := marginals_mass_statement wmid.
rewrite (@run_skip _ (marginals_wf_statement wmid).1) il in defect.
have d_le : raw_mass (run b (right (partialRightLoopStep_measured g true))) <= raw_mass (partialRightLoopStep_next g).
  by move: defect;
  rewrite lerD2l.
have o_le := state_le_mass wr we mr;
  rewrite or in o_le.
apply: (@state_le_mass_eq store Hq _ _ wr we mr).
rewrite or;
  apply: le_anti;
  apply/andP;
  exact: conj o_le d_le.
Qed.
Lemma partialRightLoopStep_next_idle g : partialRightLoopStep_good g -> state_le (left (partialRightLoopStep_next g)) (left (partialRightLoopStep_measured g true)).
Proof.
move => gg;
  have h := (partialRightLoopStep_nextP_holds gg).1.2.2.2.2.2.2.1.
by rewrite (@run_skip _ (marginals_wf_statement (partialRightLoopStep_measured_wf true gg)).1) in h.
Qed.
Lemma partialRightLoopStep_idle_partition g : partialRightLoopStep_good g -> forall s,
  left (partialRightLoopStep_terminated g) s + left (partialRightLoopStep_next g) s ⊑ left g s.
Proof.
move => gg s;
  apply: (le_trans (levD (lexx _) (partialRightLoopStep_next_idle gg s))).
have h := @instrument_right_idle [the finType of (bool : Type)] M cm g gg.
have hs := congr1 (fun f : store -> 'End(Hq) => f s) h.
by move: hs;
  rewrite big_bool/= addrC => -> .
Qed.
Lemma partialRightLoopStep_exit_next_mass g : partialRightLoopStep_good g -> raw_mass (partialRightLoopStep_terminated g) + raw_mass (partialRightLoopStep_next g) <= raw_mass g.
Proof.
move => gg;
  have wt := partialRightLoopStep_terminated_wf gg;
  have wn := partialRightLoopStep_next_good gg;
  have wm := partialRightLoopStep_measured_wf true gg.
have [tl tr] := marginals_mass_statement wt;
  have [nl nr] := marginals_mass_statement wn.
have [ml mr] := marginals_mass_statement wm;
  have [gl gr] := marginals_mass_statement gg.
have le := state_le_mass (marginals_wf_statement wn).1 (marginals_wf_statement wm).1 (partialRightLoopStep_next_idle gg).
rewrite nl ml in le.
apply: (le_trans (lerD (lexx _) le)).
have h := @instrument_right_idle [the finType of (bool : Type)] M cm g gg.
have em : (fun s => left (partialRightLoopStep_terminated g) s + left (partialRightLoopStep_measured g true) s) = left g.
  apply/funext => s;
  have hs := congr1 (fun f : store -> 'End(Hq) => f s) h.
  by move: hs;
  rewrite big_bool/= addrC.
have mass := @raw_mass_add store Hq
  (left (partialRightLoopStep_terminated g)) (left (partialRightLoopStep_measured g true))
  (marginals_wf_statement wt).1.2.1 (marginals_wf_statement wm).1.2.1.
by rewrite em tl ml gl in mass;
  rewrite - mass.
Qed.
Lemma partialRightLoopStep_iter_good n g : partialRightLoopStep_good g -> partialRightLoopStep_good (iter n partialRightLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: partialRightLoopStep_next_good (IH gg).
Qed.
Lemma partialRightLoopStep_next_marginal g : partialRightLoopStep_good g -> right (partialRightLoopStep_next g) = run b (apply_kernel (M true) (right g)).
Proof.
move => gg.
exact (eq_trans (partialRightLoopStep_next_active gg)
  (congr1 (run b) (@lift_right_marginal (M true) g gg))).
Qed.
Lemma partialRightLoopStep_iter_marginal n g : partialRightLoopStep_good g -> right (iter n partialRightLoopStep_next g) = live_state (M true) b n (right g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (partialRightLoopStep_next_marginal (partialRightLoopStep_iter_good n gg)) /= IH.
Qed.
Lemma partialRightLoopStep_terminated_iter_marginal n g : partialRightLoopStep_good g ->
  right (partialRightLoopStep_terminated (iter n partialRightLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (right g)).
Proof.
move => gg;
  rewrite /partialRightLoopStep_terminated /partialRightLoopStep_measured (lift_right_marginal (M false) (partialRightLoopStep_iter_good n gg)).
by rewrite (partialRightLoopStep_iter_marginal n gg).
Qed.
Lemma partialRightLoopStep_cost_step g : partialRightLoopStep_good g -> (expect P (partialRightLoopStep_terminated g) + expect Inv (partialRightLoopStep_next g) <= expect Inv g)%E.
Proof.
move => gg;
  have h := (partialRightLoopStep_nextP_holds gg).2.
change (is_true (expect P (partialRightLoopStep_measured g false) + expect Inv (partialRightLoopStep_next g) <= expect Inv g)%E).
exact (le_trans (leeD (lexx _) h) (@meas g gg)).
Qed.
End Model.

(* PartialOneSidedLoops *)

(* ProjectiveLoopRules *)

(* ProjectiveOneSidedLoops *)

(* RewardCoupledLoopRule *)

(* RewardOneSidedLoops *)

(* RightLoopConstruction *)

Section Model.
Let store := (Countable.clone cmem _).
Let Hj := Hjoint.
Variables (b : bexpr) (c : command).
Variable Inv : @assertion.
Let active := fun st : store * store => esem b st.2.
Let exit := fun st : store * store => ~~active st.
Hypothesis ni : nonnegative Inv.
Hypothesis body : valid (guard active Inv) Skip c Inv.
Let good := @exitCutConstruction_loop_good Inv.
Let step := @exitCutConstruction_loop_step Skip c active Inv.
Let cut := @exitCutConstruction_loop_cut Skip c active Inv.
Lemma right_cut_marginals n g : good g ->
  right (cut n g) = run (unroll b c n) (right g) /\
  state_le (left (cut n g)) (left g).
Proof.
elim: n g => [g gg|n IH g gg].
- split.
  + have [zr zl] := @marginals_zero store store Hq Hq.
    by rewrite /cut /exitCutConstruction_loop_cut /right zl run_abort.
  + move => s;
      change (marginal_left (fun _ : store * store => (0 : 'End(Hj))) s ⊑ left g s).
    have [zr zl] := @marginals_zero store store Hq Hq.
    rewrite zr - psdlfE;
      exact: (marginals_wf_statement gg.1).1.1.
- have sg := @exitCutConstruction_loop_step_good Skip c active Inv ni body g gg.
  have [il ir] := IH _ sg.
  have wg := @exitCutConstruction_loop_cut_wf Skip c active Inv ni body n (step g) sg.
  have we := @restrict_wf _ Hj exit g gg.1.
  have wa := @restrict_wf _ Hj active g gg.1.
  have [mr ml] := @marginals_add store store Hq Hq
    (coupling.mask exit g) (cut n (step g)) we.2.1 wg.2.1.
  have sp := @exitCutConstruction_loop_stepP Skip c active Inv ni body g gg.
  have [wr wl] := @marginals_wf_statement _ _ Hq Hq g gg.1.
  split.
  + change (marginal_right (fun st => coupling.mask exit g st + cut n (step g) st) = run (unroll b c n.+1) (right g)).
    have el := sp.1.2.2.2.2.
    rewrite /right in il el.
    rewrite ml il el.
    rewrite (@run_unrollS b c n _ wl).
    rewrite /exit /active.
    have lr1 := @right_restrict (esem b) g.
    have lr0 := @right_restrict (fun s => ~~esem b s) g.
    rewrite /right in lr1 lr0.
    by rewrite lr1 lr0.
  + move => s.
    change (marginal_left (fun st => coupling.mask exit g st + cut n (step g) st) s ⊑ left g s).
    rewrite mr.
    apply: (le_trans (levD (lexx _) (ir s))).
    rewrite /left sp.1.2.2.2.1 (@run_skip _ (marginals_wf_statement wa).1).
    have he := @marginals_add store store Hq Hq
      (coupling.mask active g) (coupling.mask exit g) wa.2.1 we.2.1.
    have er := he.1.
    rewrite (restrict_complement active g) in er.
    have ers := congr1 (fun f : store -> 'End(Hq) => f s) er.
    change (marginal_left g s = marginal_left (coupling.mask active g) s + marginal_left (coupling.mask exit g) s) in ers.
    by rewrite addrC - ers.
Qed.
Lemma right_limit_marginals g (gg : good g) :
  right (@exitCutConstruction_loop_limit Skip c active Inv ni body g gg) =
  run (While b c) (right g) /\
  state_le (left (@exitCutConstruction_loop_limit Skip c active Inv ni body g gg)) (left g).
Proof.
have [wr wl] := @marginals_wf_statement _ _ Hq Hq g gg.1.
have cc := @exitCutConstruction_loop_limit_cvg Skip c active Inv ni body g gg.
pose out := @exitCutConstruction_loop_limit Skip c active Inv ni body g gg.
split.
- have cl : (right_summable (state_of_wf (@exitCutConstruction_loop_cut_wf Skip c active Inv ni body n g gg))) @[n --> \oo] -->
  right_summable out.
  apply: continuous_cvg _ cc;
    exact: right_summable_continuous.
  have en n : right_summable (state_of_wf (@exitCutConstruction_loop_cut_wf Skip c active Inv ni body n g gg)) =
    (apply (@denote (unroll b c n)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    apply/summableP => st;
    rewrite right_summableE.
    change (right (cut n g) st = run (unroll b c n) (right g) st).
    by rewrite (@right_cut_marginals n g gg).1.
  move: cl;
    under eq_cvg do rewrite en;
    move => cl.
  have e : right_summable out =
    (apply (@denote (While b c)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    exact: cvg_unique cl (@model_unroll_apply_cvg b c (state_of_wf wl)).
  apply/funext => st;
    have h := congr1 (fun f : {summable store -> 'End(Hq)} => f st) e.
  by rewrite right_summableE in h.
- move => s.
  have cr : (left_summable (state_of_wf (@exitCutConstruction_loop_cut_wf Skip c active Inv ni body n g gg)) s) @[n --> \oo] -->
    left_summable out s.
    apply: summableE_cvg.
    apply: continuous_cvg _ cc;
    exact: left_summable_continuous.
  apply: (closed_cvg _ (@closed_lef Hq (left g s)) _ _ cr).
  apply: nearW => n;
    rewrite left_summableE.
  exact: (@right_cut_marginals n g gg).2.
Qed.
Lemma right_limit_exact g (gg : good g) : @ast (While b c) ->
  exact_witness Skip (While b c) g
  (@exitCutConstruction_loop_limit Skip c active Inv ni body g gg).
Proof.
move => aw.
have wo := @exitCutConstruction_loop_limit_wf Skip c active Inv ni body g gg.
have [wr wl] := @marginals_wf_statement _ _ Hq Hq g gg.1.
have [le re] := @right_limit_marginals g gg.
have [wro wlo] := @marginals_wf_statement _ _ Hq Hq _ wo.
have [mro mlo] := @marginals_mass_statement _ _ Hq Hq _ wo.
have [mrg mlg] := @marginals_mass_statement _ _ Hq Hq g gg.1.
rewrite /left /right in le re.
have em : raw_mass (left (@exitCutConstruction_loop_limit Skip c active Inv ni body g gg)) = raw_mass (left g).
  rewrite mro - mlo le (@aw _ wl) mlg - mrg;
  reflexivity.
have er := state_le_mass_eq wro wr re em.
split;
  first exact: run_preserves_state_statement wr.
split;
  first exact: run_preserves_state_statement wl.
split;
  first exact: wo.
split;
  first by rewrite (@run_skip _ wr) er.
exact: le.
Qed.
End Model.

(* TotalWhileOneSided *)

(* TotalWhileSync *)

Section SignedExitCost.
Context {I : countType} {H : chsType}.
Variables (good : (I -> 'End(H)) -> Prop) (exit step : (I -> 'End(H)) -> I -> 'End(H)).
Hypotheses (good_wf : forall g, good g -> state_wf g)
  (step_good : forall g, good g -> good (step g))
  (exit_wf : forall g, good g -> state_wf (exit g))
  (mass_split : forall g, good g -> mass (exit g) + mass (step g) <= mass g).
Variables (P Q : assertion.assertion I H).
Hypothesis aq : admissible Q.
Hypothesis cost_step : forall g, good g ->
  (assertion.expect Q (exit g) + assertion.expect P (step g) <= assertion.expect P g)%E.

Lemma signed_cut_cost n g : good g ->
  (assertion.expect Q (positiveExitLimits_cut exit step n g) +
   assertion.expect P (iter n step g) <= assertion.expect P g)%E.
Proof.
elim: n g => [g gg | n ih g gg].
- by rewrite /= expect_zero_state add0e.
- have we := exit_wf gg.
  have step_ok := step_good gg.
  have wc := @positiveExitLimits_cut_wf I H good exit step good_wf step_good exit_wf mass_split n (step g) step_ok.
  rewrite iterSr /positiveExitLimits_cut -/positiveExitLimits_cut.
  rewrite (expect_add_state aq we.1 wc.1 we.2.1 wc.2.1) -addeA.
  exact: le_trans (leeD (lexx _) (ih _ step_ok)) (cost_step gg).
Qed.

Lemma signed_cut_cost_late n (g : I -> 'End(H)) (eps : R) : good g ->
  ((-eps)%:E <= assertion.expect P (iter n step g))%E ->
  (assertion.expect Q (positiveExitLimits_cut exit step n g) <= assertion.expect P g + eps%:E)%E.
Proof.
move => gg tail.
have bound := signed_cut_cost n gg.
have combine := le_trans (leeD (lexx _) tail) bound.
by move: (leeD combine (lexx eps%:E)); rewrite -addeA -EFinD addNr adde0.
Qed.
End SignedExitCost.

Section IntegrableKernel.
Context {I J : countType} {H : chsType}.
Variable K : semType I J H H.
Variable A : J -> 'End(H).

Definition matrix_wp i := sum (fun j => (K i j)^*o (A j)).
Definition integrable_wp := forall i, summable (fun j => (K i j)^*o (A j)).

Lemma positive_matrix_wp : (forall j, A j \is psdlf) -> integrable_wp ->
  forall i, matrix_wp i \is psdlf.
Proof.
move => pa sm i; rewrite psdlfE.
apply: raw_positive_sum; last exact: sm.
move => j.
have cp : (K i j)^*o \is cpmap.
  rewrite dualso_cpE -geso0_cpE.
  exact: (@vdistr_ge0 _ _ _ (K i) j).
have hp := @cp_psdP H H (CPMap_Build cp) (A j) (pa j).
by move: hp; rewrite -(CPMap_BuildE cp).
Qed.

Lemma positive_matrix_wp_pair d : nonnegative (assertion.embed A) -> integrable_wp ->
  state_wf d ->
  assertion.expect (assertion.embed matrix_wp) d = assertion.expect (assertion.embed A) (run_kernel (fun i j => K i j) d).
Proof.
move => na sm wd.
have pa := (proj1 (embed_nonnegative A)) na.
have nw := (proj2 (embed_nonnegative matrix_wp)) (positive_matrix_wp pa sm).
pose x := state_of_wf wd.
pose out := apply K x.
have wo : state_wf out := vdistr_state_wf out.
change (assertion.expect (assertion.embed matrix_wp) d = assertion.expect (assertion.embed A) out).
rewrite (expect_nonnegative_sum nw wd) (expect_nonnegative_sum na wo).
have left i : block_expect (block_embed (matrix_wp i)) (d i) =
    positive_esum (fun j => block_expect (block_embed (A j)) (K i j (d i))).
  pose f j := (K i j)^*o (A j).
  have pf j : f j \is psdlf.
    have cp : (K i j)^*o \is cpmap.
      rewrite /f dualso_cpE -geso0_cpE.
      exact: (@vdistr_ge0 _ _ _ (K i) j).
    have hp := @cp_psdP H H (CPMap_Build cp) (A j) (pa j).
    by move: hp; rewrite -(CPMap_BuildE cp).
  have nd : block_nonnegative (block_embed (d i)).
    have nn := (proj2 (embed_nonnegative d)) wd.1.
    exact: conj (nn.1 i) (nn.2 i).
  transitivity (block_expect (block_embed (d i)) (sum f)).
    by rewrite !block_embed_expect /matrix_wp lftraceC.
  rewrite (block_expect_positive_sum nd pf (sm i)).
  apply: positive_esum_ext => j.
  by rewrite !block_embed_expect /f lftraceC dualso_trlfEV.
have right j : block_expect (block_embed (A j)) (out j) =
    positive_esum (fun i => block_expect (block_embed (A j)) (K i j (d i))).
  rewrite /out applyE.
  apply: block_expect_positive_sum; first exact: conj (na.1 j) (na.2 j).
  - by move => i; rewrite psdlfE; exact: (@branch_positive _ _ H K x i j).
  - exact: (@columns_summable _ _ H K x j).
under [LHS]positive_esum_ext do rewrite left.
under [RHS]positive_esum_ext do rewrite right.
apply: positive_esum_exchange => i j.
apply: block_expect_nonnegative (na.2 j) _.
by rewrite psdlfE; exact: (@branch_positive _ _ H K x i j).
Qed.
End IntegrableKernel.

Section SignedIntegrableKernel.
Context {I J : countType} {H : chsType}.
Variables (K : semType I J H H) (A : J -> 'End(H)).

Lemma signed_matrix_wp_pair :
  admissible (assertion.embed A) -> integrable_wp K A ->
  admissible (assertion.embed (matrix_wp K A)) /\ forall d, state_wf d ->
  assertion.expect (assertion.embed (matrix_wp K A)) d =
  assertion.expect (assertion.embed A) (run_kernel (fun i j => K i j) d).
Proof.
move => aa sa.
pose m := chosen_lower_bound (assertion.embed A).
pose A0 := fun j => A j + (-m)%:C *: (\1 : 'End(H)).
pose Cst := fun _ : J => m%:C *: (\1 : 'End(H)).
have a0 : nonnegative (assertion.embed A0).
  split; first exact: (shift_admissible_statement (-m) aa).1.
  by move => j; exact: block_shift_nonnegative_bound (chosen_lower_boundP aa j).
have bc : bounded (assertion.embed Cst) := constant_observable_bounded J H m.
have [M [mp Cbounds]] := bounded_positive_bound bc.
have sc : integrable_wp K Cst := @bounded_wp_row_summable I J H K Cst M mp Cbounds.
have f i : (fun j => (K i j)^*o (A0 j)) =
    (fun j => (K i j)^*o (A j) - (K i j)^*o (Cst j)).
  apply/funext => j.
  by rewrite /A0 /Cst rmorphN scaleNr linearB.
have s0 : integrable_wp K A0.
  move => i; rewrite f.
  exact: summable_funD (sa i) (summable_funN (sc i)).
have w0 : nonnegative (assertion.embed (matrix_wp K A0)).
  apply/(proj2 (embed_nonnegative _)).
  exact: positive_matrix_wp ((proj1 (embed_nonnegative _)) a0) s0.
have wc : bounded (assertion.embed (matrix_wp K Cst)).
  split.
  - move => i; split; last by [].
    exact: (@bounded_wp_hermitian I J H K Cst M mp Cbounds i).
  exists (2*M); split; first by rewrite mulr_ge0 ?ler0n ?ltW.
  exact: (@bounded_wp_limits I J H K Cst M mp Cbounds).
have wpE : assertion.embed (matrix_wp K A) = add (assertion.embed (matrix_wp K A0)) (assertion.embed (matrix_wp K Cst)).
  apply/funext => i.
  rewrite /assertion.embed /add /block_add /block_embed /=.
  rewrite caphE caphh hspace_of_proj.unlock /=.
  congr (_, _).
  rewrite /matrix_wp (f i).
  change (sum (Summable.build (sa i)) =
    sum (Summable.build (sa i) - Summable.build (sc i)) + sum (Summable.build (sc i))).
  by rewrite summable_sumB subrK.
have ac := admissible_bounded_statement wc.
have a0' := admissible_nonnegative_statement w0.
split; first by rewrite wpE; exact: add_admissible_statement a0' ac.
move => d wd.
pose out := apply K (state_of_wf wd).
have wo : state_wf out := vdistr_state_wf out.
have ip := @bounded_kernel_pairing I J H K Cst (state_of_wf wd) M mp
  (fun j => (bc.1 j).1) Cbounds.
have hC : assertion.expect (assertion.embed (matrix_wp K Cst)) d = assertion.expect (assertion.embed Cst) out.
  by rewrite (bounded_expect_statement wc wd) (bounded_expect_statement bc wo) /matrix_wp ip.
rewrite wpE (expect_add_statement a0' ac wd) (positive_matrix_wp_pair a0 s0 wd) hC.
change (assertion.expect (assertion.embed A0) out + assertion.expect (assertion.embed Cst) out = assertion.expect (assertion.embed A) out)%E.
rewrite - (expect_add_statement (admissible_nonnegative_statement a0) (admissible_bounded_statement bc) wo).
congr (assertion.expect _ out).
apply/funext => j.
by rewrite /add /assertion.embed /block_add /block_embed /A0 /Cst /= caphE caphh hspace_of_proj.unlock /= rmorphN scaleNr subrK.
Qed.
End SignedIntegrableKernel.

Lemma ast_partial_shift_statement :
  forall P Q c1 c2 r,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid_partial P c1 c2 Q <->
    valid_partial (shift r P) c1 c2 (shift r Q)).
Proof.
move => P Q c d r ap aq ac ad; split => vp.
- exact: (valid_shift_forward r (conj ac (conj ad vp))).2.2.
- have back := valid_shift_forward (-r) (conj ac (conj ad vp)).
  by rewrite !shift_cancel in back; exact: back.2.2.
Qed.

Lemma duality_rule_from_transport :
  (forall (Q : assertion) (d e : unary_state),
  admissible Q -> normalized d -> normalized e ->
  transport Q d e = ereal_sup [set v | exists A B, transport_feasible Q A B /\
    v = (assertion.expect (assertion.embed A) d + assertion.expect (assertion.embed B) e)%E]) ->
  (forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, (fun Q A B => unary_bounded A /\ unary_bounded B /\ le (split A B) Q) Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q).
Proof.
move => duality P c1 c2 Q ap aq ac1 ac2 alltests.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: ap.
split;
  first exact: aq.
move => g ng;
  have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
have nlc := run_normalized ac1 nl.
have nrc := run_normalized ac2 nr.
have [out [ew cost]] := @transport_attained_statement _ _ Hq Hq Q
  (run c1 (left g)) (run c2 (right g))
  aq nlc.1 nrc.1 (eq_trans nlc.2 (esym nrc.2)).
exists out;
  split;
  first exact: exact_is_partial ew.
rewrite /expect cost (duality Q _ _ aq nlc nrc).
apply: ge_ereal_sup => v [A [B [feas -> ]]].
have [ba [bb order]] := feas.
have [_ [_ [_ [_ vp]]]] := alltests A B feas.
have [_ [_ vv]] := proj2 (ast_exact_primary_statement ap (admissible_bounded_statement (bounded_split ba bb)) ac1 ac2) (conj ap (conj (admissible_bounded_statement (bounded_split ba bb)) vp)).
have [mid [em cm]] := vv g ng.
have h := @split_pairing_statement A B mid ba bb em.2.2.1.
rewrite /left /right em.2.2.2.1 em.2.2.2.2 in h.
by rewrite - h.
Qed.

Lemma guarded_singleton_characterization_statement :
  forall b P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid (guard b P) c1 c2 Q <-> guarded_singleton_valid b P c1 c2 Q).
Proof.
exact: (@guarded_singleton_characterization_from_duality
  (@duality_rule_from_transport (@cq_transport_duality_statement))).
Qed.

Lemma guarded_marginal_singleton_characterization_statement :
  forall b P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  (valid (guard b P) c1 c2 Q <-> guarded_marginal_singleton_valid b P c1 c2 Q).
Proof.
exact: (@guarded_marginal_singleton_characterization_from_duality
  (@duality_rule_from_transport (@cq_transport_duality_statement))).
Qed.
