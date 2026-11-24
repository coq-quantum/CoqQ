From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences esum derive convex.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology
  svd mxnorm hermitian inhabited prodvect tensor tensor2 purification lfpred superop quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate language assertion semantics coupling
  relational_judgment.

Import hermitian tensor2 superop lfpred numFieldNormedType.Exports cqstate language assertion
  semantics coupling relational_judgment DefaultQMem.Exports Order.TTheory Order.LTheory
  GRing.Theory Num.Def Num.Theory Summable.Exports VDistr.Exports ExtNumTopology
  quantum.HermitianTopology complex.

(**md**************************************************************************)
(* # Exact-cost relational logic for classical-quantum assertions             *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*                  unary_test == a store-indexed operator family; bounded    *)
(*                                tests additionally require Hermiticity.     *)
(*        feasible_split Q A B == bounded split tests lying below Q.          *)
(*                     derives == AST weakest-precondition, consequence and   *)
(*                                infinitary split-duality derivations.       *)
(*           positive_backward == the countable Kraus pullback of a           *)
(*                                nonnegative assertion.                      *)
(*           extended_backward == the lower-bound shift for admissible        *)
(*                                assertions.                                 *)
(*        product_precondition == backward comparison on rank-one input       *)
(*                                blocks.                                     *)
(*              family_derives == derivations indexed by external logical     *)
(*                                values.                                     *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* core_sound_complete_statement                                              *)
(*                             == derivability is equivalent to valid,        *)
(*                                including its AST and admissibility         *)
(*                                requirements.                               *)
(*   positive_backward_pairing == the backward assertion pairs with product   *)
(*                                execution.                                  *)
(* sample_coupling_normalized_statement                                       *)
(*                             == the stated sampling marginals and support   *)
(*                                imply mass one.                             *)
(* sample_support_overapprox_statement                                        *)
(*                             == coupled sampling preserves the supplied     *)
(*                                support overapproximation.                  *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.
Local Notation store := (Countable.clone cmem _).
Local Notation eval := esem.
Local Notation S := (Countable.clone cmem _).
Notation swap_lfun :=
  (@swapf Hq Hq (@default_tchsType Hq Hq) (@default_tchsType Hq Hq)).
Local Notation sampling_pushforward_law :=
  (fun (t u : cType)
    (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u))
    (O1 O2 : countType) (vl : O1 -> eval_ctype t) (vr : O2 -> eval_ctype u)
    (kappa : (Countable.clone cmem _) -> (Countable.clone cmem _) -> (O1 * O2)%type -> C) =>
    forall s r, (forall o, 0 <= kappa s r o) /\ summable (kappa s r) /\
      (forall v, sum (fun o : O1 * O2 =>
        if pselect (vl o.1 = v) then kappa s r o else 0) = esem p s v) /\
      (forall w, sum (fun o : O1 * O2 =>
        if pselect (vr o.2 = w) then kappa s r o else 0) = esem q r w)).

Definition unary_test := store -> 'End(Hq).
Definition relational_test := (store * store)%type -> 'End(Hjoint).
Definition unary_test_bounded (B : unary_test) : Prop := bounded (assertion.embed B).
Definition relational_test_bounded (B : relational_test) : Prop := bounded (assertion.embed B).
Definition feasible_split (Q : assertion) (B1 B2 : unary_test) : Prop :=
  unary_test_bounded B1 /\ unary_test_bounded B2 /\ le (split B1 B2) Q.

(* LICS 2026 Figure 2 / Theorems 16,85, specialized to finite quantum memory.
   Admissibility is explicit because assertion is a raw function type.
   DDuality is infinitary: it takes all bounded feasible split tests. *)
Inductive derives : assertion -> command -> command -> assertion -> Prop :=
  | DWP c1 c2 B1 B2 :
      ast c1 -> ast c2 -> unary_test_bounded B1 -> unary_test_bounded B2 ->
      derives (split (wp c1 B1) (wp c2 B2)) c1 c2 (split B1 B2)
  | DConsequence P P' Q Q' c1 c2 :
      admissible P' -> admissible Q' ->
      le P P' -> le Q' Q -> derives P c1 c2 Q ->
      derives P' c1 c2 Q'
  | DDuality P Q c1 c2 :
      ast c1 -> ast c2 -> admissible P -> admissible Q ->
      (forall B1 B2, feasible_split Q B1 B2 -> derives P c1 c2 (split B1 B2)) ->
      derives P c1 c2 Q.

(* Logical variables live outside runtime stores. A family judgment is
   universal in its logical parameter; runtime assignment cannot change it. *)
Definition family_valid {Z : Type} (P Q : Z -> assertion) c1 c2 : Prop :=
  forall z, valid (P z) c1 c2 (Q z).
Definition family_derives {Z : Type} (P Q : Z -> assertion) c1 c2 : Prop :=
  forall z, derives (P z) c1 c2 (Q z).

(* Structural rules. Only cost-oriented consequence directions are used. *)

Definition swap_assertion (P : assertion) : assertion :=
  fun st => block_pullback swap_lfun (P (st.2,st.1)).

(* Unary lifting uses the actual inherited command transformer. *)

(* Bounded product-execution backward rule. This is a sound sufficient
   precondition, not the optimal relational weakest precondition. It gives
   the ordinary one-sided rules when the other program is Skip. *)
Definition backward (c1 c2 : command) (B : relational_test) : assertion :=
  assertion.embed (joint_wp c1 c2 B).

(* A concrete extended product-execution transformer, not an abstract oracle.
   Every finite kernel block has the inherited canonical Kraus decomposition.
   Shift to nonnegative costs before the arbitrary-index positive sum; AST
   permits shifting back by mI rather than m times a termination effect. *)
Definition kraus_index := 'I_(dim Hq * dim Hq).
Definition kernel_kraus (c : command) (s t : store) (k : kraus_index) : 'End(Hq) :=
  krausop (denote c s t) k.
Definition positive_backward (c1 c2 : command) (Q : assertion) : assertion :=
  fun st => sum_block
    (fun uk : ((store * store) * (kraus_index * kraus_index))%type =>
      block_pullback
        (tensor_op (kernel_kraus c1 st.1 uk.1.1 uk.2.1)
                              (kernel_kraus c2 st.2 uk.1.2 uk.2.2)) (Q uk.1)).
Definition extended_backward (c1 c2 : command) (Q : assertion) : assertion :=
  let m := chosen_lower_bound Q in
  shift m (positive_backward c1 c2 (shift (-m) Q)).

(* Full extended-cost version. The precondition is characterized on every
   singleton rank-one input by the concrete joint execution. Representation
   is a separate existence target; the relation does not assume validity. *)
Definition product_precondition (P : assertion) c1 c2 (Q : assertion) : Prop :=
  forall st (v : Hjoint),
    assertion.expect P (point_state st (outp v v)) =
    assertion.expect Q (joint_run c1 c2 (point_state st (outp v v))).

(* Named primitive instances expose the selected CQ syntax. All outcomes,
   expressions and quantum actions are the inherited state-dependent ones. *)

(* Extended instances: Q may have infinite penalty domains and need no
   uniform upper bound. These are the assertion domain of the main logic. *)

(* Deterministic store substitution, including infinite costs. *)
Definition assign_update_left {t} (x : cvar t) e (st : store * store) :=
  ((st.1.[x <- eval e st.1])%M, st.2).
Definition assign_update_right {t} (x : cvar t) e (st : store * store) :=
  (st.1, (st.2.[x <- eval e st.2])%M).
Arguments assign_update_left {t} x e st.
Arguments assign_update_right {t} x e st.

(* Classical branching rules permit different control flow via four branches. *)
Definition branch_guard b1 b2 (i j : bool) (st : store * store) :=
  (eval b1 st.1 == i) && (eval b2 st.2 == j).
Definition choose_branch (b : bool) (ct cf : command) := if b then ct else cf.

Definition guards_agree (b1 b2 : bexpr) (st : store * store) :=
  eval b1 st.1 == eval b2 st.2.
Definition guards_active (b1 b2 : bexpr) (st : store * store) :=
  eval b1 st.1 && eval b2 st.2.
Definition guards_exit (b1 b2 : bexpr) (st : store * store) :=
  ~~ eval b1 st.1 && ~~ eval b2 st.2.

(* Coupled random assignment over explicitly countable outcome indices.
   cType is unrestricted, while each declared variable inherits its carrier's
   countability from the fixed classical context. The additional outcome embeddings and support
   clauses retain the paper-facing indexing of the actual distributions. *)

Section SamplingAssertions.

Variables (t u : cType) (x : cvar t) (y : cvar u).
Variables (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)).
Variables (O1 O2 : countType).
Variables (value_left : O1 -> eval_ctype t) (value_right : O2 -> eval_ctype u).
Definition sample_coupling := store -> store -> (O1 * O2)%type -> C.
Definition sample_coupling_wf (kappa : sample_coupling) : Prop :=
  injective value_left /\ injective value_right /\ forall s r,
    (forall vw, 0 <= kappa s r vw) /\
    summable (kappa s r) /\
    (forall v, esem p s v != 0 ->
      exists i, value_left i = v) /\
    (forall w, esem q r w != 0 ->
      exists j, value_right j = w) /\
    (forall i, sum (fun j => kappa s r (i,j)) =
      esem p s (value_left i)) /\
    (forall j, sum (fun i => kappa s r (i,j)) =
      esem q r (value_right j)).
Definition sample_update (vw : O1 * O2) (st : store * store) :=
  ((st.1.[x <- value_left vw.1])%M,
   (st.2.[y <- value_right vw.2])%M).

Definition sample_pre (kappa : sample_coupling) (Q : assertion) : assertion :=
  fun st => weighted_block_mean (chosen_lower_bound Q) (kappa st.1 st.2)
    (fun vw => Q (sample_update vw st)).

Definition sample_support_pre (kappa : sample_coupling)
    (g : store * store -> bool) (st : store * store) : bool :=
  if pselect (forall vw, kappa st.1 st.2 vw != 0 -> g (sample_update vw st))
  then true else false.

End SamplingAssertions.

Lemma positive_backward_unconditionally_nonnegative c1 c2 Q :
  nonnegative (@positive_backward c1 c2 Q).
Proof.
split => st;
  [exact: (sum_block_nonnegative _).1|
  exact: (sum_block_nonnegative _).2].
Qed.

Lemma positive_backward_point_trace c1 c2 (Q : @assertion)
  (st : store * store) (rho : 'End(Hjoint)) :
  nonnegative Q -> rho \is psdlf ->
  block_expect (@positive_backward c1 c2 Q st) rho =
  positive_esum (fun uv => block_expect (Q uv)
  (tensor_map (denote c1 st.1 uv.1)
  (denote c2 st.2 uv.2) rho)).
Proof.
move => nq pr.
pose f (uk : ((store * store) * (kraus_index * kraus_index))%type) :=
  tensor_op (kernel_kraus c1 st.1 uk.1.1 uk.2.1)
  (kernel_kraus c2 st.2 uk.1.2 uk.2.2).
pose P (uk : ((store * store) * (kraus_index * kraus_index))%type) := Q uk.1.
have np : nonnegative P by split => uk;
  [exact: nq.1|exact: nq.2].
have nf := pullback_nonnegative_statement f np.
rewrite /positive_backward.
rewrite (@sum_block_trace_statement _ Hjoint _ rho (fun uk => conj (nf.1 uk) (nf.2 uk)) pr).
have nn uv ij :
  (0 <= block_expect (block_pullback (f (uv, ij)) (Q uv)) rho)%E.
  exact: block_expect_nonnegative (nf.2 (uv, ij)) pr.
rewrite (assertion.positive_esum_pair nn).
apply: positive_esum_ext => uv;
  symmetry.
have ec : denote c1 st.1 uv.1 \is cpmap.
  rewrite /denote;
  exact: is_cpmap.
have fc : denote c2 st.2 uv.2 \is cpmap.
  rewrite /denote;
  exact: is_cpmap.
exact: (@block_expect_tensor_kraus Hq Hq (Q uv) (CPMap_Build ec) (CPMap_Build fc) rho (conj (nq.1 uv) (nq.2 uv)) pr).
Qed.

Lemma positive_backward_pairing_raw c1 c2 (Q : @assertion)
  (st : store * store) (rho : 'End(Hjoint)) :
  nonnegative Q -> rho \is psdlf ->
  assertion.expect (@positive_backward c1 c2 Q) (point_state st rho) =
  assertion.expect Q (@joint_run c1 c2 (point_state st rho)).
Proof.
move => nq pr.
rewrite (@expect_point_raw _ Hjoint (positive_backward c1 c2 Q) st rho (admissible_nonnegative_statement (positive_backward_unconditionally_nonnegative c1 c2 Q)) pr).
rewrite (expect_nonnegative_raw nq (@joint_point_positive c1 c2 st rho pr) (@joint_point_summable c1 c2 st rho)).
rewrite (@positive_backward_point_trace c1 c2 Q st rho nq pr).
by apply: positive_esum_ext => uv;
  rewrite joint_run_point_raw.
Qed.

Lemma positive_backward_pairing c1 c2 (Q : @assertion)
  (g : (store * store)%type -> 'End(Hjoint)) :
  nonnegative Q -> state_wf g ->
  assertion.expect (@positive_backward c1 c2 Q) g =
  assertion.expect Q (@joint_run c1 c2 g).
Proof.
move => nq wg.
rewrite (expect_nonnegative_sum (positive_backward_unconditionally_nonnegative c1 c2 Q) wg).
rewrite (expect_nonnegative_sum nq (joint_run_wf c1 c2 wg)).
have he uv : block_expect (Q uv) (@joint_run c1 c2 g uv) =
  positive_esum (fun st => block_expect (Q uv)
    (tensor_map (denote c1 st.1 uv.1)
      (denote c2 st.2 uv.2) (g st))).
  apply: block_expect_positive_sum;
  first exact: conj (nq.1 uv) (nq.2 uv).
- move => st;
    rewrite psdlfE.
    exact: (@tensor_map_positive_statement Hq Hq _ _ (g st) (psdlf_ge0 (wg.1 st))).
- exact: (@columns_summable _ _ Hjoint (joint_kernel c1 c2) (state_of_wf wg) uv).
  under [RHS]positive_esum_ext do rewrite he.
  have nn st uv : (0 <= block_expect (Q uv)
  (tensor_map (denote c1 st.1 uv.1)
    (denote c2 st.2 uv.2) (g st)))%E.
  apply: block_expect_nonnegative;
    first exact: nq.2.
  rewrite psdlfE;
    exact: (@tensor_map_positive_statement Hq Hq _ _ (g st) (psdlf_ge0 (wg.1 st))).
  rewrite (@positive_esum_exchange _ _ _ (fun uv st => nn st uv)).
  apply: positive_esum_ext => st;
    exact: (@positive_backward_point_trace c1 c2 Q st (g st) nq (wg.1 st)).
Qed.

Lemma extended_backward_pairing_raw c1 c2 (Q : @assertion)
  (st : store * store) (rho : 'End(Hjoint)) :
  @ast c1 -> @ast c2 -> admissible Q -> rho \is psdlf ->
  assertion.expect (@extended_backward c1 c2 Q) (point_state st rho) =
  assertion.expect Q (@joint_run c1 c2 (point_state st rho)).
Proof.
move => ac1 ac2 aq pr.
pose m := chosen_lower_bound Q.
pose Q0 := shift ( - m) Q.
have nq : nonnegative Q0.
  split;
  first exact: (shift_admissible_statement ( - m) aq).1.
  move => uv;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP aq uv).
have np := positive_backward_unconditionally_nonnegative c1 c2 Q0.
have hcancel : shift m Q0 = Q.
  by apply/funext => uv;
  rewrite /shift /Q0 block_shift_add addrN block_shift0.
change (assertion.expect (shift m (positive_backward c1 c2 Q0))
  (point_state st rho) = assertion.expect Q (@joint_run c1 c2 (point_state st rho))).
rewrite (expect_shift_raw m (admissible_nonnegative_statement np) (point_positive st pr) (coupling.point_summable st rho)).
rewrite (@positive_backward_pairing_raw c1 c2 Q0 st rho nq pr).
have hq := expect_shift_raw m (admissible_nonnegative_statement nq)
  (@joint_point_positive c1 c2 st rho pr) (@joint_point_summable c1 c2 st rho).
rewrite hcancel in hq;
  rewrite hq (@joint_point_mass c1 c2 st rho ac1 ac2) point_mass.
by [].
Qed.

(* ExtendedBackwardValidity *)

Lemma joint_normalized_mass c1 c2 (g : (store * store)%type -> 'End(Hjoint)) :
  @ast c1 -> @ast c2 -> normalized g ->
  raw_mass (@joint_run c1 c2 g) = raw_mass g.
Proof.
move => ac1 ac2 ng.
have [wl [wr [wo [ml mr]]]] := @joint_run_witness_statement c1 c2 g ac1 ac2 ng.
have [wlg wrg] := @marginals_wf_statement _ _ Hq Hq g ng.1.
have [mg _] := @marginals_mass_statement _ _ Hq Hq g ng.1.
have [mo _] := @marginals_mass_statement _ _ Hq Hq (joint_run c1 c2 g) wo.
have hm := ac1 (left g) wlg.
by rewrite ml hm mg in mo;
  exact: esym mo.
Qed.

Lemma extended_backward_pairing_normalized c1 c2 (Q : @assertion)
  (g : (store * store)%type -> 'End(Hjoint)) :
  @ast c1 -> @ast c2 -> admissible Q -> normalized g ->
  assertion.expect (@extended_backward c1 c2 Q) g =
  assertion.expect Q (@joint_run c1 c2 g).
Proof.
move => ac1 ac2 aq ng.
pose m := chosen_lower_bound Q.
pose Q0 := shift ( - m) Q.
have nq : nonnegative Q0.
  split;
  first exact: (shift_admissible_statement ( - m) aq).1.
  move => uv;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP aq uv).
have np := positive_backward_unconditionally_nonnegative c1 c2 Q0.
have hcancel : shift m Q0 = Q.
  by apply/funext => uv;
  rewrite /shift /Q0 block_shift_add addrN block_shift0.
change (assertion.expect (shift m (positive_backward c1 c2 Q0)) g =
  assertion.expect Q (@joint_run c1 c2 g)).
rewrite (expect_shift_statement m (admissible_nonnegative_statement np) ng.1).
rewrite (@positive_backward_pairing c1 c2 Q0 g nq ng.1).
have hq := expect_shift_statement m (admissible_nonnegative_statement nq) (joint_run_wf c1 c2 ng.1).
rewrite hcancel in hq;
  rewrite hq (@joint_normalized_mass c1 c2 g ac1 ac2 ng).
by [].
Qed.

(* AssignmentSubstitution *)

Lemma assign_modelE t (x : cvar t) e s r :
  denote (Assign x e) s r =
  if r == (s.[x <- esem e s])%M then \:1 else 0.
Proof.
by [].
Qed.

Lemma skip_modelE s r : denote Skip s r =
  if r == s then \:1 else 0.
Proof.
by rewrite /denote skip_semE.
Qed.

Lemma joint_assign_left_point t (x : cvar t) e
  st rho :
  @joint_run (Assign x e) Skip
  (point_state st rho) =
  point_state (assign_update_left x e st) rho.
Proof.
apply/funext => [[r s]];
  rewrite joint_run_point_raw assign_modelE skip_modelE.
rewrite /point_state /assign_update_left /= xpair_eqE.
case: (r == (st.1.[x <- esem e st.1])%M);
case: (s == st.2) => /=;
  by rewrite ?tenso11 ?tenso0 ?ten0so ?soE.
Qed.

Lemma joint_assign_right_point t (x : cvar t) e
  st rho :
  @joint_run Skip (Assign x e)
  (point_state st rho) =
  point_state (assign_update_right x e st) rho.
Proof.
apply/funext => [[r s]];
  rewrite joint_run_point_raw skip_modelE assign_modelE.
rewrite /point_state /assign_update_right /= xpair_eqE.
case: (r == st.1);
case: (s == (st.2.[x <- esem e st.2])%M) => /=;
by rewrite ?tenso11 ?tenso0 ?ten0so ?soE.
Qed.

(* PartialBackwardRules *)

Lemma positive_backward_partial : (forall c1 c2 Q,
  nonnegative Q -> valid_partial (positive_backward c1 c2 Q) c1 c2 Q).
Proof.
move => c1 c2 Q nq.
split;
  first exact: admissible_nonnegative_statement (positive_backward_unconditionally_nonnegative c1 c2 Q).
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng;
  exists (joint_run c1 c2 g);
  split.
- exact: @joint_run_partial_witness c1 c2 g ng.
- by rewrite /expect (@positive_backward_pairing c1 c2 Q g nq ng.1).
Qed.

(* SymmetryProof *)

Lemma positive_esum_swap (I J : countType)(f : I * J -> \bar R) :
  positive_esum (fun ji : J * I => f (ji.2, ji.1)) = positive_esum f.
Proof.
rewrite !positive_esum_native;
  symmetry.
apply: PosEsum.reindex_pos_esum.
rewrite setTT_bijective;
  exists(fun ij : I * J => (ij.2, ij.1));
  by case.
Qed.

Section SwapKernels.

Let H := Hq.
Let HK := Hjoint.
Lemma swap_iso : @swapf H H HK HK \is isolf.
Proof.
by rewrite isolfE swapf_adj swapfK eqxx.
Qed.

Definition swap_isometry : 'FI(HK) := IsoLf_Build swap_iso.
Lemma swap_assertionK (P : @assertion) : swap_assertion (swap_assertion P) = P.
Proof.
apply/funext => [[s t]];
  rewrite /swap_assertion/= pullback_compose swapfK pullback_identity;
  by [].
Qed.

Lemma swap_admissible (P : @assertion) : admissible P -> admissible (swap_assertion P).
Proof.
move => ap.
have ar := reindex_admissible_statement (fun st : S * S => (st.2, st.1))ap.
exact: (@isometry_admissible [the countType of(S * S)%type] HK HK (fun _ => swap_isometry)_ ar).
Qed.

Lemma swap_lower_bound (P : @assertion)m : lower_bound P m -> lower_bound (swap_assertion P)m.
Proof.
move => lb st;
  exact: (@isometry_lower_bound HK HK swap_isometry (P (st.2, st.1))m (lb (st.2, st.1))).
Qed.

Lemma swap_expect (P : @assertion)g (wg : state_wf g) : admissible P ->
  assertion.expect(swap_assertion P)g = assertion.expect P (swap_state g).
Proof.
move => ap.
rewrite (expect_reference (swap_admissible ap)wg (swap_lower_bound (chosen_lower_boundP ap)))
  (expect_reference ap (swap_wf wg)(chosen_lower_boundP ap))/expect_with.
have te st : block_expect (block_shift ( - chosen_lower_bound P)(swap_assertion P st))(g st) =
  block_expect (block_shift ( - chosen_lower_bound P)(P (st.2, st.1)))(swap_state g (st.2, st.1)).
  change (block_expect (block_shift ( - chosen_lower_bound P)(block_pullback swap_isometry (P (st.2, st.1))))(g st) = block_expect (block_shift ( - chosen_lower_bound P)(P (st.2, st.1)))(swap_state g (st.2, st.1))).
  rewrite - isometry_shift (@pullback_trace_statement HK HK swap_isometry (block_shift ( - chosen_lower_bound P)(P (st.2, st.1))) (g st) ((shift_admissible_statement ( - chosen_lower_bound P)ap).1 _) (wg.1 st)).
  by rewrite /swap_state/= /swap_isometry/= swapf_adj - surjective_pairing.
rewrite (positive_esum_ext te).
have se := @positive_esum_swap S S (fun st => block_expect (block_shift ( - chosen_lower_bound P)(P st))(swap_state g st)).
rewrite se (swap_mass wg.2.1);
  by [].
Qed.

Lemma symmetry_forward P Q c1 c2 : @valid P c1 c2 Q ->
  valid (swap_assertion P)c2 c1 (swap_assertion Q).
Proof.
move => [ac1[ac2[ap[aq v]]]].
split;
  first exact: ac2.
split;
  first exact: ac1.
split;
  first exact: swap_admissible ap.
split;
  first exact: swap_admissible aq.
move => g ng;
  have[k[pw cost]] := v (swap_state g)(swap_normalized ng).
have [nl nr] := normalized_marginals (swap_normalized ng).
have ew := proj1 (@partial_exact_normalized_statement _ _
  Hq Hq _ _ k
  (run_normalized ac1 nl)
  (run_normalized ac2 nr)) pw.
exists(swap_state k);
  split.
- apply: exact_is_partial.
  have h := swap_exact ew;
    by rewrite swap_stateK in h.
- rewrite /expect (swap_expect (swap_wf ew.2.2.1)aq)swap_stateK (swap_expect ng.1 ap).
  exact: cost.
Qed.

End SwapKernels.

(* WhileInvariantStep *)

Lemma active_exit_partition b1 b2 (g : store * store -> 'End(Hjoint)) :
  (forall st, guards_agree b1 b2 st = false -> g st = 0) ->
  (fun st => mask (guards_active b1 b2) g st +
  mask (guards_exit b1 b2) g st) = g.
Proof.
move => sg;
  apply/funext => st;
  rewrite /mask.
case h1 : (esem b1 st.1);
  case h2 : (esem b2 st.2);
  rewrite /guards_active /guards_exit h1 h2 /= ?addr0 ?add0r => //;
  symmetry;
  apply: sg;
  by rewrite /guards_agree h1 h2.
Qed.

Lemma active_mask_left b1 b2 (g : store * store -> 'End(Hjoint)) :
  (forall st, guards_agree b1 b2 st = false -> g st = 0) ->
  mask (guards_active b1 b2) g =
  mask (fun st => esem b1 st.1) g.
Proof.
move => sg;
  apply/funext => st;
  rewrite /mask /guards_active.
case h1 : (esem b1 st.1);
  case h2 : (esem b2 st.2) => //=.
symmetry;
  apply: sg;
  by rewrite /guards_agree h1 h2.
Qed.

Lemma active_mask_right b1 b2 (g : store * store -> 'End(Hjoint)) :
  (forall st, guards_agree b1 b2 st = false -> g st = 0) ->
  mask (guards_active b1 b2) g =
  mask (fun st => esem b2 st.2) g.
Proof.
move => sg;
  apply/funext => st;
  rewrite /mask /guards_active.
case h1 : (esem b1 st.1);
  case h2 : (esem b2 st.2) => //=.
symmetry;
  apply: sg;
  by rewrite /guards_agree h1 h2.
Qed.

Lemma exit_mask_left b1 b2 (g : store * store -> 'End(Hjoint)) :
  (forall st, guards_agree b1 b2 st = false -> g st = 0) ->
  mask (guards_exit b1 b2) g =
  mask (fun st => ~~esem b1 st.1) g.
Proof.
move => sg;
  apply/funext => st;
  rewrite /mask /guards_exit.
case h1 : (esem b1 st.1);
  case h2 : (esem b2 st.2) => //=.
symmetry;
  apply: sg;
  by rewrite /guards_agree h1 h2.
Qed.

Lemma exit_mask_right b1 b2 (g : store * store -> 'End(Hjoint)) :
  (forall st, guards_agree b1 b2 st = false -> g st = 0) ->
  mask (guards_exit b1 b2) g =
  mask (fun st => ~~esem b2 st.2) g.
Proof.
move => sg;
  apply/funext => st;
  rewrite /mask /guards_exit.
case h1 : (esem b1 st.1);
  case h2 : (esem b2 st.2) => //=.
symmetry;
  apply: sg;
  by rewrite /guards_agree h1 h2.
Qed.

Lemma guarded_body_step b1 b2 c1 c2 (Inv : @assertion)
  (g : store * store -> 'End(Hjoint)) :
  nonnegative Inv -> state_wf g -> (assertion.expect Inv g < +oo)%E ->
  valid (guard (guards_active b1 b2) Inv) c1 c2
  (guard (guards_agree b1 b2) Inv) ->
  exists h, exact_witness c1 c2
  (mask (guards_active b1 b2) g) h /\
  (forall st, guards_agree b1 b2 st = false -> h st = 0) /\
  (assertion.expect Inv h <= assertion.expect Inv (mask (guards_active b1 b2) g))%E.
Proof.
move => ni wg fg vb.
pose a := @guards_active b1 b2.
pose e := @guards_agree b1 b2.
pose active := mask a g.
have wa : state_wf active := @restrict_wf _ Hjoint a g wg.
have [h [wh cost]] := @valid_subnormalized_statement _ _ _ _ vb active wa.
have sa : forall st, a st = false -> active st = 0 by move => st he;
  rewrite /active /mask he.
change (is_true (assertion.expect (guard e Inv) h <= assertion.expect (guard a Inv) active)%E) in cost.
rewrite (@guard_expect_statement _ Hjoint a Inv active (admissible_nonnegative_statement ni) wa sa) in cost.
have fa : (assertion.expect Inv active < +oo)%E.
  exact: le_lt_trans (@positive_restrict_expect_le Inv a g ni wg) fg.
have fh : assertion.expect (guard e Inv) h <> +oo%E.
  move => he;
  have hlt := le_lt_trans cost fa;
  by rewrite he ltxx in hlt.
have sh := @guard_finite_support_statement _ Hjoint e Inv h (admissible_nonnegative_statement ni) wh.2.2.1 fh.
rewrite (@guard_expect_statement _ Hjoint e Inv h (admissible_nonnegative_statement ni) wh.2.2.1 sh) in cost.
by exists h;
  split => //;
  split.
Qed.

(* SynchronousLoopConstruction *)

Section SynchronousLoopConstruction.

Variables (b1 b2 : bexpr) (c1 c2 : command).
Variable Inv : @assertion.
Let active := @guards_active b1 b2.
Let exit := @guards_exit b1 b2.
Let agree := @guards_agree b1 b2.
Definition synchronousLoopConstruction_loop_good (g : store * store -> 'End(Hjoint)) : Prop :=
  state_wf g /\ (forall st, agree st = false -> g st = 0) /\ (assertion.expect Inv g < +oo)%E.
Definition synchronousLoopConstruction_step_relation (g h : store * store -> 'End(Hjoint)) : Prop :=
  exact_witness c1 c2 (mask active g) h /\
  (forall st, agree st = false -> h st = 0) /\
  (assertion.expect Inv h <= assertion.expect Inv (mask active g))%E.
Definition synchronousLoopConstruction_loop_step (g : store * store -> 'End(Hjoint)) :=
  xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | synchronousLoopConstruction_step_relation g h].
Hypothesis ni : nonnegative Inv.
Hypothesis body : valid (guard active Inv) c1 c2 (guard agree Inv).
Lemma synchronousLoopConstruction_loop_stepP g : synchronousLoopConstruction_loop_good g -> synchronousLoopConstruction_step_relation g (synchronousLoopConstruction_loop_step g).
Proof.
move => gg;
  apply: xgetPex.
exact: (@guarded_body_step b1 b2 c1 c2 Inv g ni gg.1 gg.2.2 body).
Qed.

Lemma synchronousLoopConstruction_loop_step_good g : synchronousLoopConstruction_loop_good g -> synchronousLoopConstruction_loop_good (synchronousLoopConstruction_loop_step g).
Proof.
move => gg;
  have sp := synchronousLoopConstruction_loop_stepP gg;
  split;
  first exact: sp.1.2.2.1.
split;
  first exact: sp.2.1.
apply: (le_lt_trans sp.2.2).
exact: le_lt_trans (@positive_restrict_expect_le Inv active g ni gg.1) gg.2.2.
Qed.

Lemma synchronousLoopConstruction_loop_step_mass g : synchronousLoopConstruction_loop_good g -> raw_mass (synchronousLoopConstruction_loop_step g) = raw_mass (mask active g).
Proof.
move => gg;
  have sp := synchronousLoopConstruction_loop_stepP gg.
exact: (@exact_witness_mass c1 c2 _ _ body.1 (@restrict_wf _ Hjoint active g gg.1) sp.1).
Qed.

Fixpoint synchronousLoopConstruction_loop_cut n (g : store * store -> 'End(Hjoint)) : store * store -> 'End(Hjoint) :=
  match n with
  | 0 => fun => 0
  | n.+1 => fun st => mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st
  end.
Lemma synchronousLoopConstruction_loop_cut_positive n g : synchronousLoopConstruction_loop_good g -> forall st, synchronousLoopConstruction_loop_cut n g st \is psdlf.
Proof.
elim: n g => [g gg st|n IH g gg st];
  first exact: is_psdlf.
apply: psdlfD;
  first exact: (@restrict_positive _ Hjoint exit g gg.1.1 st).
exact: IH _ (synchronousLoopConstruction_loop_step_good gg) st.
Qed.

Lemma synchronousLoopConstruction_loop_cut_summable n g : synchronousLoopConstruction_loop_good g -> summable (synchronousLoopConstruction_loop_cut n g).
Proof.
elim: n g => [g gg|n IH g gg];
  first exact: summable_zero_subproof.
apply: summable_funD;
  first exact: (@validity_restrict_summable _ Hjoint exit g gg.1.2.1).
exact: IH _ (synchronousLoopConstruction_loop_step_good gg).
Qed.

Lemma synchronousLoopConstruction_loop_cut_mass n g : synchronousLoopConstruction_loop_good g -> raw_mass (synchronousLoopConstruction_loop_cut n g) <= raw_mass g.
Proof.
elim: n g => [g gg|n IH g gg].
- rewrite /= mass_zero_state;
    exact: raw_mass_ge0 gg.1.
- change (raw_mass (fun st => (mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st)%R) <= raw_mass g).
  rewrite (raw_mass_add (@validity_restrict_summable _ Hjoint exit g gg.1.2.1) (@synchronousLoopConstruction_loop_cut_summable n (synchronousLoopConstruction_loop_step g) (synchronousLoopConstruction_loop_step_good gg))).
  apply: (le_trans (lerD (lexx _) (IH _ (synchronousLoopConstruction_loop_step_good gg)))).
  rewrite (synchronousLoopConstruction_loop_step_mass gg).
  have hm := @raw_mass_add _ Hjoint _ _ (@validity_restrict_summable _ Hjoint active g gg.1.2.1)
    (@validity_restrict_summable _ Hjoint exit g gg.1.2.1).
  rewrite (@active_exit_partition b1 b2 g gg.2.1) in hm.
  by rewrite addrC - hm.
Qed.

Lemma synchronousLoopConstruction_loop_cut_wf n g : synchronousLoopConstruction_loop_good g -> state_wf (synchronousLoopConstruction_loop_cut n g).
Proof.
move => gg;
  split;
  first exact: (@synchronousLoopConstruction_loop_cut_positive n g gg).
split;
  first exact: (@synchronousLoopConstruction_loop_cut_summable n g gg).
exact: le_trans (@synchronousLoopConstruction_loop_cut_mass n g gg) gg.1.2.2.
Qed.

Lemma synchronousLoopConstruction_loop_cut_support n g : synchronousLoopConstruction_loop_good g -> forall st, exit st = false -> synchronousLoopConstruction_loop_cut n g st = 0.
Proof.
elim: n g => [g|n IH g].
- by [].
- move => gg st hx.
  rewrite /synchronousLoopConstruction_loop_cut - /synchronousLoopConstruction_loop_cut /mask hx add0r.
  exact: IH _ (synchronousLoopConstruction_loop_step_good gg) st hx.
Qed.

Lemma synchronousLoopConstruction_loop_cut_expect n g : synchronousLoopConstruction_loop_good g -> (assertion.expect Inv (synchronousLoopConstruction_loop_cut n g) <= assertion.expect Inv g)%E.
Proof.
elim: n g => [g gg|n IH g gg].
- rewrite /= expect_zero_state;
    exact: expect_nonnegative_statement ni gg.1.
- change (assertion.expect Inv (fun st => (mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st)%R) <= assertion.expect Inv g)%E.
  have we := @restrict_wf _ Hjoint exit g gg.1.
  have wc := @synchronousLoopConstruction_loop_cut_wf n (synchronousLoopConstruction_loop_step g) (synchronousLoopConstruction_loop_step_good gg).
  rewrite (expect_add_state (admissible_nonnegative_statement ni) we.1 wc.1 we.2.1 wc.2.1).
  apply: (le_trans (leeD (lexx _) (IH _ (synchronousLoopConstruction_loop_step_good gg)))).
  apply: (le_trans (leeD (lexx _) (synchronousLoopConstruction_loop_stepP gg).2.2)).
  have wa := @restrict_wf _ Hjoint active g gg.1.
  have he := expect_add_state (admissible_nonnegative_statement ni) wa.1 we.1 wa.2.1 we.2.1.
  rewrite (@active_exit_partition b1 b2 g gg.2.1) in he.
  by rewrite addeC - he.
Qed.

Lemma synchronousLoopConstruction_loop_cut_monotone n g : synchronousLoopConstruction_loop_good g -> forall st, synchronousLoopConstruction_loop_cut n g st ⊑ synchronousLoopConstruction_loop_cut n.+1 g st.
Proof.
elim: n g => [g gg st|n IH g gg st].
- change (0%:VF ⊑ synchronousLoopConstruction_loop_cut 1 g st);
    rewrite - psdlfE;
    exact: (@synchronousLoopConstruction_loop_cut_positive 1 g gg st).
- change (mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st ⊑
  mask exit g st + synchronousLoopConstruction_loop_cut n.+1 (synchronousLoopConstruction_loop_step g) st).
  exact: levD (lexx _) (IH _ (synchronousLoopConstruction_loop_step_good gg) st).
Qed.

Lemma loop_cut_marginals n g : synchronousLoopConstruction_loop_good g ->
  left (synchronousLoopConstruction_loop_cut n g) = run (unroll b1 c1 n) (left g) /\
  right (synchronousLoopConstruction_loop_cut n g) = run (unroll b2 c2 n) (right g).
Proof.
elim: n g => [g gg|n IH g gg].
- have [zl zr] := @marginals_zero store store Hq Hq.
  by rewrite /synchronousLoopConstruction_loop_cut /left /right zl zr !run_abort.
- have sg := synchronousLoopConstruction_loop_step_good gg.
  have [il ir] := IH _ sg.
  have wg := synchronousLoopConstruction_loop_cut_wf n sg.
  have we := @restrict_wf _ Hjoint exit g gg.1.
  have [ml mr] := @marginals_add store store Hq Hq
    (mask exit g) (synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g)) we.2.1 wg.2.1.
  have st := synchronousLoopConstruction_loop_stepP gg.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g gg.1.
  split.
  + change (marginal_left (fun st => mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st) = run (unroll b1 c1 n.+1) (left g)).
    have el := st.1.2.2.2.1.
    rewrite /left in il el.
    rewrite ml il el.
    rewrite (@run_unrollS b1 c1 n _ wl).
    rewrite /exit /active (@exit_mask_left b1 b2 g gg.2.1) (@active_mask_left b1 b2 g gg.2.1).
    have lr1 := @left_restrict (esem b1) g.
    have lr0 := @left_restrict (fun s => ~~esem b1 s) g.
    rewrite /left in lr1 lr0.
    by rewrite lr1 lr0.
  + change (marginal_right (fun st => mask exit g st + synchronousLoopConstruction_loop_cut n (synchronousLoopConstruction_loop_step g) st) = run (unroll b2 c2 n.+1) (right g)).
    have er := st.1.2.2.2.2.
    rewrite /right in ir er.
    rewrite mr ir er.
    rewrite (@run_unrollS b2 c2 n _ wr).
    rewrite /exit /active (@exit_mask_right b1 b2 g gg.2.1) (@active_mask_right b1 b2 g gg.2.1).
    have rr1 := @right_restrict (esem b2) g.
    have rr0 := @right_restrict (fun s => ~~esem b2 s) g.
    rewrite /right in rr1 rr0.
    by rewrite rr1 rr0.
Qed.

Lemma synchronousLoopConstruction_loop_cut_nondecreasing g (gg : synchronousLoopConstruction_loop_good g) :
  nondecreasing_seq (fun n => state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg)).
Proof.
apply/nondecreasing_seqP => n;
  apply/levdP => st.
exact: @synchronousLoopConstruction_loop_cut_monotone n g gg st.
Qed.

Definition synchronousLoopConstruction_loop_limit g (gg : synchronousLoopConstruction_loop_good g) :=
  chain_sup (fun n => state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg)).
Lemma synchronousLoopConstruction_loop_limit_wf g (gg : synchronousLoopConstruction_loop_good g) : state_wf (synchronousLoopConstruction_loop_limit gg).
Proof.
exact: vdistr_state_wf.
Qed.

Lemma synchronousLoopConstruction_loop_limit_cvg g (gg : synchronousLoopConstruction_loop_good g) :
  (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg) : {summable (store * store)%type -> 'End(Hjoint)}) @[n --> \oo] -->
  (synchronousLoopConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hjoint)}).
Proof.
rewrite /synchronousLoopConstruction_loop_limit /chain_sup vdlimE.
- exact: cvgP (chain_converges (synchronousLoopConstruction_loop_cut_nondecreasing gg)).
- exact: chain_converges (synchronousLoopConstruction_loop_cut_nondecreasing gg).
Qed.

Lemma synchronousLoopConstruction_loop_limit_cost g (gg : synchronousLoopConstruction_loop_good g) :
  (assertion.expect (guard exit Inv) (synchronousLoopConstruction_loop_limit gg) <= assertion.expect Inv g)%E.
Proof.
change ([set rho : {summable (store * store)%type -> 'End(Hjoint)} | (assertion.expect (guard exit Inv) rho <= assertion.expect Inv g)%E] (synchronousLoopConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hjoint)})).
refine (@closed_cvg nat _ _ _ (fun n => (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg) : {summable (store * store)%type -> 'End(Hjoint)})) _ (@expectation_sublevel_closed [the countType of (store * store)%type] Hjoint (guard exit Inv) (assertion.expect Inv g)) _ (synchronousLoopConstruction_loop_limit gg : {summable (store * store)%type -> 'End(Hjoint)}) (@synchronousLoopConstruction_loop_limit_cvg g gg)).
apply: nearW => n.
change (is_true (assertion.expect (guard exit Inv) (synchronousLoopConstruction_loop_cut n g) <= assertion.expect Inv g)%E).
have he := @guard_expect_statement _ Hjoint exit Inv (synchronousLoopConstruction_loop_cut n g) (admissible_nonnegative_statement ni) (@synchronousLoopConstruction_loop_cut_wf n g gg) (@synchronousLoopConstruction_loop_cut_support n g gg).
rewrite he;
  exact: @synchronousLoopConstruction_loop_cut_expect n g gg.
Qed.

Lemma loop_limit_marginals g (gg : synchronousLoopConstruction_loop_good g) :
  left (synchronousLoopConstruction_loop_limit gg) = run (While b1 c1) (left g) /\
  right (synchronousLoopConstruction_loop_limit gg) = run (While b2 c2) (right g).
Proof.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g gg.1.
have cc := @synchronousLoopConstruction_loop_limit_cvg g gg.
split.
- have cl : (left_summable (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg))) @[n --> \oo] -->
  left_summable (synchronousLoopConstruction_loop_limit gg).
  apply: continuous_cvg _ cc;
    exact: left_summable_continuous.
  have en n : left_summable (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg)) =
    (apply (@denote (unroll b1 c1 n)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    apply/summableP => st;
    rewrite left_summableE.
    change (left (synchronousLoopConstruction_loop_cut n g) st = run (unroll b1 c1 n) (left g) st).
    by rewrite (@loop_cut_marginals n g gg).1.
  move: cl;
    under eq_cvg do rewrite en;
    move => cl.
  have e : left_summable (synchronousLoopConstruction_loop_limit gg) =
    (apply (@denote (While b1 c1)) (state_of_wf wl) : {summable store -> 'End(Hq)}).
    exact: cvg_unique cl (@model_unroll_apply_cvg b1 c1 (state_of_wf wl)).
  apply/funext => st;
    have h := congr1 (fun f : {summable store -> 'End(Hq)} => f st) e.
  by rewrite left_summableE in h.
- have cr : (right_summable (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg))) @[n --> \oo] -->
  right_summable (synchronousLoopConstruction_loop_limit gg).
  apply: continuous_cvg _ cc;
    exact: right_summable_continuous.
  have en n : right_summable (state_of_wf (@synchronousLoopConstruction_loop_cut_wf n g gg)) =
    (apply (@denote (unroll b2 c2 n)) (state_of_wf wr) : {summable store -> 'End(Hq)}).
    apply/summableP => st;
    rewrite right_summableE.
    change (right (synchronousLoopConstruction_loop_cut n g) st = run (unroll b2 c2 n) (right g) st).
    by rewrite (@loop_cut_marginals n g gg).2.
  move: cr;
    under eq_cvg do rewrite en;
    move => cr.
  have e : right_summable (synchronousLoopConstruction_loop_limit gg) =
    (apply (@denote (While b2 c2)) (state_of_wf wr) : {summable store -> 'End(Hq)}).
    exact: cvg_unique cr (@model_unroll_apply_cvg b2 c2 (state_of_wf wr)).
  apply/funext => st;
    have h := congr1 (fun f : {summable store -> 'End(Hq)} => f st) e.
  by rewrite right_summableE in h.
Qed.

End SynchronousLoopConstruction.

(* ExtendedBackwardForms *)

Lemma positive_backward_nonnegative_statement :
  forall c1 c2 Q,
  nonnegative Q -> nonnegative (positive_backward c1 c2 Q).
Proof.
move => c1 c2 Q _;
  exact: positive_backward_unconditionally_nonnegative.
Qed.

Lemma extended_backward_admissible_statement :
  forall c1 c2 Q,
  ast c1 -> ast c2 -> admissible Q ->
  admissible (extended_backward c1 c2 Q).
Proof.
move => c1 c2 Q _ _ _;
  rewrite /extended_backward.
apply: shift_admissible_statement;
  apply: admissible_nonnegative_statement.
exact: positive_backward_unconditionally_nonnegative.
Qed.

(* SplitValidity *)

Lemma split_characterization_statement :
  forall P c1 c2 B1 B2,
    admissible P -> ast c1 -> ast c2 ->
    unary_test_bounded B1 -> unary_test_bounded B2 ->
    (valid P c1 c2 (split B1 B2) <->
      le (split (wp c1 B1) (wp c2 B2)) P).
Proof.
exact: split_validity_statement.
Qed.

Lemma unary_wp_statement :
  forall c B,
  ast c -> unary_test_bounded B ->
  unary_valid (assertion.embed (wp c B)) c (assertion.embed B).
Proof.
move => c B ac bB.
split;
  first exact: (admissible_bounded_statement (@wp_bounded_statement c B bB)).
split;
  first exact: admissible_bounded_statement bB.
split;
  first exact: ac.
move => d nd;
  by rewrite (@wp_duality_statement c B d bB nd.1).
Qed.

Lemma lift_statement :
  forall A1 A2 B1 B2 c1 c2,
  unary_test_bounded A1 -> unary_test_bounded A2 ->
  unary_test_bounded B1 -> unary_test_bounded B2 ->
  unary_valid (assertion.embed A1) c1 (assertion.embed B1) ->
  unary_valid (assertion.embed A2) c2 (assertion.embed B2) ->
  valid (split A1 A2) c1 c2 (split B1 B2).
Proof.
move => A1 A2 B1 B2 c1 c2 ba1 ba2 bb1 bb2
  [aa1 [ab1 [ac1 v1]]] [aa2 [ab2 [ac2 v2]]].
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: (admissible_bounded_statement (bounded_split ba1 ba2)).
split;
  first exact: (admissible_bounded_statement (bounded_split bb1 bb2)).
move => g ng;
  have [out ew] := normalized_output_witness ac1 ac2 ng.
exists out;
  split;
  first exact: exact_is_partial ew.
have wo := ew.2.2.1;
  have [nl nr] := normalized_marginals ng.
rewrite (@split_pairing_statement B1 B2 out bb1 bb2 wo).
rewrite (@split_pairing_statement A1 A2 g ba1 ba2 ng.1).
rewrite /left /right ew.2.2.2.1 ew.2.2.2.2.
exact: leeD (v1 _ nl) (v2 _ nr).
Qed.

(* StructuralRulesProofs *)

Lemma skip_statement :
  forall (P : assertion),
  admissible P -> valid P Skip Skip P.
Proof.
move => P ap;
  split;
  first exact: skip_ast.
split;
  first exact: skip_ast.
split => //;
  split => // g ng.
exists g;
  split;
  [exact: skip_partial_witness ng | exact: lexx].
Qed.

Lemma consequence_statement :
  forall P P' Q Q' c1 c2,
  admissible P' -> admissible Q' ->
  le P P' -> valid P c1 c2 Q -> le Q' Q -> valid P' c1 c2 Q'.
Proof.
move => P P' Q Q' c1 c2 ap' aq' PP' [ac1 [ac2 [ap [aq valid]]]] Q'Q.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: ap'.
split;
  first exact: aq'.
move => g ng;
  have [out [pw cost]] := valid g ng.
exists out;
  split;
  first exact: pw.
have mpre := @expect_mono_statement _ _ P P' g ap ap' ng.1 PP'.
have mpost := @expect_mono_statement _ _ Q' Q out aq' aq pw.2.2.2.1 Q'Q.
exact: (le_trans mpost (le_trans cost mpre)).
Qed.

(* CoreCompleteness *)

Lemma core_completeness_statement :
  forall P c1 c2 Q, valid P c1 c2 Q -> derives P c1 c2 Q.
Proof.
move => P c1 c2 Q v.
have [ac1 [ac2 [ap [aq exactv]]]] := v.
apply: (@DDuality P Q c1 c2 ac1 ac2 ap aq) => B1 B2 [b1 [b2 leq]].
have bs := admissible_bounded_statement (bounded_split b1 b2).
have vs : valid P c1 c2 (split B1 B2).
  exact: (@consequence_statement P P Q (split B1 B2) c1 c2 ap bs (le_refl_statement P) v leq).
have le := proj1 (@split_characterization_statement P c1 c2 B1 B2 ap ac1 ac2 b1 b2) vs.
apply: (@DConsequence _ P _ (split B1 B2) c1 c2 ap bs le (le_refl_statement _)).
exact: (@DWP c1 c2 B1 B2 ac1 ac2 b1 b2).
Qed.

Lemma bounded_post_completeness_statement :
  forall P c1 c2 Q, bounded Q -> valid P c1 c2 Q -> derives P c1 c2 Q.
Proof.
move => P c1 c2 Q _;
  exact: core_completeness_statement.
Qed.

(* CoreSoundnessBridge *)

Lemma core_soundness_from_duality : (forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, feasible_split Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q) ->
  (forall P c1 c2 Q, derives P c1 c2 Q -> valid P c1 c2 Q).
Proof.
move => dual P c1 c2 Q d;
  elim: d.
- move => a b A B ac1 ac2 ba bb.
  apply: (proj2 (@split_validity_statement _ a b A B
    (admissible_bounded_statement (bounded_split (@wp_bounded_statement a A ba)
      (@wp_bounded_statement b B bb))) ac1 ac2 ba bb)).
  exact: le_refl_statement.
- move => P0 P1 Q0 Q1 a b ap aq pre post der ih.
  exact: (@consequence_statement P0 P1 Q0 Q1 a b ap aq pre ih post).
- move => P0 Q0 a b ac1 ac2 ap aq der ih.
  exact: dual P0 a b Q0 ap aq ac1 ac2 ih.
Qed.

Lemma core_sound_complete_from_soundness : (forall P c1 c2 Q, derives P c1 c2 Q -> valid P c1 c2 Q) ->
  (forall P c1 c2 Q, derives P c1 c2 Q <-> valid P c1 c2 Q).
Proof.
move => sound P a b Q;
  split;
  first exact: sound.
exact: core_completeness_statement.
Qed.

Lemma parameterized_completeness_from_soundness : (forall P c1 c2 Q, derives P c1 c2 Q -> valid P c1 c2 Q) ->
  (forall (Z : Type) (P Q : Z -> assertion) c1 c2,
    family_valid P Q c1 c2 <-> family_derives P Q c1 c2).
Proof.
move => sound Z P Q a b;
  split.
- move => v z;
    exact: core_completeness_statement (v z).
- move => d z;
    exact: sound (d z).
Qed.

(* CoreSoundness *)

Lemma duality_rule_statement :
  forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, feasible_split Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q.
Proof.
exact: (@duality_rule_from_transport (@cq_transport_duality_statement)).
Qed.

Lemma core_soundness_statement :
  forall P c1 c2 Q, derives P c1 c2 Q -> valid P c1 c2 Q.
Proof.
exact: (@core_soundness_from_duality duality_rule_statement).
Qed.

Lemma core_sound_complete_statement :
  forall P c1 c2 Q, derives P c1 c2 Q <-> valid P c1 c2 Q.
Proof.
exact: (@core_sound_complete_from_soundness core_soundness_statement).
Qed.

Lemma parameterized_completeness_statement :
  forall (Z : Type) (P Q : Z -> assertion) c1 c2,
    family_valid P Q c1 c2 <-> family_derives P Q c1 c2.
Proof.
exact: (@parameterized_completeness_from_soundness core_soundness_statement).
Qed.

(* ValidityAlgebra *)

Section ValidityAlgebra.

Local Notation joint_index := [the countType of (store * store)%type].
Lemma constant_shift_statement :
  forall P Q c1 c2 (r : R),
  valid P c1 c2 Q <-> valid (shift r P) c1 c2 (shift r Q).
Proof.
move => P Q c1 c2 r;
  split;
  first exact: valid_shift_forward.
move => v;
  have h := valid_shift_forward ( - r) v.
by rewrite !shift_cancel in h.
Qed.

Lemma positive_scale_statement :
  forall P Q c1 c2 (r : R),
  0 < r -> (valid P c1 c2 Q <-> valid (scale r P) c1 c2 (scale r Q)).
Proof.
move => P Q c1 c2 r Hr;
  split;
  first exact: valid_scale_forward (ltW Hr).
move => v;
  have Hinv : 0 <= (r^-1)%R by rewrite invr_ge0;
  exact: ltW Hr.
have h := valid_scale_forward Hinv v.
have Hnz : r != 0 by rewrite gt_eqF.
exact (@valid_assertion_ext _ P _ Q c1 c2 (@scale_cancel P r Hnz) (@scale_cancel Q r Hnz) h).
Qed.

Lemma convex_precondition_statement :
  forall P1 P2 Q c1 c2 (r : R),
  0 <= r -> r <= 1 -> valid P1 c1 c2 Q -> valid P2 c1 c2 Q ->
  valid (add (scale r P1) (scale (1-r) P2)) c1 c2 Q.
Proof.
move => P1 P2 Q c1 c2 r Hr Hr1
  [ac1 [ac2 [ap1 [aq v1]]]]
  [_ [_ [ap2 [_ v2]]]].
have Hs : 0 <= 1 - r by rewrite subr_ge0.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: add_admissible_statement (scale_admissible_statement Hr ap1) (scale_admissible_statement Hs ap2).
split;
  first exact: aq.
move => g ng.
have avg := @expectation_convex_above_min joint_index Hjoint P1 P2 g r Hr Hr1 ap1 ap2 ng.1.
case: (leP (expect P1 g) (expect P2 g)) => Hle.
- have [out [ew cost]] := v1 g ng.
  exists out;
    split;
    first exact: ew.
  rewrite minEle Hle in avg;
    exact: le_trans cost avg.
- have [out [ew cost]] := v2 g ng.
  exists out;
    split;
    first exact: ew.
  rewrite minEle (lt_geF Hle) in avg;
    exact: le_trans cost avg.
Qed.

End ValidityAlgebra.

(* NativeExtendedPairing *)

Lemma extended_backward_pairing_statement :
  forall c1 c2 Q,
  ast c1 -> ast c2 -> admissible Q ->
  product_precondition (extended_backward c1 c2 Q) c1 c2 Q.
Proof.
move => c1 c2 Q ac1 ac2 aq st v.
exact: (@extended_backward_pairing_raw c1 c2 Q st (outp v v) ac1 ac2 aq (is_psdlf (outp v v))).
Qed.

Lemma extended_backward_representation_statement :
  forall c1 c2 Q,
  ast c1 -> ast c2 -> admissible Q ->
  exists P, admissible P /\ product_precondition P c1 c2 Q.
Proof.
move => c1 c2 Q ac1 ac2 aq.
exists (extended_backward c1 c2 Q);
  split.
- exact: extended_backward_admissible_statement c1 c2 Q ac1 ac2 aq.
- exact: extended_backward_pairing_statement c1 c2 Q ac1 ac2 aq.
Qed.

(* ExtendedBackwardValidity *)

Lemma extended_product_backward_statement :
  forall c1 c2 Q,
  ast c1 -> ast c2 -> admissible Q ->
  valid (extended_backward c1 c2 Q) c1 c2 Q.
Proof.
move => c1 c2 Q ac1 ac2 aq.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: extended_backward_admissible_statement c1 c2 Q ac1 ac2 aq.
split;
  first exact: aq.
move => g ng;
  exists (joint_run c1 c2 g);
  split.
- apply: exact_is_partial;
    exact: (@joint_run_witness_statement c1 c2 g ac1 ac2 ng).
- change (assertion.expect Q (joint_run c1 c2 g) <= assertion.expect (extended_backward c1 c2 Q) g)%E.
  rewrite (@extended_backward_pairing_normalized c1 c2 Q g ac1 ac2 aq ng);
    exact: lexx.
Qed.

Lemma extended_one_sided_left_statement :
  forall c Q,
  ast c -> admissible Q -> valid (extended_backward c Skip Q) c Skip Q.
Proof.
move => c Q ac aq.
exact: extended_product_backward_statement c Skip Q ac (@skip_ast) aq.
Qed.

Lemma extended_one_sided_right_statement :
  forall c Q,
  ast c -> admissible Q -> valid (extended_backward Skip c Q) Skip c Q.
Proof.
move => c Q ac aq.
exact: extended_product_backward_statement Skip c Q (@skip_ast) ac aq.
Qed.

Lemma extended_backward_statement :
  forall P Q c1 c2,
  admissible P -> admissible Q -> ast c1 -> ast c2 ->
  product_precondition P c1 c2 Q -> valid P c1 c2 Q.
Proof.
move => P Q c1 c2 ap aq ac1 ac2 hp.
have ae := @extended_backward_admissible_statement c1 c2 Q ac1 ac2 aq.
have ep := @extended_backward_pairing_statement c1 c2 Q ac1 ac2 aq.
have hp_le : le (extended_backward c1 c2 Q) P.
  move => st;
  apply: (@block_order_form_statement Hjoint _ _ (ae.1 st) (ap.1 st)).2 => v.
  have h := hp st v;
  have e := ep st v.
  rewrite /expect (@expect_point_raw _ Hjoint P st (outp v v) ap (is_psdlf (outp v v))) in h.
  rewrite /expect (@expect_point_raw _ Hjoint _ st (outp v v) ae (is_psdlf (outp v v))) in e.
  rewrite !block_expect_outp in h e.
  by rewrite e h.
have ve := @extended_product_backward_statement c1 c2 Q ac1 ac2 aq.
apply: (@consequence_statement
  (extended_backward c1 c2 Q) P Q Q c1 c2 ap aq hp_le ve).
move => st;
  split;
  first by rewrite projf_idem.
exact: lexx.
Qed.

Lemma assign_left_extended_statement :
  forall t (x : cvar t) e Q,
  admissible Q -> valid (extended_backward (Assign x e) Skip Q)
    (Assign x e) Skip Q.
Proof.
move => t x e Q aq;
  exact: extended_one_sided_left_statement _ Q (assign_ast x e) aq.
Qed.

Lemma assign_right_extended_statement :
  forall t (x : cvar t) e Q,
  admissible Q -> valid (extended_backward Skip (Assign x e) Q)
    Skip (Assign x e) Q.
Proof.
move => t x e Q aq;
  exact: extended_one_sided_right_statement _ Q (assign_ast x e) aq.
Qed.

Lemma random_left_extended_statement :
  forall t (x : cvar t) p Q,
  admissible Q -> valid (extended_backward (Random x p) Skip Q)
    (Random x p) Skip Q.
Proof.
move => t x p Q aq;
  exact: extended_one_sided_left_statement _ Q (random_ast x p) aq.
Qed.

Lemma random_right_extended_statement :
  forall t (x : cvar t) p Q,
  admissible Q -> valid (extended_backward Skip (Random x p) Q)
    Skip (Random x p) Q.
Proof.
move => t x p Q aq;
  exact: extended_one_sided_right_statement _ Q (random_ast x p) aq.
Qed.

Lemma initialize_left_extended_statement :
  forall u (q : wf_qreg u) phi Q,
  admissible Q -> valid (extended_backward (Initialize q phi) Skip Q)
    (Initialize q phi) Skip Q.
Proof.
move => u q phi Q aq;
  exact: extended_one_sided_left_statement _ Q (initialize_ast q phi) aq.
Qed.

Lemma initialize_right_extended_statement :
  forall u (q : wf_qreg u) phi Q,
  admissible Q -> valid (extended_backward Skip (Initialize q phi) Q)
    Skip (Initialize q phi) Q.
Proof.
move => u q phi Q aq;
  exact: extended_one_sided_right_statement _ Q (initialize_ast q phi) aq.
Qed.

Lemma unitary_left_extended_statement :
  forall u (q : wf_qreg u) U Q,
  admissible Q -> valid (extended_backward (Unitary q U) Skip Q)
    (Unitary q U) Skip Q.
Proof.
move => u q U Q aq;
  exact: extended_one_sided_left_statement _ Q (unitary_ast q U) aq.
Qed.

Lemma unitary_right_extended_statement :
  forall u (q : wf_qreg u) U Q,
  admissible Q -> valid (extended_backward Skip (Unitary q U) Q)
    Skip (Unitary q U) Q.
Proof.
move => u q U Q aq;
  exact: extended_one_sided_right_statement _ Q (unitary_ast q U) aq.
Qed.

Lemma measure_left_extended_statement :
  forall t u (x : cvar (QType t)) (q : wf_qreg u) M Q,
  admissible Q -> valid (extended_backward (Measure x q M) Skip Q)
    (Measure x q M) Skip Q.
Proof.
move => t u x q M Q aq;
  exact: extended_one_sided_left_statement _ Q (measure_ast x q M) aq.
Qed.

Lemma measure_right_extended_statement :
  forall t u (x : cvar (QType t)) (q : wf_qreg u) M Q,
  admissible Q -> valid (extended_backward Skip (Measure x q M) Q)
    Skip (Measure x q M) Q.
Proof.
move => t u x q M Q aq;
  exact: extended_one_sided_right_statement _ Q (measure_ast x q M) aq.
Qed.

(* AssignmentSubstitution *)

Lemma assignment_substitution_left_statement :
  forall t
  (x : cvar t) e Q, admissible Q ->
  valid (reindex (assign_update_left x e) Q) (Assign x e) Skip Q.
Proof.
move => t x e Q aq.
have ap := reindex_admissible_statement (assign_update_left x e) aq.
apply: (@extended_backward_statement _ Q _ _ ap aq
  (@assign_ast t x e)
  (@skip_ast)).
move => st v;
  rewrite joint_assign_left_point.
rewrite (@expect_point_raw _ Hjoint _ st (outp v v) ap (is_psdlf (outp v v)))
  (@expect_point_raw _ Hjoint Q _ (outp v v) aq (is_psdlf (outp v v))).
by [].
Qed.

Lemma assignment_substitution_right_statement :
  forall t
  (x : cvar t) e Q, admissible Q ->
  valid (reindex (assign_update_right x e) Q) Skip (Assign x e) Q.
Proof.
move => t x e Q aq.
have ap := reindex_admissible_statement (assign_update_right x e) aq.
apply: (@extended_backward_statement _ Q _ _ ap aq
  (@skip_ast)
  (@assign_ast t x e)).
move => st v;
  rewrite joint_assign_right_point.
rewrite (@expect_point_raw _ Hjoint _ st (outp v v) ap (is_psdlf (outp v v)))
  (@expect_point_raw _ Hjoint Q _ (outp v v) aq (is_psdlf (outp v v))).
by [].
Qed.

(* ConditionalRules *)

Lemma conditional_left_statement :
  forall b ct cf d P Q,
  admissible P -> admissible Q ->
  valid (guard (fun st => eval b st.1) P) ct d Q ->
  valid (guard (fun st => ~~ eval b st.1) P) cf d Q ->
  valid P (Conditional b ct cf) d Q.
Proof.
move => b ct cf d P Q ap aq vt vf.
have ac := @conditional_ast b ct cf vt.1 vf.1.
have ad := vt.2.1.
split;
  first exact: ac.
split;
  first exact: ad.
split;
  first exact: ap.
split;
  first exact: aq.
move => g ng.
pose bt := fun st : store * store => esem b st.1.
pose gt := mask bt g.
pose gf := mask (fun st => ~~bt st) g.
have wt : state_wf gt := @restrict_wf _ Hjoint bt g ng.1.
have wf : state_wf gf := @restrict_wf _ Hjoint (fun st => ~~bt st) g ng.1.
have [ot [et kt]] := @valid_subnormalized_statement _ _ _ _ vt gt wt.
have [of_ [ef kf]] := @valid_subnormalized_statement _ _ _ _ vf gf wf.
have wot : state_wf ot := et.2.2.1.
have wof : state_wf of_ := ef.2.2.1.
have mt := @exact_witness_mass ct d gt ot vt.1 wt et.
have mf := @exact_witness_mass cf d gf of_ vf.1 wf ef.
have eg : (fun st => gt st + gf st) = g := restrict_complement bt g.
pose out := fun st => ot st + of_ st.
have wo : state_wf out.
  split;
  first by move => st;
  exact: psdlfD (wot.1 st) (wof.1 st).
  split;
  first exact: summable_funD wot.2.1 wof.2.1.
  rewrite /out (raw_mass_add wot.2.1 wof.2.1) mt mf.
  by rewrite - (raw_mass_add wt.2.1 wf.2.1) eg;
  exact: ng.1.2.2.
have [mol mor] := @marginals_add store store Hq Hq ot of_ wot.2.1 wof.2.1.
have [mgl mgr] := @marginals_add store store Hq Hq gt gf wt.2.1 wf.2.1.
have [wlt wrt] := @marginals_wf_statement _ _ Hq Hq gt wt.
have [wlf wrf] := @marginals_wf_statement _ _ Hq Hq gf wf.
have [wlg wrg] := @marginals_wf_statement _ _ Hq Hq g ng.1.
exists out;
  split.
- apply: exact_is_partial.
  split;
    first exact: (@run_preserves_state_statement _ _ wlg).
  split;
    first exact: (@run_preserves_state_statement _ _ wrg).
  split;
    first exact: wo.
  split.
  + change (marginal_left out = run (Conditional b ct cf) (left g)).
    rewrite /out mol et.2.2.2.1 ef.2.2.2.1.
    rewrite (@run_conditional b ct cf _ wlg) /gt /gf /bt !left_restrict.
    rewrite (@left_restrict (fun s => ~~esem b s) g).
    by [].
  + change (marginal_right out = run d (right g)).
    rewrite /out mor et.2.2.2.2 ef.2.2.2.2.
    have egR : right g = (fun st => right gt st + right gf st).
      by rewrite - eg /right mgr.
    by rewrite egR (@run_add d _ _ wrt wrf).
- have st : forall i, bt i = false -> gt i = 0 by move => i hi;
    rewrite /gt /mask hi.
  have sf : forall i, (~~bt i) = false -> gf i = 0 by move => i hi;
    rewrite /gf /mask hi.
  change (assertion.expect Q out <= assertion.expect P g)%E.
  change (is_true (assertion.expect Q ot <= assertion.expect (guard bt P) gt)%E) in kt.
  change (is_true (assertion.expect Q of_ <= assertion.expect (guard (fun st => ~~bt st) P) gf)%E) in kf.
  rewrite (@guard_expect_statement _ Hjoint bt P gt ap wt st) in kt.
  rewrite (@guard_expect_statement _ Hjoint (fun st => ~~bt st) P gf ap wf sf) in kf.
  rewrite /out (expect_add_state aq wot.1 wof.1 wot.2.1 wof.2.1) - eg
    (expect_add_state ap wt.1 wf.1 wt.2.1 wf.2.1).
  exact: leeD kt kf.
Qed.

Lemma conditional_right_statement :
  forall b ct cf c P Q,
  admissible P -> admissible Q ->
  valid (guard (fun st => eval b st.2) P) c ct Q ->
  valid (guard (fun st => ~~ eval b st.2) P) c cf Q ->
  valid P c (Conditional b ct cf) Q.
Proof.
move => b ct cf d P Q ap aq vt vf.
have ac := @conditional_ast b ct cf vt.2.1 vf.2.1.
have ad := vt.1.
split;
  first exact: ad.
split;
  first exact: ac.
split;
  first exact: ap.
split;
  first exact: aq.
move => g ng.
pose bt := fun st : store * store => esem b st.2.
pose gt := mask bt g.
pose gf := mask (fun st => ~~bt st) g.
have wt : state_wf gt := @restrict_wf _ Hjoint bt g ng.1.
have wf : state_wf gf := @restrict_wf _ Hjoint (fun st => ~~bt st) g ng.1.
have [ot [et kt]] := @valid_subnormalized_statement _ _ _ _ vt gt wt.
have [of_ [ef kf]] := @valid_subnormalized_statement _ _ _ _ vf gf wf.
have wot : state_wf ot := et.2.2.1.
have wof : state_wf of_ := ef.2.2.1.
have mt := @exact_witness_mass d ct gt ot ad wt et.
have mf := @exact_witness_mass d cf gf of_ ad wf ef.
have eg : (fun st => gt st + gf st) = g := restrict_complement bt g.
pose out := fun st => ot st + of_ st.
have wo : state_wf out.
  split;
  first by move => st;
  exact: psdlfD (wot.1 st) (wof.1 st).
  split;
  first exact: summable_funD wot.2.1 wof.2.1.
  rewrite /out (raw_mass_add wot.2.1 wof.2.1) mt mf.
  by rewrite - (raw_mass_add wt.2.1 wf.2.1) eg;
  exact: ng.1.2.2.
have [mol mor] := @marginals_add store store Hq Hq ot of_ wot.2.1 wof.2.1.
have [mgl mgr] := @marginals_add store store Hq Hq gt gf wt.2.1 wf.2.1.
have [wlt wrt] := @marginals_wf_statement _ _ Hq Hq gt wt.
have [wlf wrf] := @marginals_wf_statement _ _ Hq Hq gf wf.
have [wlg wrg] := @marginals_wf_statement _ _ Hq Hq g ng.1.
exists out;
  split.
- apply: exact_is_partial.
  split;
    first exact: (@run_preserves_state_statement _ _ wlg).
  split;
    first exact: (@run_preserves_state_statement _ _ wrg).
  split;
    first exact: wo.
  split.
  + change (marginal_left out = run d (left g)).
    rewrite /out mol et.2.2.2.1 ef.2.2.2.1.
    have egL : left g = (fun st => left gt st + left gf st).
      by rewrite - eg /left mgl.
    by rewrite egL (@run_add d _ _ wlt wlf).
  + change (marginal_right out = run (Conditional b ct cf) (right g)).
    rewrite /out mor et.2.2.2.2 ef.2.2.2.2.
    rewrite (@run_conditional b ct cf _ wrg) /gt /gf /bt !right_restrict.
    rewrite (@right_restrict (fun s => ~~esem b s) g).
    by [].
- have st : forall i, bt i = false -> gt i = 0 by move => i hi;
    rewrite /gt /mask hi.
  have sf : forall i, (~~bt i) = false -> gf i = 0 by move => i hi;
    rewrite /gf /mask hi.
  change (assertion.expect Q out <= assertion.expect P g)%E.
  change (is_true (assertion.expect Q ot <= assertion.expect (guard bt P) gt)%E) in kt.
  change (is_true (assertion.expect Q of_ <= assertion.expect (guard (fun st => ~~bt st) P) gf)%E) in kf.
  rewrite (@guard_expect_statement _ Hjoint bt P gt ap wt st) in kt.
  rewrite (@guard_expect_statement _ Hjoint (fun st => ~~bt st) P gf ap wf sf) in kf.
  rewrite /out (expect_add_state aq wot.1 wof.1 wot.2.1 wof.2.1) - eg
    (expect_add_state ap wt.1 wf.1 wt.2.1 wf.2.1).
  exact: leeD kt kf.
Qed.

Lemma conditional_four_way_statement :
  forall b1 b2 ct1 cf1 ct2 cf2 P Q,
  admissible P -> admissible Q ->
  (forall i j, valid (guard (branch_guard b1 b2 i j) P)
    (choose_branch i ct1 cf1) (choose_branch j ct2 cf2) Q) ->
  valid P (Conditional b1 ct1 cf1) (Conditional b2 ct2 cf2) Q.
Proof.
move => b1 b2 ct1 cf1 ct2 cf2 P Q ap aq rules.
apply: (@conditional_left_statement b1 ct1 cf1 (Conditional b2 ct2 cf2) P Q ap aq).
- apply: (@conditional_right_statement b2 ct2 cf2 ct1 (guard (fun st => esem b1 st.1) P) Q
    (guard_admissible_statement _ ap) aq).
  + have e : guard (fun st => esem b2 st.2) (guard (fun st => esem b1 st.1) P) =
      guard (branch_guard b1 b2 true true) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules true true.
  + have e : guard (fun st => ~~esem b2 st.2) (guard (fun st => esem b1 st.1) P) =
      guard (branch_guard b1 b2 true false) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules true false.
- apply: (@conditional_right_statement b2 ct2 cf2 cf1 (guard (fun st => ~~esem b1 st.1) P) Q
    (guard_admissible_statement _ ap) aq).
  + have e : guard (fun st => esem b2 st.2) (guard (fun st => ~~esem b1 st.1) P) =
      guard (branch_guard b1 b2 false true) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules false true.
  + have e : guard (fun st => ~~esem b2 st.2) (guard (fun st => ~~esem b1 st.1) P) =
      guard (branch_guard b1 b2 false false) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules false false.
Qed.

Lemma conditional_sync_statement :
  forall b1 b2 ct1 cf1 ct2 cf2 P Q,
  admissible P -> admissible Q ->
  valid (guard (guards_active b1 b2) P) ct1 ct2 Q ->
  valid (guard (guards_exit b1 b2) P) cf1 cf2 Q ->
  valid (guard (guards_agree b1 b2) P)
    (Conditional b1 ct1 cf1) (Conditional b2 ct2 cf2) Q.
Proof.
move => b1 b2 ct1 cf1 ct2 cf2 P Q ap aq vt vf.
apply: (@conditional_four_way_statement b1 b2 ct1 cf1 ct2 cf2
  (guard (guards_agree b1 b2) P) Q
  (guard_admissible_statement _ ap) aq).
move => i j;
  case: i;
  case: j.
- have e : guard (branch_guard b1 b2 true true)
    (guard (guards_agree b1 b2) P) = guard (guards_active b1 b2) P.
    apply/funext => st;
    rewrite /guard /branch_guard /guards_agree /guards_active /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: vt.
- have e : guard (branch_guard b1 b2 true false)
    (guard (guards_agree b1 b2) P) = guard (fun _ => false) P.
    apply/funext => st;
    rewrite /guard /branch_guard /guards_agree /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: false_guard_valid ap aq vt.1 vf.2.1.
- have e : guard (branch_guard b1 b2 false true)
    (guard (guards_agree b1 b2) P) = guard (fun _ => false) P.
    apply/funext => st;
    rewrite /guard /branch_guard /guards_agree /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: false_guard_valid ap aq vf.1 vt.2.1.
- have e : guard (branch_guard b1 b2 false false)
    (guard (guards_agree b1 b2) P) = guard (guards_exit b1 b2) P.
    apply/funext => st;
    rewrite /guard /branch_guard /guards_agree /guards_exit /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: vf.
Qed.

(* ProductBackwardRules *)

Lemma product_backward_statement :
  forall c1 c2 B,
  ast c1 -> ast c2 -> relational_test_bounded B ->
  valid (backward c1 c2 B) c1 c2 (assertion.embed B).
Proof.
move => c1 c2 B ac1 ac2 bb.
split;
  first exact: ac1.
split;
  first exact: ac2.
split;
  first exact: (admissible_bounded_statement (@joint_wp_bounded c1 c2 B bb)).
split;
  first exact: admissible_bounded_statement bb.
move => g ng;
  exists (joint_run c1 c2 g).
split;
  first (apply: exact_is_partial; exact: (@joint_run_witness_statement c1 c2 g ac1 ac2 ng)).
by rewrite - (@joint_wp_duality_statement c1 c2 B g bb ng.1).
Qed.

Lemma one_sided_left_statement :
  forall c B,
  ast c -> relational_test_bounded B -> valid (backward c Skip B) c Skip (assertion.embed B).
Proof.
move => c B ac bb;
  exact: (@product_backward_statement c Skip B ac (@skip_ast) bb).
Qed.

Lemma one_sided_right_statement :
  forall c B,
  ast c -> relational_test_bounded B -> valid (backward Skip c B) Skip c (assertion.embed B).
Proof.
move => c B ac bb;
  exact: (@product_backward_statement Skip c B (@skip_ast) ac bb).
Qed.

(* PrimitiveRules *)

Lemma assign_left_statement :
  forall t (x : cvar t) e B,
  relational_test_bounded B ->
  valid (backward (Assign x e) Skip B) (Assign x e) Skip (assertion.embed B).
Proof.
move => t x e B bb;
  exact: (@one_sided_left_statement _ B (@assign_ast t x e) bb).
Qed.

Lemma assign_right_statement :
  forall t (x : cvar t) e B,
  relational_test_bounded B ->
  valid (backward Skip (Assign x e) B) Skip (Assign x e) (assertion.embed B).
Proof.
move => t x e B bb;
  exact: (@one_sided_right_statement _ B (@assign_ast t x e) bb).
Qed.

Lemma random_left_statement :
  forall t (x : cvar t) p B,
  relational_test_bounded B ->
  valid (backward (Random x p) Skip B) (Random x p) Skip (assertion.embed B).
Proof.
move => t x p B bb;
  exact: (@one_sided_left_statement _ B (@random_ast t x p) bb).
Qed.

Lemma random_right_statement :
  forall t (x : cvar t) p B,
  relational_test_bounded B ->
  valid (backward Skip (Random x p) B) Skip (Random x p) (assertion.embed B).
Proof.
move => t x p B bb;
  exact: (@one_sided_right_statement _ B (@random_ast t x p) bb).
Qed.

Lemma initialize_left_statement :
  forall u (q : wf_qreg u) phi B,
  relational_test_bounded B ->
  valid (backward (Initialize q phi) Skip B) (Initialize q phi) Skip (assertion.embed B).
Proof.
move => t q phi B bb;
  exact: (@one_sided_left_statement _ B (@initialize_ast t q phi) bb).
Qed.

Lemma initialize_right_statement :
  forall u (q : wf_qreg u) phi B,
  relational_test_bounded B ->
  valid (backward Skip (Initialize q phi) B) Skip (Initialize q phi) (assertion.embed B).
Proof.
move => t q phi B bb;
  exact: (@one_sided_right_statement _ B (@initialize_ast t q phi) bb).
Qed.

Lemma unitary_left_statement :
  forall u (q : wf_qreg u) U B,
  relational_test_bounded B ->
  valid (backward (Unitary q U) Skip B) (Unitary q U) Skip (assertion.embed B).
Proof.
move => t q U B bb;
  exact: (@one_sided_left_statement _ B (@unitary_ast t q U) bb).
Qed.

Lemma unitary_right_statement :
  forall u (q : wf_qreg u) U B,
  relational_test_bounded B ->
  valid (backward Skip (Unitary q U) B) Skip (Unitary q U) (assertion.embed B).
Proof.
move => t q U B bb;
  exact: (@one_sided_right_statement _ B (@unitary_ast t q U) bb).
Qed.

Lemma measure_left_statement :
  forall t u
  (x : cvar (QType t)) (q : wf_qreg u) M B,
  relational_test_bounded B ->
  valid (backward (Measure x q M) Skip B) (Measure x q M) Skip (assertion.embed B).
Proof.
move => t u x q M B bb;
  exact: (@one_sided_left_statement _ B (@measure_ast t u x q M) bb).
Qed.

Lemma measure_right_statement :
  forall t u
  (x : cvar (QType t)) (q : wf_qreg u) M B,
  relational_test_bounded B ->
  valid (backward Skip (Measure x q M) B) Skip (Measure x q M) (assertion.embed B).
Proof.
move => t u x q M B bb;
  exact: (@one_sided_right_statement _ B (@measure_ast t u x q M) bb).
Qed.

Lemma assign_pair_statement :
  forall t u
  (x : cvar t) e (y : cvar u) f B,
  relational_test_bounded B -> valid
    (backward (Assign x e) (Assign y f) B) (Assign x e) (Assign y f) (assertion.embed B).
Proof.
move => t u x e y f B bb;
  exact: (@product_backward_statement _ _ B (@assign_ast t x e) (@assign_ast u y f) bb).
Qed.

Lemma initialize_pair_statement :
  forall t u
  (q : wf_qreg t) phi (r : wf_qreg u) psi B,
  relational_test_bounded B -> valid
    (backward (Initialize q phi) (Initialize r psi) B)
    (Initialize q phi) (Initialize r psi) (assertion.embed B).
Proof.
move => t u q phi r psi B bb;
  exact: (@product_backward_statement _ _ B (@initialize_ast t q phi) (@initialize_ast u r psi) bb).
Qed.

Lemma unitary_pair_statement :
  forall t u
  (q : wf_qreg t) U (r : wf_qreg u) V B,
  relational_test_bounded B -> valid
    (backward (Unitary q U) (Unitary r V) B)
    (Unitary q U) (Unitary r V) (assertion.embed B).
Proof.
move => t u q U r V B bb;
  exact: (@product_backward_statement _ _ B (@unitary_ast t q U) (@unitary_ast u r V) bb).
Qed.

Lemma measure_pair_independent_statement :
  forall t u v w
  (x : cvar (QType t)) (q : wf_qreg u) M
  (y : cvar (QType v)) (r : wf_qreg w) N B,
  relational_test_bounded B -> valid
    (backward (Measure x q M) (Measure y r N) B)
    (Measure x q M) (Measure y r N) (assertion.embed B).
Proof.
move => t u v w x q M y r N B bb;
  exact: (@product_backward_statement _ _ B (@measure_ast t u x q M) (@measure_ast v w y r N) bb).
Qed.

(* SequenceRules *)

Lemma sequence_statement :
  forall P Q T c1 c2 d1 d2,
  valid P c1 c2 Q -> valid Q d1 d2 T ->
  valid P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => P Q T c1 c2 d1 d2 [ac1 [ac2 [ap [aq vp]]]]
  [ad1 [ad2 [_ [admT wp]]]].
have [_ [_ v]] := proj2 (ast_exact_primary_statement ap aq ac1 ac2) (conj ap (conj aq vp)).
have [_ [_ w]] := proj2 (ast_exact_primary_statement aq admT ad1 ad2) (conj aq (conj admT wp)).
split;
  first exact: ast_sequence ac1 ad1.
split;
  first exact: ast_sequence ac2 ad2.
split;
  first exact: ap.
split;
  first exact: admT.
move => g ng;
  have [mid [em cm]] := v g ng.
have nm := @exact_witness_normalized c1 c2 g mid ac1 ac2 ng em.
have [out [eo co]] := w mid nm.
exists out;
  split;
  last exact: le_trans co cm.
apply: exact_is_partial;
  exact: (compose_witness ng.1 em eo).
Qed.

(* SymmetryProof *)

Section SymmetryRule.

Let H := Hq.
Let HK := Hjoint.
Lemma symmetry_statement :
  forall P Q c1 c2,
  valid P c1 c2 Q <-> valid (swap_assertion P) c2 c1 (swap_assertion Q).
Proof.
move => P Q c1 c2;
  split;
  first exact: symmetry_forward.
move => v;
  have h := symmetry_forward v;
  by rewrite !swap_assertionK in h.
Qed.

End SymmetryRule.

(* TotalWhileOneSided *)

Lemma while_left_statement :
  forall b c Inv Q,
  nonnegative Inv -> nonnegative Q -> ast c -> ast (While b c) ->
  valid (guard (fun st => eval b st.1) Inv) c Skip Inv ->
  le Q (guard (fun st => ~~ eval b st.1) Inv) ->
  valid Inv (While b c) Skip Q.
Proof.
move => b c Inv Q ni nq ac aw vb qi.
have ai := admissible_nonnegative_statement ni.
have aq := admissible_nonnegative_statement nq.
have ask := vb.2.1.
split;
  first exact: aw.
split;
  first exact: ask.
apply: (proj1 (@ast_exact_primary_statement Inv Q (While b c) Skip ai aq aw ask)).
split;
  first exact: ai.
split;
  first exact: aq.
move => g ng.
case: (eqVneq (assertion.expect Inv g) +oo%E) => [inf|fin].
- exists (joint_run (While b c) Skip g);
    split.
  + exact: (@joint_run_witness_statement _ _ g aw ask ng).
  + change (assertion.expect Q (joint_run (While b c) Skip g) <= assertion.expect Inv g)%E;
      by rewrite inf leey.
- have good : @exitCutConstruction_loop_good Inv g.
    split;
    first exact: ng.1.
    by rewrite lt_def fin leey.
  pose active := fun st : store * store => esem b st.1.
  pose out := @exitCutConstruction_loop_limit c Skip active Inv ni vb g good.
  have ew : exact_witness (While b c) Skip g out :=
    @left_limit_exact b c Inv ni vb g good aw.
  exists out;
    split;
    first exact: ew.
  change (assertion.expect Q out <= assertion.expect Inv g)%E.
  have qc := @expect_mono_statement _ Hjoint Q (guard (fun st => ~~esem b st.1) Inv) out
    aq (@guard_admissible_statement [the countType of (store * store)%type] Hjoint (fun st => ~~esem b st.1) Inv ai) ew.2.2.1 qi.
  exact: le_trans qc (@exitCutConstruction_loop_limit_cost c Skip active Inv ni vb g good).
Qed.

Lemma while_right_statement :
  forall b c Inv Q,
  nonnegative Inv -> nonnegative Q -> ast c -> ast (While b c) ->
  valid (guard (fun st => eval b st.2) Inv) Skip c Inv ->
  le Q (guard (fun st => ~~ eval b st.2) Inv) ->
  valid Inv Skip (While b c) Q.
Proof.
move => b c Inv Q ni nq ac aw vb qi.
have ai := admissible_nonnegative_statement ni.
have aq := admissible_nonnegative_statement nq.
have ask := vb.1.
split;
  first exact: ask.
split;
  first exact: aw.
apply: (proj1 (@ast_exact_primary_statement Inv Q Skip (While b c) ai aq ask aw)).
split;
  first exact: ai.
split;
  first exact: aq.
move => g ng.
case: (eqVneq (assertion.expect Inv g) +oo%E) => [inf|fin].
- exists (joint_run Skip (While b c) g);
    split.
  + exact: (@joint_run_witness_statement _ _ g ask aw ng).
  + change (assertion.expect Q (joint_run Skip (While b c) g) <= assertion.expect Inv g)%E;
      by rewrite inf leey.
- have good : @exitCutConstruction_loop_good Inv g.
    split;
    first exact: ng.1.
    by rewrite lt_def fin leey.
  pose active := fun st : store * store => esem b st.2.
  pose out := @exitCutConstruction_loop_limit Skip c active Inv ni vb g good.
  have ew : exact_witness Skip (While b c) g out :=
    @right_limit_exact b c Inv ni vb g good aw.
  exists out;
    split;
    first exact: ew.
  change (assertion.expect Q out <= assertion.expect Inv g)%E.
  have qc := @expect_mono_statement _ Hjoint Q (guard (fun st => ~~esem b st.2) Inv) out
    aq (@guard_admissible_statement [the countType of (store * store)%type] Hjoint (fun st => ~~esem b st.2) Inv ai) ew.2.2.1 qi.
  exact: le_trans qc (@exitCutConstruction_loop_limit_cost Skip c active Inv ni vb g good).
Qed.

(* TotalWhileSync *)

(* LICS 2026 Figure 6 synchronous loop, with all AST hypotheses explicit.
   Invariant nonnegativity makes exit-cost summation sound. Signed versions
   follow from the shift target only under mass preservation. *)
Lemma while_sync_statement :
  forall b1 b2 c1 c2 Inv,
  nonnegative Inv -> ast c1 -> ast c2 ->
  ast (While b1 c1) -> ast (While b2 c2) ->
  valid (guard (guards_active b1 b2) Inv) c1 c2
        (guard (guards_agree b1 b2) Inv) ->
  valid (guard (guards_agree b1 b2) Inv) (While b1 c1) (While b2 c2)
        (guard (guards_exit b1 b2) Inv).
Proof.
move => b1 b2 c1 c2 Inv ni ac1 ac2 aw1 aw2 vb.
pose a := @guards_agree b1 b2.
pose e := @guards_exit b1 b2.
have ai := admissible_nonnegative_statement ni.
split;
  first exact: aw1.
split;
  first exact: aw2.
apply: (proj1 (@ast_exact_primary_statement (guard a Inv) (guard e Inv) (While b1 c1) (While b2 c2)
  (@guard_admissible_statement [the countType of (store * store)%type] Hjoint a Inv ai)
  (@guard_admissible_statement [the countType of (store * store)%type] Hjoint e Inv ai) aw1 aw2)).
split;
  first exact: @guard_admissible_statement [the countType of (store * store)%type] Hjoint a Inv ai.
split;
  first exact: @guard_admissible_statement [the countType of (store * store)%type] Hjoint e Inv ai.
move => g ng.
case: (eqVneq (assertion.expect (guard a Inv) g) +oo%E) => [inf|fin].
- exists (joint_run (While b1 c1) (While b2 c2) g);
    split.
  + exact: (@joint_run_witness_statement _ _ g aw1 aw2 ng).
  + change (assertion.expect (guard e Inv) (joint_run (While b1 c1) (While b2 c2) g) <= assertion.expect (guard a Inv) g)%E;
      by rewrite inf leey.
- have hfin : assertion.expect (guard a Inv) g <> +oo%E.
    move => he;
    by move: fin;
    rewrite he eqxx.
  have supp := @guard_finite_support_statement _ Hjoint a Inv g ai ng.1 hfin.
  have ge := @guard_expect_statement _ Hjoint a Inv g ai ng.1 supp.
  have good : @synchronousLoopConstruction_loop_good b1 b2 Inv g.
    split;
    first exact: ng.1.
    split;
    first exact: supp.
    by rewrite - ge lt_def fin leey.
  pose out := @synchronousLoopConstruction_loop_limit b1 b2 c1 c2 Inv ni vb g good.
  exists out;
    split.
  + have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
    split;
      first exact: (@run_preserves_state_statement _ _ wl).
    split;
      first exact: (@run_preserves_state_statement _ _ wr).
    split;
      first exact: @synchronousLoopConstruction_loop_limit_wf b1 b2 c1 c2 Inv ni vb g good.
    exact: @loop_limit_marginals b1 b2 c1 c2 Inv ni vb g good.
  + change (assertion.expect (guard e Inv) out <= assertion.expect (guard a Inv) g)%E.
    rewrite ge;
      exact: @synchronousLoopConstruction_loop_limit_cost b1 b2 c1 c2 Inv ni vb g good.
Qed.

Lemma while_sync_lower_bounded_statement :
  forall b1 b2 c1 c2 Inv,
  admissible Inv -> ast c1 -> ast c2 ->
  ast (While b1 c1) -> ast (While b2 c2) ->
  valid (guard (guards_active b1 b2) Inv) c1 c2
        (guard (guards_agree b1 b2) Inv) ->
  valid (guard (guards_agree b1 b2) Inv) (While b1 c1) (While b2 c2)
        (guard (guards_exit b1 b2) Inv).
Proof.
move => b1 b2 c1 c2 Inv ai ac1 ac2 aw1 aw2 vb.
pose r := - chosen_lower_bound Inv.
have nr : nonnegative (shift r Inv) := shift_to_nonnegative ai.
have vs := @guarded_valid_shift Inv _ _ c1 c2 r ai vb.
have vw := @while_sync_statement b1 b2 c1 c2 (shift r Inv) nr ac1 ac2 aw1 aw2 vs.
exact: (proj2 (@guarded_valid_shift_iff Inv _ _ _ _ r ai)) vw.
Qed.

Section Sampling.

(* Sampling needs the scalar and Hilbert-space parsing scopes locally. *)
Local Open Scope complex_scope.
Local Open Scope hspace_scope.

Local Lemma filtered_summable (I : choiceType) (f : I -> C) (P : I -> Prop) :
  summable f -> summable (fun i => if pselect (P i) then f i else 0).
Proof.
move => /summableW [M bound]; apply/summableW; exists M => S.
apply: (le_trans _ (bound S)); apply: ler_sum => i _.
change (`|if pselect (P (val i)) then f (val i) else 0| <= `|f (val i)|).
by case: (pselect (P (val i))) => hp; rewrite ?normr0 // normr_ge0.
Qed.

Local Lemma singleton_fibre_sum (I : choiceType) (T : Type)
    (f : I -> T) (b : T -> C) v :
  injective f -> (b v != 0 -> exists i, f i = v) ->
  sum (fun i => if pselect (f i = v) then b (f i) else 0) = b v.
Proof.
move => inj covers; case: (pselect (exists k, f k = v)) => [[k <- ] | absent].
- rewrite -[RHS](@sunit_sum _ _ k).
  apply: eq_sum => i; rewrite /sunit_def.
  case: (pselect (f i = f k)) => [e | ne] /=.
  + by rewrite (inj _ _ e) eqxx.
  + by apply: esym; rewrite ifF //; apply/negP => /eqP e; exact: ne (congr1 f e).
- have bv : b v = 0.
    apply/eqP/negPn/negP => nz; exact: absent (covers nz).
  rewrite bv -[RHS](@summable_sum_cst0 I _ _).
  apply: eq_sum => i; case: (pselect (f i = v)) => // e; exfalso; apply: absent; by exists i.
Qed.

Section SamplingLawBridge.

Variables (t u : cType) (x : cvar t) (y : cvar u).
Variables (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)).
Variables (I J : countType) (vl : I -> eval_ctype t) (vr : J -> eval_ctype u).
Local Notation wf := (@sample_coupling_wf t u p q I J vl vr).
Local Notation law := (sampling_pushforward_law t u p q I J vl vr).

Lemma legacy_sample_marginals k : wf k -> law k.
Proof.
move => [il [ir rows]] s r.
have [pos [sk [coversl [coversr [margl margr]]]]] := rows s r.
split => //; split => //; split => v.
- rewrite (sum_curry (filtered_summable (fun o : I * J => vl o.1 = v) sk)).
  transitivity (sum (fun i => if pselect (vl i = v) then esem p s (vl i) else 0)).
  + apply: eq_sum => i /=; case: (pselect (vl i = v)) => e; [exact: margl | exact: summable_sum0].
  + exact: singleton_fibre_sum il (coversl v).
- rewrite (sum_curry_swap (filtered_summable (fun o : I * J => vr o.2 = v) sk)).
  transitivity (sum (fun j => if pselect (vr j = v) then esem q r (vr j) else 0)).
  + apply: eq_sum => j /=; case: (pselect (vr j = v)) => e; [exact: margr | exact: summable_sum0].
  + exact: singleton_fibre_sum ir (coversr v).
Qed.

End SamplingLawBridge.

(* Grouping by a map preserves total weight even when its fibers have many
   elements. The carrier of the target distribution only needs choice. *)
Lemma normalized_pushforward_row (O V : choiceType) (f : O -> V)
    (w : O -> hermitian.C) (mu : NDistr V) :
  summable w ->
  (forall v, sum (fun o => if pselect (f o = v) then w o else 0) = mu v) ->
  sum w = 1.
Proof.
move => sw law.
pose row := Summable.build sw.
have h : sdlet_def f row = mu.
  apply/funext => v; rewrite /sdlet_def -law.
  apply: eq_sum => o; rewrite /sunit_def.
  by case: eqP => [ -> |neq]; case: pselect => // eq; exfalso; apply: neq; symmetry.
change (sum row = 1).
by rewrite -(sdlet_sum f row) h ndistr_sum.
Qed.

Lemma sampled_rows_are_normalized t u
    (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u))
    (O1 O2 : countType) (vl : O1 -> eval_ctype t) (vr : O2 -> eval_ctype u)
    kappa : sampling_pushforward_law t u p q O1 O2 vl vr kappa ->
    forall s r, normalized_weights (kappa s r).
Proof.
move => laws s r; have [pos [sm [hl _]]] := laws s r.
split => //; split => //.
exact: (@normalized_pushforward_row [the choiceType of (O1 * O2)%type] _
  (fun ij => vl ij.1) (kappa s r) (esem p s) sm hl).
Qed.

(* SamplingKernel *)

Section SamplingKernel.

Let H := Hq.
Let HK := Hjoint.
Variables (t u : cType)(x : cvar t)(y : cvar u).
Variables (p : (expr_ (NDistr (eval_ctype t))))(q : (expr_ (NDistr (eval_ctype u)))).
Variables (O1 O2 : countType)(vl : O1 -> eval_ctype t)(vr : O2 -> eval_ctype u).
Variable kappa : sample_coupling O1 O2.
Hypothesis wk : (fun p q vl vr => sampling_pushforward_law t u p q O1 O2 vl vr) p q vl vr kappa.
Definition weight_summable (st : S * S) : {summable (O1 * O2)%type -> C} :=
  Summable.build((wk st.1 st.2).2.1).
Lemma weight_positive (st : S * S)vw : 0 <= weight_summable st vw.
Proof.
exact: (wk st.1 st.2).1.
Qed.

Lemma weight_bound (st : S * S) : `|sum (weight_summable st)| <= 1.
Proof.
by rewrite /weight_summable/= ((sampled_rows_are_normalized wk st.1 st.2).2.2) normr1.
Qed.

Definition weights (st : S * S) : Distr (O1 * O2)%type := VDistr.build(weight_positive st)(weight_bound st).
Definition sample_row (st : S * S) : {vdistr (S * S)%type -> 'SO(HK)} :=
  sdlet_vdistr (fun vw => sample_update x y vl vr vw st)(sdistr HK (weights st)).
Definition sample_kernel : semType (S * S)%type (S * S)%type HK HK := SemType sample_row.
Lemma sample_rowE (st uv : S * S) : sample_kernel st uv =
  sum (fun vw : O1 * O2 => if uv == sample_update x y vl vr vw st
  then kappa st.1 st.2 vw *: (\:1 : 'SO(HK)) else 0).
Proof.
by [].
Qed.

Lemma sample_row_tp st : sum (sample_kernel st) \is tpmap.
Proof.
rewrite /sample_kernel/= /sample_row /sdlet_vdistr sdlet_sum /sdistr sdistr_sum.
have e : sum (weights st) = 1.
  change (sum (kappa st.1 st.2) = 1);
  exact: (sampled_rows_are_normalized wk st.1 st.2).2.2.
rewrite e scale1r;
  exact: is_tpmap.
Qed.

End SamplingKernel.

(* SamplingCost *)

Lemma block_scale_nonnegative (H : chsType)(r : R)(A : block H) :
  0 <= r -> block_nonnegative A -> block_nonnegative (block_scale r A).
Proof.
move => r0 pa;
  split.
- have ap : admissible (fun _ : unit => A) by apply: admissible_nonnegative_statement;
    split => i;
    exact: pa.1 || exact: pa.2.
  exact: (scale_admissible_statement r0 ap).1 tt.
- rewrite /block_scale;
    case: ifP => rz.
  + by rewrite /block_lower_bound /compressed /block_zero /block_embed /domain /finite_part/= rmorph0 scale0r comp_lfun0r comp_lfun0l.
  + move: pa.2;
      rewrite /block_lower_bound /compressed /domain /finite_part/= rmorph0 scale0r => p0.
    rewrite - comp_lfunZr - comp_lfunZl.
    rewrite - psdlfE;
      apply: psdlfZ;
      first by rewrite ler0c.
    by rewrite psdlfE.
Qed.

Section SamplingCost.

Let H := Hq.
Let HK := Hjoint.
Variables (t u : cType)(x : cvar t)(y : cvar u).
Variables (p : (expr_ (NDistr (eval_ctype t))))(q : (expr_ (NDistr (eval_ctype u)))).
Variables (O1 O2 : countType)(vl : O1 -> eval_ctype t)(vr : O2 -> eval_ctype u).
Variable kappa : sample_coupling O1 O2.
Hypothesis wk : (fun p q vl vr => sampling_pushforward_law t u p q O1 O2 vl vr) p q vl vr kappa.
Let K := @sample_kernel t u x y p q O1 O2 vl vr kappa wk.
Let upd := @sample_update t u x y O1 O2 vl vr.
Lemma row_components_summable (st uv : S * S)(rho : 'End(HK)) :
  summable (fun vw : O1 * O2 => if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK))).
Proof.
have ss : summable (fun vw : O1 * O2 => kappa st.1 st.2 vw *: rho).
  have[M M0 Mb] := summable_bounded (Summable.build((wk st.1 st.2).2.1)).
  apply/summableW;
  exists(M * `|rho|) => F.
  rewrite /psum;
  under eq_bigr do rewrite /normf normrZ.
  rewrite - mulr_suml;
  apply: ler_wpM2r;
  first exact: normr_ge0.
  exact: Mb.
exact: (mask_summable (Summable.build ss)(fun vw => uv == upd vw st)).
Qed.

Lemma row_apply st uv rho :
  K st uv rho = sum (fun vw : O1 * O2 => if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK))).
Proof.
rewrite /K sample_rowE.
have ss := mask_summable (sdistr HK (@weights t u p q O1 O2 vl vr kappa wk st))(fun vw => uv == upd vw st).
rewrite (sum_summable_soE rho (norm_bounded_cvg ss)).
apply: eq_sum => vw;
  case: ifP => _;
  by rewrite ?soE.
Qed.

Lemma row_components_positive (st uv : S * S)(rho : 'End(HK)) : rho \is psdlf -> forall vw : O1 * O2,
  (if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK))) \is psdlf.
Proof.
move => pr vw;
  case: ifP => _;
  [exact: psdlfZ ((wk st.1 st.2).1 vw) pr|exact: is_psdlf].
Qed.

Definition sample_positive_pre (Q : @assertion) : @assertion :=
  fun st => sum_block (fun vw => block_scale (Re (kappa st.1 st.2 vw)) (Q (upd vw st))).
Lemma pre_nonnegative Q : nonnegative (sample_positive_pre Q).
Proof.
split => st;
  exact: (sum_block_nonnegative _).1 || exact: (sum_block_nonnegative _).2.
Qed.

Lemma row_trace Q st rho : nonnegative Q -> rho \is psdlf ->
  positive_esum (fun uv => block_expect (Q uv)(K st uv rho)) =
  block_expect (sample_positive_pre Q st)rho.
Proof.
move => nq pr.
have re uv : block_expect (Q uv)(K st uv rho) = positive_esum (fun vw : O1 * O2 =>
  block_expect (Q uv)(if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK)))).
  rewrite row_apply;
  exact: block_expect_positive_sum (conj (nq.1 uv)(nq.2 uv))(row_components_positive st uv pr)(row_components_summable st uv rho).
have nn uv vw : (0 <= block_expect (Q uv)(if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK))))%E.
  exact: block_expect_nonnegative (nq.2 uv)(row_components_positive st uv pr vw).
under positive_esum_ext do rewrite re.
rewrite (positive_esum_exchange nn).
have te vw : positive_esum (fun uv => block_expect (Q uv)(if uv == upd vw st then kappa st.1 st.2 vw *: rho else (0%R : 'End(HK)))) =
  block_expect (Q (upd vw st))(kappa st.1 st.2 vw *: rho).
  transitivity (positive_esum (fun uv => if uv == upd vw st then block_expect (Q (upd vw st))(kappa st.1 st.2 vw *: rho) else 0%E)).
- apply: positive_esum_ext => uv;
    case: eqP => [ -> //|_];
    exact: block_zero_trace_statement.
- apply: positive_esum_one;
    apply: block_expect_nonnegative;
    first exact: nq.2.
    exact: psdlfZ ((wk st.1 st.2).1 vw) pr.
  under positive_esum_ext do rewrite te.
  symmetry;
    rewrite /sample_positive_pre.
  have r0 vw : 0 <= Re (kappa st.1 st.2 vw) by have h := (wk st.1 st.2).1 vw;
    move: h;
    rewrite lecE/= => /andP[_].
  rewrite (sum_block_trace_statement (fun vw => block_scale_nonnegative (r0 vw)(conj (nq.1 _)(nq.2 _)))pr).
  apply: positive_esum_ext => vw.
  rewrite (block_scale_trace_statement (r0 vw)(nq.1 _ )pr).
  have e : (Re (kappa st.1 st.2 vw))%:C = kappa st.1 st.2 vw by exact: RRe_real (ger0_real ((wk st.1 st.2).1 vw)).
  by rewrite - e block_expect_state_scale.
Qed.

Lemma sample_pairing Q g (wg : state_wf g) : nonnegative Q ->
  assertion.expect Q (apply K (state_of_wf wg)) =
  assertion.expect (sample_positive_pre Q) g.
Proof.
move => nq;
  rewrite (expect_nonnegative_sum nq (vdistr_state_wf (apply K (state_of_wf wg))))
  (expect_nonnegative_sum (pre_nonnegative Q)wg).
have he uv : block_expect (Q uv)(apply K (state_of_wf wg)uv) =
  positive_esum (fun st => block_expect (Q uv)(K st uv (g st))).
  rewrite applyE;
  apply: block_expect_positive_sum.
- exact: conj (nq.1 uv)(nq.2 uv).
- move => st;
    rewrite psdlfE;
    exact: (@branch_positive _ _ HK K (state_of_wf wg)st uv).
- exact: (@columns_summable _ _ HK K (state_of_wf wg)uv).
  under positive_esum_ext do rewrite he.
  have nn uv st : (0 <= block_expect (Q uv)(K st uv (g st)))%E.
  apply: block_expect_nonnegative;
    first exact: nq.2.
  rewrite psdlfE;
    exact: (@branch_positive _ _ HK K (state_of_wf wg)st uv).
  rewrite (positive_esum_exchange nn);
    apply: positive_esum_ext => st.
  exact: row_trace nq (wg.1 st).
Qed.

End SamplingCost.

(* SamplingRowMarginals *)

Section SamplingRowMarginals.

Let H := Hq.
Let HK := Hjoint.
Variables (t u : cType)(x : cvar t)(y : cvar u).
Variables (p : (expr_ (NDistr (eval_ctype t))))(q : (expr_ (NDistr (eval_ctype u)))).
Variables (O1 O2 : countType)(vl : O1 -> eval_ctype t)(vr : O2 -> eval_ctype u).
Variable kappa : sample_coupling O1 O2.
Hypothesis wk : (fun p q vl vr => sampling_pushforward_law t u p q O1 O2 vl vr) p q vl vr kappa.
Let k := @sample_kernel t u x y p q O1 O2 vl vr kappa wk.
Let update := @sample_update t u x y O1 O2 vl vr.
Lemma pushed_scalar_sum (T V W : choiceType) (f : T -> V) (g : V -> W)
    (w : {summable T -> C}) (mu : V -> C) (r : W) :
    (forall v, sum (fun o => if pselect (f o = v) then w o else 0) = mu v) ->
  sum (fun o => if r == g (f o) then w o else 0) =
  sum (fun v => if r == g v then mu v else 0).
Proof.
move => law.
have eqmu : sdlet_def f w = mu.
  apply/funext => v; rewrite /sdlet_def -law.
  apply: eq_sum => o; rewrite /sunit_def.
  by case: eqP => [ -> | ne]; case: pselect => // e; exfalso; apply: ne; symmetry.
have push := @push_comp T V W _ f g w r.
transitivity (sdlet_def (fun o => g (f o)) w r); first by [].
transitivity (sdlet_def g (Summable.build (push_summable f w)) r); first exact: esym push.
change (sum (fun v => if r == g v then sdlet_def f w v else 0) = sum (fun v => if r == g v then mu v else 0)).
by rewrite eqmu.
Qed.

Lemma sample_left_operator_row (st : S * S)(r : S) :
  sum (fun s => k st (r, s)) =
  sum (fun v => if r == (st.1.[x <- v])%M then
    esem p st.1 v *: (\:1 : 'SO(HK)) else 0).
Proof.
pose a := sdistr HK (@weights t u p q O1 O2 vl vr kappa wk st).
pose route := fun vw => update vw st.
have ep := @push_fst S S _ (Summable.build (vdistr_summable (k st))) r.
change (sdlet_def fst (Summable.build (vdistr_summable (k st))) r =
  sum (fun s => k st (r, s))) in ep.
rewrite -ep.
have ck uv : k st uv = sdlet_def route a uv by [].
change (sum (fun uv : S * S => if r == uv.1 then k st uv else 0) =
  sum (fun v => if r == (st.1.[x <- v])%M then esem p st.1 v *: (\:1 : 'SO(HK)) else 0)).
under [LHS]eq_sum do rewrite ck.
change (sdlet_def fst (Summable.build (push_summable route a)) r =
  sum (fun v => if r == (st.1.[x <- v])%M then esem p st.1 v *: (\:1 : 'SO(HK)) else 0)).
rewrite push_comp.
rewrite /sdlet_def /sunit_def /route /update /=.
rewrite !masked_identity_sum; try exact: vdistr_summable.
congr (_ *: _).
exact:
  (@pushed_scalar_sum _ _ S (fun vw : O1 * O2 => vl vw.1)
    (fun v => (st.1.[x <- v])%M) (@weight_summable t u p q O1 O2 vl vr kappa wk st)
    (esem p st.1) r (wk st.1 st.2).2.2.1).
Qed.

Lemma sample_right_operator_row (st : S * S)(r : S) :
  sum (fun s => k st (s, r)) =
  sum (fun v => if r == (st.2.[y <- v])%M then
    esem q st.2 v *: (\:1 : 'SO(HK)) else 0).
Proof.
pose a := sdistr HK (@weights t u p q O1 O2 vl vr kappa wk st).
pose route := fun vw => update vw st.
have ep := @push_snd S S _ (Summable.build (vdistr_summable (k st))) r.
change (sdlet_def snd (Summable.build (vdistr_summable (k st))) r =
  sum (fun s => k st (s, r))) in ep.
rewrite -ep.
have ck uv : k st uv = sdlet_def route a uv by [].
change (sum (fun uv : S * S => if r == uv.2 then k st uv else 0) =
  sum (fun v => if r == (st.2.[y <- v])%M then esem q st.2 v *: (\:1 : 'SO(HK)) else 0)).
under [LHS]eq_sum do rewrite ck.
change (sdlet_def snd (Summable.build (push_summable route a)) r =
  sum (fun v => if r == (st.2.[y <- v])%M then esem q st.2 v *: (\:1 : 'SO(HK)) else 0)).
rewrite push_comp.
rewrite /sdlet_def /sunit_def /route /update /=.
rewrite !masked_identity_sum; try exact: vdistr_summable.
congr (_ *: _).
exact:
  (@pushed_scalar_sum _ _ S (fun vw : O1 * O2 => vr vw.2)
    (fun v => (st.2.[y <- v])%M) (@weight_summable t u p q O1 O2 vl vr kappa wk st)
    (esem q st.2) r (wk st.1 st.2).2.2.2).
Qed.

Lemma sample_left_row (st : S * S) (r : S) (rho : 'End(HK)) :
  sum (fun s => @ptracef2 H H H HK HK (k st (r, s) rho)) =
  (denote (Random x p) st.1 r) (@ptracef2 H H H HK HK rho).
Proof.
have inj : injective (fun s : S => (r, s)) by move => i j [].
have ss := summable_injective_restrict inj (vdistr_summable (k st)).
have lf : linear (fun T : 'SO(HK) => @ptracef2 H H H HK HK (T rho)).
  move => a A B; rewrite add_soE scale_soE.
  exact: (@ptracef2_linear H H H HK HK a (A rho) (B rho)).
rewrite - (cvg_linearP_sum lf (norm_bounded_cvg ss)) sample_left_operator_row native_randomE.
rewrite !masked_identity_sum; try exact: vdistr_summable.
by rewrite !soE linearZ.
Qed.

Lemma sample_right_row (st : S * S) (r : S) (rho : 'End(HK)) :
  sum (fun s => @ptracef1 H H H HK HK (k st (s, r) rho)) =
  (denote (Random y q) st.2 r) (@ptracef1 H H H HK HK rho).
Proof.
have inj : injective (fun s : S => (s, r)) by move => i j [].
have ss := summable_injective_restrict inj (vdistr_summable (k st)).
have lf : linear (fun T : 'SO(HK) => @ptracef1 H H H HK HK (T rho)).
  move => a A B; rewrite add_soE scale_soE.
  exact: (@ptracef1_linear H H H HK HK a (A rho) (B rho)).
rewrite - (cvg_linearP_sum lf (norm_bounded_cvg ss)) sample_right_operator_row native_randomE.
rewrite !masked_identity_sum; try exact: vdistr_summable.
by rewrite !soE linearZ.
Qed.

End SamplingRowMarginals.

Section SignedSampling.

Variables (t u : cType) (x : cvar t) (y : cvar u).
Variables (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)).
Variables (O1 O2 : countType) (vl : O1 -> eval_ctype t) (vr : O2 -> eval_ctype u).
Local Notation pre := (@sample_pre t u x y O1 O2 vl vr).
Local Notation upd := (@sample_update t u x y O1 O2 vl vr).
Local Notation law := (sampling_pushforward_law t u p q O1 O2 vl vr).

(* Normalization follows from the marginals and support coverage of the two
   normalized expressions. It is a proof target, not a premise on kappa. *)
Lemma sample_coupling_normalized_statement :
  forall kappa,
  (@sample_coupling_wf t u p q O1 O2 vl vr) kappa -> forall s r, normalized_weights (kappa s r).
Proof.
move => k wk; exact: sampled_rows_are_normalized (legacy_sample_marginals wk).
Qed.

Lemma pushforward_pre_admissible k Q : law k -> admissible Q -> admissible (pre k Q).
Proof.
move => wk aq.
have rows st : block_wf (pre k Q st) /\ block_lower_bound (pre k Q st) (chosen_lower_bound Q).
  apply: weighted_block_mean_lower_bound_statement.
  - exact: (sampled_rows_are_normalized wk st.1 st.2).
  - by move => o; apply: aq.1.
  - by move => o; apply: chosen_lower_boundP.
split; first by move => st; exact: (rows st).1.
by exists (chosen_lower_bound Q) => st; exact: (rows st).2.
Qed.

Lemma sample_pre_admissible_statement :
  forall kappa Q,
  (@sample_coupling_wf t u p q O1 O2 vl vr) kappa -> admissible Q -> admissible ((@sample_pre t u x y O1 O2 vl vr) kappa Q).
Proof.
move => k Q wk aq; exact: pushforward_pre_admissible (legacy_sample_marginals wk) aq.
Qed.

Lemma coupled_sampling :
  forall kappa
    (a b : (store * store)%type -> bool) Q,
  (@sampling_pushforward_law t u p q O1 O2 vl vr kappa) -> admissible Q ->
  (forall st (vw : O1 * O2), a st -> kappa st.1 st.2 vw != 0 ->
      b ((@sample_update t u x y O1 O2 vl vr) vw st)) ->
  valid_partial (guard a ((@sample_pre t u x y O1 O2 vl vr) kappa Q))
    (Random x p) (Random y q) (guard b Q).
Proof.
move => k a b Q wk aq support.
have ap := pushforward_pre_admissible wk aq.
have ag := guard_admissible_statement a ap.
have bg := guard_admissible_statement b aq.
split; first exact: ag.
split; first exact: bg.
move => g ng.
pose K := @sample_kernel t u x y p q O1 O2 vl vr k wk.
pose out := apply K (state_of_wf ng.1).
have wo : state_wf out := vdistr_state_wf out.
have [wl wr] := marginals_wf_statement ng.1.
have ec : exact_witness (Random x p) (Random y q) g out.
  split; first exact: (@run_preserves_state_statement (Random x p) _ wl).
  split; first exact: (@run_preserves_state_statement (Random y q) _ wr).
  split; first exact: wo.
  split.
  - apply: (@coupled_apply_left (@denote (Random x p)) g ng.1 K).
    move => st r rho pr; exact: (@sample_left_row t u x y p q O1 O2 vl vr k wk st r rho).
  - apply: (@coupled_apply_right (@denote (Random y q)) g ng.1 K).
    move => st r rho pr; exact: (@sample_right_row t u x y p q O1 O2 vl vr k wk st r rho).
exists out; split; first exact: exact_is_partial ec.
case Epre : (expect (guard a (pre k Q)) g == +oo%E).
  by rewrite (eqP Epre) leey.
have supp_in := @guard_finite_support_statement _ _ a (pre k Q) g ap ng.1.
have input_zero st : a st = false -> g st = 0.
  apply: supp_in.
  apply/eqP.
  change (expect (guard a (pre k Q)) g != +oo%E).
  by rewrite Epre.
have output_zero r : b r = false -> out r = 0.
  move => br; rewrite /out applyE.
  transitivity (sum (fun _ : (S * S)%type => (0 : 'End(Hjoint)))); last exact: summable_sum0.
  apply: eq_sum => st.
  change (K st r (g st) = 0).
  rewrite (@row_apply t u x y p q O1 O2 vl vr k wk).
  transitivity (sum (fun _ : (O1 * O2)%type => (0 : 'End(Hjoint)))); last exact: summable_sum0.
  apply: eq_sum => o.
  case edge : (r == upd o st); last by [].
  case oa : (a st); last by rewrite (input_zero st oa) scaler0.
  case oz : (k st.1 st.2 o == 0); first by rewrite (eqP oz) scale0r.
  have contrad := support st o oa (negbT oz).
  by rewrite -(eqP edge) br in contrad.
rewrite /expect
  (guard_expect_statement aq wo output_zero) (guard_expect_statement ap ng.1 input_zero).
pose m := chosen_lower_bound Q.
pose Q0 := shift (-m) Q.
have nq : nonnegative Q0.
  split; first exact: (shift_admissible_statement (-m) aq).1.
  have lb := @lower_bound_shift _ _ Q m (-m) (chosen_lower_boundP aq).
  by rewrite addrN in lb.
have a0 := admissible_nonnegative_statement nq.
have bk : shift m Q0 = Q.
  by apply/funext => st; rewrite /Q0 /shift block_shift_add addrN block_shift0.
pose T := @sample_positive_pre t u x y O1 O2 vl vr k Q0.
have pp : pre k Q = shift m T by [].
have nt : nonnegative T := @pre_nonnegative t u x y O1 O2 vl vr k Q0.
have wout : normalized out :=
  exact_witness_normalized (random_ast x p) (random_ast y q) ng ec.
change (assertion.expect Q out <= assertion.expect (pre k Q) g)%E.
have lhs := eq_trans (congr1 (fun P => assertion.expect P out) (esym bk))
  (@expect_shift_statement _ Hjoint m Q0 out a0 wo).
have rhs := eq_trans (congr1 (fun P => assertion.expect P g) pp)
  (@expect_shift_statement _ Hjoint m T g (admissible_nonnegative_statement nt) ng.1).
have pm : mass out = mass g := eq_trans wout.2 (esym ng.2).
have pQ : assertion.expect Q0 out = assertion.expect T g :=
  @sample_pairing t u x y p q O1 O2 vl vr k wk Q0 g ng.1 nq.
have same := congr2 (fun v r => (v + (m * r)%:E)%E) pQ pm.
have eq_cost := eq_trans lhs (eq_trans same (esym rhs)).
exact (eq_ind_r (fun v => (v <= assertion.expect (pre k Q) g)%E) (lexx _) eq_cost).
Qed.

End SignedSampling.

Section CoupledSamplingRules.

Variables (t u : cType) (x : cvar t) (y : cvar u).
Variables (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)).
Variables (O1 O2 : countType) (vl : O1 -> eval_ctype t) (vr : O2 -> eval_ctype u).

Lemma random_pair_statement :
  forall kappa Q,
  (@sample_coupling_wf t u p q O1 O2 vl vr) kappa -> admissible Q ->
  valid ((@sample_pre t u x y O1 O2 vl vr) kappa Q) (Random x p) (Random y q) Q.
Proof.
move => k Q wk aq.
have pair := @coupled_sampling t u x y p q O1 O2 vl vr
  k (fun _ => true) (fun _ => true) Q (legacy_sample_marginals wk) aq.
have hp : valid_partial (sample_pre x y vl vr k Q) (Random x p) (Random y q) Q.
  apply: pair; by [].
exact: (conj (random_ast x p) (conj (random_ast y q) hp)).
Qed.

Lemma sample_support_statement :
  forall kappa g Q,
  (@sample_coupling_wf t u p q O1 O2 vl vr) kappa -> admissible Q ->
  valid (guard ((@sample_support_pre t u x y O1 O2 vl vr) kappa g) ((@sample_pre t u x y O1 O2 vl vr) kappa Q))
        (Random x p) (Random y q) (guard g Q).
Proof.
move => k g Q wk aq.
split; first exact: random_ast.
split; first exact: random_ast.
apply: (@coupled_sampling t u x y p q O1 O2 vl vr
  k _ g Q (legacy_sample_marginals wk) aq).
move => st o; rewrite /sample_support_pre.
by case: pselect => // support _ nz; exact: support o nz.
Qed.

(* User-supplied support overapproximation xi matches Figure 6 literally. *)
Lemma sample_support_overapprox_statement :
  forall kappa
    (xi : store -> store -> (O1 * O2)%type -> Prop)
    (g : (store * store)%type -> bool) Q,
  (@sample_coupling_wf t u p q O1 O2 vl vr) kappa -> admissible Q ->
  (forall s r vw, kappa s r vw != 0 -> xi s r vw) ->
  valid (guard
    (fun st => if pselect (forall vw, xi st.1 st.2 vw -> g ((@sample_update t u x y O1 O2 vl vr) vw st))
               then true else false) ((@sample_pre t u x y O1 O2 vl vr) kappa Q))
    (Random x p) (Random y q) (guard g Q).
Proof.
move => k xi g Q wk aq cover.
split; first exact: random_ast.
split; first exact: random_ast.
apply: (@coupled_sampling t u x y p q O1 O2 vl vr
  k _ g Q (legacy_sample_marginals wk) aq).
move => st o; case: pselect => // support _ nz.
exact: support o (cover _ _ o nz).
Qed.

End CoupledSamplingRules.

End Sampling.
