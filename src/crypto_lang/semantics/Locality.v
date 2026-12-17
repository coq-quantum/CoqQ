(**md
# Effects, permission policies and locality

ReadFrame tracks reads and writes at finite execution prefixes.
QuantumCoverage.strict_quantum relates observed quantum accesses at any
finite prefix to FullUses, the instantiated certificate and leaf permissions.
LayoutProjection.projected_branch gives the visible Kraus operator for
any selection of roots. The resulting projected_heap_laws justify the
reduced-state simulations of ExecutionLocality.
Boundary proves preservation of caller contexts for every recursive approximation.
Factors selects visible quantum factors inside paired registers.
HiddenBlocks gives the identity tensor factor on every terminating path.
*)
From HB Require Import structures.
From mathcomp Require Import boot order algebra sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets functions cardinality.
From mathcomp.analysis Require Import topology normedtype sequences.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 lfpred superop quantum
  hspace summable qreg.
From Stdlib Require Import List String Bool Arith
  ClassicalDescription ClassicalEpsilon Classical_Prop Eqdep_dec ProofIrrelevance
  FunctionalExtensionality.
From quantum.example.relational Require cqstate.
From quantum.crypto_lang Require Import permission.
From quantum.crypto_lang.semantics Require Import Execution Denotations.
From quantum.crypto_lang.semantics Require Kernels.

Import (coercions) Kernels.

Import GRing.Theory Num.Theory Order.POrderTheory HermitianTopology ExtNumTopology.
Import ListNotations.

Unset Universe Polymorphism.
Set Implicit Arguments.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.

(* Quantum locality means tensoring an operation with the identity on the
   inaccessible system. No product-state assumption is used below. *)
(* Tensor products span all operators, including entangled density operators. *)
Lemma tensor_operator_ext_linear (H R : chsType) (HR : H ⊗h R) (Z : lmodType hermitian.C)
    (f g : {linear 'End(HR) -> Z}) :
  (forall A B, f (@tensor2.tenf _ _ _ _ HR HR A B) =
    g (@tensor2.tenf _ _ _ _ HR HR A B)) -> f =1 g.
Proof.
move=> eqfg X.
rewrite [X](onb_lfun2 (tenv_onbasis HR hermeb hermeb)
  (tenv_onbasis HR hermeb hermeb)) pair_big /=.
rewrite !linear_sum /=; apply: eq_bigr=> [[[a b][c d]]] _ /=.
by rewrite !linearZ /= /tenv_fun -tenf_out eqfg.
Qed.

Lemma tensor_operator_ext (H R : chsType) (HR : H ⊗h R) (Z : lmodType hermitian.C)
    (f g : 'End(HR) -> Z) :
  linear f -> linear g ->
  (forall A B, f (@tensor2.tenf _ _ _ _ HR HR A B) =
    g (@tensor2.tenf _ _ _ _ HR HR A B)) -> f =1 g.
Proof.
move=> lf lg; rewrite (linearlfE lf) (linearlfE lg).
exact: tensor_operator_ext_linear.
Qed.

Section LocalMaps.
Variables (H K R : chsType) (HR : H ⊗h R) (KR : K ⊗h R).

Definition extend_local (E : 'SO(H, K)) : 'SO(HR, KR) :=
  tenso HR KR E \:1.

(* The reduced output depends only on the reduced input. *)
Theorem local_reduced (E : 'SO(H, K)) (rho : 'End(HR)) :
  @ptracef2 K K R KR KR (extend_local E rho) =
  E (@ptracef2 H H R HR HR rho).
Proof.
apply: (@tensor_operator_ext H R HR _
  (fun X => @ptracef2 K K R KR KR (extend_local E X))
  (fun X => E (@ptracef2 H H R HR HR X)))=> [a x y|a x y|A B].
- by rewrite !linearP.
- by rewrite !linearP.
- by rewrite /extend_local tenso_apply id_soE !ptracef2_tens linearZ.
Qed.

Corollary local_noninterference (E : 'SO(H, K)) (rho sigma : 'End(HR)) :
  @ptracef2 H H R HR HR rho = @ptracef2 H H R HR HR sigma ->
  @ptracef2 K K R KR KR (extend_local E rho) =
  @ptracef2 K K R KR KR (extend_local E sigma).
Proof.
by rewrite !local_reduced=> ->.
Qed.

(* Trace preservation is necessary here: postselected branches need not
   preserve the spectator marginal. *)
Theorem local_spectator (E : 'SO(H, K)) :
  (forall X, \Tr (E X) = \Tr X) -> forall rho : 'End(HR),
  @ptracef1 K R R KR KR (extend_local E rho) =
  @ptracef1 H R R HR HR rho.
Proof.
move=> traceE; apply: (@tensor_operator_ext H R HR _)=> [a x y|a x y|A B].
- by rewrite !linearP.
- by rewrite linearP.
- by rewrite /extend_local tenso_apply id_soE !ptracef1_tens traceE.
Qed.

Lemma extend_local_zero : extend_local (0 : 'SO(H, K)) = 0.
Proof.
exact: ten0so.
Qed.

Lemma extend_local_add (E F : 'SO(H, K)) :
  extend_local (E + F) = extend_local E + extend_local F.
Proof.
exact: tensoDl.
Qed.

Lemma extend_local_scale a (E : 'SO(H, K)) :
  extend_local (a *: E) = a *: extend_local E.
Proof.
exact: tensoZl.
Qed.

Lemma extend_local_sum (I : finType) (E : I -> 'SO(H, K)) :
  extend_local (\sum_i E i) = \sum_i extend_local (E i).
Proof.
exact: tenso_suml.
Qed.

End LocalMaps.

(* Operator equalities on entangled inputs with a finite reference. *)
Module Reference.
Import CQState CQDenotation CQProcedures CQRecursion.

Section Amplification.
Variables (H K R : chsType) (HR : H ⊗ R) (KR : K ⊗ R).

Lemma linear_extension : linear (extend_local HR KR).
Proof.
by move=> a E F; rewrite extend_local_add extend_local_scale.
Qed.

Lemma series (I : choiceType) (f : I -> 'SO(H, K)) :
  summable f -> extend_local HR KR (sum f) = sum (fun i => extend_local HR KR (f i)).
Proof.
move=> S; exact: (cqstate.cvg_linearP_sum linear_extension (norm_bounded_cvg S)).
Qed.

Lemma extension_limit f E : IncreasingLimit f E ->
  ((fun n => extend_local HR KR (f n)) @ \oo --> extend_local HR KR E)%classic.
Proof.
move=> Hf.
exact: (linear_cvgP linear_extension (stage_cvg Hf)).
Qed.

End Amplification.

Section Blocks.
Variables (x y : Metadata) (R : chsType) (XR : Space x ⊗ R) (YR : Space y ⊗ R).

Theorem command o c :
  extend_local XR YR (denote o c x y) =
  sum (fun r => extend_local XR YR (if instrument o c x r is Some b
    then channel_at y b else 0)).
Proof.
exact: series (instrument_summable o c x y).
Qed.

Theorem procedure p args views v :
  extend_local XR YR (denote_proc p args views x y v) =
  sum (fun r => extend_local XR YR (if procedure_instrument p args views x r is Some b
    then result_at y v b else 0)).
Proof.
exact: series (procedure_summable p args views x y v).
Qed.

Theorem command_limit o c :
  ((fun n => extend_local XR YR (command_kernel n o c x y)) @ \oo -->
    extend_local XR YR (denote o c x y))%classic.
Proof.
exact: extension_limit (CQRecursion.command_limit o c x y).
Qed.

Theorem procedure_limit p args views v :
  ((fun n => extend_local XR YR (procedure_kernel n p args views x y v)) @ \oo -->
    extend_local XR YR (denote_proc p args views x y v))%classic.
Proof.
exact: extension_limit (CQRecursion.procedure_limit p args views x y v).
Qed.

End Blocks.
End Reference.

Lemma extend_local_id (H R : chsType) (HR : H ⊗h R) :
  extend_local HR HR (\:1 : 'SO(H)) = \:1.
Proof.
exact: tenso11.
Qed.

Lemma extend_local_comp (H K L R : chsType)
    (HR : H ⊗h R) (KR : K ⊗h R) (LR : L ⊗h R)
    (E : 'SO(K, L)) (F : 'SO(H, K)) :
  extend_local KR LR E :o extend_local HR KR F =
  extend_local HR LR (E :o F).
Proof.
apply/superopP_ten=> A B.
by rewrite /extend_local !comp_soE !tenso_apply !id_soE comp_soE.
Qed.

(* Local and spectator operations commute on every joint operator. *)
Theorem local_spectator_commute (H R : chsType) (HR : H ⊗h R)
    (E : 'SO(H)) (F : 'SO(R)) rho :
  tenso HR HR \:1 F (extend_local HR HR E rho) =
  extend_local HR HR E (tenso HR HR \:1 F rho).
Proof.
have maps : (tenso HR HR \:1 F) :o (tenso HR HR E \:1) =
  (tenso HR HR E \:1) :o (tenso HR HR \:1 F).
  apply/superopP_ten=> A B.
  by rewrite !comp_soE !tenso_apply !id_soE.
have := congr1 (fun G : 'SO(HR) => G rho) maps.
by rewrite !comp_soE.
Qed.

(* Connect the actual QuantumStore primitive to the tensor semantics. *)
Lemma lifted_branch_local (a b : qType) (K : 'End('Ht a)) :
  formso (lift_operator (left_coords a b) K) =
  extend_local (product_space (eval_qtype a) (eval_qtype b))
    (product_space (eval_qtype a) (eval_qtype b)) (formso K).
Proof.
apply/(@superopP_ten ('Ht a) ('Ht a) ('Ht b) ('Ht b)
  (product_space (eval_qtype a) (eval_qtype b))
  (product_space (eval_qtype a) (eval_qtype b)))=> A B.
by rewrite /extend_local tenso_apply id_soE !program_tensor local_branch.
Qed.

Definition retained (a b : qType) (rho : 'End('Ht (qreg.QPair a b))) :=
  @ptracef2 _ _ _ (product_space (eval_qtype a) (eval_qtype b))
    (product_space (eval_qtype a) (eval_qtype b)) rho.

Lemma retained_trace (a b : qType) (rho : 'End('Ht (qreg.QPair a b))) :
  \Tr (@retained a b rho) = \Tr rho.
Proof.
rewrite [rho](onb_lfun2id (@t2tv2_onbasis (eval_qtype a) (eval_qtype b)))
  /retained !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=.
apply: eq_bigr=> j _.
rewrite !linearZ /=.
case: i=> x y; case: j=> u v.
rewrite /tentv_fun /=.
rewrite (@ptracef2_outp _ _ _ (product_space (eval_qtype a) (eval_qtype b))
  (product_space (eval_qtype a) (eval_qtype b))).
rewrite linearZ /= !outp_trlf tentv_dot.
by congr (_ * _); apply: mulrC.
Qed.

Lemma retained_scale (a b : qType) z (rho : 'End('Ht (qreg.QPair a b))) :
  @retained a b (z *: rho) = z *: retained rho.
Proof.
exact: linearZ.
Qed.

Theorem lifted_branch_reduced (a b : qType) (K : 'End('Ht a)) rho :
  retained (formso (lift_operator (left_coords a b) K) rho) =
  formso K (retained rho).
Proof.
rewrite lifted_branch_local /retained.
exact: (@local_reduced ('Ht a) ('Ht a) ('Ht b)
  (product_space (eval_qtype a) (eval_qtype b))
  (product_space (eval_qtype a) (eval_qtype b)) (formso K) rho).
Qed.

Theorem lifted_branch_noninterference (a b : qType) (K : 'End('Ht a)) rho sigma :
  @retained a b rho = retained sigma ->
  retained (formso (lift_operator (left_coords a b) K) rho) =
  retained (formso (lift_operator (left_coords a b) K) sigma).
Proof.
by rewrite !lifted_branch_reduced=> ->.
Qed.

Theorem lifted_branch_event (a b : qType) (K : 'End('Ht a)) rho sigma :
  @retained a b rho = retained sigma ->
  \Tr (formso (lift_operator (left_coords a b) K) rho) =
  \Tr (formso (lift_operator (left_coords a b) K) sigma).
Proof.
move=> E.
have H := @lifted_branch_noninterference a b K rho sigma E.
have := congr1 (fun x => \Tr x) H.
by rewrite !retained_trace.
Qed.

(* A selected register may itself be a projection or pair inside the
   accessible factor. Its precise basis lens supplies a finite certificate. *)
Lemma lift_nested_left (a b t : qType) (p : Coordinates a t) (K : 'End('Ht t)) :
  lift_operator (compose_coords (left_coords a b) p) K =
  tentf (lift_operator p K) (\1 : 'End('Ht b)).
Proof.
apply/tf2mxP=> [[i j] [k l]].
rewrite /lift_operator mx2tfK /= tensor_entry (@mx2tf1 (eval_qtype b))
  !mx2tfK /funf_scale1 /= /compose_coords /left_coords /= -pair_eqE /=.
by case: (i == write_basis p k (read_basis p i)); case: (j == l);
  rewrite /= ?mulr1 ?mulr0.
Qed.

Lemma nested_branch_local (a b t : qType) (p : Coordinates a t) (K : 'End('Ht t)) :
  formso (lift_operator (compose_coords (left_coords a b) p) K) =
  extend_local (product_space (eval_qtype a) (eval_qtype b))
    (product_space (eval_qtype a) (eval_qtype b)) (formso (lift_operator p K)).
Proof.
by rewrite lift_nested_left -lift_left lifted_branch_local.
Qed.

Theorem nested_branch_spectator (a b t : qType) (p : Coordinates a t)
    (K : 'End('Ht t)) (F : 'SO('Ht b)) rho :
  let P := product_space (eval_qtype a) (eval_qtype b) in
  formso (lift_operator (compose_coords (left_coords a b) p) K)
    (tenso P P \:1 F rho) =
  tenso P P \:1 F
    (formso (lift_operator (compose_coords (left_coords a b) p) K) rho).
Proof.
by move=> P; rewrite nested_branch_local local_spectator_commute.
Qed.

Theorem nested_branch_reduced (a b t : qType) (p : Coordinates a t)
    (K : 'End('Ht t)) (rho : 'End('Ht (qreg.QPair a b))) :
  @retained a b (formso (lift_operator (compose_coords (left_coords a b) p) K) rho) =
  formso (lift_operator p K) (retained rho).
Proof.
rewrite nested_branch_local /retained.
exact: (@local_reduced ('Ht a) ('Ht a) ('Ht b)
  (product_space (eval_qtype a) (eval_qtype b))
  (product_space (eval_qtype a) (eval_qtype b)) (formso (lift_operator p K)) rho).
Qed.

Corollary nested_branch_noninterference (a b t : qType) (p : Coordinates a t)
    (K : 'End('Ht t)) (rho sigma : 'End('Ht (qreg.QPair a b))) :
  @retained a b rho = retained sigma ->
  retained (formso (lift_operator (compose_coords (left_coords a b) p) K) rho) =
  retained (formso (lift_operator (compose_coords (left_coords a b) p) K) sigma).
Proof.
by rewrite !nested_branch_reduced=> ->.
Qed.

Corollary reduced_trace (a b : qType) (rho sigma : 'End('Ht (qreg.QPair a b))) :
  @retained a b rho = retained sigma -> \Tr rho = \Tr sigma.
Proof.
by move=> /(@congr1 _ _ (fun x => \Tr x)); rewrite !retained_trace.
Qed.

Lemma with_coords_at t v L (p : Coordinates (layout_type L) t) (rho : Density L)
    (action : forall w, Coordinates w t -> 'End('Ht w) -> 'End('Ht w)) :
  separatedb (regions v) -> locate v L = Some (existT _ t p) ->
  @with_coords t v (existT Density L rho) action =
  Some (existT Density L (action _ p rho)).
Proof.
move=> sep found; rewrite /with_coords sep found.
case: (@eqP qType t t)=> [e|//].
by rewrite (eq_irrelevance e erefl).
Qed.

Section ConcreteView.
Variables (r : Root) (a t : qType) (L : Layout).
Let b := layout_type L.
Let whole := (r, a) :: L.
Variables (v : View) (p : Coordinates a t).
Hypothesis separated : separatedb (regions v).
Hypothesis located : locate v whole =
  Some (existT _ t (compose_coords (left_coords a b) p)).

Lemma on_gate_local (U : 'FU('Ht t)) (rho : Density whole) :
  @on_gate t v U (existT Density whole rho) =
  Some (existT Density whole
    (extend_local (product_space (eval_qtype a) (eval_qtype b))
      (product_space (eval_qtype a) (eval_qtype b)) (formso (lift_operator p U)) rho)).
Proof.
rewrite /on_gate (with_coords_at _ _ _ separated located).
by rewrite nested_branch_local.
Qed.

Lemma on_measure_local o (M : 'QM(eval_qtype o;'Ht t)) i (rho : Density whole) :
  @on_measure t o v M i (existT Density whole rho) =
  Some (existT Density whole
    (extend_local (product_space (eval_qtype a) (eval_qtype b))
      (product_space (eval_qtype a) (eval_qtype b)) (formso (lift_operator p (M i))) rho)).
Proof.
rewrite /on_measure (with_coords_at _ _ _ separated located).
by rewrite nested_branch_local.
Qed.

Lemma on_init_local (psi : 'NS('Ht t)) (rho : Density whole) :
  @on_init t v psi (existT Density whole rho) =
  Some (existT Density whole
    (extend_local (product_space (eval_qtype a) (eval_qtype b))
      (product_space (eval_qtype a) (eval_qtype b))
      (\sum_(i : eval_qtype t) formso (lift_operator p [>psi; t2tv i<])) rho)).
Proof.
rewrite /on_init (with_coords_at _ _ _ separated located).
rewrite extend_local_sum sum_soE; congr (Some (existT Density _ _)).
by apply: eq_bigr=> i _; rewrite nested_branch_local.
Qed.

Definition head_related (h k : QStore) := exists (rho sigma : Density whole),
  h = existT Density whole rho /\ k = existT Density whole sigma /\
  @retained a b rho = retained sigma.

Lemma head_related_weight h k : head_related h k -> weight h = weight k.
Proof.
move=> [rho [sigma [-> [-> E]]]]; exact: reduced_trace E.
Qed.

Lemma head_related_scale z h k : head_related h k ->
  head_related (scale_store z h) (scale_store z k).
Proof.
move=> [rho [sigma [-> [-> E]]]].
exists (z *: rho), (z *: sigma); split=> //; split=> //.
change (@retained a b (z *: rho) = @retained a b (z *: sigma)).
by rewrite !retained_scale E.
Qed.

Lemma head_related_gate (U : 'FU('Ht t)) h k : head_related h k ->
  forall out, @on_gate t v U h = Some out ->
  exists out', @on_gate t v U k = Some out' /\ head_related out out'.
Proof.
move=> [rho [sigma [-> [-> E]]]] out.
rewrite !on_gate_local.
move=> [ <-].
eexists; split; first reflexivity.
eexists; eexists; split; first reflexivity.
split; first reflexivity.
exact: local_noninterference E.
Qed.

Lemma head_related_measure o (M : 'QM(eval_qtype o;'Ht t)) i h k : head_related h k ->
  forall out, @on_measure t o v M i h = Some out ->
  exists out', @on_measure t o v M i k = Some out' /\ head_related out out'.
Proof.
move=> [rho [sigma [-> [-> E]]]] out.
rewrite !on_measure_local.
move=> [ <-].
eexists; split; first reflexivity.
eexists; eexists; split; first reflexivity.
split; first reflexivity.
exact: local_noninterference E.
Qed.

Lemma head_related_init (psi : 'NS('Ht t)) h k : head_related h k ->
  forall out, @on_init t v psi h = Some out ->
  exists out', @on_init t v psi k = Some out' /\ head_related out out'.
Proof.
move=> [rho [sigma [-> [-> E]]]] out.
rewrite !on_init_local.
move=> [ <-].
eexists; split; first reflexivity.
eexists; eexists; split; first reflexivity.
split; first reflexivity.
exact: local_noninterference E.
Qed.

End ConcreteView.

(* Two possibly different spectator states with the same trace are related.
   The preceding theorems apply more generally to entangled inputs. *)
Lemma tensor_retained (a b : qType) (D : 'End('Ht a)) (S : 'End('Ht b)) :
  @retained a b (tentf D S) = \Tr S *: D.
Proof.
by rewrite /retained -program_tensor ptracef2_tens.
Qed.

Lemma spectator_change (a b : qType) (D : 'End('Ht a)) (S T : 'End('Ht b)) :
  \Tr S = \Tr T -> @retained a b (tentf D S) = retained (tentf D T).
Proof.
by rewrite !tensor_retained=> ->.
Qed.

(* Local lifetime changes commute with any operation on the retained tail.
   Thus the tail may include inaccessible systems and arbitrary correlations. *)
Theorem discard_naturality (A H K : chsType) (AH : A ⊗h H) (AK : A ⊗h K)
    (E : 'SO(H, K)) (rho : 'End(AH)) :
  @ptracef1 A K K AK AK (tenso AH AK \:1 E rho) =
  E (@ptracef1 A H H AH AH rho).
Proof.
apply: (@tensor_operator_ext A H AH _
  (fun X => @ptracef1 A K K AK AK (tenso AH AK \:1 E X))
  (fun X => E (@ptracef1 A H H AH AH X)))=> [a x y|a x y|X Y].
- by rewrite !linearP.
- by rewrite !linearP.
- by rewrite tenso_apply id_soE !ptracef1_tens linearZ.
Qed.

Lemma addzero_naturality (A B C : ihbFinType) (E : 'SO('Hs B, 'Hs C)) rho :
  tenso (product_space A B) (product_space A C) \:1 E (@addzero A B rho) =
  @addzero A C (E rho).
Proof.
by rewrite /addzero tenso_apply id_soE.
Qed.

Lemma discard_program_naturality (A B C : ihbFinType) (E : 'SO('Hs B, 'Hs C)) rho :
  @discard A C (tenso (product_space A B) (product_space A C) \:1 E rho) =
  E (@discard A B rho).
Proof.
exact: (@discard_naturality ('Hs A) ('Hs B) ('Hs C)
  (product_space A B) (product_space A C) E rho).
Qed.

Definition discard_so (A B : ihbFinType) : 'SO('Hs (A * B)%type, 'Hs B) :=
  SOType (vector.linfun (@ptracef1 ('Hs A) ('Hs B) ('Hs B)
    (product_space A B) (product_space A B))).

Lemma discard_soE A B rho : @discard_so A B rho = @discard A B rho.
Proof.
rewrite /discard_so /discard superopE /=.
by rewrite (linearlfE (@ptracef1_linear ('Hs A) ('Hs B) ('Hs B)
  (product_space A B) (product_space A B))) lfunE.
Qed.

Lemma product_trace (A B : ihbFinType) (X : 'End('Hs A)) (Y : 'End('Hs B)) :
  \Tr (tentf X Y) = \Tr X * \Tr Y.
Proof.
rewrite -(@trace_discard A B (tentf X Y)) /discard -program_tensor ptracef1_tens.
by rewrite linearZ.
Qed.

Lemma tensor_right_trace (A B C : ihbFinType) (E : 'SO('Hs B, 'Hs C)) :
  (forall X, \Tr (E X) = \Tr X) -> forall rho,
  \Tr (tenso (product_space A B) (product_space A C) \:1 E rho) = \Tr rho.
Proof.
move=> traceE; apply: (@tensor_operator_ext ('Hs A) ('Hs B) (product_space A B) _)
  => [a x y|a x y|X Y].
- by rewrite !linearP.
- by rewrite linearP.
- by rewrite tenso_apply id_soE !program_tensor !product_trace traceE.
Qed.

Section Projection.
Variable keep : Root -> bool.

Fixpoint observed (L : Layout) : Layout :=
  if L is (r, t) :: rest then
    if keep r then (r, t) :: observed rest else observed rest
  else [::].

Fixpoint reduction (L : Layout) :
    'SO('Ht (layout_type L), 'Ht (layout_type (observed L))).
Proof.
case: L=> [|[r t] rest].
- exact: \:1.
- rewrite /observed -/observed; case: (keep r).
  + exact: (tenso (product_space (eval_qtype t) (eval_qtype (layout_type rest)))
      (product_space (eval_qtype t) (eval_qtype (layout_type (observed rest))))
      \:1 (reduction rest)).
  + exact: (reduction rest :o discard_so (eval_qtype t) (eval_qtype (layout_type rest))).
Defined.

Definition reduced_store (h : QStore) : QStore :=
  let: existT L rho := h in existT Density (observed L) (reduction L rho).

Lemma reduction_trace L (rho : Density L) : \Tr (reduction L rho) = \Tr rho.
Proof.
elim: L rho=> [|[r t] L IH] rho.
- by rewrite /reduction id_soE.
- rewrite /reduction -/reduction /observed -/observed; case: (keep r)=> /=.
  + exact: tensor_right_trace IH rho.
  + by rewrite comp_soE discard_soE IH trace_discard.
Qed.

Lemma reduced_store_weight h : weight (reduced_store h) = weight h.
Proof.
by case: h=> L rho; rewrite /reduced_store /weight reduction_trace.
Qed.

Lemma reduced_store_scale z h : reduced_store (scale_store z h) =
  scale_store z (reduced_store h).
Proof.
by case: h=> L rho; rewrite /reduced_store /scale_store linearZ.
Qed.

Definition projected h k := projT1 h = projT1 k /\ reduced_store h = reduced_store k.

Lemma projected_trace h k : projected h k -> weight h = weight k.
Proof.
by move=> [_ E]; rewrite -(reduced_store_weight h) -(reduced_store_weight k) E.
Qed.

Lemma projected_scale z h k : projected h k ->
  projected (scale_store z h) (scale_store z k).
Proof.
move=> [L E]; split.
- clear E.
  by move: L; case: h=> ? ?; case: k=> ? ?.
- by rewrite !reduced_store_scale E.
Qed.

(* These are the actual zero-allocation and trace-out operations. *)
Lemma reduction_allocate r t L (rho : Density L) : keep r ->
  reduced_store (existT Density ((r, t) :: L) (@allocate L r t rho)) =
  existT Density ((r, t) :: observed L)
    (@allocate (observed L) r t (reduction L rho)).
Proof.
rewrite /reduced_store /reduction -/reduction /observed -/observed.
case: (keep r)=> //= _.
by rewrite /allocate addzero_naturality.
Qed.

Definition drop_head (h : QStore) : option QStore :=
  match h with
  | existT [::] _ => None
  | existT ((r, t) :: L) rho => Some (existT Density L (@release L r t rho))
  end.

Lemma reduction_release r t L (rho : Density ((r, t) :: L)) : keep r ->
  option_map reduced_store (drop_head (existT Density ((r, t) :: L) rho)) =
  drop_head (reduced_store (existT Density ((r, t) :: L) rho)).
Proof.
rewrite /drop_head /reduced_store /reduction -/reduction /observed -/observed.
case: (keep r)=> //= _.
by rewrite /release discard_program_naturality.
Qed.

Lemma projected_alloc r t h k : keep r -> projected h k ->
  forall out, alloc r t h = Some out ->
  exists out', alloc r t k = Some out' /\ projected out out'.
Proof.
move=> allowed; case: h=> L rho; case: k=> K sigma.
move=> [eqL E]; cbn in eqL; subst K.
rewrite /alloc; case: has=> // out [ <-].
eexists; split; first reflexivity.
split; first reflexivity.
rewrite !reduction_allocate //.
move: E; rewrite /reduced_store=> E.
have := congr1 (fun h => match h with existT T x =>
  existT Density ((r, t) :: T) (@allocate T r t x) end) E.
exact.
Qed.

Lemma reduction_release_discarded r t L (rho : Density ((r, t) :: L)) : ~~ keep r ->
  reduced_store (existT Density L (@release L r t rho)) =
  reduced_store (existT Density ((r, t) :: L) rho).
Proof.
rewrite /reduced_store /reduction -/reduction /observed -/observed.
case: (keep r)=> //= _.
by rewrite comp_soE discard_soE.
Qed.

Lemma projected_drop h k :
  projected h k -> forall out, drop_head h = Some out ->
  exists out', drop_head k = Some out' /\ projected out out'.
Proof.
case: h=> L rho; case: k=> K sigma; move=> [eqL E].
cbn in eqL; subst K; case: L rho sigma E=> [|[r t] L] rho sigma E //=.
move=> out [ <-]; eexists; split; first reflexivity.
split; first reflexivity.
case hr: (keep r).
- have := congr1 drop_head E.
  rewrite -!reduction_release //= => [[H]].
  exact H.
- rewrite !reduction_release_discarded //; by rewrite hr.
Qed.

Lemma projected_release parent h k : projected h k ->
  forall out, release_to parent h = Some out ->
  exists out', release_to parent k = Some out' /\ projected out out'.
Proof.
case: h=> L rho; case: k=> K sigma; move=> [eqL E]; cbn in eqL; subst K.
rewrite /release_to.
elim: L rho sigma E=> [|[r t] L IH] rho sigma E /=.
- case: layout_eqb=> // out [ <-].
  eexists; split; first reflexivity.
  by split.
- case: layout_eqb=> /=.
  + move=> out [ <-].
    eexists; split; first reflexivity.
    by split.
  + have H : projected (existT Density ((r, t) :: L) rho)
      (existT Density ((r, t) :: L) sigma) by split.
    have [out' [D [_ P]]] := projected_drop H (out := existT Density L
      (@release L r t rho)) erefl.
    cbn [drop_head] in D; injection D=> eqD; subst out'.
    exact: IH P.
Qed.

End Projection.

(* Register locality under removal of an inaccessible physical root. *)
Lemma pair_right_coords a b t u (p : Coordinates b t) (q : Coordinates b u) :
  pair_coords (compose_coords (right_coords a b) p)
    (compose_coords (right_coords a b) q) =
  compose_coords (right_coords a b) (pair_coords p q).
Proof.
by [].
Qed.

Lemma compose_coords_assoc a b t u (p : Coordinates a b)
  (q : Coordinates b t) (r : Coordinates t u) :
  compose_coords (compose_coords p q) r = compose_coords p (compose_coords q r).
Proof.
by [].
Qed.

Lemma coordinates_right_ok a b t (p : Coordinates b t) :
  coordinates_ok (compose_coords (right_coords a b) p) = coordinates_ok p.
Proof.
apply/idP/idP; last exact: compose_coords_ok (right_coords_ok _ _).
move=> /and3P [/forallP R /forallP W /forallP WW].
apply/and3P; split; apply/forallP=> x.
- apply/forallP=> y.
  exact: (forallP (R (witness (eval_qtype a), x)) y).
- have E := eqP (W (witness (eval_qtype a), x)).
  apply/eqP; have := congr1 snd E; by rewrite /compose_coords /right_coords /=.
- apply/forallP=> y; apply/forallP=> z.
  have E := eqP (forallP (forallP (WW (witness (eval_qtype a), x)) y) z).
  apply/eqP; have := congr1 snd E; by rewrite /compose_coords /right_coords /=.
Qed.

Definition excludes_root (r : Root) (v : View) :=
  forall s path, List.In (s, path) (regions v) -> s <> r.

Lemma descend_assoc a b (p : Coordinates a b) t (q : Coordinates b t) o :
  descend (compose_coords p q) o =
  match descend q o with
  | Some (existT u c) => Some (existT (Coordinates a) u (compose_coords p c))
  | None => None end.
Proof.
by case: o=> [[u c]|] //=; rewrite compose_coords_assoc.
Qed.

Lemma locate_hidden_head r a L v : excludes_root r v ->
  locate v ((r, a) :: L) = descend (right_coords a (layout_type L)) (locate v L).
Proof.
elim: v=> [[s path]|v IH w JH] H.
- have NE : s <> r := H s path (or_introl erefl).
  have rootN : root_eqb s r = false.
    rewrite /root_eqb; by case: root_eq_dec=> //.
  rewrite /locate /= rootN.
  case: (at_root s L)=> [[t p]|] //=.
  exact: descend_assoc.
- have Hv : excludes_root r v.
    move=> s path inside; apply: H; apply List.in_or_app; left; exact inside.
  have Hw : excludes_root r w.
    move=> s path inside; apply: H; apply List.in_or_app; right; exact inside.
  rewrite /locate -/locate (IH Hv) (JH Hw).
  case: (locate v L)=> [[t p]|] //=; case: (locate w L)=> [[u q]|] //=.
  rewrite pair_right_coords coordinates_right_ok.
  by case: coordinates_ok.
Qed.

Lemma lift_nested_right a b t (p : Coordinates b t) (K : 'End('Ht t)) :
  lift_operator (compose_coords (right_coords a b) p) K =
  tentf (\1 : 'End('Ht a)) (lift_operator p K).
Proof.
apply/tf2mxP=> [[i j] [k l]].
rewrite /lift_operator mx2tfK /= tensor_entry (@mx2tf1 (eval_qtype a))
  !mx2tfK /funf_scale1 /= /compose_coords /right_coords /= -pair_eqE /=.
by case: (i == k); case: (j == write_basis p l (read_basis p j));
  rewrite /= ?mul1r ?mul0r.
Qed.

Lemma nested_right_branch a b t (p : Coordinates b t) (K : 'End('Ht t)) :
  formso (lift_operator (compose_coords (right_coords a b) p) K) =
  tenso (product_space (eval_qtype a) (eval_qtype b))
    (product_space (eval_qtype a) (eval_qtype b)) \:1 (formso (lift_operator p K)).
Proof.
rewrite lift_nested_right.
apply/(@superopP_ten ('Ht a) ('Ht a) ('Ht b) ('Ht b)
  (product_space (eval_qtype a) (eval_qtype b))
  (product_space (eval_qtype a) (eval_qtype b)))=> A B.
by rewrite tenso_apply id_soE !program_tensor !formsoE tentf_adj
  !tentf_comp adjf1 comp_lfun1l comp_lfun1r.
Qed.

Lemma hidden_head_branch a b t (p : Coordinates b t) (K : 'End('Ht t)) rho :
  @discard (eval_qtype a) (eval_qtype b)
    (formso (lift_operator (compose_coords (right_coords a b) p) K) rho) =
  formso (lift_operator p K) (@discard (eval_qtype a) (eval_qtype b) rho).
Proof.
by rewrite nested_right_branch discard_program_naturality.
Qed.

Section HiddenHead.
Variables (r : Root) (a : qType) (L : Layout) (v : View) (t : qType).
Variable p : Coordinates (layout_type L) t.
Hypothesis excluded : excludes_root r v.
Hypothesis separated : separatedb (regions v).
Hypothesis located : locate v L = Some (existT _ t p).

Lemma locate_under_hidden : locate v ((r, a) :: L) =
  Some (existT _ t (compose_coords (right_coords a (layout_type L)) p)).
Proof.
by rewrite locate_hidden_head // located.
Qed.

Lemma on_gate_hidden (U : 'FU('Ht t)) (rho : Density ((r, a) :: L)) :
  @on_gate t v U (existT Density ((r, a) :: L) rho) =
  Some (existT Density ((r, a) :: L)
    (formso (lift_operator (compose_coords (right_coords a (layout_type L)) p) U) rho)).
Proof.
exact: with_coords_at separated locate_under_hidden.
Qed.

Lemma on_measure_hidden o (M : 'QM(eval_qtype o;'Ht t)) i (rho : Density ((r, a) :: L)) :
  @on_measure t o v M i (existT Density ((r, a) :: L) rho) =
  Some (existT Density ((r, a) :: L)
    (formso (lift_operator (compose_coords (right_coords a (layout_type L)) p) (M i)) rho)).
Proof.
exact: with_coords_at separated locate_under_hidden.
Qed.

Lemma on_init_hidden (psi : 'NS('Ht t)) (rho : Density ((r, a) :: L)) :
  @on_init t v psi (existT Density ((r, a) :: L) rho) =
  Some (existT Density ((r, a) :: L)
    (\sum_(i : eval_qtype t)
      formso (lift_operator (compose_coords (right_coords a (layout_type L)) p)
        [>psi; t2tv i<]) rho)).
Proof.
rewrite /on_init (with_coords_at _ _ _ separated locate_under_hidden).
reflexivity.
Qed.

Lemma gate_discard_intertwines (U : 'FU('Ht t)) (rho : Density ((r, a) :: L)) :
  @on_gate t v U (existT Density L (@discard _ _ rho)) =
  Some (existT Density L (@discard _ _
    (formso (lift_operator (compose_coords (right_coords a (layout_type L)) p) U) rho))).
Proof.
rewrite /on_gate (with_coords_at _ _ _ separated located).
by rewrite hidden_head_branch.
Qed.

Lemma measure_discard_intertwines o (M : 'QM(eval_qtype o;'Ht t)) i
  (rho : Density ((r, a) :: L)) :
  @on_measure t o v M i (existT Density L (@discard _ _ rho)) =
  Some (existT Density L (@discard _ _
    (formso (lift_operator (compose_coords (right_coords a (layout_type L)) p) (M i)) rho))).
Proof.
rewrite /on_measure (with_coords_at _ _ _ separated located).
by rewrite hidden_head_branch.
Qed.

Lemma init_discard_intertwines (psi : 'NS('Ht t)) (rho : Density ((r, a) :: L)) :
  @on_init t v psi (existT Density L (@discard _ _ rho)) =
  Some (existT Density L (@discard _ _
    ((\sum_(i : eval_qtype t)
      formso (lift_operator (compose_coords (right_coords a (layout_type L)) p)
        [>psi; t2tv i<])) rho))).
Proof.
rewrite /on_init (with_coords_at _ _ _ separated located) !sum_soE /discard linear_sum /=.
congr (Some (existT Density _ _)).
apply: eq_bigr=> i _.
symmetry; exact: hidden_head_branch.
Qed.

End HiddenHead.

Unset Implicit Arguments.
Local Open Scope list_scope.

(* This footprint is semantic: names in source programs still carry no
   physical locations. Borrowed arguments contribute their actual roots. *)
Module QuantumFootprint.
Section Roots.
Variable allowed : Root -> Prop.

Definition view (v : View) := forall r path, In (r, path) (regions v) -> allowed r.

Definition environment (env : QEnv) := forall x v, env x = Some v -> view v.

Definition views (vs : list View) := Forall view vs.

Lemma pair_view a b : view a -> view b -> view (VPair a b).
Proof.
intros A B r path H; apply in_app_or in H; destruct H; eauto.
Qed.

Lemma first_view v : view v -> view (first v).
Proof.
destruct v as [[r path]|a b]; intros H s p E; cbn in E.
- destruct E as [E|[]]; inversion E; subst; apply (H s path); now left.
- apply (H s p).
  cbn.
  apply in_or_app; now left.
Qed.

Lemma second_view v : view v -> view (second v).
Proof.
destruct v as [[r path]|a b]; intros H s p E; cbn in E.
- destruct E as [E|[]]; inversion E; subst; apply (H s path); now left.
- apply (H s p).
  cbn.
  apply in_or_app; now right.
Qed.

Lemma checked v w : checked_view v = Some w -> view v -> view w.
Proof.
unfold checked_view; destruct (separatedb (regions v)); [intros E H; inversion E;
  subst; exact H|discriminate].
Qed.

Lemma resolved env r v : environment env -> resolve env r = Some v -> view v.
Proof.
intros H; revert v; induction r; intros v E; cbn in E.
- destruct (env n) as [w|] eqn:W; [|discriminate].
  eapply checked; [exact E|eapply H; exact W].
- destruct (resolve env r1) as [a|] eqn:A; [|discriminate].
  destruct (resolve env r2) as [b|] eqn:B; [|discriminate].
  eapply checked; [exact E|apply pair_view; auto].
- destruct (resolve env r) as [a|] eqn:ER; [|discriminate].
  eapply checked; [exact E|apply first_view; auto].
- destruct (resolve env r) as [a|] eqn:ER; [|discriminate].
  eapply checked; [exact E|apply second_view; auto].
Qed.

Lemma resolved_many env rs vs : environment env -> resolve_many env rs = Some vs -> views vs.
Proof.
intros H; revert vs; induction rs; intros vs E; cbn in E.
- inversion E; constructor.
- destruct (resolve env a) as [v|] eqn:V; [|discriminate].
  destruct (resolve_many env rs) as [rest|] eqn:R; [|discriminate].
  inversion E; subst; constructor; [eapply resolved; eauto|apply IHrs; reflexivity].
Qed.

Lemma checked_many env rs vs : environment env -> checked_registers env rs =
  Some vs -> views vs.
Proof.
intros H; unfold checked_registers.
destruct (resolve_many env rs) as [ws|] eqn:W; [|discriminate].
destruct (separatedb (all_regions ws)); [|discriminate].
intro E; inversion E; subst.
eapply resolved_many; eauto.
Qed.

Lemma empty : environment empty_qenv.
Proof.
intros x v E; discriminate.
Qed.

Lemma put env x v : environment env -> view v -> environment (put_qenv env x v).
Proof.
intros H V y w E; unfold put_qenv in E; destruct (String.eqb y x).
- inversion E; subst; exact V.
- eapply H; exact E.
Qed.

Lemma merge a b : environment a -> environment b -> environment (merge_qenv a b).
Proof.
intros A B x v E; unfold merge_qenv in E; destruct (a x) eqn:X.
- inversion E; subst; eapply A; exact X.
- eapply B; exact E.
Qed.

Lemma bind_arguments ds vs env : views vs -> bind_qargs ds vs = Some env -> environment env.
Proof.
revert vs env; induction ds as [|d ds IH]; intros vs env V E; destruct vs as [|v vs];
  cbn in E; try discriminate.
- inversion E; subst; apply empty.
- inversion V; subst.
  destruct (bind_qargs ds vs) as [rest|] eqn:R; [|discriminate].
  inversion E; subst; apply put; [eapply IH; eauto|assumption].
Qed.

Definition owner (o : option Name) := forall m x, o = Some m -> allowed (GlobalRoot m x).

Lemma globals o ds : owner o -> environment (global_qenv o ds).
Proof.
intros H; destruct o as [m|]; [|destruct ds; apply empty].
induction ds as [|d ds IH]; cbn; [apply empty|].
apply put; [exact IH|].
intros r path E; cbn in E; destruct E as [E|[]]; inversion E; subst.
apply (H m (qdecl_name d)); reflexivity.
Qed.

Lemma single s r v : environment (references s) -> single_view s r = Some v -> view v.
Proof.
intros H; unfold single_view.
destruct (checked_registers (references s) [r]) as [vs|] eqn:E; [|discriminate].
destruct vs as [|w vs]; [discriminate|]; destruct vs; [|discriminate].
intro V; inversion V; subst.
pose proof (checked_many _ _ _ H E) as HV.
inversion HV; assumption.
Qed.

Lemma entered p args vs s start : owner (owner_name p) -> views vs ->
  enter_proc p args vs s = Some start -> environment (references start).
Proof.
intros O V; unfold enter_proc; destruct (andb _ _); [|discriminate].
destruct (bind_classical (proc_parameters p) args) as [l|]; cbn [bind]; [|discriminate].
destruct (bind_qargs (proc_qparameters p) vs) as [env|] eqn:E; cbn [bind]; [|discriminate].
intro H; inversion H; subst; cbn [references].
apply merge; [eapply bind_arguments; eauto|apply globals; exact O].
Qed.

Lemma scope before after result : environment (references before) ->
  scope_exit before after = Some result -> environment (references result).
Proof.
intros H; unfold scope_exit.
destruct (release_to _ _) as [h|]; cbn [bind]; [|discriminate].
intro E; inversion E; subst; exact H.
Qed.

Lemma returned before after result : environment (references before) ->
  return_to before after = Some result -> environment (references result).
Proof.
intros H; unfold return_to.
destruct (release_to _ _) as [h|]; cbn [bind]; [|discriminate].
intro E; inversion E; subst; exact H.
Qed.

Lemma fresh d s result : (forall n, allowed (LocalRoot n)) -> environment (references s) ->
  fresh_quantum d s = Some result -> environment (references result).
Proof.
intros L H; unfold fresh_quantum.
destruct (references s (qdecl_name d)); [discriminate|].
destruct (alloc _ _ _) as [h|]; cbn [bind]; [|discriminate].
intro E; inversion E; subst; cbn [references].
apply put; [exact H|].
intros r path Hin; cbn in Hin; destruct Hin as [Hin|[]]; inversion Hin; subst; apply L.
Qed.

End Roots.
End QuantumFootprint.

Module QuantumPermissions.
(* Local roots belong to the running invocation. Global roots retain the
   declaration owner, including shared applications of that declaration. *)
Definition outside (protected : Name) (r : Root) : Prop :=
  match r with GlobalRoot m _ => m <> protected | LocalRoot _ => True end.

Lemma local_allowed protected n : outside protected (LocalRoot n).
Proof.
exact I.
Qed.

Lemma owner_outside protected o :
  QuantumFootprint.owner (outside protected) o <-> o <> Some protected.
Proof.
split.
- intros H E; subst.
  exact (H protected EmptyString Logic.eq_refl Logic.eq_refl).
- intros H m x E; unfold outside.
  intro M; subst; contradiction.
Qed.

Theorem audited_owners allowed permit p :
  Audit permit p ->
  QuantumFootprint.owner allowed (owner_name p) ->
  (forall A f B g, permit A f B g -> QuantumFootprint.owner allowed (owner_name g)) ->
  QuantumFootprint.owner allowed (owner_name p) /\
  forall q, CallChain p q -> QuantumFootprint.owner allowed (owner_name q).
Proof.
intros H P Policy; split; [exact P|].
intros q Path.
destruct (every_call_chain_is_authorized permit p q Path H)
  as [_ Authorized].
  clear H P Path.
  induction Authorized.
- eapply Policy; eassumption.
- exact IHAuthorized.
Qed.

Corollary protected_owners protected permit p :
  Audit permit p -> owner_name p <> Some protected ->
  (forall A f B g, permit A f B g -> owner_name g <> Some protected) ->
  QuantumFootprint.owner (outside protected) (owner_name p) /\
  forall q, CallChain p q -> QuantumFootprint.owner (outside protected) (owner_name q).
Proof.
intros H P Policy; eapply audited_owners; [exact H|apply owner_outside; exact P|].
intros B f C g E; apply owner_outside; eapply Policy; exact E.
Qed.

(* Borrowed arguments are checked separately: permission to call a procedure
   does not by itself prevent the caller from explicitly handing it a root. *)
Lemma protected_argument protected x path :
  ~ QuantumFootprint.view (outside protected) (VRegion (GlobalRoot protected x, path)).
Proof.
intros H; apply (H (GlobalRoot protected x) path); [now left|reflexivity].
Qed.

End QuantumPermissions.

Module ExecutionLocality.
Definition option_rel {A B : Type} (R : A -> B -> Prop) (a : option A) (b : option B) :=
  match a, b with None, None => True | Some x, Some y => R x y | _, _ => False end.

Lemma bind_related {A B C D : Type} (R : A -> B -> Prop) (S : C -> D -> Prop)
  a b (f : A -> option C) (g : B -> option D) :
  option_rel R a b -> (forall x y, R x y -> option_rel S (f x) (g y)) ->
  option_rel S (bind a f) (bind b g).
Proof.
destruct a, b; cbn [option_rel bind]; intuition.
Qed.

(* Pure finite-matrix locality laws, independent of Cmd, Proc and execution.
   The relation can identify different joint states with the same accessible
   reduced state. In particular no product-state assumption occurs here. *)
Record HeapLaws (allowed : Root -> Prop) (R : QStore -> QStore -> Prop) : Prop := {
  same_layout : forall h k, R h k -> projT1 h = projT1 k;
  same_weight : forall h k, R h k -> weight h = weight k;
  scale_related : forall a h k, R h k -> R (scale_store a h) (scale_store a k);
  allocate_related : forall n t h k, R h k ->
    option_rel R (alloc (LocalRoot n) t h) (alloc (LocalRoot n) t k);
  release_related : forall L h k, R h k -> option_rel R (release_to L h) (release_to L k);
  init_related : forall t v (psi : Ket t) h k, QuantumFootprint.view allowed v -> R h k ->
    option_rel R (on_init v psi h) (on_init v psi k);
  gate_related : forall t v (U : Gate t) h k, QuantumFootprint.view allowed v -> R h k ->
    option_rel R (on_gate v U h) (on_gate v U k);
  measure_related : forall t out v (M : Instrument out t) i h k,
    QuantumFootprint.view allowed v -> R h k ->
    option_rel R (on_measure v M i h) (on_measure v M i k)
}.

Section Simulation.
Variable allowed : Root -> Prop.
Variable R : QStore -> QStore -> Prop.
Variable laws : HeapLaws allowed R.
Hypothesis local_allowed : forall n, allowed (LocalRoot n).

Inductive related : State -> State -> Prop :=
| Related g l env h k n : R h k -> QuantumFootprint.environment allowed env ->
  related (MkState g l env h n) (MkState g l env k n).

Lemma related_environment s t : related s t ->
  QuantumFootprint.environment allowed (references s).
Proof.
intros H; inversion H; assumption.
Qed.

Lemma related_heap s t : related s t -> R (heap s) (heap t).
Proof.
intros H; inversion H; assumption.
Qed.

Lemma related_layout s t : related s t -> projT1 (heap s) = projT1 (heap t).
Proof.
intro H; apply (same_layout _ _ laws); exact (related_heap s t H).
Qed.

Lemma with_heap_related s t h k : related s t -> R h k ->
  related (with_heap s h) (with_heap t k).
Proof.
intros H K; destruct H; constructor; assumption.
Qed.

Lemma with_locals_related s t l : related s t -> related (with_locals s l) (with_locals t l).
Proof.
intros H; destruct H; constructor; assumption.
Qed.

Lemma value_related o e s t : related s t -> value_of o s e = value_of o t e.
Proof.
intros H; destruct H.
induction e; cbn [value_of read_value]; try reflexivity.
- now rewrite IHe.
- now rewrite IHe1 IHe2.
Qed.

Lemma typed_related T o e s t : related s t -> typed_value T o s e = typed_value T o t e.
Proof.
intros H; unfold typed_value; now rewrite (value_related _ _ _ _ H).
Qed.

Lemma values_related o es s t : related s t -> values_of o s es = values_of o t es.
Proof.
intros H; induction es; cbn [values_of];
  [reflexivity|now rewrite (value_related _ _ _ _ H) IHes].
Qed.

Lemma single_related s t r : related s t -> single_view s r = single_view t r.
Proof.
intro H; destruct H; reflexivity.
Qed.

Lemma view_type_related v h k : R h k -> view_type v h = view_type v k.
Proof.
intros H; unfold view_type; now rewrite (same_layout _ _ laws h k H).
Qed.

Lemma store_related o x v s t : related s t -> option_rel related (store_value o s x v)
  (store_value o t x v).
Proof.
intro H; destruct H; unfold store_value; cbn [locals globals references heap fresh_id].
destruct (slot x l); [constructor; assumption|].
destruct o; [constructor; assumption|exact I].
Qed.

Lemma write_related o dst v s t : related s t -> option_rel related (write_value o dst v s)
  (write_value o dst v t).
Proof.
revert v s t; induction dst; intros v s t H; cbn [write_value].
- exact H.
- now apply store_related.
- destruct (as_type (T * T0)%type v) as [p|]; cbn [bind]; [|exact I].
  eapply bind_related; [apply IHdst1; exact H|].
  intros a b Hab; now apply IHdst2.
Qed.

Lemma declare_related d e o s t : related s t -> option_rel related (declare_value d e o s)
  (declare_value d e o t).
Proof.
intro H; pose proof H as H0; destruct H; unfold declare_value; cbn [locals].
destruct (slot (decl_name d) l); [exact I|].
destruct e as [e|]; [|constructor; assumption].
rewrite (typed_related _ _ _ _ _ H0).
destruct (typed_value _ o (MkState g l env k n) e); cbn [bind]; [constructor;
  assumption|exact I].
Qed.

Lemma enter_related p args vs s t :
  related s t -> QuantumFootprint.owner allowed (owner_name p) ->
    QuantumFootprint.views allowed vs ->
  option_rel related (enter_proc p args vs s) (enter_proc p args vs t).
Proof.
intros H O V; destruct H as [g l env h k n H E].
unfold enter_proc; cbn [heap globals fresh_id].
have VT : forall v, view_type v h = view_type v k by intros; apply view_type_related.
set f := fun dv : QDecl * View => match view_type (snd dv) h with
  Some t => qreg.qType_eq_op (qdecl_type (fst dv)) t | None => false end.
have F : f = (fun dv : QDecl * View => match view_type (snd dv) k with
  Some t => qreg.qType_eq_op (qdecl_type (fst dv)) t | None => false end).
{
  apply functional_extensionality; intro dv; unfold f; now rewrite VT.
}
fold f.
rewrite F.
destruct (andb _ _); [|exact I].
destruct (bind_classical (proc_parameters p) args); cbn [bind]; [|exact I].
destruct (bind_qargs (proc_qparameters p) vs) as [qe|] eqn:Q; cbn [bind]; [|exact I].
constructor; [exact H|].
apply QuantumFootprint.merge.
- eapply QuantumFootprint.bind_arguments; eauto.
- apply QuantumFootprint.globals; exact O.
Qed.

Lemma scope_related s t a b : related s t -> related a b ->
  option_rel related (scope_exit s a) (scope_exit t b).
Proof.
intros S A; destruct S; destruct A.
unfold scope_exit; cbn [heap globals locals references fresh_id].
rewrite (same_layout _ _ laws h k H).
eapply bind_related; [apply (release_related _ _ laws); eassumption|].
intros x y XY; constructor; assumption.
Qed.

Lemma return_related s t a b : related s t -> related a b ->
  option_rel related (return_to s a) (return_to t b).
Proof.
intros S A; destruct S; destruct A.
unfold return_to; cbn [heap globals locals references fresh_id].
rewrite (same_layout _ _ laws h k H).
eapply bind_related; [apply (release_related _ _ laws); eassumption|].
intros x y XY; constructor; assumption.
Qed.

Lemma fresh_related d s t : related s t -> option_rel related (fresh_quantum d s)
  (fresh_quantum d t).
Proof.
intro H; destruct H as [g l env h k n H E].
unfold fresh_quantum; cbn [references heap globals locals fresh_id].
destruct (env (qdecl_name d)); [exact I|].
eapply bind_related; [apply (allocate_related _ _ laws); exact H|].
intros a b AB; constructor; [exact AB|].
apply QuantumFootprint.put; [exact E|].
intros r path Hr; cbn in Hr; destruct Hr as [Hr|[]]; inversion Hr; subst; apply local_allowed.
Qed.

Lemma sample_related T o dst e i s t : related s t ->
  option_rel related (sample_index T o dst e i s) (sample_index T o dst e i t).
Proof.
intro H; unfold sample_index.
rewrite (typed_related _ _ _ _ _ H).
destruct (typed_value _ o t e) as [d|]; cbn [bind]; [|exact I].
destruct (sample_outcome d i); cbn [bind]; [|exact I].
apply write_related.
apply with_heap_related; [exact H|].
apply (scale_related _ _ laws).
exact (related_heap s t H).
Qed.

Lemma init_view_related o r e s t : related s t ->
  option_rel related (init_view o r e s) (init_view o r e t).
Proof.
intro H; unfold init_view.
rewrite <- (single_related s t r H).
destruct (single_view s r) as [v|] eqn:V; cbn [bind]; [|exact I].
rewrite (view_type_related v _ _ (related_heap _ _ H)).
destruct (view_type v (heap t)); cbn [bind]; [|exact I].
rewrite (typed_related _ _ _ _ _ H).
destruct (typed_value _ o t e); cbn [bind]; [|exact I].
eapply bind_related.
- apply (init_related _ _ laws); [eapply QuantumFootprint.single;
    [exact (related_environment s t H)|exact V]|exact (related_heap s t H)].
- intros a b AB; apply with_heap_related; assumption.
Qed.

Lemma apply_view_related o r e s t : related s t ->
  option_rel related (apply_view o r e s) (apply_view o r e t).
Proof.
intro H; unfold apply_view.
rewrite <- (single_related s t r H).
destruct (single_view s r) as [v|] eqn:V; cbn [bind]; [|exact I].
rewrite (view_type_related v _ _ (related_heap _ _ H)).
destruct (view_type v (heap t)); cbn [bind]; [|exact I].
rewrite (typed_related _ _ _ _ _ H).
destruct (typed_value _ o t e); cbn [bind]; [|exact I].
eapply bind_related.
- apply (gate_related _ _ laws); [eapply QuantumFootprint.single;
    [exact (related_environment s t H)|exact V]|exact (related_heap s t H)].
- intros a b AB; apply with_heap_related; assumption.
Qed.

Lemma measure_view_related o out dst e r i s t : related s t ->
  option_rel related (measure_index o out dst e r i s) (measure_index o out dst e r i t).
Proof.
intro H; unfold measure_index.
rewrite <- (single_related s t r H).
destruct (single_view s r) as [v|] eqn:V; cbn [bind]; [|exact I].
rewrite (view_type_related v _ _ (related_heap _ _ H)).
destruct (view_type v (heap t)); cbn [bind]; [|exact I].
rewrite (typed_related _ _ _ _ _ H).
destruct (typed_value _ o t e); cbn [bind]; [|exact I].
destruct (List.nth_error _ i); cbn [bind]; [|exact I].
eapply bind_related.
- apply (measure_related _ _ laws); [eapply QuantumFootprint.single;
    [exact (related_environment s t H)|exact V]|exact (related_heap s t H)].
- intros a b AB; apply write_related.
  apply with_heap_related; assumption.
Qed.

Definition ProcAllowed (p : Proc) := QuantumFootprint.owner allowed (owner_name p) /\
  forall q, CallChain p q -> QuantumFootprint.owner allowed (owner_name q).

Definition CallsAllowed (c : Cmd) := forall q, In q (calls c) -> ProcAllowed q.

Lemma proc_calls p : ProcAllowed p -> CallsAllowed (proc_body p).
Proof.
intros [H HC] q Hq; split.
- apply HC; now constructor.
- intros r Hr; apply HC; eapply ChainStep; eassumption.
Qed.

Lemma sequence_calls a b : CallsAllowed (CSeq a b) -> CallsAllowed a /\ CallsAllowed b.
Proof.
unfold CallsAllowed; cbn [calls]; intros H; split; intros q Hq; apply H; apply in_or_app; tauto.
Qed.

Lemma conditional_calls e a b : CallsAllowed (CIf e a b) -> CallsAllowed a /\ CallsAllowed b.
Proof.
apply sequence_calls.
Qed.

Theorem execution_related route o c s t :
  CallsAllowed c -> related s t ->
  option_rel related (eval_route route o c s) (eval_route route o c t).
Proof.
revert o c s t.
induction route as [|i|route IH|a IHa b IHb]; intros o c s t HC H;
  destruct c as [| |c1 c2|c|d e|dst e|T dst e|e c1 c2|e c|dst p es rs|d|r e|e r|out dst e r];
  cbn [eval_route]; try exact I; try exact H.
- now apply declare_related.
- rewrite (value_related _ _ _ _ H).
  destruct (value_of o t e); cbn [bind]; [now apply write_related|exact I].
- rewrite (typed_related _ _ _ _ _ H).
  destruct (typed_value bool o t e) as [[|]|]; cbn [bind]; try exact I; exact H.
- now apply fresh_related.
- now apply init_view_related.
- now apply apply_view_related.
- now apply sample_related.
- now apply measure_view_related.
- eapply bind_related; [apply IH; assumption|].
  intros x y XY; now apply scope_related.
- rewrite (typed_related _ _ _ _ _ H).
  destruct (typed_value bool o t e) as [test|]; cbn [bind]; [|exact I].
  destruct (conditional_calls _ _ _ HC) as [CA CB].
  destruct test; eapply bind_related; try (apply IH; assumption);
    intros x y XY; now apply scope_related.
- rewrite (values_related _ _ _ _ H).
  destruct (values_of o t es) as [args|]; cbn [bind]; [|exact I].
  have RE : references s = references t by destruct H; reflexivity.
  rewrite <- RE.
  destruct (checked_registers (references s) rs) as [vs|] eqn:V; cbn [bind]; [|exact I].
  have HP : ProcAllowed p by apply HC; left.
  have HV : QuantumFootprint.views allowed vs.
  {
    eapply QuantumFootprint.checked_many; [exact (related_environment s t H)|exact V].
  }
  eapply bind_related; [apply enter_related; [exact H|exact (proj1 HP)|exact HV]|].
  intros x y XY.
  eapply bind_related; [apply IH; [now apply proc_calls|exact XY]|].
  intros done done' DD.
  rewrite (typed_related _ _ _ _ _ DD).
  fold (proc_return p).
  destruct (typed_value (proc_result p) (owner_name p) done' (proc_return p)) as [v|];
    cbn [bind]; [|exact I].
  eapply bind_related; [apply return_related; assumption|].
  intros ret ret' RR; now apply write_related.
- destruct (sequence_calls _ _ HC) as [CA CB].
  eapply bind_related; [apply IHa; assumption|].
  intros x y XY; apply IHb; assumption.
- rewrite (typed_related _ _ _ _ _ H).
  destruct (typed_value bool o t e) as [[|]|]; cbn [bind]; try exact I.
  eapply bind_related; [apply IHa; assumption|].
  intros x y XY.
  eapply bind_related; [apply scope_related; assumption|].
  intros u v UV.
  apply IHb; assumption.
Qed.

Definition returned_related (a b : State * Value) := related (fst a) (fst b) /\ snd a = snd b.

Theorem procedure_related route p args vs s t :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> related s t ->
  option_rel returned_related (run_proc route p args vs s) (run_proc route p args vs t).
Proof.
intros HP HV H; unfold run_proc.
eapply bind_related; [apply enter_related; [exact H|exact (proj1 HP)|exact HV]|].
intros x y XY.
eapply bind_related; [apply execution_related; [now apply proc_calls|exact XY]|].
intros done done' DD.
rewrite (typed_related _ _ _ _ _ DD).
fold (proc_return p).
destruct (typed_value (proc_result p) (owner_name p) done' (proc_return p)) as [v|];
  cbn [bind]; [|exact I].
eapply bind_related; [apply return_related; assumption|].
intros ret ret' RR.
split; [exact RR|reflexivity].
Qed.

Theorem probability_related p args vs s t event :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> related s t ->
  procedure_probability p args vs s event = procedure_probability p args vs t event.
Proof.
intros HP HV H.
unfold procedure_probability; apply equal_branch_sums; intro r.
pose proof (procedure_related r p args vs s t HP HV H) as E.
destruct (run_proc r p args vs s) as [[a v]|],
  (run_proc r p args vs t) as [[b w]|]; cbn [option_rel returned_related] in E;
    try contradiction; try reflexivity.
change (related a b /\ v = w) in E.
destruct E as [AB V].
subst v.
cbn [Execution.observed fst snd].
destruct (event w); [|reflexivity].
apply (same_weight _ _ laws).
exact (related_heap a b AB).
Qed.

Corollary denotational_probability_related p args vs s t event :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> related s t ->
  CQProbability.procedure_probability p args vs s event =
    CQProbability.procedure_probability p args vs t event.
Proof.
rewrite !CQProbability.procedure_probabilityE.
apply probability_related.
Qed.

(* At a procedure boundary only the borrowed arguments need access rights.
   The caller may keep further private references, restored after the call. *)
Inductive raw_related : State -> State -> Prop :=
| RawRelated g l env h k n : R h k ->
  raw_related (MkState g l env h n) (MkState g l env k n).

Definition hide_references s := MkState (globals s) (locals s) empty_qenv (heap s) (fresh_id s).

Lemma hide_related s t : raw_related s t -> related (hide_references s) (hide_references t).
Proof.
intro H; destruct H; constructor; [assumption|apply QuantumFootprint.empty].
Qed.

Lemma enter_hidden p args vs s : enter_proc p args vs (hide_references s) =
  enter_proc p args vs s.
Proof.
reflexivity.
Qed.

Lemma enter_raw_related p args vs s t : raw_related s t ->
  QuantumFootprint.owner allowed (owner_name p) -> QuantumFootprint.views allowed vs ->
  option_rel related (enter_proc p args vs s) (enter_proc p args vs t).
Proof.
intros H O V.
rewrite -(enter_hidden p args vs s) -(enter_hidden p args vs t).
apply enter_related; [now apply hide_related|exact O|exact V].
Qed.

Lemma return_raw_related s t a b : raw_related s t -> related a b ->
  option_rel raw_related (return_to s a) (return_to t b).
Proof.
intros S A; destruct S; destruct A.
unfold return_to; cbn [heap globals locals references fresh_id].
rewrite (same_layout _ _ laws h k H).
eapply bind_related; [apply (release_related _ _ laws); eassumption|].
intros x y XY; constructor; assumption.
Qed.

Definition returned_raw (a b : State * Value) := raw_related (fst a) (fst b) /\ snd a = snd b.

Theorem procedure_raw_related route p args vs s t :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> raw_related s t ->
  option_rel returned_raw (run_proc route p args vs s) (run_proc route p args vs t).
Proof.
intros HP HV H; unfold run_proc.
eapply bind_related; [apply enter_raw_related; [exact H|exact (proj1 HP)|exact HV]|].
intros x y XY.
eapply bind_related; [apply execution_related; [now apply proc_calls|exact XY]|].
intros done done' DD.
rewrite (typed_related _ _ _ _ _ DD).
fold (proc_return p).
destruct (typed_value (proc_result p) (owner_name p) done' (proc_return p)) as [v|];
  cbn [bind]; [|exact I].
eapply bind_related; [apply return_raw_related; assumption|].
intros ret ret' RR.
split; [exact RR|reflexivity].
Qed.

Theorem probability_raw_related p args vs s t event :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> raw_related s t ->
  procedure_probability p args vs s event = procedure_probability p args vs t event.
Proof.
intros HP HV H.
unfold procedure_probability; apply equal_branch_sums; intro r.
pose proof (procedure_raw_related r p args vs s t HP HV H) as E.
destruct (run_proc r p args vs s) as [[a v]|],
  (run_proc r p args vs t) as [[b w]|]; cbn [option_rel returned_raw] in E;
    try contradiction; try reflexivity.
change (raw_related a b /\ v = w) in E.
destruct E as [AB V]; subst v.
cbn [Execution.observed fst snd].
destruct (event w); [|reflexivity].
destruct AB.
apply (same_weight _ _ laws); assumption.
Qed.

Corollary denotational_probability_raw_related p args vs s t event :
  ProcAllowed p -> QuantumFootprint.views allowed vs -> raw_related s t ->
  CQProbability.procedure_probability p args vs s event =
    CQProbability.procedure_probability p args vs t event.
Proof.
rewrite !CQProbability.procedure_probabilityE.
apply probability_raw_related.
Qed.

End Simulation.

(* A concrete instance also verifies that the primitive contract is
   inhabited for every footprint, independently of the program syntax. *)
Lemma equality_heap_laws allowed : HeapLaws allowed eq.
Proof.
constructor; intros; subst; try reflexivity;
  match goal with |- option_rel eq ?x ?x => destruct x; cbn [option_rel];
    reflexivity || exact I end.
Qed.

End ExecutionLocality.

Set Implicit Arguments.

(* Tracing out the inaccessible roots commutes with an operation on an
   accessible view. One visible operator works for every input matrix,
   including entangled states. *)
Definition CoordinateProjectionLaw (keep : Root -> bool) : Prop :=
  forall (L : Layout) (v : View) (t : qType)
    (p : Coordinates (layout_type L) t),
    QuantumFootprint.view (fun r => keep r) v -> separatedb (regions v) ->
    locate v L = Some (existT _ t p) -> forall K : 'End('Ht t),
    exists E : 'SO('Ht (layout_type (observed keep L))), forall rho : Density L,
      reduction keep L (formso (lift_operator p K) rho) = E (reduction keep L rho).

(* Projection onto a sublayout, in the computational basis. A matrix unit
   survives the trace precisely when its two discarded components coincide. *)
Module LayoutProjection.
Section Filter.
Variable keep : Root -> bool.

Local Notation V := (fun L => eval_qtype (layout_type L)).
Local Notation cut := (observed keep).

Fixpoint visible (L : Layout) : V L -> V (cut L).
Proof.
case: L=> [|[r t] L].
- exact id.
- rewrite /observed -/observed.
  case: (keep r).
  + exact (fun x => (x.1, visible L x.2)).
  + exact (fun x => visible L x.2).
Defined.

Fixpoint fill (L : Layout) : V (cut L) -> V L.
Proof.
case: L=> [|[r t] L].
- exact id.
- rewrite /observed -/observed.
  case: (keep r).
  + exact (fun x => (x.1, fill L x.2)).
  + exact (fun x => (witness (eval_qtype t), fill L x)).
Defined.

Fixpoint same (L : Layout) : V L -> V L -> bool.
Proof.
case: L=> [|[r t] L].
- exact (fun _ _ => true).
- exact (fun x y => if keep r then same L x.2 y.2
    else (x.1 == y.1) && same L x.2 y.2).
Defined.

Lemma visible_fill L : cancel (@fill L) (@visible L).
Proof.
elim: L=> [|[r t] L IH] //.
rewrite /fill -/fill /visible -/visible /observed -/observed.
case: (keep r)=> /=.
- by case=> a b; rewrite IH.
- by move=> x; rewrite IH.
Qed.

Lemma unit_tensor (A B : ihbFinType) (x y : A) (z w : B) :
  [> t2tv (x, z); t2tv (y, w) <] =
  @tensor2.tenf _ _ _ _ (product_space A B) (product_space A B)
    [> t2tv x; t2tv y <] [> t2tv z; t2tv w <].
Proof.
rewrite tenf_out.
by rewrite -!tentv_t2tv.
Qed.

Lemma reduce_unit L (x y : V L) :
  reduction keep L [> t2tv x; t2tv y <] =
  if @same L x y then [> t2tv (@visible L x); t2tv (@visible L y) <] else 0.
Proof.
elim: L x y=> [|[r t] L IH] x y; first by rewrite /reduction id_soE.
case: x=> a x; case: y=> b y.
rewrite /reduction -/reduction /same -/same /visible -/visible /observed -/observed.
case: (keep r)=> /=.
- rewrite unit_tensor.
  rewrite (@tenso_apply _ _ _ _ (product_space (eval_qtype t) (V L))
    (product_space (eval_qtype t) (V (cut L))) \:1 (reduction keep L)).
  rewrite id_soE IH.
  case: (same _ _); first by rewrite unit_tensor.
  by rewrite tenf0.
- rewrite comp_soE discard_soE /discard unit_tensor ptracef1_tens outp_trlf t2tv_dot eq_sym.
  rewrite linearZ.
  change (((a == b)%:R : hermitian.C) *: reduction keep L [> t2tv x; t2tv y <] =
    if (a == b) && same L x y then [> t2tv (visible L x); t2tv (visible L y) <] else 0).
  by rewrite IH; case: (a == b)=> /=; rewrite ?scale0r ?scale1r.
Qed.

(* These three equations are preserved by pairing and by both projections.
   They allow noncontiguous registers and entangled input states. *)
Record supported L t (p : Coordinates (layout_type L) t) : Prop := {
  read_visible : forall x y, visible L x = visible L y -> read_basis p x = read_basis p y;
  write_visible : forall x y a, visible L x = visible L y ->
    visible L (write_basis p x a) = visible L (write_basis p y a);
  same_write : forall x y a b, same L (write_basis p x a) (write_basis p y b) = same L x y
}.

Arguments supported {L t} _.

Lemma composed L t u (p : Coordinates (layout_type L) t) (q : Coordinates t u) :
  supported p -> supported (compose_coords p q).
Proof.
move=> [R W S].
constructor.
- by move=> x y H; rewrite /compose_coords /= (R x y H).
- move=> x y a H.
  rewrite /compose_coords /= (R x y H).
  exact: W.
- by move=> x y a b; rewrite /compose_coords /= S.
Qed.

Lemma paired L t u (p : Coordinates (layout_type L) t) (q : Coordinates (layout_type L) u) :
  supported p -> supported q -> supported (pair_coords p q).
Proof.
move=> [R W S] [A B C].
constructor.
- by move=> x y H; rewrite /pair_coords /= (R x y H) (A x y H).
- move=> x y a H.
  rewrite /pair_coords /=.
  apply: B.
  exact: W.
- by move=> x y a b; rewrite /pair_coords /= C S.
Qed.

Definition supports L (q : option (Located (layout_type L))) :=
  if q is Some (existT _ p) then supported p else True.

Arguments supports {L} _.

Lemma below L t (p : Coordinates (layout_type L) t) (o : option (Located t)) :
  supported p -> supports (descend p o).
Proof.
case: o=> [[u q]|] //=.
exact: composed.
Qed.

Lemma head_supported r t L : keep r ->
  @supported ((r, t) :: L) t (left_coords t (layout_type L)).
Proof.
move=> H.
constructor.
- move=> [a x] [b y].
  rewrite /visible -/visible /observed -/observed H /=.
  by move=> [->].
- move=> [a x] [b y] c.
  rewrite /visible -/visible /observed -/observed H /=.
  by move=> [_ ->].
- by move=> [a x] [b y] c d; rewrite /same -/same H.
Qed.

Lemma tail_supported r t L u (p : Coordinates (layout_type L) u) :
  supported p ->
  @supported ((r, t) :: L) u (compose_coords (right_coords t (layout_type L)) p).
Proof.
move=> [R W S].
constructor.
- move=> [a x] [b y].
  rewrite /visible -/visible /observed -/observed.
  case: (keep r)=> /=; last exact: R.
  move=> [_ H].
  exact: R.
- move=> [a x] [b y] c.
  rewrite /visible -/visible /observed -/observed.
  case: (keep r)=> /=; last exact: W.
  move=> [-> H].
  by rewrite (W x y c H).
- by move=> [a x] [b y] c d; rewrite /same -/same; case: (keep r)=> /=; rewrite S.
Qed.

Lemma root_supported r L : keep r -> supports (at_root r L).
Proof.
move=> H.
elim: L=> [|[s t] L IH] //.
rewrite /at_root -/at_root.
case E: root_eqb.
- apply root_eqb_spec in E.
  subst s.
  exact: head_supported.
- move: IH.
  case: (at_root r L)=> [[u p]|] //=.
  exact: tail_supported.
Qed.

Lemma locate_supported v L :
  QuantumFootprint.view (fun r => keep r) v -> supports (locate v L).
Proof.
elim: v=> [[r path]|a IH b JH] H.
- have K : keep r := H r path (or_introl erefl).
  move: (root_supported L K).
  rewrite /locate.
  case: (at_root r L)=> [[t p]|] //=; exact: below.
- have A : QuantumFootprint.view (fun r => keep r) a.
    move=> r path inside; apply: H; apply List.in_or_app; left; exact inside.
  have B : QuantumFootprint.view (fun r => keep r) b.
    move=> r path inside; apply: H; apply List.in_or_app; right; exact inside.
  move: (IH A) (JH B).
  rewrite /locate -/locate.
  case: (locate a L)=> [[t p]|] //=; case: (locate b L)=> [[u q]|] //=.
  case: coordinates_ok=> //=.
  exact: paired.
Qed.

(* Fill the discarded components with a fixed witness. The read and write
   laws below show why the particular choice of witness is immaterial. *)
Definition restrict L t (p : Coordinates (layout_type L) t) :
    Coordinates (layout_type (cut L)) t :=
  {| read_basis x := read_basis p (fill L x);
    write_basis x a := visible L (write_basis p (fill L x) a) |}.

Arguments restrict {L t} _.

Lemma restrict_read L t (p : Coordinates (layout_type L) t) x :
  supported p -> read_basis (restrict p) (visible L x) = read_basis p x.
Proof.
move=> [R W S].
rewrite /restrict /=.
apply: R.
exact: visible_fill.
Qed.

Lemma restrict_write L t (p : Coordinates (layout_type L) t) x a :
  supported p ->
  write_basis (restrict p) (visible L x) a = visible L (write_basis p x a).
Proof.
move=> [R W S].
rewrite /restrict /=.
apply: W.
exact: visible_fill.
Qed.

Lemma restrict_rw L t (p : Coordinates (layout_type L) t) :
  supported p -> coordinates_ok p ->
  forall x a, read_basis (restrict p) (write_basis (restrict p) x a) = a.
Proof.
move=> H Ok x a.
change (read_basis (restrict p) (visible L (write_basis p (fill L x) a)) = a).
rewrite restrict_read //.
exact: CoordinateChannels.read_write.
Qed.

(* Expand a single input basis vector along the addressed coordinates. *)
Lemma lift_basis w t (p : Coordinates w t) (K : 'End('Ht t)) x :
  (forall a b, read_basis p (write_basis p a b) = b) ->
  lift_operator p K (t2tv x) =
    \sum_(a : eval_qtype t) tf2mx K a (read_basis p x) *: t2tv (write_basis p x a).
Proof.
move=> RW.
rewrite [LHS](onb_vec t2tv) /lift_operator /=.
transitivity (\sum_(z | z == write_basis p x (read_basis p z))
  tf2mx K (read_basis p z) (read_basis p x) *: t2tv z).
- rewrite [RHS]big_mkcond; apply: eq_bigr=> z _.
  rewrite mx2tf_coord.
  by case: (z == _)=> //; rewrite scale0r.
- rewrite (reindex_onto (write_basis p x) (read_basis p)).
  + by move=> z /eqP->; rewrite RW.
  + rewrite /comp.
    under eq_bigl do rewrite !RW !eqxx.
    by apply: eq_bigr=> a _; rewrite RW.
Qed.

Lemma reduced_unit_action L t (p : Coordinates (layout_type L) t)
    (K : 'End('Ht t)) (x y : V L) :
  supported p -> coordinates_ok p ->
  reduction keep L (formso (lift_operator p K) [> t2tv x; t2tv y <]) =
  formso (lift_operator (restrict p) K) (reduction keep L [> t2tv x; t2tv y <]).
Proof.
move=> H Ok.
have A := CoordinateChannels.read_write p Ok.
have B := restrict_rw H Ok.
rewrite reduce_unit formsoE outp_compr outp_compl adjfK !lift_basis //.
case E: (same L x y).
- rewrite formsoE outp_compr outp_compl adjfK !lift_basis //.
  rewrite !restrict_read // !outp_suml linear_sum.
  apply: eq_bigr=> a _.
  rewrite !outp_sumr linear_sum.
  apply: eq_bigr=> b _.
  rewrite !restrict_write //.
  by rewrite !outpZl !outpZr !linearZ /= reduce_unit (same_write H) E !scalerA mulrC.
- rewrite linear0 outp_suml linear_sum /=.
  apply: big1=> a _.
  rewrite outp_sumr linear_sum /=.
  apply: big1=> b _.
  by rewrite outpZl outpZr !linearZ /= reduce_unit (same_write H) E !scaler0.
Qed.

Theorem projected_branch L v t (p : Coordinates (layout_type L) t)
    (K : 'End('Ht t)) (rho : Density L) :
  QuantumFootprint.view (fun r => keep r) v ->
  locate v L = Some (existT _ t p) ->
  reduction keep L (formso (lift_operator p K) rho) =
  formso (lift_operator (restrict p) K) (reduction keep L rho).
Proof.
move=> used located.
have H : supported p.
  have T := locate_supported L used.
  by rewrite located in T.
have Ok : coordinates_ok p.
  have T := locate_ok v L.
  by rewrite located in T.
rewrite [rho](onb_lfun2id t2tv) !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=.
apply: eq_bigr=> j _.
rewrite !linearZ /=.
by rewrite reduced_unit_action.
Qed.

Theorem projection : CoordinateProjectionLaw keep.
Proof.
move=> L v t p used _ located K.
exists (formso (lift_operator (restrict p) K))=> rho.
exact: projected_branch used located.
Qed.

End Filter.
End LayoutProjection.

Section Instance.
Variable keep : Root -> bool.

Lemma projected_sym h k : projected keep h k -> projected keep k h.
Proof.
move=> [L E]; split; by symmetry.
Qed.

Lemma same_reduction L (rho sigma : Density L) :
  projected keep (existT Density L rho) (existT Density L sigma) ->
  reduction keep L rho = reduction keep L sigma.
Proof.
move=> [_ E].
change (existT Density (observed keep L) (reduction keep L rho) =
  existT Density (observed keep L) (reduction keep L sigma)) in E.
exact (@inj_pair2_eq_dec Layout
  (fun x y => excluded_middle_informative (x = y)) Density
  (observed keep L) (reduction keep L rho) (reduction keep L sigma) E).
Qed.

Lemma projected_operator L v t (p : Coordinates (layout_type L) t) K rho sigma :
  QuantumFootprint.view (fun r => keep r) v -> separatedb (regions v) ->
  locate v L = Some (existT _ t p) ->
  projected keep (existT Density L rho) (existT Density L sigma) ->
  projected keep (existT Density L (formso (lift_operator p K) rho))
    (existT Density L (formso (lift_operator p K) sigma)).
Proof.
move=> V S P H.
split; first reflexivity.
move: (@LayoutProjection.projection keep L v t p V S P K)=> [E HE].
rewrite /reduced_store !HE (same_reduction H).
reflexivity.
Qed.

Lemma optional_operator t v (K : 'End('Ht t)) h k :
  QuantumFootprint.view (fun r => keep r) v -> projected keep h k ->
  ExecutionLocality.option_rel (projected keep)
    (@with_coords t v h (fun w p rho => formso (lift_operator p K) rho))
    (@with_coords t v k (fun w p rho => formso (lift_operator p K) rho)).
Proof.
intros V H; destruct h as [L rho]; destruct k as [L' sigma].
destruct H as [eqL E]; cbn in eqL; subst L'.
rewrite /with_coords.
case S: (separatedb (regions v)); last exact I.
case P: (locate v L)=> [[u p]|]; last exact I.
case: eqP=> [eqt|ne]; last exact I.
subst u.
cbn [ExecutionLocality.option_rel eq_rect].
eapply (@projected_operator L v t p K rho sigma); try eassumption.
by split.
Qed.

Lemma optional_reset t v (psi : 'NS('Ht t)) h k :
  QuantumFootprint.view (fun r => keep r) v -> projected keep h k ->
  ExecutionLocality.option_rel (projected keep) (@on_init t v psi h) (@on_init t v psi k).
Proof.
intros V H; destruct h as [L rho]; destruct k as [L' sigma].
destruct H as [eqL E]; cbn in eqL; subst L'.
rewrite /on_init /with_coords.
case S: (separatedb (regions v)); last exact I.
case P: (locate v L)=> [[u p]|]; last exact I.
case: eqP=> [eqt|ne]; last exact I.
subst u.
cbn [ExecutionLocality.option_rel eq_rect].
split; first reflexivity.
rewrite /reduced_store !linear_sum /=.
congr (existT Density _ _).
apply: eq_bigr=> i _.
move: (@LayoutProjection.projection keep L v t p V S P [>psi; t2tv i<])=> [F HF].
rewrite !HF.
congr (F _).
apply: same_reduction.
by split.
Qed.

Lemma option_from_forward {A : Type} (R : A -> A -> Prop) (a b : option A) :
  (forall x, a = Some x -> exists y, b = Some y /\ R x y) ->
  (forall y, b = Some y -> exists x, a = Some x) ->
  ExecutionLocality.option_rel R a b.
Proof.
move=> AB BA; case E: a=> [x|]; case F: b=> [y|]; try exact I.
- move: (AB x E)=> [z [Z H]]; rewrite F in Z; injection Z=> Y; subst z; exact H.
- move: (AB x E)=> [z [Z _]]; rewrite F in Z; discriminate.
- move: (BA y F)=> [z Z]; rewrite E in Z; discriminate.
Qed.

Lemma allocation_related n t h k : keep (LocalRoot n) -> projected keep h k ->
  ExecutionLocality.option_rel (projected keep)
    (alloc (LocalRoot n) t h) (alloc (LocalRoot n) t k).
Proof.
move=> L H.
apply: option_from_forward.
- exact (@projected_alloc keep (LocalRoot n) t h k L H).
- move=> y Y.
  have [x [X _]] := @projected_alloc keep (LocalRoot n) t k h L (projected_sym H) y Y.
  by exists x.
Qed.

Lemma release_related L h k : projected keep h k ->
  ExecutionLocality.option_rel (projected keep) (release_to L h) (release_to L k).
Proof.
move=> H.
apply: option_from_forward.
- exact (@projected_release keep L h k H).
- move=> y Y.
  have [x [X _]] := @projected_release keep L k h (projected_sym H) y Y.
  by exists x.
Qed.

Theorem projected_heap_laws : (forall n, keep (LocalRoot n)) ->
  ExecutionLocality.HeapLaws (fun r => keep r) (projected keep).
Proof.
move=> locals.
constructor.
- by move=> h k [H _].
- exact: projected_trace.
- exact: projected_scale.
- move=> n t h k H; exact: allocation_related (locals n) H.
- exact: release_related.
- exact: optional_reset.
- move=> t v U h k V H; exact: optional_operator V H.
- move=> t out v M i h k V H; exact: optional_operator V H.
Qed.

End Instance.

Unset Implicit Arguments.

(* A protected dictionary may contain arbitrary native values. Quantum state,
   including all correlations, is unchanged by this classical intervention. *)
Section Frame.
Variable protected : Name.
Variable replacement : Name -> option Value.

Definition patch_globals (g : GlobalsStore) : GlobalsStore :=
  fun m x => if String.eqb m protected then replacement x else g m x.

Definition patch (s : State) :=
  MkState (patch_globals (globals s)) (locals s) (references s) (heap s) (fresh_id s).

Definition avoids (o : option Name) := o <> Some protected.

Lemma patch_with_heap s h : patch (with_heap s h) = with_heap (patch s) h.
Proof.
reflexivity.
Qed.

Lemma patch_with_locals s l : patch (with_locals s l) = with_locals (patch s) l.
Proof.
reflexivity.
Qed.

Lemma read_patch o s x : avoids o -> read_value o (patch s) x = read_value o s x.
Proof.
intros H.
unfold read_value, patch; cbn.
destruct (slot x (locals s)); [reflexivity|].
destruct o as [m|]; [|reflexivity].
unfold patch_globals.
destruct (String.eqb m protected) eqn:E; [|reflexivity].
apply String.eqb_eq in E.
subst.
contradiction.
Qed.

Lemma value_patch o s e : avoids o -> value_of o (patch s) e = value_of o s e.
Proof.
intro H; induction e; cbn [value_of]; try reflexivity.
- now apply read_patch.
- now rewrite IHe.
- now rewrite IHe1 IHe2.
Qed.

Lemma typed_patch T o s e : avoids o -> typed_value T o (patch s) e = typed_value T o s e.
Proof.
intros H; unfold typed_value; now rewrite value_patch.
Qed.

Lemma values_patch o s es : avoids o -> values_of o (patch s) es = values_of o s es.
Proof.
intro H; induction es; cbn [values_of]; [reflexivity|now rewrite value_patch // IHes].
Qed.

Lemma store_patch o s x v : avoids o ->
  store_value o (patch s) x v = option_map patch (store_value o s x v).
Proof.
intros H.
unfold store_value.
cbn [patch globals locals references heap fresh_id].
destruct (slot x (locals s)); [reflexivity|].
destruct o as [m|]; [|reflexivity].
cbn [option_map patch globals locals references heap fresh_id].
f_equal.
unfold patch; cbn.
f_equal.
unfold patch_globals.
apply functional_extensionality; intro k.
apply functional_extensionality; intro y.
destruct (String.eqb k protected) eqn:E, (String.eqb k m) eqn:F; cbn; try reflexivity.
apply String.eqb_eq in E.
apply String.eqb_eq in F.
subst; contradiction.
Qed.

Lemma write_patch o dst v s : avoids o ->
  write_value o dst v (patch s) = option_map patch (write_value o dst v s).
Proof.
intro H; revert v s; induction dst as [|x|A B a IHa b IHb]; intros v s; cbn [write_value].
- reflexivity.
- now apply store_patch.
- destruct (as_type (A * B)%type v) as [pair|]; cbn [bind option_map]; [|reflexivity].
  rewrite IHa.
  destruct (write_value o a (Box (fst pair)) s); cbn [bind option_map]; [|reflexivity].
  apply IHb.
Qed.

Lemma declare_patch d e o s : avoids o ->
  declare_value d e o (patch s) = option_map patch (declare_value d e o s).
Proof.
intro H; unfold declare_value; cbn [patch globals locals references heap fresh_id].
destruct (slot (decl_name d) (locals s)); [reflexivity|].
destruct e as [e|]; [|reflexivity].
rewrite typed_patch; [exact H|].
destruct (typed_value (decl_type d) o s e); reflexivity.
Qed.

Lemma scope_patch s t :
  scope_exit (patch s) (patch t) = option_map patch (scope_exit s t).
Proof.
unfold scope_exit; cbn [patch globals locals references heap fresh_id].
destruct (release_to (projT1 (heap s)) (heap t)); reflexivity.
Qed.

Lemma return_patch s t :
  return_to (patch s) (patch t) = option_map patch (return_to s t).
Proof.
unfold return_to; cbn [patch globals locals references heap fresh_id].
destruct (release_to (projT1 (heap s)) (heap t)); reflexivity.
Qed.

Lemma enter_patch p args views s :
  enter_proc p args views (patch s) = option_map patch (enter_proc p args views s).
Proof.
unfold enter_proc; cbn [patch globals locals references heap fresh_id].
destruct (andb _ _); [|reflexivity].
destruct (bind_classical (proc_parameters p) args); cbn [bind]; [|reflexivity].
destruct (bind_qargs (proc_qparameters p) views); reflexivity.
Qed.

Lemma fresh_patch d s : fresh_quantum d (patch s) = option_map patch (fresh_quantum d s).
Proof.
unfold fresh_quantum; cbn [patch globals locals references heap fresh_id].
destruct (references s (qdecl_name d)); [reflexivity|].
destruct (alloc (LocalRoot (fresh_id s)) (qdecl_type d) (heap s)); reflexivity.
Qed.

Lemma single_patch s r : single_view (patch s) r = single_view s r.
Proof.
reflexivity.
Qed.

Lemma sample_patch T o dst e i s : avoids o ->
  sample_index T o dst e i (patch s) = option_map patch (sample_index T o dst e i s).
Proof.
intro H; unfold sample_index.
rewrite typed_patch; [exact H|].
destruct (typed_value (Distribution T) o s e) as [d|]; cbn [bind option_map]; [|reflexivity].
destruct (sample_outcome d i); cbn [bind option_map]; [|reflexivity].
rewrite <- patch_with_heap.
apply write_patch; exact H.
Qed.

Lemma init_patch o r e s : avoids o ->
  init_view o r e (patch s) = option_map patch (init_view o r e s).
Proof.
intro H; unfold init_view.
rewrite single_patch.
cbn [patch globals locals references heap fresh_id].
destruct (single_view s r); cbn [bind option_map]; [|reflexivity].
destruct (view_type v (heap s)); cbn [bind option_map]; [|reflexivity].
rewrite typed_patch; [exact H|].
destruct (typed_value (typing.Ket q) o s e) as [psi|]; cbn [bind option_map]; [|reflexivity].
destruct (on_init v psi (heap s)); reflexivity.
Qed.

Lemma apply_patch o r e s : avoids o ->
  apply_view o r e (patch s) = option_map patch (apply_view o r e s).
Proof.
intro H; unfold apply_view.
rewrite single_patch.
cbn [patch globals locals references heap fresh_id].
destruct (single_view s r); cbn [bind option_map]; [|reflexivity].
destruct (view_type v (heap s)); cbn [bind option_map]; [|reflexivity].
rewrite typed_patch; [exact H|].
destruct (typed_value (typing.Gate q) o s e) as [U|]; cbn [bind option_map]; [|reflexivity].
destruct (on_gate v U (heap s)); reflexivity.
Qed.

Lemma measure_patch o out dst e r i s : avoids o ->
  measure_index o out dst e r i (patch s) = option_map patch (measure_index o out dst e r i s).
Proof.
intro H; unfold measure_index.
rewrite single_patch.
cbn [patch globals locals references heap fresh_id].
destruct (single_view s r); cbn [bind option_map]; [|reflexivity].
destruct (view_type v (heap s)); cbn [bind option_map]; [|reflexivity].
rewrite typed_patch; [exact H|].
destruct (typed_value (typing.Instrument out q) o s e) as [M|]; cbn [bind option_map];
  [|reflexivity].
destruct (List.nth_error _ i) as [x|]; cbn [bind option_map]; [|reflexivity].
destruct (on_measure v M x (heap s)); cbn [bind option_map]; [|reflexivity].
rewrite <- patch_with_heap.
apply write_patch; exact H.
Qed.

End Frame.

(* Closure includes every actual callee, not only the first external entry. *)
Definition ProcAvoids (protected : Name) (p : Proc) : Prop :=
  avoids protected (owner_name p) /\
  forall q, CallChain p q -> avoids protected (owner_name q).

Definition CallsAvoid (protected : Name) (c : Cmd) : Prop :=
  forall q, In q (calls c) -> ProcAvoids protected q.

Lemma proc_calls_avoid protected p : ProcAvoids protected p ->
  CallsAvoid protected (proc_body p).
Proof.
intros [H HC] q Hq; split.
- apply HC.
  now constructor.
- intros r Hr; apply HC.
  eapply ChainStep; eassumption.
Qed.

Lemma calls_avoid_seq protected a b : CallsAvoid protected (CSeq a b) ->
  CallsAvoid protected a /\ CallsAvoid protected b.
Proof.
unfold CallsAvoid; cbn [calls]; intros H; split; intros q Hq; apply H; apply in_or_app; tauto.
Qed.

Lemma calls_avoid_if protected e a b : CallsAvoid protected (CIf e a b) ->
  CallsAvoid protected a /\ CallsAvoid protected b.
Proof.
exact (calls_avoid_seq protected a b).
Qed.

Theorem eval_route_patch protected replacement route o c s :
  avoids protected o -> CallsAvoid protected c ->
  eval_route route o c (patch protected replacement s) =
  option_map (patch protected replacement) (eval_route route o c s).
Proof.
revert o c s.
induction route as [|i|route IH|a IHa b IHb]; intros o c s Ho HC;
  destruct c; cbn [eval_route]; try reflexivity.
- now apply declare_patch.
- rewrite value_patch; [exact Ho|].
  destruct (value_of o s e); cbn [bind option_map]; [apply write_patch; exact Ho|reflexivity].
- rewrite typed_patch; [exact Ho|].
  destruct (typed_value bool o s e) as [v|]; cbn [bind option_map]; [destruct v|]; reflexivity.
- apply fresh_patch.
- apply init_patch; exact Ho.
- apply apply_patch; exact Ho.
- apply sample_patch; exact Ho.
- apply measure_patch; exact Ho.
- rewrite IH //.
  destruct (eval_route route o c s); cbn [bind option_map]; [apply scope_patch|reflexivity].
- rewrite typed_patch; [exact Ho|].
  destruct (typed_value bool o s e) as [v|]; cbn [bind option_map]; [|reflexivity].
  destruct (calls_avoid_if _ _ _ _ HC) as [Ha Hb].
  destruct v; rewrite IH //;
    destruct (eval_route route o _ s); cbn [bind option_map]; try reflexivity;
      apply scope_patch.
- rewrite values_patch; [exact Ho|].
  destruct (values_of o s l) as [args|]; cbn [bind option_map]; [|reflexivity].
  change (references (patch protected replacement s)) with (references s).
  destruct (checked_registers (references s) l0) as [views|]; cbn [bind option_map];
    [|reflexivity].
  rewrite enter_patch.
  destruct (enter_proc p0 args views s) as [start|]; cbn [bind option_map]; [|reflexivity].
  assert (Hp : ProcAvoids protected p0) by (apply HC; left; reflexivity).
  rewrite IH; [exact (proj1 Hp)|now apply proc_calls_avoid|].
  destruct (eval_route route (owner_name p0) (proc_body p0) start) as [done|];
    cbn [bind option_map]; [|reflexivity].
  rewrite typed_patch; [exact (proj1 Hp)|].
  destruct (typed_value (proc_result p0) (owner_name p0) done (proc_return p0)) as [x|];
    cbn [bind option_map]; [|reflexivity].
  rewrite return_patch.
  destruct (return_to s done) as [returned|]; cbn [bind option_map]; [apply write_patch;
    exact Ho|reflexivity].
- destruct (calls_avoid_seq _ _ _ HC) as [Ha Hb].
  rewrite IHa //.
  destruct (eval_route a o c1 s); cbn [bind option_map]; [apply IHb; assumption|reflexivity].
- rewrite typed_patch; [exact Ho|].
  destruct (typed_value bool o s e) as [v|]; cbn [bind option_map]; [|reflexivity].
  destruct v; cbn [option_map]; [|reflexivity].
  rewrite IHa //.
  destruct (eval_route a o c s) as [done|]; cbn [bind option_map]; [|reflexivity].
  rewrite scope_patch.
  destruct (scope_exit s done); cbn [bind option_map]; [apply IHb; assumption|reflexivity].
Qed.

Theorem run_proc_patch protected replacement route p args views s :
  ProcAvoids protected p ->
  run_proc route p args views (patch protected replacement s) =
  option_map (fun sv => (patch protected replacement (fst sv), snd sv))
    (run_proc route p args views s).
Proof.
intro Hp.
unfold run_proc.
rewrite enter_patch.
destruct (enter_proc p args views s) as [start|]; cbn [bind option_map]; [|reflexivity].
rewrite eval_route_patch; [exact (proj1 Hp)|now apply proc_calls_avoid|].
destruct (eval_route route (owner_name p) (proc_body p) start) as [done|];
  cbn [bind option_map]; [|reflexivity].
rewrite typed_patch; [exact (proj1 Hp)|].
destruct (typed_value (proc_result p) (owner_name p) done (proc_return p)) as [x|];
  cbn [bind option_map]; [|reflexivity].
rewrite return_patch.
destruct (return_to s done); reflexivity.
Qed.

Theorem procedure_probability_patch protected replacement p args views s event :
  ProcAvoids protected p ->
  procedure_probability p args views (patch protected replacement s) event =
  procedure_probability p args views s event.
Proof.
intro Hp.
unfold procedure_probability, route_sum.
f_equal.
apply functional_extensionality; intro route.
rewrite run_proc_patch; [exact Hp|].
destruct (run_proc route p args views s) as [[t v]|]; reflexivity.
Qed.

Lemma patch_original protected s : patch protected (globals s protected) s = s.
Proof.
destruct s as [g l r h n]; unfold patch; cbn.
f_equal.
apply functional_extensionality; intro m; apply functional_extensionality; intro x.
unfold patch_globals.
destruct (String.eqb m protected) eqn:E; [|reflexivity].
now apply String.eqb_eq in E; subst.
Qed.

Theorem procedure_preserves_protected protected route (p : Proc) args views
  (s t : State) (v : Value) :
  ProcAvoids protected p -> run_proc route p args views s = Some (t, v) ->
  globals t protected = globals s protected.
Proof.
intros Hp Hrun.
pose proof (run_proc_patch protected (globals s protected) route p args views s Hp) as E.
rewrite (patch_original protected s) in E.
rewrite Hrun in E.
cbn [option_map] in E.
injection E as Et.
apply (f_equal (fun t => globals t protected)) in Et.
cbn [patch patch_globals globals] in Et.
unfold patch_globals in Et; rewrite String.eqb_refl in Et.
exact Et.
Qed.

(* Permission policies refer to actual origins/procedures. Owner exclusion is
   an explicit property of that policy and therefore respects shared state. *)
Theorem audited_proc_avoids protected permit p :
  Audit permit p -> avoids protected (owner_name p) ->
  (forall A f B g, permit A f B g -> avoids protected (owner_name g)) ->
  ProcAvoids protected p.
Proof.
intros Hentry Hown Hpolicy; split; [exact Hown|].
intros q Hchain.
destruct (every_call_chain_is_authorized permit p q Hchain Hentry)
  as [_ Hpath].
  clear Hentry Hown Hchain.
  induction Hpath.
- eapply Hpolicy; eassumption.
- exact IHHpath.
Qed.

Corollary permission_probability_noninterference protected replacement
  permit p args views s event :
  Audit permit p -> avoids protected (owner_name p) ->
  (forall A f B g, permit A f B g -> avoids protected (owner_name g)) ->
  procedure_probability p args views (patch protected replacement s) event =
  procedure_probability p args views s event.
Proof.
intros H Hown Hpolicy; apply procedure_probability_patch; eapply audited_proc_avoids;
  eassumption.
Qed.

Corollary permission_protects_state protected permit (p : Proc) route args views
  (s t : State) (v : Value) :
  Audit permit p -> avoids protected (owner_name p) ->
  (forall A f B g, permit A f B g -> avoids protected (owner_name g)) ->
  run_proc route p args views s = Some (t, v) ->
  globals t protected = globals s protected.
Proof.
intros H Hown Hpolicy Hr; eapply procedure_preserves_protected; [eapply audited_proc_avoids|];
  eassumption.
Qed.

(* Classical part of Definitions 27–31.  A declaration name is a store
   address.  call edges below still use actual coinductive procedures. *)
Module FieldAccess.
Section Field.
Variables (m x : Name).

Fixpoint reads e : Prop :=
  match e with EVar y => y = x | @ENative _ _ => False
  | @EApply _ _ _ a => reads a | EPair a b => reads a \/ reads b end.

Fixpoint writes d : Prop :=
  match d with PIgnore => False | PVar y => y = x
  | PPair _ _ a b => writes a \/ writes b end.

Definition source k e := k = ARead /\ reads e.

Definition target k d := k = AWrite /\ writes d.

Fixpoint uses k (c : Cmd) : Prop :=
  match c with
  | CSkip | CAbort | CQuantumDeclare _ => False
  | CSeq a b => uses k a \/ uses k b
  | CBlock a => uses k a
  | CDeclare _ e => match e with None => False | Some v => source k v end
  | CAssign d e | CSample _ d e | CMeasure _ d e _ => source k e \/ target k d
  | CIf e a b => source k e \/ uses k a \/ uses k b
  | CWhile e a => source k e \/ uses k a
  | CCall d _ es _ => Exists (source k) es \/ target k d
  | CQuantumInit _ e | CQuantumApply e _ => source k e
  end.

Definition declared (p : Proc) := owner_name p = Some m -> In x (names (fieldsC p)).

Definition marked S := access_owner S = Some m /\
  In x (access_globals S) /\ ~ In x (access_locals S).

Lemma member ys : access_name_member x ys = true <-> In x ys.
Proof.
unfold access_name_member.
rewrite existsb_exists.
split.
- intros [y [H E]].
  apply String.eqb_eq in E.
  now subst.
- intros H.
  exists x.
  split; [assumption|apply String.eqb_refl].
Qed.

Lemma field S k : marked S -> access_classical S k x = ([(k, ACField m x)], []).
Proof.
intros [O [G L]].
unfold access_classical.
rewrite O (proj2 (member _) G).
destruct (access_name_member x (access_locals S)) eqn:E; auto.
exfalso.
exact (L (proj1 (member _) E)).
Qed.

Lemma read_sound S k e : marked S -> source k e ->
  In (k, ACField m x) (fst (read_access_expr S e)).
Proof.
intros H [-> R].
induction e; simpl in R; cbn [read_access_expr]; try contradiction.
- subst.
  rewrite field; [exact H|].
  now left.
- now apply IHe.
- unfold access_join; cbn [fst].
  apply in_or_app; tauto.
Qed.

Lemma write_sound S k d : marked S -> target k d ->
  In (k, ACField m x) (fst (write_access_pattern S d)).
Proof.
intros H [-> R].
induction d; simpl in R; cbn [write_access_pattern]; try contradiction.
- subst.
  rewrite field; [exact H|].
  now left.
- unfold access_join; cbn [fst].
  apply in_or_app; tauto.
Qed.

Lemma arguments_sound S k es dst : marked S -> Exists (source k) es \/ target k dst ->
  In (k, ACField m x) (fst (fold_right access_join (write_access_pattern S dst)
    (map (read_access_expr S) es))).
Proof.
intro H.
induction es as [|e es IH]; cbn [map fold_right].
- intros [E|E]; [inversion E|now apply write_sound].
- unfold access_join at 1; cbn [fst].
  intros [E|E]; apply in_or_app.
  + inversion E; [left; now apply read_sound|right; apply IH; now left].
  + right; apply IH; now right.
Qed.

Lemma through S c K o G Q :
  LocalCmdTyped K o G Q c -> In x (names G) -> marked S ->
  In x (names (context_after G c)) /\ marked (access_exit (scan_access_cmd S c)).
Proof.
revert S G Q.
induction c as [| |c1 IHc1 c2 IHc2|c IHc|d init|dst e|A dst e|e c1 IHc1 c2 IHc2|e c IHc|dst p es
  rs|d|rr e|e rr|out dst e rr]; intros S G Q T X H; cbn [LocalCmdTyped] in T;
  cbn [ context_after scan_access_cmd access_combine access_primitive access_exit
    access_scope_release access_emit access_scan_result access_quantum_declare
    access_classical_declare ]; try exact (conj X H).
- destruct (IHc1 _ _ _ (proj1 T) X H) as [Y M].
  exact (IHc2 _ _ _ (proj2 T) Y M).
- split; [now right|].
  destruct H as [O [A L]].
  split; [exact O|].
  split; [exact A|].
  intros [E|E]; [|contradiction].
  apply (proj1 T).
  apply in_or_app.
  left.
  now rewrite E.
- destruct (access_registers _ _); exact (conj X H).
all: unfold access_quantum_primitive; destruct (access_registers _ _); exact (conj X H).
Qed.

Lemma scan_sound S c K o G Q k :
  LocalCmdTyped K o G Q c -> In x (names G) -> marked S -> uses k c ->
  In (k, ACField m x) (access_effects (scan_access_cmd S c)).
Proof.
revert S G Q.
induction c as [| |c1 IHc1 c2 IHc2|c IHc|d init|dst e|A dst e|e c1 IHc1 c2 IHc2|e c IHc|dst p es
  rs|d|rr e|e rr|out dst e rr]; intros S G Q T X H U; cbn [LocalCmdTyped] in T;
  cbn [uses] in U; try contradiction;
  cbn [scan_access_cmd access_combine access_primitive access_effects
    access_scope_release access_emit access_scan_result access_join fst].
- apply in_or_app.
  destruct U as [U|U].
  + left.
    exact (IHc1 _ _ _ (proj1 T) X H U).
  + destruct (through _ _ _ _ _ _ (proj1 T) X H) as [Y M].
    right.
    exact (IHc2 _ _ _ (proj2 T) Y M U).
- apply in_or_app.
  left.
  exact (IHc _ _ _ T X H U).
- destruct init; [now apply read_sound|contradiction].
- apply in_or_app.
  destruct U; [left; now apply read_sound|right; now apply write_sound].
- apply in_or_app.
  destruct U; [left; now apply read_sound|right; now apply write_sound].
- apply in_or_app.
  destruct U as [U|[U|U]].
  + left.
    now apply read_sound.
  + right.
    apply in_or_app.
    left.
    apply in_or_app.
    left.
    exact (IHc1 _ _ _ (proj1 (proj2 T)) X H U).
  + right.
    apply in_or_app.
    right.
    apply in_or_app.
    left.
    eapply IHc2; [exact (proj2 (proj2 T))|exact X|exact H|exact U].
- apply in_or_app.
  destruct U as [U|U].
  + left.
    now apply read_sound.
  + right.
    apply in_or_app.
    left.
    exact (IHc _ _ _ (proj2 T) X H U).
- destruct (access_registers _ _) eqn:E.
  + apply in_or_app.
    left.
    now apply arguments_sound.
  + now apply arguments_sound.
- apply in_or_app.
  left.
  now apply read_sound.
- apply in_or_app.
  left.
  now apply read_sound.
- apply in_or_app.
  left.
  apply in_or_app.
  destruct U; [left; now apply read_sound|right; now apply write_sound].
Qed.

Lemma split_names (a b : list Name) :
  NoDup (a ++ b) -> In x b -> ~ In x a.
Proof.
induction a as [|y a IH]; simpl; [tauto|].
intros N B [E|A]; inversion N; subst.
- apply H1.
  apply in_or_app.
  now right.
- eapply IH; eassumption.
Qed.

Lemma local_sound p k :
  LocalProcTyped p -> owner_name p = Some m -> In x (names (fieldsC p)) ->
  uses k (proc_body p) \/ source k (proc_return p) ->
  In (k, ACField m x) (LocalUses p).
Proof.
intros [N [_ [T _]]] O G U.
assert (X : In x (names (proc_parameters p ++ fieldsC p))).
{
  unfold names.
  rewrite map_app.
  apply in_or_app.
  now right.
}
assert (H : marked (access_entry p)).
{
  split; [exact O|].
  split; [exact G|].
  unfold names in N.
  rewrite map_app -app_assoc in N.
  eapply split_names; [exact N|].
  apply in_or_app.
  now left.
}
unfold LocalUses, scan_access_proc.
cbn [access_scope_release access_combine access_primitive access_scan_result access_effects].
apply in_or_app.
left.
apply in_or_app.
destruct U as [B|R].
- left.
  exact (scan_sound _ _ _ _ _ _ _ T X H B).
- right.
  apply read_sound; [exact (proj2 (through _ _ _ _ _ _ T X H))|exact R].
Qed.

(* Failed register resolution omits a site, which is why the validity
   hypothesis below must also cover any abstract rows. *)
Lemma sites S c : holds (access_constraints (scan_access_cmd S c)) ->
  map fst (access_calls (scan_access_cmd S c)) = calls c.
Proof.
revert S.
induction c; intros S H;
  cbn [calls scan_access_cmd access_scope_release access_combine access_primitive
    access_scan_result access_emit access_constraints access_calls] in *; try reflexivity.
- apply holds_app in H as [A B].
  rewrite map_app.
  f_equal; [exact (IHc1 _ A)|exact (IHc2 _ B)].
- now apply IHc.
- apply holds_app in H as [_ H].
  apply holds_app in H as [A B].
  cbn [app].
  rewrite map_app.
  f_equal; [exact (IHc1 _ A)|exact (IHc2 _ B)].
- apply holds_app in H as [_ H].
  now apply IHc.
- destruct (access_registers _ _) eqn:E; [reflexivity|].
  apply holds_app in H.
  destruct H as [_ [F _]].
  contradiction.
- unfold access_quantum_primitive; destruct (access_registers _ _); reflexivity.
- unfold access_quantum_primitive; destruct (access_registers _ _); reflexivity.
- unfold access_quantum_primitive; destruct (access_registers _ _); reflexivity.
Qed.

Definition Scans p := forall q, CallReach p q ->
  holds (access_constraints (scan_access_proc q)).

Lemma scanned_call p q : holds (access_constraints (scan_access_proc p)) ->
  DirectCall p q -> exists vs, In (q, vs) (access_calls (scan_access_proc p)).
Proof.
unfold DirectCall, scan_access_proc.
cbn [access_scope_release access_combine access_primitive access_scan_result
  access_constraints access_calls].
  intros H D.
  apply holds_app in H as [V _].
rewrite <- (sites _ _ V) in D.
apply in_map_iff in D.
destruct D as [[u vs] [E H]].
cbn in E.
subst u.
exists vs.
apply in_or_app.
now left.
Qed.

Lemma lift_field root p k :
  Scans root -> CallReach root p ->
  FullUses p (k, ACField m x) -> FullUses root (k, ACField m x).
Proof.
intros V R.
revert V.
induction R as [p|p q r D R IH]; intros V U; auto.
destruct (scanned_call p q (V p (CallRefl _)) D) as [vs H].
refine (FullUsesCall p (q, vs) (k, ACField m x) _ H _ (or_introl Logic.eq_refl)).
apply IH; [|exact U].
intros a A.
exact (V a (CallNext p q a D A)).
Qed.

Definition DeclaredAt root := forall q, CallReach root q -> declared q.

(* One reachable declaration suffices, including when different module
   objects with the same name share their globals. *)
Lemma shared_field root M :
  ProcWF root -> Reach (ProcNode root) (ModuleNode M) ->
  module_name M = m -> In x (names (module_globals M)) -> DeclaredAt root.
Proof.
intros W R E D q Q.
pose proof (ContextPreservation.proc_owner_reachable _ _
  (call_reach_reach root q Q)) as T.
unfold declared, owner_name, fieldsC.
destruct (proc_owner q) as [N|]; [|discriminate].
intros [= F].
rewrite (shared_declaration_has_one_schema _ N M (proj2 W) T R
  (Logic.eq_trans F (Logic.eq_sym E))).
exact D.
Qed.

Theorem reached_field root p k :
  ProcWF root -> Scans root -> DeclaredAt root -> CallReach root p ->
  owner_name p = Some m -> uses k (proc_body p) \/ source k (proc_return p) ->
  FullUses root (k, ACField m x).
Proof.
intros W V D R O U.
eapply lift_field; [exact V|exact R|].
apply FullUsesLocal.
exact (local_sound p k (proc_wf_typed _ W _ R) O (D p R O) U).
Qed.

Theorem strict_field policies table rows i vs root summary k :
  AbstractAccessContracts table rows -> holds (check_full_uses_root policies table rows i vs) ->
  nth_error table i = Some (root, summary) -> FullUses root (k, ACField m x) ->
  AccessAdmitted (policies k) (ACField m x).
Proof.
intros A C E F.
destruct (check_full_uses_root_allowed _ _ _ _ _ A C) as [p [s [H [_ P]]]].
rewrite E in H.
injection H as <- <-.
destruct (P _ F (k, ACField m x) (or_introl Logic.eq_refl)) as [B|[_ B]].
- discriminate.
- exact B.
Qed.

End Field.
End FieldAccess.

(* Classical fields at intermediate configurations. This includes a read
   of an uninitialised cell, even if no transition can follow the read.
   Mentions overapproximate the fields accessed by one instruction. *)
Module FieldPrefix.
Import Prefixes FieldAccess.

Section Tracking.
Variable x : Name.
Variable e : AccessKind.

Fixpoint tracked (p : Proc) (k : list Task) : Prop :=
  match k with
  | [] => True
  | Run c :: rest => (uses x e c -> uses x e (proc_body p)) /\ tracked p rest
  | Resume u dst _ :: rest =>
    (target x e dst -> uses x e (proc_body u)) /\ tracked u rest
  | _ :: rest => tracked p rest
  end.

Definition tracking z :=
  match z with At p k _ => tracked p k | Returned _ _ => True end.

Lemma track_step z y : Step z y -> tracking z -> tracking y.
Proof.
intro H; destruct H; cbn [tracking tracked initial uses]; try tauto.
destruct test; tauto.
Qed.

Lemma track_steps z y : Steps z y -> tracking z -> tracking y.
Proof.
induction 1; auto.
intro T.
apply IHSteps.
eapply track_step; eassumption.
Qed.

Definition mentions (z : Config) u :=
  match z with
  | At p (Run c :: _) _ => u = p /\ uses x e c
  | At p (Resume q dst _ :: _) _ =>
    (u = p /\ source x e (proc_return p)) \/ (u = q /\ target x e dst)
  | At p (Yield _ :: _) _ => u = p /\ source x e (proc_return p)
  | _ => False
  end.

Lemma current root args views s z u :
  Prefix root args views s z -> mentions z u ->
  CallReach root u /\ (uses x e (proc_body u) \/ source x e (proc_return u)).
Proof.
intros R M.
pose proof (track_steps _ _ R I) as T.
destruct z as [p [|a k] t|]; try contradiction.
pose proof (prefix_stack _ _ _ _ _ _ _ R) as K.
pose proof (path_reach _ _ _ (active_path _ _ _ _ _ _ _ R)) as P.
destruct a; cbn [tracking tracked mentions StackOK] in *; try contradiction.
- destruct M as [-> B].
  tauto.
- destruct M as [[-> A]|[-> B]]; [tauto|].
  split; [eapply path_reach; apply stack_path; exact (proj2 K)|tauto].
- destruct M as [-> A].
  tauto.
Qed.

Theorem prefix_field m root args views s z u :
  ProcWF root -> Scans root -> DeclaredAt m x root ->
  Prefix root args views s z -> mentions z u -> owner_name u = Some m ->
  FullUses root (e, ACField m x).
Proof.
intros W V D R M O.
destruct (current _ _ _ _ _ _ R M) as [P U].
exact (reached_field m x root u e W V D P O U).
Qed.
End Tracking.

Section Frame.
Variables m x : Name.

Definition memory z := match z with At _ _ s | Returned s _ => s end.

Definition cell s := globals s m x.

Lemma store o s y v t : store_value o s y v = Some t ->
  cell t <> cell s -> o = Some m /\ y = x.
Proof.
unfold store_value.
destruct (slot y (locals s)); [intros [= <-] H; now exfalso|].
destruct o as [n|]; [|discriminate].
intros [= <-].
unfold cell; cbn [globals].
destruct (andb _ _) eqn:E; [|tauto].
apply andb_true_iff in E as [A B].
apply String.eqb_eq in A, B.
subst.
auto.
Qed.

Lemma write o d v s t : write_value o d v s = Some t ->
  cell t <> cell s -> o = Some m /\ writes x d.
Proof.
revert v s t.
induction d; intros v s t H D; cbn [write_value] in H.
- injection H as ->.
  contradiction.
- eapply store; eassumption.
- destruct (as_type _ _) as [ab|]; cbn [bind] in H; try discriminate.
  destruct (write_value _ _ _ _) as [u|] eqn:U; cbn [bind] in H; try discriminate.
  destruct (Classical_Prop.classic (cell t = cell u)) as [E|E].
  + rewrite E in D.
    destruct (IHd1 _ _ _ U D).
    split; [assumption|now left].
  + destruct (IHd2 _ _ _ H E).
    split; [assumption|now right].
Qed.

Ltac resolve_primitive H :=
  repeat match type of H with
  | context [bind ?a ?f] => destruct a eqn:?; cbn [bind] in H; try discriminate
  end.

Lemma basic_change p c s t r :
  primitive c = true -> eval_route r (owner_name p) c s = Some t ->
  cell t <> cell s -> owner_name p = Some m /\ uses x AWrite c.
Proof.
intros B H D.
destruct c, r; cbn [primitive] in B; try discriminate;
  cbn [eval_route] in H; try discriminate.
- injection H as ->.
  contradiction.
- unfold declare_value in H.
  destruct (slot _ _) in H; try discriminate.
  destruct o; resolve_primitive H; injection H as <-; exfalso; now apply D.
- resolve_primitive H.
  destruct (write _ _ _ _ _ H D) as [O W].
  split; [exact O|right; split; auto].
- unfold sample_index in H.
  resolve_primitive H.
  destruct (write _ _ _ _ _ H D) as [O W].
  split; [exact O|right; split; auto].
- unfold fresh_quantum in H.
  destruct (references _ _) in H; try discriminate.
  resolve_primitive H.
  injection H as <-.
  exfalso; now apply D.
- unfold init_view in H.
  resolve_primitive H.
  injection H as <-.
  exfalso; now apply D.
- unfold apply_view in H.
  resolve_primitive H.
  injection H as <-.
  exfalso; now apply D.
- unfold measure_index in H.
  resolve_primitive H.
  destruct (write _ _ _ _ _ H D) as [O W].
  split; [exact O|right; split; auto].
Qed.

Lemma entry p args views s t : enter_proc p args views s = Some t -> cell t = cell s.
Proof.
unfold enter_proc.
destruct (andb _ _); [|discriminate].
intro H.
resolve_primitive H.
injection H as <-.
reflexivity.
Qed.

Lemma change_site z y : Step z y ->
  cell (memory y) <> cell (memory z) ->
  exists u, mentions x AWrite z u /\ owner_name u = Some m.
Proof.
intro H; destruct H; cbn [memory initial]; intro D; try (exfalso; apply D; reflexivity).
- exfalso.
  apply D.
  eapply entry; eassumption.
- destruct (basic_change _ _ _ _ _ H H0 D) as [O U].
  exists p.
  exact (conj (conj Logic.eq_refl U) O).
- unfold close in H.
  resolve_primitive H.
  injection H as <-.
  exfalso; now apply D.
- exfalso.
  apply D.
  eapply entry; eassumption.
- unfold restore in H0.
  resolve_primitive H0.
  injection H0 as <-.
  destruct (write _ _ _ _ _ H1 D) as [O W].
  exists p.
  split; [right; repeat split; auto|exact O].
- unfold restore in H0.
  resolve_primitive H0.
  injection H0 as <-.
  exfalso; now apply D.
Qed.

Theorem prefix_frame root args views s z :
  ProcWF root -> Scans root -> DeclaredAt m x root ->
  ~ FullUses root (AWrite, ACField m x) ->
  Prefix root args views s z -> cell (memory z) = cell s.
Proof.
intros W V D F H.
assert (A : forall y t, Steps y t -> Prefix root args views s y ->
  cell (memory t) = cell (memory y)).
{
  intros y t R.
  induction R as [|a b c S R IH]; intro P; [reflexivity|].
  rewrite IH; [eapply Prefixes.append; [exact P|now apply once]|].
  apply Classical_Prop.NNPP.
  intro N.
  destruct (change_site _ _ S N) as [u [M O]].
  exact (F (prefix_field x AWrite m _ _ _ _ _ _ W V D P M O)).
}
exact (A _ _ H (Here _)).
Qed.

Corollary strict_frame policies table rows i vs root summary args views s z :
  AbstractAccessContracts table rows ->
  holds (check_full_uses_root policies table rows i vs) ->
  nth_error table i = Some (root, summary) ->
  ~ AccessAdmitted (policies AWrite) (ACField m x) ->
  ProcWF root -> Scans root -> DeclaredAt m x root ->
  Prefix root args views s z -> cell (memory z) = cell s.
Proof.
intros A C E N W V D R.
eapply prefix_frame; [exact W|exact V|exact D| |exact R].
intro U.
apply N.
eapply strict_field; eassumption.
Qed.
End Frame.
End FieldPrefix.

(* Interpretation of the symbolic quantum views of Definitions 27 and 28.
   The correspondence changes with the current activation and scope. *)
Module QuantumAccess.
Record Interpretation := Interpret {
  actual : nat -> View;
  local_id : nat -> nat
}.

Definition root (I : Interpretation) r :=
  match r with
  | AGlobal m x => VRegion (GlobalRoot m x, [])
  | AFormal i => actual I i
  | ALocal i => VRegion (LocalRoot (local_id I i), [])
  end.

Fixpoint project (path : list bool) (v : View) :=
  match path with
  | [] => v
  | bit :: rest => project rest (if bit then second v else first v)
  end.

Fixpoint interpret (I : Interpretation) (v : AccessView) : View :=
  match v with
  | ARegion r path _ => project path (root I r)
  | APair a b => VPair (interpret I a) (interpret I b)
  end.

Lemma project_app p q v :
  project (p ++ q) v = project q (project p v).
Proof.
revert v; induction p; intro v; cbn; [reflexivity|apply IHp].
Qed.

Lemma first_sound I a b :
  access_first a = Some b -> interpret I b = first (interpret I a).
Proof.
destruct a as [r path t|x y].
- destruct t; cbn; try discriminate; intro H; inversion H; subst.
  cbn; rewrite project_app; reflexivity.
- cbn; intro HE; injection HE as <-; reflexivity.
Qed.

Lemma second_sound I a b :
  access_second a = Some b -> interpret I b = second (interpret I a).
Proof.
destruct a as [r path t|x y].
- destruct t; cbn; try discriminate; intro H; inversion H; subst.
  cbn; rewrite project_app; reflexivity.
- cbn; intro HE; injection HE as <-; reflexivity.
Qed.

Theorem project_sound I path a b :
  access_project path a = Some b ->
  interpret I b = project path (interpret I a).
Proof.
revert a; induction path as [|bit rest IH]; intro a; cbn.
- intro HE; injection HE as <-; reflexivity.
- destruct bit.
  + destruct (access_second a) as [x|] eqn:E; [|discriminate].
    intro H; rewrite (IH x H) (second_sound I a x E); reflexivity.
  + destruct (access_first a) as [x|] eqn:E; [|discriminate].
    intro H; rewrite (IH x H) (first_sound I a x E); reflexivity.
Qed.

Definition Agrees I env (runtime : QEnv) :=
  forall x v, access_qlookup x env = Some v -> runtime x = Some (interpret I v).

Lemma checked_sound I a v b w :
  interpret I a = v -> access_checked_view a = Some b -> checked_view v = Some w ->
  interpret I b = w.
Proof.
unfold access_checked_view, checked_view.
destruct (access_separatedb _), (separatedb _); try discriminate.
intros H HE HF; injection HE as <-; injection HF as <-; exact H.
Qed.

(* Aliasing between formals or with global fields can change the separation
   test. Each success premise is used independently. *)
Lemma resolve_sound I env runtime r :
  Agrees I env runtime ->
  forall a v, access_resolve env r = Some a -> resolve runtime r = Some v ->
  interpret I a = v.
Proof.
intro A; induction r as [x|r IH t JH|r IH|r IH]; intros a v; cbn.
- destruct (access_qlookup x env) as [u|] eqn:E; [|discriminate].
  rewrite (A x u E); apply checked_sound; reflexivity.
- destruct (access_resolve env r) as [u|] eqn:E; [|discriminate].
  destruct (access_resolve env t) as [w|] eqn:F; [|discriminate].
  destruct (resolve runtime r) as [b|] eqn:G; [|intros _ H; discriminate].
  destruct (resolve runtime t) as [c|] eqn:H; [|intros _ K; discriminate].
  apply checked_sound; cbn; f_equal; [apply IH|apply JH]; reflexivity.
- destruct (access_resolve env r) as [u|] eqn:E; [|discriminate].
  destruct (access_first u) as [w|] eqn:F; [|discriminate].
  destruct (resolve runtime r) as [b|] eqn:G; [|intros _ H; discriminate].
  apply checked_sound; rewrite (first_sound I _ _ F); f_equal; apply IH; reflexivity.
- destruct (access_resolve env r) as [u|] eqn:E; [|discriminate].
  destruct (access_second u) as [w|] eqn:F; [|discriminate].
  destruct (resolve runtime r) as [b|] eqn:G; [|intros _ H; discriminate].
  apply checked_sound; rewrite (second_sound I _ _ F); f_equal; apply IH; reflexivity.
Qed.

Lemma resolve_many_sound I env runtime rs :
  Agrees I env runtime ->
  forall args vs, access_resolve_many env rs = Some args ->
    resolve_many runtime rs = Some vs -> map (interpret I) args = vs.
Proof.
intro A; induction rs as [|r rs IH]; intros args vs; cbn.
- intros HE HF; injection HE as <-; injection HF as <-; reflexivity.
- destruct (access_resolve env r) as [a|] eqn:E; [|discriminate].
  destruct (access_resolve_many env rs) as [tail|] eqn:F; [|discriminate].
  destruct (resolve runtime r) as [v|] eqn:G; [|intros _ H; discriminate].
  destruct (resolve_many runtime rs) as [rest|] eqn:H; [|intros _ K; discriminate].
  intros HE HF; injection HE as <-; injection HF as <-; cbn; f_equal.
  + exact (resolve_sound I env runtime r A a v E G).
  + apply IH; reflexivity.
Qed.

Theorem registers_sound I env runtime rs args vs :
  Agrees I env runtime ->
  access_registers env rs = Some args ->
  checked_registers runtime rs = Some vs ->
  map (interpret I) args = vs.
Proof.
intro A; unfold access_registers, checked_registers.
destruct (access_resolve_many env rs) as [aa|] eqn:E; [|discriminate].
destruct (access_separatedb _) eqn:F; [|discriminate].
destruct (resolve_many runtime rs) as [vv|] eqn:G; [|intros _ H; discriminate].
destruct (separatedb _) eqn:H; [|intros _ K; discriminate].
intros HE HF; injection HE as <-; injection HF as <-;
  exact (resolve_many_sound I env runtime rs A aa vv E G).
Qed.

(* A single symbolic quantum effect can denote several runtime regions when
   a product formal receives a pair of unrelated roots. Preserve the order
   of the components and the kind of each access. *)
Definition locations I (effect : AccessEffect) : list (AccessKind * Region) :=
  match snd effect with
  | AQLocation r path _ =>
    map (pair (fst effect)) (regions (project path (root I r)))
  | _ => []
  end.

Lemma quantum_locations I k v :
  flat_map (locations I) (access_quantum k v) =
  map (pair k) (regions (interpret I v)).
Proof.
induction v as [r path t|a IH b JH]; cbn.
- rewrite app_nil_r; reflexivity.
- rewrite flat_map_app IH JH map_app; reflexivity.
Qed.

(* Successful substitution supplies both a real argument position and a
   successful typed projection. The conclusion is equality of runtime
   footprints, with no injectivity assumption on the interpretation. *)
Theorem substitute_formal I args i path expected k effects :
  access_substitute_effect args (k, AQLocation (AFormal i) path expected) =
    (effects, []) ->
  exists v,
    nth_error (map (interpret I) args) i = Some v /\
    flat_map (locations I) effects = map (pair k) (regions (project path v)).
Proof.
unfold access_substitute_effect; cbn [fst snd].
destruct (nth_error args i) as [a|] eqn:Ha; [|discriminate].
destruct (access_project path a) as [w|] eqn:Hw; [|discriminate].
destruct (same_qtype _ _) eqn:Ht; [|discriminate].
intro H; inversion H; subst.
exists (interpret I a); split.
- rewrite nth_error_map Ha; reflexivity.
- rewrite quantum_locations (project_sound I path a w Hw); reflexivity.
Qed.

Definition Binds (callee : Interpretation) (vs : list View) :=
  forall i v, nth_error vs i = Some v -> actual callee i = v.

Theorem call_substitution caller callee env runtime rs args vs i path expected k effects :
  Agrees caller env runtime ->
  access_registers env rs = Some args ->
  checked_registers runtime rs = Some vs ->
  Binds callee vs ->
  access_substitute_effect args (k, AQLocation (AFormal i) path expected) =
    (effects, []) ->
  flat_map (locations caller) effects =
    locations callee (k, AQLocation (AFormal i) path expected).
Proof.
intros A Hs Hr B Hsub.
destruct (substitute_formal caller args i path expected k effects Hsub)
  as [v [Hv E]].
rewrite (registers_sound caller env runtime rs args vs A Hs Hr) in Hv.
cbn [locations root snd fst]; rewrite (B i v Hv); exact E.
Qed.

End QuantumAccess.

Module QuantumCoverage.
Import Prefixes QuantumAccess.

(* Local names disappear under external observation. Separation is always
   checked on the real views before projecting away the local identifiers. *)
Definition external_root (r : Root) :=
  match r with GlobalRoot _ _ => r | LocalRoot _ => LocalRoot 0 end.

Fixpoint external_view (v : View) : View :=
  match v with
  | VRegion (r, w) => VRegion (external_root r, w)
  | VPair a b => VPair (external_view a) (external_view b)
  end.

Definition frame (vs : list View) :=
  Interpret (fun i => nth i (map external_view vs) (VRegion (LocalRoot 0, [])))
    (fun _ => 0).

Definition shape vs q (env : QEnv) :=
  forall x v, access_qlookup x q = Some v ->
    option_map external_view (env x) = Some (interpret (frame vs) v).

Lemma first_ext v : external_view (first v) = first (external_view v).
Proof.
destruct v as [[r w]|]; reflexivity.
Qed.

Lemma second_ext v : external_view (second v) = second (external_view v).
Proof.
destruct v as [[r w]|]; reflexivity.
Qed.

Lemma checked_ext I a v b w :
  interpret I a = external_view v -> access_checked_view a = Some b ->
  checked_view v = Some w -> interpret I b = external_view w.
Proof.
unfold access_checked_view, checked_view.
destruct (access_separatedb _), (separatedb _); try discriminate.
intros H HE HF; injection HE as <-; injection HF as <-; exact H.
Qed.

Lemma resolve_ext vs q env r :
  shape vs q env ->
  forall a v, access_resolve q r = Some a -> resolve env r = Some v ->
    interpret (frame vs) a = external_view v.
Proof.
intro A; induction r as [x|r IH t JH|r IH|r IH]; intros a v; cbn.
- destruct (access_qlookup x q) as [u|] eqn:E; [|discriminate].
  specialize (A x u E).
  destruct (env x) as [w|]; [|discriminate].
  apply checked_ext.
  now injection A.
- destruct (access_resolve q r) as [u|] eqn:E; [|discriminate].
  destruct (access_resolve q t) as [w|] eqn:F; [|discriminate].
  destruct (resolve env r) as [b|] eqn:G; [|intros _ H; discriminate].
  destruct (resolve env t) as [c|] eqn:H; [|intros _ K; discriminate].
  apply checked_ext; cbn; f_equal; [apply IH|apply JH]; reflexivity.
- destruct (access_resolve q r) as [u|] eqn:E; [|discriminate].
  destruct (access_first u) as [w|] eqn:F; [|discriminate].
  destruct (resolve env r) as [b|] eqn:G; [|intros _ H; discriminate].
  apply checked_ext.
  rewrite first_ext (first_sound _ _ _ F).
  f_equal; apply IH; reflexivity.
- destruct (access_resolve q r) as [u|] eqn:E; [|discriminate].
  destruct (access_second u) as [w|] eqn:F; [|discriminate].
  destruct (resolve env r) as [b|] eqn:G; [|intros _ H; discriminate].
  apply checked_ext.
  rewrite second_ext (second_sound _ _ _ F).
  f_equal; apply IH; reflexivity.
Qed.

Lemma registers_ext vs q env rs args views :
  shape vs q env -> access_registers q rs = Some args ->
  checked_registers env rs = Some views ->
  map (interpret (frame vs)) args = map external_view views.
Proof.
intro A; unfold access_registers, checked_registers.
destruct (access_resolve_many q rs) as [aa|] eqn:E; [|discriminate].
destruct (access_separatedb _) eqn:F; [|discriminate].
destruct (resolve_many env rs) as [vv|] eqn:G; [|intros _ H; discriminate].
destruct (separatedb _) eqn:H; [|intros _ K; discriminate].
intros HE HF; injection HE as <-; injection HF as <-; clear F H.
revert aa vv E G; induction rs as [|r rs IH]; intros aa vv; cbn.
- intros HE HF; injection HE as <-; injection HF as <-; reflexivity.
- destruct (access_resolve q r) as [a|] eqn:E; [|discriminate].
  destruct (access_resolve_many q rs) as [tail|] eqn:F; [|discriminate].
  destruct (resolve env r) as [v|] eqn:G; [|intros _ H; discriminate].
  destruct (resolve_many env rs) as [rest|] eqn:H; [|intros _ K; discriminate].
  intros HE HF; injection HE as <-; injection HF as <-; cbn; f_equal.
  + exact (resolve_ext vs q env r A a v E G).
  + apply IH; reflexivity.
Qed.

Lemma bind_ext vs ds args env i :
  (forall j v, nth_error args j = Some v -> actual (frame vs) (PeanoNat.Nat.add i j) =
    external_view v) ->
  bind_qargs ds args = Some env ->
  forall x, option_map external_view (env x) =
    option_map (interpret (frame vs)) (access_qlookup x (access_formals ds i)).
Proof.
revert args env i.
induction ds as [|d ds IH]; intros [|a args] env i H E x;
  cbn [bind_qargs] in E; try discriminate.
- injection E as <-.
  reflexivity.
- destruct (bind_qargs ds args) as [tail|] eqn:T; try discriminate.
  injection E as <-.
  unfold put_qenv.
  cbn [access_formals access_qlookup].
  destruct (String.eqb x (qdecl_name d)).
  + specialize (H 0 a Logic.eq_refl).
    rewrite PeanoNat.Nat.add_0_r in H.
    cbn [option_map interpret project root].
    now rewrite H.
  + apply (IH args tail (S i)); [|exact T].
    intros j v J.
    rewrite PeanoNat.Nat.add_succ_comm.
    exact (H (S j) v J).
Qed.

Lemma enter_shape p args vs s t :
  enter_proc p args vs s = Some t ->
  shape vs (access_qenv (access_entry p)) (references t).
Proof.
unfold enter_proc.
destruct (andb _ _); [|discriminate].
destruct (bind_classical _ _); cbn [bind]; [|discriminate].
destruct (bind_qargs _ _) as [env|] eqn:B; cbn [bind]; [|discriminate].
intros [= <-] x v H.
assert (J : forall j w, nth_error vs j = Some w ->
  actual (frame vs) (PeanoNat.Nat.add 0 j) = external_view w).
{
  intros j w E.
  unfold frame.
  cbn [actual PeanoNat.Nat.add].
  apply nth_error_nth.
  now rewrite nth_error_map E.
}
pose proof (bind_ext vs _ _ _ 0 J B x) as K.
cbn [access_qenv access_entry] in H.
cbn [references].
unfold merge_qenv.
assert (D : forall (a b : AccessQEnv),
  access_qlookup x (a ++ b) = match access_qlookup x a with
    | Some w => Some w | None => access_qlookup x b end).
{
  intros a b.
  induction a as [|[y u] a IH]; cbn; auto.
  destruct (String.eqb x y); auto.
}
rewrite D in H.
destruct (access_qlookup x (access_formals (proc_qparameters p) 0)).
- injection H as ->.
  destruct (env x); [exact K|discriminate].
- destruct (env x); [discriminate|].
  destruct (owner_name p) as [m|]; [|discriminate].
  revert H.
  induction (fieldsQ p) as [|d ds IH]; [discriminate|].
  cbn [global_qenv access_global_quantum map access_qlookup].
  unfold put_qenv.
  destruct (String.eqb x (qdecl_name d)); [intros [= <-]; reflexivity|apply IH].
Qed.

Definition part p scan :=
  holds (access_constraints scan) /\
  incl (access_effects scan) (LocalUses p) /\
  incl (access_calls scan) (access_calls (scan_access_proc p)).

Lemma split_part p a b :
  part p (access_combine a b) -> part p a /\ part p b.
Proof.
unfold part.
cbn [access_combine access_scan_result access_constraints access_effects access_calls].
intros [V [E C]].
apply holds_app in V as [U W].
split; split; try assumption; split; intros e H;
  [apply E|apply C|apply E|apply C]; apply in_or_app; auto.
Qed.

Lemma unclose p S a : part p (access_scope_release S a) -> part p a.
Proof.
intros [V [E C]].
split; [exact V|].
split; [|exact C].
intros e H.
apply E.
apply in_or_app.
now left.
Qed.

Lemma body_part p :
  holds (access_constraints (scan_access_proc p)) ->
  part p (scan_access_cmd (access_entry p) (proc_body p)).
Proof.
intro V.
assert (H : part p (scan_access_proc p)).
{
  split; [exact V|].
  split; apply incl_refl.
}
unfold scan_access_proc in H.
apply unclose in H.
now apply split_part in H as [H _].
Qed.

Definition valid_sub p args := forall e, FullUses p e ->
  exists es, access_substitute_effect args e = (es, []).

Definition compatible main :=
  FieldAccess.Scans main /\
  forall p, CallReach main p -> forall q args,
    In (q, args) (access_calls (scan_access_proc p)) -> valid_sub q args.

Definition occurs p vs k r := exists e,
  FullUses p e /\ In (k, r) (locations (frame vs) e).

Lemma project_region r path prefix :
  project path (VRegion (r, prefix)) = VRegion (r, prefix ++ path).
Proof.
revert prefix.
induction path as [|bit path IH]; intro w; cbn; [now rewrite app_nil_r|].
destruct bit; cbn; rewrite IH -app_assoc; reflexivity.
Qed.

Lemma sub_location I vs args e es k m x w :
  map (interpret I) args = map external_view vs ->
  access_substitute_effect args e = (es, []) ->
  In (k, (GlobalRoot m x, w)) (locations (frame vs) e) ->
  exists d, In d es /\ In (k, (GlobalRoot m x, w)) (locations I d).
Proof.
intros E B H.
destruct e as [j [| | |[u y|i|i] path t|]]; try contradiction.
- injection B as <-.
  exists (j, AQLocation (AGlobal u y) path t).
  split; [now left|exact H].
- destruct (substitute_formal I args i path t j es B) as [v [N L]].
  rewrite E in N.
  unfold locations in H.
  cbn [snd fst root] in H.
  assert (D : actual (frame vs) i = v).
  {
    unfold frame.
    cbn [actual].
    now apply nth_error_nth.
  }
  rewrite D in H.
  apply (proj1 (in_flat_map (locations I) es (k, (GlobalRoot m x, w)))).
  now rewrite L.
- cbn [locations fst snd root] in H.
  rewrite project_region in H.
  destruct H as [H|[]].
  discriminate.
Qed.

Lemma sub_call main p q vs views args :
  compatible main -> CallReach main p ->
  In (q, args) (access_calls (scan_access_proc p)) ->
  map (interpret (frame vs)) args = map external_view views ->
  forall k m x w, occurs q views k (GlobalRoot m x, w) ->
    occurs p vs k (GlobalRoot m x, w).
Proof.
intros [_ S] P H E k m x w [e [F L]].
destruct (S p P q args H e F) as [es B].
destruct (sub_location (frame vs) views args e es k m x w E B L) as [d [U R]].
exists d.
split; [|exact R].
eapply FullUsesCall with (call := (q, args)) (e := e); [exact H|exact F|].
cbn [snd].
now rewrite B.
Qed.

Lemma site_reachable p q args :
  holds (access_constraints (scan_access_proc p)) ->
  In (q, args) (access_calls (scan_access_proc p)) -> DirectCall p q.
Proof.
intros V H.
pose proof (proj1 (body_part p V)) as B.
unfold DirectCall.
rewrite <- (FieldAccess.sites _ _ B).
apply in_map_iff.
exists (q, args).
split; [reflexivity|].
unfold scan_access_proc in H.
cbn [access_scope_release access_combine access_primitive access_scan_result access_calls] in H.
now rewrite app_nil_r in H.
Qed.

Lemma write_frame o dst v s t :
  write_value o dst v s = Some t -> references t = references s /\ heap t = heap s.
Proof.
revert v s t.
induction dst; intros v s t E; cbn [write_value] in E.
- injection E as <-; now split.
- unfold store_value in E.
  destruct (slot _ _), o; try discriminate; injection E as <-; now split.
- destruct (as_type _ _) as [a|] eqn:A; cbn [bind] in E; try discriminate.
  destruct (write_value _ _ _ _) as [u|] eqn:F; cbn [bind] in E; try discriminate.
  destruct (IHdst2 _ _ _ E) as [R L].
  now rewrite R L; apply (IHdst1 _ _ _ F).
Qed.

Ltac open_bindings H :=
  repeat match type of H with
  | context [bind ?b ?f] => destruct b eqn:?; cbn [bind] in H; try discriminate
  end.

Lemma basic_shape p c s t route S vs :
  primitive c = true -> eval_route route (owner_name p) c s = Some t ->
  shape vs (access_qenv S) (references s) ->
  shape vs (access_qenv (access_exit (scan_access_cmd S c))) (references t).
Proof.
intros A H G.
destruct c as [| |a b|c|d init|dst e|T dst e|e a b|e c|dst q es rs|d|r e|e r|out dst e r],
  route; cbn [primitive] in A; try discriminate; cbn [eval_route] in H; try discriminate.
- injection H as <-.
  exact G.
- unfold declare_value in H.
  destruct (slot _ _) in H; try discriminate.
  destruct init; open_bindings H; injection H as <-; exact G.
- open_bindings H.
  rewrite (proj1 (write_frame _ _ _ _ _ H)).
  exact G.
- unfold sample_index in H.
  open_bindings H.
  rewrite (proj1 (write_frame _ _ _ _ _ H)).
  exact G.
- unfold fresh_quantum in H.
  destruct (references _ _) in H; try discriminate.
  open_bindings H.
  injection H as <-.
  intros x v L.
  cbn [access_qenv access_qlookup access_exit scan_access_cmd
    access_scan_result access_quantum_declare] in L.
  cbn [references].
  unfold put_qenv.
  destruct (String.eqb x (qdecl_name d)).
  + injection L as <-.
    reflexivity.
  + exact (G x v L).
- unfold init_view in H.
  open_bindings H.
  injection H as <-.
  cbn [scan_access_cmd access_combine access_scan_result access_exit].
  unfold access_quantum_primitive.
  destruct (access_registers _ _); exact G.
- unfold apply_view in H.
  open_bindings H.
  injection H as <-.
  cbn [scan_access_cmd access_combine access_scan_result access_exit].
  unfold access_quantum_primitive.
  destruct (access_registers _ _); exact G.
- unfold measure_index in H.
  open_bindings H.
  rewrite (proj1 (write_frame _ _ _ _ _ H)).
  cbn [scan_access_cmd access_combine access_scan_result access_exit].
  unfold access_quantum_primitive.
  destruct (access_registers _ _); exact G.
Qed.

Lemma call_data p S dst q es rs :
  part p (scan_access_cmd S (CCall dst q es rs)) ->
  exists args, access_registers (access_qenv S) rs = Some args /\
    In (q, args) (access_calls (scan_access_proc p)) /\
    incl (flat_map (access_quantum ABorrow) args) (LocalUses p) /\
    access_qenv (access_exit (scan_access_cmd S (CCall dst q es rs))) = access_qenv S.
Proof.
cbn [scan_access_cmd].
destruct (access_registers _ _) as [args|] eqn:F; intros [H [L C]].
- exists args.
  split; [reflexivity|].
  split; [apply C; now left|].
  split; [|reflexivity].
  intros e U.
  apply L.
  apply in_or_app.
  now right.
- apply holds_app in H as [_ [B _]].
  contradiction.
Qed.

Section Activation.
Variables (main : Proc) (input : list View).

Definition active p vs :=
  CallReach main p /\ forall k m x w,
    occurs p vs k (GlobalRoot m x, w) ->
    occurs main input k (GlobalRoot m x, w).

(* A continuation has to work for any concrete environment agreeing with
   the symbolic exit scope. A suspended scope stores its prior bindings.
   This permits shadow-free allocation and independent loop re-entry. *)
Fixpoint safe p stack env : Prop :=
  match stack with
  | [] => True
  | Begin _ vs :: _ => p = main /\ vs = input
  | Run c :: rest =>
    exists S vs, active p vs /\ shape vs (access_qenv S) env /\
      part p (scan_access_cmd S c) /\
      forall env', shape vs (access_qenv (access_exit (scan_access_cmd S c))) env' ->
        safe p rest env'
  | Close f :: rest => safe p rest (old_references f)
  | Resume caller _ f :: rest => safe caller rest (old_references f)
  | Yield _ :: _ => True
  end.

Definition invariant z :=
  match z with
  | At p stack s => safe p stack (references s)
  | Returned _ _ => True
  end.

Lemma consistent V : compatible main -> invariant V -> forall W,
  Step V W -> invariant W.
Proof.
intros C G W H.
destruct H; cbn [invariant initial safe] in G |- *.
- destruct G as [-> ->].
  exists (access_entry main), input.
  split.
  + split; [constructor|auto].
  + split; [eapply enter_shape; eassumption|].
    split.
    * apply body_part, (proj1 C).
      constructor.
    * auto.
- destruct G as [S [vs [_ [A [_ K]]]]].
  apply K.
  eapply basic_shape; eassumption.
- destruct G as [S [vs [P [A [B K]]]]].
  apply split_part in B as [L R].
  exists S, vs.
  split; [exact P|].
  split; [exact A|].
  split; [exact L|].
  intros env E.
  exists (access_exit (scan_access_cmd S a)), vs.
  split; [exact P|].
  split; [exact E|].
  split; [exact R|exact K].
- destruct G as [S [vs [P [A [B K]]]]].
  apply unclose in B.
  exists S, vs.
  split; [exact P|].
  split; [exact A|].
  split; [exact B|].
  intros.
  apply K.
  exact A.
- destruct G as [S [vs [P [A [B K]]]]].
  apply split_part in B as [_ B].
  apply split_part in B as [L R].
  apply unclose in L, R.
  destruct test.
  + exists S, vs.
    split; [exact P|].
    split; [exact A|].
    split; [exact L|].
    intros.
    apply K.
    exact A.
  + exists (access_exit (access_scope_release S (scan_access_cmd S a))), vs.
    split; [exact P|].
    split; [exact A|].
    split; [exact R|].
    intros.
    apply K.
    exact A.
- destruct G as [S [vs [P [A [B K]]]]].
  apply K.
  exact A.
- destruct G as [S [vs [P [A [B K]]]]].
  pose proof B as D.
  apply split_part in D as [_ D].
  apply unclose in D.
  exists S, vs.
  split; [exact P|].
  split; [exact A|].
  split; [exact D|].
  intros.
  exists S, vs.
  split; [exact P|].
  split; [exact A|].
  auto.
- unfold close in H.
  open_bindings H.
  injection H as <-.
  exact G.
- destruct G as [S [vs [[P U] [A [B K]]]]].
  destruct (call_data _ _ _ _ _ _ B) as [aa [F [N [_ E]]]].
  pose proof (registers_ext _ _ _ _ _ _ A F H0) as M.
  pose proof (site_reachable p q aa (proj1 C p P) N) as D.
  assert (R : CallReach main q).
  {
    eapply call_reach_trans; [exact P|now apply call_reach_direct].
  }
  exists (access_entry q), views.
  split.
  + split; [exact R|].
    intros k0 m x w J.
    apply U.
    exact (sub_call main p q vs views aa C P N M k0 m x w J).
  + split; [eapply enter_shape; exact H1|].
    split; [apply body_part; exact (proj1 C q R)|].
    intros.
    apply K.
    rewrite E.
    exact A.
- rewrite (proj1 (write_frame _ _ _ _ _ H1)).
  unfold restore in H0.
  open_bindings H0.
  injection H0 as <-.
  exact G.
- exact I.
Qed.

Theorem prefix_invariant args s z :
  compatible main -> Prefix main args input s z -> invariant z.
Proof.
intros C R.
assert (A : invariant (initial main args input s)) by (split; reflexivity).
unfold Prefix in R.
induction R; [assumption|].
apply IHR.
eapply consistent; eassumption.
Qed.

End Activation.

Inductive action : Cmd -> AccessKind -> list QReg -> Prop :=
| Init r e : action (CQuantumInit r e) AReset [r]
| Gate e r : action (CQuantumApply e r) AGate [r]
| Measure t dst e r : action (CMeasure t dst e r) AMeasure [r]
| Borrow dst q es rs : action (CCall dst q es rs) ABorrow rs.

Lemma action_data p S c k rs :
  action c k rs -> part p (scan_access_cmd S c) ->
  exists aa, access_registers (access_qenv S) rs = Some aa /\
    incl (flat_map (access_quantum k) aa) (LocalUses p).
Proof.
intros A B.
destruct A.
4: destruct (call_data _ _ _ _ _ _ B) as [aa [E [_ [L _]]]]; now exists aa.
all: apply split_part in B as [_ D]; unfold access_quantum_primitive in D;
  destruct (access_registers _ _) as [aa|] eqn:F;
  [exists aa; split; [reflexivity|exact (proj1 (proj2 D))]|
    destruct D as [[U _] _]; contradiction].
Qed.

Lemma named_external v m x w :
  In (GlobalRoot m x, w) (regions v) ->
  In (GlobalRoot m x, w) (regions (external_view v)).
Proof.
induction v as [[[u y|i] path]|a L b R]; cbn.
- auto.
- intros [H|[]]; discriminate.
- rewrite !in_app_iff.
  intuition.
Qed.

Lemma quantum_ext I vs args k m x w :
  map (interpret I) args = map external_view vs ->
  In (GlobalRoot m x, w) (all_regions vs) ->
  exists e, In e (flat_map (access_quantum k) args) /\
    In (k, (GlobalRoot m x, w)) (locations I e).
Proof.
intros E H.
apply in_flat_map in H as [v [V G]].
assert (T : In (external_view v) (map (interpret I) args)) by (rewrite E; now apply in_map).
apply in_map_iff in T as [a [A L]].
assert (D : In (k, (GlobalRoot m x, w)) (flat_map (locations I) (access_quantum k a))).
{
  rewrite quantum_locations A.
  apply in_map.
  now apply named_external.
}
apply in_flat_map in D as [e [U R]].
exists e.
split; [|exact R].
apply in_flat_map.
now exists a.
Qed.

(* Include the entry borrow and every resolved access at a finite prefix,
   even when the operation itself will fail or a later call will diverge. *)
Definition observed z k r :=
  match z with
  | At _ (Begin _ vs :: _) _ => k = ABorrow /\ In r (all_regions vs)
  | At _ (Run c :: _) s =>
    exists rs views, action c k rs /\ checked_registers (references s) rs = Some views /\
      In r (all_regions views)
  | _ => False
  end.

Definition footprint main input k r :=
  (k = ABorrow /\ In r (all_regions input)) \/ occurs main input k r.

Theorem prefix_coverage main args input s z k m x w :
  compatible main -> Prefix main args input s z ->
  observed z k (GlobalRoot m x, w) -> footprint main input k (GlobalRoot m x, w).
Proof.
intros C R H.
pose proof (prefix_invariant main input args s z C R) as G.
destruct z as [p [|task rest] t|]; try contradiction.
destruct task; cbn [invariant observed safe] in G, H; try contradiction.
- destruct G as [_ ->].
  now left.
- destruct G as [S [vs [[_ U] [A [B _]]]]].
  right.
  apply U.
  destruct H as [rs [views [D [V L]]]].
  destruct (action_data _ _ _ _ _ D B) as [aa [F J]].
  pose proof (registers_ext _ _ _ _ _ _ A F V) as E.
  destruct (quantum_ext (frame vs) views aa k m x w E L) as [e [N K]].
  exists e.
  split; [now apply FullUsesLocal, J|exact K].
Qed.

Lemma substitution_valid aa summary e :
  holds (snd (access_substitute aa summary)) -> In e summary ->
  exists ds, access_substitute_effect aa e = (ds, []).
Proof.
induction summary as [|d rest IH]; [contradiction|].
cbn [access_substitute map fold_right access_join snd].
rewrite holds_app.
intros [E F] [ <-|H]; [|now apply IH].
clear F IH.
destruct d as [k [| | |[m x|i|i] path t|]];
  cbn [access_substitute_effect fst snd] in *; try (eexists; reflexivity).
- destruct (nth_error aa i) as [v|]; [|destruct E as [U _]; contradiction].
  destruct (access_project path v) as [w|]; [|destruct E as [U _]; contradiction].
  destruct (same_qtype _ _); [eexists; reflexivity|destruct E as [U _]; contradiction].
- destruct k; eexists; reflexivity.
Qed.

Lemma named_location d k m x w :
  In (k, (GlobalRoot m x, w)) (locations (frame []) d) ->
  exists t, d = (k, AQLocation (AGlobal m x) w t).
Proof.
destruct d as [j [| | |[u y|i|i] path t|]]; try contradiction;
  cbn [locations fst snd root frame local_id actual].
- rewrite project_region.
  cbn.
  intros [H|[]].
  injection H as -> -> -> ->.
  now exists t.
- destruct i; cbn [nth map]; rewrite project_region; intros [H|[]]; discriminate.
- rewrite project_region.
  intros [H|[]]; discriminate.
Qed.

Definition instantiated p aa d :=
  In d (flat_map (access_quantum ABorrow) aa) \/
  exists e, FullUses p e /\ In d (fst (access_substitute_effect aa e)).

Lemma instantiate_coverage p input aa k m x w :
  map (interpret (frame [])) aa = map external_view input ->
  valid_sub p aa -> footprint p input k (GlobalRoot m x, w) ->
  exists t, instantiated p aa (k, AQLocation (AGlobal m x) w t).
Proof.
intros E S [[-> L]|[e [F L]]].
- destruct (quantum_ext (frame []) input aa ABorrow m x w E L) as [d [D N]].
  destruct (named_location _ _ _ _ _ N) as [t ->].
  exists t.
  now left.
- destruct (S e F) as [es B].
  destruct (sub_location (frame []) input aa e es k m x w E B L) as [d [D N]].
  destruct (named_location _ _ _ _ _ N) as [t ->].
  exists t.
  right.
  exists e.
  split; [exact F|now rewrite B].
Qed.

Lemma instance_bound p aa summary :
  FullUsesCovered p summary ->
  forall d, instantiated p aa d -> In d (access_instance_effects aa summary).
Proof.
intros F d H.
apply in_or_app.
destruct H as [B|[e [U R]]]; [now left|].
right.
eapply access_substitute_member; [apply F; exact U|exact R].
Qed.

Lemma positive_child selectors m x w a b bit :
  QuantumCovered selectors (AGlobal m x) w (qreg.QPair a b) ->
  QuantumCovered selectors (AGlobal m x) (w ++ [bit]) (if bit then b else a).
Proof.
intros [[s [N E]]|[L R]]; [|destruct bit; assumption].
assert (D : forall t, SelectorContains s (AQLocation (AGlobal m x) (w ++ [bit]) t)).
{
  intro t.
  destruct s; cbn [SelectorContains] in *; try contradiction; try exact E.
  destruct E as [U [V [tail ->]]].
  split; [exact U|].
  split; [exact V|].
  exists (tail ++ [bit]).
  now rewrite app_assoc.
}
destruct (if bit then b else a); left; exists s; split; try exact N; apply D.
Qed.

Lemma overlap_parent selector m x w path u t :
  SelectorOverlap selector (AQLocation (AGlobal m x) (w ++ path) u) ->
  SelectorOverlap selector (AQLocation (AGlobal m x) w t).
Proof.
destruct selector; cbn [SelectorOverlap]; try tauto.
intros [U [V G]].
split; [exact U|].
split; [exact V|].
destruct G as [[tail E]|[tail ->]].
- apply app_eq_app in E as [suffix [[E _]|[E _]]].
  + left.
    now exists suffix.
  + right.
    now exists suffix.
- right.
  exists (path ++ tail).
  now rewrite app_assoc.
Qed.

Theorem admitted_factor policy m x w t path u :
  AccessAdmitted policy (AQLocation (AGlobal m x) w t) ->
  access_type_project path t = Some u ->
  AccessAdmitted policy (AQLocation (AGlobal m x) (w ++ path) u).
Proof.
intros [A B] E.
split.
- unfold AccessPositive in *.
  destruct (access_positive policy) as [ss|]; [|exact I].
  cbn [ResourceCovered] in *.
  clear B.
  revert w t A E.
  induction path as [|bit path IH]; intros w t A E.
  + injection E as <-.
    now rewrite cats0.
  + destruct t; cbn [access_type_project] in E; try discriminate.
    change (QuantumCovered ss (AGlobal m x) (w ++ [bit] ++ path) u).
    rewrite catA.
    eapply IH; [apply positive_child; exact A|exact E].
- intros s N H.
  apply (B s N).
  eapply overlap_parent; exact H.
Qed.

(* A successful scope exit removes exactly a prefix of the live layout.
   The ordered subsequence of named registers is shared by all saved frames. *)
Definition named (entry : Root * qreg.qType) :=
  match fst entry with GlobalRoot _ _ => true | LocalRoot _ => false end.

Definition named_layout s := List.filter named (projT1 (heap s)).

Lemma coords_layout t v h op h' :
  @with_coords t v h op = Some h' -> projT1 h' = projT1 h.
Proof.
destruct h as [L rho].
unfold with_coords.
destruct (separatedb _); [|discriminate].
destruct (locate _ _) as [[u p]|]; [|discriminate].
match goal with |- context [match ?b with _ => _ end] => destruct b end;
  [now injection 1 as <-|discriminate].
Qed.

Lemma entry_layout p args vs s t :
  enter_proc p args vs s = Some t -> named_layout t = named_layout s.
Proof.
unfold enter_proc.
destruct (andb _ _); [|discriminate].
intro E.
open_bindings E.
now injection E as <-.
Qed.

Lemma basic_layout p c s t route :
  primitive c = true -> eval_route route (owner_name p) c s = Some t ->
  named_layout t = named_layout s.
Proof.
intros A H.
unfold named_layout.
destruct c as [| |a b|c|d init|dst e|T dst e|e a b|e c|dst q es rs|d|r e|e r|out dst e r],
  route; cbn [primitive] in A; try discriminate; cbn [eval_route] in H; try discriminate.
- now injection H as <-.
- unfold declare_value in H.
  destruct (slot _ _) in H; try discriminate.
  destruct init; open_bindings H; now injection H as <-.
- open_bindings H.
  now rewrite (proj2 (write_frame _ _ _ _ _ H)).
- unfold sample_index in H.
  open_bindings H.
  rewrite (proj2 (write_frame _ _ _ _ _ H)).
  cbn [with_heap heap].
  destruct (heap s).
  reflexivity.
- unfold fresh_quantum in H.
  destruct (references _ _) in H; try discriminate.
  destruct (heap s) as [L rho].
  unfold alloc in H.
  match type of H with context [if ?b then None else _] => destruct b end;
    [discriminate|now injection H as <-].
- unfold init_view in H.
  open_bindings H.
  injection H as <-.
  cbn [with_heap heap].
  f_equal.
  eapply coords_layout; eassumption.
- unfold apply_view in H.
  open_bindings H.
  injection H as <-.
  cbn [with_heap heap].
  f_equal.
  eapply coords_layout; eassumption.
- unfold measure_index in H.
  open_bindings H.
  rewrite (proj2 (write_frame _ _ _ _ _ H)).
  cbn [with_heap heap].
  f_equal.
  eapply coords_layout; eassumption.
Qed.

Fixpoint saved_layout (stack : list Task) (L : Layout) : Prop :=
  match stack with
  | [] => True
  | (Close f | Resume _ _ f | Yield f) :: rest =>
    List.filter named (old_layout f) = L /\ saved_layout rest L
  | _ :: rest => saved_layout rest L
  end.

Definition aligned z :=
  match z with
  | At _ stack s => saved_layout stack (named_layout s)
  | Returned _ _ => True
  end.

Lemma release_layout f s h :
  release_to (old_layout f) s = Some h -> projT1 h = old_layout f.
Proof.
destruct s.
apply ContextPreservation.closed_layout.
Qed.

Lemma aligned_step z y : Step z y -> aligned z -> aligned y.
Proof.
intros S G.
destruct S; cbn [aligned initial saved_layout] in G |- *; try exact G.
- rewrite (entry_layout _ _ _ _ _ H).
  now split.
- now rewrite (basic_layout _ _ _ _ _ H H0).
- now split.
- now split.
- now split.
- unfold close in H.
  destruct (release_to _ _) as [h|] eqn:J; [|discriminate].
  injection H as <-.
  unfold named_layout.
  cbn [heap].
  rewrite (release_layout _ _ _ J) (proj1 G).
  exact (proj2 G).
- rewrite (entry_layout _ _ _ _ _ H1).
  now split.
- unfold named_layout.
  rewrite (proj2 (write_frame _ _ _ _ _ H1)).
  unfold restore in H0.
  destruct (release_to _ _) as [h|] eqn:J; [|discriminate].
  injection H0 as <-.
  cbn [heap].
  rewrite (release_layout _ _ _ J) (proj1 G).
  exact (proj2 G).
- exact I.
Qed.

Definition local_effect z k (r : Region) :=
  match z with
  | At _ (Run (CQuantumDeclare _) :: _) s =>
    (k = AAllocate \/ k = AReset) /\ r = (LocalRoot (fresh_id s), [])
  | At _ ((Close f | Resume _ _ f | Yield f) :: _) s =>
    k = ARelease /\ exists extra t, projT1 (heap s) = extra ++ old_layout f /\
      In (fst r, t) extra /\ snd r = []
  | _ => False
  end.

Lemma released_local extra parent m x t :
  List.filter named parent = List.filter named (extra ++ parent) ->
  ~ In (GlobalRoot m x, t) extra.
Proof.
rewrite filter_app.
intros E H.
assert (J : List.filter named extra = []).
{
  apply app_inv_tail with (l := List.filter named parent).
  symmetry.
  exact E.
}
assert (N : In (GlobalRoot m x, t) (List.filter named extra)).
{
  apply filter_In.
  now split.
}
now rewrite J in N.
Qed.

Theorem local_only p args input s z k m x w :
  Prefix p args input s z -> ~ local_effect z k (GlobalRoot m x, w).
Proof.
intros P H.
assert (A : aligned z).
{
  clear H.
  assert (D : aligned (initial p args input s)) by exact I.
  unfold Prefix in P.
  induction P; [exact D|apply IHP; eapply aligned_step; eassumption].
}
destruct z as [q [|task rest] t|]; try contradiction.
destruct task; cbn [local_effect aligned saved_layout] in A, H; try contradiction.
- destruct body; try contradiction.
  destruct H as [_ H].
  discriminate.
all: destruct H as [_ [extra [u [E [N _]]]]]; destruct A as [G _];
  unfold named_layout in G; rewrite E in G; exact (released_local _ _ m x u G N).
Qed.

Definition quantum_effect z k r := observed z k r \/ local_effect z k r.

Theorem strict_quantum policies table rows i aa p summary input args s z k m x w :
  AbstractAccessContracts table rows ->
  holds (check_full_uses_root policies table rows i aa) ->
  nth_error table i = Some (p, summary) ->
  compatible p -> map (interpret (frame [])) aa = map external_view input ->
  Prefix p args input s z -> quantum_effect z k (GlobalRoot m x, w) ->
  exists t, instantiated p aa (k, AQLocation (AGlobal m x) w t) /\
    In (k, AQLocation (AGlobal m x) w t) (access_instance_effects aa summary) /\
    forall path u, access_type_project path t = Some u ->
      AccessAdmitted (policies k) (AQLocation (AGlobal m x) (w ++ path) u).
Proof.
intros A H R C E P [O|O]; [|exact (False_rect _ (local_only _ _ _ _ _ _ _ _ _ P O))].
destruct (check_full_uses_root_sound _ _ _ _ _ A H) as [q [S [N [F [_ [V B]]]]]].
rewrite R in N.
injection N as <- <-.
assert (U : valid_sub p aa).
{
  intros e D.
  apply (substitution_valid aa summary e V).
  now apply F.
}
pose proof (prefix_coverage _ _ _ _ _ _ _ _ _ C P O) as L.
destruct (instantiate_coverage _ _ _ _ _ _ _ E U L) as [t J].
pose proof (instance_bound p aa summary F _ J) as M.
exists t.
split; [exact J|].
split; [exact M|].
destruct (B _ M) as [K|[_ K]]; [discriminate|].
intros path u T.
exact (admitted_factor _ _ _ _ _ _ _ K T).
Qed.

End QuantumCoverage.

(* Classical field sets. The control of a read depends on the successful
   evaluation of its predecessors. A lookup counts even when its slot has
   no value. A hidden cell may be overwritten without reading it. *)
Module ReadFrame.
Import Prefixes CQState CQProcedures.

Section Hidden.
Variable C : Name -> Name -> Prop.

Definition visible o s x :=
  forall m, o = Some m -> slot x (locals s) = None -> ~ C m x.

Fixpoint safe_expr o s e : Prop :=
  match e with
  | EVar x => visible o s x
  | @ENative _ _ => True
  | @EApply _ _ _ a => safe_expr o s a
  | EPair a b => safe_expr o s a /\
    (forall v, value_of o s a = Some v -> safe_expr o s b)
  end.

Fixpoint safe_args o s es : Prop :=
  match es with
  | [] => True
  | e :: rest => safe_expr o s e /\
    (forall v, value_of o s e = Some v -> safe_args o s rest)
  end.

Definition safe_cmd o s (c : Cmd) : Prop :=
  match c with
  | CDeclare d (Some e) => slot (decl_name d) (locals s) = None -> safe_expr o s e
  | CAssign _ e | CSample _ _ e | CIf e _ _ | CWhile e _ => safe_expr o s e
  | CCall _ _ es _ => safe_args o s es
  | CQuantumInit q e | CQuantumApply e q | CMeasure _ _ e q =>
    forall v t, single_view s q = Some v -> view_type v (heap s) = Some t ->
    safe_expr o s e
  | _ => True
  end.

Definition safe z :=
  match z with
  | At p (Run c :: _) s => safe_cmd (owner_name p) s c
  | At p (Resume _ _ _ :: _) s | At p (Yield _ :: _) s =>
    safe_expr (owner_name p) s (proc_return p)
  | _ => True
  end.

Definition NoReads p args views s :=
  forall z, Prefix p args views s z -> safe z.

(* On a successful write each leaf of the pattern is assigned, even if
   its new value happens to equal the old value. *)
Definition avoids_target o l d :=
  forall m x, o = Some m -> slot x l = None -> FieldAccess.writes x d -> ~ C m x.

Definition safe_write z :=
  match z with
  | At p (Run (CAssign d _) :: _) s
  | At p (Run (CSample _ d _) :: _) s
  | At p (Run (CMeasure _ d _ _) :: _) s =>
    avoids_target (owner_name p) (locals s) d
  | At _ (Resume p d f :: _) _ =>
    avoids_target (owner_name p) (old_locals f) d
  | _ => True
  end.

Definition NoWrites p args views s :=
  forall z y, Prefix p args views s z -> Step z y -> safe_write z.

Definition agree_globals (g h : GlobalsStore) :=
  forall m x, ~ C m x -> g m x = h m x.

Inductive Agree : State -> State -> Prop :=
| AgreeAt g h l eta q j : agree_globals g h ->
  Agree (MkState g l eta q j) (MkState h l eta q j).

Definition related {A : Type} (R : A -> A -> Prop) (a b : option A) :=
  match a, b with
  | Some x, Some y => R x y
  | None, None => True
  | _, _ => False
  end.

Lemma read_equal o s t x :
  Agree s t -> visible o s x -> read_value o s x = read_value o t x.
Proof.
intros H V.
destruct H as [g h l e q j G].
unfold read_value, visible in *.
cbn [locals globals] in *.
destruct (slot x l) eqn:E; [reflexivity|].
destruct o as [m|]; [apply G; now apply V|reflexivity].
Qed.

Lemma value_equal o s t e :
  Agree s t -> safe_expr o s e -> value_of o s e = value_of o t e.
Proof.
intro H.
induction e; cbn [value_of safe_expr]; intro V.
- now apply read_equal.
- reflexivity.
- now rewrite (IHe V).
- destruct V as [L R].
  rewrite <- (IHe1 L).
  destruct (value_of o s e1) as [v|] eqn:E; cbn [bind]; [|reflexivity].
  now rewrite (IHe2 (R v Logic.eq_refl)).
Qed.

Lemma typed_equal T o s t e :
  Agree s t -> safe_expr o s e -> typed_value T o s e = typed_value T o t e.
Proof.
intros H V; unfold typed_value; now rewrite (value_equal _ _ _ _ H V).
Qed.

Lemma args_equal o s t es :
  Agree s t -> safe_args o s es -> values_of o s es = values_of o t es.
Proof.
intro H.
induction es as [|e es IH]; [reflexivity|].
intros [L R].
cbn [values_of].
rewrite <- (value_equal _ _ _ _ H L).
destruct (value_of o s e) as [v|] eqn:E; cbn [bind]; [|reflexivity].
now rewrite (IH (R v Logic.eq_refl)).
Qed.

Lemma store_agree o x v s t :
  Agree s t -> related Agree (store_value o s x v) (store_value o t x v).
Proof.
intros [g h l e q j G].
unfold store_value; cbn [locals globals].
destruct (slot x l); [now constructor|].
destruct o; [|exact I].
constructor.
intros m y N.
destruct (andb _ _); [reflexivity|exact (G m y N)].
Qed.

Lemma write_agree o d v s t :
  Agree s t -> related Agree (write_value o d v s) (write_value o d v t).
Proof.
revert v s t.
induction d; intros v s t H; cbn [write_value].
- exact H.
- now apply store_agree.
- destruct (as_type _ _) as [ab|]; cbn [bind]; [|exact I].
  pose proof (IHd1 (Box (fst ab)) s t H) as E.
  destruct (write_value o d1 _ s), (write_value o d1 _ t);
    cbn [related bind] in *; try contradiction; [now apply IHd2|exact I].
Qed.

Lemma declare_agree d init o s t :
  Agree s t -> safe_cmd o s (CDeclare d init) ->
  related Agree (declare_value d init o s) (declare_value d init o t).
Proof.
intros H A.
destruct H as [g h l e q j G].
unfold declare_value.
cbn [locals].
destruct (slot (decl_name d) l) eqn:E; [exact I|].
destruct init as [a|]; [|now constructor].
specialize (A E).
rewrite (typed_equal (decl_type d) _ _ _ _ (AgreeAt g h l e q j G) A).
destruct (typed_value _ _ _ _); [now constructor|exact I].
Qed.

Lemma entry_agree p args vs s t : Agree s t ->
  related Agree (enter_proc p args vs s) (enter_proc p args vs t).
Proof.
intros [g h l e q j G].
unfold enter_proc.
cbn [heap].
destruct (andb _ _); [|exact I].
destruct (bind_classical _ _); cbn [bind]; [|exact I].
destruct (bind_qargs _ _); [now constructor|exact I].
Qed.

Lemma exit_agree s t u v : Agree s t -> Agree u v ->
  related Agree (scope_exit s u) (scope_exit t v).
Proof.
intros H K.
destruct H, K.
unfold scope_exit.
cbn [heap].
destruct (release_to _ _); [now constructor|exact I].
Qed.

Lemma return_agree s t u v : Agree s t -> Agree u v ->
  related Agree (return_to s u) (return_to t v).
Proof.
intros H K.
destruct H, K.
unfold return_to.
cbn [heap].
destruct (release_to _ _); [now constructor|exact I].
Qed.

Lemma same_heap s t : Agree s t -> heap s = heap t.
Proof.
now destruct 1.
Qed.

Lemma same_refs s t : Agree s t -> references s = references t.
Proof.
now destruct 1.
Qed.

Lemma same_single s t r : Agree s t -> single_view s r = single_view t r.
Proof.
now destruct 1.
Qed.

Lemma with_same_heap s t h : Agree s t -> Agree (with_heap s h) (with_heap t h).
Proof.
destruct 1.
now constructor.
Qed.

Lemma fresh_agree d s t : Agree s t ->
  related Agree (fresh_quantum d s) (fresh_quantum d t).
Proof.
destruct 1.
unfold fresh_quantum; cbn [references fresh_id heap].
destruct (eta (qdecl_name d)); [exact I|].
destruct (alloc _ _ _); [now constructor|exact I].
Qed.

Lemma sample_agree T o d e i s t :
  Agree s t -> safe_expr o s e ->
  related Agree (sample_index T o d e i s) (sample_index T o d e i t).
Proof.
intros H V.
unfold sample_index.
rewrite <- (typed_equal (Distribution T) _ _ _ _ H V).
destruct (typed_value _ _ _ _) as [a|]; cbn [bind]; [|exact I].
destruct (sample_outcome _ _); cbn [bind]; [|exact I].
rewrite <- (same_heap _ _ H).
apply write_agree.
now apply with_same_heap.
Qed.

Ltac same_view H V :=
  rewrite -(same_single _ _ _ H) -(same_heap _ _ H);
  destruct (single_view _ _) as [v|] eqn:E; cbn [bind]; [|exact I];
  destruct (view_type _ _) as [u|] eqn:T; cbn [bind]; [|exact I];
  specialize (V v u E T);
  rewrite <- (typed_equal _ _ _ _ _ H V);
  destruct (typed_value _ _ _ _); cbn [bind]; [|exact I].

Lemma init_agree o r e s t :
  Agree s t -> safe_cmd o s (CQuantumInit r e) ->
  related Agree (init_view o r e s) (init_view o r e t).
Proof.
intros H V.
unfold init_view.
same_view H V.
destruct (on_init _ _ _); [now apply with_same_heap|exact I].
Qed.

Lemma gate_agree o e r s t :
  Agree s t -> safe_cmd o s (CQuantumApply e r) ->
  related Agree (apply_view o r e s) (apply_view o r e t).
Proof.
intros H V.
unfold apply_view.
same_view H V.
destruct (on_gate _ _ _); [now apply with_same_heap|exact I].
Qed.

Lemma measure_agree o out d e r i s t :
  Agree s t -> safe_cmd o s (CMeasure out d e r) ->
  related Agree (measure_index o out d e r i s) (measure_index o out d e r i t).
Proof.
intros H V.
unfold measure_index.
same_view H V.
destruct (nth_error _ _); cbn [bind]; [|exact I].
destruct (on_measure _ _ _ _); cbn [bind]; [|exact I].
apply write_agree.
now apply with_same_heap.
Qed.

Section Execution.
Variables (root : Proc) (args : list Value) (views : list View) (s0 : State).
Hypothesis safe_input : NoReads root args views s0.

Local Notation reached := (Prefix root args views s0).

Lemma advance a b : reached a -> Step a b -> reached b.
Proof.
intros R S; eapply Prefixes.append; [exact R|now apply once].
Qed.

Lemma advance_route p c k s r u :
  reached (At p (Run c :: k) s) ->
  eval_route r (owner_name p) c s = Some u -> reached (At p k u).
Proof.
intros R E.
eapply Prefixes.append; [exact R|].
apply (command_steps _ _ _ _ _ (Operational.derives_complete _ _ _ _ _ E)).
reflexivity.
Qed.

(* Inspect both results of a partial operation and continue only on success. *)
Ltac successful H :=
  lazymatch type of H with
  | related Agree ?a ?b =>
    let A := fresh "step" in let B := fresh "other" in
    destruct a as [?|] eqn:A, b as [?|] eqn:B;
    cbn [related bind] in H |- *; try contradiction; try exact I
  end.

Theorem eval_agree r p c k s t :
  reached (At p (Run c :: k) s) -> Agree s t ->
  related Agree (eval_route r (owner_name p) c s)
    (eval_route r (owner_name p) c t).
Proof.
revert p c k s t.
induction r as [|i|r IH|a IHa b IHb]; intros p c k s t P H;
  pose proof (safe_input _ P) as V;
  destruct c as [| |c1 c2|c|d init|dst e|T dst e|e c1 c2|e c|dst q es rs|
    d|u e|e u|out dst e u];
  cbn [safe safe_cmd] in V; cbn [eval_route]; try exact I.
- exact H.
- now apply declare_agree.
- rewrite <- (value_equal _ _ _ _ H V).
  destruct (value_of _ _ _); cbn [bind];
    [now apply write_agree|exact I].
- rewrite <- (typed_equal bool _ _ _ _ H V).
  destruct (typed_value _ _ _ _) as [[|]|]; cbn [bind related]; auto.
- now apply fresh_agree.
- now apply init_agree.
- now apply gate_agree.
- now apply sample_agree.
- now apply measure_agree.
- pose proof (IH _ _ _ _ _ (advance _ _ P (Block p c k s)) H) as B.
  successful B.
  now apply exit_agree.
- rewrite <- (typed_equal bool _ _ _ _ H V).
  destruct (typed_value _ _ _ _) as [v|] eqn:E; cbn [bind]; [|exact I].
  pose proof (advance _ _ P (Test p e c1 c2 k s v E)) as Q.
  destruct v; cbn in Q |- *; pose proof (IH _ _ _ _ _ Q H) as B;
    successful B; now apply exit_agree.
- rewrite -(args_equal _ _ _ _ H V) -(same_refs _ _ H).
  destruct (values_of _ _ _) as [xs|] eqn:X; cbn [bind]; [|exact I].
  destruct (checked_registers _ _) as [vs|] eqn:Q; cbn [bind]; [|exact I].
  pose proof (entry_agree q xs vs _ _ H) as E.
  successful E.
  pose proof (advance _ _ P (Call p dst q es rs k s xs vs _ X Q step)) as Start.
  pose proof (IH _ _ _ _ _ Start E) as B.
  successful B.
  pose proof (advance_route _ _ _ _ _ _ Start step0) as Done.
  pose proof (safe_input _ Done) as D.
  cbn [safe] in D.
  rewrite <- (typed_equal (proc_result q) _ _ _ _ B D).
  destruct (typed_value _ _ _ _); cbn [bind]; [|exact I].
  pose proof (return_agree _ _ _ _ H B) as R.
  successful R.
  now apply write_agree.
- pose proof (advance _ _ P (Sequence p c1 c2 k s)) as Start.
  pose proof (IHa _ _ _ _ _ Start H) as B.
  successful B.
  eapply IHb; [eapply advance_route; eassumption|exact B].
- rewrite <- (typed_equal bool _ _ _ _ H V).
  destruct (typed_value _ _ _ _) as [[|]|] eqn:E; cbn [bind]; [|exact I|exact I].
  pose proof (advance _ _ P (More p e c k s E)) as Start.
  pose proof (IHa _ _ _ _ _ Start H) as B.
  successful B.
  pose proof (advance_route _ _ _ _ _ _ Start step) as Done.
  pose proof (exit_agree _ _ _ _ H B) as R.
  successful R.
  eapply IHb; [eapply advance; [exact Done|apply Leave; exact step0]|exact R].
Qed.

Definition same_result (a b : State * Value) :=
  Agree (fst a) (fst b) /\ snd a = snd b.

Theorem run_agree r t : Agree s0 t ->
  related same_result (run_proc r root args views s0) (run_proc r root args views t).
Proof.
intro H.
unfold run_proc.
pose proof (entry_agree root args views _ _ H) as E.
successful E.
pose proof (advance _ _ (Here _) (Enter root args views s0 _ step)) as Start.
pose proof (eval_agree r _ _ _ _ _ Start E) as B.
successful B.
pose proof (advance_route _ _ _ _ _ _ Start step0) as Done.
pose proof (safe_input _ Done) as D.
cbn [safe] in D.
rewrite <- (typed_equal (proc_result root) _ _ _ _ B D).
destruct (typed_value _ _ _ _); cbn [bind]; [|exact I].
pose proof (return_agree _ _ _ _ H B) as R.
successful R.
now split.
Qed.

Theorem event_equal t event : Agree s0 t ->
  CQProbability.procedure_probability root args views s0 event =
  CQProbability.procedure_probability root args views t event.
Proof.
intro H.
rewrite !CQProbability.procedure_probabilityE.
unfold procedure_probability, route_sum.
f_equal.
apply functional_extensionality.
intro r.
pose proof (run_agree r t H) as R.
destruct (run_proc r root args views s0) as [[s v]|],
  (run_proc r root args views t) as [[u w]|];
  cbn [related same_result fst snd] in R; try contradiction; try reflexivity.
destruct R as [G ->].
cbn [fst snd].
now rewrite (same_heap s u G).
Qed.
End Execution.

(* Updating a local value does not unbind the name. *)
Lemma update_keeps x y v l :
  slot x (update_local y v l) = None -> slot x l = None.
Proof.
induction l as [|[z w] l IH]; cbn [update_local slot]; [auto|].
destruct (String.eqb y z); cbn [slot]; destruct (String.eqb x z); try discriminate; auto.
Qed.

Lemma write_keeps o d v s t :
  write_value o d v s = Some t ->
  forall x, slot x (locals t) = None -> slot x (locals s) = None.
Proof.
revert v s t.
induction d; intros v s t H x; cbn [write_value] in H.
- now injection H as <-.
- unfold store_value in H.
  destruct (slot _ _) in H.
  + injection H as <-.
    apply update_keeps.
  + destruct o; [now injection H as <-|discriminate].
- destruct (as_type _ _) as [ab|]; cbn [bind] in H; try discriminate.
  destruct (write_value _ _ _ _) as [u|] eqn:A; cbn [bind] in H; try discriminate.
  intro E.
  exact (IHd1 _ _ _ A x (IHd2 _ _ _ H x E)).
Qed.

Lemma write_preserves o d v s t m x :
  write_value o d v s = Some t -> C m x ->
  avoids_target o (locals s) d -> globals t m x = globals s m x.
Proof.
revert v s t.
induction d; intros v s t H D V; cbn [write_value] in H.
- now injection H as <-.
- unfold store_value in H.
  destruct (slot _ _) eqn:L; [now injection H as <-|].
  destruct o as [u|]; [|discriminate].
  injection H as <-.
  cbn [globals].
  destruct (andb _ _) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [A B].
  apply String.eqb_eq in A, B.
  exfalso.
  subst.
  exact (V _ _ Logic.eq_refl L Logic.eq_refl D).
- destruct (as_type _ _) as [ab|]; cbn [bind] in H; try discriminate.
  destruct (write_value _ _ _ _) as [u|] eqn:A; cbn [bind] in H; try discriminate.
  transitivity (globals u m x).
  + apply (IHd2 _ _ _ H D).
    intros n y O L W.
    apply (V n y O (write_keeps _ _ _ _ _ A y L)).
    now right.
  + apply (IHd1 _ _ _ A D).
    intros n y O L W.
    apply (V n y O L).
    now left.
Qed.

Ltac resolve_success H :=
  repeat match type of H with
  | context [bind ?a ?f] => destruct a eqn:?; cbn [bind] in H; try discriminate
  end.

Lemma basic_preserves p c k s t r m x :
  primitive c = true -> eval_route r (owner_name p) c s = Some t ->
  C m x -> safe_write (At p (Run c :: k) s) -> globals t m x = globals s m x.
Proof.
intros B H D W.
destruct c, r; cbn [primitive] in B; try discriminate;
  cbn [eval_route] in H; try discriminate.
- now injection H as <-.
- unfold declare_value in H.
  destruct (slot _ _) in H; try discriminate.
  destruct o; resolve_success H; now injection H as <-.
- resolve_success H.
  exact (write_preserves _ _ _ _ _ _ _ H D W).
- unfold sample_index in H.
  resolve_success H.
  exact (write_preserves _ _ _ _ _ _ _ H D W).
- unfold fresh_quantum in H.
  destruct (references _ _) in H; try discriminate.
  resolve_success H.
  now injection H as <-.
- unfold init_view in H.
  resolve_success H.
  now injection H as <-.
- unfold apply_view in H.
  resolve_success H.
  now injection H as <-.
- unfold measure_index in H.
  resolve_success H.
  exact (write_preserves _ _ _ _ _ _ _ H D W).
Qed.

Lemma step_preserves z y m x :
  Step z y -> C m x -> safe_write z ->
  globals (FieldPrefix.memory y) m x = globals (FieldPrefix.memory z) m x.
Proof.
intro H.
destruct H; cbn [initial FieldPrefix.memory]; intros D W; try reflexivity.
- eapply FieldPrefix.entry; eassumption.
- exact (basic_preserves _ _ _ _ _ _ _ _ H H0 D W).
- unfold close in H.
  resolve_success H.
  now injection H as <-.
- eapply FieldPrefix.entry; eassumption.
- unfold restore in H0.
  resolve_success H0.
  injection H0 as <-.
  exact (write_preserves _ _ _ _ _ _ _ H1 D W).
- unfold restore in H0.
  resolve_success H0.
  now injection H0 as <-.
Qed.

Theorem prefix_preserves p args views s z m x :
  NoWrites p args views s -> C m x -> Prefix p args views s z ->
  globals (FieldPrefix.memory z) m x = globals s m x.
Proof.
intros W D P.
assert (A : forall y t, Steps y t -> Prefix p args views s y ->
  globals (FieldPrefix.memory t) m x = globals (FieldPrefix.memory y) m x).
{
  intros y t R.
  induction R as [|a b c S R IH]; intro H; [reflexivity|].
  assert (B : Prefix p args views s b).
  {
    eapply Prefixes.append; [exact H|now apply once].
  }
  rewrite (IH B).
  exact (step_preserves _ _ m x S D (W _ _ H S)).
}
exact (A _ _ P (Here _)).
Qed.

Definition replace (d : GlobalsStore) s :=
  MkState (fun m x => if excluded_middle_informative (C m x)
    then d m x else globals s m x)
    (locals s) (references s) (heap s) (fresh_id s).

Definition mask := replace (fun _ _ => None).

Lemma replace_agree d s : Agree s (replace d s).
Proof.
destruct s.
constructor.
intros m x N.
destruct (excluded_middle_informative _);
  [contradiction|reflexivity].
Qed.

Lemma replace_characterization d s t : Agree s t ->
  (forall m x, C m x -> globals t m x = d m x) -> t = replace d s.
Proof.
intros H D.
destruct H as [g h l e q j G].
unfold replace; cbn.
f_equal.
apply functional_extensionality.
intro m.
apply functional_extensionality.
intro x.
destruct (excluded_middle_informative _); [now apply D|symmetry; now apply G].
Qed.

Lemma mask_agree s t : Agree s t -> mask s = mask t.
Proof.
intros [g h l e q j G].
unfold mask, replace; cbn.
f_equal.
apply functional_extensionality.
intro m.
apply functional_extensionality.
intro x.
destruct (excluded_middle_informative _); [reflexivity|now apply G].
Qed.

Definition map_result (f : State -> State) (b : State * Value) := (f (fst b), snd b).

Theorem project_route p args views s t r :
  NoReads p args views s -> Agree s t ->
  option_map (map_result mask) (run_proc r p args views s) =
  option_map (map_result mask) (run_proc r p args views t).
Proof.
intros N E.
pose proof (run_agree p args views s N r t E) as R.
destruct (run_proc r p args views s) as [[u v]|],
  (run_proc r p args views t) as [[w a]|];
  cbn [related same_result map_result option_map fst snd] in R |- *;
  try contradiction; try reflexivity.
destruct R as [H B].
change (v = a) in B.
subst a.
unfold map_result.
cbn [fst snd].
now rewrite (mask_agree u w H).
Qed.

Theorem replace_route p args views s d r :
  NoReads p args views s -> NoWrites p args views (replace d s) ->
  run_proc r p args views (replace d s) =
  option_map (map_result (replace d)) (run_proc r p args views s).
Proof.
intros N W.
pose proof (run_agree p args views s N r _ (replace_agree d s)) as R.
destruct (run_proc r p args views s) as [[u v]|],
  (run_proc r p args views (replace d s)) as [[w a]|] eqn:E;
  cbn [related same_result map_result option_map fst snd] in R |- *;
  try contradiction; try reflexivity.
destruct R as [H B].
change (v = a) in B.
subst a.
unfold map_result.
cbn [fst snd].
assert (K : w = replace d u).
{
  apply replace_characterization; [exact H|].
  intros m x D.
  pose proof (prefix_preserves _ _ _ _ _ _ _ W D (run_prefix _ _ _ _ _ _ _ E)) as F.
  cbn [FieldPrefix.memory] in F.
  rewrite F.
  unfold replace.
  cbn [globals].
  destruct (excluded_middle_informative _); [reflexivity|contradiction].
}
now rewrite K.
Qed.

(* The scanner may report extra reads, for example in an untaken arm. *)
Definition outside o (P : Name -> Prop) :=
  forall m x, o = Some m -> P x -> ~ C m x.

Lemma safe_expr_of_scan o s e :
  outside o (fun x => FieldAccess.reads x e) -> safe_expr o s e.
Proof.
induction e; cbn [safe_expr]; intro Scan.
- intros m O _.
  exact (Scan m _ O Logic.eq_refl).
- exact I.
- now apply IHe.
- split.
  + apply IHe1.
    intros m x O R.
    apply (Scan m x O).
    now left.
  + intros v _.
    apply IHe2.
    intros m x O R.
    apply (Scan m x O).
    now right.
Qed.

Lemma safe_args_of_scan o s es :
  outside o (fun x => Exists (FieldAccess.source x ARead) es) -> safe_args o s es.
Proof.
induction es as [|e es IH]; cbn [safe_args]; intro Scan; [exact I|].
split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now apply Exists_cons_hd; split.
- intros v _.
  apply IH.
  intros m x O R.
  apply (Scan m x O).
  now apply Exists_cons_tl.
Qed.

Lemma safe_cmd_of_scan o s c :
  outside o (fun x => FieldAccess.uses x ARead c) -> safe_cmd o s c.
Proof.
intro Scan.
destruct c; cbn [safe_cmd]; try exact I.
- destruct o0; [intro; apply safe_expr_of_scan|exact I].
  intros m x O R.
  apply (Scan m x O).
  now split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left; split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left; split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left; split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left; split.
- apply safe_args_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left.
- intros v t _ _.
  apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now split.
- intros v t _ _.
  apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now split.
- intros v t _ _.
  apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x O).
  now left; split.
Qed.

Definition excludes z k :=
  forall m x u, FieldPrefix.mentions x k z u -> owner_name u = Some m -> ~ C m x.

Lemma excludes_reads z : excludes z ARead -> safe z.
Proof.
intro Scan.
destruct z as [p [|a k] t|]; try exact I.
destruct a; try exact I.
- apply safe_cmd_of_scan.
  intros m x O R.
  exact (Scan m x p (conj Logic.eq_refl R) O).
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x p); [|exact O].
  left.
  now repeat split.
- apply safe_expr_of_scan.
  intros m x O R.
  apply (Scan m x p); [|exact O].
  now repeat split.
Qed.

Lemma excludes_writes z : excludes z AWrite -> safe_write z.
Proof.
intro Scan.
destruct z as [p [|a k] t|]; try exact I.
destruct a as [|c| |q d f|]; try exact I.
- destruct c; try exact I; intros m x O _ R; apply (Scan m x p); try exact O;
    (split; [reflexivity|right; now split]).
- intros m x O _ R.
  apply (Scan m x q); [|exact O].
  right.
  now repeat split.
Qed.

Definition excluded_on p args views s k :=
  forall z, Prefix p args views s z -> excludes z k.

Lemma without_reads p args views s :
  excluded_on p args views s ARead -> NoReads p args views s.
Proof.
intros E z P.
exact (excludes_reads z (E z P)).
Qed.

Lemma without_writes p args views s :
  excluded_on p args views s AWrite -> NoWrites p args views s.
Proof.
intros E z y P _.
exact (excludes_writes z (E z P)).
Qed.

Theorem distinct_owners p args views s k :
  (forall q m x, CallReach p q -> C m x -> owner_name q <> Some m) ->
  excluded_on p args views s k.
Proof.
intros A z P m x u M O D.
exact (A u m x (proj1 (FieldPrefix.current x k _ _ _ _ _ _ P M)) D O).
Qed.

Theorem strict_excludes policies table rows i vs p summary args views s k :
  AbstractAccessContracts table rows ->
  holds (check_full_uses_root policies table rows i vs) ->
  nth_error table i = Some (p, summary) ->
  (forall m x, C m x -> ~ AccessAdmitted (policies k) (ACField m x)) ->
  ProcWF p -> FieldAccess.Scans p ->
  (forall m x, C m x -> FieldAccess.DeclaredAt m x p) ->
  excluded_on p args views s k.
Proof.
intros A H E N W V D z P m x u M O G.
apply (N m x G).
apply (FieldAccess.strict_field m x _ _ _ _ _ _ _ _ A H E).
exact (FieldPrefix.prefix_field x k m _ _ _ _ _ _ W V (D m x G) P M O).
Qed.

Theorem strict_noninterference policies table rows i vs p summary args views s t event :
  AbstractAccessContracts table rows ->
  holds (check_full_uses_root policies table rows i vs) ->
  nth_error table i = Some (p, summary) ->
  (forall m x, C m x -> ~ AccessAdmitted (policies ARead) (ACField m x)) ->
  ProcWF p -> FieldAccess.Scans p ->
  (forall m x, C m x -> FieldAccess.DeclaredAt m x p) ->
  Agree s t ->
  CQProbability.procedure_probability p args views s event =
  CQProbability.procedure_probability p args views t event.
Proof.
intros A H E N W V D G.
apply event_equal; [|exact G].
apply without_reads.
exact (strict_excludes _ _ _ _ _ _ _ _ _ _ _ A H E N W V D).
Qed.

(* Deleting C is represented by setting its entries to None. Equal
   representatives, including the same return value, form one CQ block. *)
Definition replace_index (d : GlobalsStore) input :=
  Meta (fun m x => if excluded_middle_informative (C m x)
    then d m x else meta_globals input m x)
    (meta_locals input) (meta_references input) (meta_layout input) (meta_fresh input).

Definition observe f p args views input rho r :=
  option_map (map_result f) (apply_return rho (procedure_instrument p args views input r)).

Definition merge f p args views input rho output (v : Value) :=
  aggregate_state (fun r : Route =>
    match observe f p args views input rho r with
    | Some (s, w) => if ClassicalEpsilon.excluded_middle_informative (w = v)
      then Some s else None
    | None => None
    end) output.

Definition unchanged (s : State) := s.

Lemma merge_id p args views input rho output v :
  merge unchanged p args views input rho output v =
    operational_proc p args views input rho output v.
Proof.
unfold merge, aggregate_state, operational_proc.
f_equal.
apply functional_extensionality.
intro r.
unfold observe.
rewrite procedure_action.
destruct (run_proc _ _ _ _ _) as [[s w]|]; [|reflexivity].
unfold map_result, unchanged, result_state_at.
cbn [fst snd option_map].
destruct (ClassicalEpsilon.excluded_middle_informative (w = v)); reflexivity.
Qed.

Theorem project_instrument p args views input rho input' rho' :
  NoReads p args views (build_state input rho) ->
  Agree (build_state input rho) (build_state input' rho') ->
  observe mask p args views input rho = observe mask p args views input' rho'.
Proof.
intros N E.
apply functional_extensionality.
intro r.
unfold observe.
rewrite !procedure_action.
now apply project_route.
Qed.

Theorem project_kernel p args views input rho input' rho' output v :
  NoReads p args views (build_state input rho) ->
  Agree (build_state input rho) (build_state input' rho') ->
  merge mask p args views input rho output v = merge mask p args views input' rho' output v.
Proof.
intros N E.
unfold merge.
now rewrite (project_instrument _ _ _ _ _ _ _ N E).
Qed.

Theorem replace_instrument p args views input rho d :
  NoReads p args views (build_state input rho) ->
  NoWrites p args views (build_state (replace_index d input) rho) ->
  observe unchanged p args views (replace_index d input) rho =
  observe (replace d) p args views input rho.
Proof.
intros N W.
apply functional_extensionality.
intro r.
unfold observe.
rewrite !procedure_action.
change (build_state (replace_index d input) rho) with (replace d (build_state input rho)).
rewrite (replace_route _ _ _ _ _ _ N W).
destruct (run_proc r p args views (build_state input rho)) as [[s v]|]; reflexivity.
Qed.

Theorem replace_kernel p args views input rho d output v :
  NoReads p args views (build_state input rho) ->
  NoWrites p args views (build_state (replace_index d input) rho) ->
  denote_proc p args views (replace_index d input) output v rho =
  merge (replace d) p args views input rho output v.
Proof.
intros N W.
rewrite -procedure_operational_denotational -merge_id.
unfold merge.
now rewrite (replace_instrument _ _ _ _ _ _ N W).
Qed.

(* Equality of observations at all matrices determines the underlying
   return branch, including its actual completely positive map. *)
Lemma return_ext input (a b : ReturnBranch input) :
  (forall rho, apply_return rho a = apply_return rho b) -> a = b.
Proof.
intro H.
pose proof (H 0%R) as Z.
destruct a as [[[m E] v]|], b as [[[n F] w]|]; try discriminate; try reflexivity.
assert (L : forall rho, build_state m (E rho) = build_state n (F rho) /\ v = w).
{
  intro rho.
  specialize (H rho).
  apply (f_equal (fun z => match z with Some e => e | _ => (build_state m (E rho), v) end))
    in H.
  split; [exact (f_equal fst H)|exact (f_equal snd H)].
}
destruct (L 0%R) as [M V].
subst w.
assert (Q : m = n).
{
  apply (f_equal reify_state) in M.
  cbn [fst apply_channel] in M.
  now rewrite !reify_build in M.
}
subst n.
assert (A : E = F).
{
  apply eqtype.val_inj.
  apply (proj1 (superopP _ _)).
  intro rho.
  pose proof (proj1 (L rho)) as K.
  apply (f_equal (state_at m)) in K.
  cbn [fst apply_channel] in K.
  now rewrite !state_at_build in K.
}
now subst F.
Qed.

Definition reindex d input (b : ReturnBranch input) : ReturnBranch input :=
  match b with
  | Some (existT n E, v) => Some (existT _ (replace_index d n) E, v)
  | None => None
  end.

Lemma reindex_action d input (b : ReturnBranch input) rho :
  apply_return rho (reindex d input b) =
  option_map (map_result (replace d)) (apply_return rho b).
Proof.
destruct b as [[[m E] v]|]; reflexivity.
Qed.

Definition erase input (b : ReturnBranch input) := reindex (fun _ _ => None) input b.

Theorem project_branch p args views input d r :
  (forall rho, NoReads p args views (build_state input rho)) ->
  erase input (procedure_instrument p args views input r) =
  erase (replace_index d input) (procedure_instrument p args views (replace_index d input) r).
Proof.
intro N.
apply (return_ext input).
intro rho.
unfold erase.
rewrite !reindex_action.
exact (f_equal (fun f : Route -> option (State * Value) => f r)
  (project_instrument p args views input rho (replace_index d input) rho
    (N rho) (replace_agree d (build_state input rho)))).
Qed.

Theorem replace_branch p args views input d r :
  (forall rho, NoReads p args views (build_state input rho)) ->
  (forall rho, NoWrites p args views (build_state (replace_index d input) rho)) ->
  procedure_instrument p args views (replace_index d input) r =
  reindex d input (procedure_instrument p args views input r).
Proof.
intros N W.
apply (return_ext input).
intro rho.
rewrite reindex_action.
transitivity (run_proc r p args views
  (build_state (replace_index d input) rho)).
- exact (procedure_action _ _ _ _ _ _).
- rewrite procedure_action.
  exact (replace_route _ _ _ _ _ _ (N rho) (W rho)).
Qed.

End Hidden.
End ReadFrame.

(* Quantum context preservation for successful finite routes (Theorem 2).
   The fresh identifier stays monotone even across scope restoration. *)
Module EnvPreservation.
Import ContextExecution QuantumCoverage.

Definition fresh s :=
  forall n T, live_roots s (LocalRoot n) = Some T -> lt n (fresh_id s).

Definition unique s := NoDup (map fst (projT1 (heap s))).

Record preserves Q s Q' t : Prop := {
  counter : le (fresh_id s) (fresh_id t);
  retained : forall r T, live_roots s r = Some T -> live_roots t r = Some T;
  distinct : unique s -> unique t;
  reserved : fresh s -> fresh t;
  typed : EnvTyped (live_roots s) Q (references s) ->
    EnvTyped (live_roots t) Q' (references t);
  allocated : exists extra, projT1 (heap t) = List.app extra (projT1 (heap s)) /\
    forall e, In e extra -> exists n, fst e = LocalRoot n /\
      le (fresh_id s) n /\ lt n (fresh_id t)
}.

Lemma compose Q s R t S u :
  preserves Q s R t -> preserves R t S u -> preserves Q s S u.
Proof.
intros [A B C D E [x [L U]]] [F G H J K [y [M V]]].
constructor.
- exact (PeanoNat.Nat.le_trans _ _ _ A F).
- intros r T R0.
  now apply G, B.
- auto.
- auto.
- auto.
- exists (List.app y x).
  split.
  + now rewrite M L app_assoc.
  + intros e W.
    apply in_app_iff in W as [W|W].
    * destruct (V e W) as [n [NE [Lo P]]].
      exists n.
      split; [exact NE|].
      split; [exact (PeanoNat.Nat.le_trans _ _ _ A Lo)|exact P].
    * destruct (U e W) as [n [NE [Lo P]]].
      exists n.
      split; [exact NE|].
      split; [exact Lo|exact (PeanoNat.Nat.lt_le_trans _ _ _ P F)].
Qed.

Lemma stable Q s t :
  le (fresh_id s) (fresh_id t) -> references t = references s ->
  projT1 (heap t) = projT1 (heap s) -> preserves Q s Q t.
Proof.
intros A E L.
assert (R : live_roots t = live_roots s).
{
  unfold live_roots, view_type.
  now rewrite L.
}
constructor; [exact A|now rewrite R|unfold unique; now rewrite L| |now rewrite R E|].
- intros H n T N.
  rewrite R in N.
  exact (PeanoNat.Nat.lt_le_trans _ _ _ (H n T N) A).
- exists []; split; [exact L|intros e []].
Qed.

Lemma view_extension (f g : RootTypes) v T :
  (forall r t, f r = Some t -> g r = Some t) ->
  ViewTyped f v T -> ViewTyped g v T.
Proof.
intros E H.
induction H; econstructor; eauto.
Qed.

Lemma new_root r T h L : projT1 (heap h) = (r, T) :: L ->
  forall u, live_roots h u =
    if root_eqb u r then Some T
    else match at_root u L with Some (existT t _) => Some t | None => None end.
Proof.
intros E u.
unfold live_roots, view_type.
rewrite E.
cbn [locate at_root].
destruct (root_eqb u r); [reflexivity|].
destruct (at_root u L) as [[t p]|]; reflexivity.
Qed.

Lemma old_root s u :
  live_roots s u =
    match at_root u (projT1 (heap s)) with Some (existT t _) => Some t | None => None end.
Proof.
unfold live_roots, view_type.
cbn [locate].
destruct (at_root u _) as [[t p]|]; reflexivity.
Qed.

Lemma absent r (L : Layout) :
  has (fun e => root_eqb r (fst e)) L = false ->
  ~ In r (map fst L) /\ at_root r L = None.
Proof.
induction L as [|[u t] L IH]; [now split|].
cbn [has fst map at_root].
destruct (root_eqb r u) eqn:R; [discriminate|].
intros H.
destruct (IH H) as [A B].
split.
- intros [E|E]; [subst u|contradiction].
  unfold root_eqb in R.
  destruct (root_eq_dec _ _) in R; congruence.
- now rewrite B.
Qed.

Lemma allocation r t h k :
  alloc r t h = Some k -> projT1 k = (r, t) :: projT1 h /\
  has (fun e => root_eqb r (fst e)) (projT1 h) = false.
Proof.
destruct h.
unfold alloc.
destruct (has _ _); [discriminate|].
injection 1 as <-.
now split.
Qed.

Lemma declare Q d s t :
  fresh_quantum d s = Some t -> preserves Q s (d :: Q) t.
Proof.
unfold fresh_quantum.
destruct (references _ _); [discriminate|].
destruct (alloc _ _ _) as [k|] eqn:A; [|discriminate].
destruct (allocation _ _ _ _ A) as [L H].
destruct (absent _ _ H) as [U N].
intro E.
assert (R : forall u, live_roots t u =
  if root_eqb u (LocalRoot (fresh_id s)) then Some (qdecl_type d) else live_roots s u).
{
  intro u.
  rewrite (old_root s u).
  apply new_root.
  now injection E as <-.
}
assert (C : fresh_id t = S (fresh_id s)) by (now injection E as <-).
assert (D : forall r T, live_roots s r = Some T -> live_roots t r = Some T).
{
  intros r T G.
  rewrite R.
  destruct (root_eqb _ _) eqn:K; [|exact G].
  apply root_eqb_spec in K.
  subst r.
  rewrite old_root N in G.
  discriminate.
}
constructor.
- rewrite C.
  apply PeanoNat.Nat.le_succ_diag_r.
- exact D.
- unfold unique.
  injection E as <-.
  cbn [heap].
  rewrite L.
  now constructor.
- intros F n T B.
  rewrite C.
  rewrite R in B.
  destruct (root_eqb _ _) eqn:K.
  + apply root_eqb_spec in K.
    injection K as ->.
    apply PeanoNat.Nat.lt_succ_diag_r.
  + exact (PeanoNat.Nat.lt_lt_succ_r _ _ (F n T B)).
- intros G x T B.
  cbn [qlookup] in B.
  injection E as <-.
  cbn [references].
  unfold put_qenv.
  destruct (String.eqb x (qdecl_name d)).
  + injection B as <-.
    eexists.
    split; [reflexivity|].
    apply V_Root.
    rewrite R.
    unfold root_eqb.
    destruct (root_eq_dec _ _); congruence.
  + destruct (G _ _ B) as [v [V P]].
    exists v.
    split; [exact V|].
    eapply view_extension; [exact D|exact P].
- exists [(LocalRoot (fresh_id s), qdecl_type d)].
  split.
  + now injection E as <-.
  + intros e [ <-|[]].
    exists (fresh_id s).
    split; [reflexivity|].
    rewrite C.
    split; [constructor|apply PeanoNat.Nat.lt_succ_diag_r].
Qed.

Lemma write_counter o dst x s t :
  write_value o dst x s = Some t -> fresh_id t = fresh_id s.
Proof.
revert x s t.
induction dst; intros x s t E; cbn [write_value] in E.
- now injection E as <-.
- unfold store_value in E.
  destruct (slot _ _), o; try discriminate; now injection E as <-.
- destruct (as_type _ _) as [a|] eqn:A; cbn [bind] in E; try discriminate.
  destruct (write_value _ _ _ _) as [u|] eqn:F; cbn [bind] in E; try discriminate.
  rewrite (IHdst2 _ _ _ E).
  exact (IHdst1 _ _ _ F).
Qed.

Lemma written Q o dst x s t :
  write_value o dst x s = Some t -> preserves Q s Q t.
Proof.
intro H.
destruct (write_frame _ _ _ _ _ H) as [R L].
apply stable; [rewrite (write_counter _ _ _ _ _ H); constructor|exact R|now rewrite L].
Qed.

Lemma released Q s u t :
  le (fresh_id s) (fresh_id u) ->
  scope_exit s u = Some t \/ return_to s u = Some t -> preserves Q s Q t.
Proof.
unfold scope_exit, return_to.
destruct (release_to _ _) as [h|] eqn:J;
  [|intros _ [E|E]; discriminate].
assert (L : projT1 h = projT1 (heap s)).
{
  destruct (heap u).
  eapply ContextPreservation.closed_layout; exact J.
}
intros C [E|E]; injection E as <-; apply stable; first [exact C|reflexivity|exact L].
Qed.

Lemma entry p args views s u :
  enter_proc p args views s = Some u -> fresh_id u = fresh_id s.
Proof.
unfold enter_proc.
destruct (andb _ _); [|discriminate].
intro E.
open_bindings E.
now injection E as <-.
Qed.

Theorem command r o c Q s t :
  eval_route r o c s = Some t -> preserves Q s (qcontext_after Q c) t.
Proof.
revert o c Q s t.
induction r as [|i|r IH|a IHa b IHb]; intros o c Q s t E;
  destruct c as [| |x y|body|d init|dst e|T dst e|e x y|e body|dst p es rs|
    d|q e|e q|out dst e q]; cbn [eval_route] in E; try discriminate;
  cbn [qcontext_after].
- injection E as <-.
  apply stable; reflexivity.
- unfold declare_value in E.
  destruct (slot _ _) in E; try discriminate.
  destruct init; open_bindings E; injection E as <-; apply stable; reflexivity.
- open_bindings E.
  eapply written; exact E.
- destruct (typed_value _ _ _ _) as [[]|] in E; try discriminate.
  injection E as <-.
  apply stable; reflexivity.
- now apply declare.
- unfold init_view in E.
  open_bindings E.
  injection E as <-.
  apply stable; [reflexivity|reflexivity|].
  cbn [with_heap heap].
  eapply coords_layout; eassumption.
- unfold apply_view in E.
  open_bindings E.
  injection E as <-.
  apply stable; [reflexivity|reflexivity|].
  cbn [with_heap heap].
  eapply coords_layout; eassumption.
- unfold sample_index in E.
  open_bindings E.
  eapply compose; [|eapply written; exact E].
  apply stable; [reflexivity|reflexivity|].
  cbn [with_heap heap].
  destruct (heap s); reflexivity.
- unfold measure_index in E.
  open_bindings E.
  eapply compose; [|eapply written; exact E].
  apply stable; [reflexivity|reflexivity|].
  cbn [with_heap heap].
  eapply coords_layout; eassumption.
- open_bindings E.
  eapply released; [|left; exact E].
  eapply counter.
  eapply (IH _ _ Q); eassumption.
- destruct (typed_value _ _ _ _) as [test|] in E; [|discriminate].
  cbn [bind] in E.
  open_bindings E.
  eapply released; [|left; exact E].
  eapply counter.
  eapply (IH _ _ Q); eassumption.
- open_bindings E.
  eapply compose; [|eapply written; exact E].
  eapply released; [|right; eassumption].
  match goal with
  | H : enter_proc _ _ _ s = Some ?u,
    D : eval_route r _ _ ?u = Some _ |- _ =>
      rewrite -(entry _ _ _ _ _ H); exact (counter _ _ _ _ (IH _ _ Q _ _ D))
  end.
- open_bindings E.
  eapply compose; [eapply IHa; eassumption|eapply IHb; exact E].
- destruct (typed_value _ _ _ _) as [[]|] in E; try discriminate.
  cbn [bind] in E.
  open_bindings E.
  eapply compose; [|exact (IHb _ _ Q _ _ E)].
  eapply released; [|left; eassumption].
  eapply counter.
  eapply (IHa _ _ Q); eassumption.
Qed.

Theorem procedure r p args views Q s t v :
  run_proc r p args views s = Some (t, v) -> preserves Q s Q t.
Proof.
unfold run_proc.
intro R.
open_bindings R.
injection R as <- <-.
eapply released; [|right; eassumption].
match goal with
| H : enter_proc _ _ _ s = Some ?u,
  D : eval_route r _ _ ?u = Some _ |- _ =>
    rewrite -(entry _ _ _ _ _ H); exact (counter _ _ _ _ (command _ _ _ Q _ _ D))
end.
Qed.

Lemma reenter p args views s t u :
  projT1 (heap t) = projT1 (heap s) ->
  enter_proc p args views s = Some u ->
  exists w, enter_proc p args views t = Some w /\ references w = references u.
Proof.
unfold enter_proc, view_type.
intros L H.
rewrite L.
destruct (andb _ _) in H |- *; [|discriminate].
destruct (bind_classical _ _); cbn [bind] in H |- *; [|discriminate].
destruct (bind_qargs _ _); cbn [bind] in H |- *; [|discriminate].
injection H as <-.
eexists.
now split.
Qed.

Theorem return_compatible p (W : ProcWF p) args views s r t v :
  TypedSemantics.Compatible p args views s ->
  run_proc r p args views s = Some (t, v) ->
  TypedSemantics.Compatible p args views t.
Proof.
intros P H.
destruct (TypedSemantics.return_invariants p W args views s r t v P H)
  as [G [_ [_ [_ [L Live]]]]].
pose proof (procedure _ _ _ _ (entryQ p) _ _ _ H) as M.
destruct P as [_ _ U F A B [start [E T]]].
assert (D : live_roots t = live_roots s).
{
  unfold live_roots, view_type.
  now rewrite L.
}
constructor.
- exact G.
- exact Live.
- exact (distinct _ _ _ _ M U).
- exact (reserved _ _ _ _ M F).
- exact A.
- now rewrite D.
- destruct (reenter _ _ _ _ _ _ L E) as [w [R K]].
  exists w.
  split; [exact R|now rewrite D K].
Qed.

Section CommandState.
Import TypedSemantics ContextPreservation.

Variables (G : ContextAt) (c : Cmd).

Record compatible D Q s : Prop := {
  classical_fields : forall M, component G c (ModuleNode M) -> forall d,
    In d (module_globals M) -> forall v,
    globals s (module_name M) (decl_name d) = Some v -> HasValueType (decl_type d) v;
  quantum_fields : forall M, component G c (ModuleNode M) -> forall d,
    In d (module_qglobals M) ->
    live_roots s (GlobalRoot (module_name M) (qdecl_name d)) = Some (qdecl_type d);
  local_cells : ContextPreservation.frame D (locals s);
  variables : EnvTyped (live_roots s) Q (references s);
  unique_roots : EnvPreservation.unique s;
  fresh_names : EnvPreservation.fresh s
}.

(* The classical preservation theorem is indexed by a dependency root.
   Its immediate successors for an isolated command are precisely the
   owner and direct callees. No procedure is executed at this root. *)
Local Definition source := ProcDef (kind G) (owner G) EmptyString
  (classical G) (quantum G) unit c (ENative tt).

Local Lemma components M :
  Reach (ProcNode source) (ModuleNode M) <-> component G c (ModuleNode M).
Proof.
split.
- intros H.
  inversion H as [|x y z D R]; subst.
  unfold Direct, successors in D.
  apply in_app_iff in D as [O|K].
  + change (In y (match owner G with Some N => [ModuleNode N] | None => [] end)) in O.
    destruct (owner G) as [N|] eqn:E; [|contradiction].
    destruct O as [ <-|[]].
    left.
    now exists N.
  + apply in_map_iff in K as [p [ <- V]].
    right.
    now exists p.
- intros [[N [O R]]|[p [H R]]].
  + eapply ReachNext; [apply direct_owner; exact O|exact R].
  + eapply ReachNext; [apply direct_call; exact H|exact R].
Qed.

Theorem command_compatible (W : WellFormed G c) r s t :
  compatible (classical G) (visibleQ G) s ->
  execute G c W r s = Some t ->
  compatible (context_after (classical G) c) (qcontext_after (visibleQ G) c) t.
Proof.
intros [A B F E U N] H.
have V : valid (ProcNode source) (classical G) s.
  split; [|exact F].
  intros M R.
  apply A.
  now apply components.
have Share : SharedSchemaCoherent (ProcNode source).
  intros M P R S.
  apply (shared _ _ W); now apply components.
have Calls : CheckedCalls (ProcNode source) c.
  intros p D.
  split.
  - apply reach_direct.
    apply direct_call.
    exact D.
  - eapply command_callees_checked; [apply (TypedSemantics.typed _ _ W)|exact D].
have O : OwnerReach (ProcNode source) (owner G).
  exact (proc_owner_reachable _ _ (ReachRefl (ProcNode source))).
destruct (command_preserves r _ Share (kind G) _ _ (visibleQ G) c _ t O Calls
  (proj1 (TypedSemantics.typed _ _ W)) (TypedSemantics.distinct _ _ W) V H) as [A' F'].
pose proof (EnvPreservation.command r (direction G) c (visibleQ G) s t H) as P.
constructor.
- intros M R.
  apply A'.
  now apply components.
- intros M R d K.
  exact (retained _ _ _ _ P _ _ (B M R d K)).
- exact F'.
- exact (EnvPreservation.typed _ _ _ _ P E).
- exact (EnvPreservation.distinct _ _ _ _ P U).
- exact (reserved _ _ _ _ P N).
Qed.

End CommandState.
End EnvPreservation.

(* Each output label restores the caller context independently of the matrix. *)
Module NativeReturns.
Import NativeLimits CQKernels CQState.

Theorem frame a (i : exits a) rho :
  let s := build_state (input a) rho in
  let t := fst (key i) in
  ProcWF (proc a) ->
  TypedSemantics.Compatible (proc a) (args a) (views a) s ->
  meta_locals t = meta_locals (input a) /\
  meta_references t = meta_references (input a) /\
  meta_layout t = meta_layout (input a) /\
  le (meta_fresh (input a)) (meta_fresh t) /\
  ContextExecution.HasValueType (proc_result (proc a)) (snd (key i)) /\
  forall tau, TypedSemantics.Compatible (proc a) (args a) (views a) (build_state t tau).
Proof.
move=> s t W C.
have [sigma R] := @represented a i rho.
have [_ [V [L [Q [D _]]]]] := TypedSemantics.return_invariants
  (proc a) W (args a) (views a) s _ _ _ C R.
have E := EnvPreservation.procedure _ _ _ _ [] _ _ _ R.
have G := EnvPreservation.return_compatible _ W _ _ _ _ _ _ C R.
split; first exact L.
split; first exact Q.
split; first exact D.
split; first exact (EnvPreservation.counter _ _ _ _ E).
split; first exact V.
move=> tau.
destruct G as [G T U F A B [start [H P]]].
constructor; [exact G |exact T |exact U |exact F |exact A |exact B |].
destruct (EnvPreservation.reenter _ _ _ (build_state t sigma) (build_state t tau) _ erefl H)
  as [w [J K]].
exists w.
split; first exact J.
rewrite K.
exact P.
Qed.
End NativeReturns.

(**md
Procedure boundaries (Definition 16).

A procedure environment specifies legal call results only on its
nonzero blocks. Its enumeration may include additional labels of zero
weight. The path argument below discards those labels before inspecting
the restored frame or the fresh identifier.
*)
Module Boundary.
Import Summable.Exports.
Import CQState CQExecution CQDenotation CQProcedures CQSafe CQPresent
  NativeSemantics ContextExecution ContextPreservation.

Definition initial (x : Metadata) := build_state x 0.

Definition ensures x (b : Branch x) (A : Metadata -> Prop) :=
  match b with
  | None => True
  | Some (existT y E) => (E : 'SO(Space x, Space y)) <> 0 -> A y
  end.
Arguments ensures {x} b A.

Lemma compose x (b : Branch x) k A Q :
  ensures b A -> (forall y, A y -> ensures (k y) Q) ->
  ensures (follow b k) Q.
Proof.
case: b=> [[m E]|] //= H K.
have L := K m.
case: (k m) L=> [[y F]|] //= L N.
apply L.
- apply H=> Z; by apply N; rewrite Z comp_so0r.
by move=> Z; apply N; rewrite Z comp_so0l.
Qed.

Lemma action x (b : Branch x) A :
  (forall y, apply_branch 0 b = Some (initial y) -> A y) -> ensures b A.
Proof.
case: b=> [[y E]|] //= H _; apply H.
by rewrite /CQState.apply_channel /initial linear0.
Qed.

Section Candidate.
Variable P : Environment.

(* The body of a call is supplied by a nonzero native return block.
   Every other operation has the same interpretation as a concrete route. *)
Inductive Body (o : option Name) : Cmd -> Metadata -> Metadata -> Prop :=
| Primitive c r x y :
  eval_route r o c (initial x) = Some (initial y) -> Body o c x y
| Sequence a b x m y :
  Body o a x m -> Body o b m y -> Body o (CSeq a b) x y
| Block c x m y :
  Body o c x m -> scope_exit (initial x) (initial m) = Some (initial y) ->
  Body o (CBlock c) x y
| Choice e a b (u : bool) x m y :
  Body o (if u then a else b) x m ->
  scope_exit (initial x) (initial m) = Some (initial y) ->
  Body o (CIf e a b) x y
| Done e c x : Body o (CWhile e c) x x
| Iteration e c x m u y :
  Body o c x m -> scope_exit (initial x) (initial m) = Some (initial u) ->
  Body o (CWhile e c) u y -> Body o (CWhile e c) x y
| Call dst p es rs args views x m v y :
  operator P p args views x m v <> 0 ->
  write_value o dst v (initial m) = Some (initial y) ->
  Body o (CCall dst p es rs) x y.

Lemma atom o c x r :
  run (routes P) o c x r = instrument o c x r ->
  ensures (run (routes P) o c x r) (Body o c x).
Proof.
move=> ->; apply action=> y H.
apply: (Primitive o c r).
by rewrite /initial -(@instrument_action r o c x 0).
Qed.

Lemma close x m : ensures (exit x m)
  (fun y => scope_exit (initial x) (initial m) = Some (initial y)).
Proof.
apply action=> y; by rewrite /initial (@exitE x m 0 0).
Qed.

Lemma dispatch_body o dst p es rs x r :
  ensures (dispatch (routes P) o dst p es rs x r) (Body o (CCall dst p es rs) x).
Proof.
case: r=> [|i|r|a b] //=.
case: values_of=> [args|] //=; case: checked_registers=> [vs|] //=.
rewrite /routes /encode /CQPresent.code; case: CQPresent.select=> [i|] //=.
pose k := CQKernels.key i.
case W: (classical _ _)=> [[y F]|] //= N.
apply: (Call o dst p es rs args vs x k.1 k.2 y).
- move=> Z; apply N; by rewrite Z comp_so0r.
have H := @classical_writeE o dst k.2 k.1 0.
by rewrite /initial -H W /= /CQState.apply_channel linear0.
Qed.

Lemma strengthen x (b : Branch x) A Q :
  ensures b A -> (forall y, A y -> Q y) -> ensures b Q.
Proof.
case: b=> [[y E]|] //= H L N; exact: L (H N).
Qed.

Lemma run_body o c x r :
  ensures (run (routes P) o c x r) (Body o c x).
Proof.
revert x r; induction c as [| |a IHa b IHb|a IH|d init|dst e|T dst e|
  e a IHa b IHb|e a IH|dst p es rs|d|q e|e q|out dst e q]; intros x r;
  try (apply atom; destruct r; reflexivity).
- case: r=> [|i|r|r s] //.
  apply: (compose _ _ _ _ _ (IHa x r))=> m L.
  apply: (strengthen _ _ _ _ (IHb m s))=> y H.
  exact: (Sequence _ _ _ _ _ _ L H).
- case: r=> [|i|r|r s] //.
  apply: (compose _ _ _ _ _ (IH x r))=> m L.
  apply: (strengthen _ _ _ _ (close x m))=> y H.
  exact: (Block _ _ _ _ _ L H).
- case: r=> [|i|r|r s] //; cbn [run conditional].
  case: typed_value=> [u|] //; cbn [bind].
  have U : ensures (run (routes P) o (if u then a else b) x r)
    (Body o (if u then a else b) x) by case: u.
  have F : (if u then run (routes P) o a else run (routes P) o b) =
    run (routes P) o (if u then a else b) by destruct u.
  rewrite F.
  apply: (compose _ _ _ _ _ U)=> m L.
  apply: (strengthen _ _ _ _ (close x m))=> y H.
  exact: (Choice o e a b u x m y L H).
- cbn [run]; elim: r x=> [|i|r IHr|r IHr s IHs] x //; cbn [loop].
  + case: typed_value=> [[|]|] //= _; exact: Done.
  case: typed_value=> [[|]|] //; cbn [bind].
  apply: (compose _ _ _ (fun u => exists m, Body o a x m /\
    scope_exit (initial x) (initial m) = Some (initial u))).
  + apply: (compose _ _ _ _ _ (IH x r))=> m L.
    apply: (strengthen _ _ _ _ (close x m))=> y H.
    by exists m.
  move=> u [m [L H]].
  apply: (strengthen _ _ _ _ (IHs u))=> y K.
  exact: (Iteration o e a x m u y L H K).
exact: dispatch_body.
Qed.

Definition Counters root (Q : Environment) :=
  forall p args vs x y v, Reach root (ProcNode p) -> ProcTyped p ->
    operator Q p args vs x y v <> 0 ->
    (meta_fresh x <= meta_fresh y)%coq_nat.

Lemma body_counter root : Counters root P -> forall o c x y,
  Body o c x y -> CheckedCalls root c -> (meta_fresh x <= meta_fresh y)%coq_nat.
Proof.
move=> C o c x y B; induction B; move=> CC.
- exact (@EnvPreservation.counter _ _ _ _ (@EnvPreservation.command r o c [] _ _ H)).
- have [L R] := checked_calls_app _ _ _ CC.
  exact: PeanoNat.Nat.le_trans (IHB1 L) (IHB2 R).
- exact (@EnvPreservation.counter _ _ _ _
    (@EnvPreservation.released [] (initial x) (initial m) (initial y) (IHB CC) (or_introl H))).
- have [L R] := checked_calls_app _ a b CC.
  have A : CheckedCalls root (if u then a else b) by destruct u.
  exact (@EnvPreservation.counter _ _ _ _
    (@EnvPreservation.released [] (initial x) (initial m) (initial y) (IHB A) (or_introl H))).
- constructor.
- have R := @EnvPreservation.released [] (initial x) (initial m) (initial u)
    (IHB1 CC) (or_introl H).
  exact: PeanoNat.Nat.le_trans (@EnvPreservation.counter _ _ _ _ R) (IHB2 CC).
have F : meta_fresh y = meta_fresh m := EnvPreservation.write_counter _ _ _ _ _ H0.
have [R T] := CC p (or_introl Logic.eq_refl).
rewrite F; exact: C R T H.
Qed.

Definition Fields root (Q : Environment) :=
  forall p args vs x y v, Reach root (ProcNode p) -> ProcTyped p ->
    GlobalsConform root (meta_globals x) ->
    operator Q p args vs x y v <> 0 ->
    GlobalsConform root (meta_globals y) /\ meta_locals y = meta_locals x /\
      HasValueType (proc_result p) v.

Theorem body_fields root o c x y :
  SharedSchemaCoherent root -> Fields root P -> Body (origin_name o) c x y ->
  forall k D Q, OwnerReach root o -> CheckedCalls root c ->
    LocalCmdTyped k o (D ++ origin_fieldsC o) Q c ->
    NoDup (names (D ++ origin_fieldsC o) ++ qnames Q) ->
    ContextPreservation.valid root D (initial x) ->
    ContextPreservation.valid root (context_after D c) (initial y).
Proof.
intros Share F B; induction B; intros k D Q R CC Ty Un V.
- exact (@command_preserves r root Share k o D Q c _ _ R CC Ty Un V H).
- destruct Ty as [A B].
  rewrite after_app in B.
  destruct (checked_calls_app _ _ _ CC) as [CA CB].
  have W := IHB1 _ _ _ R CA A Un V.
  exact (IHB2 _ _ _ R CB B (distinct_after _ _ _ _ _ A Un) W).
- change (LocalCmdTyped k o (D ++ origin_fieldsC o) Q c) in Ty.
  have W := IHB _ _ _ R CC Ty Un V.
  have L := local_distinct _ _ _ (distinct_after _ _ _ _ _ Ty Un).
  exact (scoped _ _ _ _ _ _ (proj2 V) W L H).
- destruct Ty as [_ [A B']].
  destruct (checked_calls_app _ a b CC) as [CA CB].
  destruct u.
  + have W := IHB _ _ _ R CA A Un V.
    have L := local_distinct _ _ _ (distinct_after _ _ _ _ _ A Un).
    exact (scoped _ _ _ _ _ _ (proj2 V) W L H).
  have W := IHB _ _ _ R CB B' Un V.
  have L := local_distinct _ _ _ (distinct_after _ _ _ _ _ B' Un).
  exact (scoped _ _ _ _ _ _ (proj2 V) W L H).
- exact V.
- have T := proj2 Ty.
  have W := IHB1 _ _ _ R CC T Un V.
  have L := local_distinct _ _ _ (distinct_after _ _ _ _ _ T Un).
  have U := scoped _ _ _ _ _ _ (proj2 V) W L H.
  exact (IHB2 _ _ _ R CC Ty Un U).
destruct (CC p (or_introl Logic.eq_refl)) as [Rp Pt].
destruct Ty as [_ [[T _] _]].
have [G [L W]] := F p args views x m v Rp Pt (proj1 V) H.
have M : ContextPreservation.valid root D (initial m).
  split; first exact G.
  change (ContextPreservation.frame D (meta_locals m)).
  rewrite L; exact (proj2 V).
exact (target _ _ _ _ _ Share R T (global_distinct _ _ _ Un) _ _ _ M W H0).
Qed.

Lemma witness (U V : chsType) (f : Route -> 'SO(U, V)) :
  sum f <> 0 -> exists r, f r <> 0.
Proof.
move=> N; case: (boolp.pselect (exists r, f r <> 0))=> // E.
exfalso; apply N.
transitivity (sum (fun _ : Route => (0 : 'SO(U, V)))); last exact: summable_sum_cst0.
apply: cqstate.eq_sum=> r.
case: (boolp.pselect (f r = 0))=> // H; exfalso; apply E; by exists r.
Qed.

Lemma at_output x y (b : Branch x) Q :
  ensures b Q -> (if b is Some e then channel_at y e else 0) <> 0 -> Q y.
Proof.
case: b=> [[m E]|] // A.
case: (boolp.pselect (m = y))=> [ <- |H].
- by rewrite CQComposition.channel_at_self; apply A.
rewrite /channel_at; by case: ClassicalEpsilon.excluded_middle_informative.
Qed.

Lemma D_body o c x y : D P o c x y <> 0 -> Body o c x y.
Proof.
rewrite /D /NativeOrder.block /aggregate_channel.
move=> N; have [r R] := witness _ _ _ N.
exact (at_output _ _ _ _ (run_body o c x r) R).
Qed.

Definition returns x (b : ReturnBranch x) (Q : Metadata -> Value -> Prop) :=
  match b with
  | None => True
  | Some (existT y E, v) => (E : 'SO(Space x, Space y)) <> 0 -> Q y v
  end.
Arguments returns {x} b Q.

Lemma return_follow x (b : Branch x) k A Q :
  ensures b A -> (forall m, A m -> returns (k m) Q) ->
  returns (follow_return b k) Q.
Proof.
case: b=> [[m E]|] //= H K.
have L := K m.
case: (k m) L=> [[[y F] v]|] //= L N.
apply L.
- apply H=> Z; by apply N; rewrite Z comp_so0r.
by move=> Z; apply N; rewrite Z comp_so0l.
Qed.

Lemma return_action x (b : ReturnBranch x) A :
  (forall y v, apply_return 0 b = Some (initial y, v) -> A y v) -> returns b A.
Proof.
case: b=> [[[y E] v]|] //= H _; apply H.
by rewrite /CQState.apply_channel /initial linear0.
Qed.

Definition path p args views x y v :=
  exists m n,
    enter_proc p args views (initial x) = Some (initial m) /\
    Body (owner_name p) (proc_body p) m n /\
    return_to (initial x) (initial n) = Some (initial y) /\
    HasValueType (proc_result p) v.

Lemma route_path p args views x r :
  returns (lift (routes P) p args views x r) (path p args views x).
Proof.
rewrite /lift /CQRecursion.invoke.
apply: (return_follow _ _ _ (fun m => enter_proc p args views (initial x) = Some (initial m))).
- apply action=> m; by rewrite /initial (@entryE p args views x 0).
move=> m E.
apply: (return_follow _ _ _ _ _ (run_body _ _ m r))=> n B.
apply return_action=> y v; rewrite (@finish_proc_action p x n 0 0).
case: typed_value=> [a|] //=.
case T: (return_to _ _)=> [u|] //=.
intros [= U <-]; exists m, n; split; first exact E.
split; first exact B.
split; last exact: boxed.
by rewrite /initial T U.
Qed.

Lemma Phi_path p args views x y v :
  operator (Phi P) p args views x y v <> 0 -> path p args views x y v.
Proof.
change (blocks (lift (routes P)) p args views x y v <> 0 -> path p args views x y v).
rewrite /blocks; move=> N; have [r R] := witness _ _ _ N.
have H := route_path p args views x r.
case: (lift _ _ _ _ _ _) R H=> [[b w]|] //.
rewrite /result_at; cbn [snd fst].
case: ClassicalEpsilon.excluded_middle_informative=> [H|D] // R T; subst v.
apply: (at_output x y (Some b) (fun t => path p args views x t w)); last exact R.
by case: b R T.
Qed.

Theorem illegal p args views x :
  enter_proc p args views (initial x) = None ->
  forall y v, operator (Phi P) p args views x y v = 0.
Proof.
move=> E y v; case: (boolp.pselect (operator (Phi P) p args views x y v = 0))=> // N.
have [m [n [H _]]] := Phi_path _ _ _ _ _ _ N.
by rewrite E in H.
Qed.

Definition restored x y :=
  meta_locals y = meta_locals x /\ meta_references y = meta_references x /\
  meta_layout y = meta_layout x.

Lemma returned x n y :
  return_to (initial x) (initial n) = Some (initial y) ->
  restored x y /\ meta_fresh y = meta_fresh n /\ meta_globals y = meta_globals n.
Proof.
rewrite /return_to /release_to /initial /build_state /=.
case E: (close_prefix _ _)=> [h|] //=.
have L := closed_layout _ _ _ _ E.
move=> [= G F R H J].
rewrite H in L; by split; [split; [|split]|split].
Qed.

Theorem phi_counter root : Counters root P -> Counters root (Phi P).
Proof.
move=> C p args views x y v R T N.
have [m [n [E [B [K W]]]]] := Phi_path _ _ _ _ _ _ N.
have J : meta_fresh m = meta_fresh x := EnvPreservation.entry _ _ _ _ _ E.
rewrite -J (proj1 (proj2 (returned _ _ _ K))).
exact (body_counter root C _ _ _ _ B (checked_calls_body _ _ R T)).
Qed.

Theorem phi_fields root :
  SharedSchemaCoherent root -> Fields root P -> Fields root (Phi P).
Proof.
move=> S F p args views x y v R T V N.
have [m [n [E [B [K W]]]]] := Phi_path _ _ _ _ _ _ N.
have [[L _] [_ G]] := returned _ _ _ K.
split; last by split.
rewrite G.
have A := entered root _ _ _ (initial x) _ V E.
have H := proc_owner_reachable _ _ R.
have Z := checked_calls_body _ _ R T.
apply procedure_uses_own_context in T as [U [_ [[Ty _] _]]].
exact (proj1 (body_fields _ _ _ _ _ S F B _ _ _ H Z Ty U A)).
Qed.

End Candidate.

(**md
The quantification is restricted to a root's reachable, well-typed
procedures. The initial zero matrix probes the admission test only.
The test is independent of the caller's density matrix.
*)
Definition Legal root (P : Environment) :=
  forall p args views x y v, Reach root (ProcNode p) -> ProcTyped p ->
    operator P p args views x y v <> 0 ->
    (forall rho, enter_proc p args views (build_state x rho) <> None) /\
    restored x y /\ HasValueType (proc_result p) v /\
    (meta_fresh x <= meta_fresh y)%coq_nat /\
    (GlobalsConform root (meta_globals x) -> GlobalsConform root (meta_globals y)).

Lemma entry_independent p args views x :
  enter_proc p args views (initial x) <> None ->
  forall rho, enter_proc p args views (build_state x rho) <> None.
Proof.
move=> N rho E; apply N; rewrite /initial.
rewrite -(@entryE p args views x 0).
rewrite -(@entryE p args views x rho) in E.
by case: (entry _ _ _ _) E.
Qed.

Lemma legal_fields root P : Legal root P -> Fields root P.
Proof.
move=> L p args vs x y v R T G H.
have [_ [[F _] [W [_ K]]]] := L p args vs x y v R T H.
by split; [apply K|split].
Qed.

Lemma legal_counters root P : Legal root P -> Counters root P.
Proof.
move=> L p args vs x y v R T H.
by have [_ [_ [_ [J _]]]] := L p args vs x y v R T H.
Qed.

Theorem phi_legal root P :
  SharedSchemaCoherent root -> Legal root P -> Legal root (Phi P).
Proof.
move=> S L p args vs x y v R T H.
have [m [n [E [_ [K W]]]]] := Phi_path P _ _ _ _ _ _ H.
split; first by apply entry_independent; rewrite E.
split; first exact (proj1 (returned _ _ _ K)).
split; first exact W.
split; first exact (phi_counter P root (legal_counters _ _ L) _ _ _ _ _ _ R T H).
move=> G; exact (proj1 (phi_fields P root S (legal_fields _ _ L) _ _ _ _ _ _ R T G H)).
Qed.

Theorem zero_legal root : Legal root zero.
Proof.
move=> p args vs x y v R T H; exfalso; apply H.
change (sum (fun _ : Route => (0 : 'SO(Space x, Space y))) = 0).
exact: summable_sum_cst0.
Qed.

Theorem iterate_legal root :
  SharedSchemaCoherent root -> forall n, Legal root (iterate n).
Proof.
move=> S; elim=> [|n IH]; first exact: zero_legal.
exact: phi_legal S IH.
Qed.

Theorem limit_legal root F G :
  NativeContinuity.tends F G -> (forall n, Legal root (F n)) -> Legal root G.
Proof.
move=> C L p args views x y v R T N.
case: (boolp.pselect (exists n, operator (F n) p args views x y v <> 0))=> [[n H]|E].
- exact (L n _ _ _ _ _ _ R T H).
exfalso; apply N; apply: le_anti; apply/andP; split.
- apply/(CQRecursion.stage_lub (C p args views x y v))=> n.
  case: (boolp.pselect (operator (F n) p args views x y v = 0))=> [-> |H].
  + exact: lexx.
  exfalso; apply E; by exists n.
rewrite geso0_cpE; exact: (proj1 (NativeSemantics.valid G)).
Qed.

Theorem solution_legal root : SharedSchemaCoherent root -> Legal root solution.
Proof.
move=> S; exact (limit_legal _ _ _ NativeContinuity.iterate_tends (iterate_legal root S)).
Qed.

Theorem D_preserves root P k o Delta Q c x y :
  SharedSchemaCoherent root -> Legal root P ->
  OwnerReach root o -> CheckedCalls root c ->
  LocalCmdTyped k o (Delta ++ origin_fieldsC o) Q c ->
  NoDup (names (Delta ++ origin_fieldsC o) ++ qnames Q) ->
  ContextPreservation.valid root Delta (initial x) ->
  D P (origin_name o) c x y <> 0 ->
    ContextPreservation.valid root (context_after Delta c) (initial y) /\
    (meta_fresh x <= meta_fresh y)%coq_nat.
Proof.
move=> S L R C T U V N.
have B := D_body _ _ _ _ _ N.
split.
- exact (body_fields _ _ _ _ _ _ S (legal_fields _ _ L) B _ _ _ R C T U V).
exact (body_counter P root (legal_counters _ _ L) _ _ _ _ B C).
Qed.

(* The same caller can use the returned metadata with any output density. *)
Theorem compatible P p args views x y v rho sigma :
  Legal (ProcNode p) P -> ProcTyped p ->
  TypedSemantics.Compatible p args views (build_state x rho) ->
  operator P p args views x y v <> 0 ->
  TypedSemantics.Compatible p args views (build_state y sigma).
Proof.
move=> L T C N.
have [_ [[_ [R E]] [_ [J G]]]] := L p args views x y v (ReachRefl _) T N.
have F := EnvPreservation.stable (entryQ p) (build_state x rho) (build_state y sigma) J R E.
destruct C as [A B U V K H [start [I W]]].
have D : live_roots (build_state y sigma) = live_roots (build_state x rho).
  by rewrite /live_roots /view_type /build_state /= E.
constructor.
- exact (G A).
- by rewrite /globals_live D.
- exact (EnvPreservation.distinct _ _ _ _ F U).
- exact (EnvPreservation.reserved _ _ _ _ F V).
- exact K.
- by rewrite D.
destruct (EnvPreservation.reenter p args views (build_state x rho) (build_state y sigma) _ E I)
  as [u [M Q]].
exists u; split; first exact M.
by rewrite D Q.
Qed.

End Boundary.

Set Implicit Arguments.

(**md
## Reduction in a finite computational basis

The visible index fixes the output basis vector. The relation on input
indices specifies when their hidden components agree. Each equivalence
class gives one Kraus operator. The trace condition expresses that the
visible index together with the hidden class identifies the input.
*)
Module Marginal.
Section Projection.
Variables (A B : ihbFinType) (visible : A -> B) (same : A -> A -> bool).

Definition gather (p : A -> bool) : 'Hom('Hs A, 'Hs B) :=
  \sum_(i : A) [> (if p i then t2tv (visible i) else 0); t2tv i <].

Lemma gatherE p i :
  gather p (t2tv i) = if p i then t2tv (visible i) else 0.
Proof.
rewrite /gather sum_lfunE (bigD1 i) //=.
rewrite outpE_onb.
rewrite big1 ?addr0 //.
by move=> j H; rewrite outpE_onb_cond (negbTE H) scale0r.
Qed.

Definition reduction : 'SO('Hs A, 'Hs B) :=
  opsumso (fun i => gather (fun j => j == i)) (fun i => gather (same i)).

Lemma reduce_unit i j :
  reduction [> t2tv i; t2tv j <] =
  if same i j then [> t2tv (visible i); t2tv (visible j) <] else 0.
Proof.
rewrite /reduction opsumsoE (bigD1 i) //=.
rewrite outp_compr outp_compl adjfK !gatherE eqxx.
rewrite big1 ?addr0.
- move=> k H.
  rewrite outp_compr outp_compl adjfK gatherE eq_sym (negbTE H).
  exact: linear0l.
- by case: (same i j); rewrite ?outp0.
Qed.

Lemma reduction_trace (X : 'End('Hs A)) :
  (forall i j, (same i j && (visible i == visible j)) = (i == j)) ->
  \Tr (reduction X) = \Tr X.
Proof.
move=> H.
rewrite [X](onb_lfun2id t2tv) !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=.
apply: eq_bigr=> j _.
rewrite !linearZ /= reduce_unit outp_trlf t2tv_dot eq_sym -(H j i).
case: (same j i)=> /=.
- by rewrite outp_trlf t2tv_dot eq_sym.
- by rewrite linear0.
Qed.

Section Equivalence.
Hypotheses (R : reflexive same) (S : symmetric same) (T : transitive same).

Definition rep i := epsilon (inhabits (witness A)) (fun j => same i j).

Lemma rep_valid i : same i (rep i).
Proof.
unfold rep.
apply epsilon_spec.
by exists i; apply: R.
Qed.

Lemma same_rep i j : same i j = (rep i == rep j).
Proof.
apply/idP/eqP=> H.
- have E : (fun k => same i k : Prop) = (fun k => same j k : Prop).
    have P : same i = same j.
      apply: funext=> k.
      apply/idP/idP=> X.
      + apply: (T _ X).
        by rewrite S.
      + exact: T H X.
    by rewrite P.
  by rewrite /rep E.
- apply: (T (rep_valid i)).
  by rewrite H S rep_valid.
Qed.

Definition kraus k := gather (fun i => rep i == k).

Lemma kraus_unit i j :
  krausso kraus [> t2tv i; t2tv j <] = reduction [> t2tv i; t2tv j <].
Proof.
rewrite kraussoE reduce_unit (bigD1 (rep i)) //= /kraus.
rewrite outp_compr outp_compl adjfK !gatherE eqxx same_rep.
rewrite big1 ?addr0.
- move=> k H.
  rewrite outp_compr outp_compl adjfK gatherE eq_sym (negbTE H).
  exact: linear0l.
- by rewrite eq_sym; case: (_ == _); rewrite ?outp0.
Qed.

Lemma reduction_kraus : reduction = krausso kraus.
Proof.
apply/superopP=> X.
rewrite [X](onb_lfun2id t2tv) !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=.
by apply: eq_bigr=> j _; rewrite !linearZ /= kraus_unit.
Qed.

Lemma reduction_cp : reduction \is cpmap.
Proof.
rewrite reduction_kraus.
exact: is_cpmap.
Qed.

End Equivalence.
End Projection.
End Marginal.

(* A legal coordinate map for each root specifies the visible subsystem.
   Replacing all visible coordinates by a fixed basis value gives a key
   for the complementary subsystem. *)
Module Factors.
Record Part (t : qType) := Choose {
  vtype : qType;
  lens : Coordinates t vtype;
  lens_ok : coordinates_ok lens
}.

Definition Mask := Root -> forall t : qType, Part t.

Definition Labels := forall (i : nat) (t : qType), Basis t.

Definition unit_labels : Labels := fun _ t => witness (eval_qtype t).

Section Single.
Variables (t : qType) (D : Part t).

Definition seen x := read_basis (lens D) x.

Definition put x y := write_basis (lens D) x y.

Definition hidden x := put x (witness (eval_qtype (vtype D))).

Lemma seen_put x y : seen (put x y) = y.
Proof.
apply: (CoordinateChannels.read_write (lens D) (lens_ok D)).
Qed.

Lemma put_seen x : put x (seen x) = x.
Proof.
apply: (CoordinateChannels.write_read (lens D) (lens_ok D)).
Qed.

Lemma put_put x y z : put (put x y) z = put x z.
Proof.
apply: (CoordinateChannels.overwrite (lens D) (lens_ok D)).
Qed.

Lemma hidden_put x y : hidden (put x y) = hidden x.
Proof.
exact: put_put.
Qed.

Lemma recover x y : seen x = seen y -> hidden x = hidden y -> x = y.
Proof.
move=> E H.
have F := congr1 (fun z => put z (seen x)) H.
by rewrite /hidden !put_put put_seen E put_seen in F.
Qed.

Record access u (p : Coordinates t u) : Prop := {
  reads : forall x y, seen x = seen y -> read_basis p x = read_basis p y;
  writes : forall x y a, seen x = seen y ->
    seen (write_basis p x a) = seen (write_basis p y a);
  untouched : forall x a, hidden (write_basis p x a) = hidden x
}.

End Single.

Section Partition.
Variable keep : Mask.

Local Notation V := (fun L => eval_qtype (layout_type L)).

Definition full r := forall t x y, put (keep r t) x (seen (keep r t) y) = y.

Definition public r path := forall t u (p : Coordinates t u),
  at_path path t = Some (existT _ u p) -> access (keep r t) p.

Definition view v := forall r path, In (r, path) (regions v) -> public r path.

Fixpoint observed (L : Layout) : Layout :=
  match L with
  | [] => []
  | (r, t) :: l => (r, vtype (keep r t)) :: observed l
  end.

Local Notation cut := observed.

Fixpoint visible (L : Layout) : V L -> V (cut L).
Proof.
case: L=> [|[r t] L].
- exact id.
- exact (fun x => (seen (keep r t) x.1, visible L x.2)).
Defined.

Fixpoint paste (a : Labels) (L : Layout) : V (cut L) -> V L.
Proof.
case: L=> [|[r t] L].
- exact id.
- exact (fun x => (put (keep r t) (a (size L) t) x.1, paste a L x.2)).
Defined.

Fixpoint same (L : Layout) : V L -> V L -> bool :=
  match L as l return V l -> V l -> bool with
  | [] => fun _ _ => true
  | (r, t) :: l => fun x y =>
    (hidden (keep r t) x.1 == hidden (keep r t) y.1) && same l x.2 y.2
  end.

Lemma visible_paste a L : cancel (paste a L) (visible L).
Proof.
elim: L=> [|[r t] L IH] //.
case=> x y /=.
by rewrite seen_put IH.
Qed.

Lemma splice L (x y : V L) :
  visible L x = visible L y -> same L x y -> x = y.
Proof.
elim: L x y=> [|[r t] L IH] x y; first by [].
case: x=> u x; case: y=> v y /=.
move=> [E F] /andP [/eqP G H].
by rewrite (@recover t (keep r t) u v E G) (IH x y F H).
Qed.

Lemma same_paste a b L (i j x y : V (cut L)) :
  same L (paste a L i) (paste b L j) = same L (paste a L x) (paste b L y).
Proof.
elim: L i j x y=> [|[r t] L IH] // i j x y /=.
by rewrite !hidden_put (IH i.2 j.2 x.2 y.2).
Qed.

Lemma pasted a L x y : same L (paste a L x) (paste a L y).
Proof.
elim: L x y=> [|[r t] L IH] // x y /=.
by rewrite !hidden_put eqxx IH.
Qed.

Definition set_hidden a L x := paste a L (visible L x).

Lemma head_full a r t L (x : Basis t) (y : V L) : full r ->
  set_hidden a ((r, t) :: L) (x, y) = (x, set_hidden a L y).
Proof.
move=> U; by rewrite /set_hidden /= U.
Qed.

Lemma paste_agree a b L :
  (forall n t, (n < size L)%N -> a n t = b n t) -> paste a L =1 paste b L.
Proof.
elim: L=> [|[r t] L IH] // E x /=.
have P : paste a L = paste b L.
  apply: funext.
  apply: IH=> n u N.
  exact: E n u (ltn_trans N (ltnSn _)).
by rewrite (E _ _ (ltnSn _)) P.
Qed.

Definition update (a : Labels) n t (x : Basis t) : Labels :=
  fun j u => if j == n then
    match @eqP qType t u with
    | ReflectT e => eq_rect t Basis x u e
    | ReflectF _ => a j u
    end
  else a j u.

Lemma updateE a n t (x : Basis t) : update a n t x n t = x.
Proof.
rewrite /update eqxx; case: eqP=> [e|] //.
by have -> : e = Logic.eq_refl _ := proof_irrelevance _ _ _.
Qed.

Lemma labels L (x : V L) : exists a, paste a L (visible L x) = x.
Proof.
elim: L x=> [|[r t] L IH] x; first by exists unit_labels.
case: x=> v x.
have [a A] := IH x.
pose b := update a (size L) t v.
have B : paste b L = paste a L.
  apply: funext; apply: paste_agree=> n u N.
  by rewrite /b /update (ltn_eqF N).
exists b; rewrite /= B A.
by rewrite /b updateE put_seen.
Qed.

Record supported L t (p : Coordinates (layout_type L) t) : Prop := {
  read_visible : forall x y, visible L x = visible L y -> read_basis p x = read_basis p y;
  write_visible : forall x y a, visible L x = visible L y ->
    visible L (write_basis p x a) = visible L (write_basis p y a);
  same_write : forall x y a b, same L (write_basis p x a) (write_basis p y b) = same L x y
}.

Arguments supported {L t} _.

Lemma paired L t u (p : Coordinates (layout_type L) t) (q : Coordinates (layout_type L) u) :
  supported p -> supported q -> supported (pair_coords p q).
Proof.
move=> [R W S] [A B C].
constructor.
- by move=> x y H; rewrite /pair_coords /= (R x y H) (A x y H).
- move=> x y a H.
  rewrite /pair_coords /=.
  apply: B.
  exact: W.
- by move=> x y a b; rewrite /pair_coords /= C S.
Qed.

Definition supports L (q : option (Located (layout_type L))) :=
  if q is Some (existT _ p) then supported p else True.

Arguments supports {L} _.

Lemma head_supported r t L u (p : Coordinates t u) :
  access (keep r t) p ->
  @supported ((r, t) :: L) u (compose_coords (left_coords t (layout_type L)) p).
Proof.
move=> [R W S]; constructor.
- move=> [a x] [b y] /= [E _]; exact: R a b E.
- move=> [a x] [b y] c /= [E ->].
  by rewrite (W a b c E).
- by move=> [a x] [b y] c d /=; rewrite !S.
Qed.

Lemma tail_supported r t L u (p : Coordinates (layout_type L) u) :
  supported p ->
  @supported ((r, t) :: L) u (compose_coords (right_coords t (layout_type L)) p).
Proof.
move=> [R W S]; constructor.
- move=> [a x] [b y] /= [_ E]; exact: R x y E.
- move=> [a x] [b y] c /= [-> E]; by rewrite (W x y c E).
- by move=> [a x] [b y] c d /=; rewrite S.
Qed.

Lemma region_supported r path L : public r path ->
  supports (locate (VRegion (r, path)) L).
Proof.
move=> H; elim: L=> [|[s t] L IH] //.
rewrite /locate /at_root -/at_root.
case E: root_eqb.
- apply root_eqb_spec in E; subst s.
  case A: (at_path path t)=> [[u p]|] //=.
  apply: head_supported; exact: H A.
- move: IH; rewrite /locate.
  case: (at_root r L)=> [[u p]|] //=.
  case: (at_path path u)=> [[w q]|] //=.
  exact: tail_supported.
Qed.

Lemma locate_supported v L : view v -> supports (locate v L).
Proof.
elim: v=> [[r path]|a IH b JH] H.
- apply: region_supported; exact: H r path (or_introl erefl).
- have A : view a.
    move=> r path inside; apply: H; apply List.in_or_app; left; exact inside.
  have B : view b.
    move=> r path inside; apply: H; apply List.in_or_app; right; exact inside.
  move: (IH A) (JH B); rewrite /locate -/locate.
  case: (locate a L)=> [[t p]|] //=; case: (locate b L)=> [[u q]|] //=.
  case: coordinates_ok=> //=; exact: paired.
Qed.

Lemma same_refl L : reflexive (same L).
Proof.
elim: L=> [|[r t] L IH] // x /=.
by rewrite eqxx IH.
Qed.

Lemma same_sym L : symmetric (same L).
Proof.
elim: L=> [|[r t] L IH] // x y /=.
by rewrite eq_sym IH.
Qed.

Lemma same_trans L : transitive (same L).
Proof.
elim: L=> [|[r t] L IH] // x y z /=.
move=> /andP [/eqP E P] /andP [/eqP F Q].
apply/andP; split; first by rewrite E F eqxx.
exact: IH P Q.
Qed.

Lemma same_visible L (x y : V L) :
  (same L x y && (visible L x == visible L y)) = (x == y).
Proof.
apply/idP/idP.
- move=> /andP [H /eqP E]; apply/eqP; exact: splice E H.
- by move=> /eqP ->; rewrite same_refl eqxx.
Qed.

Definition reduction L : 'SO('Ht (layout_type L), 'Ht (layout_type (cut L))) :=
  @Marginal.reduction (V L) (V (cut L)) (visible L) (same L).

Lemma reduce_unit L (x y : V L) :
  reduction L [> t2tv x; t2tv y <] =
  if same L x y then [> t2tv (visible L x); t2tv (visible L y) <] else 0.
Proof.
exact: Marginal.reduce_unit.
Qed.

Lemma reduction_cp L : reduction L \is cpmap.
Proof.
exact: (@Marginal.reduction_cp _ _ _ _ (same_refl L) (same_sym L) (same_trans L)).
Qed.

Lemma reduction_trace L (X : Density L) : \Tr (reduction L X) = \Tr X.
Proof.
apply: Marginal.reduction_trace; exact: same_visible.
Qed.

End Partition.

(* Independent choices on the leaves of a pair define such a map.
   A visible subregister can be used without exposing its siblings. *)
Definition whole t : Part t :=
  @Choose t t (identity_coords t) (identity_coords_ok t).

Definition omit t : Part t.
Proof.
refine (@Choose t qreg.QUnit (@Build_Coordinates t qreg.QUnit (fun _ => tt) (fun x _ => x)) _).
apply/and3P; split; apply/forallP=> x.
- by apply/forallP=> [[]]; rewrite eqxx.
- exact: eqxx.
- by apply/forallP=> y; apply/forallP=> z; rewrite eqxx.
Defined.

Section Pair.
Variables (t u : qType) (A : Part t) (B : Part u).

Definition product : Part (qreg.QPair t u).
Proof.
refine (@Choose _ (qreg.QPair (vtype A) (vtype B))
  (@Build_Coordinates (qreg.QPair t u) (qreg.QPair (vtype A) (vtype B))
    (fun x => (seen A x.1, seen B x.2))
    (fun x y => (put A x.1 y.1, put B x.2 y.2))) _).
apply/and3P; split; apply/forallP=> [[x y]] /=.
- by apply/forallP=> [[i j]] /=; rewrite !seen_put eqxx.
- by rewrite !put_seen eqxx.
- by apply/forallP=> [[i j]]; apply/forallP=> [[k l]] /=; rewrite !put_put eqxx.
Defined.

Lemma replace_hidden w (D : Part w) x y :
  hidden D x = hidden D y -> forall i, put D x i = put D y i.
Proof.
move=> E i.
have H := congr1 (fun v => put D v i) E.
by rewrite /hidden !put_put in H.
Qed.

Lemma access_left w (p : Coordinates t w) : access A p ->
  access product (compose_coords (left_coords t u) p).
Proof.
move=> [R W S]; constructor.
- move=> [x y] [i j] /= [E _]; exact: R x i E.
- move=> [x y] [i j] k /= [E G].
  rewrite /seen /=.
  f_equal; [exact: W _ _ _ E |exact G].
- move=> [x y] k; rewrite /hidden /put /=.
  f_equal; apply: replace_hidden; exact: S.
Qed.

Lemma access_right w (p : Coordinates u w) : access B p ->
  access product (compose_coords (right_coords t u) p).
Proof.
move=> [R W S]; constructor.
- move=> [x y] [i j] /= [_ E]; exact: R y j E.
- move=> [x y] [i j] k /= [G E].
  rewrite /seen /=.
  f_equal; [exact G |exact: W _ _ _ E].
- move=> [x y] k; rewrite /hidden /put /=.
  f_equal; apply: replace_hidden; exact: S.
Qed.

End Pair.

Definition Choice := list bool -> bool.

Definition child (f : Choice) i : Choice := fun s => f (i :: s).

Fixpoint choose (t : qType) (f : Choice) : Part t :=
  match t as s return Part s with
  | qreg.QPair a b => product (choose a (child f false)) (choose b (child f true))
  | s => if f [] then whole s else omit s
  end.

Lemma complete : forall t f, (forall s, f s = true) ->
  forall x y, put (choose t f) x (seen (choose t f) y) = y.
Proof.
fix IH 1.
move=> t f H x y.
case: t x y=> [| |n|u|a b|a b|n u|n u] x y; try by rewrite /= H.
case: x=> i j; case: y=> k l.
change ((put (choose a (child f false)) i (seen (choose a (child f false)) k),
  put (choose b (child f true)) j (seen (choose b (child f true)) l)) = (k, l)).
f_equal.
- apply: IH=> s; exact: H.
- apply: IH=> s; exact: H.
Qed.

Lemma everything t (D : Part t) : (forall x y, put D x (seen D y) = y) ->
  access D (identity_coords t).
Proof.
move=> H; constructor.
- move=> x y E; by rewrite -(H x y) -E put_seen.
- by [].
- move=> x a; change (hidden D a = hidden D x).
  by rewrite -(H x a) hidden_put.
Qed.

Lemma choose_access path t f :
  (forall s, f (path ++ s) = true) ->
  forall u (p : Coordinates t u), at_path path t = Some (existT _ u p) ->
    access (choose t f) p.
Proof.
elim: path t f=> [|i path IH] t f H u p.
- rewrite /at_path; move=> E.
  inversion E; subst.
  apply: everything; exact: complete H.
case: t p=> [| |n|v|a b|a b|n v|n v] p //=.
case: i H=> H.
- case E: (at_path path b)=> [[v q]|] //= F.
  inversion F; subst.
  apply: access_right; apply: (IH _ _ _ _ _ E)=> s; exact: H.
- case E: (at_path path a)=> [[v q]|] //= F.
  inversion F; subst.
  apply: access_left; apply: (IH _ _ _ _ _ E)=> s; exact: H.
Qed.

Definition mask (f : Root -> Choice) : Mask := fun r t => choose t (f r).

Theorem selected (f : Root -> Choice) r path :
  (forall suffix, f r (path ++ suffix) = true) -> public (mask f) r path.
Proof.
move=> H t u p E; exact: (@choose_access path t (f r) H u p E).
Qed.

Theorem selected_root (f : Root -> Choice) r :
  (forall path, f r path = true) -> full (mask f) r.
Proof.
move=> H t x y; exact: (@complete t (f r) H x y).
Qed.

End Factors.

(* Each physical branch preserves every hidden matrix unit. *)
Module HiddenBlocks.
Import Factors CQExecution Operational Prefixes CQState CQProcedures Summable.Exports.

Section Visibility.
Variable keep : Mask.

Local Notation V := (fun L => eval_qtype (layout_type L)).

Definition shift a L := Marginal.gather _ _ (set_hidden keep a L) predT.

Lemma shift_write L t (p : Coordinates (layout_type L) t) a x y :
  @supported keep L t p -> coordinates_ok p ->
  write_basis p (set_hidden keep a L x) y = set_hidden keep a L (write_basis p x y).
Proof.
move=> [R W S] O.
rewrite /set_hidden.
apply: (@splice keep L).
- rewrite visible_paste.
  apply: W.
  exact: visible_paste.
- pose b := paste keep a L (visible keep L (write_basis p x y)).
  have T := S (paste keep a L (visible keep L x)) b y (read_basis p b).
  rewrite (CoordinateChannels.write_read p O) in T.
  rewrite T.
  exact: pasted.
Qed.

Lemma shift_lift L t (p : Coordinates (layout_type L) t) a K :
  @supported keep L t p -> coordinates_ok p ->
  lift_operator p K \o shift a L = shift a L \o lift_operator p K.
Proof.
move=> P O.
have W := CoordinateChannels.read_write p O.
apply/(intro_onb t2tv)=> i.
rewrite !comp_lfunE /shift Marginal.gatherE /= !LayoutProjection.lift_basis // linear_sum /=.
apply: eq_bigr=> j _.
rewrite linearZ /= Marginal.gatherE /= shift_write //.
have R : read_basis p (set_hidden keep a L i) = read_basis p i.
  apply: (@read_visible keep L t p P).
  exact: visible_paste.
by rewrite R.
Qed.

Definition sandwich (U V : chsType) (F G : 'Hom(U, V)) (X : 'End(U)) : 'End(V) :=
  F \o X \o G^A.

Arguments sandwich {U V} _ _ _.

Lemma sandwich_linear (U V : chsType) (F G : 'Hom(U, V)) : linear (sandwich F G).
Proof.
move=> z X Y.
by rewrite /sandwich comp_lfunDr comp_lfunDl -comp_lfunZr -comp_lfunZl.
Qed.

Variables a b : Labels.

Definition twist L := sandwich (shift a L) (shift b L).

Lemma operator L t (p : Coordinates (layout_type L) t) K X :
  @supported keep L t p -> coordinates_ok p ->
  formso (lift_operator p K) (twist L X) = twist L (formso (lift_operator p K) X).
Proof.
move=> P O.
have A := @shift_lift L t p a K P O.
have B := congr1 ((fun F : 'End('Ht (layout_type L)) => F^A)) (@shift_lift L t p b K P O).
rewrite !adjf_comp in B.
rewrite /twist /sandwich !formsoE.
by rewrite !comp_lfunA A -!comp_lfunA B.
Qed.

Lemma shift_cons u r t L : full keep r ->
  shift u ((r, t) :: L) = tentf (\1 : 'End('Ht t)) (shift u L).
Proof.
move=> H.
apply/(intro_onb t2tv)=> [[x y]].
rewrite /shift Marginal.gatherE /= -[in RHS]tentv_t2tv -program_tensor.
rewrite (@tenf_apply _ _ _ _ (product_space (eval_qtype t) (V L))
  (product_space (eval_qtype t) (V L))) Marginal.gatherE /=.
rewrite (@head_full keep u r t L x y H).
by rewrite id_lfunE -tentv_t2tv.
Qed.

Lemma twist_linear L : linear (twist L).
Proof.
exact: sandwich_linear.
Qed.

Lemma tensor_action r t L (A : 'End('Ht t)) (B : Density L) : full keep r ->
  twist ((r, t) :: L) (tentf A B) = tentf A (twist L B).
Proof.
move=> H.
rewrite /twist /sandwich !shift_cons // tentf_adj adjf1 !tentf_comp.
by rewrite comp_lfun1l comp_lfun1r.
Qed.

Lemma twist_alloc r t L (X : Density L) : full keep r ->
  twist ((r, t) :: L) (@allocate L r t X) = @allocate L r t (twist L X).
Proof.
move=> H.
by rewrite /allocate /addzero !program_tensor tensor_action.
Qed.

Lemma twist_release r t L (X : Density ((r, t) :: L)) : full keep r ->
  twist L (@release L r t X) = @release L r t (twist ((r, t) :: L) X).
Proof.
move=> H.
apply: (@tensor_operator_ext ('Ht t) ('Ht (layout_type L))
  (product_space (eval_qtype t) (V L)) _
  (fun Y => twist L (@release L r t Y))
  (fun Y => @release L r t (twist ((r, t) :: L) Y)))=> [c x y|c x y|A B].
- by rewrite /release /discard linearP (twist_linear L).
- by rewrite (twist_linear _) /release /discard linearP.
- rewrite program_tensor tensor_action // -!program_tensor /release /discard !ptracef1_tens.
  by rewrite (linearlfE (twist_linear L)) linearZ.
Qed.

Definition act h :=
  let: existT L X := (h : QStore) in existT Density L (twist L X).

Lemma act_layout h : projT1 (act h) = projT1 h.
Proof.
by case: h.
Qed.

Lemma act_scale z h : act (scale_store z h) = scale_store z (act h).
Proof.
case: h=> L X.
by rewrite /act /scale_store (linearlfE (twist_linear L)) linearZ.
Qed.

Lemma act_alloc r t h : full keep r ->
  alloc r t (act h) = option_map act (alloc r t h).
Proof.
case: h=> L X V.
rewrite /alloc /act.
case: has=> //=.
by rewrite twist_alloc.
Qed.

Definition grows parent (L : Layout) := exists extra,
  L = List.app extra parent /\ forall e, List.In e extra -> full keep (fst e).

Lemma act_release parent h : grows parent (projT1 h) ->
  release_to parent (act h) = option_map act (release_to parent h).
Proof.
case: h=> L X [extra [E H]].
cbn in E.
subst L.
rewrite /release_to /act.
elim: extra X H=> [|[r t] rest IH] X H.
- have I : layout_eqb parent parent.
    elim: parent {X H}=> [|[r t] rest IH] //=.
    by rewrite /root_eqb; case: root_eq_dec=> // _; rewrite eqxx IH.
  cbn [List.app].
  move: X I.
  case: parent=> [|[r t] tail] X I; rewrite /close_prefix; by rewrite I.
- have R : full keep r := H (r, t) (or_introl erefl).
  cbn [List.app close_prefix].
  case: layout_eqb=> //=.
  rewrite -twist_release //.
  apply: IH.
  move=> e E.
  exact: H (or_intror E).
Qed.

Lemma act_coords t v h
    (F : forall w, Coordinates w t -> 'End('Ht w) -> 'End('Ht w)) :
  Factors.view keep v ->
  (forall L (p : Coordinates (layout_type L) t) X,
    @supported keep L t p -> coordinates_ok p ->
    F _ p (twist L X) = twist L (F _ p X)) ->
  @with_coords t v (act h) F = option_map act (@with_coords t v h F).
Proof.
move=> U Comm.
case: h=> L X.
rewrite /with_coords /act.
case: separatedb=> //.
have P := @locate_supported keep v L U.
have O := locate_ok v L.
move: P O.
case: (locate v L)=> [[u p]|] //= P O.
case: eqP=> [e|N] //=.
subst u.
by rewrite Comm.
Qed.

Lemma act_gate t v U h : Factors.view keep v ->
  @on_gate t v U (act h) = option_map act (@on_gate t v U h).
Proof.
move=> H.
apply: act_coords H _=> L p X.
exact: operator.
Qed.

Lemma act_measure t out v M i h : Factors.view keep v ->
  @on_measure t out v M i (act h) = option_map act (@on_measure t out v M i h).
Proof.
move=> H.
apply: act_coords H _=> L p X.
exact: operator.
Qed.

Lemma act_initialize t v psi h : Factors.view keep v ->
  @on_init t v psi (act h) = option_map act (@on_init t v psi h).
Proof.
move=> H.
apply: act_coords H _=> L p X U O.
rewrite (linearlfE (twist_linear L)) linear_sum /=.
by apply: eq_bigr=> i _; rewrite operator.
Qed.

Definition change_state s := with_heap s (act (heap s)).

Lemma write o dst x s t : write_value o dst x s = Some t ->
  write_value o dst x (change_state s) = Some (change_state t).
Proof.
move=> H.
have [_ E] := QuantumCoverage.write_frame _ _ _ _ _ H.
by rewrite /change_state write_heap H E.
Qed.

Lemma entry p args views s u : enter_proc p args views s = Some u ->
  enter_proc p args views (change_state s) = Some (change_state u).
Proof.
rewrite /change_state /enter_proc /view_type /with_heap /= act_layout.
case: andb=> //; case: bind_classical=> //= l; case: bind_qargs=> //= q.
by move=> [ <-].
Qed.

Variable lower : nat.
Hypothesis locals_visible : forall n, le lower n -> full keep (LocalRoot n).

Lemma after o r c s t : Derives o r c s t ->
  le lower (fresh_id s) -> le lower (fresh_id t).
Proof.
move=> D F.
eapply PeanoNat.Nat.le_trans; [exact F|].
exact: (EnvPreservation.counter _ _ _ _ (EnvPreservation.command r o c [::] s t
  (derives_sound _ _ _ _ _ D))).
Qed.

Lemma after_scope s t u :
  scope_exit s t = Some u -> le lower (fresh_id t) -> le lower (fresh_id u).
Proof.
rewrite /scope_exit.
by case: release_to=> //= h [ <-].
Qed.

Lemma grew r o c s t : le lower (fresh_id s) -> Derives o r c s t ->
  grows (projT1 (heap s)) (projT1 (heap t)).
Proof.
move=> F D.
have E := derives_sound _ _ _ _ _ D.
have M := EnvPreservation.command r o c [::] s t E.
have [extra [H R]] := EnvPreservation.allocated _ _ _ _ M.
exists extra.
split=> //.
move=> e I.
have [n [-> [A _]]] := R e I.
exact: locals_visible (PeanoNat.Nat.le_trans _ _ _ F A).
Qed.

Lemma close_scope r o c s u t : le lower (fresh_id s) ->
  Derives o r c s u -> scope_exit s u = Some t ->
  scope_exit (change_state s) (change_state u) = Some (change_state t).
Proof.
move=> F D.
rewrite /scope_exit /change_state /with_heap /= act_layout.
rewrite (@act_release _ _ (grew F D)).
by case: release_to=> //= h [ <-].
Qed.

Lemma entered_layout p args views s u :
  enter_proc p args views s = Some u -> projT1 (heap u) = projT1 (heap s).
Proof.
rewrite /enter_proc.
case: andb=> //; case: bind_classical=> //= l; case: bind_qargs=> //= q.
by move=> [ <-].
Qed.

Lemma finish p args views s u r d t : le lower (fresh_id s) ->
  enter_proc p args views s = Some u ->
  Derives (owner_name p) r (proc_body p) u d -> return_to s d = Some t ->
  return_to (change_state s) (change_state d) = Some (change_state t).
Proof.
move=> F E D.
rewrite /return_to /change_state /with_heap /= act_layout.
rewrite -(EnvPreservation.entry _ _ _ _ _ E) in F.
have G := grew F D.
rewrite (entered_layout p args views s E) in G.
rewrite (@act_release _ _ G).
by case: release_to=> //= h [ <-].
Qed.

Lemma decl d e o s t : declare_value d e o s = Some t ->
  declare_value d e o (change_state s) = Some (change_state t).
Proof.
move=> H.
rewrite /change_state declare_heap H.
unfold declare_value in H.
destruct (slot _ _) in H; try discriminate.
destruct e; QuantumCoverage.open_bindings H; now injection H as <-.
Qed.

Lemma sample_move T o dst e i s t : sample_index T o dst e i s = Some t ->
  sample_index T o dst e i (change_state s) = Some (change_state t).
Proof.
rewrite /sample_index /change_state typed_heap /=.
case: typed_value=> //= d.
case: sample_outcome=> //= x E.
rewrite -act_scale.
exact: write E.
Qed.

Lemma alloc_move d s t : le lower (fresh_id s) -> fresh_quantum d s = Some t ->
  fresh_quantum d (change_state s) = Some (change_state t).
Proof.
move=> F.
rewrite /fresh_quantum /change_state /with_heap /= (act_alloc _ _ (locals_visible F)).
case: references=> //=; by case: alloc=> //= h [ <-].
Qed.

Lemma view_act v s : view_type v (heap (change_state s)) = view_type v (heap s).
Proof.
by rewrite /view_type /change_state /= act_layout.
Qed.

Definition accessible r s :=
  forall v, single_view s r = Some v -> Factors.view keep v.

Lemma gate_move o r e s t : accessible r s -> apply_view o r e s = Some t ->
  apply_view o r e (change_state s) = Some (change_state t).
Proof.
move=> A.
rewrite /apply_view.
change (single_view (change_state s) r) with (single_view s r).
case E: single_view=> [v|] //=.
have H := A v E.
rewrite view_act.
case: view_type=> [u|] //=.
rewrite /change_state typed_heap.
case: typed_value=> [U|] //=.
rewrite act_gate //.
by case: on_gate=> [h|] //= [ <-].
Qed.

Lemma init_move o r e s t : accessible r s -> init_view o r e s = Some t ->
  init_view o r e (change_state s) = Some (change_state t).
Proof.
move=> A.
rewrite /init_view.
change (single_view (change_state s) r) with (single_view s r).
case E: single_view=> [v|] //=.
have H := A v E.
rewrite view_act.
case: view_type=> [u|] //=.
rewrite /change_state typed_heap.
case: typed_value=> [psi|] //=.
rewrite act_initialize //.
by case: on_init=> [h|] //= [ <-].
Qed.

Lemma measure_move o out dst e r i s t :
  accessible r s -> measure_index o out dst e r i s = Some t ->
  measure_index o out dst e r i (change_state s) = Some (change_state t).
Proof.
move=> A.
rewrite /measure_index.
change (single_view (change_state s) r) with (single_view s r).
case E: single_view=> [v|] //=.
have H := A v E.
rewrite view_act.
case: view_type=> [u|] //=.
rewrite /change_state typed_heap.
case: typed_value=> [M|] //=.
case: List.nth_error=> [j|] //=.
rewrite act_measure //.
case: on_measure=> [h|] //= G.
exact: write G.
Qed.

(* Only successful accesses in the actual prefixes matter. *)
Definition isolated root args views s :=
  forall z z' k r path, Prefix root args views s z -> Step z z' ->
    k <> ABorrow -> QuantumCoverage.observed z k (r, path) -> public keep r path.

Section Paths.
Variables (root : Proc) (args : list Value) (views : list View) (s0 : State).
Hypothesis safe : isolated root args views s0.

Local Notation here := (Prefix root args views s0).

Lemma advance x y : here x -> Step x y -> here y.
Proof.
move=> X S.
eapply Prefixes.append; [exact X|now apply once].
Qed.

Lemma step_access p c k s t r i q :
  here (At p (Run c :: k) s) -> primitive c = true ->
  eval_route r (owner_name p) c s = Some t ->
  QuantumCoverage.action c i [q] -> i <> ABorrow -> accessible q s.
Proof.
move=> X A E B K v W g path N.
eapply safe with (k := i); [exact X|eapply Basic; [exact A|exact E]|exact K|].
exists [q], [v].
split; [exact B|].
split.
- unfold single_view in W.
  destruct (checked_registers _ _) as [[|u [|v' rest]]|]; try discriminate.
  now injection W as <-.
- apply List.in_flat_map.
  exists v.
  split; [left; reflexivity|exact N].
Qed.

Lemma path o r c s t (D : Derives o r c s t) :
  forall p k, o = owner_name p -> le lower (fresh_id s) -> here (At p (Run c :: k) s) ->
  Derives o r c (change_state s) (change_state t).
Proof.
induction D; intros u k O F Start; subst o.
- constructor.
- constructor.
  exact: decl H.
- eapply StepAssign; [rewrite /change_state value_heap; exact H|exact: write H0].
- constructor.
  exact: sample_move H.
- constructor.
  exact: alloc_move F H.
- constructor.
  eapply init_move; [|exact H].
  eapply step_access with (r := Atomic);
    [exact Start|reflexivity|exact H|constructor|discriminate].
- constructor.
  eapply gate_move; [|exact H].
  eapply step_access with (r := Atomic);
    [exact Start|reflexivity|exact H|constructor|discriminate].
- constructor.
  eapply measure_move; [|exact H].
  eapply step_access with (r := OutcomeIndex i);
    [exact Start|reflexivity|exact H|constructor|discriminate].
- have A := advance Start (Sequence _ _ _ _ _).
  eapply StepSequence.
  + eapply IHD1; [reflexivity|exact F|exact A].
  + eapply IHD2; [reflexivity|exact: after D1 F|].
    eapply Prefixes.append; [exact A|eapply command_steps; [exact D1|reflexivity]].
- eapply StepBlock.
  + eapply IHD; [reflexivity|exact F|eapply advance; [exact Start|constructor]].
  + exact: close_scope F D H.
- eapply StepIfTrue.
  + by rewrite /change_state typed_heap H.
  + eapply IHD; [reflexivity|exact F|exact (advance Start (Test _ _ _ _ _ _ true H))].
  + exact: close_scope F D H0.
- eapply StepIfFalse.
  + by rewrite /change_state typed_heap H.
  + eapply IHD; [reflexivity|exact F|exact (advance Start (Test _ _ _ _ _ _ false H))].
  + exact: close_scope F D H0.
- constructor.
  by rewrite /change_state typed_heap H.
- have A := advance Start (More _ _ _ _ _ H).
  eapply StepWhileMore.
  + by rewrite /change_state typed_heap H.
  + eapply IHD1; [reflexivity|exact F|exact A].
  + exact: close_scope F D1 H0.
  + eapply IHD2; [reflexivity|exact: after_scope H0 (after D1 F)|].
    eapply advance.
    * eapply Prefixes.append; [exact A|eapply command_steps; [exact D1|reflexivity]].
    * now apply Leave.
- eapply StepCall with (args := args0) (views := views0) (x := x).
  + by rewrite /change_state values_heap H.
  + exact H0.
  + exact: entry H1.
  + eapply IHD; [reflexivity|by rewrite (EnvPreservation.entry _ _ _ _ _ H1)|].
    eapply advance; [exact Start|eapply Call; eassumption].
  + by rewrite /change_state typed_heap H2.
  + exact: finish F H1 D H3.
  + exact: write H4.
Qed.

Theorem run r t v : le lower (fresh_id s0) ->
  run_proc r root args views s0 = Some (t, v) ->
  run_proc r root args views (change_state s0) = Some (change_state t, v).
Proof.
move=> F0 E.
apply procedure_sound.
apply procedure_complete in E.
destruct E as [start done x ret H D R F].
eapply ProcedureDone.
- exact: entry H.
- eapply path; [exact D|reflexivity|by rewrite (EnvPreservation.entry _ _ _ _ _ H)|].
  eapply once.
  now apply Enter.
- by rewrite /change_state typed_heap R.
- exact: finish F0 H D F.
Qed.

End Paths.
End Visibility.

Section Blocks.
Variable keep : Mask.

Local Notation V := (fun L => eval_qtype (layout_type L)).
Local Notation cut := (observed keep).
Local Notation H := (fun L => 'Ht (layout_type L)).

Definition embed a L := Marginal.gather _ _ (paste keep a L) predT.

Definition flatten L := Marginal.gather _ _ (visible keep L) predT.

Definition block a b L := sandwich (embed a L) (embed b L).

Lemma shift_embed a c L :
  shift keep a L \o embed c L = embed a L.
Proof.
apply/(intro_onb t2tv)=> i.
by rewrite comp_lfunE /shift /embed !Marginal.gatherE /= /set_hidden visible_paste.
Qed.

Lemma shiftE a L : shift keep a L = embed a L \o flatten L.
Proof.
apply/(intro_onb t2tv)=> i.
by rewrite comp_lfunE /shift /embed /flatten !Marginal.gatherE /=.
Qed.

Lemma sandwiches (U W Z : chsType) (F G : 'Hom(W, Z)) (P Q : 'Hom(U, W)) X :
  sandwich F G (sandwich P Q X) = sandwich (F \o P) (G \o Q) X.
Proof.
by rewrite /sandwich adjf_comp !comp_lfunA.
Qed.

Definition visible_operation L M (E : 'SO(H L, H M)) :=
  formso (flatten M) :o E :o formso (embed unit_labels L).

Arguments visible_operation L M E : clear implicits.

Definition preserves_blocks L M (E : 'SO(H L, H M)) :=
  forall a b X,
    E (block a b L X) = block a b M (visible_operation L M E X).

Arguments preserves_blocks L M E : clear implicits.

Lemma visible_cp L M (E : 'SO(H L, H M)) : E \is cpmap ->
  visible_operation L M E \is cpmap.
Proof.
move=> P.
pose e := CPMap_Build P.
pose F := (CPMap.clone _ _ (formso (flatten M) :o e :o formso (embed unit_labels L)) _).
exact (@is_cpmap _ _ F).
Qed.

Lemma factors L M (E : 'SO(H L, H M)) :
  (forall a b X, E (twist keep a b L X) = twist keep a b M (E X)) ->
  preserves_blocks L M E.
Proof.
move=> N a b X.
have T := N a b (formso (embed unit_labels L) X).
rewrite formsoE in T.
change (E (sandwich (shift keep a L) (shift keep b L)
  (sandwich (embed unit_labels L) (embed unit_labels L) X)) =
  sandwich (shift keep a M) (shift keep b M)
    (E (sandwich (embed unit_labels L) (embed unit_labels L) X))) in T.
rewrite sandwiches !shift_embed !shiftE -sandwiches in T.
rewrite /visible_operation !comp_soE !formsoE.
exact T.
Qed.

Lemma block_unit a b L (i j : V (cut L)) :
  block a b L [> t2tv i; t2tv j <] =
  [> t2tv (paste keep a L i); t2tv (paste keep b L j) <].
Proof.
by rewrite /block /sandwich outp_compr outp_compl adjfK /embed !Marginal.gatherE /=.
Qed.

(* Labels represent the hidden row and column indices.  Their components on
   visible factors are immaterial. *)
Definition identical a b L :=
  let i := witness (V (cut L)) in
  same keep L (paste keep a L i) (paste keep b L i).

Lemma same_basis a b L (i j : V (cut L)) :
  (paste keep a L i == paste keep b L j) = (identical a b L && (i == j)).
Proof.
rewrite /identical -(same_paste keep a b L i j).
apply/eqP/andP.
- move=> E.
  split.
  + rewrite E.
    exact: pasted.
  + by apply/eqP; rewrite -(visible_paste keep a L i) E visible_paste.
- move=> [S /eqP E].
  apply: (@splice keep L)=> //.
  by rewrite !visible_paste.
Qed.

Lemma select_embed a b L :
  (embed a L)^A \o embed b L =
    if identical a b L then \1 else 0.
Proof.
apply/(intro_onb t2tv)=> i.
apply/(intro_onbl t2tv)=> j.
rewrite comp_lfunE adj_dotEr /embed !Marginal.gatherE /= t2tv_dot same_basis.
by case: identical=> /=; rewrite lfunE ?dotp0 ?t2tv_dot.
Qed.

Definition slice a b L := sandwich (embed a L)^A (embed b L)^A.

Lemma slice_block a b c d L X :
  slice a b L (block c d L X) =
    if identical a c L && identical b d L then X else 0.
Proof.
rewrite /slice /block sandwiches !select_embed.
by case: identical; case: identical;
  rewrite /sandwich ?adjf1 ?adjf0 ?comp_lfun1l ?comp_lfun1r ?comp_lfun0l ?comp_lfun0r.
Qed.

Lemma by_block (W : lmodType hermitian.C) L (F G : 'End(H L) -> W) :
  linear F -> linear G ->
  (forall c d X, F (block c d L X) = G (block c d L X)) ->
  forall X, F X = G X.
Proof.
move=> f g E X.
rewrite [X](onb_lfun2id t2tv) (linearlfE f) (linearlfE g) !linear_sum.
apply: eq_bigr=> j _.
rewrite !linear_sum.
apply: eq_bigr=> i _.
rewrite !linearZ /=.
have [c A] := labels keep L i.
have [d B] := labels keep L j.
have U := block_unit c d L (visible keep L i) (visible keep L j).
by rewrite A B in U; rewrite -U E.
Qed.

Lemma reduce_block a b L X :
  reduction keep L (block a b L X) = if identical a b L then X else 0.
Proof.
rewrite /identical.
pose i := witness (V (cut L)).
rewrite [X](onb_lfun2id t2tv) /block (linearlfE (sandwich_linear _ _)) !linear_sum.
case E: same.
- apply: eq_bigr=> x _.
  rewrite !linear_sum.
  apply: eq_bigr=> y _.
  rewrite !linearZ /=.
  rewrite -/(block a b L _) block_unit reduce_unit !visible_paste.
  by rewrite (same_paste keep a b L y x i i) E.
- apply: big1=> x _.
  rewrite !linear_sum.
  apply: big1=> y _.
  rewrite !linearZ /=.
  rewrite -/(block a b L _) block_unit reduce_unit.
  by rewrite (same_paste keep a b L y x i i) E scaler0.
Qed.

Lemma reduce_operation L (E : 'SO(H L)) : preserves_blocks L L E ->
  forall X, reduction keep L (E X) =
    visible_operation L L E (reduction keep L X).
Proof.
move=> P.
apply: (@by_block _ L (fun X => reduction keep L (E X))
  (fun X => visible_operation L L E (reduction keep L X)))=> [z x y|z x y|a b X].
- by rewrite !linearP.
- by rewrite !linearP.
- rewrite P !reduce_block.
  by case: identical; rewrite ?linear0.
Qed.

Lemma sum_blocks L N (f : Route -> 'SO(H L, H N)) :
  summable f ->
  (forall r a b X, f r (twist keep a b L X) = twist keep a b N (f r X)) ->
  preserves_blocks L N (sum f).
Proof.
move=> S P.
apply: factors=> a b X.
have D : linear (fun E : 'SO(H L, H N) => twist keep a b N (E X)).
  by move=> c E F; rewrite !soE (twist_linear _ _ _ _).
rewrite (cqstate.cvg_linearP_sum D (norm_bounded_cvg S)) (Kernels.sum_apply _ S).
apply: cqstate.eq_sum=> r.
exact: P.
Qed.

Lemma density_ext (U V : chsType) (F G : 'End(U) -> 'End(V)) :
  linear F -> linear G ->
  (forall X, X \is denlf -> F X = G X) -> forall X, F X = G X.
Proof.
move=> f g.
rewrite denlf_psdlf_eq_nnegz.
- by move=> z _ X H; rewrite (linearlfE f) (linearlfE g) !linearZ /= H.
- move=> P X.
  have [A [B [C [D [/P a [/P b [/P c [/P d ->]]]]]]]] := lf_psd_decomp X.
  by rewrite (linearlfE f) (linearlfE g) !linearD !linearN !linearZ /= a b c d.
Qed.

Section Program.
Variables (p : Proc) (args : list Value) (views : list View) (input : Metadata).
Hypothesis locals_visible : forall n, le (meta_fresh input) n -> full keep (LocalRoot n).
Hypothesis admissible : forall rho : Density (meta_layout input),
  rho \is denlf -> isolated keep p args views (build_state input rho).

Lemma naturality r output (E : 'CP(Space input, Space output)) v :
  procedure_instrument p args views input r = Some (existT _ output E, v) ->
  forall a b X, E (twist keep a b (meta_layout input) X) =
    twist keep a b (meta_layout output) (E X).
Proof.
move=> R a b.
apply: (@density_ext _ _ (fun X => E (twist keep a b (meta_layout input) X))
  (fun X => twist keep a b (meta_layout output) (E X)))=> [z x y|z x y|X P].
- by rewrite (twist_linear _ _ _ _) linearP.
- by rewrite linearP (twist_linear _ _ _ _).
have S := procedure_action r p args views input X.
rewrite R /apply_return /CQState.apply_channel /= in S.
have G := @run keep a b (meta_fresh input) locals_visible p args views
  (build_state input X) (@admissible X P) r (build_state output (E X)) v (le_n _) (esym S).
have T := procedure_action r p args views input (twist keep a b (meta_layout input) X).
rewrite R /apply_return /CQState.apply_channel /= in T.
have Z := congr1 (fun w => if w is Some (s, _) then state_at output s
  else 0) (etrans T G).
by rewrite /= !state_at_build in Z.
Qed.

(* The CP map on the visible factor is independent of both hidden indices.
   This is the matrix-unit form of the identity tensor factorization. *)
Theorem path_factorization r output (E : 'CP(Space input, Space output)) v :
  procedure_instrument p args views input r = Some (existT _ output E, v) ->
  exists T : 'CP(H (cut (meta_layout input)), H (cut (meta_layout output))),
    forall a b X, E (block a b (meta_layout input) X) =
      block a b (meta_layout output) (T X).
Proof.
move=> R.
have P := @visible_cp (meta_layout input) (meta_layout output) E is_cpmap.
exists (CPMap_Build P).
apply: factors.
exact: naturality R.
Qed.

Definition component output v r : 'SO(Space input, Space output) :=
  if procedure_instrument p args views input r is Some b then result_at output v b else 0.

Lemma component_natural output v r a b X :
  component output v r (twist keep a b (meta_layout input) X) =
  twist keep a b (meta_layout output) (component output v r X).
Proof.
rewrite /component.
case R: procedure_instrument=> [[[target E] w]|].
- rewrite /result_at /channel_at /=.
  case: ClassicalEpsilon.excluded_middle_informative=> [V | D] /=; last first.
    by rewrite !soE (linearlfE (twist_linear _ _ _ _)) linear0.
  case: ClassicalEpsilon.excluded_middle_informative=> [e | D].
  + subst output.
    exact (@naturality r target E w R a b X).
  + by rewrite !soE (linearlfE (twist_linear _ _ _ _)) linear0.
- by rewrite !soE (linearlfE (twist_linear _ _ _ _)) linear0.
Qed.

Theorem kernel_factorization output v :
  preserves_blocks (meta_layout input) (meta_layout output)
    (denote_proc p args views input output v).
Proof.
apply: (@sum_blocks _ _ (component output v)).
- exact: procedure_summable.
- exact: component_natural.
Qed.

Lemma kernel_other output v :
  meta_layout output <> meta_layout input ->
  denote_proc p args views input output v = 0.
Proof.
move=> D.
rewrite /denote_proc.
transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output)))).
- apply: cqstate.eq_sum=> r.
  case R: procedure_instrument=> [[[m E] w]|] //=.
  rewrite /result_at /channel_at /=.
  case: ClassicalEpsilon.excluded_middle_informative=> [V|N] //=.
  case: ClassicalEpsilon.excluded_middle_informative=> [e|N] //=.
  subst output.
  exfalso.
  apply: D.
  exact: instrument_layout R.
- exact: summable_sum_cst0.
Qed.

Lemma equal_cut L M (E : 'SO(H L, H M)) X Y :
  M = L -> preserves_blocks L M E ->
  reduction keep L X = reduction keep L Y ->
  reduction keep M (E X) = reduction keep M (E Y).
Proof.
move=> eq; subst M.
move=> P D.
by rewrite !(reduce_operation P) D.
Qed.

Theorem kernel_reduced output v X Y :
  reduction keep (meta_layout input) X = reduction keep (meta_layout input) Y ->
  reduction keep (meta_layout output) (denote_proc p args views input output v X) =
  reduction keep (meta_layout output) (denote_proc p args views input output v Y).
Proof.
move=> A.
case: (ClassicalEpsilon.excluded_middle_informative (meta_layout output = meta_layout input)).
- move=> e.
  exact: equal_cut e (kernel_factorization output v) A.
- by move=> D; rewrite (kernel_other output v D) !soE.
Qed.

Theorem event_probability X Y event :
  reduction keep (meta_layout input) X = reduction keep (meta_layout input) Y ->
  procedure_probability p args views (build_state input X) event =
  procedure_probability p args views (build_state input Y) event.
Proof.
move=> D.
rewrite /procedure_probability /route_sum.
apply: cqstate.eq_sum=> r.
rewrite -!procedure_action.
case R: procedure_instrument=> [[[m E] w]|] //=.
rewrite /apply_return /CQState.apply_channel /=.
case: (event w)=> //=.
have P : preserves_blocks (meta_layout input) (meta_layout m) E.
  apply: factors.
  exact: naturality R.
have B := equal_cut X Y (instrument_layout R) P D.
have := congr1 (fun F => \Tr F) B.
by rewrite !reduction_trace.
Qed.

Lemma total_branch r a b X :
  let E := if procedure_instrument p args views input r is Some c
    then event_branch (fun _ => true) c else 0 in
  E (twist keep a b (meta_layout input) X) =
  twist keep a b (meta_layout input) (E X).
Proof.
case R: procedure_instrument=> [[[m E] w]|] /=; last first.
  by rewrite !soE (linearlfE (twist_linear _ _ _ _)) linear0.
rewrite /event_branch /forget_channel /=.
case: ClassicalEpsilon.excluded_middle_informative=> [e|D]; last first.
  by exfalso; apply: D; exact: instrument_layout R.
case: m E e R=> g l env L n E /= e R.
subst L.
exact (@naturality r _ E w R a b X).
Qed.

Local Notation M := (meta_layout input).

Definition total := event_kernel p args views input (fun _ => true).

Lemma total_factorization : preserves_blocks M M total.
Proof.
apply: sum_blocks.
- exact: event_summable.
- exact: total_branch.
Qed.

(* The hidden marginal at index (a, b) is the trace of the corresponding
   visible block.  This theorem discards all classical results. *)
Theorem spectator :
  (forall X, \Tr (visible_operation M M total X) = \Tr X) ->
  forall X a b, \Tr (slice a b M (total X)) = \Tr (slice a b M X).
Proof.
move=> T X a b.
apply: (@by_block _ M (fun Y => \Tr (slice a b M (total Y)))
  (fun Y => \Tr (slice a b M Y)))=> [z x y|z x y|c d Z].
- by rewrite /slice linearP (sandwich_linear _ _) linearP.
- by rewrite /slice (sandwich_linear _ _) linearP.
- rewrite total_factorization !slice_block.
  by case: andb; rewrite ?T.
Qed.

End Program.
End Blocks.
End HiddenBlocks.
