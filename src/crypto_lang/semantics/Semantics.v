(**md
# Programs, private storage and observations

PrivateIndex separates classical assignments from interpretations.
Programs exposes well-formed commands, procedures and actual module members.
PrivateServices fixes a completion and interprets requests to its entries.
Adaptive proves equality of visible CQ states and stopping probabilities
for strategies that can use the whole public history and a quantum workspace.
The examples exercise recursion, failed returns and private memory.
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
From quantum.example.relational Require Import cqstate coupling.
From Stdlib Require Import List String Bool Arith
  Lia.
From quantum.crypto_lang Require Export syntax typing permission.
From quantum.crypto_lang Require Import module_types.
From quantum.crypto_lang.semantics Require Export Kernels Execution Denotations Locality.

Import GRing.Theory Num.Theory Order.POrderTheory HermitianTopology ExtNumTopology.
Import ListNotations.

Unset Universe Polymorphism.
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module FiniteStore.
Definition Cell := ((Name * Name) * Value)%type.

Fixpoint list_store (cells : list Cell) : GlobalsStore :=
  fun m x => match cells with
  | [] => None
  | ((owner, name), v) :: rest =>
    if andb (String.eqb m owner) (String.eqb x name)
    then Some v else list_store rest m x
  end.

Definition finite_globals (g : GlobalsStore) : Prop :=
  exists keys : list (Name * Name),
    forall m x v, g m x = Some v -> In (m, x) keys.

Definition finite_state (s : State) := finite_globals (globals s).

Lemma list_store_finite cells : finite_globals (list_store cells).
Proof.
exists (map fst cells).
induction cells as [|[[owner name] value] rest IH];
  intros m x v E; cbn [list_store] in E; first discriminate.
destruct (andb (String.eqb m owner) (String.eqb x name)) eqn:B.
- apply andb_true_iff in B as [M X].
  apply String.eqb_eq in M; apply String.eqb_eq in X; subst m x.
  now left.
- right; exact (IH m x v E).
Qed.

Lemma finite_update g m x v : finite_globals g ->
  finite_globals (fun k y =>
    if andb (String.eqb k m) (String.eqb y x) then Some v else g k y).
Proof.
intros [keys H]; exists ((m, x) :: keys); intros k y w E.
destruct (andb (String.eqb k m) (String.eqb y x)) eqn:B.
- apply andb_true_iff in B as [M X].
  apply String.eqb_eq in M; apply String.eqb_eq in X; subst k y; now left.
- right; exact (H k y w E).
Qed.

(* A write by owner m cannot access another owner's classical store. *)
Lemma update_other_owner (g : GlobalsStore) m x (v : Value) k y : k <> m ->
  (if andb (String.eqb k m) (String.eqb y x) then Some v else g k y) = g k y.
Proof.
intros N; destruct (String.eqb_spec k m); [contradiction|reflexivity].
Qed.

Ltac open_binds E :=
  repeat match type of E with
  | bind ?a ?f = Some _ =>
    let H := fresh "step" in destruct a eqn:H; cbn [bind] in E; try discriminate
  end.

Lemma store_finite o s x v t : finite_state s ->
  store_value o s x v = Some t -> finite_state t.
Proof.
intros F E; unfold store_value in E.
destruct (slot x (locals s)) as [old|]; destruct o as [m|];
  try discriminate; injection E as <-; cbn [finite_state with_locals]; try exact F.
exact (finite_update _ _ _ _ F).
Qed.

Lemma write_finite o dst v s t : finite_state s ->
  write_value o dst v s = Some t -> finite_state t.
Proof.
revert v s t; induction dst as [|x|A B a IH b JH]; intros v s t F E;
  cbn [write_value] in E.
- injection E as <-; exact F.
- exact (store_finite _ _ _ _ _ F E).
- open_binds E; exact (JH _ _ _ (IH _ _ _ F step0) E).
Qed.

Lemma declare_finite d e o s t : finite_state s ->
  declare_value d e o s = Some t -> finite_state t.
Proof.
intros F E; unfold declare_value in E.
destruct (slot (decl_name d) (locals s)); first discriminate.
destruct e; open_binds E; injection E as <-; exact F.
Qed.

Lemma scope_finite s done t : finite_state done ->
  scope_exit s done = Some t -> finite_state t.
Proof.
intros F E; unfold scope_exit in E; open_binds E; injection E as <-; exact F.
Qed.

Lemma return_finite s done t : finite_state done ->
  return_to s done = Some t -> finite_state t.
Proof.
intros F E; unfold return_to in E; open_binds E; injection E as <-; exact F.
Qed.

Lemma enter_finite p args views s t : finite_state s ->
  enter_proc p args views s = Some t -> finite_state t.
Proof.
intros F E; unfold enter_proc in E.
destruct (andb _ _); first (open_binds E; injection E as <-; exact F).
discriminate.
Qed.

(* Every completed finite route preserves finite classical support. *)
Theorem command_finite r o c s t : finite_state s ->
  eval_route r o c s = Some t -> finite_state t.
Proof.
revert o c s t; induction r as [|i|r IH|a IHa b IHb];
  intros o c s t F E;
  destruct c as [| |c1 c2|body|d init|dst e|A dst e|e yes no|e body|
    dst p es rs|d|rr e|e rr|out dst e rr]; cbn [eval_route] in E; try discriminate.
- injection E as <-; exact F.
- exact (declare_finite _ _ _ _ _ F E).
- open_binds E; exact (write_finite _ _ _ _ _ F E).
- open_binds E; destruct b; [discriminate|injection E as <-; exact F].
- unfold fresh_quantum in E; destruct (references s (qdecl_name d)); first discriminate.
  open_binds E; injection E as <-; exact F.
- unfold init_view in E; open_binds E; injection E as <-; exact F.
- unfold apply_view in E; open_binds E; injection E as <-; exact F.
- unfold sample_index in E; open_binds E.
  refine (write_finite _ _ _ _ _ _ E); exact F.
- unfold measure_index in E; open_binds E.
  refine (write_finite _ _ _ _ _ _ E); exact F.
- open_binds E; exact (scope_finite _ _ _ (IH _ _ _ _ F step) E).
- open_binds E; destruct b; open_binds E;
    exact (scope_finite _ _ _ (IH _ _ _ _ F step0) E).
- open_binds E.
  have Start := enter_finite _ _ _ _ _ F step1.
  have Done := IH _ _ _ _ Start step2.
  have Back := return_finite _ _ _ Done step4.
  exact (write_finite _ _ _ _ _ Back E).
- open_binds E; exact (IHb _ _ _ _ (IHa _ _ _ _ F step) E).
- open_binds E; destruct b0; [|discriminate]; open_binds E.
  have Done := IHa _ _ _ _ F step0.
  have Back := scope_finite _ _ _ Done step1.
  exact (IHb _ _ _ _ Back E).
Qed.

Theorem procedure_finite r p args views s t v : finite_state s ->
  run_proc r p args views s = Some (t, v) -> finite_state t.
Proof.
intros F E; unfold run_proc in E; open_binds E.
have Start := enter_finite _ _ _ _ _ F step.
have Done := command_finite _ _ _ _ _ Start step0.
have Back := return_finite _ _ _ Done step2.
injection E as <- <-; exact Back.
Qed.
End FiniteStore.

Module ClassicalReserve.
(* Allocation blocks are semantic storage, never program variables. *)
Definition Store := list (Name * list bool).

Fixpoint contents (owner : Name) (s : Store) : list bool :=
  match s with
  | [] => []
  | (m, data) :: rest =>
    if String.eqb owner m then data ++ contents owner rest else contents owner rest
  end.

Definition capacity owner s := List.length (contents owner s).

Definition empty : Store := [].

Definition extend owner n (s : Store) := (owner, repeat false n) :: s.

Lemma contents_extend owner n s :
  contents owner (extend owner n s) = repeat false n ++ contents owner s.
Proof.
unfold extend; cbn [contents]; now rewrite String.eqb_refl.
Qed.

Lemma other_owner m owner n s : m <> owner ->
  contents m (extend owner n s) = contents m s.
Proof.
intros Different; unfold extend; cbn [contents].
destruct (String.eqb_spec m owner); [contradiction|reflexivity].
Qed.

Lemma capacity_extend owner n s :
  capacity owner (extend owner n s) = (n + capacity owner s)%coq_nat.
Proof.
unfold capacity; rewrite contents_extend; rewrite length_app;
  rewrite repeat_length; reflexivity.
Qed.

(* Allocation prepends exactly n cells and preserves the existing suffix. *)
Theorem enough_space owner n s : exists s',
  s' = extend owner n s /\
  contents owner s' = repeat false n ++ contents owner s /\
  (n <= capacity owner s')%coq_nat /\
  (forall other, other <> owner -> contents other s' = contents other s).
Proof.
exists (extend owner n s); repeat split.
- apply contents_extend.
- rewrite capacity_extend; lia.
- intros; now apply other_owner.
Qed.
End ClassicalReserve.

Set Implicit Arguments.

Module QuantumReserve.
(* The interpreter keeps block owners and sizes in the reserve layout. *)
Definition ReserveLayout := list (Name * nat).

Fixpoint reserve_type (reserved : ReserveLayout) (base : qType) : qType :=
  match reserved with
  | [] => base
  | (_, n) :: rest => qreg.QPair (QArray n QBool) (reserve_type rest base)
  end.

Record Reserve (base : qType) := Pack {
  blocks : ReserveLayout;
  joint : 'End('Ht (reserve_type blocks base))
}.
Arguments blocks {base} _.
Arguments joint {base} _.

Definition empty (base : qType) (rho : 'End('Ht base)) : Reserve base :=
  @Pack base [] rho.

Fixpoint reduce (reserved : ReserveLayout) (base : qType) :
    'End('Ht (reserve_type reserved base)) -> 'End('Ht base) :=
  match reserved as xs return
    'End('Ht (reserve_type xs base)) -> 'End('Ht base) with
  | [] => fun rho => rho
  | (_, n) :: rest => fun rho => @reduce rest base
    (@discard (eval_qtype (QArray n QBool))
      (eval_qtype (reserve_type rest base)) rho)
  end.

Definition forget base (memory : Reserve base) : 'End('Ht base) :=
  @reduce (blocks memory) base (joint memory).

Definition extend base owner n (memory : Reserve base) : Reserve base :=
  @Pack base ((owner, n) :: blocks memory)
    (@addzero (eval_qtype (QArray n QBool))
      (eval_qtype (reserve_type (blocks memory) base)) (joint memory)).

Fixpoint capacity (owner : Name) (reserved : ReserveLayout) : nat :=
  match reserved with
  | [] => 0%nat
  | (other, n) :: rest =>
    (if String.eqb owner other then n else 0%nat) + capacity owner rest
  end.

Lemma forget_empty base (rho : 'End('Ht base)) : forget (empty rho) = rho.
Proof.
reflexivity.
Qed.

Lemma extend_restores_joint base owner n (memory : Reserve base) :
  @discard (eval_qtype (QArray n QBool))
    (eval_qtype (reserve_type (blocks memory) base))
    (joint (extend owner n memory)) = joint memory.
Proof.
exact: discard_addzero.
Qed.

Lemma forget_extend base owner n (memory : Reserve base) :
  forget (extend owner n memory) = forget memory.
Proof.
by rewrite /forget /extend /= discard_addzero.
Qed.

Lemma extend_trace base owner n (memory : Reserve base) :
  \Tr (joint (extend owner n memory)) = \Tr (joint memory).
Proof.
rewrite -(@trace_discard (eval_qtype (QArray n QBool))
  (eval_qtype (reserve_type (blocks memory) base))).
by rewrite extend_restores_joint.
Qed.

Lemma extend_positive base owner n (memory : Reserve base) :
  joint memory \is psdlf -> joint (extend owner n memory) \is psdlf.
Proof.
exact: QuantumChannels.prepare_positive.
Qed.

Lemma reduce_trace reserved base (rho : 'End('Ht (reserve_type reserved base))) :
  \Tr (@reduce reserved base rho) = \Tr rho.
Proof.
elim: reserved rho=> [|[owner n] rest IH] rho //=.
by rewrite IH trace_discard.
Qed.

Lemma forget_trace base (memory : Reserve base) :
  \Tr (forget memory) = \Tr (joint memory).
Proof.
exact: reduce_trace.
Qed.

Lemma reduce_positive reserved base (rho : 'End('Ht (reserve_type reserved base))) :
  rho \is psdlf -> @reduce reserved base rho \is psdlf.
Proof.
elim: reserved rho=> [|[owner n] rest IH] rho //= Positive.
apply: IH.
exact: QuantumChannels.traceout_positive Positive.
Qed.

Lemma capacity_extend base owner n (memory : Reserve base) :
  capacity owner (blocks (extend owner n memory)) =
  (n + capacity owner (blocks memory))%nat.
Proof.
by rewrite /extend /= String.eqb_refl.
Qed.

Lemma capacity_other base owner other n (memory : Reserve base) : owner <> other ->
  capacity other (blocks (extend owner n memory)) = capacity other (blocks memory).
Proof.
move=> Different; rewrite /extend /=.
case: String.eqb_spec=> [Equal|_]; last reflexivity.
by exfalso; apply Different.
Qed.

Lemma finite_dimension base (memory : Reserve base) :
  exists d : nat, #|eval_qtype (reserve_type (blocks memory) base)| = d.
Proof.
by eexists.
Qed.

Lemma arbitrary_block n : #|eval_qtype (QArray n QBool)| = expn 2 n.
Proof.
by rewrite /= card_tuple card_bool.
Qed.

(* Default availability is proved by construction for every finite request. *)
Theorem enough_space base owner n (memory : Reserve base) :
  exists larger : Reserve base,
    (n <= capacity owner (blocks larger))%coq_nat /\
    forget larger = forget memory /\
    (forall other, owner <> other ->
      capacity other (blocks larger) = capacity other (blocks memory)) /\
    (joint memory \is psdlf -> joint larger \is psdlf) /\
    \Tr (joint larger) = \Tr (joint memory).
Proof.
exists (extend owner n memory); split.
- rewrite capacity_extend.
  apply/leP.
  exact: leq_addr.
- split; first exact: forget_extend.
  split; first (move=> other Different; exact: capacity_other Different).
  split; [exact: extend_positive|exact: extend_trace].
Qed.

End QuantumReserve.

Module DefaultMemory.
Record State := Make {
  metadata : CQState.Metadata;
  private_classical : ClassicalReserve.Store;
  private_quantum : QuantumReserve.Reserve (layout_type (CQState.meta_layout metadata))
}.

Definition observe (s : State) : Execution.State :=
  CQState.build_state (metadata s) (QuantumReserve.forget (private_quantum s)).

(* Initializing a semantic state supplies its private storage automatically. *)
Definition initial (s : Execution.State) : State :=
  @Make (CQState.reify_state s) ClassicalReserve.empty
    (QuantumReserve.empty (projT2 (heap s))).

Lemma observe_initial s : observe (initial s) = s.
Proof.
exact: CQState.build_reify.
Qed.

Definition finite (s : State) := FiniteStore.finite_state (observe s).

Definition initialize (cells : list FiniteStore.Cell) (L : Layout) : option State :=
  option_map initial (initial_state (FiniteStore.list_store cells) L).

Lemma initialize_finite cells L s : initialize cells L = Some s -> finite s.
Proof.
rewrite /initialize /initial_state.
case: install_all=> [h|] //=.
intros E; inversion E; subst s.
rewrite /finite observe_initial /FiniteStore.finite_state /=.
exact: FiniteStore.list_store_finite.
Qed.

Definition provide (M : ModuleObj) nc nq (s : State) : State :=
  @Make (metadata s) (ClassicalReserve.extend (module_name M) nc (private_classical s))
    (QuantumReserve.extend (module_name M) nq (private_quantum s)).

Lemma provide_metadata M nc nq s : metadata (provide M nc nq s) = metadata s.
Proof.
reflexivity.
Qed.

Lemma provide_observation M nc nq s : observe (provide M nc nq s) = observe s.
Proof.
by rewrite /observe /provide /= QuantumReserve.forget_extend.
Qed.

Lemma provide_finite M nc nq s : finite s -> finite (provide M nc nq s).
Proof.
by rewrite /finite provide_observation.
Qed.

Lemma provide_classical M nc nq s :
  ClassicalReserve.contents (module_name M) (private_classical (provide M nc nq s)) =
  repeat false nc ++ ClassicalReserve.contents (module_name M) (private_classical s).
Proof.
exact: ClassicalReserve.contents_extend.
Qed.

Lemma provide_quantum M nc nq s :
  @discard (eval_qtype (QArray nq QBool))
    (eval_qtype (QuantumReserve.reserve_type (QuantumReserve.blocks (private_quantum s))
      (layout_type (CQState.meta_layout (metadata s)))))
    (QuantumReserve.joint (private_quantum (provide M nc nq s))) =
  QuantumReserve.joint (private_quantum s).
Proof.
exact: QuantumReserve.extend_restores_joint.
Qed.

Lemma provide_other_classical M other nc nq s : other <> module_name M ->
  ClassicalReserve.contents other (private_classical (provide M nc nq s)) =
  ClassicalReserve.contents other (private_classical s).
Proof.
exact: ClassicalReserve.other_owner.
Qed.

Lemma provide_positive M nc nq s :
  QuantumReserve.joint (private_quantum s) \is psdlf ->
  QuantumReserve.joint (private_quantum (provide M nc nq s)) \is psdlf.
Proof.
exact: QuantumReserve.extend_positive.
Qed.

Lemma provide_trace M nc nq s :
  \Tr (QuantumReserve.joint (private_quantum (provide M nc nq s))) =
  \Tr (QuantumReserve.joint (private_quantum s)).
Proof.
exact: QuantumReserve.extend_trace.
Qed.

(* The model supplies a witness, with no memory argument to the module. *)
Theorem enough_private_space M nc nq (s : State) : exists larger : State,
  larger = provide M nc nq s /\
  observe larger = observe s /\
  (nc <= ClassicalReserve.capacity (module_name M) (private_classical larger))%coq_nat /\
  (nq <= QuantumReserve.capacity (module_name M)
    (QuantumReserve.blocks (private_quantum larger)))%coq_nat.
Proof.
exists (provide M nc nq s); split; first reflexivity.
split; first exact: provide_observation.
split.
- rewrite /provide /= ClassicalReserve.capacity_extend.
  apply/leP; exact: leq_addr.
- change (nq <= QuantumReserve.capacity (module_name M)
    (QuantumReserve.blocks (QuantumReserve.extend (module_name M) nq
      (private_quantum s))))%coq_nat.
  rewrite QuantumReserve.capacity_extend.
  apply/leP; exact: leq_addr.
Qed.
End DefaultMemory.

Module DefaultChannel.
Import QuantumReserve.

Fixpoint lift (reserved : ReserveLayout) (a b : qType) (E : 'SO('Ht a, 'Ht b)) :
    'SO('Ht (reserve_type reserved a), 'Ht (reserve_type reserved b)) :=
  match reserved as xs return
    'SO('Ht (reserve_type xs a), 'Ht (reserve_type xs b)) with
  | [] => E
  | (_, n) :: rest => tenso
    (product_space (eval_qtype (QArray n QBool)) (eval_qtype (reserve_type rest a)))
    (product_space (eval_qtype (QArray n QBool)) (eval_qtype (reserve_type rest b)))
    \:1 (@lift rest a b E)
  end.

Lemma lift_linear (h : ReserveLayout) a b : linear (@lift h a b).
Proof.
elim: h=> [|[owner n] h IH] z E F; first by [].
by rewrite /= IH tensoDr tensoZr.
Qed.

Lemma lift_series (I : choiceType) (h : ReserveLayout) a b
    (f : I -> 'SO('Ht a, 'Ht b)) :
  summable f -> @lift h a b (sum f) = sum (fun i => @lift h a b (f i)).
Proof.
move=> S.
exact: (cqstate.cvg_linearP_sum (@lift_linear h a b) (norm_bounded_cvg S)).
Qed.

Lemma reduce_lift reserved a b (E : 'SO('Ht a, 'Ht b)) rho :
  @reduce reserved b (@lift reserved a b E rho) = E (@reduce reserved a rho).
Proof.
elim: reserved rho=> [|[owner n] rest IH] rho //=.
by rewrite discard_program_naturality IH.
Qed.

Lemma lift_cp reserved a b (E : 'SO('Ht a, 'Ht b)) :
  E \is cpmap -> @lift reserved a b E \is cpmap.
Proof.
elim: reserved=> [|[owner n] rest IH] //= Positive.
have First : (\:1 : 'SO('Ht (QArray n QBool))) \is cpmap := is_cpmap.
have Second := IH Positive.
rewrite -{1}[(\:1 : 'SO('Ht (QArray n QBool)))]opsumK
  -{1}[(@lift rest a b E)]opsumK (opsum_eq First) (opsum_eq Second) tenso_opsum.
apply/(cpmap_so2choiP); exact: krausso2choi_psd.
Qed.

Lemma lift_trace reserved a (E : 'SO('Ht a)) rho :
  \Tr (@lift reserved a a E rho) = \Tr (E (@reduce reserved a rho)).
Proof.
by rewrite -(@reduce_trace reserved a) reduce_lift.
Qed.

Definition apply a b (E : 'SO('Ht a, 'Ht b)) (memory : Reserve a) : Reserve b :=
  @Pack b (blocks memory) (@lift (blocks memory) a b E (joint memory)).

Lemma apply_forget a b (E : 'SO('Ht a, 'Ht b)) (memory : Reserve a) :
  forget (apply E memory) = E (forget memory).
Proof.
exact: reduce_lift.
Qed.

Lemma apply_blocks a b (E : 'SO('Ht a, 'Ht b)) (memory : Reserve a) :
  blocks (apply E memory) = blocks memory.
Proof.
reflexivity.
Qed.

Lemma apply_positive a b (E : 'CP('Ht a, 'Ht b)) (memory : Reserve a) :
  joint memory \is psdlf -> joint (apply E memory) \is psdlf.
Proof.
have Positive : @lift (blocks memory) a b E \is cpmap.
  apply: lift_cp; exact: is_cpmap.
rewrite /apply /= (CPMap_BuildE Positive).
exact: cp_psdP.
Qed.
End DefaultChannel.

Module PrivateIndex.
(* Section 2.1.  The static judgement supplies the declaration context.
   Gamma is deliberately external to all these runtime carriers. *)
Record ClassicalStore := Store {
  global_values : GlobalsStore;
  local_values : Locals
}.

Record Interpretation := Interpret {
  eta : QEnv;
  layout : Layout;
  next_id : nat;
  hidden : QuantumReserve.ReserveLayout
}.

Record Index := At {
  meta : Interpretation;
  gamma : ClassicalStore;
  bits : ClassicalReserve.Store
}.

Definition system (m : Interpretation) :=
  QuantumReserve.reserve_type (hidden m) (layout_type (layout m)).

Definition Space (x : Index) := 'Ht (system (meta x)).

Definition Branch := { x : Index & 'End(Space x) }.

Definition partial (s : Branch) : Prop :=
  (projT2 s \is psdlf) /\ (\Tr (projT2 s) <= 1).

Definition PhysicalBranch := { s : Branch | partial s }.

(* Classical storage alone controls expression evaluation.  This state has
   empty quantum bindings and is used solely for evaluating expressions. *)
Definition classical_state (g : ClassicalStore) :=
  MkState (global_values g) (local_values g) empty_qenv empty_store 0%nat.

Definition eval o g := value_of o (classical_state g).

Lemma eval_state o s e :
  eval o (Store (globals s) (locals s)) e = value_of o s e.
Proof.
unfold eval; induction e; cbn [value_of]; try reflexivity.
- by rewrite IHe.
- by rewrite IHe1 IHe2.
Qed.

(* CQState.Metadata encodes a pair consisting of visible interpretation
   data and a classical store.  It is only a block index. *)
Definition visible_index (x : Index) : CQState.Metadata :=
  CQState.Meta (global_values (gamma x)) (local_values (gamma x))
    (eta (meta x)) (layout (meta x)) (next_id (meta x)).

Definition index (s : DefaultMemory.State) :=
  let u := DefaultMemory.metadata s in
  At (Interpret (CQState.meta_references u) (CQState.meta_layout u)
    (CQState.meta_fresh u) (QuantumReserve.blocks (DefaultMemory.private_quantum s)))
    (Store (CQState.meta_globals u) (CQState.meta_locals u))
    (DefaultMemory.private_classical s).

Definition pack (s : DefaultMemory.State) : Branch :=
  existT _ (index s) (QuantumReserve.joint (DefaultMemory.private_quantum s)).

Definition unpack (s : Branch) : DefaultMemory.State :=
  match s with
  | existT x rho => @DefaultMemory.Make (visible_index x) (bits x)
    (@QuantumReserve.Pack _ (hidden (meta x)) rho)
  end.

Lemma unpack_pack s : unpack (pack s) = s.
Proof.
by case: s=> [[g l env L j] b [h rho]].
Qed.

Lemma pack_unpack s : pack (unpack s) = s.
Proof.
by case: s=> [[[env L j h] [g l] b] rho].
Qed.

Lemma eval_index o s e :
  eval o (gamma (index s)) e = value_of o (DefaultMemory.observe s) e.
Proof.
exact (@eval_state o (DefaultMemory.observe s) e).
Qed.

Definition hide (s : Branch) := DefaultMemory.observe (unpack s).

Definition provide (M : ModuleObj) nc nq (s : Branch) :=
  pack (DefaultMemory.provide M nc nq (unpack s)).

Lemma hide_provide M nc nq s : hide (provide M nc nq s) = hide s.
Proof.
by rewrite /hide /provide unpack_pack DefaultMemory.provide_observation.
Qed.

Lemma provide_partial M nc nq s : partial s -> partial (provide M nc nq s).
Proof.
rewrite -[s]pack_unpack /provide unpack_pack.
move=> [P T]; split.
- exact (@DefaultMemory.provide_positive M nc nq (unpack s) P).
- rewrite /partial /pack /=.
  change (\Tr (QuantumReserve.joint
    (DefaultMemory.private_quantum (DefaultMemory.provide M nc nq (unpack s)))) <= 1).
  by rewrite DefaultMemory.provide_trace.
Qed.

(* Definition 4(iv).  The finite-subset bound is the unordered trace sum
   bound for positive blocks.  The store carrier need not be countable. *)
Definition Raw := forall x : Index, 'End(Space x).

Definition finite_mass (d : Raw) (xs : list Index) : hermitian.C :=
  List.fold_right (fun x rest => \Tr (d x) + rest) 0 xs.

Record CQ := Mixed {
  density : Raw;
  positive : forall x, density x \is psdlf;
  mass_bound : forall xs, List.NoDup xs -> finite_mass density xs <= 1;
  support : exists enum : nat -> option Index,
    forall x, density x <> 0 -> exists n, enum n = Some x
}.
End PrivateIndex.

Module DefaultSemantics.
(* A command or procedure containing actual callees has no service lookup.
   Each branch channel acts with identity on the opaque private blocks. *)
Definition apply_command (memory : DefaultMemory.State)
    (branch : CQState.Channel (DefaultMemory.metadata memory)) : DefaultMemory.State :=
  match branch with
  | existT output E =>
    @DefaultMemory.Make output (DefaultMemory.private_classical memory)
      (DefaultChannel.apply E (DefaultMemory.private_quantum memory))
  end.
Arguments apply_command memory branch : clear implicits.

Definition run_command route o c (memory : DefaultMemory.State) :=
  option_map (apply_command memory)
    (CQDenotation.instrument o c (DefaultMemory.metadata memory) route).

Theorem command_observation route o c memory :
  option_map DefaultMemory.observe (run_command route o c memory) =
  eval_route route o c (DefaultMemory.observe memory).
Proof.
rewrite /run_command /DefaultMemory.observe -CQDenotation.instrument_action.
case: (CQDenotation.instrument _ _ _ _)=> [[output E]|] //=.
by rewrite /DefaultMemory.observe /= DefaultChannel.apply_forget.
Qed.

Definition preserves_private (s t : DefaultMemory.State) :=
  DefaultMemory.private_classical t = DefaultMemory.private_classical s /\
  QuantumReserve.blocks (DefaultMemory.private_quantum t) =
  QuantumReserve.blocks (DefaultMemory.private_quantum s).

Theorem command_frame route o c memory final :
  run_command route o c memory = Some final -> preserves_private memory final.
Proof.
rewrite /run_command.
case: (CQDenotation.instrument _ _ _ _)=> [[output E]|] //=.
intros Eq; injection Eq as <-.
split; reflexivity.
Qed.

(* A target index with different b or h cannot be reached.  For a fixed
   input b,h the remaining targets are indexed by CQState.Metadata. *)
Definition command_block o c (s : DefaultMemory.State) output :=
  DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum s))
    (CQDenotation.denote o c (DefaultMemory.metadata s) output).

Theorem command_block_cp o c s output : command_block o c s output \is cpmap.
Proof.
apply: DefaultChannel.lift_cp; exact: CQDenotation.denotation_cp.
Qed.

Theorem command_block_hide o c s output :
  @QuantumReserve.reduce (QuantumReserve.blocks (DefaultMemory.private_quantum s))
    (layout_type (CQState.meta_layout output))
    (command_block o c s output (QuantumReserve.joint (DefaultMemory.private_quantum s))) =
  CQDenotation.operational o c (DefaultMemory.metadata s)
    (QuantumReserve.forget (DefaultMemory.private_quantum s)) output.
Proof.
by rewrite CQDenotation.operational_denotational /command_block DefaultChannel.reduce_lift.
Qed.

Definition procedure_block p args views (s : DefaultMemory.State) output v :=
  DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum s))
    (CQProcedures.denote_proc p args views (DefaultMemory.metadata s) output v).

Theorem procedure_block_cp p args views s output v :
  procedure_block p args views s output v \is cpmap.
Proof.
apply: DefaultChannel.lift_cp; exact: CQProcedures.procedure_denotation_cp.
Qed.

(* Even when the private factors and program registers are entangled,
   the full joint output is the sum of the lifted route maps. *)
Theorem command_joint o c s y :
  command_block o c s y =
  sum (fun r =>
    let x := DefaultMemory.metadata s in
    @DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum s))
      (layout_type (CQState.meta_layout x)) (layout_type (CQState.meta_layout y))
      (if CQDenotation.instrument o c x r is Some b then CQState.channel_at y b else 0)).
Proof.
apply: DefaultChannel.lift_series.
exact: CQDenotation.instrument_summable.
Qed.

Theorem procedure_joint p args vs s y v :
  procedure_block p args vs s y v =
  sum (fun r =>
    let x := DefaultMemory.metadata s in
    @DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum s))
      (layout_type (CQState.meta_layout x)) (layout_type (CQState.meta_layout y))
      (if CQProcedures.procedure_instrument p args vs x r is Some b
        then CQProcedures.result_at y v b else 0)).
Proof.
apply: DefaultChannel.lift_series.
exact: CQProcedures.procedure_summable.
Qed.

Theorem procedure_block_hide p args views s output v :
  @QuantumReserve.reduce (QuantumReserve.blocks (DefaultMemory.private_quantum s))
    (layout_type (CQState.meta_layout output))
    (procedure_block p args views s output v
      (QuantumReserve.joint (DefaultMemory.private_quantum s))) =
  CQProcedures.operational_proc p args views (DefaultMemory.metadata s)
    (QuantumReserve.forget (DefaultMemory.private_quantum s)) output v.
Proof.
by rewrite CQProcedures.procedure_operational_denotational
  /procedure_block DefaultChannel.reduce_lift.
Qed.

Definition apply_branch (memory : DefaultMemory.State)
    (branch : CQState.Channel (DefaultMemory.metadata memory) * Value) :
    DefaultMemory.State * Value :=
  match branch with
  | (existT output E, value) =>
    (@DefaultMemory.Make output (DefaultMemory.private_classical memory)
      (DefaultChannel.apply E (DefaultMemory.private_quantum memory)), value)
  end.
Arguments apply_branch memory branch : clear implicits.

Definition run_route route p args views (memory : DefaultMemory.State) :=
  option_map (apply_branch memory)
    (CQProcedures.procedure_instrument p args views (DefaultMemory.metadata memory) route).

Definition observe_return (result : DefaultMemory.State * Value) :=
  (DefaultMemory.observe (fst result), snd result).

Theorem route_observation route p args views memory :
  option_map observe_return (run_route route p args views memory) =
  run_proc route p args views (DefaultMemory.observe memory).
Proof.
rewrite /run_route -CQProcedures.procedure_action.
case: (CQProcedures.procedure_instrument _ _ _ _ _)=> [[[output E] value]|] //=.
rewrite /apply_branch /observe_return /DefaultMemory.observe /= DefaultChannel.apply_forget.
reflexivity.
Qed.

Theorem run_route_finite route p args views memory final value :
  DefaultMemory.finite memory ->
  run_route route p args views memory = Some (final, value) ->
  DefaultMemory.finite final.
Proof.
move=> Finite Run.
have Actual := route_observation route p args views memory.
rewrite Run /= in Actual.
exact (@FiniteStore.procedure_finite route p args views
  (DefaultMemory.observe memory) (DefaultMemory.observe final) value Finite (esym Actual)).
Qed.

Theorem procedure_frame route p args views memory final value :
  run_route route p args views memory = Some (final, value) -> preserves_private memory final.
Proof.
rewrite /run_route.
case: (CQProcedures.procedure_instrument _ _ _ _ _)=> [[[output E] result]|] //=.
intros Eq; injection Eq as <- <-.
split; reflexivity.
Qed.

(* The operational rule records the actual generated branch channel. It keeps
   the whole joint state, rather than replacing it by its visible marginal. *)
Inductive Executes route p args views memory : DefaultMemory.State -> Value -> Prop :=
| ExecuteBranch branch :
  CQProcedures.procedure_instrument p args views (DefaultMemory.metadata memory) route =
    Some branch ->
  Executes route p args views memory (fst (apply_branch memory branch)) (snd branch).

Theorem executes_iff route p args views memory final value :
  Executes route p args views memory final value <->
  run_route route p args views memory = Some (final, value).
Proof.
split.
- case=> branch E; rewrite /run_route E /=.
  clear E; by case: branch=> [[output op] result].
- rewrite /run_route.
  case E: (CQProcedures.procedure_instrument _ _ _ _ _)=> [branch|] //=.
  destruct branch as [[output op] result]; cbn [apply_branch].
  intros Run; injection Run as Final Value.
  subst final value.
  exact: ExecuteBranch E.
Qed.

Definition event_probability p args views memory (event : Value -> bool) :=
  route_sum (fun route => run_route route p args views memory)
    (fun result => if event (snd result)
      then \Tr (QuantumReserve.joint (DefaultMemory.private_quantum (fst result))) else 0).

Theorem event_probability_execution p args views memory event :
  event_probability p args views memory event =
  procedure_probability p args views (DefaultMemory.observe memory) event.
Proof.
rewrite /event_probability /procedure_probability /route_sum.
apply: cqstate.eq_sum=> route.
have Observed := route_observation route p args views memory.
case E: (run_route route p args views memory)=> [[final value]|] /= in Observed *.
- rewrite -Observed /=; case: (event value)=> //=.
  by rewrite /DefaultMemory.observe /= QuantumReserve.forget_trace.
- by rewrite -Observed.
Qed.

Theorem event_probability_trace p args views memory event :
  event_probability p args views memory event =
  \Tr (CQProcedures.event_kernel p args views (DefaultMemory.metadata memory) event
    (QuantumReserve.forget (DefaultMemory.private_quantum memory))).
Proof.
rewrite event_probability_execution /DefaultMemory.observe.
exact: CQProcedures.event_probability.
Qed.

Theorem event_probability_provide M nc nq p args views memory event :
  event_probability p args views (DefaultMemory.provide M nc nq memory) event =
  event_probability p args views memory event.
Proof.
by rewrite !event_probability_execution DefaultMemory.provide_observation.
Qed.

(* The denotation acts on the unreduced joint operator and is CP. *)
Definition event_denotation p args views (memory : DefaultMemory.State) event :=
  DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum memory))
    (CQProcedures.event_kernel p args views (DefaultMemory.metadata memory) event).

Theorem event_denotation_cp p args views memory event :
  event_denotation p args views memory event \is cpmap.
Proof.
apply: DefaultChannel.lift_cp; exact: CQProcedures.event_kernel_cp.
Qed.

Theorem operational_denotational p args views memory event :
  event_probability p args views memory event =
  \Tr (event_denotation p args views memory event
    (QuantumReserve.joint (DefaultMemory.private_quantum memory))).
Proof.
by rewrite event_probability_trace /event_denotation DefaultChannel.lift_trace.
Qed.

End DefaultSemantics.

Import PrivateIndex.

Module PrivateServices.
(* Section 6.2. A service is external to the fixed object-language call
   graph. Its contract is supplied by the interface, not by the code.
   Bit addresses use the owner's key, block position and offset. *)
Record Contract := Rights {
  field_read : Name -> Name -> bool;
  field_write : Name -> Name -> bool;
  bit_read : Name -> nat -> nat -> bool;
  bit_write : Name -> nat -> nat -> bool;
  region_allowed : forall (L : Layout) (h : QuantumReserve.ReserveLayout),
    list View -> forall t : qType,
      Coordinates (QuantumReserve.reserve_type h (layout_type L)) t -> Prop
}.

(* Block sizes and owners are public. The response function receives only
   permitted data and explicit arguments, never the operator or caller frame. *)
Record Readout := Read {
  fields : GlobalsStore;
  blocks : list (Name * list (option bool))
}.

Definition indexed {A B : Type} (f : nat -> A -> B) (xs : list A) :=
  List.map (fun p => f (fst p) (snd p))
    (List.combine (List.seq 0 (List.length xs)) xs).

Definition expose (C : Contract) (x : Index) : Readout :=
  Read (fun m a => if field_read C m a then global_values (gamma x) m a else None)
    (indexed (fun i p => (fst p, indexed (fun j b =>
      if bit_read C (fst p) i j then Some b else None) (snd p))) (bits x)).

Record Update := Write {
  change_field : Name -> Name -> option (option Value);
  change_bit : Name -> nat -> nat -> option bool
}.

Definition unchanged := Write (fun _ _ => None) (fun _ _ _ => None).

Definition update (C : Contract) (u : Update) (x : Index) : Index :=
  let g := global_values (gamma x) in
  let g' m a := if field_write C m a
    then if change_field u m a is Some v then v else g m a
    else g m a in
  let b' := indexed (fun i p => (fst p, indexed (fun j b =>
    if bit_write C (fst p) i j
    then if change_bit u (fst p) i j is Some v then v else b
    else b) (snd p))) (bits x) in
  At (meta x) (Store g' (local_values (gamma x))) b'.

Lemma field_frame C u x m a : field_write C m a = false ->
  global_values (gamma (update C u x)) m a = global_values (gamma x) m a.
Proof.
by move=> H; rewrite /update /= H.
Qed.

Lemma caller_frame C u x :
  meta (update C u x) = meta x /\
  local_values (gamma (update C u x)) = local_values (gamma x).
Proof.
split; reflexivity.
Qed.

(* A local Kraus family is lifted on the authorized coordinates. The
   remaining factors are acted on by the identity, even on entangled input.
   The identity branch is allowed without any quantum authority. *)
Definition world L h := QuantumReserve.reserve_type h (layout_type L).

Definition local_action (C : Contract) L h vs (E : 'CP('Ht (world L h))) : Prop :=
  (E : 'SO('Ht (world L h))) = \:1 \/
  exists (t : qType) (c : Coordinates (world L h) t)
    (k : nat) (K : 'I_k -> 'End('Ht t)),
    coordinates_ok c /\ @region_allowed C L h vs t c /\
    (E : 'SO('Ht (world L h))) = krausso (fun i => lift_operator c (K i)).

Record Result (B : Type) (w : qType) := Reply {
  answer : B;
  writes : Update;
  operation : 'CP('Ht w)
}.

Definition weight {B w} (r : option (Result B w)) (rho : 'End('Ht w)) :=
  if r is Some b then \Tr (operation b rho) else 0.

Definition trace_sum {B w} (f : nat -> option (Result B w)) rho (J : list nat) :=
  List.fold_right (fun i z => weight (f i) rho + z) 0 J.

(* The finite-subset trace inequality on positive operators is the dual
   formulation of the subunitality bound for a countable instrument. *)
Record Service (C : Contract) := Offer {
  input : Type;
  output : Type;
  registers : list qType;
  result : forall L h, list View -> input -> Readout ->
    nat -> option (Result output (world L h));
  local : forall L h vs a r i b, result L h vs a r i = Some b ->
    @local_action C L h vs (operation b);
  bounded : forall L h vs a r rho J, rho \is psdlf -> List.NoDup J ->
    trace_sum (result L h vs a r) rho J <= \Tr rho
}.

Definition accepts C (s : Service C) (L : Layout) (vs : list View) :=
  separatedb (all_regions vs) /\
  List.Forall2 (fun v t => exists c, locate v L = Some (existT _ t c))
    vs (registers s).

Definition invoke C (s : Service C) (a : input s) vs i (b : Branch) : option (Branch * Value) :=
  match b with
  | existT x rho =>
    let m := meta x in
    match @result C s (layout m) (hidden m) vs a (expose C x) i with
    | None => None
    | Some r => Some (existT _ (update C (writes r) x) (operation r rho), Box (answer r))
    end
  end.

(* The known entries are actual procedures of a well-formed module. Native
   parameters and procedure choices can be packaged in Parameters. The
   builder fixes the code and signatures, its contract validates each choice. *)
Record Interface := Specify {
  Parameters : Type;
  valid_parameters : Parameters -> Prop;
  build : Parameters -> ModuleObj;
  known : Parameters -> Proc -> Prop;
  service_allowed : Parameters -> Contract -> Prop
}.

Record Completion (I : Interface) := Complete {
  actual : Parameters I;
  conforms : @valid_parameters I actual;
  well_formed : ModuleWF (@build I actual);
  known_member : forall p, @known I actual p -> Own (@build I actual) p;
  extras : Type;
  authority : extras -> Contract;
  authorized : forall u, @service_allowed I actual (authority u);
  implementation : forall u, Service (authority u)
}.

Section Observations.
Variables (I : Interface) (theta : Completion I).

Inductive Request :=
| Entry (p : Proc) (args : list Value) (vs : list View)
| Extra (u : extras theta) (a : input (@implementation I theta u)) (vs : list View).

Definition Access := Request -> Prop.

Definition known_access : Access := fun q =>
  if q is Entry p _ _ then @known I (actual theta) p else False.

Definition member_access : Access := fun q =>
  if q is Entry p _ _ then Own (@build I (actual theta)) p else False.

Definition full_access : Access := fun q =>
  if q is Entry p _ _ then Own (@build I (actual theta)) p else True.

Definition step (q : Request) (r : Route) (s : Branch) : option (Branch * Value) :=
  match q with
  | Entry p args vs =>
    option_map (fun b => (pack (fst b), snd b))
      (DefaultSemantics.run_route r p args vs (unpack s))
  | Extra u a vs =>
    if r is OutcomeIndex i then
      let service := @implementation I theta u in
      if boolp.pselect (@accepts _ service (layout (meta (projT1 s))) vs)
      then @invoke _ service a vs i s else None
    else None
  end.

(* Finite call trees can adapt to every earlier return. All steps share
   one completion and pass the entire joint state to their continuation. *)
Inductive Strategy :=
| Stop
| Ask (q : Request) (next : Value -> Strategy).

Fixpoint permitted (A : Access) (t : Strategy) : Prop :=
  match t with
  | Stop => True
  | Ask q next => A q /\ forall v, permitted A (next v)
  end.

Fixpoint interact (t : Strategy) (s : Branch) (r : list Route) {struct r} :
    option (Branch * list Value) :=
  match t, r with
  | Stop, [] => Some (s, [])
  | Ask q next, i :: rest =>
    take b <- step q i s in
    take done <- interact (next (snd b)) (fst b) rest in
    Some (fst done, snd b :: snd done)
  | _, _ => None
  end.

(* Each output block of the visible CQ observation is indexed by a
   transcript and visible metadata. The observer may restrict these further. *)
Definition observation (t : Strategy) (s : Branch) (history : list Value)
    (target : CQState.Metadata) :=
  CQState.aggregate_state (fun r : list Route =>
    take done <- interact t s r in
    if boolp.pselect (snd done = history) then Some (hide (fst done)) else None)
    target.

Definition indistinguishable (A : Access) (s t : Branch) : Prop :=
  forall a, permitted A a -> forall history target,
    observation a s history target = observation a t history target.

Lemma known_subset q : known_access q -> member_access q.
Proof.
by case: q=> [p args vs|u a vs] //=; apply: known_member.
Qed.

Lemma member_subset q : member_access q -> full_access q.
Proof.
by case: q.
Qed.

Lemma permit_mono (A B : Access) : (forall q, A q -> B q) ->
  forall a, permitted A a -> permitted B a.
Proof.
intros incl t; induction t as [|q k IH]; cbn [permitted]; first trivial.
intros [H K]; split; [exact (incl q H)|intros v; exact (IH v (K v))].
Qed.

Theorem access_monotone (A B : Access) s t : (forall q, A q -> B q) ->
  indistinguishable B s t -> indistinguishable A s t.
Proof.
intros incl H a Ha; apply H.
exact (permit_mono incl Ha).
Qed.

(* Two initial states with the same visible part agree on every
   transcript of an adaptive member-only observer, including failures. *)
Definition hide_answer (b : Branch * Value) := (hide (fst b), snd b).

Lemma actual_entry p args vs r s :
  option_map hide_answer (step (Entry p args vs) r s) =
  run_proc r p args vs (hide s).
Proof.
rewrite /step /hide -DefaultSemantics.route_observation.
case: (DefaultSemantics.run_route _ _ _ _ _)=> [[t v]|] //=.
Qed.

Definition hide_history (b : Branch * list Value) := (hide (fst b), snd b).

Lemma eq_pair (A B : Type) (x y : A) (a b : B) :
  Some (x, a) = Some (y, b) -> x = y /\ a = b.
Proof.
intros H; injection H as X E; exact (conj X E).
Qed.

Lemma member_history r a s t : permitted member_access a -> hide s = hide t ->
  option_map hide_history (interact a s r) =
  option_map hide_history (interact a t r).
Proof.
revert a s t; induction r as [|r rs IH]; intros a s t H E; destruct a as [|q k].
- by rewrite /= /hide_history /= E.
- reflexivity.
- reflexivity.
- simpl in H; destruct H as [H K]; destruct q as [p args vs|u arg vs]; last contradiction.
  have R : option_map hide_answer (step (Entry p args vs) r s) =
    option_map hide_answer (step (Entry p args vs) r t).
    by rewrite !actual_entry E.
  cbn [interact].
  destruct (step (Entry p args vs) r s) as [[s' v]|];
    destruct (step (Entry p args vs) r t) as [[t' w]|];
    cbn [option_map hide_answer bind fst snd] in R |- *; try discriminate; try reflexivity.
  destruct (eq_pair R) as [Eq Rep].
  change (v = w) in Rep.
  subst w.
  have F := IH (k v) s' t' (K v) Eq.
  destruct (interact (k v) s' rs) as [[a l]|];
    destruct (interact (k v) t' rs) as [[b j]|];
    cbn [option_map hide_history bind fst snd] in F |- *;
    try discriminate; try reflexivity.
  destruct (eq_pair F) as [D L].
  cbn [fst snd] in D, L.
  by rewrite /hide_history /= D L.
Qed.

Theorem members_hide s t : hide s = hide t -> indistinguishable member_access s t.
Proof.
move=> E a A history target; rewrite /observation /CQState.aggregate_state.
apply cqstate.eq_sum; intros r.
have F := member_history r A E.
destruct (interact a s r) as [[b l]|];
  destruct (interact a t r) as [[c k]|];
  cbn [option_map hide_history bind fst snd] in F |- *;
  try discriminate; try reflexivity.
destruct (eq_pair F) as [D L].
cbn [fst snd] in D, L.
by rewrite /= D L.
Qed.

End Observations.
End PrivateServices.

(**md
Adaptive observations (Theorems 13 and 14).

A public label x fixes the layout, including any reference and observer
workspace. A hidden classical label z selects a block of the input mixture.
We place the persistent hidden quantum factors H last. All matrices below
are joint matrices, with no separability hypothesis.
*)
Module Adaptive.
Import PrivateServices.

Section Interaction.
Variables (X Z : choiceType) (H : chsType) (V : X -> chsType).
Variable joint : forall x, V x ⊗ H.

Definition reduce x (rho : 'End(joint x)) : 'End(V x) :=
  @ptracef2 (V x) (V x) H (joint x) (joint x) rho.
Arguments reduce x rho : clear implicits.

Definition block x y (rho : 'End(V x)) : 'End(V y) :=
  match boolp.pselect (x = y) with
  | left e => eq_rect x (fun t => 'End(V t)) rho y e
  | right _ => 0
  end.
Arguments block x y rho : clear implicits.

Lemma block_linear x y : linear (@block x y).
Proof.
rewrite /block; case: boolp.pselect=> [e|_]; first by subst y.
by move=> a u v; rewrite scaler0 addr0.
Qed.

Record Mixture := Mixed {
  density : forall x, Z -> 'End(joint x);
  positive : forall x z, density x z \is psdlf;
  bounded : Fits 1 (fun p : X * Z => \Tr (density p.1 p.2))
}.

Lemma row_summable d x : summable (density d x).
Proof.
have P : PartialInjection (fun z : Z => Some (x, z)).
  by move=> u v p [ <-] [ ->].
have [_ B] := @CQMass.fits_pull _ Z _ (fun z => Some (x, z)) _ P (bounded d).
apply: psum_ubounded_summable; exists 1=> A.
apply: (le_trans _ (B A)); rewrite /psum /normf /pull.
apply: ler_sum=> i _ /=; rewrite psd_trfnorm; first exact: positive.
exact: lexx.
Qed.

Definition hide d x := reduce x (sum (density d x)).

Lemma hideE d x : hide d x = sum (fun z => reduce x (density d x z)).
Proof.
have L : linear (@reduce x) by move=> a u v; rewrite /reduce linearP.
exact: (cqstate.cvg_linearP_sum L (norm_bounded_cvg (row_summable d x))).
Qed.

Variables (I : Interface) (theta : Completion I) (O : Type).
Variable allowed : X -> Request theta -> Prop.
Variable observer : O -> Route -> PrivateIndex.Branch ->
  option (PrivateIndex.Branch * Value).

Inductive Action (x : X) :=
| Call (q : Request theta) of allowed x q
| Observe of O.

Definition act x (a : Action x) r :=
  match a with
  | Call q _ => step q r
  | Observe o => observer o r
  end.

Variable choose : forall x, list Value -> option (Action x).

(* These maps implement the fixed reordering of physical factors. *)
Variable encode : forall x, Z -> 'End(joint x) -> PrivateIndex.Branch.
Variable public : PrivateIndex.Branch -> X.
Variable inspect : forall y, PrivateIndex.Branch -> 'End(V y).
Hypothesis public_encode : forall x z rho, public (@encode x z rho) = x.
Hypothesis inspect_encode : forall x z rho y,
  inspect y (@encode x z rho) = block x y (reduce x rho).

Record Outcome (A : Type) (x : X) := Out {
  target : X;
  visible : 'CP(V x, V target);
  answer : A
}.

(* Every successful route has a common public answer and CP map. The
   hidden classical output can depend on the input and the measurement
   outcome. It need not be specified by the public response. *)
Variable respond : forall x, Action x -> Route -> option (Outcome Value x).

Definition realizes A x (rho : 'End(joint x)) (b : option (Outcome A x))
    (t : option (PrivateIndex.Branch * A)) :=
  match b with
  | None => t = None
  | Some c => exists z, t = Some (@encode (target c) z
    (extend_local (joint x) (joint (target c)) (visible c) rho), answer c)
  end.

Hypothesis local_action : forall x (a : Action x) r z rho,
  realizes rho (respond a r) (act a r (@encode x z rho)).

(* The most recent answer comes first. A history can be extended exactly
   when the strategy asks for another action. *)
Fixpoint run (rs : list Route) (h : list Value) (s : PrivateIndex.Branch) :
    option (PrivateIndex.Branch * list Value) :=
  match rs with
  | [] => Some (s, h)
  | r :: tail =>
    take a <- choose (public s) h in
    take b <- act a r s in
    run tail (snd b :: h) (fst b)
  end.

Fixpoint path (rs : list Route) (h : list Value) x :
    option (Outcome (list Value) x) :=
  match rs with
  | [] => Some (@Out _ x x (CPMap.clone _ _ \:1 _) h)
  | r :: tail =>
    take a <- choose x h in
    take b <- respond a r in
    take c <- path tail (answer b :: h) (target b) in
    Some (@Out _ x (target c) (CPMap.clone _ _ (visible c :o visible b) _)
      (answer c))
  end.

Theorem path_factorization rs h x z rho :
  realizes rho (path rs h x) (run rs h (@encode x z rho)).
Proof.
elim: rs h x z rho=> [|r tail IH] h x z rho /=.
- by exists z; rewrite extend_local_id id_soE.
rewrite public_encode; case: (choose x h)=> [a|] //=.
have L := @local_action x a r z rho.
case: (respond a r) L=> [b|] /=; last by move=> ->.
move=> [u ->] /=.
have F := IH (answer b :: h) (target b) u
  (extend_local (joint x) (joint (target b)) (visible b) rho).
case: (path tail _ _) F=> [c|] //=.
by rewrite -(@extend_local_comp _ _ _ _ (joint x)
  (joint (target b)) (joint (target c))) comp_soE.
Qed.

Definition Event := X -> list Value -> bool.

Definition output (e : Event) y rs h s : 'End(V y) :=
  match run rs h s with
  | Some (t, k) => if e (public t) k then inspect y t else 0
  | None => 0
  end.

Definition effect (e : Event) y rs h x (rho : 'End(V x)) : 'End(V y) :=
  match path rs h x with
  | Some c => if e (target c) (answer c)
    then block (target c) y (visible c rho) else 0
  | None => 0
  end.

Lemma effect_linear e y rs h x : linear (@effect e y rs h x).
Proof.
rewrite /effect; case: (path rs h x)=> [c|].
- case: (e (target c) (answer c)); last by move=> a u v; rewrite scaler0 addr0.
  move=> a u v; rewrite linearP.
  exact: (@block_linear _ _ a _ _).
by move=> a u v; rewrite scaler0 addr0.
Qed.

Lemma output_reduced e y rs h x z rho :
  output e y rs h (@encode x z rho) = @effect e y rs h x (reduce x rho).
Proof.
rewrite /output /effect.
have F := @path_factorization rs h x z rho.
case: (path rs h x) F=> [c|] /=; last by move=> ->.
by move=> [u ->] /=; rewrite public_encode inspect_encode /reduce local_reduced.
Qed.

Definition row d e y rs x :=
  sum (fun z => output e y rs [] (@encode x z (density d x z))).

Lemma row_reduced d e y rs x :
  row d e y rs x = @effect e y rs [] x (hide d x).
Proof.
have L : linear (fun u => @effect e y rs [] x (reduce x u)).
  move=> a u v; rewrite /reduce linearP.
  exact: (@effect_linear _ _ _ _ _ a _ _).
rewrite /row /hide (cqstate.cvg_linearP_sum L (norm_bounded_cvg (row_summable d x))).
apply: cqstate.eq_sum=> z; exact: output_reduced.
Qed.

Definition observe d e y :=
  sum (fun p : X * list Route => row d e y p.2 p.1).

Theorem indistinguishable d f : (forall x, hide d x = hide f x) -> forall e y,
  observe d e y = observe f e y.
Proof.
move=> J e y; apply: cqstate.eq_sum=> [[x rs]] /=.
by rewrite !row_reduced J.
Qed.

Definition at_round n (e : Event) : Event :=
  fun x h => (size h == n) && e x h.

Definition stopping (e : Event) : Event :=
  fun x h => if choose x h is None then e x h else false.

Definition countable_union (es : nat -> Event) : Event :=
  fun x h => if boolp.pselect (exists n, es n x h) then true else false.

Definition probability d e := sum (fun y => \Tr (observe d e y)).

Corollary finite_observation d f n e : (forall x, hide d x = hide f x) ->
  forall y, observe d (at_round n e) y = observe f (at_round n e) y.
Proof.
by move=> J y; exact: (@indistinguishable d f J).
Qed.

Corollary stopping_union d f es : (forall x, hide d x = hide f x) ->
  probability d (stopping (countable_union es)) =
  probability f (stopping (countable_union es)).
Proof.
move=> J; apply: cqstate.eq_sum=> y; by rewrite (@indistinguishable d f J).
Qed.

(**md
A stopping event can be charged at most once along a history. The only
trace bound assumed below is for the outcomes of one legal operation.
*)
Definition once (e : Event) :=
  forall x h rs c, e x h -> rs <> [] -> path rs h x = Some c ->
    e (target c) (answer c) = false.

Lemma path_size rs h x c : path rs h x = Some c ->
  size (answer c) = (size rs + size h)%N.
Proof.
elim: rs h x c=> [|r rs IH] h x c /=; first by move=> [ <-].
case: (choose x h)=> [a|] //=; case: (respond a r)=> [b|] //=.
case P: (path rs _ _)=> [t|] //= [ <-] /=.
by rewrite (IH _ _ _ P) /= addnS addSn.
Qed.

Lemma round_once n e : once (at_round n e).
Proof.
move=> x h [|r rs] c /=; first by move=> _ /(_ erefl).
move=> /andP[/eqP <- _] _ P; rewrite /at_round (@path_size (r :: rs) h x c P) /=.
by rewrite addSn eqn_leq ltnNge leq_addl.
Qed.

Lemma stopping_once e : once (stopping e).
Proof.
move=> x h [|r rs] c /=; first by move=> _ /(_ erefl).
by rewrite /stopping; case: (choose x h).
Qed.

Definition score (e : Event) h x (rho : 'End(V x)) (rs : list Route) :=
  match path rs h x with
  | Some b => if e (target b) (answer b) then \Tr (visible b rho) else 0
  | None => 0
  end.

Definition weight x (a : Action x) (rho : 'End(V x)) r :=
  if respond a r is Some b then \Tr (visible b rho) else 0.

Hypothesis instrument : forall x (a : Action x) rho,
  rho \is psdlf -> Fits (\Tr rho) (weight a rho).

Definition split_head (rs : list Route) :=
  if rs is r :: tail then Some (r, tail) else None.

Lemma head_injective : PartialInjection split_head.
Proof.
by move=> [|r rs] [|t ts] p //= [ <-] [ -> ->].
Qed.

Lemma fits_eq (A : choiceType) b (f g : A -> hermitian.C) :
  Fits b f -> f =1 g -> Fits b g.
Proof.
move=> F E; apply: (@CQMass.fits_shrink _ _ _ _ F)=> i.
by rewrite -E (F.1 i) lexx.
Qed.

Definition cutoff n (f : list Route -> hermitian.C) rs :=
  if (size rs <= n)%N then f rs else 0.

Lemma cutoff_bound e : once e -> forall n h x (rho : 'End(V x)),
  rho \is psdlf -> Fits (\Tr rho) (cutoff n (@score e h x rho)).
Proof.
move=> A; elim=> [|n IH] h x rho P; have T := psdlf_trlf P.
- apply: (@fits_eq _ _ _ _ (@CQMass.fits_point _ _ ([] : list Route)
    (if e x h then \Tr rho else 0) _ _)).
  + by case: (e x h)=> //; exact: lexx.
  + by case: (e x h)=> //; exact: lexx.
  by case=> [|r rs] //=; rewrite /cutoff /score /= id_soE.
case E: (e x h).
- apply: (@fits_eq _ _ _ _ (@CQMass.fits_point _ _ ([] : list Route) _ T (lexx _))).
  case=> [|r rs]; first by rewrite /cutoff /score /= id_soE E.
  rewrite /cutoff /score; case: ifP=> // _.
  case C: (path _ _ _)=> [c|] //.
  by rewrite (A x h (r :: rs) c E (ltac:(discriminate)) C).
case C: (choose x h)=> [a|].
- pose next r rs := match respond a r with
  | None => 0
  | Some b => cutoff n (@score e (answer b :: h) (target b) (visible b rho)) rs
  end.
  have B r : Fits (weight a rho r) (next r).
    rewrite /weight /next; case: (respond a r)=> [b|].
    + apply: IH; exact: cp_psdP P.
    exact: CQMass.fits_zero (lexx _).
  have F := @CQMass.fits_product _ _ _ _ _ (@instrument _ a rho P) B.
  apply: (@fits_eq _ _ _ _ (@CQMass.fits_pull _ _ _ _ _ head_injective F)).
  case=> [|r rs]; first by rewrite /cutoff /score /= E.
  rewrite /pull /split_head /next /cutoff /score /= C /=.
  case: (respond a r)=> [b|] /=; last by case: ifP.
  rewrite ltnS; case: ifP=> // _; case: (path rs _ _)=> [c|] //=.
  by rewrite comp_soE.
apply: (@fits_eq _ _ _ _ (@CQMass.fits_zero _ _ T)).
case=> [|r rs]; first by rewrite /cutoff /score /= E.
by rewrite /cutoff /score /= C /=; case: ifP.
Qed.

Fixpoint max_length (rss : list (list Route)) :=
  if rss is rs :: tail then maxn (size rs) (max_length tail) else 0%N.

Lemma length_le rss rs : rs \in rss -> (size rs <= max_length rss)%N.
Proof.
elim: rss=> [|t ts IH] //=; rewrite seq.in_cons; move/orP=> [/eqP ->|/IH L].
- exact: leq_maxl.
exact: leq_trans L (leq_maxr _ _).
Qed.

Theorem score_bound e h x (rho : 'End(V x)) :
  once e -> rho \is psdlf -> Fits (\Tr rho) (@score e h x rho).
Proof.
move=> E P; have F n := @cutoff_bound e E n h x rho P.
split=> [rs|J].
- by have := (F (size rs)).1 rs; rewrite /cutoff leqnn.
have B := (F (max_length (enum_fset J))).2 J.
apply: (le_trans _ B); rewrite /psum.
apply: ler_sum=> i _.
by rewrite /cutoff (@length_le (enum_fset J) (val i) (valP i)) lexx.
Qed.

Lemma reduced_positive x (rho : 'End(joint x)) :
  rho \is psdlf -> reduce x rho \is psdlf.
Proof.
rewrite /reduce !psdlf_h2mx ptracef2_h2mx=> P.
apply: MxLownerOrder.ptrace2_psd; exact: (formV_psdmx (@thmxU _ _ (joint x)) P).
Qed.

Definition contribution d e (p : (X * list Route) * Z) y :=
  output e y p.1.2 [] (@encode p.1.1 p.2 (density d p.1.1 p.2)).

Lemma contribution_positive d e p y : contribution d e p y \is psdlf.
Proof.
case: p=> [[x rs] z]; rewrite /contribution /= output_reduced /effect.
case: (path _ _ _)=> [b|]; last exact: is_psdlf.
case: ifP=> _; last exact: is_psdlf.
rewrite /block; case: boolp.pselect=> [E|_]; last exact: is_psdlf.
subst y; simpl; apply: cp_psdP; exact: reduced_positive (positive _ _ _).
Qed.

Definition mass d e (p : (X * list Route) * Z) :=
  @score e [] p.1.1 (reduce p.1.1 (density d p.1.1 p.2)) p.1.2.

Lemma mass_bound d e : once e -> Fits 1 (mass d e).
Proof.
move=> E.
pose f (p : X * Z) := @score e [] p.1 (reduce p.1 (density d p.1 p.2)).
have B p : Fits (\Tr (density d p.1 p.2)) (f p).
  rewrite trlf_ptrace2f; apply: score_bound=> //.
  exact: reduced_positive (positive _ _ _).
have F := @CQMass.fits_product _ _ _ _ _ (bounded d) B.
pose perm (p : (X * list Route) * Z) := Some ((p.1.1, p.2), p.1.2).
have P : PartialInjection perm.
  by move=> [[x rs] z] [[y ts] w] p /= [ <-] [ -> -> ->].
exact: (@CQMass.fits_pull _ _ _ perm _ P F).
Qed.

Lemma block_trace x y (rho : 'End(V x)) :
  \Tr (block x y rho) = if y == x then \Tr rho else 0.
Proof.
rewrite /block; case: boolp.pselect=> [E|N]; first by subst y; rewrite eqxx.
by rewrite linear0 eq_sym (introF eqP N).
Qed.

Lemma contribution_bound d e p :
  Fits (mass d e p) (fun y => \Tr (contribution d e p y)).
Proof.
case: p=> [[x rs] z]; rewrite /mass /contribution /=.
suff B : Fits (@score e [] x (reduce x (density d x z)) rs)
  (fun y => \Tr (@effect e y rs [] x (reduce x (density d x z)))).
  apply: (@fits_eq _ _ _ _ B)=> y; by rewrite output_reduced.
rewrite /score /effect; case: (path rs [] x)=> [b|].
- case: (e (target b) (answer b)).
  + have P := cp_psdP (visible b) (@reduced_positive x _ (positive d x z)).
    have T := psdlf_trlf P.
    apply: (@fits_eq _ _ _ _ (@CQMass.fits_point _ _ (target b) _ T (lexx _))).
    by move=> y; rewrite block_trace.
  apply: (@fits_eq _ _ _ _ (@CQMass.fits_zero X _ (lexx _))).
  by move=> y; rewrite linear0.
apply: (@fits_eq _ _ _ _ (@CQMass.fits_zero X _ (lexx _))).
by move=> y; rewrite linear0.
Qed.

Definition traces d e (p : ((X * list Route) * Z) * X) :=
  \Tr (contribution d e p.1 p.2).

Lemma traces_bound d e : once e -> Fits 1 (traces d e).
Proof.
move=> E.
exact: (@CQMass.fits_product _ _ _ _ _ (@mass_bound d e E) (contribution_bound d e)).
Qed.

Lemma output_summable d e y : once e ->
  summable (fun p => contribution d e p y).
Proof.
move=> E.
have P : PartialInjection (fun p : (X * list Route) * Z => Some (p, y)).
  by move=> u v p [ <-] [ ->].
have F := @CQMass.fits_pull _ _ _ _ _ P (@traces_bound d e E).
apply: cqstate.trace_bounded_summable.
- by move=> p; rewrite -psdlfE contribution_positive.
exact: F.2.
Qed.

Lemma observeE d e y : once e ->
  observe d e y = sum (fun p => contribution d e p y).
Proof.
move=> E; by rewrite (coupling.sum_curry (@output_summable d e y E)).
Qed.

Theorem probability_bound d e : once e -> 0 <= probability d e <= 1.
Proof.
move=> E; have [S B] := CQMass.fits_total (@traces_bound d e E).
rewrite (coupling.sum_curry_swap S) in B.
suff -> : probability d e = sum (fun y => sum (fun p => traces d e (p, y))) by [].
apply: cqstate.eq_sum=> y; rewrite (@observeE d e y E).
have L : linear (fun u : 'End(V y) => \Tr u) by move=> a u v; rewrite linearP.
exact: (cqstate.cvg_linearP_sum L (norm_bounded_cvg (@output_summable d e y E))).
Qed.

Corollary stopped_probability d es :
  0 <= probability d (stopping (countable_union es)) <= 1.
Proof.
apply: probability_bound; exact: stopping_once.
Qed.

Corollary finite_probability d n e :
  0 <= probability d (at_round n e) <= 1.
Proof.
apply: probability_bound; exact: round_once.
Qed.

End Interaction.

(* Finite call trees form the fragment without observer operations.
   The tree reads answers in chronological order. The adaptive history
   stores the most recent answer first. *)
Section Trees.
Variables (X : choiceType) (I : Interface) (theta : Completion I).
Variable A : Access theta.
Variable public : PrivateIndex.Branch -> X.

Fixpoint residual (t : Strategy theta) (h : list Value) : Strategy theta :=
  match h with
  | [] => t
  | v :: tail =>
    match residual t tail with
    | Stop => @Stop I theta
    | Ask _ k => k v
    end
  end.

Definition tree_choice t x h : option (Action Empty_set (fun _ : X => A) x) :=
  match residual t h with
  | Stop => None
  | Ask q _ =>
    match boolp.pselect (A q) with
    | left P => Some (@Call X I theta _ (fun _ => A) x q P)
    | right _ => None
    end
  end.

Definition no_observer (o : Empty_set) : Route -> PrivateIndex.Branch ->
    option (PrivateIndex.Branch * Value) := match o with end.

Definition finish t (b : PrivateIndex.Branch * list Value) :=
  match residual t b.2 with
  | Stop => Some (b.1, List.rev b.2)
  | Ask _ _ => None
  end.

Lemma run_tree t rs h s :
  permitted A (residual t h) ->
  bind (run no_observer (tree_choice t) public rs h s) (finish t) =
  option_map (fun b => (b.1, List.rev h ++ b.2)) (interact (residual t h) s rs).
Proof.
elim: rs h s=> [|r tail IH] h s /=.
- rewrite /finish /=; case: (residual t h)=> [|q k] //=.
  by rewrite List.app_nil_r.
rewrite /tree_choice; case E: (residual t h)=> [|q k] //= [Q K].
case: boolp.pselect=> [P|N]; last by exfalso; exact: N Q.
simpl; case: (step q r s)=> [[u v]|] //=.
have R : residual t (v :: h) = k v by rewrite /= E.
rewrite (IH (v :: h) u) ?R //=.
case: (interact (k v) u tail)=> [[p a]|] //=.
by rewrite -List.app_assoc.
Qed.

Theorem interactE t rs s : permitted A t ->
  bind (run no_observer (tree_choice t) public rs [] s) (finish t) =
  interact t s rs.
Proof.
move=> P; rewrite (@run_tree t rs [] s P) /=.
by case: (interact _ _ _)=> [[u h]|].
Qed.

Lemma permitted_residual t h : permitted A t -> permitted A (residual t h).
Proof.
move=> P; elim: h=> [|v h IH] //=.
by case: (residual t h) IH=> [|q k] //= [_ K].
Qed.

Definition history (record : list Value) : Event X :=
  fun _ h => if boolp.pselect (List.rev h = record) then true else false.

Definition result_at (K : chsType) (view : PrivateIndex.Branch -> 'End(K))
    (record : list Value) (b : option (PrivateIndex.Branch * list Value)) :=
  match b with
  | None => 0
  | Some (u, h) => if boolp.pselect (h = record) then view u else 0
  end.

Lemma output_tree (V : X -> chsType)
    (inspect : forall y, PrivateIndex.Branch -> 'End(V y)) t rs s record y :
  permitted A t ->
  output no_observer (tree_choice t) public inspect
    (stopping (tree_choice t) (history record)) y rs [] s =
  result_at (inspect y) record (interact t s rs).
Proof.
move=> P; rewrite -(@interactE t rs s P) /output.
case: (run _ _ _ _ _ _)=> [[u h]|] //=.
have R := @permitted_residual t h P.
rewrite /finish /= /stopping /tree_choice /history.
case: (residual t h) R=> [|q k] /=.
- by case: boolp.pselect.
by move=> [Q _]; case: boolp.pselect=> // N; exfalso; exact: N Q.
Qed.

(* The original observation takes the whole default public store.
   Other choices of inspect can also hide selected classical cells. *)
Theorem observationE t s record target y : permitted A t ->
  PrivateServices.observation t s record target =
  sum (fun rs => @output X (fun _ => CQState.Space target) I theta Empty_set
    (fun _ => A) no_observer (tree_choice t) public
    (fun _ u => CQState.state_at target (PrivateIndex.hide u))
    (stopping (tree_choice t) (history record)) y rs [] s).
Proof.
move=> P; apply: cqstate.eq_sum=> rs.
rewrite (@output_tree _ _ t rs s record y P).
by case: (interact _ _ _)=> [[u h]|] //=; case: boolp.pselect.
Qed.

Variables (V : X -> chsType) (Z : choiceType) (H : chsType).
Variable joint : forall x, V x ⊗ H.
Variable encode : forall x, Z -> 'End(joint x) -> PrivateIndex.Branch.
Variable inspect : forall y, PrivateIndex.Branch -> 'End(V y).

Definition tree_observation (d : Mixture Z joint) (t : Strategy theta) record y :=
  sum (fun p : X * list Route => sum (fun z =>
    result_at (inspect y) record
      (interact t (@encode p.1 z (density d p.1 z)) p.2))).

Lemma tree_observationE d t record y : permitted A t ->
  tree_observation d t record y =
  observe no_observer (tree_choice t) encode public inspect d
    (stopping (tree_choice t) (history record)) y.
Proof.
move=> P; apply: cqstate.eq_sum=> p; apply: cqstate.eq_sum=> z.
by rewrite (@output_tree V inspect t _ _ _ _ P).
Qed.

Hypothesis public_encode : forall x z rho, public (@encode x z rho) = x.
Hypothesis inspect_encode : forall x z rho y,
  inspect y (@encode x z rho) = @block X V x y (@reduce X H V joint x rho).

Variable reply : forall x, Request theta -> Route -> option (Outcome V Value x).
Hypothesis local_call : forall q, A q -> forall x r z rho,
  realizes encode rho (reply x q r) (step q r (@encode x z rho)).

Definition tree_reply x (a : Action Empty_set (fun _ : X => A) x) :=
  match a with
  | Call q _ => reply x q
  | Observe o => match o with end
  end.

Theorem tree_indistinguishable d f :
  (forall x, hide d x = hide f x) ->
  forall t, permitted A t -> forall record y,
  tree_observation d t record y = tree_observation f t record y.
Proof.
move=> J t P record y; rewrite !tree_observationE //.
apply: (@indistinguishable X Z H V joint I theta Empty_set (fun _ => A)
  no_observer (tree_choice t) encode public inspect public_encode inspect_encode
  tree_reply _ d f J).
by move=> x [q Q|[]] r z rho; exact: local_call.
Qed.

End Trees.

(**md
In the CQ formulation internal route numbers have no public significance.
The public label now includes the transcript. After each authorized action
we first aggregate the actual routes with the same full output (y,w).
Only the sum over hidden outputs w must be independent of the hidden input.
*)
Section PublicKernel.
Variables (X Z : choiceType) (H : chsType) (V : X -> chsType).
Variable joint : forall x, V x ⊗ H.
Variables (I : Interface) (theta : Completion I) (O : Type).
Variable allowed : X -> Request theta -> Prop.
Variable observer : O -> Route -> PrivateIndex.Branch ->
  option (PrivateIndex.Branch * Value).

Variable encode : forall x, Z -> 'End(joint x) -> PrivateIndex.Branch.

(* Decode against the previous visible record and the action. This lets
   the observer append the answer without storing a transcript in the module. *)
Variable read : forall x, Action O allowed x -> forall y,
  Z -> PrivateIndex.Branch -> Value -> 'End(joint y).

(* The public label includes the return transcript and observer control. *)
Definition labels := @Kernels.Idx (Choice.clone (X * Z)%type _)
  (fun p => joint p.1).

Definition returned x (a : Action O allowed x) z rho (q : X * Z) :=
  sum (fun r =>
    match act observer a r (@encode x z rho) with
    | Some (s, v) => read a q.1 q.2 s v
    | None => 0
    end).

Variable branch : forall x, Action O allowed x -> Z -> forall y,
  Z -> 'CP(V x, V y).

Hypothesis factor : forall x (a : Action O allowed x) z rho y w,
  returned a z rho (y, w) =
  extend_local (joint x) (joint y) (branch a z y w) rho.

Hypothesis contract : forall x (a : Action O allowed x) z rho, rho \is psdlf ->
  Kernels.trace_bound (fun q => \Tr (returned a z rho q)) (\Tr rho).

Variable public_map : forall x, Action O allowed x -> forall y, 'SO(V x, V y).
Hypothesis public_response : forall x (a : Action O allowed x) z y rho,
  sum (fun w => branch a z y w rho) = public_map a y rho.

(* None makes a stopped configuration absorbing. *)
Variable policy : forall x, option (Action O allowed x).

Definition operation (p q : X * Z) : 'SO(joint p.1, joint q.1) :=
  match policy p.1 with
  | None => Kernels.identity labels p q
  | Some a => extend_local (joint p.1) (joint q.1) (branch a p.2 q.1 q.2)
  end.

Definition transition : Kernels.Kernel labels labels.
Proof.
refine (@Kernels.Pack labels labels operation _ _).
- move=> [x z] [y w]; rewrite /operation /=.
  case: (policy x)=> [a|]; last exact (@Kernels.positive labels labels
    (Kernels.identity labels) (x, z) (y, w)).
  apply: cpmap_tens; exact: is_cpmap.
move=> [x z] rho P A; rewrite /operation /=.
case: (policy x)=> [a|]; last exact (@Kernels.contract labels labels
  (Kernels.identity labels) (x, z) rho P A).
apply: (le_trans _ (@contract x a z rho P A)).
rewrite /psum; apply: ler_sum=> [[ [y w] F]] _ /=.
by rewrite factor lexx.
Defined.

Definition project (d : Kernels.State labels) x :=
  @reduce X H V joint x (sum (fun z => (d (x, z) : 'End(joint x)))).

Definition slice (d : Kernels.State labels) y (p : (X * Z) * Z) : 'End(joint y) :=
  transition p.1 (y, p.2) (d p.1).

Lemma slice_summable d y : summable (slice d y).
Proof.
have B : Fits 1 (fun p : X * Z => \Tr (d p)).
  split; last exact (@Kernels.normal labels d).
  move=> p; exact: psdlf_trlf (@Kernels.psd labels d p).
pose f (p : X * Z) w := \Tr (slice d y (p, w)).
have F p : Fits (\Tr (d p)) (f p).
  have P : PartialInjection (fun w : Z => Some (y, w)) by move=> u v q [ <-] [ ->].
  have C : Fits (\Tr (d p))
    (fun q : X * Z => \Tr (transition p q (d p))).
    split; last exact (@Kernels.contract labels labels transition p _
      (@Kernels.psd labels d p)).
    move=> q; exact: psdlf_trlf (@Kernels.image_psd labels labels transition d q p).
  exact: (@CQMass.fits_pull _ Z _ (fun w => Some (y, w)) _ P C).
have M := @CQMass.fits_product _ _ _ _ _ B F.
apply: cqstate.trace_bounded_summable; last exact: M.2.
move=> p; rewrite -psdlfE.
exact (@Kernels.image_psd labels labels transition d (y, p.2) p.1).
Qed.

Definition public_step x y (rho : 'End(V x)) : 'End(V y) :=
  match policy x with
  | Some a => public_map a y rho
  | None => @block X V x y rho
  end.

Lemma public_linear x y : linear (@public_step x y).
Proof.
rewrite /public_step; case: (policy x)=> [a|]; last exact: block_linear.
by move=> k u v; rewrite linearP.
Qed.

Lemma reduce_linear x : linear (@reduce X H V joint x).
Proof.
by move=> k u v; rewrite /reduce linearP.
Qed.

Lemma still_visible x y z (rho : 'End(joint x)) :
  sum (fun w => @reduce X H V joint y (Kernels.identity labels (x, z) (y, w) rho)) =
  @block X V x y (@reduce X H V joint x rho).
Proof.
rewrite /block; case: boolp.pselect=> [E|N].
- subst y; rewrite (fin_supp_sum (S := [fset z]%fset)).
  + move=> w; rewrite inE=> D.
    have W : (x, w) != (x, z) by rewrite xpair_eqE eqxx.
    by rewrite /Kernels.identity /= Kernels.point_other // soE /reduce linear0.
  by rewrite psum1 /Kernels.identity /= Kernels.point_same id_soE.
rewrite -(@summable_sum_cst0 Z _).
apply: cqstate.eq_sum=> w.
have W : (y, w) != (x, z) by rewrite xpair_eqE eq_sym (introF eqP N).
by rewrite /Kernels.identity /= Kernels.point_other // soE /reduce linear0.
Qed.

Lemma slice_visible d y x z :
  @reduce X H V joint y (sum (fun w => slice d y ((x, z), w))) =
  @public_step x y (@reduce X H V joint x (d (x, z))).
Proof.
have S := (coupling.summable_curry (slice_summable d y)).1 (x, z).
rewrite (cqstate.cvg_linearP_sum (@reduce_linear y) (norm_bounded_cvg S)).
rewrite /slice /transition /= /operation /public_step /=.
case: (policy x)=> [a|]; last exact: still_visible.
rewrite -(@public_response x a z y _).
apply: cqstate.eq_sum=> w.
exact: local_reduced.
Qed.

Definition as_mixture (d : Kernels.State labels) : Mixture Z joint.
Proof.
refine (@Mixed X Z H V joint (fun x z => d (x, z)) _ _).
- move=> x z; exact (@Kernels.psd labels d (x, z)).
have B : Fits 1 (fun p : X * Z => \Tr (d p)).
  split; last exact (@Kernels.normal labels d).
  move=> p; exact: psdlf_trlf (@Kernels.psd labels d p).
apply: (@fits_eq _ _ _ _ B); by case.
Defined.

Theorem project_transition (d : Kernels.State labels) y :
  project (Kernels.action transition d) y =
  sum (fun x => @public_step x y (project d x)).
Proof.
have S := slice_summable d y.
have T := (coupling.summable_curry S).2.
have [U W] := coupling.summable_curry T.
change (@reduce X H V joint y
  (sum (fun w => sum (fun p => slice d y (p, w)))) =
  sum (fun x => @public_step x y (project d x))).
rewrite -(coupling.sum_curry_swap S) (coupling.sum_curry S) (coupling.sum_curry T).
rewrite (cqstate.cvg_linearP_sum (@reduce_linear y) (norm_bounded_cvg W)).
apply: cqstate.eq_sum=> x /=.
rewrite (cqstate.cvg_linearP_sum (@reduce_linear y) (norm_bounded_cvg (U x))).
have L : linear (fun u => @public_step x y (@reduce X H V joint x u)).
  move=> k u v; rewrite /reduce linearP.
  exact: (@public_linear x y k _ _).
rewrite /project (cqstate.cvg_linearP_sum L
  (norm_bounded_cvg (row_summable (as_mixture d) x))).
apply: cqstate.eq_sum=> z; exact: slice_visible.
Qed.

(* The concrete one-step update uses the return branches of act in the
   same completion. The initial CQ state includes every hidden block. *)
Theorem transitionE (d : Kernels.State labels) y w :
  Kernels.action transition d (y, w) =
  sum (fun p : X * Z =>
    match policy p.1 with
    | Some a => returned a p.2 (d p) (y, w)
    | None => (Kernels.identity labels p (y, w) (d p) : 'End(joint y))
    end).
Proof.
apply: cqstate.eq_sum=> [[x z]].
rewrite /Kernels.image /transition /= /operation /=.
by case: (policy x)=> [a|] //; rewrite factor.
Qed.

Fixpoint rounds n (d : Kernels.State labels) :=
  if n is S k then Kernels.action transition (rounds k d) else d.

Theorem finite_records d f :
  (forall x, project d x = project f x) ->
  forall n y, project (rounds n d) y = project (rounds n f) y.
Proof.
move=> E; elim=> [|n IH] y //=.
rewrite !project_transition.
by apply: cqstate.eq_sum=> x; rewrite IH.
Qed.

Definition stopped (event : X -> bool) x :=
  if policy x is None then event x else false.

Definition portion (d : Kernels.State labels) event (p : X * Z) :=
  if stopped event p.1 then \Tr (d p) else 0.

Lemma portion_bound d event : Fits 1 (portion d event).
Proof.
have F : Fits 1 (fun p : X * Z => \Tr (d p)).
  split; last exact (@Kernels.normal labels d).
  move=> p; exact: psdlf_trlf (@Kernels.psd labels d p).
apply: (@CQMass.fits_shrink _ _ _ _ F)=> p.
by rewrite /portion; case: (stopped _ _); rewrite (F.1 p) lexx.
Qed.

Lemma portionE d event :
  sum (portion d event) =
  sum (fun x => if stopped event x then \Tr (project d x) else 0).
Proof.
have [S _] := CQMass.fits_total (portion_bound d event).
rewrite (coupling.sum_curry S); apply: cqstate.eq_sum=> x.
rewrite /portion /=; case: (stopped event x); last exact: summable_sum_cst0.
rewrite /project /reduce -trlf_ptrace2f.
have L : linear (fun u : 'End(joint x) => \Tr u) by move=> k u v; rewrite linearP.
symmetry; exact: (cqstate.cvg_linearP_sum L (norm_bounded_cvg
  (row_summable (as_mixture d) x))).
Qed.

Lemma stopped_mass (d : Kernels.State labels) x z : policy x = None ->
  \Tr (d (x, z)) <= \Tr (Kernels.action transition d (x, z)).
Proof.
move=> E.
pose f := Kernels.image transition d (x, z).
pose u A := \Tr (psum f A).
have S := @Kernels.image_sum labels labels transition d (x, z).
have C : cvg (u A @[A --> totally])%classic.
  apply: linear_is_cvg; exact: norm_bounded_cvg S.
have M : {homo u : A B / (A `<=` B)%fset >-> A <= B}.
  move=> A B L; rewrite /u /psum !linear_sum /=.
  apply: (@psum_ler _ _ (fun p => \Tr (f p)))=> // p _.
  exact: psdlf_trlf (@Kernels.image_psd labels labels transition d (x, z) p).
have B := etnondecreasing_fset_cvg_le M C [fset (x, z)]%fset.
rewrite /u psum1 (linear_lim _ (norm_bounded_cvg S)) in B.
move: B; rewrite {1}/f {1}/Kernels.image /transition /= /operation /= E.
by rewrite /Kernels.identity /= Kernels.point_same id_soE.
Qed.

Definition cumulative d event n := sum (portion (rounds n d) event).

Lemma cumulative_monotone d event : nondecreasing_seq (cumulative d event).
Proof.
apply/nondecreasing_seqP=> n.
have U := portion_bound (rounds n d) event.
have V' := portion_bound (rounds n.+1 d) event.
have A := norm_bounded_cvg (CQMass.fits_total U).1.
have B := norm_bounded_cvg (CQMass.fits_total V').1.
rewrite /cumulative /sum.
apply: (@etlim_le _ _ _ _ _ _ _ A)=> J.
apply: (le_trans (y := psum (portion (rounds n.+1 d) event) J)).
- rewrite /psum; apply: ler_sum=> [[ [x z] P]] _ /=.
  rewrite /portion /stopped /=.
  case E: (policy x)=> [a|]; first exact: lexx.
  case: (event x); last exact: lexx.
  exact: (@stopped_mass (rounds n d) x z E).
apply: etnondecreasing_fset_cvg_le; last exact B.
move=> K L KL; apply: psum_ler; last exact KL.
move=> i _; exact: V'.1.
Qed.

Definition stopping_probability d event := limn (cumulative d event).

Lemma cumulative_converges d event : cvgn (cumulative d event).
Proof.
apply: (cnondecreasing_is_cvgn (M := 1)); first exact: cumulative_monotone.
move=> n; exact: (andP (CQMass.fits_total (portion_bound (rounds n d) event)).2).2.
Qed.

Theorem stopping_bound d event : 0 <= stopping_probability d event <= 1.
Proof.
apply/andP; split; rewrite /stopping_probability.
- apply: etlim_ge; first exact: cumulative_converges.
  move=> n; exact: (andP (CQMass.fits_total (portion_bound (rounds n d) event)).2).1.
apply: etlim_le; first exact: cumulative_converges.
move=> n; exact: (andP (CQMass.fits_total (portion_bound (rounds n d) event)).2).2.
Qed.

Theorem stopping_records d f (events : nat -> X -> bool) :
  (forall x, project d x = project f x) ->
  let union x := if boolp.pselect (exists n, events n x) then true else false in
  stopping_probability d union = stopping_probability f union.
Proof.
move=> E union; rewrite /stopping_probability; apply: eq_lim=> n.
rewrite /cumulative !portionE; apply: cqstate.eq_sum=> x.
by rewrite (@finite_records d f E).
Qed.

End PublicKernel.
End Adaptive.

Unset Implicit Arguments.

Module Programs.
Definition initialize cells L := option_map pack (DefaultMemory.initialize cells L).

Definition admissible_input p args views (s : Branch) : Prop :=
  partial s /\ FiniteStore.finite_state (hide s) /\
  TypedSemantics.Compatible p args views (hide s).

Definition execute G c (_ : TypedSemantics.WellFormed G c) r s :=
  option_map pack (DefaultSemantics.run_command r (TypedSemantics.direction G) c (unpack s)).

Definition command G c (_ : TypedSemantics.WellFormed G c) s :=
  DefaultSemantics.command_block (TypedSemantics.direction G) c (unpack s).

Definition run p (_ : ProcWF p) r args views s :=
  option_map (fun b => (pack (fst b), snd b))
    (DefaultSemantics.run_route r p args views (unpack s)).

Definition procedure p (_ : ProcWF p) args views s :=
  DefaultSemantics.procedure_block p args views (unpack s).

Definition member M (W : ModuleWF M) p (O : Own M p) :=
  procedure p (module_wf_member M p W (proj1 O)).

Definition event_map p (_ : ProcWF p) args views s :=
  DefaultSemantics.event_denotation p args views (unpack s).

Definition probability p (_ : ProcWF p) args views s :=
  DefaultSemantics.event_probability p args views (unpack s).

(* Public programs use the simultaneous least fixed point on the native
   state. Its extension acts as the identity on every private register. *)
Theorem command_lfp G c W s y :
  command G c W s y =
  DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum (unpack s)))
    (NativeSemantics.D NativeSemantics.solution (TypedSemantics.direction G) c
      (DefaultMemory.metadata (unpack s)) y).
Proof.
by rewrite NativeSemantics.command_denotation.
Qed.

Theorem procedure_lfp p W args views s y v :
  procedure p W args views s y v =
  DefaultChannel.lift (QuantumReserve.blocks (DefaultMemory.private_quantum (unpack s)))
    (NativeSemantics.operator NativeSemantics.solution p args views
      (DefaultMemory.metadata (unpack s)) y v).
Proof.
by rewrite NativeSemantics.procedure_denotation.
Qed.

Theorem execute_hide G c W r s :
  option_map hide (execute G c W r s) = TypedSemantics.execute G c W r (hide s).
Proof.
unfold execute, TypedSemantics.execute, hide.
rewrite <- DefaultSemantics.command_observation.
destruct (DefaultSemantics.run_command _ _ _ _) as [t|]; cbn [option_map].
- now rewrite unpack_pack.
- reflexivity.
Qed.

Theorem run_hide p W r args views s :
  option_map (fun b => (hide (fst b), snd b)) (run p W r args views s) =
  TypedSemantics.run p W r args views (hide s).
Proof.
unfold run, TypedSemantics.run, hide.
rewrite <- DefaultSemantics.route_observation.
destruct (DefaultSemantics.run_route _ _ _ _ _) as [[t v]|]; cbn [option_map fst snd].
- now rewrite unpack_pack.
- reflexivity.
Qed.

Theorem probability_hide p W args views s event :
  probability p W args views s event =
  TypedSemantics.event p W args views (hide s) event.
Proof.
unfold probability, TypedSemantics.event, hide.
rewrite CQProbability.procedure_probabilityE.
apply DefaultSemantics.event_probability_execution.
Qed.

Theorem probability_provide M nc nq p W args views s event :
  probability p W args views (provide M nc nq s) event = probability p W args views s event.
Proof.
by rewrite !probability_hide hide_provide.
Qed.

Theorem trace_formula p W args views s event :
  probability p W args views s event =
  \Tr (event_map p W args views s event (QuantumReserve.joint
    (DefaultMemory.private_quantum (unpack s)))).
Proof.
apply DefaultSemantics.operational_denotational.
Qed.

Theorem event_bound p W args views s event :
  partial s -> 0 <= probability p W args views s event <= \Tr (projT2 s).
Proof.
rewrite /probability DefaultSemantics.event_probability_execution.
case: s=> [[[eta L j h] [g l] b] rho] [P T].
have V := @QuantumReserve.reduce_positive h (layout_type L) rho P.
have B := @procedure_event_mass CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
  p args views (DefaultMemory.observe (unpack
    (existT _ (At (Interpret eta L j h) (Store g l) b) rho))) event V.
move: B.2.
rewrite /mass /DefaultMemory.observe /weight /=.
by rewrite QuantumReserve.reduce_trace.
Qed.

(* Proofs of well-formedness do not select branches or probabilities. *)
Theorem fixed_code p (W W' : ProcWF p) r args views s :
  run p W r args views s = run p W' r args views s.
Proof.
reflexivity.
Qed.
End Programs.

Local Lemma empty_layout : projT1 empty_store = [].
Proof.
reflexivity.
Qed.

Local Lemma release_empty : release_to [] empty_store = Some empty_store.
Proof.
reflexivity.
Qed.

(* The client invokes the fixed Backup and the supplied Counter. *)
Module ClientExecution.
Definition empty_globals : GlobalsStore := fun _ _ => None.

Definition start := MkState empty_globals [] empty_qenv empty_store 0.

Definition client_route :=
  ThenDo Atomic (ThenDo Atomic
    (ThenDo (Nested Atomic)
      (ThenDo (Nested Atomic)
        (ThenDo (Nested Atomic) (ThenDo (Nested Atomic) Atomic))))).

Lemma client_well_formed : ProcWF (client_main MainCounter).
Proof.
eapply module_wf_member; [exact concrete_client_wf|now left].
Qed.

Theorem client_returns_thirteen :
  exists t,
    run_proc client_route (client_main MainCounter) [] [] start = Some (t, Box 13%nat) /\
    globals t "Client" "runs" = Some (Box 1%nat) /\
    globals t "Backup" "count" = Some (Box 10%nat) /\
    globals t "Counter" "count" = Some (Box 13%nat) /\
    locals t = [] /\ references t = empty_qenv /\ heap t = empty_store /\ fresh_id t = 0.
Proof.
eexists; split.
- repeat (progress (try unfold return_to; cbn -[as_type empty_store release_to];
    rewrite ?as_type_box ?empty_layout ?release_empty)).
  reflexivity.
- repeat split; reflexivity.
Qed.

(* This syntactic fragment determines the shape of every successful route.
   The certificate makes no assumption that the command has a return. *)
Inductive Shape : Cmd -> Route -> Prop :=
| Skip : Shape CSkip Atomic
| Assign d e : Shape (CAssign d e) Atomic
| Declare d e : Shape (CDeclare d e) Atomic
| Sequence a b r u : Shape a r -> Shape b u -> Shape (CSeq a b) (ThenDo r u)
| Call d p es rs r : Shape (proc_body p) r -> Shape (CCall d p es rs) (Nested r).

Lemma unique_shape c r :
  Shape c r -> forall j o s t, eval_route j o c s = Some t -> j = r.
Proof.
intro D; induction D; intros j o s t H; destruct j as [|i|j|j k];
  cbn [eval_route] in H; try discriminate; try reflexivity.
- destruct (eval_route j o a s) as [m|] eqn:E; cbn [bind] in H; try discriminate.
  rewrite (IHD1 _ _ _ _ E) (IHD2 _ _ _ _ H); reflexivity.
- destruct (values_of o s es) as [args|]; cbn [bind] in H; try discriminate.
  destruct (checked_registers (references s) rs) as [vs|]; cbn [bind] in H; try discriminate.
  destruct (enter_proc p args vs s) as [begin|]; cbn [bind] in H; try discriminate.
  destruct (eval_route j (owner_name p) (proc_body p) begin) eqn:E;
    cbn [bind] in H; try discriminate.
  now rewrite (IHD _ _ _ _ E).
Qed.

Example client_shape : Shape (proc_body (client_main MainCounter)) client_route.
Proof.
repeat constructor.
Qed.

Lemma only_client_route j : j <> client_route ->
  run_proc j (client_main MainCounter) [] [] start = None.
Proof.
intro N; unfold run_proc.
destruct (enter_proc (client_main MainCounter) [] [] start) as [begin|]; [|reflexivity].
cbn [bind].
destruct (eval_route j (owner_name (client_main MainCounter))
  (proc_body (client_main MainCounter)) begin) eqn:E; [|reflexivity].
exfalso; exact (N (unique_shape _ _ client_shape _ _ _ _ E)).
Qed.

Definition returns_thirteen v :=
  match as_type nat v with Some n => PeanoNat.Nat.eqb n 13%nat | None => false end.

Lemma return_mass (t : State) (result : option (State * Value)) :
  result = Some (t, Box 13%nat) -> heap t = empty_store ->
  Execution.observed (fun pair =>
    if returns_thirteen (snd pair) then weight (heap (fst pair)) else 0) result = 1.
Proof.
intros -> Hheap; cbn [Execution.observed snd fst]; unfold returns_thirteen.
rewrite as_type_box Hheap.
exact (proj2 (@closed_start PhysicalInstance.subsystem_laws
  empty_globals [] start Logic.eq_refl)).
Qed.

Theorem client_probability_one :
  CQProbability.closed_probability (client_main MainCounter) empty_globals []
    returns_thirteen = 1.
Proof.
rewrite CQProbability.closed_probabilityE.
change (Execution.procedure_probability (client_main MainCounter) [] [] start
  returns_thirteen = 1).
unfold Execution.procedure_probability.
rewrite (@single_route_sum _ client_route _ _ only_client_route).
destruct client_returns_thirteen as [t [Hrun [_ [_ [_ [_ [_ [Hheap _]]]]]]]].
exact (return_mass t _ Hrun Hheap).
Qed.

End ClientExecution.

Module PrefixExamples.
Import Prefixes.

Definition empty := MkState (fun _ _ => None) [] empty_qenv empty_store 0.

Definition self_frame := Resume permission_self PIgnore (save empty).

Definition self_stack n :=
  Run (proc_body permission_self) :: repeat self_frame n ++ [Yield (save empty)].

(* No unrolling bound is fixed. The same procedure can occur at every level
   of an active stack, and no enclosing continuation needs to terminate. *)
Theorem self_prefix n :
  Prefix permission_self [] [] empty (At permission_self (self_stack n) empty).
Proof.
induction n.
- apply once; apply Enter; reflexivity.
- eapply Prefixes.append; [exact IHn|]; apply once.
  change (Step (At permission_self
    (Run (CCall PIgnore permission_self [] []) ::
      repeat self_frame n ++ [Yield (save empty)]) empty)
    (At permission_self (Run (proc_body permission_self) :: self_frame ::
      repeat self_frame n ++ [Yield (save empty)]) empty)).
  eapply Call with (args := []) (views := []); reflexivity.
Qed.

Lemma self_edges n :
  edges permission_self (self_stack n) = repeat (permission_self, permission_self) n.
Proof.
unfold self_stack; cbn [edges].
induction n; [reflexivity|].
cbn [repeat List.app self_frame edges]; now f_equal.
Qed.

Theorem self_positive n :
  Path permission_self permission_self (repeat (permission_self, permission_self) n).
Proof.
rewrite <- self_edges; eapply active_path; apply self_prefix.
Qed.

(* A direct restriction on A permits C. It does not license the target B
   reached inside C. Discarding the returned value still evaluates B.secret. *)
Definition before_secret :=
  At permission_b
    [Resume permission_c PIgnore (save empty);
      Resume permission_a PIgnore (save empty); Yield (save empty)] empty.

Lemma reach_secret : Prefix permission_a [] [] empty before_secret.
Proof.
unfold Prefix.
eapply Next; [apply Enter with (start := empty); reflexivity|].
change (Steps (At permission_a
  [Run (CCall PIgnore permission_c [] []); Yield (save empty)] empty) before_secret).
eapply Next; [eapply Call with (args := []) (views := []) (start := empty); reflexivity|].
change (Steps (At permission_c
  [Run (CCall PIgnore permission_b [] []); Resume permission_a PIgnore (save empty);
    Yield (save empty)] empty) before_secret).
eapply Next; [eapply Call with (args := []) (views := []) (start := empty); reflexivity|].
unfold before_secret; apply once; eapply Basic with (r := Atomic); reflexivity.
Qed.

Example secret_failure : Failed before_secret.
Proof.
intros y H; inversion H; subst.
match goal with
| E : typed_value _ _ _ _ = Some _ |- _ => discriminate E
end.
Qed.

Example secret_stack :
  Path permission_a permission_b [(permission_c, permission_b); (permission_a, permission_c)].
Proof.
exact (active_path _ _ _ _ _ _ _ reach_secret).
Qed.

Example direct_target_allowed : target_admits deny_b permission_c.
Proof.
eapply direct_targets with (S := selected [source_a]).
- exact secret_stack.
- exact permission_direct_pass.
- exists source_a; split; now left.
- now right; left.
Qed.

Example indirect_target_denied : ~ target_admits deny_b permission_b.
Proof.
intros [_ [H _]]; apply H; exists target_b; split; now left.
Qed.

Example self_wf : ProcWF permission_self.
Proof.
check_proc.
Qed.

Lemma self_body_none r s :
  eval_route r (owner_name permission_self) (proc_body permission_self) s = None.
Proof.
revert s; induction r as [|i|r IH|a IHa b IHb]; intro s; try reflexivity.
change (eval_route (Nested r) None (CCall PIgnore permission_self [] []) s = None).
cbn [eval_route values_of bind].
assert (Hviews : checked_registers (references s) [] = Some []) by reflexivity.
rewrite Hviews; cbn [bind].
destruct (enter_proc permission_self [] [] s) as [start|]; [|reflexivity].
cbn [bind]; rewrite IH; reflexivity.
Qed.

Theorem self_no_return r args views s :
  run_proc r permission_self args views s = None.
Proof.
unfold run_proc; destruct (enter_proc permission_self args views s); [|reflexivity].
cbn [bind]; rewrite self_body_none; reflexivity.
Qed.

Theorem self_no_completed_prefix args views s t v :
  ~ Prefix permission_self args views s (Returned t v).
Proof.
rewrite returned_iff; intros [r H]; rewrite self_no_return in H; discriminate.
Qed.

End PrefixExamples.

Theorem self_probability_zero args views s event :
  CQProbability.procedure_probability permission_self args views s event = 0.
Proof.
rewrite CQProbability.procedure_probabilityE.
unfold Execution.procedure_probability.
rewrite (@single_route_sum _ Atomic); last first.
- rewrite PrefixExamples.self_no_return; reflexivity.
- intros r _; apply PrefixExamples.self_no_return.
Qed.

(* A two-vertex call cycle.  The two actual procedures have distinct names
   and base cases.  The dynamic stack depth depends on the input. *)
Module RecursiveExamples.
Definition parity_body (base : bool) (other : Proc) : Cmd :=
  CSeq (CDeclare (declare "result" bool) (Some (ebool base)))
    (CIf (EApply (PeanoNat.Nat.eqb 0) (EVar "n")) CSkip
      (CCall (PVar "result") other [EApply PeanoNat.Nat.pred (EVar "n")] [])).

CoFixpoint parity (base : bool) : Proc :=
  ProcDef Classical None (if base then "even" else "odd")
    [declare "n" nat] [] bool
    (parity_body base (parity (negb base))) (EVar "result").

Definition even := parity true.

Definition odd := parity false.

Example even_calls_odd : calls (proc_body even) = [odd].
Proof.
reflexivity.
Qed.

Example odd_calls_even : calls (proc_body odd) = [even].
Proof.
reflexivity.
Qed.

Lemma parity_wf b : ProcWF (parity b).
Proof.
destruct b; check_proc.
Qed.

Fixpoint route n := match n with
  | O => ThenDo Atomic (Nested Atomic)
  | S k => ThenDo Atomic (Nested (Nested (route k)))
  end.

Fixpoint accepts n r := match n, r with
  | O, ThenDo Atomic (Nested Atomic) => true
  | S k, ThenDo Atomic (Nested (Nested t)) => accepts k t
  | _, _ => false end.

Lemma accepts_own n : accepts n (route n) = true.
Proof.
induction n; [reflexivity | exact IHn].
Qed.

Lemma accepts_unique n r : accepts n r = true -> r = route n.
Proof.
revert r; induction n as [|n IH];
  intros [|i|s|[|i|s|s t] [|j|[|k|r|a b]|u v]];
  cbn [accepts route]; try discriminate; try reflexivity.
intro H; by rewrite (IH r H).
Qed.

Definition answer (n : nat) (base : bool) :=
  if base then PeanoNat.Nat.even n else PeanoNat.Nat.odd n.

Lemma answer_step n b : answer (S n) b = answer n (negb b).
Proof.
unfold answer; destruct b; cbn [negb];
  [exact (PeanoNat.Nat.even_succ n) | exact (PeanoNat.Nat.odd_succ n)].
Qed.

Section Execution.
Variable g : GlobalsStore.
Variable j : nat.

Definition start n := MkState g [("n", Some (Box (n : nat)))] empty_qenv empty_store j.

Definition after_body n b :=
  MkState g [("result", Some (Box (b : bool))); ("n", Some (Box (n : nat)))]
    empty_qenv empty_store j.

Local Ltac step :=
  repeat (progress (try unfold typed_value; try unfold read_value;
    try unfold scope_exit; try unfold return_to;
    cbn -[as_type empty_store release_to parity_body];
    rewrite ?as_type_box ?empty_layout ?release_empty)).

Lemma body_run n b r :
  eval_route r None (parity_body b (parity (negb b))) (start n) =
  if accepts n r then Some (after_body n (answer n b)) else None.
Proof.
revert b r; induction n as [|n IH]; intros b r;
  destruct r as [|i|s|a t]; try reflexivity;
  destruct a as [|i|s|u v]; try reflexivity;
  destruct t as [|i|s|u v]; try reflexivity;
  try destruct s as [|i|r|u v];
  unfold parity_body at 1; step; try reflexivity.
- by destruct b.
- rewrite (IH (negb b) r); destruct (accepts n r); step; by rewrite ?answer_step.
Qed.

Variable l : Locals.
Variable eta : QEnv.

Definition caller := MkState g l eta empty_store j.

Theorem parity_run n b r :
  run_proc r (parity b) [Box (n : nat)] [] caller =
  if accepts n r then Some (caller, Box (answer n b)) else None.
Proof.
unfold run_proc; step.
rewrite (body_run n b r).
destruct (accepts n r); step; reflexivity.
Qed.

Theorem even_returns n :
  run_proc (route n) even [Box n] [] caller = Some (caller, Box (PeanoNat.Nat.even n)).
Proof.
by rewrite /even parity_run accepts_own.
Qed.

Theorem odd_returns n :
  run_proc (route n) odd [Box n] [] caller = Some (caller, Box (PeanoNat.Nat.odd n)).
Proof.
by rewrite /odd parity_run accepts_own.
Qed.

Definition observes (b : bool) (v : Value) :=
  match as_type bool v with Some x => x == b | None => false end.

Theorem parity_probability n b :
  CQProbability.procedure_probability (parity b) [Box (n : nat)] [] caller
    (observes (answer n b)) = 1.
Proof.
rewrite CQProbability.procedure_probabilityE /procedure_probability.
rewrite (@single_route_sum _ (route n)); last first.
- rewrite parity_run accepts_own /Execution.observed /observes.
  cbn [snd fst]; rewrite as_type_box.
  by rewrite eqxx /caller /weight /= outp_trlf onb_dot eqxx.
- move=> r ne; rewrite parity_run.
  case E: (accepts n r); last reflexivity.
  exfalso; apply ne; exact: accepts_unique E.
Qed.

End Execution.
End RecursiveExamples.

Module DefaultMemoryExample.
CoFixpoint example : ModuleObj := ModuleDef "Example" [] [] [answer]
with answer : Proc :=
  ProcDef Classical (Some example) "answer" [] [] bool CSkip (ENative true).

Definition visible : Execution.State :=
  MkState (fun _ _ => None) [] empty_qenv empty_store 0.

Definition start := DefaultMemory.initial visible.

(* This module construction contains no memory parameters or declarations. *)
Example no_memory_declaration :
  module_globals example = [] /\ module_qglobals example = [].
Proof.
split; reflexivity.
Qed.

Theorem arbitrary_workspace nc nq : exists larger,
  larger = DefaultMemory.provide example nc nq start /\
  DefaultMemory.observe larger = visible /\
  (nc <= ClassicalReserve.capacity "Example"
    (DefaultMemory.private_classical larger))%coq_nat /\
  (nq <= QuantumReserve.capacity "Example"
    (QuantumReserve.blocks (DefaultMemory.private_quantum larger)))%coq_nat.
Proof.
have [larger [E [O [C Q]]]] := DefaultMemory.enough_private_space example nc nq start.
exists larger; split; first exact E.
split; first by rewrite O /start DefaultMemory.observe_initial.
exact (conj C Q).
Qed.

Theorem actual_procedure nc nq :
  option_map DefaultSemantics.observe_return
    (DefaultSemantics.run_route Atomic answer [] []
      (DefaultMemory.provide example nc nq start)) = Some (visible, Box true).
Proof.
rewrite DefaultSemantics.route_observation DefaultMemory.provide_observation
  /start DefaultMemory.observe_initial.
change ((take x <- as_type bool (Box true) in Some (visible, Box x)) =
  Some (visible, Box true)).
by rewrite as_type_box.
Qed.
End DefaultMemoryExample.

Module PrivateObservationExample.
Import PrivateServices.

Local Opaque as_type.

(* The extra service can see just the first bit of the first block when
   that block belongs to M. Its single branch is the identity on all
   quantum systems. No field, register or cell is written. *)
Definition read_one (m : Name) : Contract :=
  Rights (fun _ _ => false) (fun _ _ => false)
    (fun owner i j => String.eqb m owner && (i == 0%nat) && (j == 0%nat))
    (fun _ _ _ => false) (fun _ _ _ _ _ => False).

Definition first_bit (r : Readout) :=
  match blocks r with
  | (_, Some b :: _) :: _ => b
  | _ => false
  end.

Definition reply L h (_ : list View) (_ : unit) (r : Readout) (i : nat) :
    option (Result bool (world L h)) :=
  if i is O then Some (@Reply bool (world L h) (first_bit r) unchanged (CPMap.clone _ _ \:1 _))
  else None.

Lemma no_mass L h vs a r rho J : ~ List.In 0%nat J ->
  trace_sum (reply L h vs a r) rho J = 0.
Proof.
unfold trace_sum.
induction J as [|[|i] J IH]; intro H; first reflexivity.
- exfalso.
  apply H.
  now left.
- cbn [List.fold_right weight reply].
  rewrite add0r.
  apply IH.
  intros F.
  apply H.
  now right.
Qed.

Definition service m : Service (read_one m).
Proof.
refine (@Offer (read_one m) unit bool [] reply _ _).
- intros L h vs a r [|i] b H; last discriminate.
  injection H as <-.
  left.
  reflexivity.
- intros L h vs a r rho J P D; induction D as [|[|i] J N D IH].
  + exact: psdlf_trlf.
  + have Z := @no_mass L h vs a r rho J N.
    unfold trace_sum in Z |- *; cbn [List.fold_right weight reply].
    by rewrite Z addr0 /= id_soE lexx.
  + by rewrite /trace_sum /= add0r.
Defined.

Section Example.
Variable M : ModuleObj.
Variable wf : ModuleWF M.

Definition interface := @Specify unit (fun _ => True) (fun _ => M)
  (fun _ p => Own M p) (fun _ C => C = read_one (module_name M)).

Definition completion : Completion interface :=
  @Complete interface tt Logic.I wf (fun p H => H)
    unit (fun _ => read_one (module_name M)) (fun _ => Logic.eq_refl)
    (fun _ => service (module_name M)).

Definition secret (b : bool) : Branch :=
  existT _ (At (Interpret empty_qenv [] 0%nat [])
    (Store (fun _ _ => None) []) [(module_name M, [b])])
    (projT2 empty_store).

Lemma secret_normalized b : \Tr (projT2 (secret b)) = 1.
Proof.
by rewrite /secret /= outp_trlf onb_dot eqxx.
Qed.

Lemma secret_admissible b : partial (secret b).
Proof.
split; [exact: outp_psd|by rewrite secret_normalized lexx].
Qed.

Theorem same_members :
  indistinguishable (@member_access _ completion) (secret false) (secret true).
Proof.
apply: members_hide.
reflexivity.
Qed.

Theorem same_known :
  indistinguishable (@known_access _ completion) (secret false) (secret true).
Proof.
apply: access_monotone same_members.
exact: known_subset.
Qed.

Definition probe : Request completion := @Extra _ completion tt tt [].

Lemma full_can_probe : @full_access _ completion probe.
Proof.
exact Logic.I.
Qed.

Lemma read_secret b :
  step probe (OutcomeIndex 0) (secret b) = Some (secret b, Box b).
Proof.
rewrite /step /probe /=.
case: boolp.pselect=> [Y|N]; last by exfalso; apply N; split; constructor.
rewrite /invoke /secret /completion /service /reply /first_bit /expose /read_one /=.
by rewrite String.eqb_refl /= id_soE.
Qed.

Definition once : Strategy completion :=
  Ask probe (fun _ => @Stop _ completion).

Lemma once_permitted : permitted (@full_access _ completion) once.
Proof.
by split.
Qed.

Lemma once_result b :
  interact once (secret b) [OutcomeIndex 0] = Some (secret b, [Box b]).
Proof.
by rewrite /once; cbn [interact]; rewrite read_secret.
Qed.

Lemma once_unique b r : r <> [OutcomeIndex 0] -> interact once (secret b) r = None.
Proof.
destruct r as [|[|[|i]|r|r t] rest]; intro H; try reflexivity.
- destruct rest; first contradiction.
  by rewrite /once; cbn [interact]; rewrite read_secret.
- rewrite /once; cbn [interact].
  rewrite /step /probe.
  by case: boolp.pselect.
Qed.

Definition target := CQState.reify_state (hide (secret true)).

Lemma once_observation b :
  observation once (secret b) [Box true] target =
  if boolp.pselect ([Box b] = [Box true]) then
    CQState.state_at target (hide (secret b)) else 0.
Proof.
rewrite /observation /CQState.aggregate_state
  -[RHS](@cqstate.sunit_sum _ _ [OutcomeIndex 0]).
apply cqstate.eq_sum; intros r.
rewrite /cqstate.sunit_def.
case: eqP=> [->|N].
- rewrite once_result /=.
  by case: boolp.pselect.
- by rewrite once_unique.
Qed.

Theorem distinguishes_one b :
  \Tr (observation once (secret b) [Box true] target) =
    if b then 1 else 0.
Proof.
rewrite once_observation.
case: b.
- case: boolp.pselect=> [Y|N]; last by exfalso; apply N.
  change (\Tr (CQState.state_at target (CQState.build_state target
    (projT2 empty_store))) = 1).
  by rewrite CQState.state_at_build; exact (secret_normalized true).
- case: boolp.pselect=> [E|N]; last by rewrite linear0.
  have D := f_equal (fun l => List.map (as_type bool) l) E.
  cbn [List.map] in D.
  rewrite !as_type_box in D.
  discriminate.
Qed.

Theorem extra_distinguishes :
  ~ indistinguishable (@full_access _ completion) (secret false) (secret true).
Proof.
move=> Same.
have A := Same once once_permitted [Box true] target.
have E := distinguishes_one false.
rewrite A distinguishes_one /= in E.
by move: E=> /eqP; rewrite oner_eq0.
Qed.

End Example.
End PrivateObservationExample.

(* Inspect the failed return of B.secret and protect the same cell against
   writes, using the front end's transparent table over A, C and B. *)
Module FieldExample.
Import Prefixes PrefixExamples.

Lemma wf : ProcWF permission_a.
Proof.
exact (module_wf_member permission_A permission_a permission_example_wf
  (or_introl Logic.eq_refl)).
Qed.

Lemma unfold_reach p q : CallReach p q ->
  p = q \/ exists u, DirectCall p u /\ CallReach u q.
Proof.
destruct 1; [now left|right; eauto].
Qed.

Lemma reachable q : CallReach permission_a q ->
  q = permission_a \/ q = permission_c \/ q = permission_b.
Proof.
intro R.
apply unfold_reach in R as [ <-|[u [U R]]]; [auto|].
change (In u [permission_c]) in U.
destruct U as [ <-|[]].
apply unfold_reach in R as [ <-|[u [U R]]]; [auto|].
change (In u [permission_b]) in U.
destruct U as [ <-|[]].
apply unfold_reach in R as [ <-|[u [U R]]]; [auto|].
change (In u []) in U.
contradiction.
Qed.

Lemma valid : FieldAccess.Scans permission_a.
Proof.
intros q R; destruct (reachable q R) as [-> | [-> | ->]]; exact I.
Qed.

Lemma declared : FieldAccess.DeclaredAt "PermissionB" "secret" permission_a.
Proof.
intros q R; destruct (reachable q R) as [-> | [-> | ->]]; intro E; try discriminate.
now left.
Qed.

Example failed_return_is_a_read :
  FullUses permission_a (ARead, ACField "PermissionB" "secret").
Proof.
eapply FieldPrefix.prefix_field with (u := permission_b);
  [exact wf|exact valid|exact declared|exact reach_secret| |reflexivity].
left; repeat split; reflexivity.
Qed.

Definition read_only k :=
  match k with AWrite => deny_secret_access k | _ => allow_all_access k end.

Example secret_unmodified args views s z :
  Prefix permission_a args views s z ->
  globals (FieldPrefix.memory z) "PermissionB" "secret" = globals s "PermissionB" "secret".
Proof.
intro R.
eapply (FieldPrefix.strict_frame "PermissionB" "secret" read_only
  permission_access_table permission_access_rows 0 [] permission_a (LocalUses permission_b)
  args views s z permission_transparent_contracts).
- automatic_finish.
- reflexivity.
- intros [_ N].
  apply (N (ModuleResources "PermissionB") (or_introl Logic.eq_refl)).
  reflexivity.
- exact wf.
- exact valid.
- exact declared.
- exact R.
Qed.
End FieldExample.
