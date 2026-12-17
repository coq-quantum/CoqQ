(**md
# Permissions and checked program instances

Actual procedure policies, transitive audits and authorized paths; finite
selector policies, finite call closure and classical/quantum access summaries;
computable checks and proofs against their independent specifications.
Checked instances combine these obligations with typing and quantum resources.
*)
From Stdlib Require Import List String Bool Arith Lia.
From quantum.crypto_lang Require Export typing.
Import ListNotations.
Unset Universe Polymorphism.

(* Modules.v: Permission and the Permissions / CheckedPrograms sections. *)
Definition Permission := Origin -> Proc -> Origin -> Proc -> Prop.

Section Permissions.
Variable permit : Permission.
Definition Allowed (p q : Proc) := permit (proc_owner p) p (proc_owner q) q.
Definition LocalAllowed (p : Proc) := forall q, DirectCall p q -> Allowed p q.
Definition Audit (p : Proc) := forall q, CallReach p q -> LocalAllowed q.

Definition GraphAudit (root : Node) :=
  DependencyClosed
    (fun x => match x with ProcNode p => LocalAllowed p | ModuleNode _ => True end) root.

Lemma graph_audit_reachable root target :
  GraphAudit root -> Reach root target -> GraphAudit target.
Proof. apply dependency_closed_reachable. Qed.

Lemma graph_audit_procedure p : GraphAudit (ProcNode p) -> Audit p.
Proof.
  intros H q Hq; exact (H (ProcNode q) (call_reach_reach p q Hq)).
Qed.

Lemma graph_audit_module_member M p :
  GraphAudit (ModuleNode M) -> In p (module_procedures M) -> GraphAudit (ProcNode p).
Proof.
  intros H Hp; apply (graph_audit_reachable _ _ H).
  apply reach_direct; now apply direct_member.
Qed.

Lemma audit_intro p : LocalAllowed p ->
  (forall q, DirectCall p q -> Audit q) -> Audit p.
Proof.
  intros Hlocal Hnext q Hq; destruct Hq as [p|p r q Hpr Hrq].
  - exact Hlocal.
  - exact (Hnext r Hpr q Hrq).
Qed.

Lemma audited_call p q : Audit p -> DirectCall p q -> Allowed p q /\ Audit q.
Proof.
  intros H Hp; split.
  - exact (H p (CallRefl p) q Hp).
  - intros r Hr; apply (H r).
    exact (call_reach_trans p q r (call_reach_direct p q Hp) Hr).
Qed.

Inductive CallChain : Proc -> Proc -> Prop :=
| ChainDirect : forall p q, DirectCall p q -> CallChain p q
| ChainStep : forall p r q, DirectCall p r -> CallChain r q -> CallChain p q.

Inductive AuthorizedPath : Proc -> Proc -> Prop :=
| PathDirect : forall p q, DirectCall p q -> Allowed p q -> AuthorizedPath p q
| PathStep : forall p r q, DirectCall p r -> Allowed p r ->
    AuthorizedPath r q -> AuthorizedPath p q.

Theorem every_call_chain_is_authorized p q :
  CallChain p q -> Audit p -> Audit q /\ AuthorizedPath p q.
Proof.
  intro H; induction H; intro Hp.
  - destruct (audited_call p q Hp H) as [Ha Hq]; split; [exact Hq|now constructor].
  - destruct (audited_call p r Hp H) as [Ha Hr]; destruct (IHCallChain Hr) as [Hq Hpath].
    split; [exact Hq|]; eapply PathStep; eassumption.
Qed.

Inductive External : Proc -> Origin -> Proc -> Prop :=
| ExternalDirect : forall p q, DirectCall p q -> proc_owner q <> proc_owner p ->
    External p (proc_owner q) q
| ExternalLocal : forall p r B q, DirectCall p r -> proc_owner r = proc_owner p ->
    External r B q -> External p B q.

Definition Covers p (K : Origin -> Proc -> Prop) :=
  forall B q, External p B q -> K B q.

Theorem covered_entries_are_authorized p K :
  Audit p -> Covers p K -> forall B q, External p B q ->
  K B q /\ Audit q /\ AuthorizedPath p q.
Proof.
  intros Hp HK B q Hext; split; [now apply HK|].
  clear HK; revert Hp; induction Hext; intro Hp.
  - destruct (audited_call p q Hp H) as [Ha Hq]; split; [exact Hq|now constructor].
  - destruct (audited_call p r Hp H) as [Ha Hr]; destruct (IHHext Hr) as [Hq Hpath].
    split; [exact Hq|]; eapply PathStep; eassumption.
Qed.

End Permissions.

Section CheckedPrograms.
Context (permit : Permission).

Record Checked (p : Proc) (K : Origin -> Proc -> Prop) : Prop := {
  checked_types : ProcWF p;
  checked_calls : Audit permit p;
  checked_cover : Covers p K
}.

Record CheckedInstance (p : Proc) (K : Origin -> Proc -> Prop)
    (roots : RootTypes) (args : list View) (next : nat) : Prop := {
  instance_program : Checked p K;
  instance_argument_types : Forall2
    (fun d v => ViewTyped roots v (qdecl_type d)) (proc_qparameters p) args;
  instance_entry_types : forall env, bind_qargs (proc_qparameters p) args = Some env ->
    EnvTyped roots (entryQ p) (merge_qenv env (global_qenv (owner_name p) (fieldsQ p)));
  instance_fresh_roots : forall n T, roots (LocalRoot n) = Some T -> n < next;
  instance_resources : CallResourceChecked p args next
}.

Definition instantiate {T : Type} (admissible : T -> Prop)
  (entry : T -> Proc) (contract : T -> Origin -> Proc -> Prop)
  (proof : forall x, admissible x -> Checked (entry x) (contract x))
  (x : T) (hx : admissible x) : Checked (entry x) (contract x) := proof x hx.

End CheckedPrograms.
Print Assumptions every_call_chain_is_authorized.
Print Assumptions covered_entries_are_authorized.

(* PermissionChecking.v: computed permissions and their soundness. *)

Definition BoolPermission := Origin -> Proc -> Origin -> Proc -> bool.
Definition permission_of (policy : BoolPermission) : Permission :=
  fun A p B q => policy A p B q = true.
Definition check_local_permissions (policy : BoolPermission) (p : Proc) :=
  forallb (fun q => policy (proc_owner p) p (proc_owner q) q) (calls (proc_body p)).

Lemma check_local_permissions_spec policy p :
  check_local_permissions policy p = true <-> LocalAllowed (permission_of policy) p.
Proof. unfold check_local_permissions, LocalAllowed, Allowed, permission_of,
    DirectCall; apply forallb_forall. Qed.

Definition check_node_permissions policy (x : Node) :=
  match x with ProcNode p => check_local_permissions policy p | ModuleNode _ => true end.

Fixpoint permission_closure_constraints (next : Node -> list Node)
    (table todo : list Node) (rows : list (list nat)) : Constraints :=
  match todo, rows with
  | [], [] => []
  | x :: xs, row :: rest => successor_requirements table (next x) row ++
      permission_closure_constraints next table xs rest
  | _, _ => [Invalid InvalidClosure]
  end.

Lemma permission_closure_constraints_sound next table todo rows :
  holds (permission_closure_constraints next table todo rows) ->
  forall x y, In x todo -> In y (next x) -> In y table.
Proof.
  revert rows; induction todo as [|x xs IH]; intros [|row rows] H y z Hy Hz;
    simpl in H,Hy; try (exfalso; tauto).
  apply holds_app in H; destruct H as [He Htail].
  destruct Hy as [<-|Hy].
  - eapply successor_requirements_sound; eassumption.
  - eapply IH; eassumption.
Qed.

Definition check_permissions (next : Node -> list Node) (policy : BoolPermission)
    (table : list Node) (rows : list (list nat)) : Constraints :=
  (if forallb (check_node_permissions policy) table then [] else [Invalid PermissionDenied]) ++
  permission_closure_constraints next table table rows.

Lemma check_permissions_sound next policy table rows :
  holds (check_permissions next policy table rows) ->
  (forall p, In (ProcNode p) table -> LocalAllowed (permission_of policy) p) /\
  (forall x y, In x table -> In y (next x) -> In y table).
Proof.
  unfold check_permissions; rewrite holds_app; intros [Hp Hclosed].
  destruct (forallb _ table) eqn:B; simpl in Hp; [|tauto]. split.
  - intros p Hin; apply check_local_permissions_spec.
    exact ((proj1 (forallb_forall (check_node_permissions policy) table) B) (ProcNode p) Hin).
  - eapply permission_closure_constraints_sound; eassumption.
Qed.

Definition call_successors (x : Node) :=
  match x with ProcNode p => map ProcNode (calls (proc_body p)) | ModuleNode _ => [] end.

Definition check_root_permissions next policy root table rows root_index :=
  (match nth_error table root_index with
   | Some target => [ActualNodeEquation root target] | None => [Invalid InvalidIndex] end) ++
  check_permissions next policy table rows.

Lemma check_root_permissions_sound next policy root table rows root_index :
  holds (check_root_permissions next policy root table rows root_index) -> In root table /\
  (forall p, In (ProcNode p) table -> LocalAllowed (permission_of policy) p) /\
  (forall x y, In x table -> In y (next x) -> In y table).
Proof.
  unfold check_root_permissions; rewrite holds_app; intros [Hr H].
  destruct (nth_error table root_index) as [target|] eqn:R; simpl in Hr; [|tauto].
  destruct Hr as [E _]; simpl in E; subst target; split.
  - now apply nth_error_In in R.
  - exact (check_permissions_sound next policy table rows H).
Qed.

Definition check_call_permissions policy p table rows root_index :=
  check_root_permissions call_successors policy (ProcNode p) table rows root_index.
Definition check_graph_permissions := check_root_permissions successors.

Theorem check_call_permissions_sound policy p table rows root_index :
  holds (check_call_permissions policy p table rows root_index) -> Audit (permission_of policy) p.
Proof.
  intros H; destruct (check_root_permissions_sound _ _ _ _ _ _ H) as [Hp [L C]].
  clear H; intros q Hq; apply L; revert Hp.
  induction Hq as [p|p r q Hpr Hrq IH]; intro Hp; [exact Hp|].
  apply IH; apply (C (ProcNode p) (ProcNode r) Hp).
  unfold call_successors; now apply in_map.
Qed.

Theorem check_graph_permissions_sound policy root table rows root_index :
  holds (check_graph_permissions policy root table rows root_index) -> GraphAudit (permission_of policy) root.
Proof.
  intros H; destruct (check_root_permissions_sound _ _ _ _ _ _ H) as [Hr [L C]].
  assert (covered : forall x, Reach root x -> In x table).
  { intros x Hx; apply (reach_preserves_closed (fun x => In x table) C root x Hx Hr). }
  intros [p|M] Hx; [apply L; now apply covered|exact I].
Qed.

Lemma graph_audit_policy_sound policy (permit : Permission) root :
  (forall A p B q, policy A p B q = true -> permit A p B q) ->
  GraphAudit (permission_of policy) root -> GraphAudit permit root.
Proof. intros H P [p|M] R; [intros q Hq; apply H; exact (P _ R q Hq)|exact I]. Qed.

Lemma audit_policy_sound policy (permit : Permission) p :
  (forall A p B q, policy A p B q = true -> permit A p B q) ->
  Audit (permission_of policy) p -> Audit permit p.
Proof. intros H P q R r Hr; apply H; exact (P q R r Hr). Qed.

Print Assumptions check_call_permissions_sound.
Print Assumptions check_graph_permissions_sound.

(* AutomaticPermissionChecking.v: certificate discovery tactics. *)

(* Only certificate discovery is a tactic. The policy and finite closure
   checks below run the Gallina functions defined above. *)

Ltac automatic_permission_table next_fn budget root complete :=
  automatic_closed root;
  let fuel := eval compute in budget in
  automatic_collect_using next_fn fuel constr:([root]) constr:(@nil Node)
    ltac:(fun table =>
      automatic_rows_using next_fn table table
        ltac:(fun rows => complete table rows)).

Ltac check_audit_with budget :=
  lazymatch goal with
  | |- Audit (permission_of ?policy) ?p =>
      automatic_permission_table constr:(call_successors) budget constr:(ProcNode p)
        ltac:(fun table rows =>
          apply (check_call_permissions_sound policy p table rows 0); automatic_finish)
  | _ => fail "check_audit expects Audit (permission_of policy) p"
  end.

Ltac check_graph_audit_with budget :=
  lazymatch goal with
  | |- GraphAudit (permission_of ?policy) ?root =>
      automatic_permission_table constr:(successors) budget root
        ltac:(fun table rows =>
          apply (check_graph_permissions_sound policy root table rows 0); automatic_finish)
  | _ => fail "check_graph_audit expects GraphAudit (permission_of policy) root"
  end.

Ltac check_audit := check_audit_with constr:(64).
Ltac check_graph_audit := check_graph_audit_with constr:(64).


Open Scope string_scope.
Open Scope list_scope.

Inductive CallSelector :=
| SelectProc : Proc -> CallSelector
| SelectMembers : ModuleObj -> CallSelector
| SelectExports : ModuleObj -> list Proc -> CallSelector.

Definition selector_entries (s : CallSelector) : list Proc :=
  match s with SelectProc p => [p] | SelectMembers M => module_procedures M
  | SelectExports _ ps => ps end.

Definition selects s p := In p (selector_entries s).

Definition SelectorWF (s : CallSelector) : Prop :=
  match s with
  | SelectProc p => ProcWF p
  | SelectMembers M => ModuleWF M
  | SelectExports M ps => ModuleWF M /\ Forall (Own M) ps
  end.

Record SelectorMask := {
  mask_selector : CallSelector;
  mask_values : list bool
}.

Definition mask_at (b : SelectorMask) i := nth i (mask_values b) false.

Definition MaskCorrect (table : list Proc) (b : SelectorMask) : Prop :=
  List.length (mask_values b) = List.length table /\
  forall i p, nth_error table i = Some p ->
    (mask_at b i = true <-> selects (mask_selector b) p).

Definition selected (bs : list SelectorMask) p :=
  exists b, In b bs /\ selects (mask_selector b) p.
Definition selectedb (bs : list SelectorMask) i := existsb (fun b => mask_at b i) bs.
Definition MasksCorrect table bs := forall b, In b bs -> MaskCorrect table b.

Lemma selectedb_spec table bs i p :
  MasksCorrect table bs -> nth_error table i = Some p ->
  (selectedb bs i = true <-> selected bs p).
Proof.
  intros H Hp; unfold selectedb, selected; rewrite existsb_exists; split.
  - intros [b [Hb E]]; exists b; split; [exact Hb|].
    apply (proj1 (proj2 (H b Hb) i p Hp)); exact E.
  - intros [b [Hb E]]; exists b; split; [exact Hb|].
    apply (proj2 (proj2 (H b Hb) i p Hp)); exact E.
Qed.

Record TargetPolicy := {
  target_allow : option (list SelectorMask);
  target_forbid : list SelectorMask;
  target_scopes : list (list SelectorMask * list SelectorMask)
}.

Definition target_admits (P : TargetPolicy) p : Prop :=
  (match target_allow P with None => True | Some bs => selected bs p end) /\
  ~ selected (target_forbid P) p /\
  forall UL, In UL (target_scopes P) -> ~ selected (fst UL) p \/ selected (snd UL) p.

Definition target_allowedb (P : TargetPolicy) i :=
  (match target_allow P with None => true | Some bs => selectedb bs i end) &&
  negb (selectedb (target_forbid P) i) &&
  forallb (fun UL => negb (selectedb (fst UL) i) || selectedb (snd UL) i)
    (target_scopes P).

Definition TargetPolicyCorrect table P :=
  (match target_allow P with None => True | Some bs => MasksCorrect table bs end) /\
  MasksCorrect table (target_forbid P) /\
  forall UL, In UL (target_scopes P) ->
    MasksCorrect table (fst UL) /\ MasksCorrect table (snd UL).

Lemma negb_true_not b : negb b = true <-> ~ b = true.
Proof. destruct b; simpl; split; intros H; try reflexivity; congruence. Qed.

Lemma target_allowedb_spec table P i p :
  TargetPolicyCorrect table P -> nth_error table i = Some p ->
  (target_allowedb P i = true <-> target_admits P p).
Proof.
  intros [Ha [Hf Hs]] Hp; unfold target_allowedb, target_admits.
  rewrite !andb_true_iff, negb_true_not, forallb_forall.
  assert (A : (match target_allow P with None => true | Some bs => selectedb bs i end) = true <->
    match target_allow P with None => True | Some bs => selected bs p end).
  { destruct (target_allow P) as [bs|]; [exact (selectedb_spec table bs i p Ha Hp)|tauto]. }
  assert (F : selectedb (target_forbid P) i = true <-> selected (target_forbid P) p).
  { exact (selectedb_spec table (target_forbid P) i p Hf Hp). }
  assert (S : (forall UL, In UL (target_scopes P) ->
    negb (selectedb (fst UL) i) || selectedb (snd UL) i = true) <->
    forall UL, In UL (target_scopes P) -> ~ selected (fst UL) p \/ selected (snd UL) p).
  { split; intros H UL HU; specialize (H UL HU); destruct (Hs UL HU) as [Hu Hl].
    - rewrite orb_true_iff, negb_true_not in H.
      rewrite (selectedb_spec table (fst UL) i p Hu Hp),
        (selectedb_spec table (snd UL) i p Hl Hp) in H; exact H.
    - rewrite orb_true_iff, negb_true_not.
      rewrite (selectedb_spec table (fst UL) i p Hu Hp),
        (selectedb_spec table (snd UL) i p Hl Hp); exact H. }
  tauto.
Qed.

Definition DirectTargets (S : Proc -> Prop) (P : TargetPolicy) :=
  forall p q, S p -> DirectCall p q -> target_admits P q.
Definition ReachableTargets (S : Proc -> Prop) (P : TargetPolicy) :=
  forall p q, S p -> CallChain p q -> target_admits P q.
Definition EveryEdge (S : Proc -> Prop) (R : Proc -> Proc -> Prop) :=
  forall p u v, S p -> CallReach p u -> DirectCall u v -> R u v.

Definition call_indices (table : list Proc) := seq 0 (List.length table).
Definition call_edgeb (rows : list (list nat)) i j :=
  existsb (Nat.eqb j) (nth i rows []).

Lemma call_edgeb_spec rows i j : call_edgeb rows i j = true <-> In j (nth i rows []).
Proof.
  unfold call_edgeb; rewrite existsb_exists; split.
  - intros [k [H E]]; apply Nat.eqb_eq in E; now subst.
  - intro H; exists j; split; [exact H|apply Nat.eqb_refl].
Qed.

Definition CallRowsCorrect (table : list Proc) rows : Prop :=
  List.length rows = List.length table /\
  forall i p, nth_error table i = Some p ->
    Forall2 (fun j q => nth_error table j = Some q)
      (nth i rows []) (calls (proc_body p)).

Lemma call_row_sound table rows i p j :
  CallRowsCorrect table rows -> nth_error table i = Some p ->
  call_edgeb rows i j = true -> exists q, nth_error table j = Some q /\ DirectCall p q.
Proof.
  intros [_ H] Hp E; apply call_edgeb_spec in E.
  specialize (H i p Hp); unfold DirectCall.
  induction H; simpl in E; [contradiction|].
  destruct E as [<-|E]; [exists y; simpl; tauto|].
  destruct (IHForall2 E) as [q [Hq HIn]]; exists q; simpl; tauto.
Qed.

Lemma forall2_right_member {A B : Type} (R : A -> B -> Prop) xs ys y :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intro H; induction H; simpl; intro Hy; [contradiction|].
  destruct Hy as [<-|Hy].
  - exists x; split; [now left|exact H].
  - destruct (IHForall2 Hy) as [z [Hz HR]]; exists z; split; [now right|exact HR].
Qed.

Lemma call_row_complete table rows i p q :
  CallRowsCorrect table rows -> nth_error table i = Some p -> DirectCall p q ->
  exists j, nth_error table j = Some q /\ call_edgeb rows i j = true.
Proof.
  intros [_ H] Hp E; specialize (H i p Hp); unfold DirectCall in E.
  destruct (forall2_right_member _ _ _ _ H E) as [j [Hj Hq]].
  exists j; split; [exact Hq|now apply call_edgeb_spec].
Qed.

Fixpoint finite_reachb fuel (indices : list nat) rows i j : bool :=
  match fuel with
  | 0 => Nat.eqb i j
  | S n => Nat.eqb i j || existsb (fun k =>
      call_edgeb rows i k && finite_reachb n indices rows k j) indices
  end.

Fixpoint reach_column fuel n rows j : list bool :=
  match fuel with
  | 0 => map (fun i => Nat.eqb i j) (seq 0 n)
  | S k =>
      let previous := reach_column k n rows j in
      map (fun i => Nat.eqb i j || existsb (fun m =>
        call_edgeb rows i m && nth m previous false) (seq 0 n)) (seq 0 n)
  end.

Definition call_reachb (table : list Proc) rows i j :=
  nth i (reach_column (List.length table) (List.length table) rows j) false.
Definition call_positiveb (table : list Proc) rows i j := existsb (fun k =>
  call_edgeb rows i k && call_reachb table rows k j) (call_indices table).

Lemma nth_map_sequence {A : Type} (f : nat -> A) n i d : i < n ->
  nth i (map f (seq 0 n)) d = f i.
Proof.
  intro Hi; rewrite (@nth_indep A (map f (seq 0 n)) i d (f 0)); [|rewrite length_map, length_seq; exact Hi].
  rewrite map_nth, seq_nth; [reflexivity|exact Hi].
Qed.

Lemma existsb_agree {A : Type} (f g : A -> bool) xs :
  (forall x, In x xs -> f x = g x) -> existsb f xs = existsb g xs.
Proof.
  intro H; induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy; apply H; now right.
Qed.

Lemma reach_column_spec fuel n rows i j : i < n ->
  nth i (reach_column fuel n rows j) false = finite_reachb fuel (seq 0 n) rows i j.
Proof.
  revert i; induction fuel; intros i Hi; simpl reach_column; rewrite nth_map_sequence by exact Hi;
    simpl finite_reachb; [reflexivity|].
  f_equal; apply existsb_agree; intros k Hk; apply in_seq in Hk.
  rewrite IHfuel; [reflexivity|lia].
Qed.

Lemma finite_reachb_refl fuel indices rows i : finite_reachb fuel indices rows i i = true.
Proof. destruct fuel; simpl; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma finite_reachb_sound fuel indices table rows i j p q :
  CallRowsCorrect table rows -> nth_error table i = Some p -> nth_error table j = Some q ->
  finite_reachb fuel indices rows i j = true -> CallReach p q.
Proof.
  revert i p; induction fuel; intros i p Hrows Hi Hj H; simpl in H.
  - apply Nat.eqb_eq in H; subst j; rewrite Hi in Hj; injection Hj as <-; constructor.
  - apply orb_true_iff in H; destruct H as [H|H].
    + apply Nat.eqb_eq in H; subst j; rewrite Hi in Hj; injection Hj as <-; constructor.
    + apply existsb_exists in H; destruct H as [k [Hk H]].
      apply andb_true_iff in H; destruct H as [He Hr].
      destruct (call_row_sound table rows i p k Hrows Hi He) as [r [Hkr Hd]].
      eapply CallNext; [exact Hd|eapply IHfuel; eassumption].
Qed.

Lemma call_reachb_sound table rows i j p q :
  CallRowsCorrect table rows -> nth_error table i = Some p -> nth_error table j = Some q ->
  call_reachb table rows i j = true -> CallReach p q.
Proof.
  intros Hrows Hi Hj; unfold call_reachb; rewrite reach_column_spec.
  - unfold call_indices in *; eapply finite_reachb_sound; eassumption.
  - apply nth_error_Some; rewrite Hi; discriminate.
Qed.

Lemma call_reachb_refl table rows i p : nth_error table i = Some p ->
  call_reachb table rows i i = true.
Proof.
  intro Hi; unfold call_reachb; rewrite reach_column_spec.
  - apply finite_reachb_refl.
  - apply nth_error_Some; rewrite Hi; discriminate.
Qed.

Definition finite_closedb (table : list Proc) rows :=
  forallb (fun i => forallb (fun k => forallb (fun j =>
    negb (call_edgeb rows i k && call_reachb table rows k j) ||
      call_reachb table rows i j) (call_indices table)) (call_indices table)) (call_indices table).

Lemma index_in_table table i p : nth_error table i = Some p -> In i (call_indices table).
Proof.
  intro H; unfold call_indices; apply in_seq; split; [lia|].
  apply nth_error_Some; rewrite H; discriminate.
Qed.

Lemma finite_closedb_step table rows i k j p r q :
  finite_closedb table rows = true ->
  nth_error table i = Some p -> nth_error table k = Some r -> nth_error table j = Some q ->
  call_edgeb rows i k = true -> call_reachb table rows k j = true ->
  call_reachb table rows i j = true.
Proof.
  intros H Hi Hk Hj He Hr; unfold finite_closedb in H.
  apply forallb_forall with (x:=i) in H; [|eapply index_in_table; eassumption].
  apply forallb_forall with (x:=k) in H; [|eapply index_in_table; eassumption].
  apply forallb_forall with (x:=j) in H; [|eapply index_in_table; eassumption].
  now rewrite He, Hr in H.
Qed.

Lemma finite_reachb_complete table rows p q :
  CallRowsCorrect table rows -> finite_closedb table rows = true -> CallReach p q ->
  forall i, nth_error table i = Some p ->
    exists j, nth_error table j = Some q /\ call_reachb table rows i j = true.
Proof.
  intros Hrows Hclosed H; induction H; intros i Hi.
  - exists i; split; [exact Hi|now apply (call_reachb_refl table rows i p)].
  - destruct (call_row_complete table rows i p q Hrows Hi H) as [k [Hk He]].
    destruct (IHCallReach k Hk) as [j [Hj Hr]].
    exists j; split; [exact Hj|].
    exact (finite_closedb_step table rows i k j p q r Hclosed Hi Hk Hj He Hr).
Qed.

Lemma chain_tail_reach p q : CallChain p q -> exists r, DirectCall p r /\ CallReach r q.
Proof.
  intro H; induction H.
  - exists q; split; [assumption|constructor].
  - destruct IHCallChain as [s [Hs Hr]]. exists r; split; [exact H|].
    eapply CallNext; eassumption.
Qed.

Lemma direct_reach_chain p r q : DirectCall p r -> CallReach r q -> CallChain p q.
Proof.
  intros Hd H; revert p Hd; induction H; intros p' Hd.
  - now apply ChainDirect.
  - eapply ChainStep; [exact Hd|apply IHCallReach; exact H].
Qed.

Lemma call_positiveb_sound table rows i j p q :
  CallRowsCorrect table rows -> nth_error table i = Some p -> nth_error table j = Some q ->
  call_positiveb table rows i j = true -> CallChain p q.
Proof.
  intros Hrows Hi Hj H; unfold call_positiveb in H; apply existsb_exists in H.
  destruct H as [k [Hk H]]; apply andb_true_iff in H; destruct H as [He Hr].
  destruct (call_row_sound table rows i p k Hrows Hi He) as [r [Hkr Hd]].
  apply (direct_reach_chain p r q Hd); eapply call_reachb_sound; eassumption.
Qed.

Lemma call_positiveb_complete table rows p q :
  CallRowsCorrect table rows -> finite_closedb table rows = true -> CallChain p q ->
  forall i, nth_error table i = Some p ->
    exists j, nth_error table j = Some q /\ call_positiveb table rows i j = true.
Proof.
  intros Hrows Hclosed H i Hi; destruct (chain_tail_reach p q H) as [r [Hd Hr]].
  destruct (call_row_complete table rows i p r Hrows Hi Hd) as [k [Hk He]].
  destruct (finite_reachb_complete table rows r q Hrows Hclosed Hr k Hk) as [j [Hj Hreach]].
  exists j; split; [exact Hj|]. unfold call_positiveb; apply existsb_exists; exists k; split.
  - eapply index_in_table; eassumption.
  - now rewrite He, Hreach.
Qed.

Definition sources_covered table sources :=
  forall p, selected sources p -> exists i, nth_error table i = Some p.

Definition call_testb (table : list Proc) sources relation test :=
  forallb (fun i => forallb (fun j =>
    negb (selectedb sources i && relation i j) || test j) (call_indices table)) (call_indices table).

Definition check_call_direct (table : list Proc) rows sources P : Constraints :=
  if call_testb table sources (call_edgeb rows) (target_allowedb P)
  then [] else [Invalid PermissionDenied].

Definition check_call_reachable (table : list Proc) rows sources P : Constraints :=
  if finite_closedb table rows then
    if call_testb table sources (call_positiveb table rows) (target_allowedb P)
    then [] else [Invalid PermissionDenied]
  else [Invalid InvalidClosure].

Definition call_everyb (table : list Proc) rows sources edge_policy :=
  forallb (fun i => forallb (fun u => forallb (fun v =>
    negb (selectedb sources i && call_reachb table rows i u && call_edgeb rows u v) ||
      edge_policy u v) (call_indices table)) (call_indices table)) (call_indices table).

Definition check_call_every_edge (table : list Proc) rows sources edge_policy : Constraints :=
  if finite_closedb table rows then
    if call_everyb table rows sources edge_policy then [] else [Invalid PermissionDenied]
  else [Invalid InvalidClosure].

Lemma call_testb_sound table sources relation test i j p q :
  call_testb table sources relation test = true -> MasksCorrect table sources ->
  nth_error table i = Some p -> nth_error table j = Some q ->
  selected sources p -> relation i j = true -> test j = true.
Proof.
  intros H Hm Hi Hj Hs Hr; unfold call_testb in H.
  apply forallb_forall with (x:=i) in H; [|eapply index_in_table; eassumption].
  apply forallb_forall with (x:=j) in H; [|eapply index_in_table; eassumption].
  pose proof (proj2 (selectedb_spec table sources i p Hm Hi) Hs) as E.
  now rewrite E, Hr in H.
Qed.

Theorem check_call_direct_sound table rows sources P :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  TargetPolicyCorrect table P -> holds (check_call_direct table rows sources P) ->
  DirectTargets (selected sources) P.
Proof.
  intros Hrows Hm Hcover HP H p q Hs Hd; unfold check_call_direct in H.
  destruct (call_testb table sources (call_edgeb rows) (target_allowedb P)) eqn:C;
    simpl in H; [|tauto].
  destruct (Hcover p Hs) as [i Hi].
  destruct (call_row_complete table rows i p q Hrows Hi Hd) as [j [Hj He]].
  apply (proj1 (target_allowedb_spec table P j q HP Hj)).
  exact (call_testb_sound table sources (call_edgeb rows) (target_allowedb P) i j p q C Hm Hi Hj Hs He).
Qed.

Theorem check_call_reachable_sound table rows sources P :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  TargetPolicyCorrect table P -> holds (check_call_reachable table rows sources P) ->
  ReachableTargets (selected sources) P.
Proof.
  intros Hrows Hm Hcover HP H p q Hs Hd; unfold check_call_reachable in H.
  destruct (finite_closedb table rows) eqn:C; simpl in H; [|tauto].
  destruct (call_testb table sources (call_positiveb table rows) (target_allowedb P)) eqn:T;
    simpl in H; [|tauto].
  destruct (Hcover p Hs) as [i Hi].
  destruct (call_positiveb_complete table rows p q Hrows C Hd i Hi) as [j [Hj He]].
  apply (proj1 (target_allowedb_spec table P j q HP Hj)).
  exact (call_testb_sound table sources (call_positiveb table rows) (target_allowedb P) i j p q T Hm Hi Hj Hs He).
Qed.

Theorem check_call_every_edge_sound table rows sources policy R :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  (forall i j p q, nth_error table i = Some p -> nth_error table j = Some q ->
    policy i j = true -> R p q) ->
  holds (check_call_every_edge table rows sources policy) -> EveryEdge (selected sources) R.
Proof.
  intros Hrows Hm Hcover HP H p u v Hs Hr Hd; unfold check_call_every_edge in H.
  destruct (finite_closedb table rows) eqn:C; simpl in H; [|tauto].
  destruct (call_everyb table rows sources policy) eqn:T; simpl in H; [|tauto].
  destruct (Hcover p Hs) as [i Hi].
  destruct (finite_reachb_complete table rows p u Hrows C Hr i Hi) as [j [Hj Hjreach]].
  destruct (call_row_complete table rows j u v Hrows Hj Hd) as [k [Hk He]].
  apply (HP j k u v Hj Hk); unfold call_everyb in T.
  apply forallb_forall with (x:=i) in T; [|eapply index_in_table; eassumption].
  apply forallb_forall with (x:=j) in T; [|eapply index_in_table; eassumption].
  apply forallb_forall with (x:=k) in T; [|eapply index_in_table; eassumption].
  pose proof (proj2 (selectedb_spec table sources i p Hm Hi) Hs) as Hsrc.
  now rewrite Hsrc, Hjreach, He in T.
Qed.

Lemma call_index_value table i : In i (call_indices table) ->
  exists p, nth_error table i = Some p.
Proof.
  intro H; unfold call_indices in H; apply in_seq in H.
  destruct (nth_error table i) as [p|] eqn:E; [now exists p|].
  apply nth_error_None in E; lia.
Qed.

Lemma call_testb_intro table sources relation test :
  (forall i j, In i (call_indices table) -> In j (call_indices table) ->
    selectedb sources i = true -> relation i j = true -> test j = true) ->
  call_testb table sources relation test = true.
Proof.
  intro H; unfold call_testb; apply forallb_forall; intros i Hi.
  apply forallb_forall; intros j Hj.
  destruct (selectedb sources i && relation i j) eqn:E; simpl; [|reflexivity].
  apply andb_true_iff in E; destruct E as [Hs Hr]; now apply (H i j Hi Hj Hs Hr).
Qed.

Theorem check_call_direct_spec table rows sources P :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  TargetPolicyCorrect table P ->
  (holds (check_call_direct table rows sources P) <-> DirectTargets (selected sources) P).
Proof.
  intros Hrows Hm Hcover HP; split; [now apply check_call_direct_sound|].
  intro H; unfold check_call_direct.
  assert (T : call_testb table sources (call_edgeb rows) (target_allowedb P) = true).
  { apply call_testb_intro; intros i j Hi Hj Hs He.
    destruct (call_index_value table i Hi) as [p Hip].
    destruct (call_index_value table j Hj) as [q Hjq].
    destruct (call_row_sound table rows i p j Hrows Hip He) as [q' [Hq' Hd]].
    rewrite Hjq in Hq'; injection Hq' as <-.
    apply (proj2 (target_allowedb_spec table P j q HP Hjq)); apply (H p q).
    - apply (proj1 (selectedb_spec table sources i p Hm Hip)); exact Hs.
    - exact Hd. }
  rewrite T; exact I.
Qed.

Theorem check_call_reachable_spec table rows sources P :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  TargetPolicyCorrect table P -> finite_closedb table rows = true ->
  (holds (check_call_reachable table rows sources P) <-> ReachableTargets (selected sources) P).
Proof.
  intros Hrows Hm Hcover HP HC; split; [now apply check_call_reachable_sound|].
  intro H; unfold check_call_reachable; rewrite HC.
  assert (T : call_testb table sources (call_positiveb table rows) (target_allowedb P) = true).
  { apply call_testb_intro; intros i j Hi Hj Hs He.
    destruct (call_index_value table i Hi) as [p Hip].
    destruct (call_index_value table j Hj) as [q Hjq].
    apply (proj2 (target_allowedb_spec table P j q HP Hjq)); apply (H p q).
    - apply (proj1 (selectedb_spec table sources i p Hm Hip)); exact Hs.
    - exact (call_positiveb_sound table rows i j p q Hrows Hip Hjq He). }
  rewrite T; exact I.
Qed.

Definition permission_test_b : Proc := ProcDef Classical None "B" [] [] unit CSkip eunit.
Definition permission_test_c : Proc := ProcDef Classical None "C" [] [] unit
  (CCall PIgnore permission_test_b [] []) eunit.
Definition permission_test_a : Proc := ProcDef Classical None "A" [] [] unit
  (CCall PIgnore permission_test_c [] []) eunit.
Definition permission_test_table := [permission_test_a; permission_test_c; permission_test_b].
Definition permission_test_rows := [[1]; [2]; []].
Definition permission_test_source :=
  [{| mask_selector := SelectProc permission_test_a; mask_values := [true; false; false] |}].
Definition permission_test_b_mask :=
  {| mask_selector := SelectProc permission_test_b; mask_values := [false; false; true] |}.
Definition permission_test_forbid :=
  {| target_allow := None; target_forbid := [permission_test_b_mask]; target_scopes := [] |}.

Example permission_direct_allows_helper :
  check_call_direct permission_test_table permission_test_rows permission_test_source
    permission_test_forbid = [].
Proof. reflexivity. Qed.

Example permission_reachable_rejects_bypass :
  check_call_reachable permission_test_table permission_test_rows permission_test_source
    permission_test_forbid = [Invalid PermissionDenied].
Proof. reflexivity. Qed.

Example permission_adjacent_policy_allows_bypass :
  check_call_every_edge permission_test_table permission_test_rows permission_test_source
    (fun i j => negb (Nat.eqb i 0 && Nat.eqb j 2)) = [].
Proof. reflexivity. Qed.

Example permission_scoped_targets_keep_helper :
  check_call_direct permission_test_table permission_test_rows permission_test_source
    {| target_allow := None; target_forbid := [];
       target_scopes := [([permission_test_b_mask], [])] |} = [].
Proof. reflexivity. Qed.

CoFixpoint permission_test_cycle : Proc := ProcDef Classical None "cycle" [] [] unit
  (CCall PIgnore permission_test_cycle [] []) eunit.

Example permission_positive_cycle_kept :
  call_positiveb [permission_test_cycle] [[0]] 0 0 = true.
Proof. reflexivity. Qed.

Example permission_zero_step_is_not_positive :
  call_positiveb [permission_test_b] [[]] 0 0 = false.
Proof. reflexivity. Qed.

Theorem check_call_every_edge_spec table rows sources policy R :
  CallRowsCorrect table rows -> MasksCorrect table sources -> sources_covered table sources ->
  (forall i j p q, nth_error table i = Some p -> nth_error table j = Some q ->
    (policy i j = true <-> R p q)) -> finite_closedb table rows = true ->
  (holds (check_call_every_edge table rows sources policy) <-> EveryEdge (selected sources) R).
Proof.
  intros Hrows Hm Hcover HP HC; split.
  - apply check_call_every_edge_sound; try assumption.
    intros i j p q Hi Hj; exact (proj1 (HP i j p q Hi Hj)).
  - intro H; unfold check_call_every_edge; rewrite HC.
    assert (T : call_everyb table rows sources policy = true).
    { unfold call_everyb; apply forallb_forall; intros i Hi.
      apply forallb_forall; intros j Hj.
      apply forallb_forall; intros k Hk.
      destruct (selectedb sources i && call_reachb table rows i j && call_edgeb rows j k)
        eqn:E; simpl; [|reflexivity].
      apply andb_true_iff in E; destruct E as [E He].
      apply andb_true_iff in E; destruct E as [Hs Hr].
      destruct (call_index_value table i Hi) as [p Hip].
      destruct (call_index_value table j Hj) as [u Hju].
      destruct (call_index_value table k Hk) as [v Hkv].
      apply (proj2 (HP j k u v Hju Hkv)); apply (H p u v).
      - apply (proj1 (selectedb_spec table sources i p Hm Hip)); exact Hs.
      - exact (call_reachb_sound table rows i j p u Hrows Hip Hju Hr).
      - destruct (call_row_sound table rows j u k Hrows Hju He) as [v' [Hv' Hd]].
        rewrite Hkv in Hv'; now injection Hv' as <-. }
    rewrite T; exact I.
Qed.

Example permission_test_rows_correct : CallRowsCorrect permission_test_table permission_test_rows.
Proof.
  split; [reflexivity|]. intros [|[|[|i]]] p Hp.
  - injection Hp as <-; repeat constructor.
  - injection Hp as <-; repeat constructor.
  - injection Hp as <-; repeat constructor.
  - destruct i; discriminate Hp.
Qed.

Example permission_test_closure_complete :
  finite_closedb permission_test_table permission_test_rows = true.
Proof. reflexivity. Qed.




(* Object identity is checked by finite equations, never by failed conversion. *)
Definition mask_choice (choice : option nat) : bool :=
  match choice with Some _ => true | None => false end.

Definition check_mask_entry (p : Proc) (s : CallSelector) (choice : option nat) : Constraints :=
  match choice with
  | Some k => match nth_error (selector_entries s) k with
      | Some q => [ActualNodeEquation (ProcNode p) (ProcNode q)]
      | None => [Invalid InvalidIndex]
      end
  | None => map (fun q => ActualNodeDisequality (ProcNode p) (ProcNode q)) (selector_entries s)
  end.

Lemma mask_exclusions_sound p ps :
  holds (map (fun q => ActualNodeDisequality (ProcNode p) (ProcNode q)) ps) ->
  ~ In p ps.
Proof.
induction ps as [|q ps IH]; simpl; [tauto|].
intros [Hneq Htail] [E|Hin].
- subst q; apply Hneq; reflexivity.
- exact (IH Htail Hin).
Qed.

Lemma check_mask_entry_sound p s choice :
  holds (check_mask_entry p s choice) ->
  (mask_choice choice = true <-> selects s p).
Proof.
destruct choice as [k|]; unfold check_mask_entry, mask_choice.
- destruct (nth_error (selector_entries s) k) as [q|] eqn:E;
    simpl; intros [H _]; [|contradiction].
  change (ProcNode p = ProcNode q) in H; injection H as ->.
  split; [intros _; unfold selects; now apply nth_error_In in E|intros _; reflexivity].
- intro H; pose proof (mask_exclusions_sound p (selector_entries s) H) as N.
  unfold selects; split; [discriminate|intro Hin; contradiction].
Qed.

Fixpoint check_mask_rows (table : list Proc) (s : CallSelector)
    (choices : list (option nat)) : Constraints :=
  match table, choices with
  | [], [] => []
  | p::ps, choice::rest => check_mask_entry p s choice ++ check_mask_rows ps s rest
  | _, _ => [Invalid InvalidIndex]
  end.

Definition computed_selector_mask (s : CallSelector) (choices : list (option nat)) : SelectorMask :=
  {| mask_selector := s; mask_values := map mask_choice choices |}.

Lemma check_mask_rows_sound table s choices :
  holds (check_mask_rows table s choices) ->
  List.length (map mask_choice choices) = List.length table /\
  forall i p, nth_error table i = Some p ->
    (nth i (map mask_choice choices) false = true <-> selects s p).
Proof.
revert choices; induction table as [|q ps IH]; intros [|c cs] H;
  simpl in H; try (exfalso; tauto).
- split; [reflexivity|intros [|i] p E; discriminate].
- apply holds_app in H; destruct H as [Hhead Htail].
  destruct (IH cs Htail) as [Hlen Hrow].
  split; [simpl; now rewrite Hlen|].
  intros [|i] p E; simpl in E |- *.
  + inversion E; subst p; now apply check_mask_entry_sound.
  + now apply Hrow.
Qed.

Theorem check_computed_selector_mask_sound table s choices :
  holds (check_mask_rows table s choices) ->
  MaskCorrect table (computed_selector_mask s choices).
Proof.
intro H; unfold MaskCorrect, computed_selector_mask, mask_at; simpl.
now apply check_mask_rows_sound.
Qed.

Fixpoint call_row_constraints (table expected : list Proc) (indices : list nat) : Constraints :=
  match expected,indices with
  | [],[] => []
  | p::ps,i::is =>
      (match nth_error table i with
       | Some q => [ActualNodeEquation (ProcNode p) (ProcNode q)]
       | None => [Invalid InvalidIndex] end) ++ call_row_constraints table ps is
  | _,_ => [Invalid InvalidClosure]
  end.

Lemma call_row_constraints_spec table expected indices :
  holds (call_row_constraints table expected indices) <->
  Forall2 (fun i p => nth_error table i = Some p) indices expected.
Proof.
revert indices; induction expected as [|p ps IH]; intros [|i is]; simpl.
- split; intros; constructor.
- split; [tauto|intro H; inversion H].
- split; [tauto|intro H; inversion H].
- rewrite holds_app, IH.
  destruct (nth_error table i) as [q|] eqn:E; simpl.
  + split.
    * intros [[H _] Hrest]. change (ProcNode p = ProcNode q) in H.
      injection H as ->. constructor; [exact E|exact Hrest].
    * intro H; inversion H; subst. split; [split; [congruence|exact I]|assumption].
  + split; [tauto|intro H; inversion H; congruence].
Qed.

Fixpoint call_rows_constraints (table todo : list Proc) (rows : list (list nat)) : Constraints :=
  match todo,rows with
  | [],[] => []
  | p::ps,row::rest => call_row_constraints table (calls (proc_body p)) row ++
      call_rows_constraints table ps rest
  | _,_ => [Invalid InvalidClosure]
  end.

Lemma call_rows_constraints_spec table todo rows :
  holds (call_rows_constraints table todo rows) <->
  Forall2 (fun row p => Forall2 (fun i q => nth_error table i = Some q)
    row (calls (proc_body p))) rows todo.
Proof.
revert rows; induction todo as [|p ps IH]; intros [|r rs]; simpl.
- split; intros; constructor.
- split; [tauto|intro H; inversion H].
- split; [tauto|intro H; inversion H].
- rewrite holds_app, call_row_constraints_spec, IH.
  split; [intros [H Hs]; now constructor|intro H; inversion H; subst; auto].
Qed.

Lemma forall2_nth_error_right {A B : Type} (R : A -> B -> Prop) xs ys (d : A) :
  Forall2 R xs ys -> forall i y, nth_error ys i = Some y -> R (nth i xs d) y.
Proof.
intro H; induction H; intros [|i] z Hz; simpl in Hz |- *; try discriminate.
- inversion Hz; subst z; exact H.
- now apply IHForall2.
Qed.

Theorem check_call_rows_sound table rows :
  holds (call_rows_constraints table table rows) -> CallRowsCorrect table rows.
Proof.
rewrite call_rows_constraints_spec; intro H.
split; [now apply Forall2_length in H|].
exact (forall2_nth_error_right _ rows table [] H).
Qed.

Fixpoint source_coverage_constraints (table : list Proc) (sources : list SelectorMask)
    (indices : list (list nat)) : Constraints :=
  match sources,indices with
  | [],[] => []
  | s::ss,is::rest => call_row_constraints table (selector_entries (mask_selector s)) is ++
      source_coverage_constraints table ss rest
  | _,_ => [Invalid InvalidClosure]
  end.

Lemma coverage_row_sound table ps is :
  holds (call_row_constraints table ps is) ->
  forall p, In p ps -> exists i, nth_error table i = Some p.
Proof.
rewrite call_row_constraints_spec; intro H; induction H; simpl; intros p Hp.
- contradiction.
- destruct Hp as [<-|Hp]; [now exists x|now apply IHForall2].
Qed.

Theorem source_coverage_constraints_sound table sources indices :
  holds (source_coverage_constraints table sources indices) -> sources_covered table sources.
Proof.
revert indices; induction sources as [|s ss IH]; intros [|is rest] H;
  simpl in H; try (exfalso; tauto).
- intros p [b [Hb _]]; contradiction.
- apply holds_app in H; destruct H as [Hs Hrest].
  intros p [b [[<-|Hb] Hp]].
  + eapply coverage_row_sound; eassumption.
  + apply (IH rest Hrest p). exists b; auto.
Qed.

Definition selector_mask_constraints table (b : SelectorMask) choices : Constraints :=
  (if list_eq_dec Bool.bool_dec (mask_values b) (map mask_choice choices)
   then [] else [Invalid InvalidIndex]) ++ check_mask_rows table (mask_selector b) choices.

Lemma selector_mask_constraints_sound table b choices :
  holds (selector_mask_constraints table b choices) -> MaskCorrect table b.
Proof.
unfold selector_mask_constraints; rewrite holds_app.
destruct (list_eq_dec Bool.bool_dec (mask_values b) (map mask_choice choices)) as [E|N];
  simpl; intros [H Hr]; [|tauto].
unfold MaskCorrect, mask_at; rewrite E; now apply check_mask_rows_sound.
Qed.

Fixpoint masks_constraints table masks choices : Constraints :=
  match masks,choices with
  | [],[] => []
  | b::bs,cs::rest => selector_mask_constraints table b cs ++ masks_constraints table bs rest
  | _,_ => [Invalid InvalidIndex]
  end.

Lemma masks_constraints_sound table masks choices :
  holds (masks_constraints table masks choices) -> MasksCorrect table masks.
Proof.
revert choices; induction masks as [|b bs IH]; intros [|cs rest] H;
  simpl in H; try (exfalso; tauto).
- intros x Hin; contradiction.
- apply holds_app in H; destruct H as [Hb Hbs].
  intros x [<-|Hin].
  + now apply selector_mask_constraints_sound in Hb.
  + exact (IH rest Hbs x Hin).
Qed.

Definition target_masks P :=
  (match target_allow P with Some bs => bs | None => [] end) ++
  target_forbid P ++ flat_map (fun UL => fst UL ++ snd UL) (target_scopes P).

Lemma masks_correct_app table xs ys :
  MasksCorrect table (xs ++ ys) <-> MasksCorrect table xs /\ MasksCorrect table ys.
Proof.
unfold MasksCorrect; split.
- intro H; split; intros b Hin; apply H; apply in_or_app; auto.
- intros [Hx Hy] b Hin; apply in_app_or in Hin; destruct Hin; auto.
Qed.

Lemma target_masks_sound table P :
  MasksCorrect table (target_masks P) -> TargetPolicyCorrect table P.
Proof.
unfold target_masks; rewrite !masks_correct_app; intros [Ha [Hf Hs]].
split.
- destruct (target_allow P); simpl in Ha; auto.
- split; [exact Hf|]. intros UL Hin; split.
  + intros b Hb; apply Hs; apply in_flat_map; exists UL; split;
      [exact Hin|apply in_or_app; now left].
  + intros b Hb; apply Hs; apply in_flat_map; exists UL; split;
      [exact Hin|apply in_or_app; now right].
Qed.

Inductive CallCheckMode := CheckDirect | CheckReachable.

Definition CallRestriction mode sources P :=
  match mode with CheckDirect => DirectTargets (selected sources) P
  | CheckReachable => ReachableTargets (selected sources) P end.

Definition check_call_restriction mode table rows sources source_indices P mask_choices : Constraints :=
  call_rows_constraints table table rows ++
  masks_constraints table (sources ++ target_masks P) mask_choices ++
  source_coverage_constraints table sources source_indices ++
  match mode with
  | CheckDirect => check_call_direct table rows sources P
  | CheckReachable => check_call_reachable table rows sources P
  end.

Theorem check_call_restriction_sound mode table rows sources source_indices P mask_choices :
  holds (check_call_restriction mode table rows sources source_indices P mask_choices) ->
  CallRestriction mode sources P.
Proof.
unfold check_call_restriction; rewrite !holds_app.
intros [Hr [Hm [Hs H]]].
apply check_call_rows_sound in Hr.
apply masks_constraints_sound in Hm; apply masks_correct_app in Hm.
destruct Hm as [Hm HP]; apply target_masks_sound in HP.
apply source_coverage_constraints_sound in Hs.
destruct mode; simpl; [eapply check_call_direct_sound|eapply check_call_reachable_sound]; eassumption.
Qed.

Ltac permission_mask_choices selector table complete :=
  let entries := eval cbn in (selector_entries selector) in
  let rec walk todo cont :=
    let todo := eval hnf in todo in
    lazymatch todo with
    | [] => cont constr:(@nil (option nat))
    | ?p :: ?ps => walk ps ltac:(fun tail =>
        first [automatic_index p entries ltac:(fun i => cont constr:(Some i :: tail))
              |cont constr:(None :: tail)])
    end in walk table complete.


Definition check_call_every_edge_certified table rows sources source_indices mask_choices policy : Constraints :=
  call_rows_constraints table table rows ++ masks_constraints table sources mask_choices ++
  source_coverage_constraints table sources source_indices ++
  check_call_every_edge table rows sources policy.

Theorem check_call_every_edge_certified_sound table rows sources source_indices mask_choices policy R :
  (forall i j p q, nth_error table i = Some p -> nth_error table j = Some q ->
    policy i j = true -> R p q) ->
  holds (check_call_every_edge_certified table rows sources source_indices mask_choices policy) ->
  EveryEdge (selected sources) R.
Proof.
intros HP; unfold check_call_every_edge_certified; rewrite !holds_app.
intros [Hr [Hm [Hs H]]]; apply check_call_rows_sound in Hr.
apply masks_constraints_sound in Hm; apply source_coverage_constraints_sound in Hs.
exact (check_call_every_edge_sound table rows sources policy R Hr Hm Hs HP H).
Qed.




(* Static access summaries contain no runtime store or native-type comparison. *)

Inductive AccessRoot := AGlobal : Name -> Name -> AccessRoot
  | AFormal : nat -> AccessRoot | ALocal : nat -> AccessRoot.

Definition access_root_eq_dec (a b : AccessRoot) : {a = b} + {a <> b}.
Proof. decide equality; first [apply string_dec | apply Nat.eq_dec]. Defined.

Definition access_root_eqb a b := if access_root_eq_dec a b then true else false.

Inductive AccessView :=
| ARegion : AccessRoot -> list bool -> qreg.qType -> AccessView
| APair : AccessView -> AccessView -> AccessView.

Definition access_first v :=
  match v with
  | APair a _ => Some a
  | ARegion r p (qreg.QPair a _) => Some (ARegion r (p ++ [false]) a)
  | _ => None
  end.

Definition access_second v :=
  match v with
  | APair _ b => Some b
  | ARegion r p (qreg.QPair _ b) => Some (ARegion r (p ++ [true]) b)
  | _ => None
  end.

Fixpoint access_project (path : list bool) (v : AccessView) : option AccessView :=
  match path with
  | [] => Some v
  | b::bs => match (if b then access_second v else access_first v) with
      | Some w => access_project bs w | None => None end
  end.

Fixpoint access_regions v : list (AccessRoot * list bool) :=
  match v with ARegion r p _ => [(r,p)]
  | APair a b => access_regions a ++ access_regions b end.

Definition access_overlapb (a b : AccessRoot * list bool) := access_root_eqb (fst a) (fst b) &&
  (prefixb (snd a) (snd b) || prefixb (snd b) (snd a)).

Fixpoint access_separatedb (rs : list (AccessRoot * list bool)) :=
  match rs with [] => true | r::rest =>
    forallb (fun s => negb (access_overlapb r s)) rest && access_separatedb rest end.

Definition access_checked_view v :=
  if access_separatedb (access_regions v) then Some v else None.

Definition AccessQEnv := list (Name * AccessView).

Fixpoint access_qlookup x (env : AccessQEnv) :=
  match env with [] => None | (y,v)::rest =>
    if String.eqb x y then Some v else access_qlookup x rest end.

Fixpoint access_resolve env r :=
  match r with
  | QVar x => match access_qlookup x env with
      | Some v => access_checked_view v | None => None end
  | QPair a b => match access_resolve env a, access_resolve env b with
      | Some va,Some vb => access_checked_view (APair va vb) | _,_ => None end
  | QFst a => match access_resolve env a with
      | Some v => match access_first v with Some w => access_checked_view w | _ => None end
      | None => None end
  | QSnd a => match access_resolve env a with
      | Some v => match access_second v with Some w => access_checked_view w | _ => None end
      | None => None end
  end.

Fixpoint access_resolve_many env rs :=
  match rs with [] => Some [] | r::rest =>
    match access_resolve env r, access_resolve_many env rest with
    | Some v,Some vs => Some (v::vs) | _,_ => None end end.

Definition access_registers env rs :=
  match access_resolve_many env rs with
  | Some vs => if access_separatedb (flat_map access_regions vs) then Some vs else None
  | None => None end.

Inductive AccessKind := ARead | AWrite | ABorrow | AReset | AGate | AMeasure
  | AAllocate | ARelease.

Definition access_kind_eq_dec (a b : AccessKind) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition access_kind_eqb a b := if access_kind_eq_dec a b then true else false.

Inductive AccessAtom := ACField : Name -> Name -> AccessAtom
  | ACPrivate : Name -> AccessAtom | ACModule : Name -> AccessAtom
  | AQLocation : AccessRoot -> list bool -> qreg.qType -> AccessAtom
  | AInternal : AccessAtom.

Definition AccessEffect := (AccessKind * AccessAtom)%type.

Definition AccessSummary := list AccessEffect.

Fixpoint access_quantum k v : AccessSummary :=
  match v with ARegion r p t => [(k,AQLocation r p t)]
  | APair a b => access_quantum k a ++ access_quantum k b end.

Inductive ResourceSelector := ModuleResources : Name -> ResourceSelector
  | PrivateResources : Name -> ResourceSelector
  | CField : Name -> Name -> ResourceSelector
  | QRegion : Name -> Name -> list bool -> ResourceSelector.

Definition access_named n atom :=
  match atom with ACField m _ | ACPrivate m | ACModule m => String.eqb n m
  | AQLocation (AGlobal m _) _ _ => String.eqb n m | _ => false end.

Definition selector_containsb s atom :=
  match s,atom with
  | ModuleResources n,_ => access_named n atom
  | PrivateResources n,ACPrivate m => String.eqb n m
  | CField n x,ACField m y => String.eqb n m && String.eqb x y
  | QRegion n x p,AQLocation (AGlobal m y) q _ =>
      String.eqb n m && String.eqb x y && prefixb p q
  | _,_ => false end.

Definition selector_overlapb s atom :=
  match s,atom with
  | ModuleResources n,_ => access_named n atom
  | _,ACModule n => match s with ModuleResources m | PrivateResources m
       | CField m _ | QRegion m _ _ => String.eqb m n end
  | PrivateResources n,ACPrivate m => String.eqb n m
  | CField n x,ACField m y => String.eqb n m && String.eqb x y
  | QRegion n x p,AQLocation (AGlobal m y) q _ =>
      String.eqb n m && String.eqb x y && (prefixb p q || prefixb q p)
  | _,_ => false end.

(* Positive union coverage splits only a finite, known product layout. *)

Fixpoint quantum_coveredb selectors root path t :=
  existsb (fun s => selector_containsb s (AQLocation root path t)) selectors ||
  match t with qreg.QPair a b =>
    quantum_coveredb selectors root (path ++ [false]) a &&
    quantum_coveredb selectors root (path ++ [true]) b | _ => false end.

Definition resource_coveredb selectors atom :=
  match atom with AQLocation r p t => quantum_coveredb selectors r p t
  | _ => existsb (fun s => selector_containsb s atom) selectors end.

Record AccessPolicy := {
  access_positive : option (list ResourceSelector);
  access_negative : list ResourceSelector
}.

Definition access_positiveb policy atom :=
  match access_positive policy with None => true
  | Some ss => resource_coveredb ss atom end.

Definition access_admittedb policy atom := access_positiveb policy atom &&
  forallb (fun s => negb (selector_overlapb s atom)) (access_negative policy).

Definition AccessNamed n atom :=
  match atom with ACField m _ | ACPrivate m | ACModule m => n = m
  | AQLocation (AGlobal m _) _ _ => n = m | _ => False end.

Definition SelectorContains s atom :=
  match s,atom with
  | ModuleResources n,_ => AccessNamed n atom
  | PrivateResources n,ACPrivate m => n = m
  | CField n x,ACField m y => n = m /\ x = y
  | QRegion n x p,AQLocation (AGlobal m y) q _ => n = m /\ x = y /\ Prefix p q
  | _,_ => False end.

Definition SelectorOverlap s atom :=
  match s,atom with
  | ModuleResources n,_ => AccessNamed n atom
  | _,ACModule n => match s with ModuleResources m | PrivateResources m
       | CField m _ | QRegion m _ _ => m = n end
  | PrivateResources n,ACPrivate m => n = m
  | CField n x,ACField m y => n = m /\ x = y
  | QRegion n x p,AQLocation (AGlobal m y) q _ =>
      n = m /\ x = y /\ (Prefix p q \/ Prefix q p)
  | _,_ => False end.

Lemma access_named_spec n atom : access_named n atom = true <-> AccessNamed n atom.
Proof.
  destruct atom as [m x|m|m|r path t|]; try destruct r;
    cbn [access_named AccessNamed]; rewrite ?String.eqb_eq; intuition discriminate.
Qed.

Lemma selector_containsb_spec s atom : selector_containsb s atom = true <-> SelectorContains s atom.
Proof.
  destruct s; destruct atom as [m y|m|m|r path t|]; try destruct r;
    cbn [selector_containsb SelectorContains]; rewrite ?access_named_spec,
      ?Bool.andb_true_iff, ?String.eqb_eq, ?prefixb_spec; intuition discriminate.
Qed.

Lemma selector_overlapb_spec s atom : selector_overlapb s atom = true <-> SelectorOverlap s atom.
Proof.
  destruct s; destruct atom as [m y|m|m|r path t|]; try destruct r;
    cbn [selector_overlapb SelectorOverlap]; rewrite ?access_named_spec,
      ?Bool.andb_true_iff, ?Bool.orb_true_iff, ?String.eqb_eq, ?prefixb_spec;
    intuition discriminate.
Qed.

Fixpoint QuantumCovered selectors root path t : Prop :=
  (exists s, In s selectors /\ SelectorContains s (AQLocation root path t)) \/
  match t with qreg.QPair a b =>
    QuantumCovered selectors root (path ++ [false]) a /\
    QuantumCovered selectors root (path ++ [true]) b | _ => False end.

Definition ResourceCovered selectors atom :=
  match atom with AQLocation r p t => QuantumCovered selectors r p t
  | _ => exists s, In s selectors /\ SelectorContains s atom end.

Lemma quantum_coveredb_spec selectors root path t :
  quantum_coveredb selectors root path t = true <-> QuantumCovered selectors root path t.
Proof.
  revert path. induction t; intro path; cbn [quantum_coveredb QuantumCovered];
    rewrite Bool.orb_true_iff, existsb_exists;
    try rewrite Bool.andb_true_iff, IHt1, IHt2;
    setoid_rewrite selector_containsb_spec; intuition discriminate.
Qed.

Lemma resource_coveredb_spec selectors atom :
  resource_coveredb selectors atom = true <-> ResourceCovered selectors atom.
Proof.
  destruct atom; cbn [resource_coveredb ResourceCovered];
    try (rewrite existsb_exists; setoid_rewrite selector_containsb_spec; reflexivity).
  all: try apply quantum_coveredb_spec.
Qed.

Definition AccessPositive policy atom :=
  match access_positive policy with None => True | Some ss => ResourceCovered ss atom end.

Definition AccessAdmitted policy atom := AccessPositive policy atom /\
  forall s, In s (access_negative policy) -> ~ SelectorOverlap s atom.

Lemma access_positiveb_spec policy atom : access_positiveb policy atom = true <-> AccessPositive policy atom.
Proof.
  unfold access_positiveb, AccessPositive. destruct (access_positive policy).
  - apply resource_coveredb_spec.
  - tauto.
Qed.

Lemma access_admittedb_spec policy atom :
  access_admittedb policy atom = true <-> AccessAdmitted policy atom.
Proof.
  unfold access_admittedb, AccessAdmitted.
  rewrite Bool.andb_true_iff, access_positiveb_spec, forallb_forall.
  split; intros [Hpositive Hnegative]; split; [exact Hpositive| |exact Hpositive|].
  - intros s Hin Hoverlap. apply selector_overlapb_spec in Hoverlap.
    specialize (Hnegative s Hin). rewrite Hoverlap in Hnegative. discriminate.
  - intros s Hin. apply Bool.negb_true_iff.
    destruct (selector_overlapb s atom) eqn:E; [|reflexivity].
    exfalso. apply (Hnegative s Hin). now apply selector_overlapb_spec.
Qed.

Definition access_internal atom :=
  match atom with AQLocation (ALocal _) _ _ | AInternal => true | _ => false end.

Definition access_unresolved atom :=
  match atom with AQLocation (AFormal _) _ _ => true | _ => false end.

Definition access_guard (b : bool) : Constraints := if b then [] else [Invalid PermissionDenied].

Definition access_effect_constraints policies (e : AccessEffect) : Constraints :=
  if access_internal (snd e) then [] else
  if access_unresolved (snd e) then [Invalid InvalidQuantumArguments]
  else access_guard (access_admittedb (policies (fst e)) (snd e)).

Definition check_access policies effects := flat_map (access_effect_constraints policies) effects.

Definition StaticAccessAllowed (policies : AccessKind -> AccessPolicy) (effects : AccessSummary) := forall e, In e effects ->
  access_internal (snd e) = true \/
  (access_unresolved (snd e) = false /\ AccessAdmitted (policies (fst e)) (snd e)).

Lemma access_guard_spec b : holds (access_guard b) <-> b = true.
Proof. unfold access_guard. destruct b; simpl; intuition discriminate. Qed.

Lemma access_effect_constraints_spec policies e :
  holds (access_effect_constraints policies e) <->
  access_internal (snd e) = true \/
  (access_unresolved (snd e) = false /\ AccessAdmitted (policies (fst e)) (snd e)).
Proof.
  unfold access_effect_constraints. destruct (access_internal (snd e)) eqn:I; simpl.
  - tauto.
  - destruct (access_unresolved (snd e)) eqn:U; simpl; [intuition discriminate|].
    rewrite access_guard_spec, access_admittedb_spec. intuition discriminate.
Qed.

Theorem check_access_spec policies effects :
  holds (check_access policies effects) <-> StaticAccessAllowed policies effects.
Proof.
  induction effects as [|e rest IH].
  - split.
    + intros _ e Hin. contradiction.
    + intros _. exact I.
  - change (holds (access_effect_constraints policies e ++ check_access policies rest) <->
      StaticAccessAllowed policies (e::rest)).
    rewrite holds_app, access_effect_constraints_spec, IH.
    unfold StaticAccessAllowed. split.
    + intros [He Hr] x [Hsame|Hin]; [now subst x|now apply Hr].
    + intro H. split; [apply H; now left|]. intros x Hin. apply H. now right.
Qed.

Record AccessScope := {
  access_owner : option Name;
  access_globals : list Name;
  access_locals : list Name;
  access_qenv : AccessQEnv;
  access_next : nat;
  access_live : list (nat * qreg.qType)
}.

Definition access_name_member x xs := existsb (String.eqb x) xs.

Definition access_classical scope kind x : AccessSummary * Constraints :=
  if access_name_member x (access_locals scope) then ([],[]) else
  if access_name_member x (access_globals scope) then
    match access_owner scope with Some n => ([(kind,ACField n x)],[])
    | None => ([],[Invalid (UnknownTarget x)]) end
  else ([],[Invalid (UnknownTarget x)]).

Definition access_join a b : AccessSummary * Constraints :=
  (fst a ++ fst b,snd a ++ snd b).

Fixpoint read_access_expr scope e : AccessSummary * Constraints :=
  match e with
  | EVar x => access_classical scope ARead x
  | @ENative _ _ => ([],[])
  | @EApply _ _ _ a => read_access_expr scope a
  | EPair a b => access_join (read_access_expr scope a) (read_access_expr scope b)
  end.

Fixpoint write_access_pattern scope p : AccessSummary * Constraints :=
  match p with
  | PIgnore => ([],[])
  | PVar x => access_classical scope AWrite x
  | PPair _ _ a b => access_join (write_access_pattern scope a) (write_access_pattern scope b)
  end.

Definition access_callsite := (Proc * list AccessView)%type.

Record AccessScan := {
  access_exit : AccessScope;
  access_effects : AccessSummary;
  access_calls : list access_callsite;
  access_constraints : Constraints
}.

Definition access_scan_result scope effects calls constraints : AccessScan :=
  {| access_exit:=scope; access_effects:=effects;
     access_calls:=calls; access_constraints:=constraints |}.

Definition access_primitive scope data := access_scan_result scope (fst data) [] (snd data).

Definition access_emit scope effects := access_scan_result scope effects [] [].

Definition access_combine a b := access_scan_result (access_exit b)
  (access_effects a ++ access_effects b) (access_calls a ++ access_calls b)
  (access_constraints a ++ access_constraints b).

Definition access_classical_declare scope x :=
  {| access_owner:=access_owner scope; access_globals:=access_globals scope;
     access_locals:=x::access_locals scope; access_qenv:=access_qenv scope;
     access_next:=access_next scope; access_live:=access_live scope |}.

Definition access_quantum_declare scope d :=
  {| access_owner:=access_owner scope; access_globals:=access_globals scope;
     access_locals:=access_locals scope;
     access_qenv:=(qdecl_name d,ARegion (ALocal (access_next scope)) [] (qdecl_type d))
       ::access_qenv scope;
     access_next:=S (access_next scope);
     access_live:=(access_next scope,qdecl_type d)::access_live scope |}.

Definition access_scope_release entry result :=
  let out := access_exit result in
  let allocated := firstn (List.length (access_live out) - List.length (access_live entry))
    (access_live out) in
  let released := map (fun nt => (ARelease,AQLocation (ALocal (fst nt)) [] (snd nt))) allocated in
  access_scan_result
    {| access_owner:=access_owner entry; access_globals:=access_globals entry;
       access_locals:=access_locals entry; access_qenv:=access_qenv entry;
       access_next:=access_next out; access_live:=access_live entry |}
    (access_effects result ++ released) (access_calls result) (access_constraints result).

Definition access_quantum_primitive scope k r :=
  match access_registers (access_qenv scope) [r] with
  | Some vs => access_emit scope (flat_map (access_quantum k) vs)
  | None => access_scan_result scope [] [] [Invalid InvalidQuantumRegister]
  end.

Fixpoint scan_access_cmd scope (c : Cmd) : AccessScan :=
  match c with
  | CSkip | CAbort => access_emit scope []
  | CSeq a b => let sa := scan_access_cmd scope a in
      access_combine sa (scan_access_cmd (access_exit sa) b)
  | CBlock b => access_scope_release scope (scan_access_cmd scope b)
  | CDeclare d e =>
      let value := match e with Some v => read_access_expr scope v | None => ([],[]) end in
      access_scan_result (access_classical_declare scope (decl_name d)) (fst value) [] (snd value)
  | CAssign dst e | CSample _ dst e =>
      access_primitive scope (access_join (read_access_expr scope e) (write_access_pattern scope dst))
  | CIf e a b =>
      let sa := access_scope_release scope (scan_access_cmd scope a) in
      let sb := access_scope_release (access_exit sa) (scan_access_cmd (access_exit sa) b) in
      access_combine (access_primitive scope (read_access_expr scope e)) (access_combine sa sb)
  | CWhile e b => access_combine (access_primitive scope (read_access_expr scope e))
      (access_scope_release scope (scan_access_cmd scope b))
  | CCall dst p es rs =>
      let data := fold_right access_join (write_access_pattern scope dst)
        (map (read_access_expr scope) es) in
      match access_registers (access_qenv scope) rs with
      | Some vs => access_scan_result scope
          (fst data ++ flat_map (access_quantum ABorrow) vs) [(p,vs)] (snd data)
      | None => access_scan_result scope (fst data) []
          (snd data ++ [Invalid InvalidQuantumArguments]) end
  | CQuantumDeclare d =>
      let atom := AQLocation (ALocal (access_next scope)) [] (qdecl_type d) in
      access_scan_result (access_quantum_declare scope d) [(AAllocate,atom);(AReset,atom)] [] []
  | CQuantumInit r e => access_combine (access_primitive scope (read_access_expr scope e))
      (access_quantum_primitive scope AReset r)
  | CQuantumApply e r => access_combine (access_primitive scope (read_access_expr scope e))
      (access_quantum_primitive scope AGate r)
  | CMeasure _ dst e r => access_combine
      (access_primitive scope (access_join (read_access_expr scope e) (write_access_pattern scope dst)))
      (access_quantum_primitive scope AMeasure r)
  end.

Fixpoint access_formals (ds : list QDecl) (i : nat) : AccessQEnv :=
  match ds with [] => [] | d::rest =>
    (qdecl_name d,ARegion (AFormal i) [] (qdecl_type d))::access_formals rest (S i) end.

Definition access_global_quantum owner ds : AccessQEnv :=
  match owner with None => [] | Some n => map (fun d =>
    (qdecl_name d,ARegion (AGlobal n (qdecl_name d)) [] (qdecl_type d))) ds end.

Definition access_entry p :=
  {| access_owner:=owner_name p; access_globals:=map decl_name (fieldsC p);
     access_locals:=map decl_name (proc_parameters p);
     access_qenv:=access_formals (proc_qparameters p) 0 ++
       access_global_quantum (owner_name p) (fieldsQ p);
     access_next:=0; access_live:=[] |}.

Definition scan_access_proc p :=
  let body := scan_access_cmd (access_entry p) (proc_body p) in
  access_scope_release (access_entry p) (access_combine body
    (access_primitive (access_exit body) (read_access_expr (access_exit body) (proc_return p)))).

Definition LocalUses p := access_effects (scan_access_proc p).

Definition check_local_access policies p :=
  access_constraints (scan_access_proc p) ++ check_access policies (LocalUses p).

Theorem check_local_access_spec policies p :
  holds (check_local_access policies p) <->
  holds (access_constraints (scan_access_proc p)) /\ StaticAccessAllowed policies (LocalUses p).
Proof. unfold check_local_access. rewrite holds_app, check_access_spec. reflexivity. Qed.

Fixpoint access_view_type v : qreg.qType :=
  match v with ARegion _ _ t => t | APair a b => qreg.QPair (access_view_type a) (access_view_type b) end.

(* Substitution is structural: a formal product may be supplied as a pair of
   unrelated roots. Callee-local roots never become caller-owned globals. *)

Definition access_substitute_effect args (e : AccessEffect) : AccessSummary * Constraints :=
  match snd e with
  | AQLocation (AFormal i) path expected =>
      match nth_error args i with
      | Some v => match access_project path v with
          | Some w =>
              if same_qtype (access_view_type w) expected then (access_quantum (fst e) w,[])
              else ([],[Invalid InvalidQuantumArguments])
          | None => ([],[Invalid InvalidQuantumRegister]) end
      | None => ([],[Invalid InvalidQuantumArguments]) end
  | AQLocation (ALocal _) _ _ =>
      match fst e with AAllocate | ARelease => ([(fst e,AInternal)],[]) | _ => ([],[]) end
  | _ => ([e],[]) end.

Definition access_substitute args effects :=
  fold_right access_join ([],[]) (map (access_substitute_effect args) effects).

Fixpoint access_type_project (path : list bool) (t : qreg.qType) :=
  match path with [] => Some t | bit::rest =>
    match t with qreg.QPair a b => access_type_project rest (if bit then b else a)
    | _ => None end end.

Definition access_layout_containsb p t q u :=
  if prefixb p q then
    match access_type_project (skipn (List.length p) q) t with
    | Some projected => same_qtype projected u | None => false end
  else false.

Definition access_atom_containsb a b :=
  match a,b with
  | ACModule n,_ => access_named n b
  | ACPrivate n,ACPrivate m => String.eqb n m
  | ACField n x,ACField m y => String.eqb n m && String.eqb x y
  | AQLocation r p t,AQLocation s q u =>
      access_root_eqb r s && access_layout_containsb p t q u
  | _,_ => false end.

Fixpoint access_summary_quantum_coveredb summary kind root path t :=
  existsb (fun e => access_kind_eqb kind (fst e) &&
    access_atom_containsb (snd e) (AQLocation root path t)) summary ||
  match t with qreg.QPair a b =>
    access_summary_quantum_coveredb summary kind root (path ++ [false]) a &&
    access_summary_quantum_coveredb summary kind root (path ++ [true]) b
  | _ => false end.

Definition access_summary_containsb summary (e : AccessEffect) :=
  if access_internal (snd e) then true else
  match snd e with
  | AQLocation r p t => access_summary_quantum_coveredb summary (fst e) r p t
  | atom => existsb (fun candidate => access_kind_eqb (fst e) (fst candidate) &&
      access_atom_containsb (snd candidate) atom) summary end.

Definition access_includedb effects summary := forallb (access_summary_containsb summary) effects.

Definition AccessIncluded effects summary := forall e, In e effects ->
  access_summary_containsb summary e = true.

Lemma access_includedb_spec effects summary :
  access_includedb effects summary = true <-> AccessIncluded effects summary.
Proof. unfold access_includedb, AccessIncluded. apply forallb_forall. Qed.

Definition AccessTable := list (Proc * AccessSummary).

Definition access_call_constraints (table : AccessTable) (summary : AccessSummary) (call : access_callsite) (i : nat) :=
  match nth_error table i with
  | Some (callee,callee_summary) =>
      let substituted := access_substitute (snd call) callee_summary in
      ActualNodeEquation (ProcNode (fst call)) (ProcNode callee) ::
      (snd substituted ++ access_guard (access_includedb (fst substituted) summary))
  | None => [Invalid InvalidIndex] end.

Definition AccessCallValid (table : AccessTable) (summary : AccessSummary) (call : access_callsite) (i : nat) :=
  exists callee callee_summary, nth_error table i = Some (callee,callee_summary) /\
    fst call = callee /\
    holds (snd (access_substitute (snd call) callee_summary)) /\
    AccessIncluded (fst (access_substitute (snd call) callee_summary)) summary.

Lemma access_call_constraints_spec table summary call i :
  holds (access_call_constraints table summary call i) <-> AccessCallValid table summary call i.
Proof.
  unfold access_call_constraints, AccessCallValid.
  destruct (nth_error table i) as [[callee effects]|] eqn:E; simpl.
  - rewrite holds_app, access_guard_spec, access_includedb_spec. split.
    + intros [Hnode [Hsubst Hincluded]]. exists callee,effects.
      split; [reflexivity|]. inversion Hnode. auto.
    + intros [q [qs [Hlookup [Hsame [Hsubst Hincluded]]]]].
      injection Hlookup as Hq Hqs. subst. auto.
  - split; [tauto|]. intros [q [qs [Hlookup _]]]. discriminate.
Qed.

Fixpoint access_calls_constraints table summary calls indices : Constraints :=
  match calls,indices with
  | [],[] => []
  | c::cs,i::is => access_call_constraints table summary c i ++
      access_calls_constraints table summary cs is
  | _,_ => [Invalid ArgumentCountMismatch] end.

Lemma access_calls_constraints_spec table summary calls indices :
  holds (access_calls_constraints table summary calls indices) <->
  Forall2 (AccessCallValid table summary) calls indices.
Proof.
  revert indices. induction calls as [|c cs IH]; intros [|i is]; simpl.
  - split; constructor.
  - split; [tauto|intro H; inversion H].
  - split; [tauto|intro H; inversion H].
  - rewrite holds_app, access_call_constraints_spec, IH.
    split; [intros [Hc Hcs]; constructor; assumption|intro H; inversion H; auto].
Qed.

Definition check_access_summary table p summary indices :=
  let scan := scan_access_proc p in
  access_constraints scan ++ access_guard (access_includedb (access_effects scan) summary) ++
    access_calls_constraints table summary (access_calls scan) indices.

Definition AccessSummaryPostfixed table p summary indices :=
  holds (access_constraints (scan_access_proc p)) /\
  AccessIncluded (LocalUses p) summary /\
  Forall2 (AccessCallValid table summary) (access_calls (scan_access_proc p)) indices.

Theorem check_access_summary_spec table p summary indices :
  holds (check_access_summary table p summary indices) <->
  AccessSummaryPostfixed table p summary indices.
Proof.
  unfold check_access_summary, AccessSummaryPostfixed, LocalUses.
  rewrite !holds_app, access_guard_spec, access_includedb_spec,
    access_calls_constraints_spec. tauto.
Qed.

Fixpoint check_access_postfixed table todo rows : Constraints :=
  match todo,rows with
  | [],[] => []
  | (p,summary)::rest,indices::more =>
      check_access_summary table p summary indices ++ check_access_postfixed table rest more
  | _,_ => [Invalid ArgumentCountMismatch] end.

Theorem check_access_postfixed_spec table todo rows :
  holds (check_access_postfixed table todo rows) <->
  Forall2 (fun entry indices => AccessSummaryPostfixed table (fst entry) (snd entry) indices)
    todo rows.
Proof.
  revert rows. induction todo as [|[p summary] rest IH]; intros [|indices more]; simpl.
  - split; constructor.
  - split; [tauto|intro H; inversion H].
  - split; [tauto|intro H; inversion H].
  - rewrite holds_app, check_access_summary_spec, IH.
    split; [intros [Hp Hr]; constructor; assumption|intro H; inversion H; auto].
Qed.

Fixpoint access_argument_typesb params args :=
  match params,args with
  | [],[] => true
  | d::ds,v::vs => same_qtype (qdecl_type d) (access_view_type v) && access_argument_typesb ds vs
  | _,_ => false end.

Definition access_argumentsb p args := access_argument_typesb (proc_qparameters p) args &&
  access_separatedb (flat_map access_regions args).

Definition access_instance_effects args effects :=
  flat_map (access_quantum ABorrow) args ++ fst (access_substitute args effects).

Definition check_instantiated_summary policies p args effects :=
  access_guard (access_argumentsb p args) ++ snd (access_substitute args effects) ++
    check_access policies (access_instance_effects args effects).

Definition InstantiatedAccessAllowed policies p args effects :=
  access_argumentsb p args = true /\ holds (snd (access_substitute args effects)) /\
    StaticAccessAllowed policies (access_instance_effects args effects).

Theorem check_instantiated_summary_spec policies p args effects :
  holds (check_instantiated_summary policies p args effects) <->
  InstantiatedAccessAllowed policies p args effects.
Proof.
  unfold check_instantiated_summary, InstantiatedAccessAllowed.
  rewrite !holds_app, access_guard_spec, check_access_spec. tauto.
Qed.

Definition check_instantiated_access policies p args :=
  access_constraints (scan_access_proc p) ++ check_instantiated_summary policies p args (LocalUses p).

Theorem check_instantiated_access_spec policies p args :
  holds (check_instantiated_access policies p args) <->
  holds (access_constraints (scan_access_proc p)) /\
  InstantiatedAccessAllowed policies p args (LocalUses p).
Proof. unfold check_instantiated_access. rewrite holds_app, check_instantiated_summary_spec. reflexivity. Qed.

Definition check_full_access_root policies table rows root args :=
  check_access_postfixed table table rows ++
  match nth_error table root with
  | Some (p,summary) => check_instantiated_summary policies p args summary
  | None => [Invalid InvalidIndex] end.

Definition FullRootAccessCertified policies table rows root args :=
  Forall2 (fun entry indices => AccessSummaryPostfixed table (fst entry) (snd entry) indices) table rows /\
  exists p summary, nth_error table root = Some (p,summary) /\
    InstantiatedAccessAllowed policies p args summary.

Theorem check_full_access_root_spec policies table rows root args :
  holds (check_full_access_root policies table rows root args) <->
  FullRootAccessCertified policies table rows root args.
Proof.
  unfold check_full_access_root, FullRootAccessCertified.
  rewrite holds_app, check_access_postfixed_spec.
  destruct (nth_error table root) as [[p summary]|] eqn:E; simpl.
  - rewrite check_instantiated_summary_spec. split.
    + intros [Hpost Hallowed]. split; [exact Hpost|]. exists p,summary. auto.
    + intros [Hpost [q [qs [Hlookup Hallowed]]]].
      injection Hlookup as Hq Hqs. subst. auto.
  - split; [tauto|]. intros [_ [p [summary [Hlookup _]]]]. discriminate.
Qed.

(* Small executable regressions for policy coverage, borrowing and scopes. *)

Definition access_allow_all : AccessPolicy :=
  {| access_positive:=None; access_negative:=[] |}.

Definition access_no_resources : AccessPolicy :=
  {| access_positive:=Some []; access_negative:=[] |}.

Definition access_pair_parts : AccessPolicy :=
  {| access_positive:=Some [QRegion "M" "q" [false]; QRegion "M" "q" [true]];
     access_negative:=[] |}.

Example access_pair_union_coverage :
  access_admittedb access_pair_parts
    (AQLocation (AGlobal "M" "q") [] (qreg.QPair qreg.QBool qreg.QBool)) = true.
Proof. reflexivity. Qed.

Example access_partial_negative_rejects_whole :
  access_admittedb {| access_positive:=None; access_negative:=[QRegion "M" "q" [false]] |}
    (AQLocation (AGlobal "M" "q") [] (qreg.QPair qreg.QBool qreg.QBool)) = false.
Proof. reflexivity. Qed.

Example access_forged_pair_layout_rejected :
  access_includedb [(AGate,AQLocation (AGlobal "M" "q") [] qreg.QBool)]
    [(AGate,AQLocation (AGlobal "M" "q") [] (qreg.QPair qreg.QBool qreg.QBool))] = false.
Proof. reflexivity. Qed.

Example access_formal_pair_projection :
  access_substitute [APair (ARegion (AGlobal "A" "a") [] qreg.QBool)
    (ARegion (AGlobal "B" "b") [] qreg.QBool)]
    [(AGate,AQLocation (AFormal 0) [false] qreg.QBool)] =
    ([(AGate,AQLocation (AGlobal "A" "a") [] qreg.QBool)],[]).
Proof. reflexivity. Qed.

Example access_missing_formal_not_empty_success :
  snd (access_substitute [] [(AGate,AQLocation (AFormal 0) [] qreg.QBool)]) =
    [Invalid InvalidQuantumArguments].
Proof. reflexivity. Qed.

Definition access_example_scope : AccessScope :=
  {| access_owner:=Some "M"; access_globals:=["x";"y"];
     access_locals:=["parameter"]; access_qenv:=[]; access_next:=0; access_live:=[] |}.

Example access_value_parameter_and_field :
  read_access_expr access_example_scope (EPair (EVar "parameter") (EVar "x")) =
    ([(ARead,ACField "M" "x")],[]).
Proof. reflexivity. Qed.

Example access_unknown_name_retained :
  snd (read_access_expr access_example_scope (EVar "missing")) =
    [Invalid (UnknownTarget "missing")].
Proof. reflexivity. Qed.

Example access_quantum_block_lifetime :
  access_effects (scan_access_cmd access_example_scope
    (CBlock (CQuantumDeclare (qdeclare "local" qreg.QBool)))) =
    [(AAllocate,AQLocation (ALocal 0) [] qreg.QBool);
     (AReset,AQLocation (ALocal 0) [] qreg.QBool);
     (ARelease,AQLocation (ALocal 0) [] qreg.QBool)].
Proof. reflexivity. Qed.

Example access_quantum_block_restores_names :
  access_qenv (access_exit (scan_access_cmd access_example_scope
    (CBlock (CQuantumDeclare (qdeclare "local" qreg.QBool))))) = [].
Proof. reflexivity. Qed.

Print Assumptions check_access_spec.

Print Assumptions check_access_postfixed_spec.

Print Assumptions check_full_access_root_spec.

(* Exact membership gives a compact finite certificate for the independently
   defined union of all finite call unfoldings. Region widening remains
   available above as a separate, conservative resource-coverage operation. *)

Fixpoint access_path_eqb (p q : list bool) :=
  match p,q with [],[] => true | x::xs,y::ys => Bool.eqb x y && access_path_eqb xs ys
  | _,_ => false end.

Definition access_atom_eqb a b :=
  match a,b with
  | ACField n x,ACField m y => String.eqb n m && String.eqb x y
  | ACPrivate n,ACPrivate m | ACModule n,ACModule m => String.eqb n m
  | AQLocation r p t,AQLocation s q u =>
      access_root_eqb r s && access_path_eqb p q && same_qtype t u
  | AInternal,AInternal => true
  | _,_ => false end.

Definition access_effect_eqb (a b : AccessEffect) :=
  access_kind_eqb (fst a) (fst b) && access_atom_eqb (snd a) (snd b).

Lemma access_root_eqb_spec a b : access_root_eqb a b = true <-> a = b.
Proof. unfold access_root_eqb. destruct (access_root_eq_dec a b); intuition discriminate. Qed.

Lemma access_kind_eqb_spec a b : access_kind_eqb a b = true <-> a = b.
Proof. unfold access_kind_eqb. destruct (access_kind_eq_dec a b); intuition discriminate. Qed.

Lemma access_bool_list_eqb_spec p q : access_path_eqb p q = true <-> p = q.
Proof.
  revert q. induction p as [|x xs IH]; intros [|y ys]; simpl; try (intuition discriminate).
  rewrite Bool.andb_true_iff, Bool.eqb_true_iff, IH. split.
  - intros [-> ->]. reflexivity.
  - intro H. inversion H. auto.
Qed.

Lemma access_atom_eqb_spec a b : access_atom_eqb a b = true <-> a = b.
Proof.
  destruct a; destruct b; cbn [access_atom_eqb]; try (intuition discriminate).
  - rewrite Bool.andb_true_iff, !String.eqb_eq. split.
    + intros [-> ->]. reflexivity.
    + intro H. inversion H. auto.
  - rewrite String.eqb_eq. split; intro H; [now subst|now inversion H].
  - rewrite String.eqb_eq. split; intro H; [now subst|now inversion H].
  - rewrite !Bool.andb_true_iff, access_root_eqb_spec, access_bool_list_eqb_spec.
    split.
    + intros [[-> ->] Htype]. apply same_qtype_sound in Htype. now subst.
    + intro H. inversion H. repeat split; try reflexivity. apply same_qtype_refl.
Qed.

Lemma access_effect_eqb_spec a b : access_effect_eqb a b = true <-> a = b.
Proof.
  destruct a as [ka aa],b as [kb ab]. unfold access_effect_eqb; simpl.
  rewrite Bool.andb_true_iff, access_kind_eqb_spec, access_atom_eqb_spec.
  split; [intros [-> ->]; reflexivity|intro H; inversion H; auto].
Qed.

Definition access_exact_includedb effects summary :=
  forallb (fun e => existsb (access_effect_eqb e) summary) effects.

Definition AccessExactIncluded (effects summary : AccessSummary) := forall e, In e effects -> In e summary.

Lemma access_exact_includedb_spec effects summary :
  access_exact_includedb effects summary = true <-> AccessExactIncluded effects summary.
Proof.
  unfold access_exact_includedb, AccessExactIncluded. rewrite forallb_forall.
  split.
  - intros H e Hin. specialize (H e Hin). apply existsb_exists in H.
    destruct H as [x [Hx Heq]]. apply access_effect_eqb_spec in Heq. now subst.
  - intros H e Hin. apply existsb_exists. exists e. split; [now apply H|].
    apply access_effect_eqb_spec. reflexivity.
Qed.

Inductive FullUses : Proc -> AccessEffect -> Prop :=
| FullUsesLocal : forall p e, In e (LocalUses p) -> FullUses p e
| FullUsesCall : forall p call e result,
    In call (access_calls (scan_access_proc p)) -> FullUses (fst call) e ->
    In result (fst (access_substitute_effect (snd call) e)) -> FullUses p result.

Definition FullUsesCovered p summary := forall e, FullUses p e -> In e summary.

Lemma access_substitute_member args effects e result :
  In e effects -> In result (fst (access_substitute_effect args e)) ->
  In result (fst (access_substitute args effects)).
Proof.
  induction effects as [|a rest IH]; simpl; [contradiction|].
  intros [Heq|Hin] Hresult; unfold access_join; simpl; apply in_or_app.
  - subst a. now left.
  - right. now apply (IH Hin).
Qed.

Definition check_exact_access_call (table : AccessTable) summary call i :=
  match nth_error table i with
  | Some (callee,callee_summary) =>
      ActualNodeEquation (ProcNode (fst call)) (ProcNode callee) ::
      (snd (access_substitute (snd call) callee_summary) ++
       access_guard (access_exact_includedb (fst (access_substitute (snd call) callee_summary)) summary))
  | None => [Invalid InvalidIndex] end.

Definition ExactAccessCallValid (table : AccessTable) (summary : AccessSummary) (call : access_callsite) (i : nat) :=
  exists callee callee_summary, nth_error table i = Some (callee,callee_summary) /\
    fst call = callee /\ holds (snd (access_substitute (snd call) callee_summary)) /\
    AccessExactIncluded (fst (access_substitute (snd call) callee_summary)) summary.

Lemma check_exact_access_call_spec table summary call i :
  holds (check_exact_access_call table summary call i) <-> ExactAccessCallValid table summary call i.
Proof.
  unfold check_exact_access_call, ExactAccessCallValid.
  destruct (nth_error table i) as [[callee effects]|] eqn:E; simpl.
  - rewrite holds_app, access_guard_spec, access_exact_includedb_spec. split.
    + intros [Hnode [Hsubst Hincluded]]. exists callee,effects.
      split; [reflexivity|]. inversion Hnode. auto.
    + intros [q [qs [Hlookup [Hsame [Hsubst Hincluded]]]]].
      injection Hlookup as Hq Hqs. subst. auto.
  - split; [tauto|]. intros [q [qs [Hlookup _]]]. discriminate.
Qed.

Fixpoint check_exact_access_calls table summary calls indices : Constraints :=
  match calls,indices with
  | [],[] => []
  | c::cs,i::is => check_exact_access_call table summary c i ++
      check_exact_access_calls table summary cs is
  | _,_ => [Invalid ArgumentCountMismatch] end.

Lemma check_exact_access_calls_spec table summary calls indices :
  holds (check_exact_access_calls table summary calls indices) <->
  Forall2 (ExactAccessCallValid table summary) calls indices.
Proof.
  revert indices. induction calls as [|c cs IH]; intros [|i is]; simpl.
  - split; constructor.
  - split; [tauto|intro H; inversion H].
  - split; [tauto|intro H; inversion H].
  - rewrite holds_app, check_exact_access_call_spec, IH.
    split; [intros [Hc Hcs]; constructor; assumption|intro H; inversion H; auto].
Qed.

Definition ExactAccessPostfixed table p summary indices :=
  holds (access_constraints (scan_access_proc p)) /\ AccessExactIncluded (LocalUses p) summary /\
  Forall2 (ExactAccessCallValid table summary) (access_calls (scan_access_proc p)) indices.

Definition check_exact_access_summary table p summary indices :=
  access_constraints (scan_access_proc p) ++
  access_guard (access_exact_includedb (LocalUses p) summary) ++
  check_exact_access_calls table summary (access_calls (scan_access_proc p)) indices.

Lemma check_exact_access_summary_spec table p summary indices :
  holds (check_exact_access_summary table p summary indices) <->
  ExactAccessPostfixed table p summary indices.
Proof.
  unfold check_exact_access_summary, ExactAccessPostfixed.
  rewrite !holds_app, access_guard_spec, access_exact_includedb_spec,
    check_exact_access_calls_spec. tauto.
Qed.

(* An abstract row carries the original static contract as a proof premise;
   its body is never inspected. Transparent rows are computed in Gallina. *)

Inductive AccessRow := TransparentAccess : list nat -> AccessRow
  | AbstractAccess : AccessRow.

Definition AccessRowValid (table : AccessTable) (entry : Proc * AccessSummary) row :=
  match row with
  | TransparentAccess indices => ExactAccessPostfixed table (fst entry) (snd entry) indices
  | AbstractAccess => FullUsesCovered (fst entry) (snd entry) end.

Definition AbstractAccessContracts (table : AccessTable) (rows : list AccessRow) :=
  forall entry row, In (entry,row) (combine table rows) -> row = AbstractAccess ->
    FullUsesCovered (fst entry) (snd entry).

Fixpoint check_access_rows table todo rows : Constraints :=
  match todo,rows with
  | [],[] => []
  | entry::rest,TransparentAccess indices::more =>
      check_exact_access_summary table (fst entry) (snd entry) indices ++ check_access_rows table rest more
  | _::rest,AbstractAccess::more => check_access_rows table rest more
  | _,_ => [Invalid ArgumentCountMismatch] end.

Lemma check_access_rows_sound table todo rows :
  AbstractAccessContracts todo rows -> holds (check_access_rows table todo rows) ->
  Forall2 (AccessRowValid table) todo rows.
Proof.
  revert rows. induction todo as [|entry rest IH]; intros [|row more] Habstract Hcheck; simpl in *.
  - constructor.
  - destruct row; cbn [check_access_rows holds constraint_holds] in Hcheck; tauto.
  - cbn [check_access_rows holds constraint_holds] in Hcheck. tauto.
  - destruct row as [indices|].
    + apply holds_app in Hcheck as [Hentry Hrest]. constructor.
      * apply check_exact_access_summary_spec. exact Hentry.
      * apply IH; [|exact Hrest]. intros e r Hin Hr. apply (Habstract e r); [now right|exact Hr].
    + constructor.
      * apply (Habstract entry AbstractAccess); [now left|reflexivity].
      * apply IH; [|exact Hcheck]. intros e r Hin Hr. apply (Habstract e r); [now right|exact Hr].
Qed.

Lemma access_valid_call_lookup table summary calls indices call :
  Forall2 (ExactAccessCallValid table summary) calls indices -> In call calls ->
  exists callee callee_summary, In (callee,callee_summary) table /\ fst call = callee /\
    AccessExactIncluded (fst (access_substitute (snd call) callee_summary)) summary.
Proof.
  intro Hall. induction Hall as [|c i cs is Hvalid Hrest IH]; simpl; [contradiction|].
  intros [Heq|Hin].
  - subst c. destruct Hvalid as [callee [callee_summary [Hlookup [Hsame [_ Hincluded]]]]].
    exists callee,callee_summary. split.
    + apply nth_error_In with i. exact Hlookup.
    + split; assumption.
  - now apply IH.
Qed.

Lemma access_row_lookup table todo rows entry :
  Forall2 (AccessRowValid table) todo rows -> In entry todo ->
  exists row, AccessRowValid table entry row.
Proof.
  intros Hall. induction Hall as [|e row es rs Hvalid Hrest IH]; simpl; [contradiction|].
  intros [Heq|Hin].
  - subst e. now exists row.
  - now apply IH.
Qed.

Theorem access_full_uses_postfixed_sound table rows :
  Forall2 (AccessRowValid table) table rows ->
  forall p e, FullUses p e -> forall summary, In (p,summary) table -> In e summary.
Proof.
  intro Hrows. intros p e Huse. induction Huse as
    [p e Hlocal|p call e result Hcall Huse IH Hresult]; intros summary Hin.
  - destruct (access_row_lookup table table rows (p,summary) Hrows Hin) as [row Hrow].
    destruct row as [indices|]; simpl in Hrow.
    + destruct Hrow as [_ [Hlocalbound _]]. now apply Hlocalbound.
    + apply Hrow. now constructor.
  - destruct (access_row_lookup table table rows (p,summary) Hrows Hin) as [row Hrow].
    destruct row as [indices|]; simpl in Hrow.
    + destruct Hrow as [_ [_ Hcalls]].
      destruct (access_valid_call_lookup table summary _ _ call Hcalls Hcall)
        as [callee [callee_summary [Hcallee [Hsame Hbound]]]].
      apply Hbound. apply (access_substitute_member (snd call) callee_summary e result).
      * apply IH. now rewrite Hsame.
      * exact Hresult.
    + apply Hrow. eapply FullUsesCall; eassumption.
Qed.

Definition check_full_uses_root policies table rows root args :=
  check_access_rows table table rows ++
  match nth_error table root with
  | Some (p,summary) => check_instantiated_summary policies p args summary
  | None => [Invalid InvalidIndex] end.

Theorem check_full_uses_root_sound policies table rows root args :
  AbstractAccessContracts table rows -> holds (check_full_uses_root policies table rows root args) ->
  exists p summary, nth_error table root = Some (p,summary) /\ FullUsesCovered p summary /\
    InstantiatedAccessAllowed policies p args summary.
Proof.
  intros Habstract Hcheck. unfold check_full_uses_root in Hcheck.
  apply holds_app in Hcheck as [Hrows Hroot].
  pose proof (check_access_rows_sound table table rows Habstract Hrows) as Hpost.
  destruct (nth_error table root) as [[p summary]|] eqn:E;
    [|cbn [holds constraint_holds] in Hroot; tauto].
  exists p,summary. split; [reflexivity|]. split.
  - intros e He. eapply access_full_uses_postfixed_sound; [exact Hpost|exact He|].
    apply nth_error_In with root. exact E.
  - apply check_instantiated_summary_spec. exact Hroot.
Qed.

Print Assumptions access_full_uses_postfixed_sound.

Print Assumptions check_full_uses_root_sound.

Definition InstantiatedFullAccessAllowed policies p args :=
  forall e, FullUses p e -> StaticAccessAllowed policies (fst (access_substitute_effect args e)).

Theorem check_full_uses_root_allowed policies table rows root args :
  AbstractAccessContracts table rows -> holds (check_full_uses_root policies table rows root args) ->
  exists p summary, nth_error table root = Some (p,summary) /\
    InstantiatedAccessAllowed policies p args summary /\ InstantiatedFullAccessAllowed policies p args.
Proof.
  intros Habstract Hcheck.
  destruct (check_full_uses_root_sound policies table rows root args Habstract Hcheck)
    as [p [summary [Hlookup [Hcovered Hinstance]]]].
  exists p,summary. split; [exact Hlookup|]. split; [exact Hinstance|].
  intros e Huse result Hresult.
  destruct Hinstance as [_ [_ Hallowed]]. apply Hallowed.
  unfold access_instance_effects. apply in_or_app. right.
  exact (access_substitute_member args summary e result (Hcovered e Huse) Hresult).
Qed.

Print Assumptions check_full_uses_root_allowed.


Definition ModuleUses (M : ModuleObj) (V : list Proc) e :=
  exists p, In p V /\ Own M p /\ FullUses p e.

Definition LocalModuleUses (M : ModuleObj) (V : list Proc) e :=
  exists p, In p V /\ Own M p /\ In e (LocalUses p).
