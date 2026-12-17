(**md
# Module types and concrete modules

HB structures use actual `ModuleObj` values as carriers. `WFModule` supplies
complete well-formedness; named, owned and signature-constrained entries form
Counter and Client views. Examples check diamond inheritance, canonical
inference, parameterized modules, fixed external calls and optional permissions.
*)

From HB Require Import structures.
From Stdlib Require Import List String Arith.
From quantum.crypto_lang Require Import syntax typing permission.
Import ListNotations.
Open Scope string_scope.
Unset Universe Polymorphism.

(* WF includes the actual dependency graph, all local typing conditions,
   ownership and shared schemas. ModuleWF is a Prop; WFModule is its packed view. *)

HB.mixin Record IsModuleWF (M : ModuleObj) := {
  wf_module : ModuleWF M
}.

HB.structure Definition WFModule := { M of IsModuleWF M }.

(* Examples: interfaces, implementations and their registrations. *)

(* Example implementation: counters and their typing/WF certificates. *)
Definition UpdateSignature (p : Proc) : Prop :=
  Signature p Classical [(nat : Type)] [] unit.

Definition counter_fields : list VarDecl := [declare "count" nat].

CoFixpoint counter_object (owner : Name) : ModuleObj :=
  ModuleDef owner counter_fields []
    [counter_init owner; counter_add owner; counter_get owner]
with counter_init (owner : Name) : Proc :=
  ProcDef Classical (Some (counter_object owner)) "init" [declare "n" nat] [] unit
    (CAssign (PVar "count") (EVar "n")) eunit
with counter_add (owner : Name) : Proc :=
  ProcDef Classical (Some (counter_object owner)) "add" [declare "n" nat] [] unit
    (CAssign (PVar "count")
      (eapply2 Nat.add (EVar "count") (EVar "n"))) eunit
with counter_get (owner : Name) : Proc :=
  ProcDef Classical (Some (counter_object owner)) "get" [] [] nat CSkip (EVar "count").

Definition MainCounter : ModuleObj := counter_object "Counter".
Definition BackupCounter : ModuleObj := counter_object "Backup".

Lemma counter_init_owned owner : Own (counter_object owner) (counter_init owner).
Proof. split; [left; reflexivity|reflexivity]. Qed.
Lemma counter_add_owned owner : Own (counter_object owner) (counter_add owner).
Proof. split; [right; left; reflexivity|reflexivity]. Qed.
Lemma counter_get_owned owner : Own (counter_object owner) (counter_get owner).
Proof. split; [right; right; left; reflexivity|reflexivity]. Qed.

Example counter_default_context owner :
  [context of counter_get owner] = (counter_fields, []).
Proof. reflexivity. Qed.

Example counter_default_module owner :
  proc_owner (counter_get owner) = Some (counter_object owner).
Proof. reflexivity. Qed.

Lemma counter_init_sig owner :
  Signature (counter_init owner) Classical [(nat : Type)] [] unit.
Proof. repeat split; reflexivity. Qed.

Lemma counter_add_sig owner : Signature (counter_add owner) Classical [(nat : Type)] [] unit.
Proof. repeat split; reflexivity. Qed.
Lemma counter_get_sig owner : Signature (counter_get owner) Classical [] [] nat.
Proof. repeat split; reflexivity. Qed.

Lemma update_call_local (G : Context) (owner : Origin) (p : Proc) n :
    Signature p Classical [(nat : Type)] [] unit ->
  LocalCmdTyped Classical owner G [] (CCall PIgnore p [enat n] []).
Proof.
  intros [Hkind [Hargs [Hqargs Hresult]]]; simpl.
  split.
  - eapply arguments_types_transport with (ds := [declare "n" nat]).
    + constructor; [constructor|constructor].
    + exact (eq_sym Hargs).
  - split; [split; constructor|]. split; [exact Hkind|].
    destruct (proc_qparameters p); [constructor|discriminate Hqargs].
Qed.

Definition has_type (G : Context) (x : Name) (T : Type) := lookup x G = Some T.

Lemma get_call_local (G : Context) (owner : Origin) (p : Proc) :
    has_type G "result" nat ->
  Signature p Classical [] [] nat ->
  LocalCmdTyped Classical owner G [] (CCall (PVar "result") p [] []).
Proof.
  intros Hlookup [Hkind [Hargs [Hqargs Hresult]]]; simpl.
  split; [destruct (proc_parameters p); [constructor|discriminate Hargs]|].
  split.
  - rewrite Hresult; split; [constructor; exact Hlookup|].
    repeat constructor; simpl; tauto.
  - split; [exact Hkind|].
    destruct (proc_qparameters p); [constructor|discriminate Hqargs].
Qed.

Lemma init_local_typed owner : LocalProcTyped (counter_init owner).
Proof. check_local_types. Qed.
Lemma add_local_typed owner : LocalProcTyped (counter_add owner).
Proof. check_local_types. Qed.
Lemma get_local_typed owner : LocalProcTyped (counter_get owner).
Proof. check_local_types. Qed.
Lemma counter_wf owner : ModuleWF (counter_object owner).
Proof. check_module. Qed.
Lemma counter_declarations owner : ModuleDeclarations (counter_object owner).
Proof. apply module_wf_declarations, counter_wf. Qed.
Example main_declarations : ModuleDeclarations MainCounter.
Proof. apply counter_declarations. Qed.
Example backup_declarations : ModuleDeclarations BackupCounter.
Proof. apply counter_declarations. Qed.
Example main_wf : ModuleWF MainCounter.
Proof. apply counter_wf. Qed.
Example backup_wf : ModuleWF BackupCounter.
Proof. apply counter_wf. Qed.
Lemma init_typed owner : ProcTyped (counter_init owner).
Proof. eapply module_wf_member_typed; [apply counter_wf|apply counter_init_owned]. Qed.
Lemma add_typed owner : ProcTyped (counter_add owner).
Proof. eapply module_wf_member_typed; [apply counter_wf|apply counter_add_owned]. Qed.
Lemma get_typed owner : ProcTyped (counter_get owner).
Proof. eapply module_wf_member_typed; [apply counter_wf|apply counter_get_owned]. Qed.
Example main_get_checked_at_default : [typed counter_get "Counter"].
Proof. apply get_typed. Qed.

(* Example registrations: concrete well-formed counters. *)
HB.instance Definition main_is_wf := IsModuleWF.Build MainCounter main_wf.
HB.instance Definition backup_is_wf := IsModuleWF.Build BackupCounter backup_wf.

(* Example interfaces: named counter entries and their inheritance. *)

HB.mixin Record HasGet (M : ModuleObj) & WFModule M := {
  get : Proc;
  get_named : proc_name get = "get";
  get_owned : Own M get;
  get_sig : Signature get Classical [] [] nat
}.

HB.structure Definition ReadCounter := { M of WFModule M & HasGet M }.

HB.mixin Record HasInit (M : ModuleObj) & ReadCounter M := {
  init : Proc;
  init_named : proc_name init = "init";
  init_owned : Own M init;
  init_sig : UpdateSignature init
}.

HB.structure Definition ResetCounter := { M of ReadCounter M & HasInit M }.

HB.mixin Record HasAdd (M : ModuleObj) & ReadCounter M := {
  add : Proc;
  add_named : proc_name add = "add";
  add_owned : Own M add;
  add_sig : UpdateSignature add
}.

HB.structure Definition AddingCounter := { M of ReadCounter M & HasAdd M }.

HB.structure Definition Counter := { M of ResetCounter M & AddingCounter M }.

Definition read_via_reset (M : Counter.type) : ReadCounter.type :=
  (M : ResetCounter.type).
Definition read_via_add (M : Counter.type) : ReadCounter.type :=
  (M : AddingCounter.type).

Example diamond_same_get (M : Counter.type) :
  @get (read_via_reset M) = @get (read_via_add M).
Proof. reflexivity. Qed.

Example diamond_same_module (M : Counter.type) :
  (read_via_reset M : ModuleObj) = (read_via_add M : ModuleObj).
Proof. reflexivity. Qed.

(* This independently declared interface intentionally chooses its own Proc. *)

HB.mixin Record HasPeek (M : ModuleObj) & WFModule M := {
  peek : Proc;
  peek_named : proc_name peek = "get";
  peek_owned : Own M peek;
  peek_sig : Signature peek Classical [] [] nat
}.

HB.structure Definition PeekCounter := { M of WFModule M & HasPeek M }.
HB.structure Definition BothReads := { M of ReadCounter M & PeekCounter M }.

Lemma independent_same_named_get (M : BothReads.type) : @get M = @peek M.
Proof.
  eapply well_formed_named_entry_unique with (label := "get").
  - apply module_wf_declarations ; exact (@wf_module M).
  - exact (@get_owned M).
  - exact (@peek_owned M).
  - exact (@get_named M).
  - exact (@peek_named M).
Qed.

(* Example registrations: concrete implementations of the counter interfaces. *)
HB.instance Definition main_get := HasGet.Build MainCounter
  (counter_get "Counter") eq_refl (counter_get_owned "Counter") (counter_get_sig "Counter").
HB.instance Definition main_init := HasInit.Build MainCounter
  (counter_init "Counter") eq_refl (counter_init_owned "Counter") (counter_init_sig "Counter").
HB.instance Definition main_add := HasAdd.Build MainCounter
  (counter_add "Counter") eq_refl (counter_add_owned "Counter") (counter_add_sig "Counter").
HB.instance Definition main_peek := HasPeek.Build MainCounter
  (counter_get "Counter") eq_refl (counter_get_owned "Counter") (counter_get_sig "Counter").
HB.instance Definition backup_get := HasGet.Build BackupCounter
  (counter_get "Backup") eq_refl (counter_get_owned "Backup") (counter_get_sig "Backup").
HB.instance Definition backup_init := HasInit.Build BackupCounter
  (counter_init "Backup") eq_refl (counter_init_owned "Backup") (counter_init_sig "Backup").
HB.instance Definition backup_add := HasAdd.Build BackupCounter
  (counter_add "Backup") eq_refl (counter_add_owned "Backup") (counter_add_sig "Backup").

Definition use_get (O : ReadCounter.type) : Proc := @get O.
Example infer_main : use_get MainCounter = counter_get "Counter".
Proof. reflexivity. Qed.
Example infer_backup : use_get BackupCounter = counter_get "Backup".
Proof. reflexivity. Qed.

(* Example implementation: a parameterized client with a fixed external call. *)
Definition client_fields : list VarDecl := [declare "runs" nat].

CoFixpoint Client (O : Counter.type) : ModuleObj :=
  ModuleDef "Client" client_fields [] [client_main O]
with client_main (O : Counter.type) : Proc :=
  ProcDef Classical (Some (Client O)) "main" [] [] nat
    (cseq [
      CAssign (PVar "runs") (enat 1);
      CDeclare (declare "result" nat) None;
      CCall PIgnore (counter_init "Backup") [enat 10] [];
      CCall PIgnore (@init O) [enat 10] [];
      CCall PIgnore (@add O) [enat 3] [];
      CCall (PVar "result") (@get O) [] []
    ]) (EVar "result").

(* Example interface: the client entry. *)

HB.mixin Record HasMain (M : ModuleObj) & WFModule M := {
  main : Proc;
  main_named : proc_name main = "main";
  main_owned : Own M main;
  main_sig : Signature main Classical [] [] nat
}.

HB.structure Definition ClientType := { M of WFModule M & HasMain M }.
Lemma client_main_owned O : Own (Client O) (client_main O).
Proof. split; [left; reflexivity|reflexivity]. Qed.

Example client_default_context (O : Counter.type) :
  [context of client_main O] = (client_fields, []).
Proof. reflexivity. Qed.

Example client_default_module (O : Counter.type) :
  proc_owner (client_main O) = Some (Client O).
Proof. reflexivity. Qed.

Lemma client_main_sig O : Signature (client_main O) Classical [] [] nat.
Proof. repeat split; reflexivity. Qed.

Example actual_fixed_and_parameter_calls O :
  calls (proc_body (client_main O)) =
    [counter_init "Backup"; @init O; @add O; @get O].
Proof. reflexivity. Qed.

Lemma client_local_typed (O : Counter.type) : LocalProcTyped (client_main O).
Proof.
  unfold LocalProcTyped, ProcBodyTyped.
  change (NoDup ["runs"] /\ (Classical = Classical -> ([] : list QDecl) = []) /\
    LocalCmdTyped Classical (Some (Client O)) client_fields []
      (proc_body (client_main O)) /\
    ExprTyped [declare "result" nat; declare "runs" nat] (EVar "result") nat).
  split; [repeat constructor; simpl; tauto|]. split; [intro H; reflexivity|]. split.
  - cbn [client_main cseq LocalCmdTyped context_after qcontext_after client_fields].
    split; [exists nat; split; [split; [constructor; reflexivity|repeat constructor; simpl; tauto]|constructor]|].
    split; [split; [simpl; intuition congruence|exact I]|].
    split; [apply update_call_local, counter_init_sig|].
    split; [apply update_call_local, (@init_sig O)|].
    split; [apply update_call_local, (@add_sig O)|].
    split; [apply get_call_local; [reflexivity|apply (@get_sig O)]|exact I].
  - constructor; reflexivity.
Qed.

Lemma client_declarations (O : Counter.type) : ModuleDeclarations (Client O).
Proof.
  split; [change (NoDup ["runs"]); repeat constructor; simpl; tauto|].
  split; [change (NoDup ["main"]); repeat constructor; simpl; tauto|].
  change (Forall (fun p => proc_owner p = Some (Client O)) [client_main O]); repeat constructor.
Qed.

Inductive ClientNode (O : Counter.type) : Node -> Prop :=
| ClientModuleNode : ClientNode O (ModuleNode (Client O))
| ClientEntryNode : ClientNode O (ProcNode (client_main O))
| ClientParameterNode : forall x, Reach (ModuleNode (O : ModuleObj)) x -> ClientNode O x
| ClientFixedNode : forall x, Reach (ModuleNode BackupCounter) x -> ClientNode O x.

Lemma client_node_closed (O : Counter.type) x y :
  ClientNode O x -> Direct x y -> ClientNode O y.
Proof.
  intro H; destruct H as [| |x Hx|x Hx]; intro Hy.
  - change (In y [ProcNode (client_main O)]) in Hy.
    destruct Hy as [<-|[]]; constructor.
  - change (In y [ModuleNode (Client O); ProcNode (counter_init "Backup");
      ProcNode (@init O); ProcNode (@add O); ProcNode (@get O)]) in Hy.
    destruct Hy as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + constructor.
    + apply ClientFixedNode, reach_direct, direct_member; now left.
    + apply ClientParameterNode, reach_direct, direct_member; exact (proj1 (@init_owned O)).
    + apply ClientParameterNode, reach_direct, direct_member; exact (proj1 (@add_owned O)).
    + apply ClientParameterNode, reach_direct, direct_member; exact (proj1 (@get_owned O)).
  - apply ClientParameterNode; eapply reach_trans; [exact Hx|now apply reach_direct].
  - apply ClientFixedNode; eapply reach_trans; [exact Hx|now apply reach_direct].
Qed.

Lemma client_wf (O : Counter.type) :
  SharedSchemaCoherent (ModuleNode (Client O)) -> ModuleWF (Client O).
Proof.
  intro Hshare; pose proof (@wf_module O) as HO; split; [|exact Hshare].
  intros x Hx.
  assert (HC : ClientNode O x).
  { eapply (reach_preserves_closed (ClientNode O) (client_node_closed O));
      [exact Hx|constructor]. }
  clear Hx; destruct HC as [| |x Hx|x Hx].
  - apply client_declarations.
  - split; [apply client_main_owned|apply client_local_typed].
  - exact (proj1 HO x Hx).
  - exact (proj1 backup_wf x Hx).
Qed.

(* Concrete dependency closure and local checks are generated automatically. *)
Example concrete_client_wf : ModuleWF (Client MainCounter).
Proof. check_module. Qed.
Lemma concrete_client_shared : SharedSchemaCoherent (ModuleNode (Client MainCounter)).
Proof. exact (graph_wf_shared _ concrete_client_wf). Qed.
Example concrete_client_checked_at_default : [typed client_main MainCounter].
Proof. eapply module_wf_member_typed; [exact concrete_client_wf|apply client_main_owned]. Qed.

(* A generic client can be packed once its sharing compatibility is supplied.
   These registrations are local; no global canonical invents that premise. *)
Section CompatibleClient.
Variable O : Counter.type.
Variable shared : SharedSchemaCoherent (ModuleNode (Client O)).
#[local] HB.instance Definition client_is_wf :=
  IsModuleWF.Build (Client O) (client_wf O shared).

#[local] HB.instance Definition client_instance :=
  HasMain.Build (Client O) (client_main O) eq_refl
    (client_main_owned O) (client_main_sig O).

Definition checked_client_view : ClientType.type :=
  ClientType.Pack (Client O) (ClientType.on (Client O)).
Definition use_main (M : ClientType.type) := @main M.
Example infer_parameterized : use_main (Client O) = client_main O.
Proof. reflexivity. Qed.
End CompatibleClient.

HB.instance Definition concrete_client_is_wf :=
  IsModuleWF.Build (Client MainCounter) concrete_client_wf.

HB.instance Definition concrete_client_instance :=
  HasMain.Build (Client MainCounter) (client_main MainCounter) eq_refl
    (client_main_owned MainCounter) (client_main_sig MainCounter).

Example infer_concrete_client : use_main (Client MainCounter) = client_main MainCounter.
Proof. reflexivity. Qed.
Example parameterized_owner O P : module_name (Client O) = module_name (Client P).
Proof. reflexivity. Qed.
Example parameterized_schema O P : module_globals (Client O) = module_globals (Client P).
Proof. reflexivity. Qed.

Definition client_permission : Permission := fun A p B q =>
  A = Some (Client MainCounter) /\ p = client_main MainCounter /\
  ((B = Some BackupCounter /\ q = counter_init "Backup") \/
   (B = Some MainCounter /\
    In q [counter_init "Counter"; counter_add "Counter"; counter_get "Counter"])).

Lemma leaf_audited p : calls (proc_body p) = [] -> Audit client_permission p.
Proof.
  intro Hleaf; apply audit_intro.
  - intros q Hq; unfold DirectCall in Hq; rewrite Hleaf in Hq; contradiction.
  - intros q Hq; unfold DirectCall in Hq; rewrite Hleaf in Hq; contradiction.
Qed.

Example client_audited : Audit client_permission (client_main MainCounter).
Proof.
  apply audit_intro.
  - intros q Hq; unfold DirectCall in Hq; rewrite actual_fixed_and_parameter_calls in Hq.
    cbn in Hq; destruct Hq as [<-|[<-|[<-|[<-|[]]]]];
      unfold Allowed, client_permission; repeat split; try reflexivity.
    + left; split; reflexivity.
    + right; split; [reflexivity|now left].
    + right; split; [reflexivity|now right; left].
    + right; split; [reflexivity|now right; right; left].
  - intros q Hq; unfold DirectCall in Hq; rewrite actual_fixed_and_parameter_calls in Hq.
    cbn in Hq; destruct Hq as [<-|[<-|[<-|[<-|[]]]]]; apply leaf_audited; reflexivity.
Qed.

(* Example permission interface: this client-specific policy is optional
   structure on top of WF and entry signatures. *)

HB.mixin Record HasClientPermission (M : ModuleObj) & ClientType M := {
  main_allowed : Audit client_permission (@main M)
}.

HB.structure Definition RestrictedClientType := { M of ClientType M & HasClientPermission M }.
HB.instance Definition concrete_client_permission :=
  HasClientPermission.Build (Client MainCounter) client_audited.

Example restricted_client_wf (M : RestrictedClientType.type) :
  ModuleWF (M : ModuleObj).
Proof. exact (@wf_module M). Qed.

Example restricted_client_authorized (M : RestrictedClientType.type) :
  Audit client_permission (@main M).
Proof. exact (@main_allowed M). Qed.

Definition standalone_id : Proc :=
  ProcDef Classical None "id" [declare "n" nat] [] nat CSkip (EVar "n").
Example standalone_default_context : [context of standalone_id] = ([], []).
Proof. reflexivity. Qed.
Definition UnregisteredModule : ModuleObj := ModuleDef "Unregistered" [] [] [].
Definition unregistered : Proc :=
  ProcDef Classical (Some UnregisteredModule) "run" [] [] unit CSkip eunit.
Example unregistered_context : [context of unregistered] = ([], []).
Proof. reflexivity. Qed.
Fail Definition unregistered_owned : Own UnregisteredModule unregistered :=
  conj (or_introl eq_refl) eq_refl.

(* Rejection checks use the same named/owned/signature obligations. *)
Fail Definition wrong_name : proc_name (counter_get "Counter") = "peek" := eq_refl.

Fail Definition wrong_result :
  Signature (counter_get "Counter") Classical [] [] bool := conj eq_refl
    (conj eq_refl (conj eq_refl eq_refl)).

Print Assumptions diamond_same_get.
Print Assumptions independent_same_named_get.
Print Assumptions concrete_client_wf.
Print Assumptions restricted_client_authorized.


(* Call and resource permission examples. *)

(* Independent modules: A calls C, C calls B, B returns its own secret. *)

CoFixpoint permission_B : ModuleObj :=
  ModuleDef "PermissionB" [declare "secret" nat] [] [permission_b]
with permission_b : Proc :=
  ProcDef Classical (Some permission_B) "b" [] [] nat CSkip (EVar "secret").

CoFixpoint permission_C : ModuleObj :=
  ModuleDef "PermissionC" [] [] [permission_c]
with permission_c : Proc :=
  ProcDef Classical (Some permission_C) "c" [] [] unit
    (CCall PIgnore permission_b [] []) eunit.

CoFixpoint permission_A : ModuleObj :=
  ModuleDef "PermissionA" [] [] [permission_a]
with permission_a : Proc :=
  ProcDef Classical (Some permission_A) "a" [] [] unit
    (CCall PIgnore permission_c [] []) eunit.

Definition permission_table := [permission_a;permission_c;permission_b].
Definition permission_rows := [[1];[2];[]].
Definition source_a := computed_selector_mask (SelectProc permission_a) [Some 0;None;None].
Definition target_b := computed_selector_mask (SelectMembers permission_B) [None;None;Some 0].
Definition deny_b := {| target_allow:=None; target_forbid:=[target_b]; target_scopes:=[] |}.
Definition permission_choices := [[Some 0;None;None];[None;None;Some 0]].

Example permission_example_wf : ModuleWF permission_A.
Proof. check_module. Qed.

Example permission_direct_pass :
  CallRestriction CheckDirect [source_a] deny_b.
Proof.
apply (check_call_restriction_sound CheckDirect permission_table permission_rows
  [source_a] [[0]] deny_b permission_choices).
automatic_finish.
Qed.

Example permission_closure_reject :
  In (Invalid PermissionDenied)
    (check_call_restriction CheckReachable permission_table permission_rows
      [source_a] [[0]] deny_b permission_choices).
Proof. vm_compute; tauto. Qed.

Example permission_full_target_prohibited : ~ ReachableTargets (selected [source_a]) deny_b.
Proof.
intro H.
assert (Hs : selected [source_a] permission_a).
{ exists source_a; split; [now left|now left]. }
assert (Hchain : CallChain permission_a permission_b).
{ eapply ChainStep; [now left|apply ChainDirect; now left]. }
specialize (H permission_a permission_b Hs Hchain).
destruct H as [_ [H _]]. apply H.
exists target_b; split; [now left|now left].
Qed.

CoFixpoint permission_self : Proc :=
  ProcDef Classical None "self" [] [] unit (CCall PIgnore permission_self [] []) eunit.

Example permission_positive_self_cycle : call_positiveb [permission_self] [[0]] 0 0 = true.
Proof. reflexivity. Qed.

Example permission_zero_path_not_positive : call_positiveb [permission_b] [[]] 0 0 = false.
Proof. reflexivity. Qed.

Definition allow_all_access (_ : AccessKind) : AccessPolicy :=
  {| access_positive:=None; access_negative:=[] |}.
Definition deny_secret_access (_ : AccessKind) : AccessPolicy :=
  {| access_positive:=None; access_negative:=[ModuleResources "PermissionB"] |}.

Example permission_local_a_no_secret : check_local_access deny_secret_access permission_a = [].
Proof. reflexivity. Qed.

Example permission_return_reads_secret :
  In (Invalid PermissionDenied) (check_local_access deny_secret_access permission_b).
Proof. vm_compute; tauto. Qed.

Example permission_read_write_distinct :
  check_access (fun k => match k with ARead => allow_all_access k | _ => deny_secret_access k end)
    [(ARead,ACField "PermissionB" "secret")] = [].
Proof. reflexivity. Qed.

Example permission_alias_mask_verified :
  MaskCorrect [permission_b;permission_b]
    (computed_selector_mask (SelectProc permission_b) [Some 0;Some 0]).
Proof. apply check_computed_selector_mask_sound; automatic_finish. Qed.

Example permission_alias_false_mask_rejected :
  ~ holds (check_mask_rows [permission_b;permission_b]
    (SelectProc permission_b) [Some 0;None]).
Proof. intro H; apply check_mask_rows_sound in H.
destruct H as [_ H]. specialize (H 1 permission_b eq_refl).
assert (E : false = true) by (apply (proj2 H); now left). discriminate. Qed.

Definition quantum_children : AccessPolicy :=
  {| access_positive:=Some [QRegion "QOwner" "q" [false];QRegion "QOwner" "q" [true]];
     access_negative:=[] |}.

Example permission_quantum_union_covers_parent :
  access_admittedb quantum_children
    (AQLocation (AGlobal "QOwner" "q") [] (qreg.QPair qreg.QBool qreg.QBool)) = true.
Proof. reflexivity. Qed.

Example permission_quantum_children_do_not_cover_leaf :
  access_admittedb quantum_children
    (AQLocation (AGlobal "QOwner" "q") [] qreg.QBool) = false.
Proof. reflexivity. Qed.

Example permission_quantum_layout_cannot_be_forged :
  access_includedb [(AGate,AQLocation (AGlobal "QOwner" "q") [] qreg.QBool)]
    [(AGate,AQLocation (AGlobal "QOwner" "q") [] (qreg.QPair qreg.QBool qreg.QBool))] = false.
Proof. reflexivity. Qed.

Example permission_quantum_parameter_aliases_actual_root :
  fst (access_substitute
    [ARegion (AGlobal "QOwner" "q") [] (qreg.QPair qreg.QBool qreg.QBool)]
    [(AGate,AQLocation (AFormal 0) [false] qreg.QBool)]) =
  [(AGate,AQLocation (AGlobal "QOwner" "q") [false] qreg.QBool)].
Proof. reflexivity. Qed.

Example permission_quantum_invalid_pair_not_hidden :
  access_resolve [("q",ARegion (AGlobal "QOwner" "q") [] qreg.QBool)]
    (QFst (QPair (QVar "q") (QVar "q"))) = None.
Proof. reflexivity. Qed.

Example permission_quantum_project_then_pair :
  access_registers
    [("a",ARegion (AGlobal "QOwner" "a") [] qreg.QBool);
     ("b",ARegion (AGlobal "QOwner" "b") [] qreg.QBool)]
    [QPair (QFst (QPair (QVar "a") (QVar "b"))) (QVar "b")] =
  Some [APair (ARegion (AGlobal "QOwner" "a") [] qreg.QBool)
    (ARegion (AGlobal "QOwner" "b") [] qreg.QBool)].
Proof. reflexivity. Qed.

Definition permission_access_table : AccessTable :=
  [(permission_a,LocalUses permission_b);(permission_c,LocalUses permission_b);
   (permission_b,LocalUses permission_b)].

Example permission_full_access_allow :
  FullRootAccessCertified allow_all_access permission_access_table permission_rows 0 [].
Proof. apply (proj1 (check_full_access_root_spec _ _ _ _ _)); automatic_finish. Qed.

Example permission_full_access_secret_reject :
  In (Invalid PermissionDenied)
    (check_full_access_root deny_secret_access permission_access_table permission_rows 0 []).
Proof. vm_compute; tauto. Qed.

HB.instance Definition permission_a_is_wf :=
  IsModuleWF.Build permission_A permission_example_wf.

(* Example permission interface for deny_secret_access, not a generic policy. *)

HB.mixin Record HasSecretIsolation (M : ModuleObj) & IsModuleWF M := {
  isolated_local_access : forall p, In p (module_procedures M) ->
    StaticAccessAllowed deny_secret_access (LocalUses p)
}.

HB.structure Definition SecretIsolatedModule := { M of IsModuleWF M & HasSecretIsolation M }.

Lemma permission_a_isolated : forall p, In p (module_procedures permission_A) ->
  StaticAccessAllowed deny_secret_access (LocalUses p).
Proof.
  intros p [<-|[]]. apply (proj1 (check_local_access_spec _ _)).
  exact I.
Qed.

HB.instance Definition permission_a_isolation :=
  HasSecretIsolation.Build permission_A permission_a_isolated.

Example permission_hb_preserves_wf (M : SecretIsolatedModule.type) :
  ModuleWF (M : ModuleObj).
Proof. exact (@wf_module M). Qed.

Example permission_hb_extracts_access (M : SecretIsolatedModule.type) p :
  In p (module_procedures (M : ModuleObj)) -> StaticAccessAllowed deny_secret_access (LocalUses p).
Proof. exact (@isolated_local_access M p). Qed.

(* The matrix computation materializes finite columns, including dense graphs. *)

Example permission_dense_16 :
  call_positiveb (repeat permission_b 16) (repeat (seq 0 16) 16) 0 15 = true.
Proof. time vm_compute; reflexivity. Qed.

Print Assumptions permission_direct_pass.
Print Assumptions permission_full_access_allow.
Print Assumptions permission_hb_extracts_access.

Definition permission_access_rows := map TransparentAccess permission_rows.

Lemma permission_transparent_contracts :
  AbstractAccessContracts permission_access_table permission_access_rows.
Proof.
  intros entry row Hin Hr. subst row. cbn in Hin.
  destruct Hin as [H|[H|[H|[]]]]; discriminate H.
Qed.

Example permission_strict_full_access :
  InstantiatedFullAccessAllowed allow_all_access permission_a [].
Proof.
  pose proof (check_full_uses_root_allowed allow_all_access permission_access_table
    permission_access_rows 0 [] permission_transparent_contracts ltac:(automatic_finish)) as H.
  destruct H as [p [summary [E [_ H]]]].
  cbn [permission_access_table] in E. injection E as <- <-. exact H.
Qed.

Example permission_strict_missing_effect_rejected :
  In (Invalid PermissionDenied)
    (check_full_uses_root allow_all_access
      [(permission_a,[]);(permission_c,[]);(permission_b,[])] permission_access_rows 0 []).
Proof. vm_compute; tauto. Qed.

Section AbstractAccessExample.
Variables (unknown : Proc) (summary : AccessSummary).
Variable original_contract : FullUsesCovered unknown summary.

Example permission_opaque_body_not_scanned :
  check_access_rows [(unknown,summary)] [(unknown,summary)] [AbstractAccess] = [].
Proof. reflexivity. Qed.

Lemma permission_opaque_contract_explicit :
  AbstractAccessContracts [(unknown,summary)] [AbstractAccess].
Proof.
  intros entry row [H|[]] _. inversion H; subst. exact original_contract.
Qed.

End AbstractAccessExample.

Print Assumptions permission_strict_full_access.
