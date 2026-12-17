(**md
# Typing and well-formedness checking

Registers, declarative typing, computed constraint lists, resource checks and
finite dependency-graph well-formedness. Automatic front ends confirm list
items with kernel-checked evidence and preserve unresolved obligations.
*)
From HB Require structures.
From mathcomp Require all_ssreflect all_algebra sesquilinear.
From mathcomp.finmap Require finmap.
From quantum.external Require complex.
From mathcomp.reals Require reals.
From mathcomp.classical Require boolp classical_sets functions cardinality.
From mathcomp.analysis Require topology normedtype sequences.
From quantum Require mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor lfpred quantum hspace summable qreg qmem.
From quantum.dirac Require hstensor.
From quantum.example.relational Require language.
From Stdlib Require Import List String Bool Arith.
From quantum.crypto_lang Require Export syntax.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Unset Universe Polymorphism.

Section NativeCarriers.
Import structures all_ssreflect all_algebra sesquilinear finmap complex reals
  boolp classical_sets functions cardinality topology normedtype sequences
  mcextra mcaextra notation mxpred extnum ctopology svd mxnorm hermitian inhabited
  prodvect tensor lfpred quantum hspace summable qreg qmem hstensor language.

(* The same state, isometry and measurement carriers used by relational.language. *)
Definition Ket (t : qType) := ('NS('Ht t))%type.
Definition Gate (t : qType) := ('FU('Ht t))%type.
Definition Instrument (o t : qType) := ('QM(eval_qtype o; 'Ht t))%type.
Definition Outcome (o : qType) : Type := eval_qtype o.

(* The user-facing distribution is CoqQ's existing normalized distribution. *)
Definition Distribution (T : Type) :=
  language.NDistr (Choice.clone {classic T} _).
End NativeCarriers.

(* Registers *)
(* References are semantic data. A path selects a subsystem of one root;
   false/true select the left/right component of its product structure. *)
Inductive Root := GlobalRoot : Name -> Name -> Root | LocalRoot : nat -> Root.
Definition root_eq_dec (r s : Root) : {r = s} + {r <> s}.
Proof. decide equality; first [apply Nat.eq_dec|apply string_dec]. Defined.
Definition root_eqb r s := if root_eq_dec r s then true else false.
Definition Region := (Root * list bool)%type.

Inductive View :=
| VRegion : Region -> View
| VPair : View -> View -> View.

Definition QEnv := Name -> option View.
Definition empty_qenv : QEnv := fun _ => None.

Definition first (v : View) : View :=
  match v with
  | VRegion (root,path) => VRegion (root,path ++ [false])
  | VPair a _ => a
  end.

Definition second (v : View) : View :=
  match v with
  | VRegion (root,path) => VRegion (root,path ++ [true])
  | VPair _ b => b
  end.

Fixpoint regions (v : View) : list Region :=
  match v with VRegion r => [r] | VPair a b => regions a ++ regions b end.
Definition all_regions (vs : list View) := flat_map regions vs.

Fixpoint prefixb (p q : list bool) : bool :=
  match p, q with
  | [], _ => true
  | x::xs, y::ys => Bool.eqb x y && prefixb xs ys
  | _, _ => false
  end.

Definition Prefix (p q : list bool) := exists suffix, q = p ++ suffix.

Definition overlapb (r s : Region) : bool :=
  root_eqb (fst r) (fst s) &&
  (prefixb (snd r) (snd s) || prefixb (snd s) (snd r)).

Definition Overlap (r s : Region) : Prop :=
  fst r = fst s /\ (Prefix (snd r) (snd s) \/ Prefix (snd s) (snd r)).

Fixpoint separatedb (rs : list Region) : bool :=
  match rs with
  | [] => true
  | r::rest => forallb (fun s => negb (overlapb r s)) rest && separatedb rest
  end.

Fixpoint Separated (rs : list Region) : Prop :=
  match rs with
  | [] => True
  | r::rest => (forall s, In s rest -> ~ Overlap r s) /\ Separated rest
  end.

Lemma prefixb_spec p q : prefixb p q = true <-> Prefix p q.
Proof.
  revert q. induction p as [|x xs IH]; intros [|y ys]; simpl.
  - split; intro H; [exists []; reflexivity|reflexivity].
  - split; intro H; [exists (y::ys); reflexivity|reflexivity].
  - split; [discriminate|intros [suffix H]; discriminate].
  - rewrite Bool.andb_true_iff, Bool.eqb_true_iff, IH.
    split.
    + intros [E [suffix H]]. subst y. exists suffix. simpl. now rewrite H.
    + intros [suffix H]. injection H as E Htail.
      split; [symmetry; exact E|]. exists suffix. exact Htail.
Qed.

Lemma root_eqb_spec r s : root_eqb r s = true <-> r = s.
Proof. unfold root_eqb; destruct (root_eq_dec r s); intuition discriminate. Qed.

Lemma overlapb_spec r s : overlapb r s = true <-> Overlap r s.
Proof.
  unfold overlapb, Overlap. rewrite Bool.andb_true_iff, root_eqb_spec,
    Bool.orb_true_iff, !prefixb_spec. reflexivity.
Qed.

Lemma nonoverlapb_spec r s : negb (overlapb r s) = true <-> ~ Overlap r s.
Proof.
  split.
  - intros H E. apply overlapb_spec in E. rewrite E in H. discriminate.
  - intro H. destruct (overlapb r s) eqn:E; [|reflexivity].
    exfalso. apply H. now apply overlapb_spec.
Qed.

Theorem separatedb_spec rs : separatedb rs = true <-> Separated rs.
Proof.
  induction rs as [|r rest IH]; simpl; [tauto|].
  rewrite Bool.andb_true_iff, IH, forallb_forall.
  split; intros [H Hrest]; split; [|exact Hrest| |exact Hrest].
  - intros s Hin. apply nonoverlapb_spec. now apply H.
  - intros s Hin. apply nonoverlapb_spec. now apply H.
Qed.

Definition checked_view (v : View) : option View :=
  if separatedb (regions v) then Some v else None.

(* Check every constructed register. Projection first checks its operand,
   so fst(pair(q,q)) cannot hide an invalid intermediate register. *)

Fixpoint resolve (env : QEnv) (r : QReg) : option View :=
  match r with
  | QVar x => match env x with Some v => checked_view v | None => None end
  | QPair a b =>
      match resolve env a, resolve env b with
      | Some va, Some vb => checked_view (VPair va vb)
      | _, _ => None
      end
  | QFst a =>
      match resolve env a with Some v => checked_view (first v) | None => None end
  | QSnd a =>
      match resolve env a with Some v => checked_view (second v) | None => None end
  end.

Fixpoint resolve_many (env : QEnv) (rs : list QReg) : option (list View) :=
  match rs with
  | [] => Some []
  | r::rest =>
      match resolve env r, resolve_many env rest with
      | Some v, Some vs => Some (v::vs)
      | _, _ => None
      end
  end.

(* One implementation checks a call's quantum arguments, or a primitive's
   singleton register. It includes internal and cross-argument overlap. *)

Definition checked_registers env rs : option (list View) :=
  match resolve_many env rs with
  | Some vs => if separatedb (all_regions vs) then Some vs else None
  | None => None
  end.

Theorem checked_registers_spec env rs vs :
  checked_registers env rs = Some vs <->
  resolve_many env rs = Some vs /\ Separated (all_regions vs).
Proof.
  unfold checked_registers.
  destruct (resolve_many env rs) as [ws|] eqn:E; [|split; [discriminate|tauto]].
  destruct (separatedb (all_regions ws)) eqn:H.
  - split.
    + intro Heq. inversion Heq; subst ws. split; [reflexivity|].
      now apply separatedb_spec.
    + intros [Heq _]. now inversion Heq.
  - split; [discriminate|]. intros [Heq Hsep]. inversion Heq; subst ws.
    apply separatedb_spec in Hsep. congruence.
Qed.

Theorem checked_registers_are_separated env rs vs :
  checked_registers env rs = Some vs -> Separated (all_regions vs).
Proof. rewrite checked_registers_spec. tauto. Qed.


Definition put_qenv (env : QEnv) (name : Name) (v : View) : QEnv :=
  fun x => if String.eqb x name then Some v else env x.
Definition merge_qenv (local global : QEnv) : QEnv :=
  fun x => match local x with Some v => Some v | None => global x end.

Fixpoint global_qenv (owner : option Name) (Q : QContext) : QEnv :=
  match owner, Q with
  | Some m, d::ds => put_qenv (global_qenv owner ds) (qdecl_name d)
      (VRegion (GlobalRoot m (qdecl_name d), []))
  | _, _ => empty_qenv
  end.

Fixpoint bind_qargs (params : list QDecl) (args : list View) : option QEnv :=
  match params,args with
  | [],[] => Some empty_qenv
  | d::ds,v::vs =>
      match bind_qargs ds vs with
      | Some env => Some (put_qenv env (qdecl_name d) v)
      | None => None
      end
  | _,_ => None
  end.

Definition RootTypes := Root -> option qreg.qType.
Definition put_root_type (roots : RootTypes) (root : Root) (T : qreg.qType) :=
  fun r => if root_eq_dec r root then Some T else roots r.

Inductive QRegTyped (Q : QContext) : QReg -> qreg.qType -> Prop :=
| R_Var : forall x A, qlookup x Q = Some A -> QRegTyped Q (QVar x) A
| R_Pair : forall r s A B, QRegTyped Q r A -> QRegTyped Q s B ->
    QRegTyped Q (QPair r s) (qreg.QPair A B)
| R_Fst : forall r A B, QRegTyped Q r (qreg.QPair A B) -> QRegTyped Q (QFst r) A
| R_Snd : forall r A B, QRegTyped Q r (qreg.QPair A B) -> QRegTyped Q (QSnd r) B.

(* Quantum type codes admit CoqQ's decidable equality. *)
Definition same_qtype := qreg.qType_eq_op.
Lemma same_qtype_refl t : same_qtype t t = true.
Proof. unfold same_qtype; case (qreg.qType_eqP t t); congruence. Qed.
Lemma same_qtype_sound a b : same_qtype a b = true -> a = b.
Proof. unfold same_qtype; case (qreg.qType_eqP a b); congruence. Qed.

Fixpoint reg_type (Q : QContext) (r : QReg) : option qreg.qType :=
  match r with
  | QVar x => qlookup x Q
  | QPair a b => match reg_type Q a, reg_type Q b with
      | Some A, Some B => Some (qreg.QPair A B) | _,_ => None end
  | QFst s =>
      match reg_type Q s with
      | Some (qreg.QPair A _) => Some A
      | _ => None end
  | QSnd s =>
      match reg_type Q s with
      | Some (qreg.QPair _ B) => Some B
      | _ => None end
  end.

Lemma typed_reg_type Q r T : QRegTyped Q r T -> reg_type Q r = Some T.
Proof.
  intro H; induction H; simpl; try assumption.
  - now rewrite IHQRegTyped1, IHQRegTyped2.
  - now rewrite IHQRegTyped.
  - now rewrite IHQRegTyped.
Qed.

Lemma reg_type_sound Q r T : reg_type Q r = Some T -> QRegTyped Q r T.
Proof.
  revert T. induction r as [x|a IHa b IHb|a IH|a IH]; cbn; intros T H.
  - now constructor.
  - destruct (reg_type Q a) as [ta|] eqn:Ea; try discriminate.
    destruct (reg_type Q b) as [tb|] eqn:Eb; try discriminate.
    inversion H; subst T; constructor; auto.
  - destruct (reg_type Q a) as [t|] eqn:E; try discriminate.
    destruct t; try discriminate.
    inversion H; subst T. econstructor; eauto.
  - destruct (reg_type Q a) as [t|] eqn:E; try discriminate.
    destruct t; try discriminate.
    inversion H; subst T. econstructor; eauto.
Qed.

Theorem register_type_is_unique Q r A B :
  QRegTyped Q r A -> QRegTyped Q r B -> A = B.
Proof. intros HA HB. apply typed_reg_type in HA, HB. rewrite HA in HB. now injection HB. Qed.

(* Views carry no types. Their interpretation respects pairing and projection
   of CoqQ product types; the root schema supplies the initial carriers. *)

Inductive ViewTyped (roots : RootTypes) : View -> qreg.qType -> Prop :=
| V_Root : forall root T, roots root = Some T -> ViewTyped roots (VRegion (root,[])) T
| V_Pair : forall a b A B, ViewTyped roots a A -> ViewTyped roots b B ->
    ViewTyped roots (VPair a b) (qreg.QPair A B)
| V_First : forall v A B, ViewTyped roots v (qreg.QPair A B) -> ViewTyped roots (first v) A
| V_Second : forall v A B, ViewTyped roots v (qreg.QPair A B) -> ViewTyped roots (second v) B.

Definition EnvTyped roots (Q : QContext) (env : QEnv) :=
  forall x T, qlookup x Q = Some T ->
    exists v, env x = Some v /\ ViewTyped roots v T.

Lemma checked_view_identity v w : checked_view v = Some w -> v = w.
Proof. unfold checked_view. destruct (separatedb (regions v)); congruence. Qed.

Theorem resolve_preserves_typing roots Q env r T v :
  EnvTyped roots Q env -> QRegTyped Q r T -> resolve env r = Some v -> ViewTyped roots v T.
Proof.
  intros Henv Hr. revert v. induction Hr; intros v Heq; simpl in Heq.
  - destruct (Henv x A H) as [w [Hw Htype]]. rewrite Hw in Heq.
    apply checked_view_identity in Heq. now subst v.
  - destruct (resolve env r) as [a|] eqn:Ha; [|discriminate].
    destruct (resolve env s) as [b|] eqn:Hb; [|discriminate].
    apply checked_view_identity in Heq. subst v. constructor; auto.
  - destruct (resolve env r) as [w|] eqn:Hw; [|discriminate].
    apply checked_view_identity in Heq. subst v. eapply V_First. now apply IHHr.
  - destruct (resolve env r) as [w|] eqn:Hw; [|discriminate].
    apply checked_view_identity in Heq. subst v. eapply V_Second. now apply IHHr.
Qed.

Theorem bind_qargs_typed roots params args env :
  Forall2 (fun d v => ViewTyped roots v (qdecl_type d)) params args ->
  bind_qargs params args = Some env -> EnvTyped roots params env.
Proof.
  intro H. revert env. induction H; intros env Heq name T Hlookup; simpl in *.
  - discriminate.
  - destruct (bind_qargs l l') as [tail|] eqn:E; [|discriminate].
    inversion Heq; subst env. unfold put_qenv.
    destruct (String.eqb name (qdecl_name x)) eqn:En.
    + injection Hlookup as Et. subst T. exists y. auto.
    + eapply (IHForall2 tail); [reflexivity|exact Hlookup].
Qed.

(* A finite syntax traversal audits instantiated references. Branches and
   loops restore their enclosing environment; fresh names stay reserved. *)

Fixpoint check_command (env : QEnv) (next : nat) (c : Cmd)
    : option (QEnv * nat) :=
  match c with
  | CSeq a b => match check_command env next a with
      | Some (middle,n) => check_command middle n b | None => None end
  | CBlock b | CWhile _ b => match check_command env next b with
      | Some (_,n) => Some (env,n) | None => None end
  | CIf _ a b => match check_command env next a with
      | Some (_,n) => match check_command env n b with
          | Some (_,m) => Some (env,m) | None => None end
      | None => None end
  | CQuantumDeclare d => Some
      (put_qenv env (qdecl_name d) (VRegion (LocalRoot next,[])), S next)
  | CCall _ _ _ args => match checked_registers env args with
      | Some _ => Some (env,next) | None => None end
  | CQuantumInit r _ | CQuantumApply _ r | CMeasure _ _ _ r =>
      match checked_registers env [r] with Some _ => Some (env,next) | None => None end
  | _ => Some (env,next)
  end.

Definition entry_references (p : Proc) (args : list View) : option QEnv :=
  if separatedb (all_regions args) then
    match bind_qargs (proc_qparameters p) args with
    | Some local => Some (merge_qenv local (global_qenv (owner_name p) (fieldsQ p)))
    | None => None
    end
  else None.

Definition check_procedure (p : Proc) (args : list View) (next : nat)
    : option nat :=
  match entry_references p args with
  | Some env => match check_command env next (proc_body p) with
      | Some (_, n) => Some n | None => None end
  | None => None
  end.

Definition FreshEnv (env : QEnv) next :=
  forall name v n path, env name = Some v -> In (LocalRoot n,path) (regions v) -> n < next.

Definition ResourceChecked p args next :=
  (forall v n path, In v args -> In (LocalRoot n,path) (regions v) -> n < next) /\
  exists last, check_procedure p args next = Some last.

(* CheckingResults *)

Inductive CheckError :=
| UnknownExpression | UnknownTarget (x : Name) | RepeatedNames
| ArgumentCountMismatch | InvalidCallKind | InvalidQuantumArguments
| ExpectedQuantumProcedure | InvalidQuantumRegister
| InvalidIndex | InvalidClosure | InvalidOwnerMember | PermissionDenied.

Inductive CheckItem : Type :=
| NativeTypeEquation : Type -> Type -> CheckItem
| ActualNodeEquation : Node -> Node -> CheckItem
| ActualNodeDisequality : Node -> Node -> CheckItem
| ActualOwnerEquation : Origin -> Origin -> CheckItem
| ClassicalSchemaEquation : Context -> Context -> CheckItem
| QuantumSchemaEquation : QContext -> QContext -> CheckItem
| Invalid : CheckError -> CheckItem.

Definition Constraints := list CheckItem.

Definition constraint_holds (c : CheckItem) : Prop :=
  match c with
  | NativeTypeEquation A B => A = B
  | ActualNodeEquation x y => x = y
  | ActualNodeDisequality x y => x <> y
  | ActualOwnerEquation A B => A = B
  | ClassicalSchemaEquation G H => G = H
  | QuantumSchemaEquation Q R => Q = R
  | Invalid _ => False
  end.

Fixpoint holds (cs : Constraints) : Prop :=
  match cs with [] => True | c :: rest => constraint_holds c /\ holds rest end.
Lemma holds_app xs ys : holds (xs ++ ys) <-> holds xs /\ holds ys.
Proof. induction xs; simpl; tauto. Qed.

(* A front end removes only items accompanied by kernel-checked evidence. *)

Inductive CheckReduction : Constraints -> Constraints -> Prop :=
| ReductionNil : CheckReduction [] []
| ReductionKeep : forall c xs ys,
    CheckReduction xs ys -> CheckReduction (c :: xs) (c :: ys)
| ReductionConfirm : forall c xs ys,
    constraint_holds c -> CheckReduction xs ys -> CheckReduction (c :: xs) ys.

Theorem check_reduction_sound original residual :
  CheckReduction original residual -> holds residual -> holds original.
Proof. intro R; induction R; simpl; intuition. Qed.

Theorem check_reduction_empty_sound original :
  CheckReduction original [] -> holds original.
Proof. intro R; exact (check_reduction_sound _ _ R I). Qed.

Ltac confirm_check_item :=
  cbn [constraint_holds];
  first [reflexivity
        | lazymatch goal with
          | |- ProcNode ?p <> ProcNode ?q =>
              let H := fresh "node_equality" in
              let E := fresh "proc_equality" in
              intro H; injection H as E;
              first [let D := fresh "different_name" in
                     pose proof (f_equal proc_name E) as D; discriminate D
                    |let D := fresh "different_owner" in
                     pose proof (f_equal owner_name E) as D; discriminate D]
          | |- ModuleNode ?M <> ModuleNode ?N =>
              let H := fresh "node_equality" in
              let E := fresh "module_equality" in
              intro H; injection H as E;
              let D := fresh "different_name" in
              pose proof (f_equal module_name E) as D; discriminate D
          end].

Ltac reduce_check_items :=
  lazymatch goal with
  | |- CheckReduction ?items ?residual =>
      let reduced := eval cbn -[String.eqb] in items in
      change (CheckReduction reduced residual);
      rewrite ?String.eqb_refl;
      lazymatch goal with
      | |- CheckReduction ?normalized ?remaining =>
          let result := eval cbn in normalized in
          change (CheckReduction result remaining);
          lazymatch result with
          | [] => apply ReductionNil
          | ?c :: ?rest =>
              first [apply ReductionConfirm;
                     [confirm_check_item | reduce_check_items]
                    |apply ReductionKeep; reduce_check_items]
          end
      end
  end.

(* Checking *)
(* Declarative checking over native carriers, not a decision procedure for
   equality of Rocq types. Syntax carries no checking-context indices. *)

Inductive ExprTyped (G : Context) : Expr -> Type -> Prop :=
| T_Var : forall x (T : Type), lookup x G = Some T -> ExprTyped G (EVar x) T
| T_Native : forall (T : Type) (v : T), ExprTyped G (ENative v) T
| T_Apply : forall (A B : Type) (f : A -> B) e,
    ExprTyped G e A -> ExprTyped G (EApply f e) B
| T_Pair : forall (A B : Type) e f,
    ExprTyped G e A -> ExprTyped G f B -> ExprTyped G (EPair e f) (A * B)%type.

Inductive PatternTyped (G : Context) : Pattern -> Type -> Prop :=
| T_Ignore : forall T : Type, PatternTyped G PIgnore T
| T_Target : forall x (T : Type), lookup x G = Some T -> PatternTyped G (PVar x) T
| T_TargetPair : forall (A B : Type) p q,
    PatternTyped G p A -> PatternTyped G q B ->
    PatternTyped G (PPair A B p q) (A * B)%type.

Fixpoint pattern_targets (p : Pattern) : list Name :=
  match p with
  | PIgnore => []
  | PVar x => [x]
  | PPair _ _ a b => pattern_targets a ++ pattern_targets b
  end.

Definition TargetTyped (G : Context) (p : Pattern) (T : Type) : Prop :=
  PatternTyped G p T /\ NoDup (pattern_targets p).

Inductive ArgumentsTyped (G : Context) : list Expr -> list VarDecl -> Prop :=
| T_ArgsNil : ArgumentsTyped G [] []
| T_ArgsCons : forall e es d ds,
    ExprTyped G e (decl_type d) -> ArgumentsTyped G es ds ->
    ArgumentsTyped G (e :: es) (d :: ds).

Fixpoint result_carrier (G : Context) (e : Expr) : option Type :=
  match e with
  | EVar x => lookup x G
  | @ENative T _ => Some T
  | @EApply A B _ _ => Some B
  | EPair a b =>
      match result_carrier G a, result_carrier G b with
      | Some A, Some B => Some (A * B)%type
      | _, _ => None
      end
  end.

Lemma typed_result_carrier G e T :
  ExprTyped G e T -> result_carrier G e = Some T.
Proof.
  intro H; induction H; simpl; try reflexivity; try assumption.
  now rewrite IHExprTyped1, IHExprTyped2.
Qed.

Theorem expression_type_is_unique G e A B :
  ExprTyped G e A -> ExprTyped G e B -> A = B.
Proof.
  intros HA HB. apply typed_result_carrier in HA, HB.
  rewrite HA in HB. now injection HB.
Qed.

Theorem unknown_variable_is_rejected G x T :
  lookup x G = None -> ~ ExprTyped G (EVar x) T.
Proof.
  intros Hnone Htype. apply typed_result_carrier in Htype.
  simpl in Htype. rewrite Hnone in Htype. discriminate.
Qed.

Theorem arguments_have_parameter_arity G es ds :
  ArgumentsTyped G es ds -> List.length es = List.length ds.
Proof. intro H; induction H; simpl; congruence. Qed.

(* Callers use parameter carriers, not the callee's chosen binder names.
   This transports an argument proof across an interface signature. *)

Theorem arguments_types_transport G es ds ds' :
  ArgumentsTyped G es ds ->
  map decl_type ds = map decl_type ds' -> ArgumentsTyped G es ds'.
Proof.
  intros H. revert ds'. induction H; intros ds' E; destruct ds'; simpl in E;
    try discriminate.
  - constructor.
  - injection E as Etype Etail. constructor.
    + rewrite <- Etype. exact H.
    + apply IHArgumentsTyped. exact Etail.
Qed.

Inductive QArgumentsTyped (Q : QContext) :
    list QReg -> list QDecl -> Prop :=
| T_QArgsNil : QArgumentsTyped Q [] []
| T_QArgsCons : forall r rs d ds,
    QRegTyped Q r (qdecl_type d) -> QArgumentsTyped Q rs ds ->
    QArgumentsTyped Q (r::rs) (d::ds).

Fixpoint LocalCmdTyped (kind : ProcKind) (owner : Origin)
    (G : Context) (Q : QContext) (c : Cmd) : Prop :=
  match c with
  | CSkip | CAbort => True
  | CSeq a b => LocalCmdTyped kind owner G Q a /\
      LocalCmdTyped kind owner (context_after G a) (qcontext_after Q a) b
  | CBlock b => LocalCmdTyped kind owner G Q b
  | CDeclare d init => ~ In (decl_name d) (names G ++ qnames Q) /\
      match init with None => True | Some e => ExprTyped G e (decl_type d) end
  | CAssign p e => exists T : Type, TargetTyped G p T /\ ExprTyped G e T
  | CSample T p e => TargetTyped G p T /\ ExprTyped G e (Distribution T)
  | CIf e yes no => ExprTyped G e bool /\
      LocalCmdTyped kind owner G Q yes /\ LocalCmdTyped kind owner G Q no
  | CWhile e b => ExprTyped G e bool /\ LocalCmdTyped kind owner G Q b
  | CCall dst p args qargs =>
      ArgumentsTyped G args (proc_parameters p) /\ TargetTyped G dst (proc_result p) /\
      kind_allows kind (proc_kind p) /\ QArgumentsTyped Q qargs (proc_qparameters p)
  | CQuantumDeclare d => kind = Quantum /\
      ~ In (qdecl_name d) (names G ++ qnames Q)
  | CQuantumInit r e => kind = Quantum /\
      match reg_type Q r with
      | Some t => ExprTyped G e (Ket t)
      | None => False
      end
  | CQuantumApply e r => kind = Quantum /\
      match reg_type Q r with
      | Some t => ExprTyped G e (Gate t)
      | None => False
      end
  | CMeasure out dst e r => kind = Quantum /\
      match reg_type Q r with
      | Some t => ExprTyped G e (Instrument out t) /\ TargetTyped G dst (Outcome out)
      | None => False
      end
  end.

Definition ProcBodyTyped (p : Proc) (C : Context) (R : QContext) : Prop :=
  let G := proc_parameters p ++ C in
  let Q := proc_qparameters p ++ R in
  NoDup (names G ++ qnames Q) /\
  (proc_kind p = Classical -> proc_qparameters p = []) /\
  LocalCmdTyped (proc_kind p) (proc_owner p) G Q (proc_body p) /\
  ExprTyped (context_after G (proc_body p)) (proc_return p) (proc_result p).

Definition LocalProcTyped (p : Proc) := ProcBodyTyped p (fieldsC p) (fieldsQ p).
Definition ProcTyped (p : Proc) :=
  forall q, CallReach p q -> LocalProcTyped q.

Definition CmdTyped (kind : ProcKind) (owner : Origin)
    (G : Context) (Q : QContext) (c : Cmd) :=
  LocalCmdTyped kind owner G Q c /\
  forall q, In q (calls c) -> ProcTyped q.

Lemma proc_typed_local p : ProcTyped p -> LocalProcTyped p.
Proof. intro H; apply H; constructor. Qed.
Lemma proc_typed_reachable p q : ProcTyped p -> CallReach p q -> ProcTyped q.
Proof. intros H Hpq r Hqr; apply H; eapply call_reach_trans; eassumption. Qed.

Lemma procedure_callees_checked p q :
  ProcTyped p -> In q (calls (proc_body p)) -> ProcTyped q.
Proof.
  intros H Hq; apply (proc_typed_reachable p q H).
  now apply call_reach_direct.
Qed.

Lemma proc_typed_iff_body p : ProcTyped p <->
  ProcBodyTyped p (fieldsC p) (fieldsQ p) /\
  (forall q, DirectCall p q -> ProcTyped q).
Proof.
  split.
  - intro H; split; [now apply proc_typed_local|].
    intros q Hq; now apply (procedure_callees_checked p q H).
  - intros [Hp Hnext] q Hpq; destruct Hpq as [p|p r q Hpr Hrq].
    + exact Hp.
    + exact (Hnext r Hpr q Hrq).
Qed.

CoInductive Typed : Proc -> Prop :=
| TypedNode : forall p, LocalProcTyped p ->
    (forall q, DirectCall p q -> Typed q) -> Typed p.

Lemma typed_local p : Typed p -> LocalProcTyped p.
Proof. intro H; destruct H; assumption. Qed.
Lemma typed_callee p q : Typed p -> DirectCall p q -> Typed q.
Proof. intros H Hq; destruct H; now apply H0. Qed.

Lemma typed_proc_typed p : Typed p -> ProcTyped p.
Proof.
  intros Hp q Hpq; revert Hp; induction Hpq; intro Hp.
  - now apply typed_local.
  - apply IHHpq; eapply typed_callee; eassumption.
Qed.

CoFixpoint proc_typed_typed p (H : ProcTyped p) : Typed p :=
  TypedNode p (proc_typed_local p H)
    (fun q Hpq => proc_typed_typed q (procedure_callees_checked p q H Hpq)).

Theorem typed_iff_proc_typed p : Typed p <-> ProcTyped p.
Proof. split; [apply typed_proc_typed|apply proc_typed_typed]. Qed.

Theorem actual_call_is_checked (kind : ProcKind) (owner : Origin)
    (G : Context) (Q : QContext) (dst : Pattern) (p : Proc)
    (args : list Expr) (qargs : list QReg) :
  CmdTyped kind owner G Q (CCall dst p args qargs) ->
  ProcTyped p /\ ArgumentsTyped G args (proc_parameters p) /\
  TargetTyped G dst (proc_result p) /\ kind_allows kind (proc_kind p) /\
  QArgumentsTyped Q qargs (proc_qparameters p).
Proof. intros [Hsig Hchildren]; split; [apply Hchildren; now left|exact Hsig]. Qed.

Theorem procedure_uses_own_context p : ProcTyped p ->
  NoDup (names (entryC p) ++ qnames (entryQ p)) /\
  (proc_kind p = Classical -> proc_qparameters p = []) /\
  CmdTyped (proc_kind p) (proc_owner p) (entryC p) (entryQ p) (proc_body p) /\
  ExprTyped (context_after (entryC p) (proc_body p)) (proc_return p) (proc_result p).
Proof.
  intro H; destruct (proc_typed_local p H) as [Hn [Hk [Hc Hr]]].
  split; [exact Hn|]; split; [exact Hk|]; split; [|exact Hr].
  split; [exact Hc|].
  intros callee Hcall; now apply (procedure_callees_checked p callee H).
Qed.

Theorem command_callees_checked kind owner G Q c q :
  CmdTyped kind owner G Q c -> In q (calls c) -> ProcTyped q.
Proof. intros [_ H]; apply H. Qed.

Theorem classical_call_is_classical (owner : Origin) (G : Context)
    (Q : QContext) (dst : Pattern) (p : Proc)
    (args : list Expr) (qargs : list QReg) :
  CmdTyped Classical owner G Q (CCall dst p args qargs) -> proc_kind p = Classical.
Proof. intros [[_ [_ [H _]]] _]; exact H. Qed.

Theorem checked_local_context_remains_distinct kind owner G Q c :
  LocalCmdTyped kind owner G Q c -> NoDup (names G ++ qnames Q) ->
  NoDup (names (context_after G c) ++ qnames (qcontext_after Q c)).
Proof.
  revert kind owner G Q; induction c; intros kind owner G Q Htyped Hnames;
    simpl in *; try assumption.
  - eapply IHc2; [exact (proj2 Htyped)|].
    eapply IHc1; [exact (proj1 Htyped)|exact Hnames].
  - constructor; [exact (proj1 Htyped)|exact Hnames].
  - apply (proj2 (NoDup_Add (Add_app (qdecl_name q) (names G) (qnames Q)))).
    split; [exact Hnames|exact (proj2 Htyped)].
Qed.

Theorem checked_context_remains_distinct kind owner G Q c :
  CmdTyped kind owner G Q c -> NoDup (names G ++ qnames Q) ->
  NoDup (names (context_after G c) ++ qnames (qcontext_after Q c)).
Proof. intros [H _] Hn; eapply checked_local_context_remains_distinct; eassumption. Qed.

Theorem context_after_is_unique G c G1 G2 :
  context_after G c = G1 -> context_after G c = G2 -> G1 = G2.
Proof. congruence. Qed.

(* Small proof helpers only; native type equality and expression obligations
   remain ordinary Rocq goals. *)

Ltac expr_type :=
  first [apply T_Var; reflexivity | apply T_Native
        | apply T_Apply; expr_type | apply T_Pair; expr_type].

Ltac pattern_type :=
  first [apply T_Ignore | apply T_Target; reflexivity
        | apply T_TargetPair; pattern_type].

Ltac argument_types :=
  first [apply T_ArgsNil | apply T_ArgsCons; [expr_type|argument_types]].

(* ComputableChecking *)
(* Type equality is recorded, never decided by a fictitious Gallina eqType. *)
Definition equation (A B : Type) := NativeTypeEquation A B.

(* The optional payload is a synthesized type, not a checking verdict. *)

Fixpoint infer_expr (G : Context) (e : Expr) : option (Type * Constraints) :=
  match e with
  | EVar x => match lookup x G with Some T => Some (T, []) | None => None end
  | @ENative T _ => Some (T, [])
  | @EApply A B _ a =>
      match infer_expr G a with
      | Some (T, cs) => Some (B, NativeTypeEquation T A :: cs) | None => None
      end
  | EPair a b =>
      match infer_expr G a, infer_expr G b with
      | Some (A, ca), Some (B, cb) => Some ((A * B)%type, ca ++ cb)
      | _, _ => None
      end
  end.

Theorem infer_expr_sound G e T cs :
  infer_expr G e = Some (T, cs) -> holds cs -> ExprTyped G e T.
Proof.
  revert T cs; induction e as [x|A v|A B f e IH|a IHa b IHb];
    intros T cs E H; simpl in E.
  - destruct (lookup x G) eqn:L; [|discriminate].
    inversion E; subst; constructor; exact L.
  - inversion E; subst; constructor.
  - destruct (infer_expr G e) as [[U us]|] eqn:I; [|discriminate].
    inversion E; subst; simpl in H; destruct H as [-> H].
    apply T_Apply; eapply IH; [reflexivity|exact H].
  - destruct (infer_expr G a) as [[A ca]|] eqn:Ea; [|discriminate].
    destruct (infer_expr G b) as [[B cb]|] eqn:Eb; [|discriminate].
    inversion E; subst; apply holds_app in H; destruct H as [Ha Hb].
    apply T_Pair; [eapply IHa|eapply IHb]; try reflexivity; assumption.
Qed.

Definition check_expr (G : Context) (e : Expr) (expected : Type) : Constraints :=
  match infer_expr G e with
  | Some (T, cs) => NativeTypeEquation T expected :: cs
  | None => [Invalid UnknownExpression]
  end.

Theorem check_expr_sound G e T :
  holds (check_expr G e T) -> ExprTyped G e T.
Proof.
  unfold check_expr; destruct (infer_expr G e) as [[U us]|] eqn:E;
    simpl; intros [H Hcs]; [|contradiction].
  subst U; eapply infer_expr_sound; eassumption.
Qed.

Fixpoint check_pattern (G : Context) (p : Pattern) (T : Type) : Constraints :=
  match p with
  | PIgnore => []
  | PVar x => match lookup x G with
      | Some U => [NativeTypeEquation U T] | None => [Invalid (UnknownTarget x)] end
  | PPair A B a b => NativeTypeEquation T (A * B)%type ::
      (check_pattern G a A ++ check_pattern G b B)
  end.

Fixpoint distinct_names (xs : list Name) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (existsb (String.eqb x) rest) && distinct_names rest
  end.

Lemma check_pattern_sound G p T :
  holds (check_pattern G p T) -> PatternTyped G p T.
Proof.
  revert T; induction p as [|x|A B p IHp q IHq]; intros T; simpl.
  - intros _; constructor.
  - destruct (lookup x G) as [U|] eqn:L; simpl; intros [H _]; [subst U; now constructor|contradiction].
  - intros [-> H]; apply holds_app in H; destruct H as [Ha Hb].
    apply T_TargetPair; [now apply IHp|now apply IHq].
Qed.

Lemma exists_name x xs : existsb (String.eqb x) xs = true <-> In x xs.
Proof.
  rewrite existsb_exists; split.
  - intros [y [Hy E]]; apply String.eqb_eq in E; now subst y.
  - intro H; exists x; split; [exact H|apply String.eqb_refl].
Qed.

Lemma distinct_names_sound xs : distinct_names xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; simpl; intro H; [constructor|].
  apply andb_true_iff in H; destruct H as [H Hs]; constructor; [|now apply IH].
  intro Hin; apply exists_name in Hin; now rewrite Hin in H.
Qed.

Lemma fresh_name x xs : negb (existsb (String.eqb x) xs) = true -> ~ In x xs.
Proof. intros E H; apply exists_name in H; now rewrite H in E. Qed.
Definition guard (test : bool) (reason : CheckError) (cs : Constraints) :=
  if test then cs else Invalid reason :: cs.

Lemma guard_sound test reason cs :
  holds (guard test reason cs) -> test = true /\ holds cs.
Proof. unfold guard; destruct test; simpl; intuition. Qed.

Definition check_target G p T :=
  guard (distinct_names (pattern_targets p)) RepeatedNames (check_pattern G p T).

Lemma check_target_sound G p T :
  holds (check_target G p T) -> TargetTyped G p T.
Proof.
  intro H; apply guard_sound in H; destruct H as [D H]; split.
  - now apply check_pattern_sound.
  - now apply distinct_names_sound.
Qed.

Fixpoint check_arguments (G : Context) (es : list Expr) (ds : list VarDecl) : Constraints :=
  match es, ds with
  | [], [] => []
  | e :: es, d :: ds => check_expr G e (decl_type d) ++ check_arguments G es ds
  | _, _ => [Invalid ArgumentCountMismatch]
  end.

Lemma check_arguments_sound G es ds :
  holds (check_arguments G es ds) -> ArgumentsTyped G es ds.
Proof.
  revert ds; induction es as [|e es IH]; intros [|d ds]; simpl.
  - intros _; constructor.
  - intros [H _]; contradiction.
  - intros [H _]; contradiction.
  - rewrite holds_app; intros [H Hs]; constructor;
      [now apply check_expr_sound|now apply IH].
Qed.

Fixpoint check_qarguments (Q : QContext) (rs : list QReg) (ds : list QDecl) : bool :=
  match rs, ds with
  | [], [] => true
  | r :: rs, d :: ds =>
      match reg_type Q r with
      | Some t => same_qtype t (qdecl_type d) && check_qarguments Q rs ds
      | None => false
      end
  | _, _ => false
  end.

Lemma check_qarguments_sound Q rs ds :
  check_qarguments Q rs ds = true -> QArgumentsTyped Q rs ds.
Proof.
  revert ds; induction rs as [|r rs IH]; intros [|d ds] E; simpl in E;
    try discriminate; [constructor|].
  destruct (reg_type Q r) as [t|] eqn:R; [|discriminate].
  apply andb_true_iff in E; destruct E as [Et Es].
  apply same_qtype_sound in Et; subst t; constructor; [now apply reg_type_sound|now apply IH].
Qed.

Definition kind_allowsb (caller callee : ProcKind) : bool :=
  match caller, callee with Classical, Quantum => false | _, _ => true end.
Lemma kind_allowsb_sound k l : kind_allowsb k l = true -> kind_allows k l.
Proof. destruct k, l; simpl; auto; discriminate. Qed.
Definition quantum_kindb k := match k with Quantum => true | Classical => false end.
Lemma quantum_kindb_sound k : quantum_kindb k = true -> k = Quantum.
Proof. destruct k; simpl; congruence. Qed.

(* Every command is handled. Only the native type equalities are deferred to
   kernel conversion; the call case observes the signature, never its body. *)

Fixpoint check_local_command (kind : ProcKind) (G : Context) (Q : QContext)
    (c : Cmd) : Constraints :=
  match c with
  | CSkip | CAbort => []
  | CSeq a b => check_local_command kind G Q a ++
      check_local_command kind (context_after G a) (qcontext_after Q a) b
  | CBlock b => check_local_command kind G Q b
  | CDeclare d init =>
      guard (negb (existsb (String.eqb (decl_name d)) (names G ++ qnames Q))) RepeatedNames
        (match init with None => [] | Some e => check_expr G e (decl_type d) end)
  | CAssign p e => match infer_expr G e with
      | Some (T, cs) => cs ++ check_target G p T | None => [Invalid UnknownExpression] end
  | CSample T p e => check_target G p T ++ check_expr G e (Distribution T)
  | CIf e a b => check_expr G e bool ++
      (check_local_command kind G Q a ++ check_local_command kind G Q b)
  | CWhile e b => check_expr G e bool ++ check_local_command kind G Q b
  | CCall p f args qargs =>
      guard (kind_allowsb kind (proc_kind f)) InvalidCallKind
      (guard (check_qarguments Q qargs (proc_qparameters f)) InvalidQuantumArguments
        (check_arguments G args (proc_parameters f) ++ check_target G p (proc_result f)))
  | CQuantumDeclare d => guard (quantum_kindb kind) ExpectedQuantumProcedure
      (guard (negb (existsb (String.eqb (qdecl_name d)) (names G ++ qnames Q))) RepeatedNames [])
  | CQuantumInit r e => guard (quantum_kindb kind) ExpectedQuantumProcedure
      (match reg_type Q r with Some t => check_expr G e (Ket t)
       | None => [Invalid InvalidQuantumRegister] end)
  | CQuantumApply e r => guard (quantum_kindb kind) ExpectedQuantumProcedure
      (match reg_type Q r with Some t => check_expr G e (Gate t)
       | None => [Invalid InvalidQuantumRegister] end)
  | CMeasure o p e r => guard (quantum_kindb kind) ExpectedQuantumProcedure
      (match reg_type Q r with
      | Some t => check_expr G e (Instrument o t) ++ check_target G p (Outcome o)
      | None => [Invalid InvalidQuantumRegister] end)
  end.

Theorem check_local_command_sound kind owner G Q c :
  holds (check_local_command kind G Q c) -> LocalCmdTyped kind owner G Q c.
Proof.
  revert kind G Q; induction c as
    [| |a IHa b IHb|b IH|d init|p e|T p e|e a IHa b IHb|e b IH|
     p f args qargs|d|r e|e r|o p e r]; intros kind G Q H;
      cbn [check_local_command LocalCmdTyped] in H |- *.
  - exact I.
  - exact I.
  - apply holds_app in H; destruct H as [Ha Hb]; split; [now apply IHa|now apply IHb].
  - now apply IH.
  - apply guard_sound in H; destruct H as [F H]; split; [now apply fresh_name|].
    destruct init; [now apply check_expr_sound|exact I].
  - destruct (infer_expr G e) as [[T ce]|] eqn:Ie;
      [|simpl in H; tauto].
    apply holds_app in H; destruct H as [He Hp]; exists T; split.
    + now apply check_target_sound.
    + eapply infer_expr_sound; eassumption.
  - apply holds_app in H; destruct H as [Hp He]; split;
      [now apply check_target_sound|now apply check_expr_sound].
  - apply holds_app in H; destruct H as [He Hab]; apply holds_app in Hab;
      destruct Hab as [Ha Hb]; split; [now apply check_expr_sound|].
    split; [now apply IHa|now apply IHb].
  - apply holds_app in H; destruct H as [He Hb]; split;
      [now apply check_expr_sound|now apply IH].
  - apply guard_sound in H; destruct H as [Fk H]; apply guard_sound in H;
      destruct H as [Fq H]; apply holds_app in H; destruct H as [Ha Hp].
    split; [now apply check_arguments_sound|].
    split; [now apply check_target_sound|].
    split; [now apply kind_allowsb_sound|now apply check_qarguments_sound].
  - apply guard_sound in H; destruct H as [Fk H]; apply guard_sound in H;
      destruct H as [Fn _]; split; [now apply quantum_kindb_sound|now apply fresh_name].
  - apply guard_sound in H; destruct H as [Fk H]; split; [now apply quantum_kindb_sound|].
    destruct (reg_type Q r) as [t|] eqn:R;
      [now apply check_expr_sound|simpl in H; tauto].
  - apply guard_sound in H; destruct H as [Fk H]; split; [now apply quantum_kindb_sound|].
    destruct (reg_type Q r) as [t|] eqn:R;
      [now apply check_expr_sound|simpl in H; tauto].
  - apply guard_sound in H; destruct H as [Fk H]; split; [now apply quantum_kindb_sound|].
    destruct (reg_type Q r) as [t|] eqn:R; [|simpl in H; tauto].
    apply holds_app in H; destruct H as [He Hp]; split;
      [now apply check_expr_sound|now apply check_target_sound].
Qed.

Definition check_local_procedure (p : Proc) : Constraints :=
  let G := entryC p in let Q := entryQ p in
  guard (distinct_names (names G ++ qnames Q)) RepeatedNames
    (guard (match proc_kind p with Quantum => true
      | Classical => match proc_qparameters p with [] => true | _ => false end end)
      InvalidQuantumArguments
      (check_local_command (proc_kind p) G Q (proc_body p) ++
       check_expr (context_after G (proc_body p)) (proc_return p) (proc_result p))).

Theorem check_local_procedure_sound p :
  holds (check_local_procedure p) -> LocalProcTyped p.
Proof.
  unfold check_local_procedure; intro H.
  apply guard_sound in H; destruct H as [Fn H].
  apply guard_sound in H; destruct H as [Fkind H].
  unfold LocalProcTyped, ProcBodyTyped; fold (entryC p); fold (entryQ p).
  split; [now apply distinct_names_sound|].
  split.
  - intro K; rewrite K in Fkind; destruct (proc_qparameters p); congruence.
  - apply holds_app in H; destruct H as [Hc Hr]; split;
      [now apply check_local_command_sound|now apply check_expr_sound].
Qed.

Definition LocalConstraintsValid p := holds (check_local_procedure p).
Lemma local_constraints_valid_sound p : LocalConstraintsValid p -> LocalProcTyped p.
Proof. apply check_local_procedure_sound. Qed.
Ltac close_native_constraints :=
  apply check_reduction_empty_sound; reduce_check_items.
Ltac check_local_types := apply local_constraints_valid_sound; close_native_constraints.

(* ResourceChecking *)
(* The callback audits one actual callee and returns its reserved fresh index.
   Command recursion is structural; it never follows an owner/member edge. *)

Fixpoint check_command_using
    (call_check : Proc -> list View -> nat -> option nat)
    (env : QEnv) (next : nat) (c : Cmd) : option (QEnv * nat) :=
  match c with
  | CSeq a b => match check_command_using call_check env next a with
      | Some (middle,n) => check_command_using call_check middle n b
      | None => None end
  | CBlock b | CWhile _ b =>
      match check_command_using call_check env next b with
      | Some (_,n) => Some (env,n) | None => None end
  | CIf _ a b => match check_command_using call_check env next a with
      | Some (_,n) => match check_command_using call_check env n b with
          | Some (_,m) => Some (env,m) | None => None end
      | None => None end
  | CQuantumDeclare d => Some
      (put_qenv env (qdecl_name d) (VRegion (LocalRoot next,[])), S next)
  | CCall _ p _ args => match checked_registers env args with
      | Some views => match call_check p views next with
          | Some n => Some (env,n) | None => None end
      | None => None end
  | CQuantumInit r _ | CQuantumApply _ r | CMeasure _ _ _ r =>
      match checked_registers env [r] with
      | Some _ => Some (env,next) | None => None end
  | _ => Some (env,next)
  end.

(* A positive budget allows this procedure observation. Each actual call
   consumes one level. None also covers exhaustion, so is not an invalidity
   verdict. While bodies are scanned once, as in the local reference audit. *)

Fixpoint check_procedure_with_calls (budget : nat) (p : Proc)
    (args : list View) (next : nat) : option nat :=
  match budget with
  | 0 => None
  | S remaining => match entry_references p args with
      | Some env =>
          match check_command_using (check_procedure_with_calls remaining)
            env next (proc_body p) with
          | Some (_,n) => Some n | None => None end
      | None => None end
  end.

Definition CallResourceChecked (p : Proc) args next : Prop :=
  (forall v n path, In v args -> In (LocalRoot n,path) (regions v) -> n < next) /\
  exists budget last, check_procedure_with_calls budget p args next = Some last.

Lemma zero_budget_is_unknown p args next :
  check_procedure_with_calls 0 p args next = None.
Proof. reflexivity. Qed.

Lemma checked_call_advances call_check env next dst p args qargs middle last :
  checked_registers env qargs = Some args ->
  call_check p args next = Some last ->
  check_command_using call_check env next (CCall dst p middle qargs) = Some (env,last).
Proof. intros Hargs Hcall; simpl; now rewrite Hargs, Hcall. Qed.

(* Modules *)

Definition ModuleDeclarations (M : ModuleObj) : Prop :=
  NoDup (names (module_globals M) ++ qnames (module_qglobals M)) /\
  NoDup (map proc_name (module_procedures M)) /\
  Forall (fun p => proc_owner p = Some M) (module_procedures M).

Definition OriginValid (A : Origin) (p : Proc) : Prop :=
  OriginOwn A p /\ match A with Some M => ModuleDeclarations M | None => True end.
Definition ProcedureOwnership (p : Proc) := OriginOwn (proc_owner p) p.

Lemma named_member_unique (ps : list Proc) p q :
  NoDup (map proc_name ps) -> In p ps -> In q ps ->
  proc_name p = proc_name q -> p = q.
Proof.
  induction ps as [|r rs IH]; simpl; intros H Hp Hq E; [contradiction|].
  inversion H as [|? ? Hfresh Htail]; subst.
  destruct Hp as [Hp|Hp], Hq as [Hq|Hq].
  - congruence.
  - subst p; exfalso; apply Hfresh; apply in_map_iff.
    exists q; split; [congruence|exact Hq].
  - subst q; exfalso; apply Hfresh; apply in_map_iff.
    exists p; split; [congruence|exact Hp].
  - eapply IH; eassumption.
Qed.

Theorem well_formed_named_entry_unique M p q label :
  ModuleDeclarations M -> Own M p -> Own M q ->
  proc_name p = label -> proc_name q = label -> p = q.
Proof.
  intros [_ [Hnames _]] [Hp _] [Hq _] Ep Eq.
  eapply named_member_unique; eauto; congruence.
Qed.

(* Sharing is a consistency condition on actual recovered modules, not a
   global name-to-module resolver. Same declaration names may share state. *)

Definition SharedSchemaCoherent (root : Node) : Prop :=
  forall M N, Reach root (ModuleNode M) -> Reach root (ModuleNode N) ->
  module_name M = module_name N ->
  module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.

Lemma shared_schema_reachable root target :
  SharedSchemaCoherent root -> Reach root target -> SharedSchemaCoherent target.
Proof.
  intros H Hr M N HM HN E; apply (H M N).
  - eapply reach_trans; eassumption.
  - eapply reach_trans; eassumption.
  - exact E.
Qed.

Definition NodeLocalWF (x : Node) : Prop :=
  match x with
  | ProcNode p => ProcedureOwnership p /\ LocalProcTyped p
  | ModuleNode M => ModuleDeclarations M
  end.

Definition GraphWF (root : Node) :=
  DependencyClosed NodeLocalWF root /\ SharedSchemaCoherent root.
Definition ModuleWF (M : ModuleObj) := GraphWF (ModuleNode M).
Definition ProcWF (p : Proc) := GraphWF (ProcNode p).
Lemma graph_wf_local root : GraphWF root -> NodeLocalWF root.
Proof. intros [H _]; now apply (dependency_closed_here NodeLocalWF root H). Qed.
Lemma graph_wf_shared root : GraphWF root -> SharedSchemaCoherent root.
Proof. exact (@proj2 _ _). Qed.

Lemma graph_wf_reachable root target :
  GraphWF root -> Reach root target -> GraphWF target.
Proof.
  intros [Hwf Hshare] Hr; split.
  - eapply dependency_closed_reachable; eassumption.
  - eapply shared_schema_reachable; eassumption.
Qed.

Lemma module_wf_declarations M : ModuleWF M -> ModuleDeclarations M.
Proof. apply graph_wf_local. Qed.

Lemma proc_wf_typed p : ProcWF p -> ProcTyped p.
Proof.
  intros [H _] q Hq; exact (proj2 (H (ProcNode q) (call_reach_reach p q Hq))).
Qed.

Lemma module_wf_member M p : ModuleWF M -> In p (module_procedures M) -> ProcWF p.
Proof.
  intros H Hp; eapply graph_wf_reachable; [exact H|].
  apply reach_direct; now apply direct_member.
Qed.

Lemma module_wf_member_typed M p : ModuleWF M -> Own M p -> ProcTyped p.
Proof. intros H [Hp _]; apply proc_wf_typed; now apply (module_wf_member M p H). Qed.

Lemma module_wf_member_body_typed M p : ModuleWF M -> Own M p ->
  ProcBodyTyped p (module_globals M) (module_qglobals M).
Proof.
  intros H Hown; pose proof (module_wf_member_typed M p H Hown) as Hp.
  apply proc_typed_local in Hp; unfold LocalProcTyped in Hp.
  destruct Hown as [_ Ho]; destruct (owner_context p M Ho) as [HC HQ].
  now rewrite HC, HQ in Hp.
Qed.

Theorem shared_declaration_has_one_schema root M N :
  SharedSchemaCoherent root -> Reach root (ModuleNode M) ->
  Reach root (ModuleNode N) -> module_name M = module_name N ->
  module_globals M = module_globals N.
Proof. intros H HM HN E; exact (proj1 (H M N HM HN E)). Qed.

Theorem shared_declaration_has_one_quantum_schema root M N :
  SharedSchemaCoherent root -> Reach root (ModuleNode M) ->
  Reach root (ModuleNode N) -> module_name M = module_name N ->
  module_qglobals M = module_qglobals N.
Proof. intros H HM HN E; exact (proj2 (H M N HM HN E)). Qed.

Theorem module_wf_context_unique M N p :
  ModuleWF M -> ModuleWF N -> Own M p -> Own N p ->
  module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.
Proof. intros _ _ [_ HM] [_ HN]; assert (M = N) by congruence; subst; auto. Qed.

(* DefaultChecking *)
Definition DefaultProcTyped (p : Proc) := ProcTyped p.
Lemma default_proc_typed_iff p : DefaultProcTyped p <-> ProcTyped p.
Proof. reflexivity. Qed.

Lemma module_member_default_typed M p :
  ModuleWF M -> Own M p -> DefaultProcTyped p.
Proof. intros H Hp; exact (module_wf_member_typed M p H Hp). Qed.

Record CheckedProc := {
  procedure_object : Proc;
  procedure_wf : ProcWF procedure_object
}.

Notation "'[typed' p ]" := (DefaultProcTyped p)
  (at level 0, p at level 99).

(* FiniteModuleChecking *)
Definition ModuleConstraint := CheckItem.
Definition ModuleConstraintsHold := holds.

Lemma requirements_app xs ys : ModuleConstraintsHold (xs ++ ys) <->
    ModuleConstraintsHold xs /\ ModuleConstraintsHold ys.
Proof. apply holds_app. Qed.

Lemma requirements_member cs c : ModuleConstraintsHold cs -> In c cs -> constraint_holds c.
Proof. induction cs; simpl; intros H Hc; [contradiction|destruct Hc as [<-|Hc]; tauto]. Qed.

(* Every failed structural check remains an Invalid item. *)

Fixpoint successor_requirements (table : list Node)
    (expected : list Node) (indices : list nat) : Constraints :=
  match expected,indices with
  | [],[] => []
  | x::xs,i::is =>
      (match nth_error table i with
       | Some y => [ActualNodeEquation x y] | None => [Invalid InvalidIndex] end) ++
      successor_requirements table xs is
  | _,_ => [Invalid InvalidClosure] end.

Lemma successor_requirements_sound table expected indices :
  holds (successor_requirements table expected indices) ->
  forall x, In x expected -> In x table.
Proof.
  revert indices; induction expected as [|x xs IH]; intros [|i is] H y Hy;
    simpl in H,Hy; try (exfalso; tauto).
  apply holds_app in H; destruct H as [He Htail].
  destruct (nth_error table i) as [z|] eqn:Z; simpl in He; [|tauto].
  destruct He as [Ez _]; simpl in Ez; destruct Hy as [<-|Hy].
  - rewrite Ez; now apply nth_error_In in Z.
  - exact (IH is Htail y Hy).
Qed.

Definition local_node_requirements (x : Node) (member_index : nat) : Constraints :=
  match x with
  | ProcNode p =>
      (match proc_owner p with
       | None => []
       | Some M => match nth_error (module_procedures M) member_index with
           | Some q => [ActualNodeEquation (ProcNode p) (ProcNode q)]
           | None => [Invalid InvalidOwnerMember] end end) ++ check_local_procedure p
  | ModuleNode M =>
      (if distinct_names (names (module_globals M) ++ qnames (module_qglobals M)) &&
          distinct_names (map proc_name (module_procedures M))
       then [] else [Invalid RepeatedNames]) ++
      map (fun p => ActualOwnerEquation (proc_owner p) (Some M)) (module_procedures M)
  end.

Lemma local_node_requirements_sound x i :
  holds (local_node_requirements x i) -> NodeLocalWF x.
Proof.
  destruct x as [p|M]; unfold local_node_requirements; rewrite holds_app.
  - intros [Hown Htype]; split; [|now apply check_local_procedure_sound].
    unfold ProcedureOwnership, OriginOwn.
    destruct (proc_owner p) as [M|] eqn:O; [|reflexivity].
    destruct (nth_error (module_procedures M) i) as [q|] eqn:Q; simpl in Hown; [|tauto].
    destruct Hown as [E _]; simpl in E; injection E as <-; split;
      [now apply nth_error_In in Q|exact O].
  - intros [Hnames Hown].
    destruct (distinct_names _ && distinct_names _) eqn:D; simpl in Hnames; [|tauto].
    apply andb_true_iff in D; destruct D as [DG DP].
    split; [now apply distinct_names_sound|]. split; [now apply distinct_names_sound|].
    apply Forall_forall; intros p Hp.
    apply (requirements_member _ (ActualOwnerEquation (proc_owner p) (Some M)) Hown).
    apply in_map_iff; exists p; split; [reflexivity|exact Hp].
Qed.

Fixpoint node_requirements (table todo : list Node) (rows : list (list nat))
    (members : list nat) : Constraints :=
  match todo,rows,members with
  | [],[],[] => []
  | x::xs,r::rs,i::is => successor_requirements table (successors x) r ++
      (local_node_requirements x i ++ node_requirements table xs rs is)
  | _,_,_ => [Invalid InvalidClosure] end.

Lemma node_requirements_sound table todo rows members :
  holds (node_requirements table todo rows members) ->
  (forall x, In x todo -> NodeLocalWF x) /\
  (forall x y, In x todo -> Direct x y -> In y table).
Proof.
  revert rows members; induction todo as [|x xs IH]; intros [|r rs] [|i is] H;
    simpl in H; try (exfalso; tauto); try (split; intros; contradiction).
  apply holds_app in H; destruct H as [He H].
  apply holds_app in H; destruct H as [Hl Ht].
  destruct (IH rs is Ht) as [Hlocal Hclosed]. split.
  - intros y [<-|Hy]; [now apply local_node_requirements_sound in Hl|now apply Hlocal].
  - intros y z [<-|Hy] Hz; [eapply successor_requirements_sound; eassumption|eapply Hclosed; eassumption].
Qed.

Definition shared_pair_requirements (x y : Node) : Constraints :=
  match x,y with
  | ModuleNode M,ModuleNode N => if String.eqb (module_name M) (module_name N)
      then [ClassicalSchemaEquation (module_globals M) (module_globals N);
            QuantumSchemaEquation (module_qglobals M) (module_qglobals N)] else []
  | _,_ => [] end.

Definition shared_requirements_cartesian (table : list Node) :=
  flat_map (fun x => flat_map (shared_pair_requirements x) table) table.
Definition table_modules (table : list Node) :=
  flat_map (fun x => match x with ModuleNode M => [M] | ProcNode _ => [] end) table.

Fixpoint shared_names (ns : list Name) : list Name :=
  match ns with
  | [] => []
  | n::rest => if existsb (String.eqb n) rest then shared_names rest
      else n::shared_names rest
  end.

Definition shared_group_requirements (group : list ModuleObj) : Constraints :=
  match group with
  | [] => []
  | M::rest => flat_map (fun N =>
      [ClassicalSchemaEquation (module_globals M) (module_globals N);
       QuantumSchemaEquation (module_qglobals M) (module_qglobals N)]) rest
  end.

Definition shared_requirements (table : list Node) :=
  let ms := table_modules table in
  flat_map (fun n => shared_group_requirements
    (filter (fun M => String.eqb (module_name M) n) ms))
    (shared_names (map module_name ms)).

Lemma holds_flat_map (A : Type) (f : A -> Constraints) xs :
  holds (flat_map f xs) <-> forall x, In x xs -> holds (f x).
Proof.
  induction xs as [|x xs IH]; simpl; [firstorder|].
  rewrite holds_app, IH; split.
  - intros [Hx Htail] y [<-|Hy]; [exact Hx|now apply Htail].
  - intro H; split; [apply H; now left|intros z Hz; apply H; now right].
Qed.

Lemma table_modules_member table M :
  In M (table_modules table) <-> In (ModuleNode M) table.
Proof.
  unfold table_modules; rewrite in_flat_map; split.
  - intros [[p|N] [Hx H]]; simpl in H; [contradiction|].
    destruct H as [<-|H]; [exact Hx|contradiction].
  - intro H; exists (ModuleNode M); simpl; tauto.
Qed.

Lemma shared_names_member n ns : In n (shared_names ns) <-> In n ns.
Proof.
  induction ns as [|x xs IH]; simpl; [tauto|].
  destruct (existsb (String.eqb x) xs) eqn:E; simpl; rewrite IH; [|tauto].
  apply exists_name in E; split; [tauto|].
  intros [<-|H]; assumption.
Qed.

Lemma shared_group_requirements_spec group :
  holds (shared_group_requirements group) <->
  forall M N, In M group -> In N group ->
    module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.
Proof.
  destruct group as [|R rest]; simpl; [firstorder|].
  rewrite holds_flat_map; split.
  - intros H M N HM HN.
    assert (A : forall P, In P (R::rest) ->
      module_globals R = module_globals P /\ module_qglobals R = module_qglobals P).
    { intros P [<-|HP]; [split; reflexivity|specialize (H P HP); simpl in H; tauto]. }
    destruct (A M HM), (A N HN); split; congruence.
  - intros H N HN; specialize (H R N (or_introl eq_refl) (or_intror HN)); simpl; tauto.
Qed.

Lemma shared_requirements_cartesian_sound table :
  holds (shared_requirements_cartesian table) ->
  forall M N, In (ModuleNode M) table -> In (ModuleNode N) table -> module_name M = module_name N ->
    module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.
Proof.
  intros H M N HM HN E.
  assert (A : forall c, In c (shared_pair_requirements (ModuleNode M) (ModuleNode N)) ->
      constraint_holds c).
  { intros c Hc; apply (requirements_member _ c H).
    unfold shared_requirements_cartesian; apply in_flat_map.
    exists (ModuleNode M); split; [exact HM|].
    apply in_flat_map; exists (ModuleNode N); split; assumption. }
  unfold shared_pair_requirements in A; rewrite E, String.eqb_refl in A.
  split.
  - apply (A (ClassicalSchemaEquation (module_globals M) (module_globals N))); now left.
  - apply (A (QuantumSchemaEquation (module_qglobals M) (module_qglobals N))); now right; left.
Qed.

Lemma requirements_all cs : (forall c, In c cs -> constraint_holds c) -> holds cs.
Proof.
  induction cs as [|c cs IH]; simpl; [intros; exact I|].
  intro H; split; [apply H; now left|apply IH; intros d Hd; apply H; now right].
Qed.

Lemma shared_requirements_cartesian_complete table :
  (forall M N, In (ModuleNode M) table -> In (ModuleNode N) table -> module_name M = module_name N ->
    module_globals M = module_globals N /\ module_qglobals M = module_qglobals N) ->
  holds (shared_requirements_cartesian table).
Proof.
  intros H; apply requirements_all; intros c Hc.
  unfold shared_requirements_cartesian in Hc.
  apply in_flat_map in Hc; destruct Hc as [[p|M] [HM Hc]];
    apply in_flat_map in Hc; destruct Hc as [[q|N] [HN Hc]];
    unfold shared_pair_requirements in Hc; try contradiction.
  destruct (String.eqb (module_name M) (module_name N)) eqn:E; [|contradiction].
  apply String.eqb_eq in E; destruct (H M N HM HN E) as [HC HQ].
  destruct Hc as [<-|[<-|Hc]]; [exact HC|exact HQ|contradiction].
Qed.

Lemma shared_requirements_cartesian_spec table :
  holds (shared_requirements_cartesian table) <->
  forall M N, In (ModuleNode M) table -> In (ModuleNode N) table -> module_name M = module_name N ->
    module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.
Proof. split; [apply shared_requirements_cartesian_sound|apply shared_requirements_cartesian_complete]. Qed.

Lemma shared_requirements_equivalent table :
  holds (shared_requirements table) <-> holds (shared_requirements_cartesian table).
Proof.
  rewrite shared_requirements_cartesian_spec.
  unfold shared_requirements; rewrite holds_flat_map; split.
  - intros H M N HM HN E.
    assert (HG : holds (shared_group_requirements
      (filter (fun P => String.eqb (module_name P) (module_name M)) (table_modules table)))).
    { apply H; apply shared_names_member; apply in_map.
      now apply table_modules_member. }
    apply (proj1 (shared_group_requirements_spec _) HG M N);
      apply filter_In; split; try (now apply table_modules_member).
    + apply String.eqb_refl.
    + apply String.eqb_eq; symmetry; exact E.
  - intros H n Hn; apply (proj2 (shared_group_requirements_spec _)).
    intros M N HM HN; apply filter_In in HM, HN.
    destruct HM as [HM EM]; destruct HN as [HN EN].
    apply String.eqb_eq in EM, EN.
    apply H; try (now apply table_modules_member); congruence.
Qed.

Lemma shared_requirements_sound table : holds (shared_requirements table) ->
  forall M N, In (ModuleNode M) table -> In (ModuleNode N) table -> module_name M = module_name N ->
  module_globals M = module_globals N /\ module_qglobals M = module_qglobals N.
Proof.
  intros H M N HM HN E.
  unfold shared_requirements in H.
  pose proof (proj1 (holds_flat_map Name _ _) H) as Hall.
  assert (HG : holds (shared_group_requirements
    (filter (fun P => String.eqb (module_name P) (module_name M)) (table_modules table)))).
  { apply Hall; apply shared_names_member; apply in_map.
    now apply table_modules_member. }
  apply (proj1 (shared_group_requirements_spec _) HG M N);
    apply filter_In; split; try (now apply table_modules_member).
  - apply String.eqb_refl.
  - apply String.eqb_eq; symmetry; exact E.
Qed.

Definition finite_module_constraints (table : list Node) rows members :=
  node_requirements table table rows members ++ shared_requirements table.
Definition FiniteConstraintsValid (table : list Node) rows members : Prop :=
  holds (finite_module_constraints table rows members).

Theorem finite_graph_wf root table rows members :
  In root table -> FiniteConstraintsValid table rows members -> GraphWF root.
Proof.
  intros Hroot H; unfold FiniteConstraintsValid,finite_module_constraints in H.
  apply holds_app in H; destruct H as [Hlocal Hshare].
  destruct (node_requirements_sound table table rows members Hlocal) as [L C].
  assert (covered : forall x, Reach root x -> In x table).
  { intros x Hx; apply (reach_preserves_closed (fun x => In x table) C root x Hx Hroot). }
  split.
  - intros x Hx; apply L; now apply covered.
  - intros M N HM HN En; eapply shared_requirements_sound; [exact Hshare| | |exact En]; now apply covered.
Qed.

Theorem finite_module_wf M table rows members :
  In (ModuleNode M) table -> FiniteConstraintsValid table rows members -> ModuleWF M.
Proof. apply finite_graph_wf. Qed.

Theorem finite_proc_wf p table rows members :
  In (ProcNode p) table -> FiniteConstraintsValid table rows members -> ProcWF p.
Proof. apply finite_graph_wf. Qed.

Definition check_graph_typing (root : Node) (table : list Node)
    (rows : list (list nat)) (members : list nat) (root_index : nat) : Constraints :=
  (match nth_error table root_index with
   | Some actual => [ActualNodeEquation root actual] | None => [Invalid InvalidIndex] end) ++
  finite_module_constraints table rows members.

Definition check_module_typing (M : ModuleObj) table rows members root_index :=
  check_graph_typing (ModuleNode M) table rows members root_index.
Definition check_proc_typing (p : Proc) table rows members root_index :=
  check_graph_typing (ProcNode p) table rows members root_index.

Theorem check_graph_typing_sound root table rows members root_index :
  holds (check_graph_typing root table rows members root_index) -> GraphWF root.
Proof.
  unfold check_graph_typing; rewrite holds_app; intros [Hr H].
  destruct (nth_error table root_index) as [actual|] eqn:R; simpl in Hr; [|tauto].
  destruct Hr as [E _]; simpl in E; apply (finite_graph_wf root table rows members).
  - rewrite E; now apply nth_error_In in R.
  - exact H.
Qed.

Theorem check_module_typing_sound M table rows members root_index :
  holds (check_module_typing M table rows members root_index) -> ModuleWF M.
Proof. apply check_graph_typing_sound. Qed.

Theorem check_proc_typing_sound p table rows members root_index :
  holds (check_proc_typing p table rows members root_index) -> ProcWF p.
Proof. apply check_graph_typing_sound. Qed.

(* AutomaticChecking *)
(* The front end records actual objects. A slot is reused only after Rocq
   conversion succeeds, with no pending term evars in either object. *)

Ltac automatic_closed t :=
  tryif has_evar t then
    fail 1 "Unknown: automatic checking does not instantiate pending evars"
  else idtac.

Ltac automatic_same x y :=
  automatic_closed x; automatic_closed y; unify x y.

Ltac automatic_index needle table found :=
  lazymatch table with
  | [] => fail 0 "Unknown: actual object is not convertible to a finite table entry"
  | ?head :: ?tail =>
      tryif automatic_same needle head then found constr:(0)
      else automatic_index needle tail ltac:(fun i => found constr:(S i))
  end.

Ltac automatic_contains needle table :=
  automatic_index needle table ltac:(fun i => idtac).

(* A frontier is observed only one step at a time; no global owner lookup or
   structural approximation to object equality is used. *)

Ltac automatic_list_append xs ys :=
  lazymatch xs with
  | [] => ys
  | ?x :: ?rest =>
      let tail := automatic_list_append rest ys in constr:(x :: tail)
  | _ => fail 0 "Unknown: an opaque frontier cannot be observed"
  end.

Ltac automatic_collect_using next_fn budget todo table complete :=
  lazymatch todo with
  | [] => complete table
  | ?node :: ?rest =>
      tryif automatic_contains node table then
          automatic_collect_using next_fn budget rest table complete
      else
          lazymatch budget with
          | O => fail 100 "Unknown: automatic checking exhausted the node budget"
          | S ?remaining =>
              let next := eval cbn in (next_fn node) in
              let pending := automatic_list_append rest next in
              let enlarged := automatic_list_append table constr:([node]) in
              automatic_collect_using next_fn remaining pending enlarged complete
          end
  | _ => fail 0 "Unknown: an opaque frontier cannot be observed"
  end.

Ltac automatic_collect budget todo table complete :=
  automatic_collect_using constr:(successors) budget todo table complete.

Ltac automatic_indices expected table complete :=
  lazymatch expected with
  | [] => complete constr:(@nil nat)
  | ?node :: ?rest =>
      automatic_index node table ltac:(fun i =>
        automatic_indices rest table ltac:(fun tail => complete constr:(i :: tail)))
  | _ => fail 0 "Unknown: an opaque successor list cannot be observed"
  end.

Ltac automatic_rows_using next_fn todo table complete :=
  lazymatch todo with
  | [] => complete constr:(@nil (list nat))
  | ?node :: ?rest =>
      let next := eval cbn in (next_fn node) in
      automatic_indices next table ltac:(fun row =>
        automatic_rows_using next_fn rest table ltac:(fun tail => complete constr:(row :: tail)))
  end.

Ltac automatic_rows todo table complete :=
  automatic_rows_using constr:(successors) todo table complete.

Ltac automatic_member node complete :=
  lazymatch node with
  | ModuleNode _ => complete constr:(0)
  | ProcNode ?p =>
      let owner := eval cbn in (proc_owner p) in
      lazymatch owner with
      | None => complete constr:(0)
      | Some ?M =>
          let members := eval cbn in (module_procedures M) in
          automatic_index p members complete
      | _ => fail 0 "Unknown: an opaque procedure owner cannot be observed"
      end
  end.

Ltac automatic_members todo complete :=
  lazymatch todo with
  | [] => complete constr:(@nil nat)
  | ?node :: ?rest =>
      automatic_member node ltac:(fun i =>
        automatic_members rest ltac:(fun tail => complete constr:(i :: tail)))
  end.

(* The returned residual list contains exactly the unconfirmed items. *)

Ltac automatic_reduce items complete :=
  let residual := open_constr:(_ : Constraints) in
  let evidence := constr:(ltac:(reduce_check_items) : CheckReduction items residual) in
  let result := eval cbn in residual in
  complete result evidence.

Ltac automatic_finish :=
  lazymatch goal with
  | |- holds ?items =>
      automatic_reduce items ltac:(fun residual evidence =>
        lazymatch residual with
        | [] => exact (check_reduction_empty_sound items evidence)
        | _ => fail 100 "Unresolved check items:" residual
        end)
  end.

Ltac automatic_wf budget root :=
  automatic_closed root;
  let fuel := eval compute in budget in
  automatic_collect fuel constr:([root]) constr:(@nil Node) ltac:(fun table =>
  automatic_rows table table ltac:(fun rows =>
  automatic_members table ltac:(fun members =>
  lazymatch goal with
  | |- ModuleWF ?M =>
      apply (check_module_typing_sound M table rows members 0); automatic_finish
  | |- ProcWF ?p =>
      apply (check_proc_typing_sound p table rows members 0); automatic_finish
  end))).

Ltac check_module_with budget :=
  lazymatch goal with
  | |- ModuleWF ?M => automatic_wf budget constr:(ModuleNode M)
  | _ => fail "check_module expects a ModuleWF goal"
  end.

Ltac check_proc_with budget :=
  lazymatch goal with
  | |- ProcWF ?p => automatic_wf budget constr:(ProcNode p)
  | _ => fail "check_proc expects a ProcWF goal"
  end.

Ltac check_module := check_module_with constr:(64).
Ltac check_proc := check_proc_with constr:(64).
