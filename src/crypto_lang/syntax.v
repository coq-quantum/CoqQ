(**md
# Program syntax and dependency recovery

Classical/quantum declarations, expressions, patterns, finite commands and
mutually coinductive procedures/modules. Actual owner/callee projections
recover dependencies and default contexts without a global registry.
*)
From quantum Require qreg.
From Stdlib Require Import List String Arith.
Import ListNotations.
Unset Universe Polymorphism.
Open Scope string_scope.
Open Scope list_scope.

(* Object-language syntax uses names and native Rocq types. Declaration
   contexts, register references, checking and execution are defined separately. *)
Definition Name := string.
Inductive ProcKind := Classical | Quantum.
Definition kind_allows (caller callee : ProcKind) :=
  match caller with Classical => callee = Classical | Quantum => True end.

Record QDecl : Type := {
  qdecl_name : Name;
  qdecl_type : qreg.qType
}.

Definition qdeclare (name : Name) (T : qreg.qType) : QDecl :=
  {| qdecl_name := name; qdecl_type := T |}.

Inductive QReg : Type :=
| QVar : Name -> QReg
| QPair : QReg -> QReg -> QReg
| QFst : QReg -> QReg
| QSnd : QReg -> QReg.

Definition QContext := list QDecl.

Fixpoint qlookup (x : Name) (G : QContext) : option qreg.qType :=
  match G with
  | [] => None
  | d::ds => if String.eqb x (qdecl_name d) then Some (qdecl_type d) else qlookup x ds
  end.

Definition qnames (G : QContext) := map qdecl_name G.

Record VarDecl : Type := {
  decl_name : Name;
  decl_type : Type
}.

Definition declare (name : Name) (T : Type) : VarDecl :=
  {| decl_name := name; decl_type := T |}.

(* Assignment/return destinations destructure one already computed value.
   Declaration binders and destinations are plain syntax, not locations. *)

Inductive Pattern : Type :=
| PIgnore : Pattern
| PVar : Name -> Pattern
| PPair : Type -> Type -> Pattern -> Pattern -> Pattern.

Inductive Expr : Type :=
| EVar : Name -> Expr
| ENative : forall A : Type, A -> Expr
| EApply : forall A B : Type, (A -> B) -> Expr -> Expr
| EPair : Expr -> Expr -> Expr.

Arguments ENative {A} _.
Arguments EApply {A B} _ _.

(* Pure operations are native functions, not a re-embedded operator language.
   Explicit arguments remain expression syntax and are checked externally. *)
Definition eunit : Expr := ENative tt.
Definition enat (n : nat) : Expr := ENative n.
Definition ebool (b : bool) : Expr := ENative b.

Definition eapply2 {A B C : Type} (f : A -> B -> C)
  (a b : Expr) : Expr :=
  EApply (fun ab : A * B => f (fst ab) (snd ab)) (EPair a b).

(* Commands are finite; procedures and actual owner modules may form cycles. *)

Inductive Command (P : Type) : Type :=
| CSkip : Command P
| CAbort : Command P
| CSeq : Command P -> Command P -> Command P
| CBlock : Command P -> Command P
| CDeclare : VarDecl -> option Expr -> Command P
| CAssign : Pattern -> Expr -> Command P
| CSample : Type -> Pattern -> Expr -> Command P
| CIf : Expr -> Command P -> Command P -> Command P
| CWhile : Expr -> Command P -> Command P
| CCall : Pattern -> P -> list Expr -> list QReg -> Command P
| CQuantumDeclare : QDecl -> Command P
| CQuantumInit : QReg -> Expr -> Command P
| CQuantumApply : Expr -> QReg -> Command P
| CMeasure : qreg.qType -> Pattern -> Expr -> QReg -> Command P.

Arguments CSkip {P}.
Arguments CAbort {P}.
Arguments CSeq {P} _ _.
Arguments CBlock {P} _.
Arguments CDeclare {P} _ _.
Arguments CAssign {P} _ _.
Arguments CSample {P} _ _ _.
Arguments CIf {P} _ _ _.
Arguments CWhile {P} _ _.
Arguments CCall {P} _ _ _ _.
Arguments CQuantumDeclare {P} _.
Arguments CQuantumInit {P} _ _.
Arguments CQuantumApply {P} _ _.
Arguments CMeasure {P} _ _ _ _.

CoInductive Proc : Type := ProcDef {
  proc_kind : ProcKind;
  proc_owner : option ModuleObj;
  proc_name : Name;
  proc_parameters : list VarDecl;
  proc_qparameters : list QDecl;
  proc_result : Type;
  proc_body : Command Proc;
  proc_return : Expr
}
with ModuleObj : Type := ModuleDef {
  module_name : Name;
  module_globals : list VarDecl;
  module_qglobals : list QDecl;
  module_procedures : list Proc
}.

Definition Cmd := Command Proc.
Definition cseq (commands : list Cmd) : Cmd := fold_right CSeq CSkip commands.
Definition Origin := option ModuleObj.
Definition Context := list VarDecl.
Definition origin_name (A : Origin) := option_map module_name A.
Definition origin_fieldsC (A : Origin) : Context :=
  match A with Some M => module_globals M | None => [] end.
Definition origin_fieldsQ (A : Origin) : QContext :=
  match A with Some M => module_qglobals M | None => [] end.
Definition owner_name (p : Proc) := option_map module_name (proc_owner p).
Definition fieldsC (p : Proc) : Context :=
  match proc_owner p with Some M => module_globals M | None => [] end.
Definition fieldsQ (p : Proc) : QContext :=
  match proc_owner p with Some M => module_qglobals M | None => [] end.
Definition entryC (p : Proc) := proc_parameters p ++ fieldsC p.
Definition entryQ (p : Proc) := proc_qparameters p ++ fieldsQ p.
Definition entry_context := entryC.
Definition entry_qcontext := entryQ.
Definition Own (M : ModuleObj) (p : Proc) : Prop :=
  In p (module_procedures M) /\ proc_owner p = Some M.
Definition OriginOwn (M : Origin) (p : Proc) : Prop :=
  match M with Some m => Own m p | None => proc_owner p = None end.

Definition Signature (p : Proc) (kind : ProcKind)
  (args : list Type) (qargs : list qreg.qType) (result : Type) :=
  proc_kind p = kind /\ map decl_type (proc_parameters p) = args /\
  map qdecl_type (proc_qparameters p) = qargs /\ proc_result p = result.

Theorem owner_context p M : proc_owner p = Some M ->
  fieldsC p = module_globals M /\ fieldsQ p = module_qglobals M.
Proof. intro H; unfold fieldsC, fieldsQ; rewrite H; auto. Qed.

Definition ContextOf p G Q := G = entryC p /\ Q = entryQ p.

Theorem context_unique p G Q G' Q' :
  ContextOf p G Q -> ContextOf p G' Q' -> G = G' /\ Q = Q'.
Proof. intros [-> ->] [-> ->]; auto. Qed.

Fixpoint qcontext_after (G : QContext) (c : Cmd) : QContext :=
  match c with
  | CQuantumDeclare d => d :: G
  | CSeq a b => qcontext_after (qcontext_after G a) b
  | _ => G
  end.

Fixpoint lookup (x : Name) (G : Context) : option Type :=
  match G with
  | [] => None
  | d :: ds => if String.eqb x (decl_name d) then Some (decl_type d) else lookup x ds
  end.

Definition names (G : Context) := map decl_name G.
Definition fresh (x : Name) (G : Context) := ~ In x (names G).

Fixpoint context_after (G : Context) (c : Cmd) : Context :=
  match c with
  | CDeclare d _ => d :: G
  | CSeq a b => context_after (context_after G a) b
  | _ => G
  end.

(* Only actual immediate calls; no traversal of the callee body here. *)

Fixpoint calls (c : Cmd) : list Proc :=
  match c with
  | CSeq a b | CIf _ a b => calls a ++ calls b
  | CBlock b | CWhile _ b => calls b
  | CCall _ p _ _ => [p]
  | _ => []
  end.

Theorem different_module_names M N :
  module_name M <> module_name N -> M <> N.
Proof. intros H E; subst; apply H; reflexivity. Qed.

Theorem different_proc_names p q :
  (proc_owner p, proc_name p) <> (proc_owner q, proc_name q) -> p <> q.
Proof. intros H E; subst; apply H; reflexivity. Qed.

Arguments ENative {A} _.
Arguments EApply {A B} _ _.

Arguments CSkip {P}.
Arguments CAbort {P}.
Arguments CSeq {P} _ _.
Arguments CBlock {P} _.
Arguments CDeclare {P} _ _.
Arguments CAssign {P} _ _.
Arguments CSample {P} _ _ _.
Arguments CIf {P} _ _ _.
Arguments CWhile {P} _ _.
Arguments CCall {P} _ _ _ _.
Arguments CQuantumDeclare {P} _.
Arguments CQuantumInit {P} _ _.
Arguments CQuantumApply {P} _ _.
Arguments CMeasure {P} _ _ _ _.

(* Each observation returns actual objects; names and canonical lookup are
   unnecessary for following the graph. *)

Inductive Node : Type :=
| ProcNode : Proc -> Node
| ModuleNode : ModuleObj -> Node.

Definition successors (x : Node) : list Node :=
  match x with
  | ProcNode p =>
      (match proc_owner p with None => [] | Some M => [ModuleNode M] end) ++
      map ProcNode (calls (proc_body p))
  | ModuleNode M =>
      map ProcNode (module_procedures M)
  end.

Definition Direct (x y : Node) : Prop := In y (successors x).

Inductive Reach : Node -> Node -> Prop :=
| ReachRefl : forall x, Reach x x
| ReachNext : forall x y z, Direct x y -> Reach y z -> Reach x z.

Lemma reach_direct x y : Direct x y -> Reach x y.
Proof. intro H; eapply ReachNext; [exact H|constructor]. Qed.

Lemma reach_trans x y z : Reach x y -> Reach y z -> Reach x z.
Proof.
  intros H; induction H; intro Hz; [exact Hz|].
  eapply ReachNext; [exact H|now apply IHReach].
Qed.

Lemma reach_preserves_closed (P : Node -> Prop)
    (closed : forall x y, P x -> Direct x y -> P y) root target :
  Reach root target -> P root -> P target.
Proof.
  intro H; induction H; intro Hp; [exact Hp|].
  apply IHReach; now apply (closed x y Hp).
Qed.

Definition DirectCall (p q : Proc) := In q (calls (proc_body p)).

Inductive CallReach : Proc -> Proc -> Prop :=
| CallRefl : forall p, CallReach p p
| CallNext : forall p q r, DirectCall p q -> CallReach q r -> CallReach p r.

Lemma call_reach_direct p q : DirectCall p q -> CallReach p q.
Proof. intro H; eapply CallNext; [exact H|constructor]. Qed.

Lemma call_reach_trans p q r : CallReach p q -> CallReach q r -> CallReach p r.
Proof.
  intro H; induction H; intro Hr; [exact Hr|].
  eapply CallNext; [exact H|now apply IHCallReach].
Qed.

Lemma direct_call p q : DirectCall p q -> Direct (ProcNode p) (ProcNode q).
Proof.
  intro H; unfold Direct, successors; apply in_or_app; right.
  now apply in_map.
Qed.

Lemma direct_owner p M :
  proc_owner p = Some M -> Direct (ProcNode p) (ModuleNode M).
Proof.
  intro H; unfold Direct, successors; rewrite H; simpl; auto.
Qed.

Lemma direct_member M p :
  In p (module_procedures M) -> Direct (ModuleNode M) (ProcNode p).
Proof.
  intro H; unfold Direct, successors; now apply in_map.
Qed.

Lemma call_reach_reach p q : CallReach p q -> Reach (ProcNode p) (ProcNode q).
Proof.
  intro H; induction H as [p|p q r Hd Hr IH]; [constructor|].
  eapply ReachNext with (y := ProcNode q); [now apply direct_call|exact IH].
Qed.

(* The finite path contains indices into successive finite observations.
   No equality test over procedures, modules or native values is needed. *)

Fixpoint follow_path (root : Node) (path : list nat) : option Node :=
  match path with
  | [] => Some root
  | i :: rest =>
      match nth_error (successors root) i with
      | None => None
      | Some next => follow_path next rest
      end
  end.

Theorem follow_path_sound root path target :
  follow_path root path = Some target -> Reach root target.
Proof.
  revert root; induction path as [|i rest IH]; intros root H; simpl in H.
  - injection H as E; subst; constructor.
  - destruct (nth_error (successors root) i) as [next|] eqn:E;
      [|discriminate].
    eapply ReachNext with (y := next).
    + unfold Direct; now apply nth_error_In in E.
    + now apply IH.
Qed.

Theorem follow_path_complete root target :
  Reach root target -> exists path, follow_path root path = Some target.
Proof.
  intro H; induction H as [x|x y z Hxy Hyz [path Hpath]].
  - exists []; reflexivity.
  - unfold Direct in Hxy; apply In_nth_error in Hxy.
    destruct Hxy as [i Hi]; exists (i :: path); simpl; now rewrite Hi.
Qed.

Theorem reach_iff_path root target :
  Reach root target <-> exists path, follow_path root path = Some target.
Proof.
  split; [apply follow_path_complete|].
  intros [path H]; now apply (follow_path_sound root path).
Qed.

Definition ProcDepends p q := Reach (ProcNode p) (ProcNode q).
Definition ProcModules p M := Reach (ProcNode p) (ModuleNode M).
Definition ModuleProcs M p := Reach (ModuleNode M) (ProcNode p).
Definition ModuleDepends M N := Reach (ModuleNode M) (ModuleNode N).

Definition node_context (x : Node) : Context * QContext :=
  match x with
  | ProcNode p => (entryC p, entryQ p)
  | ModuleNode M => (module_globals M, module_qglobals M)
  end.

Definition recover_context (root : Node) (path : list nat) :=
  option_map node_context (follow_path root path).

Theorem recover_context_complete root target : Reach root target ->
  exists path, recover_context root path = Some (node_context target).
Proof.
  intro H; destruct (follow_path_complete root target H) as [path Hp].
  exists path; unfold recover_context; now rewrite Hp.
Qed.

Definition DependencyClosed (local : Node -> Prop) (root : Node) :=
  forall target, Reach root target -> local target.

Lemma dependency_closed_here local root : DependencyClosed local root -> local root.
Proof. intro H; apply H; constructor. Qed.

Lemma dependency_closed_reachable local root target :
  DependencyClosed local root -> Reach root target -> DependencyClosed local target.
Proof.
  intros H Hr x Hx; apply H; eapply reach_trans; eassumption.
Qed.

Lemma dependency_closed_direct local root target :
  DependencyClosed local root -> Direct root target -> DependencyClosed local target.
Proof.
  intros H Hd; eapply dependency_closed_reachable; [exact H|now apply reach_direct].
Qed.


(* Context recovery is ordinary data projection, with no canonical search. *)
Definition classical_context (p : Proc) := fieldsC p.
Definition quantum_context (p : Proc) := fieldsQ p.
Definition proc_context (p : Proc) := (fieldsC p, fieldsQ p).
Definition default_entry_context := entryC.
Definition default_entry_qcontext := entryQ.
Notation "'[context' 'of' p ]" := (proc_context p)
  (at level 0, p at level 99).

Lemma member_context M p : Own M p -> proc_context p =
  (module_globals M, module_qglobals M).
Proof.
  intros [_ Ho]; unfold proc_context; destruct (owner_context p M Ho) as [-> ->]; reflexivity.
Qed.
