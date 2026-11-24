(**md**************************************************************************)
(* # Classical-quantum syntax and normalized distributions                    *)
(*                                                                            *)
(* Program syntax uses the fixed classical context exported by cqstate.       *)
(* Random assignments evaluate to normalized scalar distributions.            *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*         {vndistr I -> V} == the existing VDistr hierarchy with norm of the *)
(*                              sum equal to one.                             *)
(*                 NDistr I == normalized scalar distributions.               *)
(*                 ndexpr T == expressions whose values have type NDistr T.   *)
(*                  command == skip, abort, assignment, sampling,             *)
(*                             measurement,                                   *)
(*                             initialization, unitary evolution, sequence,   *)
(*                             conditionals, and unbounded while loops.       *)
(*      context_identifiers == the finite set of declared variable keys.      *)
(*     expression_variables == the classical variables read by an expression. *)
(*        writes, variables == written and involved classical variable keys.  *)
(*        quantum_variables == the quantum-memory footprint of a command.     *)
(*                   unroll == finite loop approximation, starting at abort.  *)
(*                 agree_on == stores agree on the specified classical keys.  *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(*                 vndistrP == normalized distributions are equal exactly     *)
(*                              when all their components are equal.          *)
(*               ndistr_sum == a scalar normalized distribution sums to one.  *)
(*            ndistr_diracE == the Dirac distribution has its specified       *)
(*                             point mass.                                    *)
(* expression_variables_context, variables_context                            *)
(*                          == every referenced classical key belongs to      *)
(*                             the fixed context.                             *)
(*               eval_local == expression evaluation depends only on its      *)
(*                              classical footprint.                          *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets functions
  cardinality.
From mathcomp.analysis Require Import topology normedtype sequences.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd mxnorm
  hermitian inhabited prodvect tensor lfpred quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Export cqstate.
Import Order.LTheory GRing.Theory Num.Def Num.Theory DefaultQMem.Exports.
Import Summable.Exports VDistr.Exports HermitianTopology ExtNumTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.
Local Notation C := hermitian.C.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.

(* Normalized distributions inherit the existing subdistribution structure. *)
HB.mixin Record VDistr_isNormalized (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) (f : I -> V) of @VDistr I R V f := {
  vdistr_sum_eq1 : `|sum f| = 1;
}.
HB.structure Definition VNDistr (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) :=
  {f of @VDistr I R V f & VDistr_isNormalized I R V f}.
Notation "{ 'vndistr' I -> V }" := (VNDistr.type I%type V%type)
  (at level 0, I at level 98, V at level 99,
   format "{ 'vndistr'  I  ->  V }") : type_scope.

HB.instance Definition _ (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) := gen_eqMixin {vndistr I -> V}.
HB.instance Definition _ (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) := gen_choiceMixin {vndistr I -> V}.

Definition vndistr_of_vdistr (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) (f : {vdistr I -> V})
    (H : `|sum f| = 1) : {vndistr I -> V}.
Proof.
case: f H=> f [B S D] H.
exact: (VNDistr.Pack (@VNDistr.Class I R V f B S D
  (@VDistr_isNormalized.Axioms_ I R V f B S D H))).
Defined.
Arguments vndistr_of_vdistr {I R V} f _.

Section VNDistrTheory.
Context {I : choiceType} {R : realType} {V : vorderNormedVectType R[i]}.
Variables (f g : {vndistr I -> V}).
Lemma vndistrP : f = g <-> f =1 g.
Proof.
split=>[->//|]; move: f g=>[f0 +][g0 +]/=/funext eqf.
rewrite eqf=> [] [[B][S][H0 H1][Hn]] [[?][?][??][?]].
by rewrite (Prop_irrelevance B) (Prop_irrelevance S)
 (Prop_irrelevance H0) (Prop_irrelevance H1) (Prop_irrelevance Hn).
Qed.
Lemma vndistr_sum_neq0 : sum f != 0.
Proof. by apply/eqP=>h; move: (vdistr_sum_eq1 (s := f)); rewrite h normr0=>/eqP; rewrite eq_sym oner_eq0. Qed.
End VNDistrTheory.

Definition NDistr (I : choiceType) := {vndistr I -> C}.
Arguments NDistr : simpl never.

Section NDistrTheory.
Context {I : choiceType}.
Variable mu : NDistr I.
Lemma ndistr_sum : sum mu = 1.
Proof. by move: (vdistr_sum_eq1 (s := mu)); rewrite ger0_norm ?vdistr_sum_ge0. Qed.
End NDistrTheory.

Definition ndistr_of_distr {I : choiceType} (mu : Distr I)
    (H : sum mu = 1) : NDistr I.
Proof.
refine (@vndistr_of_vdistr I _ _ mu _).
by rewrite H normr1.
Defined.

Lemma ndistr_dirac_ge0 (I : choiceType) (i : I) :
  forall j, (0 : C) <= sunit_def i (1 : C) j.
Proof. by move=>j; rewrite /sunit_def; case: eqP=>_ //; rewrite ler01. Qed.
Lemma ndistr_dirac_sum_le1 (I : choiceType) (i : I) :
  `|sum (sunit_def i (1 : C))| <= 1.
Proof. by rewrite sunit_sum normr1. Qed.
Lemma ndistr_dirac_normalized (I : choiceType) (i : I) :
  `|sum (sunit_def i (1 : C))| = 1.
Proof. by rewrite sunit_sum normr1. Qed.
Definition ndistr_dirac (I : choiceType) (i : I) : NDistr I.
Proof.
exact: (vndistr_of_vdistr
  (VDistr.build (ndistr_dirac_ge0 i) (ndistr_dirac_sum_le1 i))
  (ndistr_dirac_normalized i)).
Defined.
Lemma ndistr_diracE (I : choiceType) (i j : I) :
  ndistr_dirac i j = if j == i then 1 else 0.
Proof. by rewrite /ndistr_dirac /vndistr_of_vdistr /VDistr.build /= /sunit_def. Qed.

Lemma vndistr_of_vdistrE (I : choiceType) (R : realType)
    (V : vorderNormedVectType R[i]) (f : {vdistr I -> V})
    (H : `|sum f| = 1) i : vndistr_of_vdistr f H i = f i.
Proof. by case: f H=> f [B S D] H. Qed.
Lemma ndistr_of_distrE (I : choiceType) (mu : Distr I)
    (H : sum mu = 1) i : ndistr_of_distr H i = mu i.
Proof. by rewrite /ndistr_of_distr vndistr_of_vdistrE. Qed.

Notation ndexpr T := (expr_ (NDistr T)).

Definition identifier := (cType * (String.string * String.string))%type.
Definition key {t} (x : cvar t) : identifier := (t, cvname x).
Definition context_identifiers : {fset identifier} :=
  [fset (slot_type i, val i) | i : context_slot cqstate.G]%fset.
Lemma key_in_context t (x : cvar t) : key x \in context_identifiers.
Proof.
apply/imfsetP; exists (cvar_slot x)=>//.
by rewrite /key cvar_slot_type.
Qed.

(* HOAS lambdas may select different variables at different arguments.
   Every selected variable is declared in the same fixed finite classical context. *)
Fixpoint expression_variables {A} (e : expr_ A) : set identifier :=
  match e with
  | var_ t x => set1 (key x)
  | cst_ A a => set0
  | app_ A B f a => setU (expression_variables f) (expression_variables a)
  | lam_ A B f => fun x => exists a, expression_variables (f a) x
  end.

Lemma expression_variables_context A (e : expr_ A) k :
  expression_variables e k -> k \in context_identifiers.
Proof.
elim: e=>[t x|B a|B C f IHf a IHa|B C f IHf] /=.
- move=>->; exact: key_in_context.
- by [].
- by move=>[h|h]; [exact: IHf | exact: IHa].
- by move=>[a h]; exact: IHf a h.
Qed.

Inductive command :=
  | Skip
  | Abort
  | Assign {t} of cvar t & expr_ (eval_ctype t)
  | Random {t} of cvar t & ndexpr (eval_ctype t)
  | Measure {t u : qType} of cvar (QType t) & wf_qreg u & mexpr (eval_qtype t) (eval_qtype u)
  | Initialize {u} of wf_qreg u & sexpr (eval_qtype u)
  | Unitary {u} of wf_qreg u & uexpr (eval_qtype u)
  | Sequence of command & command
  | Conditional of bexpr & command & command
  | While of bexpr & command.

Definition zero_state (u : qType) : 'NS('Ht u) :=
  [NS of t2tv (witness (eval_qtype u))].

Fixpoint writes (c : command) : seq identifier :=
  match c with
  | Assign t x e => [:: key x]
  | Random t x p => [:: key x]
  | Measure t u x q M => [:: key x]
  | Sequence c1 c2 | Conditional _ c1 c2 => writes c1 ++ writes c2
  | While _ c => writes c
  | _ => [::]
  end.

Fixpoint variables (c : command) : set identifier :=
  match c with
  | Assign t x e => setU (set1 (key x)) (expression_variables e)
  | Random t x p => setU (set1 (key x)) (expression_variables p)
  | Measure t u x q M => setU (set1 (key x)) (expression_variables M)
  | Initialize u q phi => expression_variables phi
  | Unitary u q U => expression_variables U
  | Sequence c1 c2 => setU (variables c1) (variables c2)
  | Conditional b c1 c2 => setU (expression_variables b) (setU (variables c1) (variables c2))
  | While b c => setU (expression_variables b) (variables c)
  | _ => set0
  end.

Lemma variables_context (c : command) k :
  variables c k -> k \in context_identifiers.
Proof.
elim: c=>[||t x e|t x p|t u x q M|u q phi|u q U|
  c1 IH1 c2 IH2|b c1 IH1 c2 IH2|b c IH] /=.
- by [].
- by [].
- move=>[->|h]; first exact: key_in_context.
  exact: expression_variables_context h.
- move=>[->|h]; first exact: key_in_context.
  exact: expression_variables_context h.
- move=>[->|h]; first exact: key_in_context.
  exact: expression_variables_context h.
- exact: expression_variables_context.
- exact: expression_variables_context.
- by move=>[h|h]; [exact: IH1 | exact: IH2].
- move=>[h|[h|h]]; first exact: expression_variables_context h.
  + exact: IH1.
  + exact: IH2.
- move=>[h|h]; first exact: expression_variables_context h.
  exact: IH.
Qed.

Fixpoint quantum_variables (c : command) : {set mlab} :=
  match c with
  | Measure t u x q M => mset q
  | Initialize u q _ | Unitary u q _ => mset q
  | Sequence c1 c2 | Conditional _ c1 c2 =>
      (quantum_variables c1 :|: quantum_variables c2)%SET
  | While _ c => quantum_variables c
  | _ => finset.set0
  end.

Fixpoint unroll (b : bexpr) (c : command) n :=
  match n with
  | 0%N => Abort
  | n.+1 => Conditional b (Sequence c (unroll b c n)) Skip
  end.

Definition agree_on (xs : set identifier) (s t : cmem) :=
  forall u (x : cvar u), xs (key x) -> (s.[x] = t.[x])%M.

Lemma eval_local A (e : expr_ A) s t :
  agree_on (expression_variables e) s t -> esem e s = esem e t.
Proof.
elim: e=>[u x|B a|B C f IHf a IHa|B C f IHf] /= Hst.
- apply: Hst; by [].
- by [].
- have Ef : esem f s = esem f t.
    apply: IHf=>u x Hx; apply: Hst; by left.
  have Ea : esem a s = esem a t.
    apply: IHa=>u x Hx; apply: Hst; by right.
  by rewrite /= Ef Ea.
- apply/funext=>a; apply: (IHf a)=>u x Hx.
  apply: Hst; by exists a.
Qed.

Lemma agree_on_refl xs s : agree_on xs s s.
Proof. by move=>u x _. Qed.

Lemma agree_on_sym xs s t : agree_on xs s t -> agree_on xs t s.
Proof. by move=>Hst u x Hx; symmetry; apply: Hst. Qed.
