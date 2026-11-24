(**md**************************************************************************)
(* # Classical memory, CQ states, and summable kernels                        *)
(*                                                                            *)
(* A fixed finite classical context assigns countable value types to names.  *)
(* Generic kernels and CQ states use summable operator-valued families.      *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*         classical_context == finite name-to-type map with countability     *)
(*                              evidence for every declared value type.      *)
(*                         G == the fixed classical context.                 *)
(*             cvar T, cmem == declared variables and dependent finite stores. *)
(*              expr_, esem == expressions and their evaluation in a store.  *)
(*                   semType == kernels with subdistribution-valued rows of  *)
(*                              completely positive operations.              *)
(*              sunit, sdlet == deterministic and discrete kernel constructs. *)
(*                      slet == sequential kernel composition.               *)
(*       sem_lim, while_sem == kernel limits and unbounded loop denotation.  *)
(*                     state == subnormalized CQ states over a choiceType.   *)
(*                    mass d == sum of the traces of the state components.   *)
(*      chain_sup, chain_inf == limits of increasing and decreasing states.  *)
(*                   mix w d == a subdistribution-weighted mixture of states. *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(*          memory_countable == the fixed classical store type is countable. *)
(*   get_set_eq, get_set_ne == memory reads after updates at the same or a   *)
(*                              different variable.                           *)
(*     sletA, slet1l, slet1r == associativity and skip identities for          *)
(*                              composition.                                  *)
(*        while_sem_fixpoint == a loop equals its one-step unfolding.        *)
(*           while_sem_least == the loop limit is below every upper bound   *)
(*                              of its finite approximants.                  *)
(*      mass_trace, mass_norm == mass is the trace and norm of the state sum. *)
(*          chain_sup_least == increasing states have the stated least      *)
(*                              upper bound.                                  *)
(*      chain_inf_greatest == decreasing states have the stated greatest    *)
(*                              lower bound.                                  *)
(*                      mixE == each mixture component is its weighted sum.  *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra interval_inference sesquilinear.
From Stdlib Require Import Program.Equality String.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets functions cardinality.
From mathcomp.analysis Require Import topology normedtype sequences.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd mxnorm
  hermitian inhabited prodvect tensor superop lfpred quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.

Import Order.LTheory GRing.Theory Num.Def Num.Theory DefaultQMem.Exports
  Summable.Exports ExtNumTopology HermitianTopology Bounded.Exports VDistr.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Notation C := hermitian.C.

Definition name := (string * string)%type.
Record classical_context := ClassicalContext {
  context_map : {fmap name -> cType};
  context_countable : forall n t, context_map.[?n]%fmap = Some t ->
    countable [set: eval_ctype t]
}.
Definition context_type (G : classical_context) (n : name) : cType :=
  odflt (QType QUnit) (context_map G).[?n]%fmap.
Coercion context_type : classical_context >-> Funclass.

Section CountableCarrier.
Variables (T : ihbType) (h : countable [set: T]).
Definition carrier_pickle : T -> nat := projT1 (cid (elimT (countable_injP [set: T]) h)).
Lemma carrier_pickle_inj : injective carrier_pickle.
Proof. exact: (in2TT (projT2 (cid (elimT (countable_injP [set: T]) h)))). Qed.
Definition carrier_decode (n : nat) : T :=
  xget (witness T) [set x | carrier_pickle x = n].
Lemma carrier_pickleK : cancel carrier_pickle carrier_decode.
Proof.
move=>x; apply: carrier_pickle_inj.
exact: (@xgetI T (witness T) [set y | carrier_pickle y = carrier_pickle x] x erefl).
Qed.
#[local] HB.instance Definition _ := Countable.copy T (can_type carrier_pickleK).
Definition carrier_countType : countType := Countable.clone T _.
End CountableCarrier.

Definition context_slot (G : classical_context) := domf (context_map G).
Definition slot_type (G : classical_context) (i : context_slot G) : cType :=
  (context_map G) i.
Lemma slot_countable (G : classical_context) (i : context_slot G) :
  countable [set: eval_ctype (slot_type i)].
Proof.
exact (@context_countable G (val i) ((context_map G) i) (esym (Some_fnd i))).
Qed.
Definition slot_value (G : classical_context) (i : context_slot G) : countType :=
  carrier_countType (slot_countable i).
#[local] Parameter G : classical_context.

Definition cmem := {dffun forall i : context_slot G, slot_value i}.
Definition default_memory : cmem :=
  [ffun i => witness (eval_ctype (slot_type i))].

Inductive cvar (T : cType) :=
  CVar (cvname : name) of (context_map G).[?cvname]%fmap == Some T.
Arguments cvar T : clear implicits.
Definition cvname {T} (x : cvar T) := let: CVar n _ := x in n.
Definition cvtype {T} (x : cvar T) := T.
Lemma cvar_declared {T} (x : cvar T) :
  (context_map G).[?cvname x]%fmap = Some T.
Proof. case: x=>n h /=; exact: eqP h. Qed.
Lemma cvar_in_context {T} (x : cvar T) : cvname x \in domf (context_map G).
Proof. by rewrite -fndSome cvar_declared. Qed.
Definition cvar_slot {T} (x : cvar T) : context_slot G := [` cvar_in_context x]%fset.
Lemma cvar_slot_type {T} (x : cvar T) : slot_type (cvar_slot x) = T.
Proof.
apply: Some_inj; rewrite /slot_type Some_fnd; exact: cvar_declared.
Qed.
Definition cmget  (m : cmem) (T : cType) (n : name) : eval_ctype T :=
  match insub n : option (context_slot G) with
  | Some i => orapp (witness (eval_ctype T))
      (fun e : slot_type i = T => cast_ctype e (m i))
  | None => witness (eval_ctype T)
  end.
Definition cmset {T} (m : cmem) (n : name) (v : eval_ctype T) : cmem :=
  [ffun i => orapp (m i) (fun e : T = slot_type i =>
    if n == val i then cast_ctype e v else m i)].

Notation "m .[ x ]" := (@cmget m (cvtype x%V) (cvname x%V)) : mem_scope.
Notation "m .[ x <- v ]" := (@cmset (cvtype x%V) m (cvname x%V) v) : mem_scope.

Lemma cmget_slot  (m : cmem) (i : context_slot G) :
  cmget m (slot_type i) (val i) = m i.
Proof.
rewrite /cmget valK /orapp; case: eqP=>// e.
exact: cast_ctype_id.
Qed.
Lemma get_set_slot {T} (m : cmem) (i : context_slot G)
    (e : slot_type i = T) (v : eval_ctype T) :
  cmget (cmset m (val i) v) T (val i) = v.
Proof.
case: T / e v=>v.
rewrite cmget_slot /cmset ffunE /orapp eqxx.
case: eqP=>// ee; exact: cast_ctype_id.
Qed.
Lemma get_set_eq {T} (m : cmem) (x : cvar T) (v : eval_ctype T) :
  cmget (cmset m (cvname x) v) T (cvname x) = v.
Proof. exact (@get_set_slot T m (cvar_slot x) (cvar_slot_type x) v). Qed.
Lemma get_set_nex {T U} (m : cmem) (x y : name) (v : eval_ctype T) :
  x != y -> cmget (cmset m x v) U y = cmget m U y.
Proof.
move=>xy; rewrite /cmget; case: insubP=>// i hi ey /=.
rewrite /cmset ffunE /orapp; case: eqP=>// e.
rewrite ey (negPf xy).
by case: eqP.
Qed.
Lemma get_set_net {T U} (m : cmem) (x y : name) (v : eval_ctype T) :
  T <> U -> cmget (cmset m x v) U y = cmget m U y.
Proof.
move=>TU; rewrite /cmget; case: insubP=>// i hi ey /=.
rewrite /orapp; case: eqP=>// e.
rewrite /cmset ffunE /orapp; case: eqP=>// e'.
exfalso; apply: TU; exact: etrans e' e.
Qed.
Lemma get_set_ne {T U} (m : cmem) (x y : name) (v : eval_ctype T) :
  (T <> U \/ x != y) -> cmget (cmset m x v) U y = cmget m U y.
Proof. by move=>[/get_set_net|/get_set_nex]->. Qed.

Inductive expr_ : Type -> Type :=
| var_ {T} of cvar T : expr_ (eval_ctype T)
| cst_ {A} of A : expr_ A
| app_ {A B} of expr_ (A -> B) & expr_ A : expr_ B
| lam_ {A B} of (A -> expr_ B) : expr_ (A -> B).
Arguments expr_ A : clear implicits.
Arguments var_ {T} _.
Arguments cst_ {A} _.
Arguments app_ {A B} _ _.
Arguments lam_ {A B} _.
Coercion var_ : cvar >-> expr_.
Fixpoint esem {A} (e : expr_ A) (m : cmem) : A :=
  match e in expr_ A return A with
  | var_ T x => (m.[x])%M
  | cst_ A c => c
  | app_ A B f a => esem f m (esem a m)
  | lam_ A B f => fun a => esem (f a) m
  end.

Notation bexpr := (expr_ bool).
Notation dexpr T := (expr_ (Distr T)).
Notation uexpr T := (expr_ 'FU('Hs T)).
Notation sexpr T := (expr_ 'NS('Hs T)).
Notation mexpr F T := (expr_ 'QM(F;'Hs T)).
Notation "x %:US" := (cst_ (x : 'FU)) (at level 2, format "x %:US").
Notation "x %:DS" := (cst_ (x : 'FD)) (at level 2, format "x %:DS").
Notation "x %:MS" := (cst_ (x : 'QM)) (at level 2, format "x %:MS").
Notation app2_ f x1 x2 := (app_ (app_ f x1%X) x2%X).
Notation "c %:CS"    := (@cst_ _ c) (at level 2, format "c %:CS").
Notation "c '%:F1' e"    := (app_ (@cst_ _ c) (e)%X)
  (at level 2, format "c %:F1  e").
Notation "c '%:F2' e1 e2"    := (app2_ (@cst_ _ c) e1 e2)
  (at level 2, e1 at next level, format "c %:F2  e1 e2").
Notation "e1 == e2" := (app2_ (cst_ (fun x y=> (x == y)%B)) e1 e2) : xsyn_scope.
Notation "e1 <= e2" := (app2_ (cst_ (fun x y=> (x <= y)%O)) e1 e2) : xsyn_scope.
Notation "e1 < e2" := (app2_ (cst_ (fun x y=> (x < y)%O)) e1 e2)   : xsyn_scope.
Notation "e1 || e2" := (app2_ (cst_ orb  ) e1 e2)  : xsyn_scope.
Notation "e1 && e2" := (app2_ (cst_ andb ) e1 e2)  : xsyn_scope.
Notation "~~ e"     := (app_ (cst_ negb) e%X)      : xsyn_scope.
Notation "e1 != e2" := ((~~ (e1 == e2))%X)         : xsyn_scope.
Notation "e1 + e2"  := (app2_ (cst_ +%R) e1 e2)    : xsyn_scope.
Notation "- e"  := (app_ (cst_ GRing.opp) e%X)     : xsyn_scope.
Notation "e1 - e2"  :=
  (app2_ (cst_ +%R) e1 (app_ (cst_ GRing.opp) e2%X)) : xsyn_scope.
Notation "e1 * e2"  := (app2_ (cst_ *%R) e1 e2)    : xsyn_scope.
Notation "e1 :: e2" := (app2_ (cst_ cons) e1 e2)   : xsyn_scope.
(* Notation "` x"      := (@var_ _ x%V) : xsyn_scope. *)
Notation "m %/ d"   := (app2_ (cst_ divn) m d)     : xsyn_scope.
Notation "m %% d"   := (app2_ (cst_ modn) m d)     : xsyn_scope.
Notation "m %| d"   := (app2_ (cst_ dvdn) m d)     : xsyn_scope.
Notation "s .[ i ]" := (app2_ (cst_ (@nth _ (witness _))) s i) : xsyn_scope.
Notation "e1 '+n' e2"  := (app2_ (cst_ addn) e1 e2)
  (at level 50, e2 at next level, left associativity) : xsyn_scope.
Notation "e1 '-n' e2"  := (app2_ (cst_ subn) e1 e2)
  (at level 50, e2 at next level, left associativity) : xsyn_scope.
Notation "e1 '*n' e2"  := (app2_ (cst_ muln) e1 e2)
  (at level 40, e2 at next level, left associativity) : xsyn_scope.

Lemma context_type_countable (G : classical_context) (n : name) :
  countable [set: eval_ctype (G n)].
Proof.
rewrite /context_type; case E: ((context_map G).[?n]%fmap)=>[t|] /=.
- exact: (context_countable E).
- exact: countableP.
Qed.
Lemma memory_countable : countable [set: cmem].
Proof. exact: countableP. Qed.
Lemma memory_ext (m n : cmem) :
  (forall i : context_slot G, m i = n i) -> m = n.
Proof. by move=>h; apply/ffunP. Qed.

Section summable_linear.
Context {I : choiceType} {R : realType} {V W : normedVectType R[i]}.

Lemma linear_bounded (f : {linear V -> W}) : 
  exists k, 0 < k /\ forall v, `|f v| <= k * `|v|.
Proof.
move: (pselect (exists v, `|f v| != 0)%classic)=>[[v Pv]|Ps] ; last first.
  exists 1; split=>[|v]; first by apply: ltr01.
  by move: Ps; rewrite mul1r -forallNP=>/(_ v)/negP; rewrite negbK=>/eqP->.
have Pc: compact [set x : V | `|x| = 1].
  apply: (subclosed_compact _ (compact_norm_le (V := V) (e := 1)))=>[|?/=->//].
  rewrite (_ : mkset _ = (fun x=>`|x|) @^-1` [set x : R[i] | x = 1])%classic.
  by apply/funext=>i /=.
  apply: closed_comp=>[? _ |]; [apply: norm_continuous | apply: cclosed_eq].
pose S := ((fun x=>`|x|) @` (f @` [set x | `|x| = 1]))%classic.
have Sr: (S `<=` [set` Num.real])%classic.
  by move=>i; rewrite /S/==>[[y Py <-]]; apply/normr_real.
have Pc1: compact S.
  apply: continuous_compact. apply/continuous_subspaceT/norm_continuous.
  apply: continuous_compact=>//. apply/continuous_subspaceT/linear_continuous.
have v0: v != 0 by apply/negP=>/eqP v0; move: Pv; rewrite v0 linear0 normr0 eqxx.
have Sv : forall v, v != 0 -> S `|f (`|v|^-1 *: v)|.
  move=>u Pu; rewrite/S/=; exists (f (`|u|^-1 *: u))=>//; exists (`|u|^-1 *: u)=>//.
  by rewrite normrZ ger0_norm ?invr_ge0// mulVf// normr_eq0.
have s0 : (S !=set0)%classic by exists `|f (`|v|^-1 *: v)|; apply: Sv.
move: (extNum_compact_max Sr Pc1 s0)=>[e Pe1 Pe2].
have egt0: 0 < e. 
  apply/(lt_le_trans _ (Pe2 _ (Sv _ v0))); rewrite linearZ/= normrZ.
  by rewrite ger0_norm ?invr_ge0// mulr_gt0// ?invr_gt0 normr_gt0// -normr_eq0.
exists e; split=>// u.
case: (@eqP _ u 0)=>[->|]; first by rewrite linear0 !normr0 mulr0.
move=>/eqP Pu; move: (Pe2 _ (Sv _ Pu)).
by rewrite linearZ/= normrZ ger0_norm ?invr_ge0// ler_pdivrMl 1?mulrC// normrE.
Qed.

Lemma cvg_linear_sum (x : I -> V) (f : {linear V -> W}) :
  cvg ((psum x) @ totally)%classic -> f (sum x) = sum (f \o x)%FUN.
Proof. apply/cvg_linear_sumG/linear_bounded. Qed.

Lemma cvg_linearP_sum (x : I -> V) (f : V -> W) : linear f ->
  cvg ((psum x) @ totally)%classic -> f (sum x) = sum (f \o x)%FUN.
Proof. by move=>Pf; rewrite (linearlfE Pf); apply: cvg_linear_sum. Qed.

Lemma summable_linear_sum (x : {summable I -> V}) (f : {linear V -> W}) :
  f (sum x) = sum (f \o x)%FUN.
Proof. apply/summable_linear_sumG/linear_bounded. Qed.

End summable_linear.

Section Summable_Reindex.

Section Theory.
Lemma summableW (I : choiceType) (K : numFieldType) (V : normedZmodType K) (f : I -> V) :
  summable f <-> exists (M : K), forall J, psum (fun i=>`|f i|) J <= M.
Proof.
split=>[[M [S/= _ PS]]|[M PM]].
exists M=>J; apply/(le_trans (y := psum (fun i : I => `|f i|) (J `|` S)%fset)).
apply: psum_ler=>//; apply: fsubsetUl. apply: PS=>/=; apply/fsubsetUr.
exists M; near=>J; apply: PM.
Unshelve. end_near.
Qed.

Section Simple.
Context {I J : choiceType}.
Variable (h : J -> I) (h' : I -> option J).
Hypothesis (hK : pcancel h h') (h'K : ocancel h' h).
Variable (j0 : J).

Definition Si (S : {fset I}) := [fset i in S | h' i != None]%fset.
Definition h'' := (fun i => match h' i with | Some j => j | None => j0 end).
Definition Sj (S : {fset I}) := (h'' @` (Si S))%fset.

Lemma Sj_in_Si (S : {fset I}) : forall j : Sj S, h (val j) \in Si S.
Proof.
move=>[j/=]; move=>/imfsetP[i /imfsetP[i' /=]]; rewrite !inE=>/andP[] Pi1 Pi2 ->.
move: (h'K i')=>/[swap]; rewrite /oapp/h''; case E: (h' i').
by move=><-->; apply/andP=>[]. by rewrite E in Pi2.
Qed.
Definition hj (S : {fset I}) := (fun j : Sj S => [`(Sj_in_Si j)]%fset).

Lemma Si_in_Sj (S : {fset I}) : forall i : Si S, h'' (val i) \in Sj S.
Proof.
move=>[i /=/imfsetP[i']]; rewrite !inE=>/andP[]Pi1 Pi2 ->.
by apply/imfsetP; exists i'=>//; rewrite !inE/= Pi1 Pi2.
Qed.
Definition hi (S : {fset I}) := (fun i : Si S => [`(Si_in_Sj i)]%fset).

Lemma hiK (S : {fset I}) : cancel (@hi S) (@hj S).
Proof.
move=>[i/= Pi]; apply/val_inj. rewrite/=/h''.
move: Pi=>/imfsetP[i' /=]; rewrite inE=>/andP[] _ + ->.
by case E: (h' i')=>// _; move: (h'K i'); rewrite E.
Qed.
Lemma hjK (S : {fset I}) : cancel (@hj S) (@hi S).
Proof. by move=>[j/= Pj]; apply/val_inj; rewrite/=/h''; move: (hK j)=>->. Qed.

Lemma hj_bijective (S : {fset I}) : bijective (@hj S).
Proof. exists (@hi S). apply: hjK. apply: hiK. Qed.
Lemma hi_bijective (S : {fset I}) : bijective (@hi S).
Proof. exists (@hj S). apply: hiK. apply: hjK. Qed.

Lemma Si_le_S (S : {fset I}) : (Si S `<=` S)%fset.
Proof. by apply/fsubsetP=>i/imfsetP[i'/= + ->]; rewrite inE=>/andP[]. Qed.

Lemma Si_idp (S : {fset J}) : Si (h @` S)%fset = (h @` S)%fset.
Proof.
apply/eqP/fset_eqP=>i; apply/eqb_iff; split.
by move: (Si_le_S (h @` S)%fset)=>/fsubsetP/(_ i).
move=>/imfsetP[i' /= Pi ->]; apply/imfsetP; exists (h i')=>//=.
rewrite inE hK; apply/andP; split=>//.
by apply/imfsetP; exists i'.
Qed.

Context {R : realType} {C : extNumType R}.
Implicit Type (V : completeNormedModType C).

Definition Hf V (f : I -> V) := forall i, h' i = None -> f i = 0.

Lemma nin_Si_eq0 V (f : I -> V) (S : {fset I}) i : 
  Hf f -> i \in S -> i \notin Si S -> f i = 0.
Proof. rewrite inE/= inE negb_and=>+->/=; rewrite negbK=>P/eqP; apply: P. Qed.

Lemma psum_Si V (f : I -> V) (S : {fset I}) : Hf f -> psum f S = psum f (Si S).
Proof.
symmetry; rewrite/psum !(big_in_fsetE f); apply: big_fset_incl=>//. apply: Si_le_S.
by move=>i Pi /(nin_Si_eq0 H Pi)->.
Qed.

Lemma psum_Sj V (f : I -> V) (S : {fset I}) : 
  Hf f -> psum f S = psum (fun j => f (h j)) (Sj S).
Proof.
move=>P; rewrite psum_Si// /psum (reindex (@hj S))//=.
exists (@hi S)=>[+ _|+ _]; [apply: hjK | apply: hiK].
Qed.

Lemma reindex_summableP_simple V (f : I -> V) : 
  Hf f -> summable (f \o h)%FUN <-> summable f.
Proof.
split=>/summableW[M/= PM]; exists M; near=>S.
  rewrite psum_Sj=>[i/H|]; last by apply/PM.
  by rewrite /normf=>->; rewrite normr0.
suff ->: S = Sj (h @` S)%fset.
by rewrite/= -(psum_Sj (f := fun i => `|f i|))//; move=>i/H->; rewrite normr0.
apply/eqP/fset_eqP=>j; apply/eqb_iff; split.
move=>Pj; apply/imfsetP; exists (h j);
by rewrite/h'' ?inE/= hK//; apply/andP; split=>//; apply/imfsetP; exists j.
move=>/imfsetP[i/=/imfsetP[i' /=]]; rewrite !inE=>/andP[]/imfsetP[j'/=].
by move=>+->+->->; rewrite /h'' hK.
Unshelve. all: end_near.
Qed.

Lemma sum_reindex_simple V (f : I -> V) : 
  Hf f -> summable (f \o h)%FUN -> sum f = sum (f \o h)%FUN.
Proof.
move=>Pf Sf.
have /cvgrPdist_lt Pc: (psum (f \o h)%FUN @ totally --> sum (f \o h))%classic.
by move: (summable_cvg (f := Summable.build Sf)).
suff: (psum f @ totally --> sum (f \o h))%classic by move=>/cvg_lim<-.
apply/cvgrPdist_lt=>e egt0.
move: (Pc e egt0)=>[S _ PS].
exists (h @` S)%fset=>// T/= /fsubsetP PT.
rewrite psum_Sj//; apply: PS=>/=.
apply/fsubsetP=>j Pj; apply/imfsetP.
exists (h j); last by rewrite/h''//= hK.
rewrite !inE/= hK; apply/andP; split=>//.
by apply/(PT (h j))/imfsetP; exists j.
Qed.
End Simple.

Context {I J : choiceType} {R : realType} {C : extNumType R} (V : completeNormedModType C).
Variable (h : J -> I) (h' : I -> option J).
Hypothesis (hK : pcancel h h') (h'K : ocancel h' h).

Lemma reindex_summableP (f : I -> V) : 
  (forall i, h' i = None -> f i = 0) -> summable (f \o h)%FUN <-> summable f.
Proof.
move: (pselect (exists j0 : J, True))=>[[j0 _]|P].
by apply: reindex_summableP_simple.
move=>Pf; have IH: forall i, f i = 0.
  by move=>i; apply/Pf; case: (h' i)=>// a; exfalso; apply: P; exists a.
by split=> _; exists 0; near=>S; rewrite/psum big1//==>? _; rewrite /normf/= IH normr0.
Unshelve. all: end_near.
Qed.

Lemma sum_reindex (f : I -> V) : 
  (forall i, h' i = None -> f i = 0) ->
    summable (f \o h)%FUN -> sum f = sum (f \o h)%FUN.
Proof.
move: (pselect (exists j0 : J, True))=>[[j0 _]|P].
by apply: sum_reindex_simple.
move=>Pf _.
have IH: forall i, f i = 0.
  by move=>i; apply/Pf; case: (h' i)=>// a; exfalso; apply: P; exists a.
rewrite /sum.
have ->: psum f = fun => 0 by apply/funext=>S; rewrite/psum big1//.
have ->: psum (f \o h) = fun => 0 by apply/funext=>S; rewrite/psum big1//=.
by rewrite !lim_cst.
Qed.

Lemma sum_reindexV (f : I -> V) : 
  (forall i, h' i = None -> f i = 0) ->
    summable f -> sum (f \o h)%FUN = sum f.
Proof. by move=>P1 P2; rewrite sum_reindex// reindex_summableP. Qed.
End Theory.

Lemma norm_split {R : numFieldType} {V : normedZmodType R} (e : R) (z x y : V) :
  `|x - z| < e / 2 -> `|y - z| < e / 2 -> `|x - y| < e.
Proof.
move=>P1; rewrite -normrN opprB=>/(ltrD P1).
rewrite -splitr; apply/le_lt_trans/ler_distD.
Qed.

Section sum_sigma_cvg.
Context {I : choiceType} {R : realType} {C : extNumType R} {V : completeNormedModType C}.

Lemma summable_sigma_nat_cvg (h : I -> nat) (F : I -> V) : summable F -> 
    (sum (fun i : {i : I | (h i < n)%N} => F (val i)) @[n --> \oo] --> sum F)%classic.
Proof.
move=>SF. move: {+}SF=>/summableW[M PM].
have Pcn: forall n, cvg (psum (fun i : {i : I | (h i < n)%N} => F (val i)) @ totally)%classic.
move=>n; apply: norm_bounded_cvg.
exists M; near=>J.
apply/(le_trans _ (PM (val @` J)%fset)).
rewrite !psum_seq_fsetE big_imfset// =>i j _ _; apply/val_inj.
apply/cvgrPdist_lt=>e egt0.
move: (summable_cvg (f := Summable.build SF))=>/cvgrPdist_lt/(_ _ (e2gt0 egt0))[S1/=] _ P2.
pose N2 := (\max_(i <- (h @` S1)%fset) i).+1.
exists N2=>// N/= PN.
move: (Pcn N)=>/cvgrPdist_lt/(_ _ (e2gt0 egt0))[S2/=] _ P4.
have Ph: forall i : S1, (h (val i) < N)%N.
move=>[i/= Pi]; apply: (leq_trans _ PN); rewrite/N2 ltnS.
have Phi: h i \in (h @` S1)%fset by apply/imfsetP; exists i.
rewrite big_seq_fsetE/= (bigmax_sup [`Phi]%fset)//.
pose hs := fun i : S1 => exist (fun j => (h j < N)%N) _ (Ph i) : {i : I | (h i < N)%N}.
pose S := ([fset hs i | i : S1] `|` S2)%fset.
have /P4 Q2: (S2 `<=` S)%fset by apply/fsubsetUr.
have /P2 Q3: (S1 `<=` (val @` S))%fset.
  apply/fsubsetP=>i Pi; apply/imfsetP.
  exists (hs [`Pi])%fset=>//=; rewrite !inE/=; apply/orP; left. 
  by apply/imfsetP; exists [`Pi]%fset.
apply/(norm_split Q3).
rewrite psum_seq_fsetE big_imfset/=; first by move=>i j _ _; apply/val_inj.
rewrite -psum_seq_fsetE; apply: Q2.
Unshelve. end_near.
Qed.

Lemma summable_sigma_nat_is_cvg (h : I -> nat) (F : I -> V) : summable F -> 
    cvg (sum (fun i : {i : I | (h i < n)%N} => F (val i)) @[n --> \oo])%classic.
Proof. by move/(summable_sigma_nat_cvg h)=>P1; apply/cvg_ex; exists (sum F). Qed.

Lemma summable_sigma_nat_lim (h : I -> nat) (F : I -> V) : summable F -> 
  lim (sum (fun i : {i : I | (h i < n)%N} => F (val i)) @[n --> \oo])%classic = sum F.
Proof. by move=>/(summable_sigma_nat_cvg h)/cvg_lim->. Qed.

End sum_sigma_cvg.

End Summable_Reindex.

Section SumE.
Context {R : realType} {C : extNumType R} .

Lemma sum_summableE {I J : choiceType} {V : completeNormedModType C} (f : I -> {summable J -> V}) j :
  cvg (psum f @ totally)%classic -> sum f j = sum (fun i => f i j).
Proof.
move=>/cvgrPdist_lt Pc1.
suff: (psum (fun i : I => f i j) @ totally --> sum f j)%classic.
by move=>/cvg_lim P1; symmetry; apply: P1.
apply/cvgrPdist_lt=>c cgt0.
near=>t. have: (`|sum f - psum f t| < c) by near: t; apply: Pc1.
apply/le_lt_trans/(le_trans _ (psum_norm_ler_norm (sum f - psum f t) [fset j]%fset)).
by rewrite psum1 /normf !summableE /psum summable_sumE.
Unshelve. end_near.
Qed.

Lemma sum_summable_soE_cvg {U : chsType} {I : choiceType} (f : I -> 'SO(U)) (v : 'End(U)) :
  cvg (psum f @ totally)%classic -> 
    (psum (fun i : I => f i v) @ totally --> sum f v)%classic.
Proof.
move=>/cvgrPdist_lt Pc1.
apply/cvgrPdist_lt=>c cgt0; case: (@eqP _ `|v| 0)=>[/normr0_eq0->|/eqP].
  by near=>t; rewrite /psum big1// =>[? _|]; rewrite ?linear0// addr0 normr0.
rewrite normr_eq0 -normr_gt0=>Pv; near=>t.
have: (`|sum f - psum f t| < c / `|v|) by near: t; apply/Pc1/divr_gt0.
rewrite ltr_pdivlMr//; apply/le_lt_trans/(le_trans _ (itnormP _ _));
by rewrite !soE.
Unshelve. all: end_near.
Qed.

Lemma sum_summable_soE_is_cvg {U : chsType} {I : choiceType} (f : I -> 'SO(U)) (v : 'End(U)) :
  cvg (psum f @ totally)%classic -> cvg (psum (fun i : I => f i v) @ totally)%classic.
Proof.
move=>/(sum_summable_soE_cvg (v := v)) H1.
by apply/cvg_ex; exists (sum f v).
Qed.

Lemma sum_summable_soE {U : chsType} {I : choiceType} (f : I -> 'SO(U)) (v : 'End(U)) :
  cvg (psum f @ totally)%classic -> sum f v = sum (fun i => f i v).
Proof.
move=>/(sum_summable_soE_cvg (v := v)) /cvg_lim P1.
by symmetry; apply: P1.
Qed.

Lemma sum_summable_lfunE_cvg {U : chsType} {I : choiceType} (f : I -> 'End(U)) (v : U) :
  cvg (psum f @ totally)%classic -> 
    (psum (fun i : I => f i v) @ totally --> sum f v)%classic.
Proof.
move=>/cvgrPdist_lt Pc1.
apply/cvgrPdist_lt=>c cgt0; case: (@eqP _ `|v| 0)=>[/normr0_eq0->|/eqP].
  by near=>t; rewrite /psum big1// =>[? _|]; rewrite ?linear0// addr0 normr0.
rewrite normr_eq0 -normr_gt0=>Pv; near=>t.
have: (`|sum f - psum f t| < c / `|v|) by near: t; apply/Pc1/divr_gt0.
rewrite ltr_pdivlMr//; apply/le_lt_trans/(le_trans _ (trfnormP _ _)).
by rewrite lfunE/= lfunE/= /psum sum_lfunE.
Unshelve. all: end_near.
Qed.

Lemma sum_summable_lfunE_is_cvg {U : chsType} {I : choiceType} (f : I -> 'End(U)) (v : U) :
  cvg (psum f @ totally)%classic -> cvg (psum (fun i : I => f i v) @ totally)%classic.
Proof.
move=>/(sum_summable_lfunE_cvg (v := v)) H1.
by apply/cvg_ex; exists (sum f v).
Qed.

Lemma sum_summable_lfunE {U : chsType} {I : choiceType} (f : I -> 'End(U)) (v : U) :
  cvg (psum f @ totally)%classic -> sum f v = sum (fun i => f i v).
Proof.
move=>/(sum_summable_lfunE_cvg (v := v)) /cvg_lim P1.
by symmetry; apply: P1.
Qed.

End SumE.

Section VDistr_SuperOp.
Variable (I : choiceType) (U V : chsType) (f : {vdistr I -> 'SO(U,V)}).

Lemma sum_dso_cptn : sum f \is cptn.
Proof. apply: itnorm_ge0_le1P. apply: vdistr_sum_ge0. apply: vdistr_sum_le1. Qed.
HB.instance Definition _ := isQOperation.Build _ _ (sum f) sum_dso_cptn.

Lemma psum_dso_cptn (A : {fset I}) : psum f A \is cptn.
Proof.
apply: itnorm_ge0_le1P; last first.
apply/(le_trans _ (vdistr_sum_le1 (s := f)))/itnorm_ge0_le.
1,3: apply: sumv_ge0=>??; apply: vdistr_ge0.
apply: psum_vdistr_lev_sum.
Qed.
HB.instance Definition _ A := isQOperation.Build _ _ (psum f A) (psum_dso_cptn A).
Variable (A : {fset I}).

Lemma dso_cptn i : f i \is cptn.
Proof. by move: (psum_dso_cptn [fset i]%fset); rewrite psum1. Qed.
HB.instance Definition _ i := isQOperation.Build _ _ (f i) (dso_cptn i).

End VDistr_SuperOp.

HB.instance Definition _ (U V : chsType) (F : finType) := gen_eqMixin 'TN(F;U,V).
HB.instance Definition _ (U V : chsType) (F : finType) := gen_choiceMixin 'TN(F;U,V).

HB.instance Definition _ (U V : chsType) (F : finType) := gen_eqMixin 'QM(F;U,V).
HB.instance Definition _ (U V : chsType) (F : finType) := gen_choiceMixin 'QM(F;U,V).

(* The separate cqwhile command datatype and surface notation are omitted.
   This foundation serves ClassicalLanguage.command, which has no For node. *)
(* question: logic: what is the predicate? expression, or coq formulas? *)

(* since context is a finmap, so there's always a finite system that implement 
   the program, thus we only assume the quantum system is finite, and we can 
   use lift... *)

(******************************************************************************)
(*               Basic constructs : sunit, sdlet, sdistr, smeas               *)
(******************************************************************************)
Section Basic_Constructs.
Implicit Type (I J : choiceType).

(************************              sunit             **********************)
Definition sunit_def I (U : zmodType) (i : I) (v : U) :=
  fun j => if j == i then v else 0%R.

Lemma sunit_summable_subproof I (R : numFieldType) (U : normedZmodType R) (i : I) (v : U) :
  summable (sunit_def i v).
Proof.
exists `|v|; near=>J.
rewrite -[J](fsetID [fset i]) psumU ?fdisjointID// -[ `|v|]addr0 lerD//.
have <-: psum (fun x : I => `|sunit_def i v x|) [fset i]%fset = `|v|.
by rewrite psum1/sunit_def eqxx.
apply: psum_ler=>[? _|]; [exact: normr_ge0 | exact: fsubsetIr].
rewrite /psum big1// /sunit_def /normf =>[[]]/= j; 
by rewrite !inE=>/andP[]/negPf->; rewrite normr0.
Unshelve. end_near.
Qed.

HB.instance Definition _ I (R : numFieldType) (U : normedZmodType R) (i : I) (v : U) :=
  isSummable.Build _ _ _ (sunit_def i v) (sunit_summable_subproof i v).

Lemma sunit_sum I (U : completeNormedModType C) (i : I) (v : U) :
  sum (sunit_def i v) = v.
Proof.
move: (summable_cvg (f := (sunit_def i v)))=>/=.
apply: (closed_cvg (fun x : U => x = v) (@closed_eq _ _ v)).
exists [fset i] =>//= x/=/fsetIidPr Px.
rewrite -[x](fsetID [fset i]) psumU ?fdisjointID// Px.
rewrite psum1 /sunit_def eqxx /psum big1 ?addr0 ?qo_isqoP//= =>[[j/=]].
by rewrite !inE=>/andP[]/negPf->.
Qed.

Lemma sunit_vdistr_ge0 I (U V : chsType) (i : I) (v : 'QO(U,V)) :
  forall j : I, (0 : 'SO) ⊑ sunit_def i (v : 'SO) j.
Proof. by intros=>/=; rewrite /sunit_def; case: eqP=>// _; apply: qoge0. Qed.

Lemma sunit_vdistr_sum_le1 I (U V : chsType) (i : I) (v : 'QO(U,V)) :
  `| sum (sunit_def i (v : 'SO)) | <= 1.
Proof. rewrite sunit_sum; apply/itnorm_qo. Qed.

HB.instance Definition _ I U V i v := Summable_isVDistr.Build _ _ _ (sunit_def _ _)
  (@sunit_vdistr_ge0 I U V i v) (sunit_vdistr_sum_le1 i v).

Definition sunit_vdistr I (U V : chsType) (i : I) (v : 'QO(U,V)) 
  : {vdistr I -> 'SO(U,V)} := sunit_def i (v : 'SO).

(************************              sdlet             **********************)
Definition sdlet_def I J (U : completeNormedModType C) (f : I -> J) 
  (g : {summable I -> U}) : J -> U :=
    fun j => sum (fun i => sunit_def (f i) (g i) j).

Lemma sdlet_summable_subproof I J U f g : summable (@sdlet_def I J U f g).
Proof.
exists `|g|; near=>O.
rewrite/sum/psum (eq_bigr (fun i => lim ((fun A : {fset I} => 
  `|\sum_(i0 : A) sunit_def (f (val i0)) (g (val i0)) (val i)|) @ totally)%classic)); last first.
rewrite -(lim_sum_fset (F := totally) (J:=O) (f := (fun (i : J) (A : {fset I}) => 
`|\sum_(i0 : A) sunit_def (f (val i0)) (g (val i0)) i| ))); last first.
apply: etlim_le_near; last first.
  near=>Si. rewrite fct_sumE.
  apply: (le_trans (y := \sum_(j : O)\sum_(i : Si) `|sunit_def (f (val i)) (g (val i)) (val j)|)).
  apply: ler_sum=>/= j _; apply: (le_trans (ler_norm_sum _ _ _))=>//.
  rewrite exchange_big/=; apply: (le_trans (y := psum (fun x : I => `|g x|) Si)).
  apply: ler_sum=>/= i _.
  case E: (f (fsval i) \in O); last first.
  rewrite big1// =>[[]]j Pj _/=; rewrite/sunit_def; case: eqP=>eqj; last by rewrite normr0.
  by move: eqj Pj E=>->->.
  rewrite (bigD1 [` E])//= big1=>[[]j Pj/=|].
  by rewrite -(inj_eq (val_inj))/=/sunit_def=>/negPf->; rewrite normr0.
  by rewrite addr0 /sunit_def eqxx.
  apply: psum_norm_ler_norm.
apply: (is_cvg_sum (f := (fun (i : O) (A : {fset I}) => 
  `|\sum_(i0 : A) sunit_def (f (val i0)) (g (val i0)) (val i)| )))=>+ _.
1,2: move=>o; apply: is_cvg_norm.
3: move=>o _; symmetry; apply: lim_norm.
all: suff: cvg (psum (fun i0 : I => sunit_def (f i0) (g i0) (val o)) @ totally)%classic by [].
all: apply: norm_bounded_cvg; exists `|g|; near=>Si;
  apply: (le_trans (y := psum (fun x : I => `|g x|) Si));
  last by apply: psum_norm_ler_norm.
all: by apply: ler_sum=>/=i _; rewrite/sunit_def /normf; case: eqP=>[//|]; rewrite normr0.
Unshelve. all: end_near.
Qed.

HB.instance Definition _ I J (U : completeNormedModType C) (f : I -> J) 
  (g : {summable I -> U}) := isSummable.Build _ _ _ (sdlet_def f g)
  (sdlet_summable_subproof f g).

Lemma sdlet_vdistr_ge0 I J (U V : chsType) (f : I -> J) 
  (g : {vdistr I -> 'SO(U,V)}) : forall j, (0 : 'SO) ⊑ sdlet_def f g j.
Proof.
move=>j; apply: lim_gev_near; last first.
  near=>S; rewrite/psum sumv_ge0//==>K _; rewrite/sunit_def; case: eqP=>// _; apply: vdistr_ge0.
apply: norm_bounded_cvg; exists `|g : {summable _ -> _}|; near=>Si;
apply: (le_trans (y := psum (fun x : I => `|g x|) Si)); last by apply: psum_norm_ler_norm.
by apply: ler_sum=>/=i _; rewrite/sunit_def /normf; case: eqP=>[//|]; rewrite normr0.
Unshelve. all: end_near.
Qed.

Lemma sunit_psum I (R : numFieldType) (U : normedZmodType R) (i : I) (v : U) (J : {fset I}):
  psum (sunit_def i v) J = if (i \in J) then v else 0.
Proof.
case E: (i \in J).
rewrite -{1}[J](fsetID [fset i]) psumU ?fdisjointID//.
have ->: J `&` [fset i] = [fset i] by apply/fsetIidPr/fsubsetP=>x; rewrite inE=>/eqP->.
rewrite psum1 {1}/sunit_def eqxx.
all: rewrite /psum big1 /sunit_def ?addr0// =>[[j/=+ _]]; rewrite ?inE.
by move=>/andP[]/negPf->.
by move=>P; case: eqP=>// E1; move: E1 E P=>->->.
Qed.

Lemma sunit_def_mapE I (R : numFieldType) (U V : normedZmodType R) (f : U -> V) (i : I) (v : U) :
  f 0 = 0 -> (fun j => f (sunit_def i v j)) = sunit_def i (f v).
Proof. by move=>f0; apply/funext=>j; rewrite/sunit_def; case: eqP. Qed.

Lemma sdlet_sum I J (U : completeNormedModType C) (f : I -> J) 
  (g : {summable I -> U}) : sum (sdlet_def f g) = sum g.
Proof.
rewrite -pseries2_exchange_lim; last by f_equal; apply/funext=>i; rewrite sunit_sum.
exists `| g | =>Si Sj; apply: (le_trans _ (psum_norm_ler_norm g Si)).
by apply: ler_sum=>/=i _; rewrite sunit_def_mapE ?normr0// /normf sunit_psum; case: (_ \in Sj).
Qed.

Lemma sdlet_vdistr_sum_le1 I J (U V : chsType) (f : I -> J) 
  (g : {vdistr I -> 'SO(U,V)}) : `| sum (sdlet_def f g) | <= 1.
Proof. by rewrite sdlet_sum; apply: vdistr_sum_le1. Qed.

HB.instance Definition _ I J U V f g := Summable_isVDistr.Build _ _ _ (sdlet_def _ _)
  (@sdlet_vdistr_ge0 I J U V f g) (sdlet_vdistr_sum_le1 f g).

Definition sdlet_vdistr I J (U V : chsType) (f : I -> J) 
  (g : {vdistr I -> 'SO(U,V)}) : {vdistr J -> 'SO(U,V)} := sdlet_def f g.

(************************             sdistr             **********************)
(*                       project random sampling to vdistr                    *)
Definition sdistr_def I (U : chsType) (mu : Distr I) :=
  (fun i : I => mu i *: \:1 : 'SO(U)).

Lemma sdistr_summable_subproof I U mu : summable (@sdistr_def I U mu).
Proof.
exists `|\:1 : 'SO(U)|; near=>J; rewrite/psum.
under eq_bigr do rewrite /normf normrZ.
rewrite -mulr_suml -[X in _ <= X]mul1r ler_wpM2r// (eq_bigr (fun i : J=>mu (val i))).
by move=>??; rewrite ger0_norm// ge0_mu.
apply: (le_trans _ (sum_le1_mu mu)). apply: le_psum_mu.
Unshelve. end_near.
Qed.

HB.instance Definition _ I (U : chsType) (mu : Distr I) :=
  isSummable.Build _ _ _ (sdistr_def U mu) (sdistr_summable_subproof U mu).

Lemma sdistr_vdistr_ge0 I (U : chsType) (mu : Distr I)
  : forall j, (0 : 'SO) ⊑ sdistr_def U mu j.
Proof. by move=>j; rewrite/sdistr_def scalev_ge0// ?leso01// ge0_mu. Qed.

Lemma sdistr_sum I (U : chsType) (mu : Distr I) :
  sum (sdistr_def U mu) = (sum mu) *: \:1.
Proof.
rewrite/sum -limZl. apply: summable_cvg.
suff ->: psum (sdistr_def U mu) = fun x => psum mu x *: \:1. by [].
by apply/funext=>x; rewrite /psum/sdistr_def scaler_suml.
Qed.

Lemma sdistr_vdistr_sum_le1 I (U : chsType) (mu : Distr I) 
  : `| sum (sdistr_def U mu) | <= 1.
Proof. by rewrite sdistr_sum normrZ itnorm_qc mulr1 ger0_norm ?sum_ge0_mu// sum_le1_mu. Qed.

HB.instance Definition _ I U mu := Summable_isVDistr.Build _ _ _ (sdistr_def _ _)
  (@sdistr_vdistr_ge0 I U mu) (sdistr_vdistr_sum_le1 U mu).

Definition sdistr I (U : chsType) (mu : Distr I) : 
  {vdistr I -> 'SO(U)} := sdistr_def U mu.

(* move *)
Lemma fin_dom_summable (I : finType) (K : numFieldType) (V : normedZmodType K) 
  (f : I -> V) : summable f.
Proof.
exists (\sum_(i : fsetT) `|f (val i)|); near=>J; rewrite/psum.
rewrite -!(big_seq_fsetE _ _ xpredT (fun i : I => `|f i|))/=.
rewrite -(fsetUCr J) big_fsetU/= ?fdisjointXC// lerDl sumr_ge0//.
Unshelve. end_near.
Qed.
Lemma fin_dom_sum (I : finType) (K : numFieldType) (V : normedModType K) 
  (f : I -> V) : sum f = \sum_i f i.
Proof.
apply: cvg_lim. apply: norm_hausdorff.
apply: cvg_near_cst; exists fsetT=>//= x/=.
by rewrite fsubTset=>/eqP->; rewrite/psum -big_fsetT.
Qed.

(************************             smeas              **********************)
(*                               for measurement                              *)
Definition smeas_def (U V : chsType) (I : finType) (f : I -> 'Hom(U, V)) :=
  (fun i : I => elemso f i ).

Lemma smeas_summable_subproof U V (I : finType) f : summable (@smeas_def U V I f).
Proof. exact: fin_dom_summable. Qed.

HB.instance Definition _ (U V : chsType) (I : finType) (f : I -> 'Hom(U, V)) :=
  isSummable.Build _ _ _ (smeas_def f) (smeas_summable_subproof f).

Lemma smeas_sum (U V : chsType) (I : finType) (f : I -> 'Hom(U, V)) :
  sum (smeas_def f) = \sum_i (elemso f i).
Proof. exact: fin_dom_sum. Qed.

Lemma smeas_vdistr_ge0 (U V : chsType) (I : finType) (f : I -> 'Hom(U, V))
  : forall j, (0 : 'SO) ⊑ smeas_def f j.
Proof. by move=>j; rewrite/smeas_def cp_geso0. Qed.

Lemma smeas_vdistr_sum_le1 (U V : chsType) (I : finType) (f : 'TN(I;U,V))
  : `| sum (smeas_def f) | <= 1.
Proof. by rewrite smeas_sum elemso_sum itnorm_qo. Qed.

HB.instance Definition _ (U V : chsType) (I : finType) (f : 'TN(I;U,V)) := 
  Summable_isVDistr.Build _ _ _ (smeas_def f)
  (smeas_vdistr_ge0 f) (smeas_vdistr_sum_le1 f).

Definition smeas (U V : chsType) (I : finType) (f : 'TN(I;U,V))
  : {vdistr I -> 'SO(U,V)} := smeas_def f.

End Basic_Constructs.

Section Denotational_Semantics.

Variant semType (Ii Io : choiceType) (U V : chsType) := 
  SemType of Ii -> {vdistr Io -> 'SO(U,V)}.

Definition semtype_val Ii Io U V (s : semType Ii Io U V) := 
  let: SemType g := s in g.

Coercion semtype_val : semType >-> Funclass.

Lemma semtypeP Ii Io U V (f g : semType Ii Io U V) :
  f = g <-> f =1 g.
Proof. by split=>[->//|]; move: f g=>[]f[]g/=/funext ->. Qed.

Lemma sem_bounded_subproof Ii Io U V (m : semType Ii Io U V) :
  bounded (fun i : Ii => m i : {summable Io -> 'SO(U,V)}).
Proof.
move: (normv_lbounded (@choinorm U V))=>[]/=c cgt0 Pc.
exists (1/c)=>i; rewrite {1}/Num.norm/=.
apply: etlim_le_near. apply: summable_norm_is_cvg.
near=>J; rewrite/psum/= mulrC ler_pdivlMl// mulr_sumr.
apply: (le_trans (y := \sum_(i0 : J) choinorm (m i (fsval i0)))).
  by apply ler_sum=>j _; rewrite /normf/=.
rewrite -choinorm_ge0_sum; first by move=>/=j; apply: vdistr_ge0.
apply/choinorm_qoP/itnorm_ge0_le1P.
rewrite sumv_ge0=>[/=j _|//]; apply: vdistr_ge0.
apply: (le_trans _ (vdistr_sum_le1 (s := m i))).
apply: itnorm_ge0_le; first by rewrite sumv_ge0=>[/=j _|//]; apply: vdistr_ge0.
by apply: (le_trans _ (psum_vdistr_lev_sum (m i) J)).
Unshelve. end_near.
Qed.

Definition sem_bounded Ii Io U V (m : semType Ii Io U V) := 
  Bounded.build (sem_bounded_subproof m).

Coercion sem_bounded : semType >-> Bounded.type.
Canonical sem_bounded.

Definition sunit (I J : choiceType) (U V : chsType) (f : I -> 'QO(U,V)) 
  (g : I -> J) : semType I J U V
    := SemType (fun i : I => sunit_vdistr (g i) (f i)).

Definition sdlet (I T J : choiceType) (U V : chsType) (f : I -> T -> J)
  (g : I -> {vdistr T -> 'SO(U,V)}) : semType I J U V
    := SemType (fun i : I => sdlet_vdistr (f i) (g i)).

(*   composition  *)
Definition slet_def (Ii Im Io : choiceType) (U V W: chsType) 
  (mu1 : semType Ii Im U V) (mu2 : semType Im Io V W) (i : Ii) :=
    fun j : Io => sum (fun m : Im => (mu2 m j) :o (mu1 i m)).

Lemma slet_norm_ubound (Ii Im Io : choiceType) (U V W: chsType) :
  exists M0 : C, 0 < M0 /\ forall (mu1 : semType Ii Im U V) 
    (mu2 : semType Im Io V W) (i : Ii) (So : {fset Io}) (Sm : {fset Im}), 
      psum (fun j : Io => psum (fun m : Im => `|mu2 m j :o mu1 i m|) Sm) So <= M0.
Proof.
move: (normv_lbounded (@choinorm U V))=>[]/=c1 c1gt0 Pc1.
move: (normv_lbounded (@choinorm V W))=>[]/=c2 c2gt0 Pc2.
exists (1/c1/c2); split=>[|mu1 mu2 i So Sm]; first by do ! apply/divr_gt0=>//; apply: ltr01.
rewrite !ler_pdivlMr// !mulr_suml /psum.
apply: (le_trans (y := \sum_(o : So)\sum_(m : Sm) choinorm (mu2 (val m) (val o)) * choinorm (mu1 i (val m)))).
apply/ler_sum=>o _; rewrite -!ler_pdivlMr// !mulr_suml; apply/ler_sum=>m _.
apply/(le_trans (itnormM _ _)); rewrite ler_pdivlMr// mulrC mulrA ler_pdivlMr// -[_ * c1]mulrA [_ * c1]mulrC.
by apply: ler_pM=>//; apply/mulr_ge0=>//; apply/ltW.
rewrite exchange_big/=. under eq_bigr do rewrite -mulr_suml -choinorm_cp_sum/= psumE.
apply/(le_trans (y := choinorm (psum (mu1 i) Sm))); last by apply: choinorm_qo.
rewrite choinorm_cp_sum/=; apply/ler_sum=>m _. apply/ler_piMl.
apply: normv_ge0. apply: choinorm_qo.
Qed.

Lemma slet_norm_uboundW (Ii Im Io : choiceType) (U V W: chsType) 
  (mu1 : semType Ii Im U V) (mu2 : semType Im Io V W) (i : Ii) :
    exists M0 : C, forall (So : {fset Io}) (Sm : {fset Im}), 
      psum (fun j : Io => psum (fun m : Im => `|mu2 m j :o mu1 i m|) Sm) So <= M0.
Proof. by move: (slet_norm_ubound Ii Im Io U V W)=>[Mc [_ Pc]]; exists Mc. Qed.

Lemma slet_summable_subproof Ii Im Io U V W mu1 mu2 i :
  summable (@slet_def Ii Im Io U V W mu1 mu2 i).
Proof.
by rewrite/slet_def; 
move: (pseries_ubounded_cvg (slet_norm_uboundW mu1 mu2 i))=>[] _ [] _ [] + _.
Qed.

HB.instance Definition _ Ii Im Io U V W mu1 mu2 i :=
  isSummable.Build _ _ _ _ (@slet_summable_subproof Ii Im Io U V W mu1 mu2 i).

Lemma slet_vdistr_ge0 Ii Im Io U V W mu1 mu2 i
  : forall j, (0 : 'SO) ⊑ @slet_def Ii Im Io U V W mu1 mu2 i j.
Proof.
move=>j; rewrite /slet_def; apply: lim_gev_near.
by move: (pseries_ubounded_cvg (slet_norm_uboundW mu1 mu2 i))=>[] _ []/(_ j) + _.
near=>Mm; apply: sumv_ge0=>m _; apply: cp_geso0.
Unshelve. end_near.
Qed.

Lemma slet_vdistr_sum_le1 Ii Im Io U V W mu1 mu2 i : 
  `| sum (@slet_def Ii Im Io U V W mu1 mu2 i) | <= 1.
Proof.
apply: itnorm_qoP.
suff: (\forall K \near totally, psum (slet_def mu1 mu2 i) K \is cptn).
move=> /(closed_cvg (fun x => x \is cptn)) P.
by move: (summable_cvg (f := slet_def mu1 mu2 i))=>/=; apply/P/closed_isqo.
near=>K.
rewrite /psum/slet_def -lim_sum_apply; last first.
suff: cvg (\sum_(i0 : K) psum (fun m : Im => mu2 m (val i0) :o mu1 i m) J @[J --> totally])%classic.
suff: (\forall J \near totally, \sum_(i0 : K) psum (fun m : Im => mu2 m (val i0) :o mu1 i m) J \is cptn).
move=> /(closed_cvg (fun x => x \is cptn)) P.
by apply/P/closed_isqo.
near=>J. apply: itnorm_ge0_le1P; last first.
apply: itnorm_ler_psd; last first.
move=>x Px. rewrite !psd_trfnorm//.
rewrite sum_soE psdlfE sumv_ge0// =>j _; rewrite sum_soE sumv_ge0// =>k _.
by rewrite -psdlfE; apply: cp_psdP.
apply: (le_trans (y := \Tr ((psum (mu1 i) J) x))); last by rewrite mul1r; apply: qo_trlfE.
rewrite/psum exchange_big/= !sum_soE !linear_sum/= ler_sum// =>j _.
by rewrite -linear_sumlz/= soE psumE; apply: qo_trlfE; apply: cp_psdP.
rewrite -geso0_cpE.
1,2: apply: sumv_ge0=>??; apply: sumv_ge0=>??; apply: cp_geso0.
apply: is_cvg_sum_apply.
1,2: by move=>j _; move: (pseries_ubounded_cvg (slet_norm_uboundW mu1 mu2 i))=>[] _ [] /(_ (val j)) + _.
Unshelve. all: end_near.
Qed.

HB.instance Definition _ Ii Im Io U V W mu1 mu2 i :=
  Summable_isVDistr.Build _ _ _ (slet_def _ _ _) 
  (@slet_vdistr_ge0 Ii Im Io U V W mu1 mu2 i) (slet_vdistr_sum_le1 mu1 mu2 i).

Definition slet_vdistr (Ii Im Io : choiceType) (U V W: chsType) 
  (mu1 : semType Ii Im U V) (mu2 : semType Im Io V W) (i : Ii)
  : {vdistr Io -> 'SO(U,W)} := slet_def mu1 mu2 i.

Definition slet (Ii Im Io : choiceType) (U V W: chsType) 
  (mu1 : semType Ii Im U V) (mu2 : semType Im Io V W) : semType Ii Io U W
  := SemType (slet_vdistr mu1 mu2).

Lemma sletA (Ii Im1 Im2 Io : choiceType) (U V W X: chsType) 
  (mu1 : semType Ii Im1 U V) (mu2 : semType Im1 Im2 V W) 
  (mu3 : semType Im2 Io W X) :
  slet (slet mu1 mu2) mu3 = slet mu1 (slet mu2 mu3).
Proof.
apply/semtypeP=>mi/=. apply/vdistrP=>mj/=.
rewrite /slet_def/=/slet_def.
have ->: (fun m : Im2 => mu3 m mj :o sum (fun m0 : Im1 => mu2 m0 m :o mu1 mi m0))
  = (fun m : Im2 => sum (fun m0 : Im1 => (mu3 m mj :o mu2 m0 m) :o mu1 mi m0)).
  apply/funext=>j; symmetry; rewrite/sum.
  have P: (fun x => psum (fun m0 : Im1 => (mu3 j mj :o mu2 m0 j) :o mu1 mi m0) x)
    =1 ((fun x => mu3 j mj :o x) \o (fun x => psum (fun m0 : Im1 => mu2 m0 j :o mu1 mi m0) x))%FUN.
    by move=>x/=; rewrite/psum linear_sumr; apply eq_bigr=>??/=; rewrite comp_soA.  
  rewrite (eq_lim _ P); apply: linearr_lim.
  by move: (pseries_ubounded_cvg (slet_norm_uboundW mu1 mu2 mi))=>[] _ [] /(_ j) + _.
rewrite pseries2_exchange_lim.
  move: (normv_lbounded (@choinorm U V))=>[]/=c1 c1gt0 Pc1.
  move: (slet_norm_ubound Im1 Im2 Io V W X)=>[c2 [c2gt0 /(_ mu2 mu3) Pc2]].
  exists (c2 / c1)=>So Sm.
  rewrite/psum exchange_big/=.
  apply: (le_trans (y := \sum_(j : Sm) c2 * `|mu1 mi (val j)|)).
  apply/ler_sum=>j _.
  apply: (le_trans (y := \sum_(i : So) `|(mu3 (val i) mj :o mu2 (val j) (val i))| * `|mu1 mi (val j)|)).
  apply/ler_sum=>??; apply/itnormM.
  by rewrite -mulr_suml ler_wpM2r//; move: (Pc2 (val j) [fset mj]%fset So); rewrite psum1.
  rewrite -mulr_sumr ler_wpM2l//; first by apply/ltW.
  rewrite -div1r ler_pdivlMr//.
  apply/(le_trans (y := choinorm (psum (mu1 mi) Sm))); last by apply: choinorm_qo.
  by rewrite mulr_suml /psum choinorm_cp_sum/= ler_sum// =>??; rewrite mulrC Pc1.
f_equal; apply/funext=>i; rewrite/sum.
have P: (fun x => psum (fun x : Im2 => (mu3 x mj :o mu2 i x) :o mu1 mi i) x)
  =1 ((fun x => x :o mu1 mi i) \o (fun x => psum (fun m : Im2 => mu3 m mj :o mu2 i m) x))%FUN
  by move=>x/=; rewrite/psum linear_sumlz.
rewrite (eq_lim _ P); apply: linearl_lim.
by move: (pseries_ubounded_cvg (slet_norm_uboundW mu2 mu3 i))=>[] _ [] /(_ mj) + _.
Qed.

(* cpo : deal with while loop *)
(* Notation cmem := qreg_cmem__canonical__choice_Choice. *)

Definition abort_sem {I : choiceType} {U : chsType} : semType I I U U := 
  sunit (fun => abortso _ _) id.
Lemma abort_semE {I : choiceType} {U : chsType} (i j : I) :
  abort_sem i j = 0 :> 'SO(U).
Proof. by rewrite/= /sunit_def; case: eqP. Qed.
Definition skip_sem {I : choiceType} {U : chsType} : semType I I U U := 
  sunit (fun => \:1) id.
Lemma skip_semE {I : choiceType} {U : chsType} (i j : I) :
  skip_sem i j = if (j == i) then \:1 else 0 :> 'SO(U).
Proof. by []. Qed.
(* Concrete kernels use the relation-local fixed finite classical context. Generic
   semType and composition mathematics above remain independent of a context. *)

Definition if_sem {U : chsType} (be : bexpr) 
  (s1 s2 : semType cmem cmem U U) : semType cmem cmem U U := 
  SemType (fun m : cmem => if (esem be m) then s1 m else s2 m).
Lemma if_semE {U : chsType} (be : bexpr) (s1 s2 : semType cmem cmem U U) (m : cmem) :
  (if_sem be s1 s2 m) = if (esem be m) then s1 m else s2 m.
Proof. by []. Qed.

Lemma slet1l (I : choiceType) (U : chsType) (c : semType I I U U) :
  slet skip_sem c = c.
Proof.
apply/semtypeP=>i; apply/vdistrP=>j/=.
rewrite/slet_def (fin_supp_sum (S := [fset i]%fset)).
by move=>k; rewrite inE skip_semE=>/negPf->; rewrite comp_so0r.
by rewrite psum1 skip_semE eqxx comp_so1r.
Qed.

Lemma slet1r (I : choiceType) (U : chsType) (c : semType I I U U) :
  slet c skip_sem = c.
Proof.
apply/semtypeP=>i; apply/vdistrP=>j/=.
rewrite/slet_def (fin_supp_sum (S := [fset j]%fset)).
by move=>k; rewrite inE skip_semE eq_sym=>/negPf->; rewrite comp_so0l.
by rewrite psum1 skip_semE eqxx comp_so1l.
Qed.

Lemma eq_sum (I : choiceType) (K : numFieldType) (R : normedModType K) (f g : I -> R) :
  f =1 g -> sum f = sum g.
Proof. by move=>/funext->. Qed.

Lemma slet_sum (Ii Im Io : choiceType) (U V W : chsType)
  (J : Type) (r : seq J) (P : pred J)
  (mu1 : J -> semType Ii Im U V) (mu2 : J -> semType Im Io V W) 
  (i : Ii) (o : Io) :
  \sum_(j <- r | P j) slet (mu1 j) (mu2 j) i o 
  = sum (fun m : Im => \sum_(j <- r | P j) (mu2 j m o :o mu1 j i m)).
Proof.
rewrite/=/slet_def/sum -lim_sum_apply=>[j _|].
by move: (pseries_ubounded_cvg (slet_norm_uboundW (mu1 j) (mu2 j) i))=>[] _ []/(_ o) + _.
by apply: eq_lim=>S; rewrite/psum exchange_big.
Qed.

Lemma slet_fold (Ii Im Io : choiceType) (U V W : chsType) (mu1 : semType Ii Im U V) 
  (mu2 : semType Im Io V W) (i : Ii) (o : Io) :
    slet_def mu1 mu2 i o = slet mu1 mu2 i o.
Proof. by []. Qed.

Definition sem_lim (I J : choiceType) (U V : chsType) (f : nat -> semType I J U V) := 
  SemType (fun i : I => vdlim (FF := eventually_filter) (fun t : nat => f t i)).

Lemma comp_so_ge0 (U V W : chsType) (f : 'SO(U,V)) (g : 'SO(W,U)) :
  (0 : 'SO) ⊑ f -> (0 : 'SO) ⊑ g -> (0 : 'SO) ⊑ f :o g.
Proof.
move=>/geso0_cpP Pf/geso0_cpP Pg; apply/geso0_cpP.
by move: (comp_so_cp (CPMap_Build Pf) (CPMap_Build Pg)).
Qed.

Lemma leso_comp2l (U V W : chsType) (f g : 'SO(U,V)) (h : 'SO(W,U)) :
  (0 : 'SO) ⊑ h -> f ⊑ g -> f :o h ⊑ g :o h.
Proof. by move=>Ph; rewrite -subv_ge0=>Pg; rewrite -subv_ge0 -linearBl/= comp_so_ge0. Qed.

Lemma leso_comp2r (U V W : chsType) (h : 'SO(U,V)) (f g : 'SO(W,U)) :
  (0 : 'SO) ⊑ h -> f ⊑ g -> h :o f ⊑ h :o g.
Proof. by move=>Ph; rewrite -subv_ge0=>Pg; rewrite -subv_ge0 -linearBr/= comp_so_ge0. Qed.

Lemma leso_comp (U V W : chsType) (f g : 'SO(U,V)) (x y : 'SO(W,U)) :
  (0 : 'SO) ⊑ f -> (0 : 'SO) ⊑ x -> 
    f ⊑ g -> x ⊑ y -> f :o x ⊑ g :o y.
Proof.
move=>P1 P2 P3 P4; apply/(le_trans (y := f :o y)).
by apply: leso_comp2r. apply: leso_comp2l=>[|//]. by apply/(le_trans (y := x)).
Qed.

Lemma slet_in_out_summable (Ii Im Io : choiceType) (U V W : chsType) 
  (f : semType Ii Im U V) (g : semType Im Io V W) i o :
    summable (fun m : Im => g m o :o f i m).
Proof.
move: (slet_norm_uboundW f g i)=>[c /(_ [fset o]) Pc].
exists c. by near=>J; move: (Pc J); rewrite psum1.
Unshelve. end_near.
Qed.

Lemma slet_lim (Ii Im Io : choiceType) (U V W : chsType) 
  (f : nat -> semType Ii Im U V) (g : nat -> semType Im Io V W) :
  (forall i, nondecreasing_seq (fun t => f t i)) ->
  (forall i, nondecreasing_seq (fun t => g t i)) ->
  sem_lim (fun n => slet (f n) (g n)) = slet (sem_lim f) (sem_lim g).
Proof.
pose lf i := vdlim (FF := eventually_filter) (fun t : nat => f t i).
pose lg i := vdlim (FF := eventually_filter) (fun t : nat => g t i).
move=>Pf Pg; apply/semtypeP=>i; apply/vdistrP=>o/=.
pose h (t : nat) := (fun m : Im => g t m o :o f t i m).
rewrite vdlimEE.
  move: (vdistr_norm_ubound (I := Io) (@choinorm_ge0_add U W))=>[c [cgt0 Pc]].
  apply/(snondecreasing_norm_is_cvgn (@choinorm_ge0_add _ _) (b := c))=>[m n Pmn|t//].
  apply/levdP=>j; apply: lev_lim.
  apply: (summable_cvg (f := Summable.build (slet_in_out_summable (f m) (g m) i j))).
  apply: (summable_cvg (f := Summable.build (slet_in_out_summable (f n) (g n) i j))).
  move=>S; apply/lev_sum=>??; apply: leso_comp.
  1,2: apply: vdistr_ge0. by apply/levdP1/Pg. by apply/levdP1/Pf.
have Shc : cvg (Summable.build (slet_in_out_summable (f t) (g t) i o) @[t --> \oo])%classic.
  move: (slet_norm_ubound Ii Im Io U V W)=>[c [cgt0 Pc1]].
  apply/(snondecreasing_norm_is_cvgn (@choinorm_ge0_add _ _) (b := c)).
  move=>m n Pmn. apply/lesP=>im/=.
  apply: leso_comp. 1,2: apply: vdistr_ge0. by apply/levdP1/Pg. by apply/levdP1/Pf.
  move=>t; rewrite/normr/=.
  apply: etlim_le. apply: summable_norm_is_cvg.
  move=>S. move: (Pc1 (f t) (g t) i [fset o] S).
  by rewrite psum1.
rewrite (summable_sum_lim (f := fun t : nat => Summable.build (slet_in_out_summable (f t) (g t) i o)))=>[//|].
rewrite /slet_def; f_equal; apply/funext=>m.
rewrite -summableE_lim=>[//|].
rewrite !vdlimEE. 1,2: by apply/(vdnondecreasing_is_cvgn (@choinorm_ge0_add _ _)).
rewrite so_comp_lim=>[||//]; apply: summableE_is_cvg;
by apply/(vdnondecreasing_is_cvgn (@choinorm_ge0_add _ _)).
Qed.

Lemma sem_lim_cst (Ii Io : choiceType) (U V : chsType) (f : semType Ii Io U V) :
  sem_lim (fun => f) = f.
Proof.
apply/semtypeP=>i; apply/vdistrP=>j/=; rewrite vdlimEE.
apply: is_cvg_cst. by rewrite lim_cst.
Qed.

Lemma slet_liml (Ii Im Io : choiceType) (U V W : chsType) 
  (f : nat -> semType Ii Im U V) (g : semType Im Io V W) :
  (forall i, nondecreasing_seq (fun t => f t i)) ->
  sem_lim (fun n => slet (f n) g) = slet (sem_lim f) g.
Proof. by move=>Pf; rewrite -{2}[g]sem_lim_cst -slet_lim// =>?. Qed.

Lemma slet_limr (Ii Im Io : choiceType) (U V W : chsType) 
  (g : nat -> semType Im Io V W) (f : semType Ii Im U V) :
  (forall i, nondecreasing_seq (fun t => g t i)) ->
  sem_lim (fun n => slet f (g n)) = slet f (sem_lim g).
Proof. by move=>Pf; rewrite -{2}[f]sem_lim_cst -slet_lim// =>?. Qed.

Fixpoint while_sem_iter (U : chsType) (be : bexpr) 
  (c : semType cmem cmem U U) (n : nat) : semType cmem cmem U U := 
  match n with
  | 0 => sunit (fun => abortso _ _) id
  | S n => if_sem be (slet c (while_sem_iter be c n)) skip_sem
  end.

Definition while_sem (U : chsType) (be : bexpr) (c : semType cmem cmem U U) :=
  sem_lim (while_sem_iter be c).

Fixpoint while_sem_incr (U : chsType) (be : bexpr) 
  (c : semType cmem cmem U U) (n : nat) : semType cmem cmem U U := 
  match n with
  | 0 => skip_sem
  | S n => slet (if_sem be c abort_sem) (while_sem_incr be c n)
  end.

Lemma while_sem_incrED (U : chsType) (be : bexpr) (c : semType cmem cmem U U) n :
  (while_sem_incr be c n.+1) = slet (if_sem be c abort_sem) (while_sem_incr be c n).
Proof. by []. Qed.

Lemma whileso_sem_incrE (U : chsType) (be : bexpr) (c : semType cmem cmem U U) n :
  (while_sem_incr be c n.+1) = slet (while_sem_incr be c n) (if_sem be c abort_sem).
Proof.
elim: n=>[|n IH]; first by rewrite/= slet1r slet1l.
by rewrite while_sem_incrED {1}IH while_sem_incrED !sletA.
Qed.

Lemma while_sem_iter_incrEx (U : chsType) (be : bexpr) (c : semType cmem cmem U U) n x y :
  (while_sem_iter be c n x y) = 
  \sum_(i < n) slet (while_sem_incr be c i) (if_sem be abort_sem skip_sem) x y.
Proof.
elim: n x=>[x|n IH x]; first by rewrite big_ord0 /= /sunit_def /sum; case: eqP.
rewrite big_ord_recl slet1l/=; case E: (esem be x); last first.
  rewrite big1 ?addr0// =>i _; rewrite slet_fold sletA/=/slet_def.
  under eq_sum do rewrite if_semE E abort_semE comp_so0r.
  by rewrite summable_sum_cst0.
rewrite abort_semE add0r.
under eq_bigr do rewrite slet_fold sletA.
rewrite slet_sum.
under eq_sum do rewrite -linear_sumlz if_semE E.
rewrite/= /slet_def; f_equal; apply/funext=>m. f_equal.
by rewrite IH; apply eq_bigr=>i _; rewrite -/(slet_def _ _ _ _).
Qed.

Lemma while_sem_iter_homo (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i : 
  nondecreasing_seq (fun n => while_sem_iter be c n i).
Proof.
move=>m n Pmn; apply/lesP=>j/=.
rewrite !while_sem_iter_incrEx.
rewrite (big_ord_widen _ (fun k => slet (while_sem_incr be c k) (if_sem be abort_sem skip_sem) i j) Pmn).
rewrite [X in _ ⊑ X](bigID (fun i : 'I_n => (i < m)%N))/= levDl.
by rewrite sumv_ge0// =>??; rewrite vdistr_ge0.
Qed.

Lemma while_sem_is_cvg (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i :
  cvgn (fun n => while_sem_iter be c n i : {summable _ -> _}).
Proof.
apply/(vdnondecreasing_is_cvgn (@choinorm_ge0_add _ _))/while_sem_iter_homo.
Qed.

Lemma while_sem_limE (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i :
  limn (fun n => while_sem_iter be c n i : {summable _ -> _}) = 
    while_sem be c i.
Proof. by symmetry; apply/vdlimE/while_sem_is_cvg. Qed.

Lemma while_sem_limEE (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i o :
  limn (fun n => while_sem_iter be c n i o) = while_sem be c i o.
Proof.
move: (while_sem_limE be c i)=>/summableP/(_ o)<-.
rewrite summableE_lim//; apply: while_sem_is_cvg.
Qed.

Lemma while_sem_limEEE (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i o q :
  limn (fun n => while_sem_iter be c n i o q) = while_sem be c i o q.
Proof.
move: (while_sem_limEE be c i o)=>/superopP/(_ q)<-.
rewrite so_liml//; apply: summableE_is_cvg; apply: while_sem_is_cvg.
Qed.

Lemma while_sem_limE_shiftn (U : chsType) (be : bexpr) (c : semType cmem cmem U U) k i :
  limn (fun n => while_sem_iter be c (n+k) i : {summable _ -> _}) = 
    while_sem be c i.
Proof.
move: (@while_sem_is_cvg _ be c i).
rewrite -while_sem_limE -(cvg_shiftn k)/=. by apply: cvg_lim.
Qed.

Lemma while_sem_limE_shiftS (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i :
  limn (fun n => while_sem_iter be c n.+1 i : {summable _ -> _}) = 
    while_sem be c i.
Proof.
by move: (@while_sem_is_cvg _ be c i); rewrite -while_sem_limE -cvg_shiftS; apply: cvg_lim.
Qed.

Lemma while_sem_lim_shiftn (U : chsType) (be : bexpr) (c : semType cmem cmem U U) k :
  while_sem be c = sem_lim (fun n => while_sem_iter be c (n+k)).
Proof.
apply/semtypeP=>i; rewrite/sem_lim/=; apply/vdistrP/summableP.
rewrite [LHS]vdlimE. apply: while_sem_is_cvg.
rewrite [RHS]vdlimE ?while_sem_limE_shiftn ?while_sem_limE=>[|//].
by move: (@while_sem_is_cvg _ be c i); rewrite -while_sem_limE -{1}(cvg_shiftn k).
Qed.

Lemma while_sem_lim_shiftS (U : chsType) (be : bexpr) (c : semType cmem cmem U U) :
  while_sem be c = sem_lim (fun n => while_sem_iter be c n.+1).
Proof. by rewrite (while_sem_lim_shiftn be c 1); f_equal; apply/funext=>i/=; rewrite addn1. Qed.

Lemma while_sem_ub (U : chsType) (be : bexpr) (c : semType cmem cmem U U) n i : 
  while_sem_iter be c n i ⊑ while_sem be c i.
Proof. apply/(vdnondecreasing_cvg_le (@choinorm_ge0_add _ _))/while_sem_iter_homo. Qed.

Lemma while_sem_least (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i x : 
  (forall n, while_sem_iter be c n i ⊑ x) -> while_sem be c i ⊑ x.
Proof.
move=>P. rewrite levdEsub -while_sem_limE.
apply: lim_les_nearF. apply: while_sem_is_cvg.
by apply: nearW.
Qed.

Lemma while_sem_false (U : chsType) (be : bexpr) (c : semType cmem cmem U U) i : 
  esem be i = false -> while_sem be c i = skip_sem i.
Proof.
move=>Pf. apply/vdistrP/summableP. rewrite -while_sem_limE_shiftS.
have ->: (fun n => while_sem_iter be c n.+1 i : {summable _ -> _}) = (fun => skip_sem i).
by apply/funext; elim=>[/=|n/=<-]; rewrite/= Pf.
by rewrite lim_cst.
Qed.

Lemma while_sem_fixpoint (U : chsType) (be : bexpr) (c : semType cmem cmem U U) : 
  while_sem be c = if_sem be (slet c (while_sem be c)) skip_sem.
Proof.
apply/semtypeP=>i.
case E: (esem be i); last by rewrite (while_sem_false _ E) if_semE E.
rewrite {1}while_sem_lim_shiftS if_semE E /while_sem -slet_limr/= ?E//.
apply: while_sem_iter_homo.
Qed.

Local Notation setT := finset.setT.

Local Notation sem_type := (semType cmem cmem 'H[msys]_setT 'H[msys]_setT).
(* Definition abort_sem : sem_type := sunit (fun => abortso_qoType _ _) id. *)
(* Definition skip_sem : sem_type := sunit (fun => idso_qoType _) id. *)
Definition assign_sem {t : cType} (x : cvar t) (e : expr_ (eval_ctype t)) : sem_type 
  := sunit (fun => \:1) (fun m => m.[x <- esem e m])%M.
Definition initial_sem {t : qType} (q : qreg t) (phi : sexpr (eval_qtype t)) : sem_type 
  := sunit (fun m => liftfso (initialso (tv2v q (esem phi m : ('Ht t : hermitianType))))) id.
Definition unitary_sem {t : qType} (q : qreg t) (u : uexpr (eval_qtype t)) : sem_type 
  := sunit (fun m : cmem => liftfso (formso
    (tf2f q q (esem u m)))) id.
Definition random_sem {t : cType} (x : cvar t) (mu : cmem -> Distr (eval_ctype t)) : sem_type :=
  sdlet (fun (m : cmem) (y : (eval_ctype t)) => m.[x <- y])%M
  (fun (m : cmem) => sdistr _ (mu m)).
Definition measure_sem {tc tq : qType} (x : cvar (QType tc)) (q : qreg tq) 
  (me : mexpr (eval_qtype tc) (eval_qtype tq)) : sem_type :=
  sdlet (fun (m : cmem) (y : (eval_ctype ((QType tc)))) => m.[x <- y])%M
  (fun (m : cmem) => smeas (liftf_fun (tm2m q q (esem me m)))).
Definition seqc_sem (s1 s2 : sem_type) : sem_type := slet s1 s2.
(* Definition cond_sem (be : bexpr) (s1 s2 : sem_type) : sem_type := 
  SemType (fun m : cmem => if (esem be m) then s1 m else s2 m). *)

(* Close the retained kernel construction section. *)
End Denotational_Semantics.

(* Independent norm identity needed by the copied state/semantics proofs.
   Origin: example/veri_QEC/cqwhile.v lines 1636-1650 and 1833-1835. *)
Section Summable_Norm_Identity.
Local Notation "\`| f |" := (fun x => `|f x|) (at level 2).
Lemma sumE (I : choiceType) {K : numFieldType} {R : normedModType K}
   (x : I -> R) : lim ((psum x) @ totally)%classic = sum x.
Proof. by []. Qed.

Lemma sunit_normE (I : choiceType) (R : realType) (C : extNumType R)
  (U : normedModType C) (i : I) (u : U) :
  `|sunit_def i u : {summable _ -> _}| = `|u|.
Proof.
rewrite {1}/normr/=/summable_norm /normf sumE (fin_supp_sum (S := [fset i]%fset)).
by move=>j; rewrite inE/= /sunit_def=>/negPf->; rewrite normr0.
by rewrite psum1/= /sunit_def eqxx.
Qed.

Lemma summable_norm_sumE {I : choiceType} {R : realType} {C : extNumType R}
  {V : normedModType C} (f : {summable I -> V}) : `|f| = sum \`| f |.
Proof. by rewrite/normr/=/summable_norm/sum. Qed.
End Summable_Norm_Identity.

(* Classical-quantum states: classical.pdf, Definition 3.1 and Lemma 3.3.
   Reuses the trace-norm summability foundation of CoqQ's cqwhile example. *)

Section States.
Context {I : choiceType} {H : chsType}.

Definition state := {vdistr I -> 'End(H)}.
Definition mass (d : state) : C := sum (fun i => \Tr (d i)).

Lemma support_countable (d : state) : countable (suppf d).
Proof. exact: summable_countn0. Qed.

Lemma mass_trace (d : state) : mass d = \Tr (sum d).
Proof. by rewrite /mass summable_linear_sum. Qed.

Lemma mass_norm (d : state) : mass d = `|sum d|.
Proof. by rewrite mass_trace psd_trfnorm // psdlfE vdistr_sum_ge0. Qed.

Lemma mass_l1 (d : state) : mass d = `|d : {summable I -> 'End(H)}|.
Proof.
rewrite summable_norm_sumE /mass; apply: eq_sum=>i.
by rewrite psd_trfnorm // psdlfE vdistr_ge0.
Qed.

Lemma mass_ge0 (d : state) : 0 <= mass d.
Proof. by rewrite mass_norm. Qed.

Lemma mass_le1 (d : state) : mass d <= 1.
Proof. by rewrite mass_norm; apply: vdistr_sum_le1. Qed.

Lemma component_density (d : state) i : d i \is denlf.
Proof.
apply/denlfP; split; first by rewrite psdlfE vdistr_ge0.
apply: (le_trans _ (mass_le1 d)).
by rewrite mass_trace; apply: lef_trlf; apply: vdistr_le_sum.
Qed.

(* Conversely, positivity and the paper's finite trace-sum bound suffice
   to build our summable representation. No support restriction is added. *)
Lemma trace_bounded_summable (f : I -> 'End(H)) :
  (forall i, 0%:VF ⊑ f i) ->
  (forall A, psum (fun i => \Tr (f i)) A <= 1) -> summable f.
Proof.
move=>positive bound; apply: psum_ubounded_summable; exists 1=>A.
rewrite /psum /normf; under eq_bigr do rewrite psd_trfnorm ?psdlfE ?positive //.
exact: bound.
Qed.

Lemma trace_bounded_sum (f : I -> 'End(H))
  (positive : forall i, 0%:VF ⊑ f i)
  (bound : forall A, psum (fun i => \Tr (f i)) A <= 1) :
  `|sum (Summable.build (trace_bounded_summable positive bound))| <= 1.
Proof.
apply: (le_trans (summable_sum_ler_norm _)).
apply: etlim_le; first exact: summable_norm_is_cvg.
move=>A; rewrite /psum /normf /=.
under eq_bigr do rewrite psd_trfnorm ?psdlfE ?positive //.
exact: bound.
Qed.

Definition of_trace_bound (f : I -> 'End(H))
  (positive : forall i, 0%:VF ⊑ f i)
  (bound : forall A, psum (fun i => \Tr (f i)) A <= 1) : state :=
  VDistr.build (f := Summable.build (trace_bounded_summable positive bound))
    positive (trace_bounded_sum positive bound).

Definition bottom : state := vdistr_zero.

Lemma bottomE i : bottom i = 0. Proof. by []. Qed.

Lemma bottom_least (d : state) : bottom ⊑ d.
Proof. by apply/levdP=>i; rewrite bottomE; apply: vdistr_ge0. Qed.

Lemma mass_bottom : mass bottom = 0.
Proof. by rewrite mass_trace /bottom /= summable_sum0 linear0. Qed.

Lemma point_positive (i : I) (rho : 'FD(H)) j :
  0%:VF ⊑ sunit_def i (rho : 'End(H)) j.
Proof. rewrite /sunit_def; case: eqP=>_ //; exact: denf_ge0. Qed.

Lemma point_bound (i : I) (rho : 'FD(H)) :
  `|sum (sunit_def i (rho : 'End(H)))| <= 1.
Proof. by rewrite sunit_sum psd_trfnorm ?is_psdlf //; apply: denf_trlf. Qed.

Definition point (i : I) (rho : 'FD(H)) : state :=
  VDistr.build (point_positive i rho) (point_bound i rho).

Lemma pointE (i j : I) (rho : 'FD(H)) :
  point i rho j = if j == i then rho : 'End(H) else 0.
Proof. by []. Qed.

Lemma point_mass (i : I) (rho : 'FD(H)) : mass (point i rho) = \Tr rho.
Proof. by rewrite mass_trace /point /= sunit_sum. Qed.

Definition chain_sup (f : nat -> state) : state :=
  vdlim (FF := eventually_filter) f.

Lemma chain_converges (f : nat -> state) : nondecreasing_seq f ->
  cvgn (f : nat -> {summable I -> 'End(H)}).
Proof. apply: (vdnondecreasing_is_cvgn (@trfnorm_add H)). Qed.

Lemma chain_sup_upper (f : nat -> state) : nondecreasing_seq f ->
  forall n, f n ⊑ chain_sup f.
Proof. exact: (vdnondecreasing_cvg_le (@trfnorm_add H)). Qed.

Lemma chain_sup_least (f : nat -> state) (d : state) :
  nondecreasing_seq f -> (forall n, f n ⊑ d) -> chain_sup f ⊑ d.
Proof.
move=>inc bound; rewrite levdEsub /chain_sup vdlimE.
  exact: chain_converges inc.
apply: lim_les_nearF; first exact: chain_converges.
by apply: nearW=>n; rewrite -levdEsub; apply: bound.
Qed.

Lemma chain_sup_pointwise (f : nat -> state) : nondecreasing_seq f ->
  forall i, chain_sup f i = limn (fun n => f n i).
Proof. by move=>inc i; apply: vdlimEE; apply: chain_converges. Qed.

End States.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section States.
Context {I : choiceType} {H : chsType}.
Local Notation state := (@state I H).

Lemma decreasing_converges (f : nat -> state) : nonincreasing_seq f ->
  cvgn (f : nat -> {summable I -> 'End(H)}).
Proof.
move=>Hd.
pose g n := - (f n : {summable I -> 'End(H)}).
have Hg : nondecreasing_seq g.
  by move=>i j ij; rewrite /g levN2 -levdEsub; exact: Hd ij.
have Hb : ubounded_by (0 : {summable I -> 'End(H)}) g.
  move=>n; apply/lesP=>i; rewrite /g !summableE /= -[0%:VF]oppr0 levN2; exact: vdistr_ge0.
have C := snondecreasing_is_cvgn (@trfnorm_add H) Hg Hb.
have Ef : (f : nat -> {summable I -> 'End(H)}) = (fun n => -g n).
  by apply/funext=>n; rewrite /g opprK.
by rewrite Ef; apply: is_cvgN.
Qed.

Definition chain_inf (f : nat -> state) : state := vdlim (FF := eventually_filter) f.

Lemma chain_inf_cvg (f : nat -> state) : nonincreasing_seq f ->
  (f n : {summable I -> 'End(H)}) @[n --> \oo] -->
    (chain_inf f : {summable I -> 'End(H)}).
Proof.
move=>Hd; rewrite /chain_inf vdlimE; exact: decreasing_converges.
Qed.

Lemma chain_inf_lower (f : nat -> state) : nonincreasing_seq f ->
  forall n, chain_inf f ⊑ f n.
Proof.
move=>Hd n; rewrite levdEsub /chain_inf vdlimE; first exact: decreasing_converges.
apply: lim_les_nearF; first exact: decreasing_converges.
exists n=>// k /= nk; rewrite -levdEsub; exact: Hd nk.
Qed.

Lemma chain_inf_greatest (f : nat -> state) d : nonincreasing_seq f ->
  (forall n, d ⊑ f n) -> d ⊑ chain_inf f.
Proof.
move=>Hd Hb; rewrite levdEsub /chain_inf vdlimE; first exact: decreasing_converges.
apply: lim_ges_nearF; first exact: decreasing_converges.
by apply: nearW=>n; rewrite -levdEsub; exact: Hb.
Qed.

Lemma chain_inf_pointwise (f : nat -> state) : nonincreasing_seq f ->
  forall i, chain_inf f i = limn (fun n => f n i).
Proof. by move=>Hd i; apply: vdlimEE; apply: decreasing_converges. Qed.

End States.

(* Countable mixtures of cq-states, used for probabilistic configurations.
   See PROOF_NOTES.md for the summability argument. *)
Section Mixtures.
Context {I J : choiceType} {H : chsType}.
Variable (w : Distr I) (d : I -> @state J H).

Definition term i : {summable J -> 'End(H)} :=
  w i *: (d i : {summable J -> 'End(H)}).

Lemma term_norm_bound i : `|term i| <= w i.
Proof.
rewrite /term normrZ ger0_norm ?ge0_mu //.
rewrite -mass_l1 -[X in _ <= X]mulr1.
apply: ler_wpM2l; first exact: ge0_mu.
exact: mass_le1.
Qed.

Lemma terms_summable : summable term.
Proof.
apply: psum_ubounded_summable; exists 1=>A.
apply: (le_trans (y := psum (fun i => w i) A)); last exact: psum_le1_mu.
by apply: ler_sum=>i _; apply: term_norm_bound.
Qed.

Definition terms := Summable.build terms_summable.
Definition mix_summable : {summable J -> 'End(H)} := sum terms.

Lemma mix_l1_bound : `|mix_summable| <= 1.
Proof.
apply: (le_trans (summable_sum_ler_norm terms)).
apply: etlim_le; first exact: summable_norm_is_cvg.
move=>A; apply: (le_trans (y := psum (fun i => w i) A)); last exact: psum_le1_mu.
by apply: ler_sum=>i _; apply: term_norm_bound.
Qed.

Lemma mix_positive j : 0%:VF ⊑ mix_summable j.
Proof.
rewrite /mix_summable sum_summableE; first exact: summable_cvg.
apply: lim_gev_near.
  apply: norm_bounded_cvg; apply: psum_ubounded_summable; exists 1=>A.
  apply: (le_trans (y := psum (fun i => `|term i|) A)).
    apply: ler_sum=>i _.
    by move: (psum_norm_ler_norm (term (val i)) [fset j]); rewrite psum1.
  apply: (le_trans (y := psum (fun i => w i) A)); last exact: psum_le1_mu.
  by apply: ler_sum=>i _; apply: term_norm_bound.
near=>A; apply: sumv_ge0=>i _.
by rewrite /terms /= /term scalev_ge0 ?vdistr_ge0 ?ge0_mu.
Unshelve. end_near.
Qed.

Lemma mix_sum_bound : `|sum mix_summable| <= 1.
Proof.
apply: (le_trans (summable_sum_ler_norm mix_summable)).
by rewrite -summable_norm_sumE; apply: mix_l1_bound.
Qed.

Definition mix : @state J H :=
  VDistr.build (f := mix_summable) mix_positive mix_sum_bound.

Lemma mixE j : mix j = sum (fun i => w i *: d i j).
Proof.
change (mix_summable j = sum (fun i => w i *: d i j)).
rewrite /mix_summable sum_summableE; first exact: summable_cvg.
by [].
Qed.
End Mixtures.
