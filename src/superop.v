From HB Require Import structures.
From mathcomp Require Import all_ssreflect fingroup perm all_algebra spectral
  sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.real_closed Require Import mxtens.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.analysis Require Import topology normedtype sequences exp.
Require Import mcextra mcaextra notation mxpred extnum ctopology svd mxnorm cpo
  hermitian tensor2 lfpred purification.
Import Order.TTheory GRing.Theory Num.Theory Num.Def MxLownerOrder.
Import VectorInternalTheory HermitianTopology.

(**md**************************************************************************)
(* # Superoperators and completely positive maps                              *)
(*                                                                            *)
(* Superoperator algebra on hermitianType spaces. Choi matrices, quantum      *)
(* interfaces, order and induced norms use chsType spaces.                    *)
(*                                                                            *)
(* ## Superoperator algebra                                                   *)
(*                                                                            *)
(*                  'SO(U,V) == linear maps from 'End(U) to 'End(V),          *)
(*                              represented by superop; application is E x.   *)
(*                  so_val E == the underlying linear map.                    *)
(*                 idso, \:1 == identity superoperator.                       *)
(*                   abortso == zero superoperator.                           *)
(*     oppso, addso, scaleso == negation, addition and scalar multiplication. *)
(*           comp_so, E :o F == forward composition x |-> E (F x).            *)
(*          comp_sor, E o: F == reverse composition x |-> F (E x).            *)
(*            \compl, \compr == finite composition products in these two      *)
(*                              orders.                                       *)
(*               opsumso f g == x |-> \sum_i f i \o x \o (g i)^A.             *)
(*                 krausso f == the Kraus map x |-> \sum_i f i \o x \o (f     *)
(*                              i)^A.                                         *)
(*                  formso f == x |-> f \o x \o f^A.                          *)
(*                 ifso f br == the branch sum x |-> \sum_i br i (f i \o x \o *)
(*                              (f i)^A).                                     *)
(*         tenso E F, E :⊗ F == tensor product of superoperators.             *)
(*                                                                            *)
(* ## Choi matrices and duality                                               *)
(*                                                                            *)
(*                 so2choi E == unnormalized Choi matrix, with input indices  *)
(*                              in the first tensor factor.                   *)
(*                 choi2so M == superoperator reconstructed from M; inverse   *)
(*                              to so2choi in both directions.                *)
(*  choi2opsuml, choi2opsumr == operator-sum factors reconstructed from       *)
(*                              matrix singular-value data.                   *)
(*              choi2kraus M == Kraus factors for a positive-semidefinite     *)
(*                              Choi matrix.                                  *)
(*        opsuml E, opsumr E == operator-sum factors of an arbitrary          *)
(*                              superoperator.                                *)
(*                 krausop E == Kraus operators of a completely positive map. *)
(*            dualso E, E^*o == the trace dual: \Tr (E x \o A) = \Tr (x \o    *)
(*                              E^*o A).                                      *)
(*                                                                            *)
(* ## Quantum predicates and interfaces                                       *)
(*                                                                            *)
(*           cpmap, 'CP(U,V) == completely positive maps, with                *)
(*                              positive-semidefinite Choi matrix. The HB     *)
(*                              class is CPMap.                               *)
(*                   tnmap E == ptrace2 (so2choi E) ⊑ 1%:M.                   *)
(*                   tpmap E == ptrace2 (so2choi E) = 1%:M.                   *)
(*            cptn, 'QO(U,V) == completely positive trace-nonincreasing maps. *)
(*                              The HB class is QOperation.                   *)
(*            cptp, 'QC(U,V) == completely positive trace-preserving maps.    *)
(*                              The HB class is QChannel.                     *)
(*                 'DQO(U,V) == completely positive subunital maps, whose     *)
(*                              dual satisfies cptn. The HB class is DualQO.  *)
(*                  'QU(U,V) == completely positive unital maps. The HB class *)
(*                              is QUnital.                                   *)
(*                     E ⊑ F == Choi-matrix order, equivalently complete      *)
(*                              positivity of F - E.                          *)
(*                                                                            *)
(* ## Induced and stabilized norms                                            *)
(*                                                                            *)
(*           ipqsonorm p q E == induced Schatten q-to-p norm.                 *)
(*          ipqsonormH p q E == the same supremum restricted to Hermitian     *)
(*                              input operators.                              *)
(*       stable_ipsonorm p E == induced trace-to-p norm after tensoring with  *)
(*                              an identity ancilla of the input dimension.   *)
(*     diamond_norm E, \d|E| == stable_ipsonorm 1 E, the diamond norm.        *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*             so2choi_peq1P == Choi trace-preservation criterion: the output *)
(*                              partial trace of the unnormalized Choi matrix *)
(*                              is identity iff the map preserves trace on    *)
(*                              all operators.                                *)
(* ipsonorm_exist_out, ipsonormH_exist_out                                    *)
(*                           == Watrous rank-one attainment for trace-to-p    *)
(*                              norms: outer-product or pure-projector ratio  *)
(*                              witnesses, not required to be normalized or   *)
(*                              nonzero.                                      *)
(*       ipsonormH_stable_eq == Hermitian-input version of Watrous            *)
(*                              stabilization, with ancilla dimension at      *)
(*                              least the input dimension.                    *)
(*             ipqsonorm_leH == Watrous's operator-sum norm bound: the        *)
(*                              squared induced norm is at most the product   *)
(*                              of Hermitian-restricted norms of the two      *)
(*                              associated CP maps.                           *)
(*             ipqsonorm_eqH == Watrous's CP norm theorem: for completely     *)
(*                              positive E, restricting to Hermitian inputs   *)
(*                              leaves every induced Schatten q-to-p norm     *)
(*                              unchanged.                                    *)
(*        so2choiK, choi2soK == Choi-Jamiolkowski correspondence: a bijection *)
(*                              between finite superoperators and             *)
(*                              unnormalized Choi matrices.                   *)
(*                    cpmapP == Choi theorem: a positive-semidefinite Choi    *)
(*                              matrix is equivalent to positivity after      *)
(*                              extension by every canonical ancilla.         *)
(*            tnmapP, tpmapP == tnmap bounds trace on partial density         *)
(*                              operators; tpmap preserves trace on all       *)
(*                              operators.                                    *)
(*                  krausopK == Kraus representation theorem: every finite    *)
(*                              completely positive map is reconstructed from *)
(*                              its chosen Kraus operators.                   *)
(*        stable_ipsonorm_eq == Watrous stabilization theorem: the trace-to-p *)
(*                              norm is constant once the ancilla dimension   *)
(*                              reaches the input dimension; p = 1 is         *)
(*                              diamond-norm stabilization.                   *)
(*                                                                            *)
(* Positivity is characterized by the Choi matrix. Complete positivity        *)
(* controls extensions by arbitrary finite ancillas; trace bounds distinguish *)
(* operations from channels.                                                  *)
(*                                                                            *)
(* Choi conventions: the input tensor factor comes first, opposite to         *)
(* Watrous; swapping factors preserves positivity. Choi and Kraus results     *)
(* include the zero map.                                                      *)
(*                                                                            *)
(* References: Watrous, The Theory of Quantum Information, Thms. 2.22 and     *)
(* 2.26; Notes on Super-Operator Norms Induced by Schatten Norms (2004),      *)
(* Lemma 2 and Thms. 1 and 5. Norm exponents below 1 use infinity.            *)
(******************************************************************************)

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope fset_scope.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope ring_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

Reserved Notation "E '^*o' " (at level 8).

Section SuperOperatorDef.
Variable (U V: hermitianType).

Variant superop : predArgType := 
  Superop of 'Hom('End(U),'End(V)).

Definition so_val A := let: Superop g := A in g.

HB.instance Definition _ := [isNew for so_val].

Definition fun_of_superof A x := so_val A x.

Coercion fun_of_superof : superop >-> Funclass.

End SuperOperatorDef.

Fact superop_key : unit. Proof. by []. Qed.
HB.lock 
Definition superof_of_fun (U V : hermitianType) (k : unit) (F : 'Hom('End(U),'End(V))) :=
  @Superop U V F.
Canonical superof_unlockable := Unlockable superof_of_fun.unlock.

Notation "''SO' ( S , T )" := (@superop S T) : type_scope.
Notation "''SO' ( S )" := ('SO(S,S)) : type_scope.
Notation "''SO'" := (@superop _ _) (only parsing) : type_scope.
Notation SOType F := (superof_of_fun superop_key F).

HB.instance Definition _ U V := [Equality of 'SO(U,V) by <:].
HB.instance Definition _ U V := [Choice of 'SO(U,V) by <:].

Section  SuperOperator.
Variable (U V : hermitianType).
Implicit Type (F : 'Hom('End(U), 'End(V))).
Local Notation SO := 'SO(U,V).

Lemma superopE k F : superof_of_fun k F =1 F.
Proof. by move=> i; rewrite superof_of_fun.unlock /fun_of_superof. Qed.

Lemma soK k F : so_val (superof_of_fun k F) = F.
Proof. by rewrite superof_of_fun.unlock/=. Qed.

Lemma superopP (A B : SO) : A =1 B <-> A = B.
Proof.
rewrite /fun_of_superof; split=> [/= eqAB | -> //].
by apply/val_inj/lfunP=>i; apply eqAB.
Qed.

Lemma superop_is_linear (A: SO) : linear A.
Proof. by move=>a x y; rewrite /fun_of_superof/= linearP. Qed.
HB.instance Definition _ (A : SO) := 
  GRing.isLinear.Build C 'End(U) 'End(V) _ A (@superop_is_linear A).

Lemma so_onbP G (ou : 'ONB(G;U)) (u v : SO) :
  (forall i j, u [> ou j ; ou i <] = v [> ou j ; ou i <]) <-> u = v.
Proof.
split=>[P|->//]; apply/superopP=>x.
rewrite [x](onb_lfun2id ou) pair_big/= !linear_sum/=.
by apply eq_bigr=>[[i j]] _/=; rewrite !linearZ/= P.
Qed.

Lemma eq_so k (F1 F2 : 'Hom('End(U), 'End(V))) : 
  (F1 =1 F2) -> superof_of_fun k F1 = superof_of_fun k F2.
Proof. by move=> eq_F; apply/superopP => i; rewrite !superopE eq_F. Qed.

Definition abortso : SO := SOType 0.
Definition oppso A : SO := SOType (- (so_val A)).
Definition addso A B : SO := SOType ((so_val A) + (so_val B)).
Definition scaleso (x : C) A : SO := SOType (x *: (so_val A)).
Lemma addsoA : associative addso.
Proof. by move=> A B C; apply/val_inj; rewrite /= !soK addrA. Qed.
Lemma addsoC : commutative addso.
Proof. by move=> A B; apply/val_inj; rewrite /= !soK addrC. Qed.
Lemma add0so : left_id abortso addso.
Proof. by move=> A; apply/val_inj; rewrite /= !soK add0r. Qed.
Lemma addNso : left_inverse abortso oppso addso.
Proof. by move=> A; apply/val_inj; rewrite /= !soK addNr. Qed.

HB.instance Definition _ := GRing.isZmodule.Build SO addsoA addsoC add0so addNso.

Lemma scale1so A : scaleso 1 A = A.
Proof. by apply/val_inj; rewrite /= !soK scale1r. Qed.
Lemma scalesoDl A (x y : C) : scaleso (x + y) A = scaleso x A + scaleso y A.
Proof. by apply/val_inj; rewrite /= !soK scalerDl. Qed.
Lemma scalesoDr (x : C) A B : scaleso x (A + B) = scaleso x A + scaleso x B.
Proof. by apply/val_inj; rewrite /= !soK scalerDr. Qed.
Lemma scalesoA (x y : C) A : scaleso x (scaleso y A) = scaleso (x * y) A.
Proof. by apply/val_inj; rewrite /= !soK scalerA. Qed.

HB.instance Definition _ := 
  GRing.Zmodule_isLmodule.Build C SO scalesoA scale1so scalesoDr scalesoDl.

(* Lemma soconstruct_is_linear : linear Superop.
Proof. by move=>x A B; apply/val_inj; rewrite /=!soK. Qed.
Canonical soconstruct_linear := Linear soconstruct_is_linear.
Lemma so_val_is_linear : linear so_val.
Proof. by move=>x A B; rewrite !soK. Qed.
Canonical so_val_linear := Linear so_val_is_linear. *)

Lemma abort_soE x : abortso x = 0. Proof. by rewrite superopE lfunE. Qed.
Lemma add_soE (f g : SO) x : (f + g) x = f x + g x. Proof. by rewrite superopE lfunE. Qed.
Lemma opp_soE (f : SO) x : (- f) x = - f x. Proof. by rewrite superopE lfunE. Qed.
Lemma sum_soE I (r : seq I) (P : pred I) (fs : I -> SO) x :
  (\sum_(i <- r | P i) fs i) x = \sum_(i <- r | P i) fs i x.
Proof. by elim/big_rec2: _ => [|i _ f _ <-]; rewrite superopE lfunE. Qed.
Lemma scale_soE k (f : SO) x : (k *: f) x = k *: f x. Proof. by rewrite superopE lfunE. Qed.

End SuperOperator.

Section SuperOperatorDim0.

Lemma so_dim0n (U V : hermitianType) (H : dim U = 0) :
  all_equal_to (0 : 'SO(U,V)).
Proof. by move=>E /=; apply/superopP=>x; rewrite [x]lfun_dim0n// linear0 abort_soE. Qed.

Lemma so_dimn0 (U V : hermitianType) (H : dim V = 0) :
  all_equal_to (0 : 'SO(U,V)).
Proof. by move=>E /=; apply/superopP=>x; rewrite !lfun_dim0n. Qed.

End SuperOperatorDim0.

Ltac dim0E := repeat match goal with
  | [H : (dim _ = 0)%N |- _ ] => 
    try rewrite !(vec_dim0 H);
    try rewrite !(lfun_dim0n H);
    try rewrite !(lfun_dimn0 H);
    try rewrite !(so_dim0n H);
    try rewrite !(so_dimn0 H)
  end.

Lemma so_psdP (U V : chsType) (u v : 'SO(U,V)) : (forall x, x \is psdlf -> u x = v x) <-> u = v.
Proof.
split=>[P|->//]. apply/superopP=>x.
move: (lf_psd_decomp x)=>[f1 [f2 [f3 [f4]]]] [/P P1] [/P P2] [/P P3] [/P P4]->.
do ! (rewrite linearD/= [RHS]linearD/=; congr (_ + _)); 
[by [] | by  rewrite !linearN/= P2 | by rewrite !linearZ/= P3 |
by rewrite !linearN/=; congr (- _); rewrite !linearZ/= P4].
(* time by rewrite !linearD/= !linearN/= !linearZ/= P1 P2 P3 P4. *)
Qed.



Section CompSuperopDef.

Definition idso (T : hermitianType) : 'SO(T) := SOType \1%VF.

Definition comp_so (U V W : hermitianType) (A : 'SO(U,V)) (B : 'SO(W,U)) := 
    SOType ((so_val A) \o (so_val B))%VF.
Definition comp_sor (U V W : hermitianType) (A : 'SO(U,V)) (B : 'SO(V,W)) := 
    SOType ((so_val B) \o (so_val A))%VF.

End CompSuperopDef.

Arguments idso {T}.
Notation "\:1" := (@idso _) : lfun_scope.
Notation "E ':o' F" := (comp_so E F) : lfun_scope.
Notation "E 'o:' F" := (comp_sor E F) : lfun_scope.
Lemma comp_soElr (U V W : hermitianType) (f : 'SO(U,V)) (g : 'SO(W,U)) : 
  (f :o g) = g o: f. 
Proof. by []. Qed.
Lemma comp_soErl (U V W : hermitianType) (f : 'SO(U,V)) (g : 'SO(V,W)) : 
  (f o: g) = g :o f. 
Proof. by []. Qed.

Notation "\compl_ ( i <- r | P ) F" := 
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i <- r | P%B) F%VF ) : lfun_scope.
Notation "\compl_ ( i <- r ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i <- r) F%VF) : lfun_scope.
Notation "\compl_ ( m <= i < n | P ) F" :=
  ((\big[ (@comp_so _ _ _) / (@idso _) ]_( m%N <= i < n%N | P%B) F%VF)%BIG) 
    : lfun_scope.
Notation "\compl_ ( m <= i < n ) F" :=
  ((\big[ (@comp_so _ _ _) / (@idso _) ]_(m%N <= i < n%N) F%VF)%BIG) : lfun_scope.
Notation "\compl_ ( i | P ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i | P%B) F%VF) : lfun_scope.
Notation "\compl_ i F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_i F%VF) : lfun_scope.
Notation "\compl_ ( i : t | P ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i : t | P%B) F%VF) (only parsing) 
    : lfun_scope.
Notation "\compl_ ( i : t ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i : t) F%VF) (only parsing) : lfun_scope.
Notation "\compl_ ( i < n | P ) F" :=
  ((\big[ (@comp_so _ _ _) / (@idso _) ]_(i < n%N | P%B) F%VF)%BIG) : lfun_scope.
Notation "\compl_ ( i < n ) F" :=
  ((\big[ (@comp_so _ _ _) / (@idso _) ]_(i < n%N) F%VF)%BIG) : lfun_scope.
Notation "\compl_ ( i 'in' A | P ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i in A | P%B) F%VF) : lfun_scope.
Notation "\compl_ ( i 'in' A ) F" :=
  (\big[ (@comp_so _ _ _) / (@idso _) ]_(i in A) F%VF) : lfun_scope.

Notation "\compr_ ( i <- r | P ) F" := 
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i <- r | P%B) F%VF ) : lfun_scope.
Notation "\compr_ ( i <- r ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i <- r) F%VF) : lfun_scope.
Notation "\compr_ ( m <= i < n | P ) F" :=
  ((\big[ (@comp_sor _ _ _) / (@idso _) ]_( m%N <= i < n%N | P%B) F%VF)%BIG) 
    : lfun_scope.
Notation "\compr_ ( m <= i < n ) F" :=
  ((\big[ (@comp_sor _ _ _) / (@idso _) ]_(m%N <= i < n%N) F%VF)%BIG) : lfun_scope.
Notation "\compr_ ( i | P ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i | P%B) F%VF) : lfun_scope.
Notation "\compr_ i F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_i F%VF) : lfun_scope.
Notation "\compr_ ( i : t | P ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i : t | P%B) F%VF) (only parsing) 
    : lfun_scope.
Notation "\compr_ ( i : t ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i : t) F%VF) (only parsing) : lfun_scope.
Notation "\compr_ ( i < n | P ) F" :=
  ((\big[ (@comp_sor _ _ _) / (@idso _) ]_(i < n%N | P%B) F%VF)%BIG) : lfun_scope.
Notation "\compr_ ( i < n ) F" :=
  ((\big[ (@comp_sor _ _ _) / (@idso _) ]_(i < n%N) F%VF)%BIG) : lfun_scope.
Notation "\compr_ ( i 'in' A | P ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i in A | P%B) F%VF) : lfun_scope.
Notation "\compr_ ( i 'in' A ) F" :=
  (\big[ (@comp_sor _ _ _) / (@idso _) ]_(i in A) F%VF) : lfun_scope.

Section CompSuperop.
Variable (U V W T: hermitianType).
Implicit Types (f : 'SO(W, T)) (g : 'SO(V, W)) (h : 'SO(U, V)).

Lemma id_soE (K : hermitianType) (u : 'End(K)) : \:1 u = u .
Proof. by rewrite superopE !lfunE. Qed.

Lemma comp_soE f g u : (f :o g) u = f (g u).
Proof. by rewrite superopE !lfunE. Qed.
Lemma comp_sorE g f u : (g o: f) u = f (g u).
Proof. by rewrite superopE !lfunE. Qed.

Lemma comp_soA f g h : (f :o (g :o h) = (f :o g) :o h).
Proof. by apply/val_inj; rewrite /= !soK comp_lfunA. Qed.
Lemma comp_sorA h g f : (h o: (g o: f) = (h o: g) o: f).
Proof. by apply/val_inj; rewrite /= !soK comp_lfunA. Qed.

Lemma linear_comp_so f : linear (@comp_so W T V f).
Proof. by move=>a u v; apply/val_inj; rewrite /= !soK comp_lfunDr comp_lfunZr. Qed.

HB.instance Definition _ f := GRing.isLinear.Build C 'SO(V, W) 'SO(V, T)
  *:%R (@comp_so W T V f) (@linear_comp_so f).

Lemma linear_compr_so g : linear ((@comp_so W T V)^~ g).
Proof. by move=>a u v; apply/val_inj; rewrite /= !soK comp_lfunDl comp_lfunZl. Qed.

HB.instance Definition _ := bilinear_isBilinear.Build C 'SO(W, T) 'SO(V, W) 'SO(V, T)
  *:%R *:%R (@comp_so W T V) (linear_compr_so, linear_comp_so).

Lemma linear_comp_sor g : linear (@comp_sor V W T g).
Proof. by move=>a u v; rewrite !comp_soErl linear_compr_so. Qed.

HB.instance Definition _ g := GRing.isLinear.Build C 'SO(W, T) 'SO(V, T)
  *:%R (@comp_sor V W T g) (@linear_comp_sor g).

Lemma linear_compr_sor f : linear ((@comp_sor V W T)^~ f).
Proof. by move=>a u v; rewrite !comp_soErl linear_comp_so. Qed.

HB.instance Definition _ := bilinear_isBilinear.Build C 'SO(V, W) 'SO(W, T) 'SO(V, T)
  *:%R *:%R (@comp_sor V W T) (linear_compr_sor, linear_comp_sor).

Lemma comp_so1l f : \:1 :o f = f.
Proof. by apply/val_inj; rewrite /= !soK comp_lfun1l. Qed.
Lemma comp_so1r f : f :o \:1 = f.
Proof. by apply/val_inj; rewrite /= !soK comp_lfun1r. Qed.
Lemma comp_so0l g : 0 :o g = 0 :> 'SO(V, T).
Proof. exact: linear0l. Qed.
Lemma comp_so0r f : f :o 0 = 0 :> 'SO(V, T).
Proof. exact: linear0r. Qed.
Lemma comp_soDl f1 f2 g : (f1 + f2) :o g = (f1 :o g) + (f2 :o g).
Proof. exact: linearDl. Qed.
Lemma comp_soDr f g1 g2 : f :o (g1 + g2) = (f :o g1) + (f :o g2).
Proof. exact: linearDr. Qed.
Lemma comp_soNl f g : (- f) :o g = - (f :o g).
Proof. exact: linearNl. Qed.
Lemma comp_soNr f g : f :o (- g) = - (f :o g).
Proof. exact: linearNr. Qed.
Lemma comp_soZl (k : C) f g : (k *: f) :o g = k *: (f :o g).
Proof. exact: linearZl. Qed.
Lemma comp_soZr (k : C) f g : f :o (k *: g) = k *: (f :o g).
Proof. exact: linearZr. Qed.
Lemma comp_soPl (k : C) f1 f2 g : (k *: f1 + f2) :o g = k *: (f1 :o g) + (f2 :o g).
Proof. exact: linearPl. Qed.
Lemma comp_soPr (k : C) f g1 g2 : f :o (k *: g1 + g2) = k *: (f :o g1) + (f :o g2).
Proof. exact: linearPr. Qed.

Lemma comp_sor1l g : \:1 o: g = g.
Proof. by apply/val_inj; rewrite /= !soK comp_lfun1r. Qed.
Lemma comp_sor1r g : g o: \:1 = g.
Proof. by apply/val_inj; rewrite /= !soK comp_lfun1l. Qed.
Lemma comp_sor0l f : 0 o: f = 0 :> 'SO(V, T).
Proof. exact: linear0l. Qed.
Lemma comp_sor0r g : g o: 0 = 0 :> 'SO(V, T).
Proof. exact: linear0r. Qed.
Lemma comp_sorDl g1 g2 f : (g1 + g2) o: f = (g1 o: f) + (g2 o: f).
Proof. exact: linearDl. Qed.
Lemma comp_sorDr g f1 f2 : g o: (f1 + f2) = (g o: f1) + (g o: f2).
Proof. exact: linearDr. Qed.
Lemma comp_sorNl g f : (- g) o: f = - (g o: f).
Proof. exact: linearNl. Qed.
Lemma comp_sorNr g f : g o: (- f) = - (g o: f).
Proof. exact: linearNr. Qed.
Lemma comp_sorZl (k : C) g f : (k *: g) o: f = k *: (g o: f).
Proof. exact: linearZl. Qed.
Lemma comp_sorZr (k : C) g f : g o: (k *: f) = k *: (g o: f).
Proof. exact: linearZr. Qed.
Lemma comp_sorPl (k : C) g1 g2 f : (k *: g1 + g2) o: f = k *: (g1 o: f) + (g2 o: f).
Proof. exact: linearPl. Qed.
Lemma comp_sorPr (k : C) g f1 f2 : g o: (k *: f1 + f2) = k *: (g o: f1) + (g o: f2).
Proof. exact: linearPr. Qed.

End CompSuperop.

HB.instance Definition _ (U : hermitianType) := Monoid.isLaw.Build 
  'SO(U) \:1 (@comp_so U U U) (@comp_soA U U U U) (@comp_so1l U U) (@comp_so1r U U).
HB.instance Definition _ (U : hermitianType) := Monoid.isLaw.Build 
  'SO(U) \:1 (@comp_sor U U U) (@comp_sorA U U U U) (@comp_sor1l U U) (@comp_sor1r U U).

Lemma comp_soACA (U1 U2 U3 U4 U5 : hermitianType) 
  (A: 'SO(U4,U5)) (B: 'SO(U3,U4)) (C: 'SO(U2,U3)) (D: 'SO(U1,U2)) :
    A :o B :o C :o D = A :o (B :o C) :o D.
Proof. by rewrite !comp_soA. Qed.

Lemma comp_sorACA (U1 U2 U3 U4 U5 : hermitianType) 
  (A: 'SO(U1,U2)) (B: 'SO(U2,U3)) (C: 'SO(U3,U4)) (D: 'SO(U4,U5)) :
    A o: B o: C o: D = A o: (B o: C) o: D.
Proof. by rewrite !comp_sorA. Qed.

Definition opsum_fun (U V: hermitianType) (F : finType) 
  (f g : F -> 'Hom(U,V)) : 'End(U) -> 'End(V) := 
    (fun x : 'End(U) => \sum_i ((f i) \o x \o (g i)^A)).
HB.lock
Definition opsumso U V F f g := SOType (linfun (@opsum_fun U V F f g)).
Notation krausso f := (opsumso f f).

Definition ifso_fun (U V W : hermitianType) (F : finType) (f : F -> 'Hom(U,V)) 
  (br : forall (i : F), 'SO(V,W)) :=
    (fun x : 'End(U) => \sum_i (br i ((f i) \o x \o (f i)^A))).
HB.lock Definition ifso U V W F f br := SOType (linfun (@ifso_fun U V W F f br)).

Section KrausIfSuperop.
Variable (U V W: hermitianType).

Lemma opsum_fun_is_linear F f g : linear (@opsum_fun U V F f g).
Proof. 
move=>a x y; rewrite /opsum_fun linear_sum -big_split/=.
by apply eq_bigr=>i _; rewrite linearPr linearPl.
Qed.
HB.instance Definition _ F f g := GRing.isLinear.Build C 'End(U) 'End(V) 
  *:%R (@opsum_fun U V F f g) (@opsum_fun_is_linear F f g).

Lemma opsumsoE F f g x : (@opsumso U V F f g) x = \sum_i ((f i) \o x \o (g i)^A).
Proof. by rewrite opsumso.unlock superopE lfunE/=. Qed.
Definition kraussoE F f x := @opsumsoE F f f x.

Lemma opsumso_reindex (I J : finType) (h : J -> I) Fl Fr Gl Gr :
  bijective h -> (forall j, Fl (h j) = Gl j /\ Fr (h j) = Gr j) ->
    @opsumso U V I Fl Fr = @opsumso U V J Gl Gr.
Proof.
move=>[g hK gK] P1; apply/superopP=>x.
rewrite !opsumsoE (@reindex _ _ _ _ _ h)//=; first by exists g=>s _.
by apply eq_bigr=>i _; move: (P1 i)=>[->->].
Qed.

Lemma krausso_reindex (I J : finType) (h : J -> I) 
  (F : I -> 'Hom(U,V)) (G : J -> 'Hom(U,V)) :
  bijective h -> (forall j, F (h j) = G j ) -> krausso F = krausso G.
Proof. by move=>Ph Pfg; apply/(opsumso_reindex Ph). Qed.

Definition formso (f : 'Hom(U,V)) := krausso (fun _ : 'I_1 =>f).

Lemma formsoE f x : (formso f) x = f \o x \o f^A. 
Proof. by rewrite kraussoE big_ord1. Qed.

Lemma formso0 : (formso 0) = 0.
Proof. by apply/superopP=>x; rewrite formsoE abort_soE !comp_lfun0l. Qed.

Lemma ifso_fun_is_linear F f br : linear (@ifso_fun U V W F f br).
Proof. 
move=>a x y; rewrite /ifso_fun linear_sum/= -big_split/=.
by apply eq_bigr=>i _; rewrite linearPr linearPl linearP.
Qed.
HB.instance Definition _ F f br := GRing.isLinear.Build C 'End(U) 'End(W) 
  *:%R (@ifso_fun U V W F f br) (@ifso_fun_is_linear F f br).

Lemma ifsoE F f br x : (@ifso U V W F f br) x = \sum_i (br i ((f i) \o x \o (f i)^A)).
Proof. by rewrite ifso.unlock superopE lfunE. Qed.

End KrausIfSuperop.

Section KrausSuperopExtra.

Lemma formso1 (U : hermitianType) : formso (\1 : 'End(U)) = \:1.
Proof. by apply/superopP=>x; rewrite formsoE adjf1 id_soE comp_lfun1l comp_lfun1r. Qed.

Lemma comp_opsumso (U V W : hermitianType) (F G : finType) 
  (fl fr : F -> 'Hom(U,V)) (gl gr : G -> 'Hom(W,U)) :
  opsumso fl fr :o opsumso gl gr = 
    opsumso (fun i => fl i.1 \o gl i.2) (fun i => fr i.1 \o gr i.2).
Proof.
apply/superopP=>x; rewrite comp_soE !opsumsoE.
under eq_bigr do rewrite linear_sumr linear_suml/=.
by rewrite pair_big/=; apply eq_bigr=>i _; rewrite adjf_comp !comp_lfunA.
Qed.

Definition comp_krausso U V W F G f g := @comp_opsumso U V W F G f f g g.

Lemma compr_opsumso (U V W : hermitianType) (F G : finType) 
  (fl fr : F -> 'Hom(U,V)) (gl gr : G -> 'Hom(V,W)) :
  opsumso fl fr o: opsumso gl gr = 
    opsumso (fun i => gl i.2 \o fl i.1) (fun i => gr i.2 \o fr i.1).
Proof.
apply/superopP=>x. rewrite comp_soE !opsumsoE.
under eq_bigr do rewrite linear_sumr linear_suml/=.
by rewrite exchange_big pair_big/=; apply eq_bigr=>i _; rewrite adjf_comp !comp_lfunA.
Qed.

Definition compr_krausso U V W F G f g := @compr_opsumso U V W F G f f g g.

Lemma ifso_krausso (U V W : hermitianType) (F : finType) (f : F -> 'Hom(U,V)) 
  (G : F -> finType) (br : forall (i : F), G i -> 'Hom(V,W)) :
  ifso f (fun i=>krausso (br i)) = 
  krausso (fun i : {i : F & G i} => br (tag i) (tagged i) \o f (tag i)).
Proof.
apply/superopP=>x. rewrite ifsoE !kraussoE.
under eq_bigr do rewrite kraussoE.
by rewrite sig_big_dep/=; apply eq_bigr=>i _; rewrite adjf_comp !comp_lfunA. 
Qed.

Lemma opsumso_ord (U V : hermitianType) (F : finType) (f g : F -> 'Hom(U,V)) :
  opsumso f g = opsumso (fun i : 'I_#|F| => f (enum_val i)) 
                        (fun i : 'I_#|F| => g (enum_val i)).
Proof.
apply/superopP=>x; rewrite !opsumsoE; apply: reindex.
by exists enum_rank=>a _; rewrite ?enum_rankK// enum_valK.
Qed.

Definition krausso_ord U V F f := @opsumso_ord U V F f f.

Lemma addso_opsumso (U V : hermitianType) (F G : finType) 
  (fl fr : F -> 'Hom(U,V)) (gl gr : G -> 'Hom(U,V)) :
  opsumso fl fr + opsumso gl gr = 
    opsumso (fun i : F + G => match i with inl j => fl j | inr k => gl k end)
            (fun i : F + G => match i with inl j => fr j | inr k => gr k end).
Proof. by apply/superopP=>x; rewrite add_soE !opsumsoE big_sumType/=. Qed.

Definition addso_krausso U V F G f g := @addso_opsumso U V F G f f g g.

Lemma scaleso_krausso (U V : hermitianType) (F : finType) 
  (f g : F -> 'Hom(U,V)) (c : C) :
    0 <= c -> c *: opsumso f g = opsumso (fun i=>sqrtC c *: f i)
                                         (fun i=>sqrtC c *: g i).
Proof.
move=>Pc. apply/superopP=>x; rewrite scale_soE !opsumsoE.
under [RHS]eq_bigr do rewrite -!comp_lfunZl linearZ/= -!comp_lfunZr scalerA.
by rewrite -linear_sum/=; f_equal; rewrite -normCK ger0_norm ?sqrtC_ge0// sqrtCK.
Qed.

End KrausSuperopExtra.

Definition soE := (comp_soE, scale_soE, opp_soE, add_soE, sum_soE, abort_soE, 
  id_soE, superopE, formsoE, kraussoE, opsumsoE).

Section SOVectType.
Variable (U V: hermitianType).

Lemma so_vect_iso : Vector.axiom (dim 'End(U) * dim 'End(V)) 'SO(U,V).
Proof.
move: (lfun_vect_iso 'End(U) 'End(V))=>[f [sf Df] bf].
exists (f \o @so_val U V)%FUN=>[a x y /= | ]; first by rewrite !soK Df sf.
by apply bij_comp=>//; exists (@Superop U V)=>[x|//]; apply/val_inj.
Qed.
HB.instance Definition _ := Lmodule_hasFinDim.Build C 'SO(U,V) so_vect_iso.

End SOVectType.

Definition tensorso_fun (U V W T : hermitianType) (UW : U ⊗h W) (VT : V ⊗h T)
  (E : 'SO(U,V)) (F : 'SO(W,T)) (f : 'End(UW)) : 'End(VT) := 
  \sum_i \sum_j [< hermeb i.1 ⊗ hermeb i.2 ; f (hermeb j.1 ⊗ hermeb j.2) >] *:
    ( E [> hermeb i.1 ; hermeb j.1 <] \⊗ F [> hermeb i.2 ; hermeb j.2 <] ).

Lemma tensorso_fun_is_linear U V W T UW VT E F : 
  linear (@tensorso_fun U V W T UW VT E F).
Proof.
move=>a u v; rewrite /tensorso_fun !pair_big/= linear_sum -big_split/=.
by apply eq_bigr=>i _; rewrite scalerA -scalerDl lfunE/= lfunE/= dotpPr.
Qed.

HB.instance Definition _ U V W T (UW : U ⊗h W) (VT : V ⊗h T) E F := 
  GRing.isLinear.Build C 'End(UW) 'End(VT) *:%R (tensorso_fun VT E F) (@tensorso_fun_is_linear U V W T UW VT E F).

HB.lock Definition tenso U V W T UW VT E F := 
  SOType (linfun (@tensorso_fun U V W T UW VT E F)). 

Notation "f :⊗ g" := (tenso _ _ f g).

Section TensorSuperOp.
Variable (U V W T : hermitianType) (UW : U ⊗h W) (VT : V ⊗h T).

Lemma tenso_apply E F f g : 
  (tenso UW VT E F) (f \⊗ g) = E f \⊗ F g.
Proof.
rewrite (onb_lfun2id hermeb f) pair_big/= !(linear_suml, linear_sum).
apply eq_bigr=>[[i1 i2]] _ /=; rewrite !(linearZl, linearZ)/=; f_equal.
rewrite (onb_lfun2id hermeb g) pair_big/= !(linear_sumr, linear_sum).
apply eq_bigr=>[[j1 j2]] _ /=; rewrite !(linearZr, linearZ)/=; f_equal.
rewrite tenso.unlock superopE lfunE/= /tensorso_fun (bigD1 (i2,j2))//=.
rewrite (bigD1 (i1,j1))//= !big1=>[[k1 k2]|[k1 k2]|].
- rewrite tenf_out/= outpE tenv_dot !onb_dot eq_sym -pair_eqE/=.
  by rewrite -natrM mulnb andbC=>/negPf->; rewrite scale0r dotp0 scale0r.
- rewrite -pair_eqE/==>/negPf P; rewrite big1//==>? _.
  rewrite tenf_out outpE dotpZr !tenv_dot !onb_dot.
  by rewrite mulrC -natrM mulnb P mul0r scale0r.
by rewrite !addr0 tenf_out outpE dotpZr !tenv_dot !onb_dot !eqxx !mulr1 scale1r.
Qed.

Lemma superopP_ten (E F : 'SO(UW,VT)) :
  (forall f g, E (f \⊗ g) = F (f \⊗ g)) <-> E = F.
Proof.
split=>[P|->//]; apply/superopP=>f.
rewrite (onb_lfun2id (tenv_onbasis UW hermeb hermeb) f)/= /tenv_fun.
rewrite !pair_big/= !linear_sum/=; apply eq_bigr=>i _.
by rewrite !linearZ/= -!tenf_out P.
Qed.

Lemma tenso_unique (E : 'SO(U,V)) (F : 'SO(W,T)) (G : 'SO(UW,VT)) :
  (forall f g, G (f \⊗ g) = E f \⊗ F g) -> G = tenso UW VT E F.
Proof. by move=>P; apply/superopP_ten=>f g; rewrite P tenso_apply. Qed.

Lemma linear_tenso E : linear (tenso UW VT E).
Proof.
move=>a v w; apply/superopP_ten=>f g.
by rewrite !soE !tenso_apply !soE linearPr.
Qed.
HB.instance Definition _ E := GRing.isLinear.Build C 'SO(W,T) 'SO(UW,VT)
  *:%R (tenso UW VT E) (linear_tenso E).
Lemma linear_tensor F : linear ((tenso UW VT)^~ F).
Proof.
move=>a v w; apply/superopP_ten=>f g.
by rewrite !soE !tenso_apply !soE linearPl.
Qed.
HB.instance Definition _ := bilinear_isBilinear.Build C 
  'SO(U,V) 'SO(W,T) 'SO(UW,VT) *:%R *:%R
    (tenso UW VT) (linear_tensor, linear_tenso).

Lemma tenso_opsum F G f1 g1 f2 g2 :
  tenso UW VT (@opsumso _ _ F f1 g1) (@opsumso _ _ G f2 g2) =
    opsumso (fun i : F * G => f1 i.1 \⊗ f2 i.2) 
            (fun i : F * G => g1 i.1 \⊗ g2 i.2).
Proof.
apply/superopP_ten=>x y.
rewrite tenso_apply !soE linear_suml/= pair_bigV/=.
apply eq_bigr=>i _; rewrite linear_sumr; apply eq_bigr=>j _ /=.
by rewrite tenf_adj !tenf_comp.
Qed.

Definition tenso_kraus F G f1 f2 := @tenso_opsum F G f1 f1 f2 f2.

End TensorSuperOp.

Lemma tenso_comp U1 U2 U3 V1 V2 V3 (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2) 
  (UV3 : U3 ⊗ V3) f1 f2 g1 g2 :
    (tenso UV1 UV2 f1 g1) :o (tenso UV3 UV1 f2 g2) =
      tenso UV3 UV2 (f1 :o f2) (g1 :o g2).
Proof.
apply/superopP_ten=>u v.
by rewrite tenso_apply !soE !tenso_apply.
Qed.

Lemma tenso_compr U1 U2 U3 V1 V2 V3 (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2) 
  (UV3 : U3 ⊗ V3) f1 f2 g1 g2 :
    (tenso UV3 UV1 f1 g1) o: (tenso UV1 UV2 f2 g2) =
      tenso UV3 UV2 (f1 o: f2) (g1 o: g2).
Proof. by rewrite !comp_soErl tenso_comp. Qed.

Lemma tenso11 U V (UV : U ⊗h V) :
  tenso UV UV \:1 \:1 = \:1.
Proof. by apply/superopP_ten=>f g; rewrite tenso_apply !soE. Qed.

Section TensorSOLinear.
Variable (U V W T : hermitianType) (UW : U ⊗h W) (VT : V ⊗h T).
Notation "E :⊗ F" := (tenso UW VT E F).

Lemma tenso0 E : E :⊗ 0 = 0.
Proof. exact: linear0r. Qed.
Lemma ten0so F : 0 :⊗ F = 0.
Proof. exact: linear0l. Qed.
Lemma tenso00 : 0 :⊗ 0 = 0.
Proof. exact: linear0l. Qed.
Lemma tensoNl F E : (-E) :⊗ F = - (E :⊗ F).
Proof. exact: linearNl. Qed.
Lemma tensoBl G E F : (E-F) :⊗ G = E :⊗ G - F :⊗ G.
Proof. exact: linearBl. Qed.
Lemma tensoDl G E F : (E+F) :⊗ G = E :⊗ G + F :⊗ G.
Proof. exact: linearDl. Qed.
Lemma tensoZl F (c: C) E : (c*:E) :⊗ F = c *: (E :⊗ F).
Proof. exact: linearZl_LR. Qed.
Lemma tensoPl G (c: C) E F : 
  (c*:E+F) :⊗ G = c *: (E :⊗ G) + F :⊗ G.
Proof. exact: linearPl. Qed.
Lemma tensoMnl F E n : (E *+ n) :⊗ F = (E :⊗ F) *+ n.
Proof. exact: linearMnl. Qed.
Lemma tensoMNnl F E n : (E *- n) :⊗ F = (E :⊗ F) *- n.
Proof. exact: linearMNnl. Qed.
Lemma tenso_suml L r (P : pred L) (F: L -> 'SO(U,V)) E : 
  (\sum_(i <- r | P i) F i) :⊗ E = \sum_(i <- r | P i) ((F i) :⊗ E).
Proof. exact: linear_suml. Qed.
Lemma tensoNr E F : E :⊗ (-F) = - (E :⊗ F).
Proof. exact: linearNr. Qed.
Lemma tensoBr G E F : G :⊗ (E-F) = G :⊗ E - G :⊗ F.
Proof. exact: linearBr. Qed.
Lemma tensoDr G E F : G :⊗ (E+F) = G :⊗ E + G :⊗ F.
Proof. exact: linearDr. Qed.
Lemma tensoZr F (c: C) E : F :⊗ (c*:E) = c *: (F :⊗ E).
Proof. exact: linearZ_LR. Qed.
Lemma tensoPr G (c: C) E F : 
  G :⊗ (c *: E + F) = c *: (G :⊗ E) + (G :⊗ F).
Proof. exact: linearPr. Qed.
Lemma tensoMnr F E n : F :⊗ (E *+ n) = (F :⊗ E) *+ n.
Proof. exact: linearMnr. Qed.
Lemma tensoMNnr F E n : F :⊗ (E *- n) = (F :⊗ E) *- n.
Proof. exact: linearMNnr. Qed.
Lemma tenso_sumr L r (P : pred L) E (F: L -> 'SO(W,T))  : 
  E :⊗ (\sum_(i <- r | P i) F i) = \sum_(i <- r | P i) (E :⊗ (F i)).
Proof. exact: linear_sumr. Qed.

Lemma tensoZS (a : C) E1  E2  :
  (a *: E1) :⊗ E2 = E1 :⊗ (a *: E2).
Proof. by rewrite linearZl_LR linearZr. Qed.

End TensorSOLinear.

Lemma tenso_apply_swap (U V W T : hermitianType) (UV : U ⊗h V) (WT : W ⊗h T) 
  (VU : V ⊗h U) (TW : T ⊗h W) (E : 'SO(U,W)) (F : 'SO(V,T)) x :
  (E :⊗ F : 'SO(UV,WT)) (swapf \o x \o swapf) = 
    swapf \o ((F :⊗ E : 'SO(VU,TW)) x) \o swapf.
Proof.
rewrite (onb_lfun2id (tenv_onbasis _ hermeb hermeb) x) pair_big/=.
rewrite !(linear_suml, linear_sumr, linear_sum); apply eq_bigr=>i _ /=.
rewrite !(linearZl, linearZr, linearZ)/=; f_equal.
by rewrite /tenv_fun -tenf_out swapfEf !tenso_apply swapfEf.
Qed.
Global Arguments tenso_apply_swap [U V W T UV WT] VU TW.

(* choimx for super operator 'Hom('End(U),'End(V))*)
HB.lock Definition so2choi (U V: chsType) 
  (E : 'SO(U,V)) : 'M[C]_(dim U * dim V, dim U * dim V) :=
  \sum_i\sum_j (delta_mx i j *t @h2mx _ _ (E [> eb i ; eb j <])).
Definition choi2so_fun (U V: chsType) 
  (M : 'M[C]_(dim U * dim V)) : 'End(U) -> 'End(V) :=
  (fun x => @mx2h _ _ (ptrace1 (M *m ((@h2mx _ _ x)^T *t 1%:M)))).
HB.lock Definition choi2so (U V: chsType) (M : 'M[C]_(dim U * dim V)) := 
  SOType (linfun (choi2so_fun M)).
HB.lock Definition choi2opsuml (U V: chsType) 
  (A : 'M[C]_(dim U * dim V)) k := @mx2h _ _ (castmx (mul1n _, erefl _) 
  (\sum_i (delta_mx 0 i *t 1%:M) *m (sqrtC (svds_d A 0 k) *: (col k (svd_u A))) 
    *m (delta_mx (0 : 'I_1) i))).
HB.lock Definition choi2opsumr (U V: chsType) 
  (A : 'M[C]_(dim U * dim V)) k := @mx2h _ _ (castmx (mul1n _, erefl _) 
  (\sum_i (delta_mx 0 i *t 1%:M) *m (sqrtC (svds_d A 0 k) *: (col k (svd_v A))) 
    *m (delta_mx (0 : 'I_1) i))).
Definition choi2kraus := choi2opsuml.

Section SOChoiMatrix.
Variable (U V: chsType).
Implicit Type (E F : 'SO(U,V)).
Local Open Scope lfun_scope.

Local Notation so2choi := (@so2choi U V).
Local Notation choi2so := (@choi2so U V).
Local Notation choi2opsuml := (@choi2opsuml U V).
Local Notation choi2opsumr := (@choi2opsumr U V).
Local Notation choi2kraus := (@choi2kraus U V).

Lemma choimxE E x :
  ptrace1 (so2choi E *m ((@h2mx U U x)^T *t 1%:M) ) = @h2mx V V (E x).
Proof.
rewrite /ptrace1 [RHS]tens_mx_cast1lE; f_equal.
rewrite {2}[x](onb_lfun2id eb) exchange_big !linear_sum/= linear_sumr/=;
apply eq_bigr=>i _.
rewrite so2choi.unlock linear_suml/= linear_sumr/= (bigD1 i)//= [X in _ + X]big1.
  move=>j /negPf nji; rewrite linear_suml/= linear_sumr/= big1// =>k _.
  by rewrite mulmxA tensmx_mul mul_delta_mx_cond eq_sym nji mulr0n !linear0l.
rewrite addr0 !linear_sum/= !linear_suml/= !linear_sumr/= linear_suml/=.
apply eq_bigr=>j _.
rewrite !tensmx_mul mul1mx !mulmx1 mulmxA mul_delta_mx !linearZ/=.
rewrite linearZr/= -linearZl/=; f_equal; apply/matrixP=> a b; rewrite !ord1.
rewrite dotp_mulmx applyfh c2hK !h2c_eb adjmx_delta.
by rewrite mulmxA !delta_mx_mulEl !delta_mx_mulEr !mxE eqxx !mul1r mulr1.
Qed.

Lemma choi2so_fun_is_linear M : linear (@choi2so_fun U V M).
Proof. by move=>a x y; rewrite /choi2so_fun !linearP/= linearPl/= !linearP. Qed.
HB.instance Definition _ M := GRing.isLinear.Build C 'End(U) 'End(V) *:%R 
  (@choi2so_fun U V M) (@choi2so_fun_is_linear M).

Lemma choi2so_soE M x :
  choi2so M x = @mx2h V V (ptrace1 (M *m ((@h2mx U U x)^T *t 1%:M))).
Proof. by rewrite choi2so.unlock superopE lfunE. Qed.

Lemma so2choiK : cancel so2choi choi2so.
Proof. by move=>E; apply/superopP=>x; rewrite choi2so_soE choimxE h2mxK. Qed.

Lemma so2choi_inj : injective so2choi.
Proof. exact: (can_inj so2choiK). Qed.

Lemma choi2so_inj : injective choi2so.
Proof.
move=>E F eqEF; apply/matrix_tenP=>a c b d.
move: eqEF=>/superopP/(_ [> eb a ; eb b <]).
rewrite !choi2so_soE outp_canonicalE mx2hK !h2c_eb adjmx_delta mul_delta_mx.
move=>/mx2h_inj/matrixP/(_ c d).
have P: forall G, ptrace1 (G *m ((delta_mx a b)^T *t 1%:M)) c d
                = G (mxtens_index (a, c)) (mxtens_index (b, d)) :> C.
move=>G; rewrite trmx_delta /ptrace1 castmxE/= !mxtens_1index (bigD1 a)//= big1.
by move=>i /negPf nia; rewrite -!mulmxA/= tensmx_mul 
  mul_delta_mx_cond eq_sym nia mulr0n linear0l !mulmx0.
by rewrite addr0 -!mulmxA tensmx_mul mul_delta_mx mulmx1 ord1
  tens_delta_mx1_mulEl tens_delta_mx1_mulEr eqxx !mul1r.
by rewrite -!P.
Qed.

Lemma choi2soK : cancel choi2so so2choi.
Proof. move=>E. apply/choi2so_inj. apply so2choiK. Qed.

Lemma so2choi_is_linear : linear so2choi.
Proof.
move=>a x y; rewrite so2choi.unlock.
do 2 (rewrite linear_sum -big_split; apply eq_bigr=>? _).
by rewrite !soE/= linearP linearPr.
Qed.
HB.instance Definition _ := GRing.isLinear.Build C 'SO(U,V) 
  'M[C]_(dim U * dim V) *:%R so2choi so2choi_is_linear.

Lemma choi2so_is_linear : linear choi2so.
Proof. apply: (can2_linear so2choiK choi2soK). Qed.
HB.instance Definition _ := GRing.isLinear.Build C 'M[C]_(dim U * dim V) 
  'SO(U,V) *:%R choi2so choi2so_is_linear.

Lemma so2choi_bij : bijective so2choi.
Proof. exists choi2so. exact: so2choiK. exact: choi2soK. Qed.

Lemma choi2so_bij : bijective choi2so.
Proof. exists so2choi. exact: choi2soK. exact: so2choiK. Qed.

Lemma tr_choi_sep E (x: 'End(U)) (y: 'End(V)) : 
  \tr (so2choi E *m ((@h2mx U U x)^T *t (@h2mx V V y))) = \Tr (E x \o y).
Proof.
rewrite so2choi.unlock linear_suml/= linear_sum/=.
under eq_bigr do rewrite linear_suml/= linear_sum/=.
under eq_bigr do under eq_bigr do
  rewrite /= tensmx_mul mxtrace_tens -h2mx_comp.
rewrite [in RHS](onb_lfun2id eb x) linear_sum linear_suml linear_sum exchange_big.
apply eq_bigr=>i _. rewrite /= linear_sum linear_suml linear_sum/=.
apply eq_bigr=>j _. rewrite linearZ/= linearZl/= linearZ/=.
congr (_ * _); last by rewrite lftrace_ebE.
rewrite /mxtrace (bigD1 j)// big1/= =>[k /negPf nk|].
by rewrite delta_mx_mulEr eq_sym nk mul0r.
rewrite dotp_mulmx applyfh c2hK !h2c_eb adjmx_delta.
by rewrite !delta_mx_mulEr delta_mx_mulEl !eqxx mxE !mul1r addr0.
Qed.

Lemma opsumso2choiE (F: finType) (f g : F -> 'Hom(U,V)) :
let A k := \sum_i (delta_mx i (0:'I_1) *t (@h2mx _ _ (f k) *m (delta_mx i (0:'I_1)))) in
let B k := \sum_i (delta_mx i (0:'I_1) *t (@h2mx _ _ (g k) *m (delta_mx i (0:'I_1)))) in 
  \sum_k ((A k) *m (B k)^*t) = so2choi (opsumso f g).
Proof.
rewrite so2choi.unlock/=; under [RHS]eq_bigr do (under eq_bigr do rewrite soE 
  linear_sum linear_sumr; rewrite exchange_big/=).
rewrite exchange_big. apply eq_bigr=>k _.
rewrite linear_suml/=. apply eq_bigr=>i _.
rewrite linear_sum/= linear_sumr/=. apply eq_bigr=>j _.
rewrite adjmx_tens tensmx_mul adjmxM !adjmx_delta mulmxA mulmxACA !mul_delta_mx.
rewrite !h2mx_comp adj_lfunE outp_canonicalE.
by rewrite !mx2hK !h2c_eb adjmx_delta mul_delta_mx.
Qed.

Lemma krausso2choiE (F: finType) (f : F -> 'Hom(U,V)) :
let A k := \sum_i (delta_mx i (0:'I_1) *t (@h2mx _ _ (f k) *m (delta_mx i (0:'I_1)))) 
  in \sum_k ((A k) *m (A k)^*t) = so2choi (krausso f).
Proof. by exact: (opsumso2choiE f f). Qed.

Lemma krausso2choi_psd (F: finType) (f : F -> 'Hom(U,V)) : 
  so2choi (krausso f) \is psdmx.
Proof. by rewrite -krausso2choiE; apply/psdmx_sum=>k _; apply form_psd. Qed.

Lemma opsumso2choiK E : 
  opsumso (choi2opsuml (so2choi E)) (choi2opsumr (so2choi E)) = E.
Proof.
apply/so2choi_inj; set M := (so2choi E).
rewrite -opsumso2choiE.
have {3}-> : M = \sum_k (sqrtC (svds_d M 0 k) *: col k (svd_u M)) *m
                        (sqrtC (svds_d M 0 k) *: col k (svd_v M))^*t.
  rewrite {1}[M]svdsE mulmx_diag_colrow; apply eq_bigr=>/= i _.
  rewrite linearZ/= linearZr/= linearZl/= scalerA adj_col; f_equal.
  by rewrite -normCKC ger0_norm ?sqrtCK// sqrtC_ge0.
apply eq_bigr=>k _; rewrite -[RHS](@castmx_id _ _ _ (erefl _, erefl _))
  -(castmx_mul (esym (muln1 1%N)))/= adjmx_castV/=.
do ! f_equal; apply/matrix_tenP=>a b c d;
rewrite castmxE !cast_ord_id summxE ?choi2opsuml.unlock ?choi2opsumr.unlock.
all: under eq_bigr do rewrite mx2hK tensmxE delta_mx_mulEl/=;
  rewrite (bigD1 a)//= [X in _ + X]big1=>[i /negPf ni|]; 
  first by rewrite mxE [a == i]eq_sym ni mul0r.
all: rewrite !castmxE/= !cast_ord_id summxE (bigD1 a)// big1/==>[i /negPf ni|];
  first by rewrite delta_mx_mulEl ni mul0r.
all: have <-: mxtens_index (0,b) = (cast_ord (esym (mul1n (dim V))) b)
  by apply/ord_inj; rewrite /= mul0n add0n.
all: rewrite delta_mx_mulEl !ord1 [in LHS]mxE !eqxx !mul1r !addr0 [LHS]mxE
  (bigD1 (mxtens_index (a,b)))//= big1; first by move=>i; 
  rewrite -(mxtens_unindexK i) tensmxE (inj_eq (can_inj (@mxtens_indexK _ _)))=>
  /pair_neq/=[P|P]; rewrite !mxE [b == _]eq_sym P/= ?(mul0r, mulr0).
all: by rewrite tensmxE !mxE !eqxx !mul1r addr0.
Qed.

Lemma choi2opsum_eq (A : 'M[C]_(dim U * dim V)) :
  A \is psdmx -> choi2opsuml A = choi2opsumr A.
Proof.
move=>PA; apply/funext=>i.
rewrite choi2opsuml.unlock choi2opsumr.unlock.
congr (mx2h (castmx _ _)); apply eq_bigr=>j _; congr (_ *m _ *m _).
by move: (svd_uv_psd PA i)=>[->|->//]; by rewrite sqrtC0 !scale0r.
Qed.

Lemma krausso2choiK E : so2choi E \is psdmx ->
  krausso (choi2kraus (so2choi E)) = E.
Proof. by rewrite /choi2kraus => /choi2opsum_eq {2}->; exact: opsumso2choiK. Qed.

Lemma so2choi_ple1P (A : 'SO(U,V)) : 
  reflect (forall x : 'FD, \Tr (A x) <= \Tr x) (ptrace2 (so2choi A) ⊑ 1%:M).
Proof.
rewrite -lemx_tr trmx1 -[(_^T)%R]mx2hK -h2mx1 -lef_h2mx.
apply/(iffP (lef_trden _ _))=>P x; move: (P x);
by rewrite comp_lfun1l -[A _]comp_lfun1r -tr_choi_sep h2mx1 
  tr_ptrace2 ptrace2_mulmxI !lftrace_ebE h2mx_comp 
  mx2hK -mxtrace_tr trmx_mul ?trmxK mxtrace_mulC.
Qed.

Lemma so2choi_peq1P (A : 'SO(U,V)) : 
  reflect (forall x, \Tr (A x) = \Tr x) (ptrace2 (so2choi A) == 1%:M).
Proof.
rewrite -(inj_eq trmx_inj) trmx1 -[(_^T)%R]mx2hK -h2mx1 (inj_eq h2mx_inj).
apply/(iffP (trlf_intror _ _))=>P x; move: (P x);
by rewrite comp_lfun1l -[A _]comp_lfun1r -tr_choi_sep
  h2mx1 tr_ptrace2 ptrace2_mulmxI !lftrace_ebE h2mx_comp 
  mx2hK -mxtrace_tr trmx_mul ?trmxK mxtrace_mulC.
Qed.

Lemma choimx_preserve_order E F : 
  (so2choi E ⊑ so2choi F) -> (forall x, x \is psdlf -> E x ⊑ F x).
Proof.
rewrite le_lownerE -linearB/= =>/psdmx_form [B PB].
move=>x Px. apply/lef_psdtr=>y Py.
rewrite -subr_ge0 -linearB/= -linearBl/= -opp_soE -add_soE -tr_choi_sep.
have: ((h2mx x)^T *t h2mx y) \is psdmx.
by apply psdmx_tens; rewrite ?psdmx_tr -psdlf_h2mx.
by move=>/psdmx_form[A ->]; rewrite PB mulmxA 
  mxtrace_mulC !mulmxA -mulmxA -{2}(adjmxK A) -adjmxM form_tr_ge0.
Qed.

End SOChoiMatrix.

#[local] Lemma mx2h_change_onb_apply (H : chsType) (o : 'ONB(H)) i :
  (mx2h (change_onb eb o) : 'End(H)) (eb i) = o i.
Proof.
apply/h2c_inj; rewrite applyfh c2hK mx2hK h2c_eb.
by apply/matrixP=>j k; rewrite ord1 delta_mx_mulEl eqxx mul1r change_onb_canonicalE.
Qed.

Lemma so2choi_onb_change (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
  (E : 'SO(U,V)) :
  \sum_i \sum_j (delta_mx i j *t
    (\matrix_(k,l) [< ov k ; E [> ou i ; ou j <] (ov l) >])) =
  so2choi (formso (mx2h (change_onb eb ov) : 'End(V))^A :o E :o
    formso (mx2h (change_onb eb ou) : 'End(U))).
Proof.
rewrite so2choi.unlock.
apply eq_bigr=>i _; apply eq_bigr=>j _; congr (delta_mx i j *t _).
rewrite !comp_soE !formsoE outp_compr outp_compl adjfK !mx2h_change_onb_apply.
by rewrite onb_operator_coeff !h2mx_comp h2mx_adj adjfK !mx2hK.
Qed.


Arguments so2choi_bij {U V}.
Arguments choi2so_bij {U V}.

Section SOPred.
Variable (U V : chsType).
Local Notation eb := eb.

Definition cpmap := [qualify A : 'SO(U,V) | (so2choi A \is psdmx)].
Fact cpmap_key : pred_key cpmap. Proof. by []. Qed.
Canonical iscp_keyed := KeyedQualifier cpmap_key.

Definition tnmap := [qualify A : 'SO(U,V) | ptrace2 (so2choi A) ⊑ 1%:M].
Fact tnmap_key : pred_key tnmap. Proof. by []. Qed.
Canonical tnmap_keyed := KeyedQualifier tnmap_key.

Definition tpmap := [qualify A : 'SO(U,V) | ptrace2 (so2choi A) == 1%:M].
Fact tpmap_key : pred_key tpmap. Proof. by []. Qed.
Canonical tpmap_keyed := KeyedQualifier tpmap_key.

Definition cptn := [qualify A : 'SO(U,V) | (A \is cpmap) && (A \is tnmap)].
Fact cptn_key : pred_key cptn. Proof. by []. Qed.
Canonical cptn_keyed := KeyedQualifier cptn_key.

Definition cptp := [qualify A : 'SO(U,V) | (A \is cpmap) && (A \is tpmap)].
Fact cptp_key : pred_key cptp. Proof. by []. Qed.
Canonical cptp_keyed := KeyedQualifier cptp_key.

End SOPred.

Arguments cpmap {U V}.
Arguments tnmap {U V}.
Arguments tpmap {U V}.
Arguments cptn {U V}.
Arguments cptp {U V}.

Lemma so2choi_psdP_min (U V : chsType) (UU: U ⊗ U) (VU : V ⊗ U) (A : 'SO(U,V)) : 
  reflect (forall x, x \is psdlf -> tenso UU VU A \:1 x \is psdlf)
    (so2choi A \is psdmx).
Proof.
apply/(iffP idP).
- move=>/krausso2choiK<- x /psdlfP Px; rewrite -formso1 /formso tenso_kraus soE.
  apply/psdlfP=>v; rewrite sum_lfunE dotp_sumr.
  apply sumr_ge0=>i _.
  by rewrite !comp_lfunE -adj_dotEl; apply Px.
- pose x : 'End(UU) := \sum_i\sum_j ([> eb i ; eb j <] \⊗ [> eb i ; eb j <]).
  have Px : x \is psdlf.
    rewrite /x; under eq_bigr do (under eq_bigr do rewrite tenf_out; 
      rewrite -linear_sumr/=).
    by rewrite -linear_suml/= is_psdlf.
  move=>/(_ x Px); rewrite /x pair_big/= linear_sum/=.
  under eq_bigr do rewrite tenso_apply soE.
  rewrite psdlfE=>/(gef0_formf (@swapf _ _ default_tchsType VU)).
  rewrite swapf_adj linear_sumr linear_suml/= -psdlfE.
  under eq_bigr do rewrite swapfEf.
  rewrite psdlf_h2mx linear_sum.
  under eq_bigr do rewrite /= tenf_h2mx
    h2mx_outp !h2c_eb adjmx_delta mul_delta_mx.
  rewrite -mulmx_suml -mulmx_sumr.
  move=>/(formV_psdmx (@thmxU _ _ _)).
  by rewrite !mulmxA mulmxKtV ?mulKtVmx ?dim_prod ?so2choi.unlock ?pair_big.
Qed.

Lemma so2choi_psdP (U V : chsType) (A : 'SO(U,V)) : 
  reflect (forall W (UW : U ⊗ W) (VW : V ⊗ W) x, 
    x \is psdlf -> tenso UW VW A \:1 x \is psdlf) (so2choi A \is psdmx).
Proof.
apply/(iffP idP).
- move=>/krausso2choiK<- W UW VW x /psdlfP Px; rewrite -formso1 /formso tenso_kraus soE.
  apply/psdlfP=>v; rewrite sum_lfunE dotp_sumr.
  apply sumr_ge0=>i _.
  by rewrite !comp_lfunE -adj_dotEl; apply Px.
- move=>/(_ U default_tchsType default_tchsType).
  by move=>/so2choi_psdP_min.
Qed.

Section SOPredBasic.
Variable (U V : chsType).
Implicit Type (A : 'SO(U,V)).

Lemma cpmap_so2choiP A : reflect ((so2choi A \is psdmx)) (A \is cpmap).
Proof. by rewrite [A \is _]qualifE; exact: idP. Qed.

Lemma cpmapP_min (UU: U ⊗ U) (VU : V ⊗ U) (A : 'SO(U,V)) : 
  reflect (forall x, x \is psdlf -> tenso UU VU A \:1 x \is psdlf)
    (A \is cpmap).
Proof. by apply/(iffP (cpmap_so2choiP A))=>/so2choi_psdP_min //; apply. Qed.

Lemma cpmapP (A : 'SO(U,V)) : 
  reflect (forall W (UW : U ⊗ W) (VW : V ⊗ W) x, 
    x \is psdlf -> tenso UW VW A \:1 x \is psdlf) (A \is cpmap).
Proof. by apply/(iffP (cpmap_so2choiP A))=>/so2choi_psdP. Qed.

Lemma tnmapP A : reflect (forall x : 'FD, \Tr (A x) <= \Tr x) (A \is tnmap).
Proof. by rewrite [A \is _]qualifE; exact: so2choi_ple1P. Qed.

Lemma tpmapP A : reflect (forall x, \Tr (A x) = \Tr x) (A \is tpmap).
Proof. by rewrite [A \is _]qualifE; exact: so2choi_peq1P. Qed.

Lemma cptnP A : reflect (A \is cpmap /\ A \is tnmap) (A \is cptn).
Proof. by rewrite [_ \is cptn]qualifE; apply/(iffP andP). Qed.

Lemma cptpP A : reflect (A \is cpmap /\ A \is tpmap) (A \is cptp).
Proof. by rewrite [_ \is cptp]qualifE; apply/(iffP andP). Qed.

Lemma tpmap_tn A : A \is tpmap -> A \is tnmap.
Proof. by move=>/tpmapP P; apply/tnmapP=>x; move: (P x)=>->. Qed.

Lemma cptn_cpmap A : A \is cptn -> A \is cpmap.
Proof. by move=>/cptnP[]. Qed.

Lemma cptn_tnmap A : A \is cptn -> A \is tnmap.
Proof. by move=>/cptnP[]. Qed.

Lemma cptp_cptn A : A \is cptp -> A \is cptn.
Proof. by move=>/cptpP[]?/tpmap_tn ?; apply/cptnP. Qed.

Lemma cptp_cpmap A : A \is cptp -> A \is cpmap.
Proof. by move/cptp_cptn/cptn_cpmap. Qed.

Lemma cptp_tpmap A : A \is cptp -> A \is tpmap.
Proof. by move=>/cptpP[]. Qed.

Lemma cpmap_tpmap_cptp A : A \is cpmap -> A \is tpmap -> A \is cptp.
Proof. by move=>??; apply/cptpP. Qed.

Lemma cpmap_tnmap_cptn A : A \is cpmap -> A \is tnmap -> A \is cptn.
Proof. by move=>??; apply/cptnP. Qed.

Lemma krausso_tnE (F: finType) (f : F -> 'Hom(U,V)) :
  krausso f \is tnmap = (trace_nincr f).
Proof.
apply/eqb_iff; split=>[/tnmapP P|/lef_trden P].
apply/lef_trden=>x; move: (P x).
rewrite kraussoE comp_lfun1l; apply: le_trans; rewrite linear_suml/= !linear_sum/=.
by apply ler_sum=>i _; rewrite -!comp_lfunA [X in X <= _]lftraceC comp_lfunA.
apply/tnmapP=>x; move: (P x).
rewrite kraussoE comp_lfun1l; apply: le_trans; rewrite linear_suml/= !linear_sum/=.
by apply ler_sum=>i _; rewrite -!comp_lfunA [X in _ <= X]lftraceC comp_lfunA.
Qed.

Lemma krausso_tpE (F: finType) (f : F -> 'Hom(U,V)) :
  krausso f \is tpmap = (trace_presv f).
Proof.
apply/eqb_iff; split=>[/tpmapP P|/trlf_intror P].
  apply/trlf_intror=>x; move: (P x); rewrite comp_lfun1l kraussoE linear_suml/= !linear_sum/==><-.
  by apply eq_bigr=>i _; rewrite -!comp_lfunA [LHS]lftraceC comp_lfunA.
apply/tpmapP=>x; move: (P x); rewrite comp_lfun1l=><-.
rewrite kraussoE linear_suml/= !linear_sum/=.
by apply eq_bigr=>i _; rewrite -!comp_lfunA [RHS]lftraceC comp_lfunA.
Qed.

End SOPredBasic.

Section SOPOrder.
Variable (U V : chsType).
Implicit Type (E F : 'SO(U,V)).
Local Notation eb := eb.

Definition leso_def E F := (so2choi E ⊑ so2choi F).
(* Definition ltso_def E F := (F != E) && (leso_def E F). *)

Lemma leso_def_choimx E F : leso_def E F = (so2choi E ⊑ so2choi F).
Proof. by []. Qed.

Lemma ltso_def_anti : antisymmetric leso_def.
Proof. by move=>x y; rewrite /leso_def -eq_le=>/eqP/so2choi_inj. Qed.

Lemma leso_def_refl : reflexive leso_def.
Proof. by move=>x; rewrite /leso_def. Qed.

Lemma leso_def_trans : transitive leso_def.
Proof. by move=>x y z; rewrite /leso_def; apply le_trans. Qed.

HB.instance Definition _ := Order.Le_isPOrder.Build ring_display 'SO(U,V)
  leso_def_refl ltso_def_anti leso_def_trans.

Lemma lesoE f g : f ⊑ g = (g - f \is cpmap).
Proof.
by rewrite {1}/Order.le/= /leso_def -subv_ge0 -linearB/= qualifE le_lownerE subr0.
Qed.

Lemma cpmapE f : (f \is cpmap) = (0 ⊑ f).
Proof. by rewrite lesoE subr0. Qed.
Definition geso0_cpE f := esym (cpmapE f).

Lemma cpmap_ge0 f : f \is cpmap -> 0 ⊑ f. Proof. by rewrite cpmapE. Qed.
Lemma geso0_cp f : 0 ⊑ f -> f \is cpmap.  Proof. by rewrite cpmapE => ->. Qed.
Lemma gtso0_cp f : 0 ⊏ f -> f \is cpmap.  Proof. by move=> /ltW/geso0_cp. Qed.

Lemma geso0_cpP f : (0 ⊑ f) <-> (f \is cpmap).
Proof. by rewrite cpmapE. Qed.

Lemma leso_mx E F : E ⊑ F = (so2choi E ⊑ so2choi F).
Proof.
rewrite lesoE -subv_ge0 -linearB/= le_lownerE subr0; apply/eqb_iff.
split=>[/cpmap_so2choiP|P]. by []. by apply/(cpmap_so2choiP).
Qed.

Lemma ltso_mx E F : E ⊏ F = (so2choi E ⊏ so2choi F).
Proof. by rewrite !lt_def (leso_mx) (inj_eq (@so2choi_inj _ _)). Qed.

Lemma leso_add2rP (G E F : 'SO(U,V)) : E ⊑ F -> (E + G) ⊑ (F + G).
Proof. 
rewrite addrC !(leso_mx) -subv_ge0 -[in X in _ -> X]subv_ge0.
by rewrite !linearD/= addrA addrK.
Qed.

Lemma leso_pscale2lP (e : C) E F : 0 < e -> E ⊑ F -> (e *: E) ⊑ (e *: F).
Proof. rewrite !(leso_mx) !linearZ/=; exact: lev_pscale2lP. Qed.

Lemma pscaleso_lge0 E (a : C) : 
  (0 : 'SO(U,V)) ⊏ E -> (0 : 'SO(U,V)) ⊑ a *: E = (0 <= a).
Proof. rewrite (leso_mx) (ltso_mx) linear0 linearZ/=; exact: pscalev_lge0. Qed.

HB.instance Definition _ :=
  POrderedLmodule_isVOrder.Build C 'SO(U,V) leso_add2rP leso_pscale2lP.
HB.instance Definition _ := VOrder_isCan.Build C 'SO(U,V) pscaleso_lge0.

End SOPOrder.

HB.lock Definition dualso (U V : chsType) (E : 'SO(U,V)) :=
  choi2so (mxswap (so2choi E)^T).
Notation "E '^*o' " := (dualso E) : lfun_scope.

Lemma dualsoK (U V : chsType) (E : 'SO(U,V)) : dualso (dualso E) = E.
Proof. by rewrite dualso.unlock choi2soK mxswap_tr mxswapK trmxK so2choiK. Qed.

(* adjoint of super operator *)
Section DualSO.
Variable (U V : chsType).

Lemma dualso_trlfE (E : 'SO(U,V)) (x : 'End(U)) A :
  \Tr (E x \o A) = \Tr (x \o (E^*o A)).
Proof.
rewrite [in RHS]lftraceC -!(tr_choi_sep) dualso.unlock.
rewrite -mxtrace_tr trmx_mul mxtrace_mulC choi2soK trmx_tens trmxK.
by rewrite -mxswap_trace -mxswap_mul mxswap_tens.
Qed.

Lemma dualso_trlfEV (E : 'SO(U,V)) (x : 'End(U)) A :
  \Tr (A \o E x) = \Tr ((E^*o A) \o x).
Proof. by rewrite lftraceC dualso_trlfE lftraceC. Qed.

(* dualso is unique *)
Lemma dualso_unique (E : 'SO(U,V)) (F : 'SO(V,U)) :
  (forall x y, \Tr (E x \o y) = \Tr (x \o F y)) -> F = E^*o.
Proof.
move=>P; apply/superopP=>x; apply/eqP/trlf_introl=>y.
by rewrite -P -dualso_trlfE.
Qed.

Lemma dualso_opsum (F: finType) (f g : F -> 'Hom(U,V)) :
  dualso (opsumso f g) = opsumso (fun i => (g i)^A) (fun i => (f i)^A).
Proof.
apply/esym/dualso_unique=>x y.
rewrite !soE linear_suml linear_sumr !linear_sum; apply eq_bigr=>i _ /=.
by rewrite adjfK !comp_lfunA [RHS]lftraceC !comp_lfunA.
Qed.
Definition dualso_kraus F f := @dualso_opsum F f f.

Lemma dualso_opsumE (F: finType) (f g : F -> 'Hom(U,V)) (A : 'End(V)) :
  dualso (opsumso f g) A = \sum_i ((g i)^A \o A \o (f i)).
Proof.
apply/eqP/trlf_introl=>x.
rewrite -dualso_trlfE soE linear_sumr linear_suml !linear_sum.
by apply eq_bigr =>/= i _; rewrite -!comp_lfunA lftraceC !comp_lfunA.
Qed.
Definition dualso_krausE F f A := @dualso_opsumE F f f A.

Lemma dualso_form (f : 'Hom(U,V)) :
  dualso (formso f) = formso (f^A).
Proof. exact: dualso_kraus. Qed.

Lemma dualso_formE (f : 'Hom(U,V)) (A : 'End(V)) :
  dualso (formso f) A = (f^A \o A \o f).
Proof. by rewrite dualso_krausE big_ord1. Qed.
Definition dualsoE := (dualso_formE, dualso_opsumE, dualso_krausE).

Lemma dualso_is_linear : linear (@dualso U V).
Proof. by move=>a x y; rewrite dualso.unlock !linearP/=. Qed.
HB.instance Definition _ := GRing.isLinear.Build 
  C 'SO(U,V) 'SO(V,U) *:%R (@dualso U V) dualso_is_linear.

Lemma so2choi_dual (E : 'SO(U,V)) :
  so2choi E^*o = mxswap (so2choi E)^T.
Proof. by rewrite dualso.unlock choi2soK. Qed.

End DualSO.

Lemma dualso_cpE (U V : chsType) (E : 'SO(U,V)) : E ^*o \is cpmap = (E \is cpmap).
Proof.
apply/eqb_iff; split; first rewrite -{2}(dualsoK E).
all: move=>/(cpmap_so2choiP)/krausso2choiK<-;
  by rewrite dualso_kraus; apply/(cpmap_so2choiP)/krausso2choi_psd.
Qed.

Lemma dualso_cpP (U V : chsType) (E : 'SO(U,V)) : E ^*o \is cpmap -> (E \is cpmap).
Proof. by rewrite dualso_cpE. Qed.

(* complete positive maps*)
HB.mixin Record isCPMap (U V : chsType) (f : 'SO(U,V)) :=
  { is_cpmap : f \is cpmap}.

#[short(type="cpType")]
HB.structure Definition CPMap (U V : chsType) := 
  { f of isCPMap U V f}.

Notation "''CP' ( S , T )" := (cpType S T) : type_scope.
Notation "''CP' ( S )" := ('CP(S,S)) : type_scope.
Notation "''CP'" := ('CP(_,_)) (only parsing) : type_scope.
Module CPMapExports.
#[deprecated(since="mathcomp 2.0.0", note="Use CPMap.clone instead.")]
Notation "[ 'CP' 'of' f 'as' g ]" := (CPMap.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use CPMap.clone instead.")]
Notation "[ 'CP' 'of' f ]" := (CPMap.clone _ _ f _) : form_scope.
End CPMapExports.
HB.export CPMapExports.

(* quantum operation - complete positive trace nonincreasing *)
HB.mixin Record CPMap_isTNMap (U V : chsType) f of @CPMap U V f :=
  { is_tnmap : f \is tnmap}.

#[short(type="qoType")]
HB.structure Definition QOperation (U V : chsType) := 
  { f of @CPMap U V f & CPMap_isTNMap U V f}.

Notation cptnType := qoType (only parsing).
Notation "''QO' ( S , T )" := (qoType S T) : type_scope.
Notation "''QO' ( S )" := ('QO(S,S)) : type_scope.
Notation "''QO'" := ('QO(_,_)) (only parsing) : type_scope.
Module QOperationExports.
#[deprecated(since="mathcomp 2.0.0", note="Use QOperation.clone instead.")]
Notation "[ 'QO' 'of' f 'as' g ]" := (QOperation.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use QOperation.clone instead.")]
Notation "[ 'QO' 'of' f ]" := (QOperation.clone _ _ f _) : form_scope.
End QOperationExports.
HB.export QOperationExports.

(* quantum operation - complete positive trace preserving *)
HB.mixin Record QOperation_isTPMap (U V : chsType) f of @QOperation U V f :=
  { is_tpmap : f \is tpmap}.

#[short(type="qcType")]
HB.structure Definition QChannel (U V : chsType) := 
  { f of @QOperation U V f & QOperation_isTPMap U V f}.

Notation cptpType := qcType (only parsing).
Notation "''QC' ( S , T )" := (qcType S T) : type_scope.
Notation "''QC' ( S )" := ('QC(S,S)) : type_scope.
Notation "''QC'" := ('QC(_,_)) (only parsing) : type_scope.
Module QChannelExports.
#[deprecated(since="mathcomp 2.0.0", note="Use QChannel.clone instead.")]
Notation "[ 'QC' 'of' f 'as' g ]" := (QChannel.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use QChannel.clone instead.")]
Notation "[ 'QC' 'of' f ]" := (QChannel.clone _ _ f _) : form_scope.
End QChannelExports.
HB.export QChannelExports.

(* dual of quantum operation, E(I) <= I *)
HB.mixin Record CPMap_isDTNMap (U V : chsType) f of @CPMap U V f :=
  { is_dualtn : f^*o \is tnmap}.

#[short(type="dualqoType")]
HB.structure Definition DualQO (U V : chsType) := 
  { f of @CPMap U V f & CPMap_isDTNMap U V f}.

Notation "''DQO' ( S , T )" := (dualqoType S T) : type_scope.
Notation "''DQO' ( S )" := ('DQO(S,S)) : type_scope.
Notation "''DQO'" := ('DQO(_,_)) (only parsing) : type_scope.
Module DualQOExports.
#[deprecated(since="mathcomp 2.0.0", note="Use DualQO.clone instead.")]
Notation "[ 'DQO' 'of' f 'as' g ]" := (DualQO.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use DualQO.clone instead.")]
Notation "[ 'DQO' 'of' f ]" := (DualQO.clone _ _ f _) : form_scope.
End DualQOExports.
HB.export DualQOExports.

(* unital map - complete positive and unital, i.e., E(I) = I *)
HB.mixin Record DualQO_isUnitalMap (U V : chsType) f of @DualQO U V f :=
  { is_dualtp : f^*o \is tpmap}.

#[short(type="quType")]
HB.structure Definition QUnital (U V : chsType) := 
  { f of @DualQO U V f & DualQO_isUnitalMap U V f}.

Notation "''QU' ( S , T )" := (quType S T) : type_scope.
Notation "''QU' ( S )" := ('QU(S,S)) : type_scope.
Notation "''QU'" := ('QU(_,_)) (only parsing) : type_scope.
Module QUnitalExports.
#[deprecated(since="mathcomp 2.0.0", note="Use QUnital.clone instead.")]
Notation "[ 'QU' 'of' f 'as' g ]" := (QUnital.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use QUnital.clone instead.")]
Notation "[ 'QU' 'of' f ]" := (QUnital.clone _ _ f _) : form_scope.
End QUnitalExports.
HB.export QUnitalExports.

(* factories *)
HB.factory Record isQOperation (U V : chsType) (f : 'SO(U,V)) := {
  is_cptn : f \is cptn;
}.
HB.builders Context U V f of isQOperation U V f.
  HB.instance Definition _ := isCPMap.Build U V f (cptn_cpmap is_cptn).
  HB.instance Definition _ := CPMap_isTNMap.Build U V f (cptn_tnmap is_cptn).
HB.end.

HB.factory Record isQChannel (U V : chsType) (f : 'SO(U,V)) := {
  is_cptp : f \is cptp;
}.
HB.builders Context U V f of isQChannel U V f.
  HB.instance Definition _ := isQOperation.Build U V f (cptp_cptn is_cptp).
  HB.instance Definition _ := QOperation_isTPMap.Build U V f (cptp_tpmap is_cptp).
HB.end.

HB.factory Record isDualQO (U V : chsType) (f : 'SO(U,V)) := {
  is_cptn : f^*o \is cptn;
}.
HB.builders Context U V f of isDualQO U V f.
  HB.instance Definition _ := isCPMap.Build U V f (dualso_cpP (cptn_cpmap is_cptn)).
  HB.instance Definition _ := CPMap_isDTNMap.Build U V f (cptn_tnmap is_cptn).
HB.end.

HB.factory Record isQUnital (U V : chsType) (f : 'SO(U,V)) := {
  is_cptp : f^*o \is cptp;
}.
HB.builders Context U V f of isQUnital U V f.
  HB.instance Definition _ := isDualQO.Build U V f (cptp_cptn is_cptp).
  HB.instance Definition _ := DualQO_isUnitalMap.Build U V f (cptp_tpmap is_cptp).
HB.end.

HB.factory Record CPMap_isQChannel (U V : chsType) f of @CPMap U V f := {
  is_tpmap : f \is tpmap;
}.
HB.builders Context U V f of CPMap_isQChannel U V f.
  HB.instance Definition _ := CPMap_isTNMap.Build U V f (tpmap_tn is_tpmap).
  HB.instance Definition _ := QOperation_isTPMap.Build U V f is_tpmap.
HB.end.

HB.factory Record CPMap_isQUnital (U V : chsType) f of @CPMap U V f := {
  is_dualtp : f^*o \is tpmap;
}.
HB.builders Context U V f of CPMap_isQUnital U V f.
  HB.instance Definition _ := CPMap_isDTNMap.Build U V f (tpmap_tn is_dualtp).
  HB.instance Definition _ := DualQO_isUnitalMap.Build U V f is_dualtp.
HB.end.

Section SOBuild.
Variable (U V : chsType) (f : 'SO(U,V)).

Definition CPMap_Build (H : f \is cpmap) :=
  CPMap.Pack (CPMap.Class (isCPMap.Axioms_ V f H)).
Definition QOperation_Build (H : f \is cptn) :=
  QOperation.Pack (QOperation.Class (CPMap_isTNMap.Axioms_ f 
    (isCPMap.Axioms_ V f (cptn_cpmap H))  (cptn_tnmap H)) ).
Definition QChannel_Build (H : f \is cptp) :=
  QChannel.Pack (QChannel.Class (QOperation_isTPMap.Axioms_ _ (CPMap_isTNMap.Axioms_ f 
  (isCPMap.Axioms_ V f (cptp_cpmap H))  (cptn_tnmap (cptp_cptn H))) (cptp_tpmap H) ) ).
Definition DualQO_Build (H : f^*o \is cptn) :=
  DualQO.Pack (DualQO.Class (CPMap_isDTNMap.Axioms_ f (isCPMap.Axioms_ 
  V f (dualso_cpP (cptn_cpmap H))) (cptn_tnmap H))).
Definition QUnital_Build (H : f^*o \is cptp) :=
  QUnital.Pack (QUnital.Class (DualQO_isUnitalMap.Axioms_ _
  (CPMap_isDTNMap.Axioms_ f (isCPMap.Axioms_ V f (dualso_cpP (cptp_cpmap H)))
  (cptn_tnmap (cptp_cptn H))) (cptp_tpmap H))).

Lemma CPMap_BuildE (cp : f \is cpmap) : f = CPMap_Build cp.
Proof. by []. Qed.
Lemma QOperation_BuildE (qo : f \is cptn) : f = QOperation_Build qo.
Proof. by []. Qed.
Lemma QChannel_BuildE (qc : f \is cptp) : f = QChannel_Build qc.
Proof. by []. Qed.
Lemma DualQO_BuildE (qo : f^*o \is cptn) : f = DualQO_Build qo.
Proof. by []. Qed.
Lemma QUnital_BuildE (qc : f^*o \is cptp) : f = QUnital_Build qc.
Proof. by []. Qed.
End SOBuild.

(* subtype *)
(* we define all types as a subtype of lfun instead of their hierarchy *)
Program Definition cpmap_subType (U V : chsType) := 
  @isSub.Build 'SO(U,V) (fun f => f \is cpmap) (cpType U V) 
  (@CPMap.sort U V) (fun (x : 'SO(U,V)) (H : x \is cpmap) => 
  CPMap_Build H) _ (fun _ _ => erefl).
Next Obligation.
move=>U V f X u; move: (@is_cpmap _ _ u) (X _ (@is_cpmap _ _ u)).
by case: u=>/= u [[Pu1]] Pu2; rewrite (eq_irrelevance Pu1 Pu2).
Qed.
HB.instance Definition _ (U V : chsType) := @cpmap_subType U V.
HB.instance Definition _ (U V : chsType) := [Equality of (cpType U V) by <:].
HB.instance Definition _ (U V : chsType) := [Choice of (cpType U V) by <:].

Program Definition qoperation_subType (U V : chsType) := 
  @isSub.Build 'SO(U,V) (fun f => f \is cptn) (qoType U V) 
  (@QOperation.sort U V) (fun (x : 'SO(U,V)) (H : x \is cptn) => 
  QOperation_Build H) _ (fun _ _ => erefl).
Next Obligation.
move=>U V f X u; move: (@is_tnmap _ _ u) (@is_cpmap _ _ u)=>P1 P2.
move: (X _ (cpmap_tnmap_cptn P2 P1)); case: u P1 P2=>/= u [[Pu1]] [Pu2] Pu3 Pu4.
by rewrite /QOperation_Build (eq_irrelevance (cptn_cpmap _) Pu1) 
  (eq_irrelevance (cptn_tnmap _) Pu2).
Qed.
HB.instance Definition _ (U V : chsType) := @qoperation_subType U V.
HB.instance Definition _ (U V : chsType) := [Equality of (qoType U V) by <:].
HB.instance Definition _ (U V : chsType) := [Choice of (qoType U V) by <:].

Program Definition qchannel_subType (U V : chsType) := 
  @isSub.Build 'SO(U,V) (fun f => f \is cptp) (qcType U V) 
  (@QChannel.sort U V) (fun (x : 'SO(U,V)) (H : x \is cptp) => 
  QChannel_Build H) _ (fun _ _ => erefl).
Next Obligation.
move=>U V f X u; move: (@is_tpmap _ _ u) (@is_cpmap _ _ u)=>P1 P2.
move: (X _ (cpmap_tpmap_cptp P2 P1));
case: u P1 P2=>/= u [[Pu1]] [Pu2] [Pu3] Pu4 Pu5.
by rewrite /QChannel_Build (eq_irrelevance (cptp_cpmap _) Pu1) 
  (eq_irrelevance (cptn_tnmap _) Pu2) (eq_irrelevance (cptp_tpmap _) Pu3).
Qed.
HB.instance Definition _ (U V : chsType) := @qchannel_subType U V.
HB.instance Definition _ (U V : chsType) := [Equality of (qcType U V) by <:].
HB.instance Definition _ (U V : chsType) := [Choice of (qcType U V) by <:].

Program Definition dualqo_subType (U V : chsType) := 
  @isSub.Build 'SO(U,V) (fun f => f^*o \is cptn) (dualqoType U V) 
  (@DualQO.sort U V) (fun (x : 'SO(U,V)) (H : x^*o \is cptn) => 
  DualQO_Build H) _ (fun _ _ => erefl).
Next Obligation.
move=>U V f X u; move: (@is_cpmap _ _ u) (@is_dualtn _ _ u).
rewrite -dualso_cpE=>P1 P2.
move: (X _ (cpmap_tnmap_cptn P1 P2)); case: u P1 P2=>/= u [[Pu1]] [Pu2] Pu3 Pu4.
by rewrite /DualQO_Build (eq_irrelevance (dualso_cpP _) Pu1) 
  (eq_irrelevance (cptn_tnmap _) Pu2).
Qed.
HB.instance Definition _ (U V : chsType) := @dualqo_subType U V.
HB.instance Definition _ (U V : chsType) := [Equality of (dualqoType U V) by <:].
HB.instance Definition _ (U V : chsType) := [Choice of (dualqoType U V) by <:].

Program Definition qunital_subType (U V : chsType) := 
  @isSub.Build 'SO(U,V) (fun f => f^*o \is cptp) (quType U V) 
  (@QUnital.sort U V) (fun (x : 'SO(U,V)) (H : x^*o \is cptp) => 
  QUnital_Build H) _ (fun _ _ => erefl).
Next Obligation.
move=>U V f X u; move: (@is_cpmap _ _ u) (@is_dualtp _ _ u).
rewrite -dualso_cpE=>P1 P2.
move: (X _ (cpmap_tpmap_cptp P1 P2)); case: u P1 P2=>/= u [[Pu1]] [Pu2] [Pu3] Pu4 Pu5.
by rewrite /QUnital_Build (eq_irrelevance (dualso_cpP  _) Pu1) 
  (eq_irrelevance (cptn_tnmap _) Pu2) (eq_irrelevance (cptp_tpmap _) Pu3).
Qed.
HB.instance Definition _ (U V : chsType) := @qunital_subType U V.
HB.instance Definition _ (U V : chsType) := [Equality of (quType U V) by <:].
HB.instance Definition _ (U V : chsType) := [Choice of (quType U V) by <:].

(* HB.instance Definition _ (U V : chsType) :=
  [SubChoice_isSubPOrder of 'CP(U,V) by <: with ring_display]. *)
HB.instance Definition _ (U V : chsType) :=
  [SubChoice_isSubPOrder of 'QO(U,V) by <: with ring_display].
(* HB.instance Definition _ (U V : chsType) := 
  [SubChoice_isSubPOrder of 'QC(V) by <: with ring_display]. *)

(* operator sum representation *)
HB.lock Definition opsuml (U V : chsType) (x : 'SO(U,V)) k :=
  @choi2opsuml U V (so2choi  x) k.
HB.lock Definition opsumr (U V : chsType) (x : 'SO(U,V)) k :=
  @choi2opsumr U V (so2choi  x) k.
Notation krausop := opsuml.
Arguments opsuml {U V} x.
Arguments opsumr {U V} x.

Section OpSumRep.
Variable (U V : chsType).

Lemma opsumK (E : 'SO(U,V)) : opsumso (opsuml E) (opsumr E) = E.
Proof. by rewrite opsuml.unlock opsumr.unlock opsumso2choiK. Qed.

Lemma opsum_eq (E : 'SO(U,V)) : E \is cpmap -> opsuml E = opsumr E.
Proof. by rewrite qualifE=>/choi2opsum_eq; rewrite opsuml.unlock opsumr.unlock. Qed.

Lemma opsumE (E : 'SO(U,V)) x : 
  E x = \sum_i ((opsuml E i) \o x \o (opsumr E i)^A).
Proof. by rewrite -{1}[E]opsumK opsumsoE. Qed.

Lemma krausopK (x : 'CP(U,V)) :
  krausso (krausop x) = x.
Proof. by rewrite -[RHS]opsumK -opsum_eq ?is_cpmap. Qed.

Lemma krausE (E : 'CP(U,V)) x :
  E x = \sum_i ((krausop E i) \o x \o (krausop E i)^A).
Proof. by rewrite -[in LHS]krausopK kraussoE. Qed.

End OpSumRep.

(* We here introduce the induced norm of superoperators *)

Import numFieldTopology.Exports numFieldNormedType.Exports ExtNumTopology.

Lemma divf_ave_le_max2 (T : numFieldType) (a1 a2 b1 b2 : T) :
  a1 \is Num.real -> a2 \is Num.real ->
  0 < b1 -> 0 < b2 ->
    (a1 + a2) / (b1 + b2) <= maxr (a1/b1) (a2/b2).
Proof.
move=>Pa1 Pa2 Pb1 Pb2.
have: b1 * a2 >=< b2 * a1.
by rewrite comparablerE realB// realM// gtr0_real.
rewrite comparable_le_max; 
  first by rewrite comparablerE realB// realM// realV gtr0_real.
move=>/orP[] P; apply/orP. left. 2: right.
all: rewrite ler_pdivrMr ?addr_gt0// -mulrA mulrC 
  -mulrA ler_pdivlMl// mulrDr mulrDl ?lerD2r ?lerD2l//.
Qed.

Lemma divf_ave_le_max (T : numFieldType) (I : eqType) (r : seq I)
                      (P : pred I) (F G : I -> T) :
  (forall i, P i -> F i \is Num.real) -> (forall i, P i -> G i > 0) ->
    (\sum_(i <- r | P i) F i) / (\sum_(i <- r | P i) G i) 
      <= \big[maxr/0]_(i <- r | P i) (F i / G i).
Proof.
move=>P1 P2; elim: r=>[|a l IH]; first by rewrite !big_nil mul0r.
rewrite !big_cons; case E: (P a)=>//.
case PE: (0 < \sum_(j <- l | P j) G j).
apply: (le_trans (divf_ave_le_max2 _ _ _ _))=>//.
by apply/P1. by apply/sum_real=>i; apply: P1. by apply/P2. by apply/ler_max2l.
have: (0 <= \sum_(j <- l | P j) G j) by apply sumr_ge0=>i /P2/ltW.
rewrite le_eqVlt PE orbF eq_sym=>/eqP P3.
have ->: \sum_(j <- l | P j) F j = 0.
move: P3; clear -P2; elim: l=>[|a l IH]; first by rewrite !big_nil.
rewrite !big_cons; case E: (P a)=>// /eqP; rewrite addrC addr_eq0=>/eqP P1.
have P3: G a <= 0 by rewrite -oppr_ge0 -P1; apply sumr_ge0=>i/P2/ltW.
by move: (lt_le_trans (P2 _ E) P3); rewrite ltxx.
rewrite P3 !addr0 comparable_le_max ?lexx//; apply/real_comparable.
2: apply/bigmax_real=>// b Pb.
all: rewrite realM// ?realV. 
1,3: by apply/P1. all: by apply/gtr0_real/P2.
Qed.

Section SchfnormCompact.
Variable (U : chsType).

Lemma compact_schfnorm_le p (y : C) : compact [set x : 'End(U) | schfnorm p x <= y].
Proof.
have ->: ([set A : 'End(U) | \S_p| A | <= y] = 
         mx2h @` [set A | schnorm p A <= y])%classic.
    apply/seteqP; split=>x/=; rewrite schfnorm.unlock.
    by move=>?; exists (h2mx x)=>//; rewrite h2mxK.
  by move=>[?]/[swap]<-; rewrite mx2hK.
apply/continuous_compact.
  apply/continuous_subspaceT/mx2h_continuous.
apply/compact_mnorm_le.
Qed.

Lemma compact_schfnorm_sphere p (y : C) : compact [set x : 'End(U) | schfnorm p x = y].
Proof.
have ->: ([set A : 'End(U) | \S_p| A | = y] = 
         mx2h @` [set A | schnorm p A = y])%classic.
  apply/seteqP; split=>x/=; rewrite schfnorm.unlock.
    by move=>?; exists (h2mx x)=>//; rewrite h2mxK.
  by move=>[? <- <-]; rewrite mx2hK.
apply/continuous_compact.
  apply/continuous_subspaceT/mx2h_continuous.
apply/compact_mnorm_sphere.
Qed.
End SchfnormCompact.

HB.lock
Definition ipqsonorm p q (U V : chsType) (E : 'SO(U,V)) :=
  (sup ([set x | exists A, \S_p| E A | / \S_q| A | = x%:C]))%:C.

HB.lock
Definition ipqsonormH p q (U V : chsType) (E : 'SO(U,V)) :=
  (sup ([set x | exists A : 'FH, \S_p| E A | / \S_q| A | = x%:C]))%:C.

Section InducedSONorm.

Implicit Type (p q r : R) (U V W : chsType).

Lemma ipqsonorm_plt1E p q : 
  p < 1 -> @ipqsonorm p q = ipqsonorm 0 q.
Proof. by move=>Pp; rewrite ipqsonorm.unlock (schfnorm_plt1E Pp). Qed.

Lemma ipqsonorm_qlt1E p q : 
  q < 1 -> @ipqsonorm p q = ipqsonorm p 0.
Proof. by move=>Pq; rewrite ipqsonorm.unlock (schfnorm_plt1E Pq). Qed.

Lemma ipqsonorm_pqlt1E p q : 
  p < 1 -> q < 1 -> @ipqsonorm p q = ipqsonorm 0 0.
Proof. by move=>Pp Pq; rewrite ipqsonorm_plt1E// ipqsonorm_qlt1E. Qed.

Lemma ipqsonorm_set_has_sup p q U V (E : 'SO(U,V)) :
  has_sup ([set x | exists A, \S_p| E A | / \S_q| A | = x%:C]).
Proof.
split; first by exists 0=>/=; exists 0; rewrite schfnorm0 invr0 mulr0.
exists (c2r (\sum_i \S_p|opsuml E i| * \S_p|opsumr E i|)) => x /= [A Px].
rewrite -(@ler_r2c _ C) {1}/r2c/= -Px c2rK.
  by rewrite realE ?sumr_ge0// =>? _; apply/mulr_ge0.
have [/eqP -> |] := boolP (A == 0).
  by rewrite normv0 invr0 mulr0 sumr_ge0// =>? _; apply/mulr_ge0.
rewrite -(schfnorm_gt0 q)=>Pq.
rewrite ler_pdivrMr// opsumE mulr_suml.
apply/(le_trans (ler_schfnorm_sum p _ _ _))/ler_sum=>i _.
rewrite mulrAC; apply/(le_trans (schfnormM _ _ _)).
rewrite schfnorm_adj ler_wpM2r//; apply/(le_trans (schfnormMl _ _ _)).
by rewrite ler_wpM2l// opfnorm_le_schf.
Qed.

Lemma ipqsonorm_ge0 p q U V (E : 'SO(U,V)) :
  0 <= ipqsonorm p q E.
Proof.
rewrite ipqsonorm.unlock lec0R.
apply: (sup_upper_bound (ipqsonorm_set_has_sup p q E))=>/=.
by exists 0; rewrite normv0 invr0 mulr0.
Qed.

#[local] Hint Extern 0 (is_true (0 <= ipqsonorm _ _ _)) => apply: ipqsonorm_ge0 : core.

Lemma ipqsonormPV p q U V (E : 'SO(U,V)) (x : 'End(U)) :
  \S_p| E x | / \S_q| x | <= ipqsonorm p q E.
Proof.
rewrite ipqsonorm.unlock -[leLHS]c2rK ?ger0_real ?divr_ge0// ler_r2c.
apply: (sup_upper_bound (ipqsonorm_set_has_sup p q E))=>/=.
by exists x; rewrite c2rK// ?ger0_real// divr_ge0.
Qed.

Lemma ipqsonormP p q U V (E : 'SO(U,V)) x :
  \S_p| E x | <= ipqsonorm p q E * \S_q| x |.
Proof.
have [/eqP -> |] := boolP (x == 0).
  by rewrite linear0 !normv0 mulr0.
rewrite -(schfnorm_gt0 q)=>Pq.
by rewrite -ler_pdivrMr// ipqsonormPV.
Qed.

Definition ipsonormPV p U V E x := @ipqsonormPV p 1 U V E x.
Definition ipsonormP p U V E x := @ipqsonormP p 1 U V E x.

Lemma ipqsonorm_exist p q U V (E : 'SO(U,V)) :
  exists x : 'End(U), \S_p| E x | / \S_q| x | = ipqsonorm p q E.
Proof.
rewrite ipqsonorm.unlock.
set S := (0 |` [set x : R | exists A, \S_q| A | = 1 /\ \S_p| E A | = x%:C])%classic.
have P0 : S = [set x | exists A : 'End(U), \S_p| E A | / \S_q| A | = x%:C]%classic.
  apply/seteqP; split=>[x[/=->|[A[PA1 PA2]]]|x[A PA]].
    by exists 0; rewrite normv0 invr0 mulr0.
    by exists A; rewrite PA1 PA2 divr1.
  have [/eqP PA0|] := boolP (A == 0).
    by left=>/=; move: PA=>/esym/eqP; rewrite PA0 normv0 invr0 mulr0 realc_eq0=>/eqP.
  rewrite -(schfnorm_gt0 q)=>Pq.
  right=>/=; exists (\S_q|A|^-1 *: A); split.
    by rewrite normvZ ger0_norm ?invr_ge0// mulVf// gt_eqF.
  by rewrite linearZ/= normvZ ger0_norm ?invr_ge0// mulrC.
rewrite -P0.
suff P1 : compact S.
have P2 : (S !=set0)%classic by exists 0; left.
move: (compact_max P1 P2)=>[x Px1 Px2].
have : sup S = x.
  apply/le_anti/andP; split.
  apply/sup_least_ubound=>//; rewrite P0; apply/ipqsonorm_set_has_sup.
  apply/sup_upper_bound=>//; rewrite P0; apply/ipqsonorm_set_has_sup.
move: Px1; rewrite /S/==>[[->->|[v [Pv1 Pv2] ->]]].
  by exists 0; rewrite normv0 invr0 mulr0.
  by exists v; rewrite Pv1 divr1.
apply/compactU; first by apply/compact_set1.
rewrite (_ : mkset _ = c2r @`((@schfnorm p V V) @` ((fun A => E A) @` 
  [set A : 'End(U) | \S_q| A | = 1])))%classic.
  apply/seteqP; split=>x/=.
    move=>[A [PA1 PA2]]; exists x%:C; last by rewrite r2cK.
    by exists (E A)=>//; exists A.
  by move=>[y [z [A PA] <- <- <-]]; exists A; rewrite ?c2rK// ger0_real.
apply/continuous_compact.
  apply/continuous_subspaceT/c2r_continuous.
apply/continuous_compact.
  apply/continuous_subspaceT/schfnorm_continuous.
apply/continuous_compact.
  apply/continuous_subspaceT/linear_continuous.
apply/compact_schfnorm_sphere.
Qed.

Lemma ipqsonorm_triangle p q U V (E F : 'SO(U,V)) :
  ipqsonorm p q (E + F) <= ipqsonorm p q E + ipqsonorm p q F.
Proof.
move: (ipqsonorm_exist p q (E + F))=>[v <-].
apply: (le_trans _ (lerD (ipqsonormPV _ _ E v) (ipqsonormPV _ _ F v))).
by rewrite -mulrDl ler_wpM2r// ?invr_ge0// soE schfnorm_triangle.
Qed.

Lemma ipqsonorm0_eq0 p q U V (E : 'SO(U,V)) :
  ipqsonorm p q E = 0 -> E = 0.
Proof.
move=>P; apply/superopP=>x; rewrite soE; apply/(@schfnorm0_eq0 p)/le_anti/andP.
by split=>//; apply/(le_trans (ipqsonormP p q _ _)); rewrite P mul0r.
Qed.

Lemma ipqsonormZ p q U V a (E : 'SO(U,V)) : 
  ipqsonorm p q (a *: E) = `|a| * ipqsonorm p q E.
Proof.
apply/le_anti/andP; split.
  move: (ipqsonorm_exist p q (a *: E))=>[v <-].
  by rewrite soE schfnormZ -mulrA ler_wpM2l// ipqsonormPV.
move: (ipqsonorm_exist p q E)=>[v <-].
by rewrite mulrA -schfnormZ -scale_soE ipqsonormPV.
Qed.

HB.instance Definition _ p q U V := isVNorm.Build C 'SO(U,V) (@ipqsonorm p q U V)
  (@ipqsonorm_triangle p q U V) (@ipqsonorm0_eq0 p q U V) (@ipqsonormZ p q U V).

Section Inherited.
Variable (p q : R) (U V : chsType).

Definition ipqsonorm0         := @normv0        C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm0P        := @normv0P       C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_eq0      := @normv_eq0     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonormMn        := @normvMn       C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonormN         := @normvN        C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_nneg     := @normv_nneg    C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_real     := @normv_real    C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_gt0      := @normv_gt0     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ler_ipqsonormB     := @lev_normB     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ler_ipqsodistD     := @lev_distD     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsodistC         := @distvC        C 'SO(U,V) (@ipqsonorm p q U V).
Definition lerB_ipqsonormD    := @levB_normD    C 'SO(U,V) (@ipqsonorm p q U V).
Definition lerB_ipqsodist     := @levB_dist     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ler_dist_ipqsodist := @lev_dist_dist C 'SO(U,V) (@ipqsonorm p q U V).
Definition ler_ipqsonorm_sum  := @normv_sum     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_id       := @normv_id      C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_le0      := @normv_le0     C 'SO(U,V) (@ipqsonorm p q U V).
Definition ipqsonorm_lt0      := @normv_lt0     C 'SO(U,V) (@ipqsonorm p q U V).

End Inherited.

Lemma ipqsonormH_plt1E p q : 
  p < 1 -> @ipqsonormH p q = ipqsonormH 0 q.
Proof. by move=>Pp; rewrite ipqsonormH.unlock (schfnorm_plt1E Pp). Qed.

Lemma ipqsonormH_qlt1E p q : 
  q < 1 -> @ipqsonormH p q = ipqsonormH p 0.
Proof. by move=>Pq; rewrite ipqsonormH.unlock (schfnorm_plt1E Pq). Qed.

Lemma ipqsonormH_pqlt1E p q : 
  p < 1 -> q < 1 -> @ipqsonormH p q = ipqsonormH 0 0.
Proof. by move=>Pp Pq; rewrite ipqsonormH_plt1E// ipqsonormH_qlt1E. Qed.

Lemma ipqsonormH_set_has_sup p q U V (E : 'SO(U,V)) :
  has_sup ([set x | exists A : 'FH, \S_p| E A | / \S_q| A | = x%:C]).
Proof.
split; first by exists 0=>/=; exists 0%:VF; rewrite schfnorm0 invr0 mulr0.
exists (c2r (\sum_i \S_p|opsuml E i| * \S_p|opsumr E i|)) => x /= [A Px].
rewrite -(@ler_r2c _ C) {1}/r2c/= -Px c2rK.
  by rewrite realE ?sumr_ge0// =>? _; apply/mulr_ge0.
have [/eqP -> |] := boolP (A == 0%:VF).
  by rewrite normv0 invr0 mulr0 sumr_ge0// =>? _; apply/mulr_ge0.
rewrite -(schfnorm_gt0 q)=>Pq.
rewrite ler_pdivrMr// opsumE mulr_suml.
apply/(le_trans (ler_schfnorm_sum p _ _ _))/ler_sum=>i _.
rewrite mulrAC; apply/(le_trans (schfnormM _ _ _)).
rewrite schfnorm_adj ler_wpM2r//; apply/(le_trans (schfnormMl _ _ _)).
by rewrite ler_wpM2l// opfnorm_le_schf.
Qed.

Lemma ipqsonormH_ge0 p q U V (E : 'SO(U,V)) :
  0 <= ipqsonormH p q E.
Proof.
rewrite ipqsonormH.unlock lec0R.
apply: (sup_upper_bound (ipqsonormH_set_has_sup p q E))=>/=.
by exists 0%:VF; rewrite normv0 invr0 mulr0.
Qed.

#[local] Hint Extern 0 (is_true (0 <= ipqsonormH _ _ _)) => apply: ipqsonormH_ge0 : core.

Lemma ipqsonormHPV p q U V (E : 'SO(U,V)) (x : 'FH(U)) :
  \S_p| E x | / \S_q| x | <= ipqsonormH p q E.
Proof.
rewrite ipqsonormH.unlock -[leLHS]c2rK ?ger0_real ?divr_ge0// ler_r2c.
apply: (sup_upper_bound (ipqsonormH_set_has_sup p q E))=>/=.
by exists x; rewrite c2rK// ?ger0_real// divr_ge0.
Qed.

Lemma ipqsonormHP p q U V (E : 'SO(U,V)) (x : 'FH) :
  \S_p| E x | <= ipqsonormH p q E * \S_q| x |.
Proof.
have [/eqP -> |] := boolP (x == 0%:VF).
  by rewrite linear0 !normv0 mulr0.
rewrite -(schfnorm_gt0 q)=>Pq.
by rewrite -ler_pdivrMr// ipqsonormHPV.
Qed.

Definition ipsonormHPV p U V E x := @ipqsonormHPV p 1 U V E x.
Definition ipsonormHP p U V E x := @ipqsonormHP p 1 U V E x.

Lemma ipqsonormH_exist p q U V (E : 'SO(U,V)) :
  exists x : 'FH(U), \S_p| E x | / \S_q| x | = ipqsonormH p q E.
Proof.
rewrite ipqsonormH.unlock.
set S := (0 |` [set x : R | exists A : 'FH, \S_q| A | = 1 /\ \S_p| E A | = x%:C])%classic.
have P0 : S = [set x | exists A : 'FH(U), \S_p| E A | / \S_q| A | = x%:C]%classic.
  apply/seteqP; split=>[x[/=->|[A[PA1 PA2]]]|x[A PA]].
    by exists 0%:VF; rewrite normv0 invr0 mulr0.
    by exists A; rewrite PA1 PA2 divr1.
  have [/eqP PA0|] := boolP (A == 0%:VF).
    by left=>/=; move: PA=>/esym/eqP; rewrite PA0 normv0 invr0 mulr0 realc_eq0=>/eqP.
  rewrite -(schfnorm_gt0 q)=>Pq; right=>/=.
  pose A' := \S_q|A|^-1 *: A%:VF.
  have PA' : A' \is hermlf by apply/hermlfP; 
    rewrite /A' linearZ/= conj_Creal ?ger0_real ?invr_ge0// hermf_adjE.
  exists (HermLf_Build PA')=>/=; split.
    by rewrite normvZ ger0_norm ?invr_ge0// mulVf// gt_eqF.
  by rewrite linearZ/= normvZ ger0_norm ?invr_ge0// mulrC.
rewrite -P0.
suff P1 : compact S.
have P2 : (S !=set0)%classic by exists 0; left.
move: (compact_max P1 P2)=>[x Px1 Px2].
have : sup S = x.
  apply/le_anti/andP; split.
  apply/sup_least_ubound=>//; rewrite P0; apply/ipqsonormH_set_has_sup.
  apply/sup_upper_bound=>//; rewrite P0; apply/ipqsonormH_set_has_sup.
move: Px1; rewrite /S/==>[[->->|[v [Pv1 Pv2] ->]]].
  by exists 0%:VF; rewrite normv0 invr0 mulr0.
  by exists v; rewrite Pv1 divr1.
apply/compactU; first by apply/compact_set1.
rewrite (_ : mkset _ = c2r @`((@schfnorm p V V) @` ((fun A => E A) @` 
  ([set A : 'End(U) | \S_q| A | = 1] `&` 
    [set A : 'End(U) | A <= \1] `&` [set A : 'End(U) | - \1 <= A]))))%classic.
  apply/seteqP; split=>x/=.
    move=>[A [PA1 PA2]]; exists x%:C; last by rewrite r2cK.
    exists (E A)=>//; exists A=>//; do ! split=>//.
    by move: (is_hermlf A)=>/(hermlf_ub q); rewrite PA1 scale1r.
    by move: (is_hermlf A)=>/(hermlf_lb q); rewrite PA1 scaleN1r.
  move=>[y [z [A [[PA1 _ PA2]] <- <- <-]]].
  have PA : A \is hermlf.
    apply/hermlfP; move: PA2; rewrite -subv_ge0 -psdlfE=>/psdlf_herm/hermlfP.
    by rewrite !opprK linearD/= adjf1=>/addIr.
  by exists (HermLf_Build PA)=>/=; rewrite PA1 c2rK// ger0_real.  
apply/continuous_compact.
  apply/continuous_subspaceT/c2r_continuous.
apply/continuous_compact.
  apply/continuous_subspaceT/schfnorm_continuous.
apply/continuous_compact.
  apply/continuous_subspaceT/linear_continuous.
apply/(subclosed_compact (B := [set A | \S_q| A | = 1])).
- do ! apply: closedI.
  apply: compact_closed=>//; apply/compact_schfnorm_sphere.
  apply/closed_lef.
  apply/closed_gef.
- apply/compact_schfnorm_sphere.
by move=>x /==>[][][].
Qed.

Lemma ipqsonormH_triangle p q U V (E F : 'SO(U,V)) :
  ipqsonormH p q (E + F) <= ipqsonormH p q E + ipqsonormH p q F.
Proof.
move: (ipqsonormH_exist p q (E + F))=>[v <-].
apply: (le_trans _ (lerD (ipqsonormHPV _ _ E v) (ipqsonormHPV _ _ F v))).
by rewrite -mulrDl ler_wpM2r// ?invr_ge0// soE schfnorm_triangle.
Qed.

Lemma ipqsonormH0_eq0 p q U V (E : 'SO(U,V)) :
  ipqsonormH p q E = 0 -> E = 0.
Proof.
move=>P; apply/so_psdP=>x /psdlf_herm Px; 
rewrite soE; apply/(@schfnorm0_eq0 p)/le_anti/andP.
by split=>//; apply/(le_trans (ipqsonormHP p q _ (HermLf_Build Px))); rewrite P mul0r.
Qed.

Lemma ipqsonormHZ p q U V a (E : 'SO(U,V)) : 
  ipqsonormH p q (a *: E) = `|a| * ipqsonormH p q E.
Proof.
apply/le_anti/andP; split.
  move: (ipqsonormH_exist p q (a *: E))=>[v <-].
  by rewrite soE schfnormZ -mulrA ler_wpM2l// ipqsonormHPV.
move: (ipqsonormH_exist p q E)=>[v <-].
by rewrite mulrA -schfnormZ -scale_soE ipqsonormHPV.
Qed.

HB.instance Definition _ p q U V := isVNorm.Build C 'SO(U,V) (@ipqsonormH p q U V)
  (@ipqsonormH_triangle p q U V) (@ipqsonormH0_eq0 p q U V) (@ipqsonormHZ p q U V).

Lemma ipqsonorm_geH p q U V (E : 'SO(U,V)) :
  ipqsonormH p q E <= ipqsonorm p q E.
Proof. by move: (ipqsonormH_exist p q E)=>[A <-]; apply/ipqsonormPV. Qed.

Lemma ipqsonorm_leH p q U V (E : 'SO(U,V)) :
  (ipqsonorm p q E) ^+2 <= ipqsonormH p q (krausso (opsuml E)) * 
                           ipqsonormH p q (krausso (opsumr E)).
Proof.
move: (ipqsonorm_exist p q E)=>[X <-]; rewrite expr_div_n.
suff Pr : forall r (r' : ecindexType r), \S_r| E X | ^+ 2 / \S_q| X | ^+ 2 <=
  ipqsonormH r q (krausso (krausop E)) * ipqsonormH r q (krausso (opsumr E)).
  have [Pp|Pp] := leP 1 p.
    by apply/(Pr p (econjugate_index Pp)).
  rewrite schfnorm_plt1E// ipqsonormH_plt1E//.
  by apply/(Pr 0 (conjugate_index_0 R)).
clear p=>p p'.
move: (schfnormV_existr p' (E X))=>[Y <-].
rewrite expr_div_n divcM1.
pose s (W : chsType) (Z : 'End(W)) i := svds_d (h2mx Z) 0 i : C.
pose u (W : chsType) (Z : 'End(W)) i := c2h (col i (svd_u (h2mx Z))).
pose v (W : chsType) (Z : 'End(W)) i := c2h (col i (svd_v (h2mx Z))).
pose ZL W Z := \sum_i s W Z i *: [> u W Z i ; u W Z i <].
pose ZR W Z := \sum_i s W Z i *: [> v W Z i ; v W Z i <].
have PL W Z r : \S_r| ZL W Z | = \S_r| Z |.
  rewrite schfnorm.unlock.
  have -> : h2mx (ZL W Z) = h2mx Z *m svd_v (h2mx Z) *m (svd_u (h2mx Z))^*t.
    rewrite {1}(svdsE (h2mx Z)) mulmxKtV// linear_sum/= mulmx_colrow.
    apply eq_bigr=>i _; rewrite col_diag_mul linearZ/= linearZl/=; f_equal.
    by rewrite h2mx_outp c2hK adj_col.
  by rewrite schnormUr// schnormUr.
have PR W Z r : \S_r| ZR W Z | = \S_r| Z |.
  rewrite schfnorm.unlock.
  have -> : h2mx (ZR W Z) = svd_v (h2mx Z) *m (svd_u (h2mx Z))^*t *m h2mx Z.
    rewrite {3}(svdsE (h2mx Z)) !mulmxA mulmxKtV// linear_sum/= mulmx_colrow.
    apply eq_bigr=>i _; rewrite col_diag_mul linearZ/= linearZl/=; f_equal.
    by rewrite h2mx_outp c2hK adj_col.
  by rewrite -mulmxA schnormUl// schnormUl.
have PLH W Z : ZL W Z \is psdlf.
  apply/psdlf_sum=>i _; apply/psdlfZ.
  by rewrite /s. by apply/is_psdlf.
have PRH W Z : ZR W Z \is psdlf.
  apply/psdlf_sum=>i _; apply/psdlfZ.
  by rewrite /s. by apply/is_psdlf.
have PE W Z : Z = \sum_i s W Z i *: [> u W Z i ; v W Z i <].
  apply/h2mx_inj; rewrite [LHS]svdsE linear_sum mulmx_colrow.
  apply eq_bigr=>i _; rewrite col_diag_mul /= linearZ/= linearZl/=; f_equal.
  by rewrite h2mx_outp !c2hK adj_col.
have [/eqP ->|] := boolP (X == 0).
  by rewrite normv0 expr0n/= mulr0 invr0 mulr0 mulr_ge0.
rewrite -(schfnorm_gt0 q)=>PX.
have [/eqP ->|] := boolP (Y == 0).
  by rewrite normv0 expr0n/= mul0r invr0 mulr0 mulr_ge0.
rewrite -(schfnorm_gt0 p')=>PY.
rewrite ler_pdivrMr ?mulr_gt0// {1}(PE _ Y) {1}(PE _ X) linear_sum linear_suml/=.
under eq_bigr do rewrite linear_sumr/=.
rewrite pair_big/=; under eq_bigr do rewrite opsumE linear_sumr.
rewrite pair_big/= linear_sum.
under eq_bigr do rewrite /= !(linearZl, linearZr)/= scalerA linearZ/=.
under eq_bigr do rewrite outp_compr -outp_comprV outp_comp linearZ/= outp_trlf.
under eq_bigr do rewrite -[s _ _ _ * s _ _ _]sqrtCK expr2 mulrACA.
apply: (le_trans (Cauchy_Schwarz_C _ _ _ _)).
rewrite -exprMn expr2 [leRHS]mulrACA ler_pM ?sumr_ge0//.
all: try by move=>i _; apply: exprn_ge0; exact: normr_ge0.
- apply/(le_trans (y := \S_p'|ZR V Y| * \S_p|krausso (krausop E) (ZL U X)|)).
    rewrite mulrC; apply/(le_trans _ (schfnormM_ge _ _ _)).
    rewrite kraussoE linear_suml linear_sum/= ger0_norm.
      rewrite sumr_ge0// =>i _; apply/trlfM_ge0.
      by apply/gef0_formfV; rewrite -psdlfE PLH.
      by rewrite -psdlfE PRH.
    rewrite pair_bigV/= exchange_big/= ler_sum// =>i _.
    rewrite /ZL linear_sumr/= linear_sum pair_bigV/= ler_sum// =>j _.
    rewrite !(linear_sumr, linear_suml, linear_sum)/= ler_sum// =>k _.
    rewrite normrM exprMn ger0_norm ?sqrtC_ge0 ?mulr_ge0 /s// sqrtCK.
    rewrite !(linearZr, linearZl, linearZ)/= mulrA ler_wpM2l ?mulr_ge0// normCK.
    by rewrite conj_dotp !outp_compr -outp_comprV outp_trlf outpE dotpZr mulrC.
  rewrite mulrCA PR ler_wpM2l// -[in leRHS]PL.
  apply (ipqsonormHP _ _ _ (PsdLf_Build (PLH _ X))).
- apply/(le_trans (y := \S_p'|ZL V Y| * \S_p|krausso (opsumr E) (ZR U X)|)).
    rewrite mulrC; apply/(le_trans _ (schfnormM_ge _ _ _)).
    rewrite kraussoE linear_suml linear_sum/= ger0_norm.
      rewrite sumr_ge0// =>i _; apply/trlfM_ge0.
      by apply/gef0_formfV; rewrite -psdlfE PRH.
      by rewrite -psdlfE PLH.
    rewrite pair_bigV/= exchange_big/= ler_sum// =>i _.
    rewrite /ZL linear_sumr/= linear_sum pair_bigV/= ler_sum// =>j _.
    rewrite !(linear_sumr, linear_suml, linear_sum)/= ler_sum// =>k _.
    rewrite normrM exprMn ger0_norm ?sqrtC_ge0 ?mulr_ge0 /s// sqrtCK.
    rewrite !(linearZr, linearZl, linearZ)/= mulrA ler_wpM2l ?mulr_ge0// normCK.
    by rewrite conj_dotp !outp_compr -outp_comprV outp_trlf outpE dotpZr mulrC.
  rewrite mulrCA PL ler_wpM2l// -[in leRHS]PR.
  apply (ipqsonormHP _ _ _ (PsdLf_Build (PRH _ X))).
Qed.

Lemma ipqsonorm_eqH p q U V (E : 'SO(U,V)) :
  E \is cpmap -> ipqsonorm p q E = ipqsonormH p q E.
Proof.
move=>PE; apply/le_anti/andP; split; last by apply/ipqsonorm_geH.
move: (ipqsonorm_leH p q E).
rewrite -(opsum_eq PE) (krausopK (CPMap_Build PE))/= -expr2.
by rewrite ler_pXn2r// ?nnegrE.
Qed.

Lemma ipsonorm_exist_out p U V (E : 'SO(U,V)) :
  exists (u v : U), \S_p| E [> u ; v <] | / \S_1| [> u ; v <] | = ipqsonorm p 1 E.
Proof.
move: (ipqsonorm_exist p 1 E)=>[x Px].
have: \S_p| E x | / \Tr| x | <= (\sum_i (`|csvdf_d x i| * 
  \S_p| E [> csvdf_v x i ; csvdf_u x i <] |)) / \Tr| x |.
  rewrite ler_wpM2r// ?invr_ge0//.
  rewrite {1}(csvdfE x) sumoutpE linear_sum/=; 
  apply/(le_trans (ler_schfnorm_sum _ _ _ _))/ler_sum=>i _.
  by rewrite linearZ/= schfnormZ.
rewrite Px {8}(csvdfE x) sumoutp_trfnorm=>P1.
pose F := fun i => ((`|csvdf_d x i| * 
  \S_p| E [> csvdf_v x i; csvdf_u x i <] |) / `|csvdf_d x i|).
have: ipqsonorm p 1 E <= \big[maxr/0]_i F i.
  apply/(le_trans P1)/divf_ave_le_max=>/= i _.
    by rewrite ger0_real// mulr_ge0.
  by rewrite gtr0_norm csvdf_d_gt0.
have [ | ] := boolP (\Rank x == 0%N).
  rewrite ranklf_eq0=>/eqP P2 _; move: Px; rewrite P2 trfnorm0 invr0 mulr0=><-.
  by exists 0; exists 0; rewrite outp0 trfnorm0 invr0 mulr0.
rewrite -lt0n=>Pr; pose i0 := widen_ord Pr ord0.
have: {in xpredT &, forall i j, F i >=< F j}.
  by move=>i j _ _; rewrite real_comparable// ger0_real// divr_ge0// mulr_ge0.
move=>/(comparable_arg_maxP (i0 := i0) isT)[] i _ Pi.
rewrite (bigmax_find i)// /F mulrAC mulfV ?gt_eqF// ?gtr0_norm ?csvdf_d_gt0// mul1r// => P2.
exists (csvdf_v x i); exists (csvdf_u x i).
apply/le_anti/andP; split; first by apply/ipqsonormPV.
by rewrite trfnorm_outp_ns divr1.
Qed.

Lemma ipsonormH_exist_out p U V (E : 'SO(U,V)) :
  exists (u : U), \S_p| E [> u ; u <] | / \S_1| [> u ; u <] | = ipqsonormH p 1 E.
Proof.
move: (ipqsonormH_exist p 1 E)=>[x Px].
have: \S_p| E x | / \Tr| x | <= (\sum_i (`|eigval x i| * 
  \S_p| E [> eigvec x i ; eigvec x i <] |)) / \Tr| x |.
  rewrite ler_wpM2r// ?invr_ge0//.
  rewrite {1}(eigE x) sumoutpE linear_sum/=; 
  apply/(le_trans (ler_schfnorm_sum _ _ _ _))/ler_sum=>i _.
  by rewrite linearZ/= schfnormZ.
rewrite Px {8}(eigE x) sumoutp_trfnorm=>P1.
pose F := fun i => ((`|eigval x i| * 
  \S_p| E [> eigvec x i; eigvec x i <] |) / `|eigval x i|).
have: ipqsonormH p 1 E <= \big[maxr/0]_i F i.
  apply/(le_trans P1)/divf_ave_le_max=>/= i _.
    by rewrite ger0_real// mulr_ge0.
  by rewrite normr_gt0 eigval_neq0.
have [ | ] := boolP (\Rank x == 0%N).
  rewrite ranklf_eq0=>/eqP P2 _; move: Px; rewrite P2 trfnorm0 invr0 mulr0=><-.
  by exists 0; rewrite outp0 trfnorm0 invr0 mulr0.
rewrite -lt0n=>Pr; pose i0 := widen_ord Pr ord0.
have: {in xpredT &, forall i j, F i >=< F j}.
  by move=>i j _ _; rewrite real_comparable// ger0_real// divr_ge0// mulr_ge0.
move=>/(comparable_arg_maxP (i0 := i0) isT)[] i _ Pi.
rewrite (bigmax_find i)// /F mulrAC mulfV ?mul1r// ?normr_eq0 ?eigval_neq0//.
exists (eigvec x i).
apply/le_anti/andP; split; first by apply/ipqsonormHPV.
by rewrite trfnorm_outp_ns divr1.
Qed.

Lemma ipsonorm_cp_exist_out p U V (E : 'SO(U,V)) : E \is cpmap ->
  exists (u : U), \S_p| E [> u ; u <] | / \S_1| [> u ; u <] | = ipqsonorm p 1 E.
Proof. move=>/ipqsonorm_eqH ->; exact: ipsonormH_exist_out. Qed.

Lemma ipqsonormM p q r U V W (E : 'SO(U,V)) (F : 'SO(W,U)) :
  ipqsonorm p q (E :o F) <= ipqsonorm p r E * ipqsonorm r q F.
Proof.
move: (ipqsonorm_exist p q (E :o F))=>[v <-].
have [/eqP ->| Pv] := boolP (\S_q| v | == 0).
  by rewrite invr0 mulr0 mulr_ge0.
rewrite soE ler_pdivrMr ?lt_def ?Pv//=.
by apply/(le_trans (ipqsonormP p r _ _)); rewrite -mulrA ler_wpM2l// ipqsonormP.
Qed.

End InducedSONorm.

Lemma ipqsonorm_swap p q U V W T (UV : U ⊗ V) (WT : W ⊗ T) 
  (VU : V ⊗ U) (TW : T ⊗ W) (E : 'SO(U,W)) (F : 'SO(V,T)) :
  ipqsonorm p q (E :⊗ F : 'SO(UV,WT)) = ipqsonorm p q (F :⊗ E : 'SO(VU,TW)).
Proof.
apply/le_anti/andP; split.
  move: (ipqsonorm_exist p q (E :⊗ F : 'SO(UV,WT)))=>[x <-].
  apply/(le_trans _ (ipqsonormPV _ _ _ (swapf \o x \o swapf))).
  by rewrite (tenso_apply_swap UV WT) !schfnorm_swap.
move: (ipqsonorm_exist p q (F :⊗ E : 'SO(VU,TW)))=>[x <-].
apply/(le_trans _ (ipqsonormPV _ _ _ (swapf \o x \o swapf))).
by rewrite (tenso_apply_swap VU TW) !schfnorm_swap.
Qed.

(* move to line 692 *)
Section TensorSOProperty.
Variable (U V W T : chsType) (UW : U ⊗ W) (VT : V ⊗ T).
Notation "E :⊗ F" := (tenso UW VT E F).

(* predicate *)
Lemma dualso_tens E F : (E :⊗ F)^*o = tenso _ _ E^*o F^*o.
Proof.
symmetry; apply/dualso_unique=>x y.
rewrite (onb_lfun2id (tenv_onbasis UW eb eb) x).
rewrite pair_big/= !(linear_sum, linear_suml, linear_sumr)/=;
apply eq_bigr=> [[[i1 i2] [j1 j2]]] _ /=; rewrite !(linearZ, linearZl)/=; f_equal.
rewrite (onb_lfun2id (tenv_onbasis _ eb eb) y).
rewrite pair_big/= !(linear_sum, linear_suml, linear_sumr)/=;
apply eq_bigr=> [[[k1 k2] [l1 l2]]] _ /=; rewrite !(linearZ, linearZr)/=; f_equal.
by rewrite /tenv_fun/= -!tenf_out !tenso_apply !tenf_comp !tenf_trlf !dualso_trlfE.
Qed.

Lemma cpmap_tens E F : E \is cpmap -> F \is cpmap -> E :⊗ F \is cpmap.
Proof.
rewrite -{2}[E]opsumK -{2}[F]opsumK =>/opsum_eq->/opsum_eq->.
by rewrite tenso_opsum; apply/(cpmap_so2choiP); exact: krausso2choi_psd.
Qed.

Lemma tpmap_tens E F : E \is tpmap -> F \is tpmap -> E :⊗ F \is tpmap.
Proof.
move=>/tpmapP PE /tpmapP PF.
apply/tpmapP=>x; rewrite (onb_lfun2id (tenv_onbasis UW eb eb) x).
rewrite pair_big/= !linear_sum; apply eq_bigr=> [[[i1 i2] [j1 j2]]] _ /=.
rewrite !linearZ/=; f_equal.
by rewrite /tenv_fun/= -tenf_out tenso_apply !tenf_trlf PE PF.
Qed.

Lemma cptp_tens E F : E \is cptp -> F \is cptp -> E :⊗ F \is cptp.
Proof.
move=>/cptpP[] ?? /cptpP[] ??.
by apply/cptpP; split; [apply/cpmap_tens | apply/tpmap_tens].
Qed.

Lemma cptn_tens E F : E \is cptn -> F \is cptn -> E :⊗ F \is cptn.
Proof.
move=>/cptnP[] PE1 PE2 /cptnP[] PF1 PF2; apply/cptnP; split.
  by apply/cpmap_tens.
move: PE2 PF2; rewrite -[E]opsumK -[F]opsumK (opsum_eq PE1) (opsum_eq PF1) tenso_opsum.
rewrite !krausso_tnE /trace_nincr -tenf11 =>P1 P2.
under eq_bigr do rewrite tenf_adj tenf_comp.
rewrite pair_bigV/=; under eq_bigr do rewrite -linear_sumr/=.
rewrite -linear_suml/=; apply/lev_pbreg2=>[||//|//];
by rewrite sumv_ge0=>[i _|//]; rewrite form_gef0.
Qed.

End TensorSOProperty.

Section StabilityInducedSONorm.
Implicit Type (U V W : chsType).

Lemma tenso1_formlf1 U V W T (UW : U ⊗ W) (VW : V ⊗ W) (UT : U ⊗ T) (VT : V ⊗ T)
  E x1 x2 y :
  (E :⊗ \:1 : 'SO(UT, VT)) ((\1 \⊗ x1) \o y \o (\1 \⊗ x2)) = 
    (\1 \⊗ x1) \o ((E :⊗ \:1 : 'SO(UW, VW)) y) \o (\1 \⊗ x2).
Proof.
rewrite [y](onb_lfun2 (tenv_onbasis _ eb eb) (tenv_onbasis _ eb eb)).
rewrite pair_big/= !(linear_sum, linear_suml, linear_sumr)/=.
apply eq_bigr=>[[]][i1 i2][j1 j2] _ /=.
rewrite !(linearZ, linearZl, linearZr)/=; f_equal.
rewrite /tenv_fun/= -tenf_out !tenf_comp !tenso_apply !tenf_comp.
by rewrite !comp_lfun1l !comp_lfun1r !soE.
Qed.

Lemma ipqsonorm_le_tensI p q U V (E : 'SO(U,V)) 
  (W : chsType) (UW : U ⊗ W) (VW : V ⊗ W) : 
  ipqsonorm p q E <= ipqsonorm p q (E :⊗ \:1 : 'SO(UW,VW)).
Proof.
move: (ipqsonorm_exist p q E)=>[x <-].
apply/(le_trans _ (ipqsonormPV _ _ _ (tenf x [> default_eb W; default_eb W<]))).
by rewrite tenso_apply !schfnorm_tens soE/= !schfnorm_outp ns_norm !mulr1.
Qed.

Lemma ipqsonorm_stable_le p q U V (E : 'SO(U,V)) W1 W2
  (UW1 : U ⊗ W1) (VW1 : V ⊗ W1) (UW2 : U ⊗ W2) (VW2 : V ⊗ W2) : 
  (dim W1 <= dim W2)%N ->
  ipqsonorm p q (E :⊗ \:1 : 'SO(UW1,VW1)) <= ipqsonorm p q (E :⊗ \:1 : 'SO(UW2,VW2)).
Proof.
move: (ipqsonorm_exist p q (E :⊗ \:1 : 'SO(UW1,VW1)))=>[x <-] PW.
pose y : 'End(UW2) := formlf (\1 \⊗ default_iso PW) x.
apply/(le_trans _ (ipqsonormPV _ _ _ y)).
rewrite /y formlfE tenf_adj adjf1 (tenso1_formlf1 VW1).
by rewrite schfnormUr schfnormUl schfnormUr schfnormUl.
Qed.

Lemma ipsonorm_stable_eq p U V (E : 'SO(U,V)) (UU : U ⊗ U) (VU : V ⊗ U)
  W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> 
  ipqsonorm p 1 (E :⊗ \:1 : 'SO(UU,VU)) = ipqsonorm p 1 (E :⊗ \:1 : 'SO(UW,VW)).
Proof.
move=>Puw; apply/le_anti/andP; split.
by apply/ipqsonorm_stable_le.
move: (ipsonorm_exist_out p (E :⊗ \:1 : 'SO(UW, VW)))=>[u [] v] <-.
have [/eqP->|/negPf Puv] := boolP (\Tr| [> u; v <] | == 0).
  by rewrite invr0 mulr0 ipqsonorm_ge0.
have Puv1 : 0 < \Tr| [> u; v <] |.
  by rewrite lt_neqAle eq_sym Puv/=; exact: normv_ge0.
rewrite ler_pdivrMr//.
have P1 (w : UW) : (schmidt_num w <= dim U)%N.
  by rewrite schmidt_numE ranklf_le_codom.
pose Uw w := sumoutp (fun => 1) (schmidt_v w) (fun i => eb (widen_ord (P1 w) i)).
have P4 w : (Uw w)^A \o (Uw w) = sumoutp (fun => 1) (schmidt_v w) (schmidt_v w).
  rewrite /Uw sumoutp_adj !sumoutpE linear_suml; apply eq_bigr=>i _.
  rewrite conjC1 scale1r/= linear_sumr/= (bigD1 i)//= big1=>[j /negPf nj|];
  rewrite !scale1r outp_comp onb_dot (inj_eq (@widen_ord_inj _ _ _)).
    by rewrite eq_sym nj scale0r.
  by rewrite eqxx scale1r addr0.
have P3 w : \Op| \1 \⊗ Uw w| <= 1.
  rewrite opfnorm_tens opfnorm1_cond.
  case: eqP=> _; rewrite ?mul0r// mul1r.
  apply/opfnorm_bound1; rewrite bound1lf_obsE.
  have -> : (Uw w)^A \o (Uw w) = sumoutp (fun => 1) (schmidt_v w) (schmidt_v w).
    rewrite /Uw sumoutp_adj !sumoutpE linear_suml; apply eq_bigr=>i _.
    rewrite conjC1 scale1r/= linear_sumr/= (bigD1 i)//= big1=>[j /negPf nj|];
    rewrite !scale1r outp_comp onb_dot (inj_eq (@widen_ord_inj _ _ _)).
      by rewrite eq_sym nj scale0r.
    by rewrite eqxx scale1r addr0.
  by rewrite sumoutp_obs// ?lexx ler01.  
have P2 w : (((\1 \⊗ (Uw w))^A : 'Hom(UU, _)) \o (\1 \⊗ (Uw w))) w = w.
  rewrite tenf_adj adjf1 tenf_comp comp_lfun1l {3 4}[w]schmidt_dec linear_sum/=.
  apply eq_bigr=>i _; rewrite linearZ/=; f_equal.
  by rewrite tenf_apply lfunE/= P4 sumoutp_apply scale1r.
rewrite -{1}[u]P2 -{1}[v]P2 !lfunE/= -outp_compl -outp_compr.
rewrite tenf_adj adjf1 (tenso1_formlf1 VU).
apply/(le_trans (schfnormMl _ _ _))/(le_trans (ler_piMr _ _))=>//.
apply/(le_trans (schfnormMr _ _ _))/(le_trans (ler_piMl _ _))=>//.
  by rewrite -opfnorm_adj tenf_adj adjfK adjf1.
apply/(le_trans (ipqsonormP _ 1 _ _))/(ler_pM (ipqsonorm_ge0 _ _ _))=>//.
rewrite -outp_compr.
apply/(le_trans (schfnormMr _ _ _))/(le_trans (ler_piMl _ _))=>//.
rewrite outp_comprV.
apply/(le_trans (schfnormMl _ _ _))/(le_trans (ler_piMr _ _))=>//.
by rewrite opfnorm_adj.
Qed.

Lemma ipqsonormH_le_tensI p q U V (E : 'SO(U,V)) 
  (W : chsType) (UW : U ⊗ W) (VW : V ⊗ W) : 
  ipqsonormH p q E <= ipqsonormH p q (E :⊗ \:1 : 'SO(UW,VW)).
Proof.
move: (ipqsonormH_exist p q E)=>[x <-].
apply/(le_trans _ (ipqsonormHPV _ _ _ (tenf x [> default_eb W; default_eb W<]))).
by rewrite tenso_apply !schfnorm_tens soE/= !schfnorm_outp ns_norm !mulr1.
Qed.

Lemma ipqsonormH_stable_le p q U V (E : 'SO(U,V)) W1 W2
  (UW1 : U ⊗ W1) (VW1 : V ⊗ W1) (UW2 : U ⊗ W2) (VW2 : V ⊗ W2) : 
  (dim W1 <= dim W2)%N ->
  ipqsonormH p q (E :⊗ \:1 : 'SO(UW1,VW1)) <= ipqsonormH p q (E :⊗ \:1 : 'SO(UW2,VW2)).
Proof.
move: (ipqsonormH_exist p q (E :⊗ \:1 : 'SO(UW1,VW1)))=>[x <-] PW.
pose y : 'End(UW2) := formlf (\1 \⊗ default_iso PW) x.
apply/(le_trans _ (ipqsonormHPV _ _ _ y)).
rewrite /y/= formlfE tenf_adj adjf1 (tenso1_formlf1 VW1).
by rewrite schfnormUr schfnormUl schfnormUr schfnormUl.
Qed.

Lemma ipsonormH_stable_eq p U V (E : 'SO(U,V)) (UU : U ⊗ U) (VU : V ⊗ U)
  W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> 
  ipqsonormH p 1 (E :⊗ \:1 : 'SO(UU,VU)) = ipqsonormH p 1 (E :⊗ \:1 : 'SO(UW,VW)).
Proof.
move=>Puw; apply/le_anti/andP; split.
by apply/ipqsonormH_stable_le.
move: (ipsonormH_exist_out p (E :⊗ \:1 : 'SO(UW, VW)))=>[u] <-.
have [/eqP->|/negPf Puv] := boolP (\Tr| [> u; u <] | == 0).
  by rewrite invr0 mulr0 ipqsonormH_ge0.
have Puv1 : 0 < \Tr| [> u; u <] |.
  by rewrite lt_neqAle eq_sym Puv/=; exact: normv_ge0.
rewrite ler_pdivrMr//.
have P1 : (schmidt_num u <= dim U)%N.
  by rewrite schmidt_numE ranklf_le_codom.
pose Uu := sumoutp (fun => 1) (schmidt_v u) (fun i => eb (widen_ord P1 i)).
have P4 : Uu^A \o Uu = sumoutp (fun => 1) (schmidt_v u) (schmidt_v u).
  rewrite /Uu sumoutp_adj !sumoutpE linear_suml; apply eq_bigr=>i _.
  rewrite conjC1 scale1r/= linear_sumr/= (bigD1 i)//= big1=>[j /negPf nj|];
  rewrite !scale1r outp_comp onb_dot (inj_eq (@widen_ord_inj _ _ _)).
    by rewrite eq_sym nj scale0r.
  by rewrite eqxx scale1r addr0.
have P3 : \Op| \1 \⊗ Uu| <= 1.
  move=>???; rewrite opfnorm_tens opfnorm1_cond.
  case: eqP=> _; rewrite ?mul0r// mul1r.
  apply/opfnorm_bound1; rewrite bound1lf_obsE.
  have -> : Uu^A \o Uu = sumoutp (fun => 1) (schmidt_v u) (schmidt_v u).
    rewrite /Uu sumoutp_adj !sumoutpE linear_suml; apply eq_bigr=>i _.
    rewrite conjC1 scale1r/= linear_sumr/= (bigD1 i)//= big1=>[j /negPf nj|];
    rewrite !scale1r outp_comp onb_dot (inj_eq (@widen_ord_inj _ _ _)).
      by rewrite eq_sym nj scale0r.
    by rewrite eqxx scale1r addr0.
  by rewrite sumoutp_obs// ?lexx ler01.  
have P2 : (((\1 \⊗ Uu)^A : 'Hom(UU, _)) \o (\1 \⊗ Uu)) u = u.
  rewrite tenf_adj adjf1 tenf_comp comp_lfun1l [u]schmidt_dec linear_sum/=.
  apply eq_bigr=>i _; rewrite linearZ/=; f_equal.
  by rewrite tenf_apply lfunE/= P4 sumoutp_apply scale1r.
rewrite -{1 2}[u]P2 !lfunE/= -outp_compl -outp_compr.
rewrite tenf_adj adjf1 (tenso1_formlf1 VU).
apply/(le_trans (schfnormMl _ _ _))/(le_trans (ler_piMr _ _))=>//.
apply/(le_trans (schfnormMr _ _ _))/(le_trans (ler_piMl _ _))=>//.
  by rewrite -opfnorm_adj tenf_adj adjfK adjf1.
apply/(le_trans (ipqsonormHP _ 1 _ _))/(ler_pM (ipqsonormH_ge0 _ _ _))=>//=.
rewrite -outp_compr.
apply/(le_trans (schfnormMr _ _ _))/(le_trans (ler_piMl _ _))=>//.
rewrite outp_comprV.
apply/(le_trans (schfnormMl _ _ _))/(le_trans (ler_piMr _ _))=>//.
by rewrite opfnorm_adj.
Qed.

End StabilityInducedSONorm.

(* Stabilized induced norms; the diamond norm uses trace norms on both sides. *)
HB.lock Definition stable_ipsonorm p (U V : chsType) (E : 'SO(U,V)) :=
  ipqsonorm p 1 (E :⊗ (\:1 : 'SO(U)) : 'SO(default_tchsType, default_tchsType)).

Notation diamond_norm := (stable_ipsonorm 1) (only parsing).
Notation "'\d|' E |" := (diamond_norm E) (format "\d|  E  |") : lfun_scope.

Section StableInducedSONorm.
Implicit Type (p : R) (U V W: chsType).

Lemma stable_ipsonorm_plt1E p : 
  p < 1 -> @stable_ipsonorm p = stable_ipsonorm 0.
Proof. by move=>Pp; rewrite stable_ipsonorm.unlock ipqsonorm_plt1E. Qed.

Lemma stable_ipsonorm_triangle p U V (E F : 'SO(U,V)) :
  stable_ipsonorm p (E + F) <= stable_ipsonorm p E + stable_ipsonorm p F.
Proof. by rewrite stable_ipsonorm.unlock tensoDl lev_normD. Qed.

Lemma stable_ipsonorm0_eq0 p U V (E : 'SO(U,V)) :
  stable_ipsonorm p E = 0 -> E = 0.
Proof.
rewrite stable_ipsonorm.unlock=>/ipqsonorm0_eq0/superopP P.
apply/superopP=>x; move: (P (x \⊗ x))=>/eqP.
by rewrite tenso_apply !soE tenf_eq0=>/orP[/eqP//|/eqP->]; rewrite linear0.
Qed.

Lemma stable_ipsonormZ p U V a (E : 'SO(U,V)) : 
  stable_ipsonorm p (a *: E) = `|a| * stable_ipsonorm p E.
Proof. by rewrite stable_ipsonorm.unlock tensoZl normvZ. Qed.

HB.instance Definition _ p U V := isVNorm.Build C 'SO(U,V) (@stable_ipsonorm p U V)
  (@stable_ipsonorm_triangle p U V) (@stable_ipsonorm0_eq0 p U V) (@stable_ipsonormZ p U V).

Section Inherited.
Variable (p : R) (U V : chsType).

Definition stable_ipsonorm0         := @normv0        C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm0P        := @normv0P       C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_eq0      := @normv_eq0     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonormMn        := @normvMn       C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonormN         := @normvN        C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_ge0      := @normv_ge0     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_nneg     := @normv_nneg    C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_real     := @normv_real    C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_gt0      := @normv_gt0     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition ler_stable_ipsonormB     := @lev_normB     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition ler_stable_ipsodistD     := @lev_distD     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsodistC         := @distvC        C 'SO(U,V) (@stable_ipsonorm p U V).
Definition lerB_stable_ipsonormD    := @levB_normD    C 'SO(U,V) (@stable_ipsonorm p U V).
Definition lerB_stable_ipsodist     := @levB_dist     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition ler_dist_stable_ipsodist := @lev_dist_dist C 'SO(U,V) (@stable_ipsonorm p U V).
Definition ler_stable_ipsonorm_sum  := @normv_sum     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_id       := @normv_id      C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_le0      := @normv_le0     C 'SO(U,V) (@stable_ipsonorm p U V).
Definition stable_ipsonorm_lt0      := @normv_lt0     C 'SO(U,V) (@stable_ipsonorm p U V).

End Inherited.

Lemma stable_ipsonorm_ge p U V (E : 'SO(U,V)) :
  ipqsonorm p 1 E <= stable_ipsonorm p E.
Proof.
rewrite stable_ipsonorm.unlock.
have [Pd|] := ltnP 0 (dim U).
  pose W := U.
  apply/(le_trans (ipqsonorm_le_tensI p 1 E (U ⊗d W) (V ⊗d W))).
  by apply/ipqsonorm_stable_le.
rewrite leqn0=>/eqP P; dim0E.
by rewrite tenso00 !ipqsonorm0.
Qed.

Lemma stable_ipsonorm_geT p U V W (E : 'SO(U,V)) (UW : U ⊗ W) (VW : V ⊗ W) :
  ipqsonorm p 1 (E :⊗ \:1 : 'SO(UW,VW)) <= stable_ipsonorm p E.
Proof.
rewrite stable_ipsonorm.unlock.
have [Pd|Pd] := ltnP (dim W) (dim U).
  by apply/ipqsonorm_stable_le/ltnW.
by rewrite -(ipsonorm_stable_eq _ _ default_tchsType default_tchsType).
Qed.

Lemma stable_ipsonorm_eq p U V W (E : 'SO(U,V)) (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N ->
    ipqsonorm p 1 (E :⊗ \:1 : 'SO(UW,VW)) = stable_ipsonorm p E.
Proof.
move=>PW; rewrite stable_ipsonorm.unlock; symmetry.
by apply/ipsonorm_stable_eq.
Qed.

Lemma stable_ipsonormPV p U V (E : 'SO(U,V)) (x : 'End(U)) :
  \S_p| E x | / \S_1| x | <= stable_ipsonorm p E.
Proof. by apply/(le_trans (ipqsonormPV _ _ _ _))/stable_ipsonorm_ge. Qed.

Lemma stable_ipsonormP p U V (E : 'SO(U,V)) x :
  \S_p| E x | <= stable_ipsonorm p E * \S_1| x |.
Proof.
apply/(le_trans (ipqsonormP _ 1 _ _))/ler_wpM2r=>//.
by apply/stable_ipsonorm_ge.
Qed.

Lemma stable_ipsonormTPV p U V W (E : 'SO(U,V))
  (UW : U ⊗ W) (VW : V ⊗ W) (x : 'End(UW)) :
  \S_p| (E :⊗ \:1 : 'SO(UW,VW)) x| / \S_1| x | <= stable_ipsonorm p E.
Proof. by apply/(le_trans (ipqsonormPV _ _ _ _))/stable_ipsonorm_geT. Qed. 

Lemma stable_ipsonormTP p U V W (E : 'SO(U,V)) 
  (UW : U ⊗ W) (VW : V ⊗ W) (x : 'End(UW)) :
  \S_p| (E :⊗ \:1 : 'SO(UW,VW)) x | <= stable_ipsonorm p E * \S_1| x |.
Proof. 
apply/(le_trans (ipqsonormP _ 1 _ _))/ler_wpM2r=>//.
by apply/stable_ipsonorm_geT.
Qed.

Lemma stable_ipsonorm_existT p U V (E : 'SO(U,V)) W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> exists x : 'End(UW), 
    \S_p| (E :⊗ \:1 : 'SO(UW,VW)) x | / \S_1| x | = stable_ipsonorm p E.
Proof.
move=>PW; move: (ipqsonorm_exist p 1 (E :⊗ \:1 : 'SO(UW, VW)))=>[x Px].
by exists x; rewrite Px; apply stable_ipsonorm_eq.
Qed.
Definition stable_ipsonorm_exist p U V E UU VU
  := @stable_ipsonorm_existT p U V E U UU VU (leqnn _). 

Lemma stable_ipsonorm_exist_outT p U V (E : 'SO(U,V)) W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> exists (u v : UW), 
    \S_p| (E :⊗ \:1 : 'SO(UW,VW)) [> u ; v <] | / \S_1| [> u ; v <] | 
      = stable_ipsonorm p E.
Proof.
move=>PW; move: (ipsonorm_exist_out p (E :⊗ \:1 : 'SO(UW, VW)))=>[x [y Pxy]].
by exists x; exists y; rewrite Pxy; apply stable_ipsonorm_eq.
Qed.
Definition stable_ipsonorm_exist_out p U V E UU VU
  := @stable_ipsonorm_exist_outT p U V E U UU VU (leqnn _). 

Lemma stable_ipsonorm_cp_existT p U V (E : 'SO(U,V)) W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> E \is cpmap -> exists x : 'FH(UW), 
    \S_p| (E :⊗ \:1 : 'SO(UW,VW)) x | / \S_1| x | = stable_ipsonorm p E.
Proof.
move=>PW PE; rewrite -(stable_ipsonorm_eq _ _ UW VW PW) ipqsonorm_eqH.
  apply/cpmap_tens=>//; 
  by apply/(cpmapP_min (W ⊗d W) (W ⊗d W))=>x; rewrite tenso11 soE.
move: (ipqsonormH_exist p 1 (E :⊗ \:1 : 'SO(UW, VW)))=>[x Px].
by exists x; rewrite Px.
Qed.
Definition stable_ipsonorm_cp_exist p U V E UU VU
  := @stable_ipsonorm_cp_existT p U V E U UU VU (leqnn _). 

Lemma stable_ipsonorm_cp_exist_outT p U V (E : 'SO(U,V)) W (UW : U ⊗ W) (VW : V ⊗ W) :
  (dim U <= dim W)%N -> E \is cpmap -> exists (u : UW), 
    \S_p| (E :⊗ \:1 : 'SO(UW,VW)) [> u ; u <] | / \S_1| [> u ; u <] | 
      = stable_ipsonorm p E.
Proof.
move=>PW PE; rewrite -(stable_ipsonorm_eq _ _ UW VW PW) ipqsonorm_eqH.
  apply/cpmap_tens=>//; 
  by apply/(cpmapP_min (W ⊗d W) (W ⊗d W))=>x; rewrite tenso11 soE.
move: (ipsonormH_exist_out p (E :⊗ \:1 : 'SO(UW, VW)))=>[x Px].
by exists x; rewrite Px.
Qed.
Definition stable_ipsonorm_cp_exist_out p U V E UU VU
  := @stable_ipsonorm_cp_exist_outT p U V E U UU VU (leqnn _).

End StableInducedSONorm.
