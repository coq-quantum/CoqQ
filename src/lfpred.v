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
  hermitian tensor2.
Import Order.TTheory GRing.Theory Num.Theory Num.Def MxLownerOrder.
Import VectorInternalTheory numFieldTopology.Exports numFieldNormedType.Exports.

(**md**************************************************************************)
(* # Predicates, norms and order on linear maps                               *)
(*                                                                            *)
(* Quantum predicates, structured linear maps, norms, measurements and        *)
(* spectral decompositions. Unless specified otherwise, U and V are chsType   *)
(* spaces.                                                                    *)
(*                                                                            *)
(* ## Basic operations                                                        *)
(*                                                                            *)
(*              cplmt P, P^⟂ == \1 - P; also defined on hermitianType.        *)
(*                formlf f A == f \o A \o f^A; also defined on hermitianType. *)
(*                                                                            *)
(* ## Endomorphism predicates                                                 *)
(*                                                                            *)
(*                  normallf == normal: f \o f^A = f^A \o f.                  *)
(*                    hermlf == Hermitian: f^A = f.                           *)
(*                     psdlf == positive-semidefinite.                        *)
(*                     obslf == observable: psdlf and f ⊑ \1.                 *)
(*                     denlf == partial density operator: psdlf and \Tr f <=  *)
(*                              1.                                            *)
(*                    den1lf == density operator: psdlf and \Tr f = 1.        *)
(*                    projlf == orthogonal projector: f \o f = f and f^A = f. *)
(*                   proj1lf == rank-one projector: projlf and \Rank f = 1.   *)
(*                 unitarylf == unitary: f^A \o f = \1.                       *)
(*                                                                            *)
(* ## Predicates on maps U -> V                                               *)
(*                                                                            *)
(*                  bound1lf == contraction.                                  *)
(*                     isolf == isometry: f^A \o f = \1.                      *)
(*                    isovlf == coisometry: f \o f^A = \1.                    *)
(*                    gisolf == global isometry: f^A \o f = \1 and f \o f^A = *)
(*                              \1.                                           *)
(*                                                                            *)
(* ## Structured linear maps                                                  *)
(*                                                                            *)
(*     normalfType U, 'FN(U) == normal maps. The HB class is NormalLf.        *)
(*       hermfType U, 'FH(U) == Hermitian maps. The HB class is HermLf.       *)
(*        psdfType U, 'F+(U) == positive-semidefinite maps. The HB class is   *)
(*                              PsdLf.                                        *)
(*        obsfType U, 'FO(U) == observables. The HB class is ObsLf.           *)
(*        denfType U, 'FD(U) == partial density operators. The HB class is    *)
(*                              DenLf.                                        *)
(*      den1fType U, 'FD1(U) == density operators. The HB class is Den1Lf.    *)
(*       projfType U, 'FP(U) == orthogonal projectors. The HB class is        *)
(*                              ProjLf.                                       *)
(*     proj1fType U, 'FP1(U) == rank-one projectors. The HB class is Proj1Lf. *)
(* bound1fType U V, 'FB1(U,V)                                                 *)
(*                           == contractions. The HB class is Bound1Lf.       *)
(*    isofType U V, 'FI(U,V) == isometries. The HB class is IsoLf.            *)
(*  isovfType U V, 'FIv(U,V) == coisometries. The HB class is IsovLf.         *)
(*  gisofType U V, 'FGI(U,V) == global isometries. The HB class is GisoLf.    *)
(*                    'FU(U) == unitary maps: the square GisoLf interface.    *)
(*                                                                            *)
(* ## Norms, topology and order                                               *)
(*                                                                            *)
(* ipqfnorm p q A, \I_(p,q)|A|                                                *)
(*                           == induced vector p-to-q norm, following the     *)
(*                              parameter order of ipqnorm.                   *)
(*     schfnorm p A, \S_p|A| == Schatten p-norm, with p = 0 denoting the      *)
(*                              spectral norm.                                *)
(*         opfnorm A, \Op|A| == spectral norm.                                *)
(*         trfnorm A, \Tr|A| == trace norm.                                   *)
(*         fbfnorm A, \Fb|A| == Frobenius norm.                               *)
(*                     f ⊑ g == (g - f) \is psdlf, the Loewner order.         *)
(*         HermitianTopology == trace-norm topology on linear maps, with      *)
(*                              closedness and continuity lemmas.             *)
(*                   LfunCPO == least upper bounds of increasing sequences in *)
(*                              'FD(U) and 'FO(U).                            *)
(*                                                                            *)
(* ## Measurements                                                            *)
(*                                                                            *)
(*             trace_nincr f == \sum_i (f i)^A \o f i ⊑ \1 for a finite       *)
(*                              operator family f.                            *)
(*             trace_presv f == \sum_i (f i)^A \o f i = \1.                   *)
(*                'TN(F;U,V) == trace-nonincreasing families. The HB class is *)
(*                              TraceNincr.                                   *)
(*                'QM(F;U,V) == trace-preserving measurement-operator         *)
(*                              families. The HB class is QMeasure.           *)
(*                dualqm f O == \sum_i (f i)^A \o O i \o f i.                 *)
(*             sumoutp l f g == the weighted sum of outer products of f i and *)
(*                              g i.                                          *)
(*                                                                            *)
(* ## Spectral decompositions                                                 *)
(*                                                                            *)
(*        eigenvec, eigenval == full spectral data; decomposition laws assume *)
(*                              normality.                                    *)
(*            eigvec, eigval == the rank-indexed nonzero part of the spectral *)
(*                              data.                                         *)
(* csvdf_u, csvdf_v, csvdf_d == rank-indexed compact singular-value data.     *)
(*            svdf_u, svdf_v == full orthonormal bases of left and right      *)
(*                              singular vectors.                             *)
(*                    svdf_d == full singular-value data for endomorphisms.   *)
(*                    svdf_f == singular values indexed by nat, extended by   *)
(*                              zero beyond the matrix dimensions.            *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*               ranklfM_min == Sylvester rank inequality: rank A + rank B -  *)
(*                              dim F <= rank (A \o B), with truncated        *)
(*                              natural subtraction.                          *)
(*          ranklf_Frobenius == Frobenius rank inequality: rank AB + rank BC  *)
(*                              <= rank B + rank ABC, for composable maps.    *)
(*      schfnorm_hoelder_gen == general Schatten Holder inequality when p,q   *)
(*                              >= 0, r = 0 or r >= 1, and 1/p + 1/q = 1/r;   *)
(*                              reciprocal 0 denotes infinity.                *)
(*         schfnorm_triangle == Schatten Minkowski inequality for p >= 1; the *)
(*                              spectral-norm triangle inequality for p < 1.  *)
(*                    eigenE == finite spectral theorem: a normal             *)
(*                              endomorphism is a weighted sum of orthogonal  *)
(*                              eigenvector projectors.                       *)
(*                    csvdfE == compact singular-value decomposition of any   *)
(*                              rectangular map; csvdf_u_ponb, csvdf_v_ponb   *)
(*                              and csvdf_d_gt0 give orthonormal factors and  *)
(*                              positive coefficients.                        *)
(*          schfnorm_hoelder == Schatten Holder inequality: the trace norm of *)
(*                              A \o B is at most the product of conjugate    *)
(*                              Schatten norms.                               *)
(*             schfnorm_tens == Schatten norms multiply under tensor products *)
(*                              of maps between canonical tensor spaces.      *)
(*                                                                            *)
(* The structured-map classes inherit their mathematical properties and       *)
(* coerce to the underlying linear maps. Measurement operators f i have       *)
(* effects (f i)^A \o f i; QMeasure requires their sum to be the identity.    *)
(*                                                                            *)
(* The Schatten norm uses the spectral norm for every p < 1, including p = 0  *)
(* for infinity; these cases are not Schatten quasi-norms.                    *)
(*                                                                            *)
(* References: Watrous, The Theory of Quantum Information, Sec. 1.1.3         *)
(* (spectral theorem and SVD); Robinson, The Frobenius Rank Inequality, in    *)
(* Linear Algebra Gems, p. 173; Carlen-Zhang (2022), Eq. (3.3) (general       *)
(* Schatten Holder).                                                          *)
(******************************************************************************)

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope fset_scope.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

Section LFunComplement.
Variable (U : hermitianType).

Definition cplmt (P : 'End(U)) := \1 - P.
Lemma cplmtE (P : 'End(U)) : \1 - P = cplmt P. Proof. by []. Qed.

Lemma cplmtK P : cplmt (cplmt P) = P.
Proof. by rewrite /cplmt opprB addrC addrNK. Qed.

Lemma cplmt1 : cplmt \1 = 0.
Proof. by rewrite /cplmt subrr. Qed.

Lemma cplmt0 : cplmt 0 = \1.
Proof. by rewrite -cplmt1 cplmtK. Qed.

Lemma cplmt_adj P : cplmt P^A = (cplmt P)^A.
Proof. by rewrite /cplmt linearB/= adjf1. Qed.

End LFunComplement.

Section CanonicalLFunComplement.
Variable (U : chsType).

Lemma cplmt_tr (P : 'End(U)) : cplmt (tr_lfun P) = tr_lfun (cplmt P).
Proof. by rewrite /cplmt linearB/= trf1. Qed.

Lemma cplmt_conj (P : 'End(U)) : cplmt (conj_lfun P) = conj_lfun (cplmt P).
Proof. by rewrite /cplmt linearB/= conjf1. Qed.

End CanonicalLFunComplement.

Arguments cplmt {U} P.
Notation "P '^⟂'" := (cplmt P) : lfun_scope.

HB.lock
Definition formlf (U V : hermitianType) (f : 'Hom(U,V)) (A : 'End(U)) :=
  f \o A \o f^A.
(* for isometry !! *)
(* to use different canonical route w.r.t. formso *)

Lemma formlf_comp (U V W : hermitianType) (f1 : 'Hom(U,V)) (f2 : 'Hom(W,U)) A :
  formlf f1 (formlf f2 A) = formlf (f1 \o f2) A.
Proof. by rewrite formlf.unlock adjf_comp !comp_lfunA. Qed.

Section LFunForm.
Variable (U V : hermitianType).

Lemma formlf_adj (f : 'Hom(U,V)) A :
  (formlf f A)^A = formlf f A^A.
Proof. by rewrite formlf.unlock !adjf_comp adjfK comp_lfunA. Qed.

Lemma formlf1E (N : 'Hom(U,V)) :
  formlf N \1 = N \o N^A.
Proof. by rewrite formlf.unlock comp_lfun1r. Qed.

Lemma formlf1EV (N : 'Hom(U,V)) :
  formlf N^A \1 = N^A \o N.
Proof. by rewrite formlf.unlock comp_lfun1r adjfK. Qed.

Lemma formlfE (N : 'Hom(U,V)) (A : 'End(U)) :
  formlf N A = N \o A \o N^A.
Proof. by rewrite formlf.unlock. Qed.
Lemma formlfEV (N : 'Hom(U,V)) (A : 'End(V)) :
  formlf N^A A = N^A \o A \o N.
Proof. by rewrite formlf.unlock adjfK. Qed.

Lemma formlf_linear (N : 'Hom(U,V)) : linear (@formlf U V N).
Proof. by move=>a u v; rewrite !formlfE linearPr/= linearPl. Qed.

HB.instance Definition _ (N : 'Hom(U,V)) :=
  GRing.isLinear.Build C 'End(U) 'End(V) *:%R (@formlf U V N) (formlf_linear N).

Lemma formlf_sum_diag (F : finType) (N : F -> 'Hom(U,V)) (A : 'End(U)) :
  (forall i j, i != j -> (N i) \o A \o (N j)^A = 0) ->
  formlf (\sum_i N i) A = \sum_i formlf (N i) A.
Proof.
move=>P1; rewrite formlfE adjf_sum !linear_sumr/=.
apply eq_bigr=>i _; rewrite !linear_suml/= (bigD1 i)//= big1=>[j /P1 //|];
by rewrite addr0 formlfE.
Qed.

End LFunForm.

Section LFunPred.
Context (V: chsType).

Definition normallf :=
  [qualify A : 'End(V) | h2mx A \is normalmx].
Fact normallf_key : pred_key normallf. Proof. by []. Qed.
Canonical normallf_keyed := KeyedQualifier normallf_key.

Definition hermlf :=
  [qualify A : 'End(V) | h2mx A \is hermmx].
Fact hermlf_key : pred_key hermlf. Proof. by []. Qed.
Canonical hermlf_keyed := KeyedQualifier hermlf_key.

Definition psdlf :=
  [qualify A : 'End(V) | h2mx A \is psdmx].
Fact psdlf_key : pred_key psdlf. Proof. by []. Qed.
Canonical psdlf_keyed := KeyedQualifier psdlf_key.

Definition denlf :=
  [qualify A : 'End(V) | h2mx A \is denmx].
Fact denlf_key : pred_key denlf. Proof. by []. Qed.
Canonical denlf_keyed := KeyedQualifier denlf_key.

Definition obslf :=
  [qualify A : 'End(V) | h2mx A \is obsmx].
Fact obslf_key : pred_key obslf. Proof. by []. Qed.
Canonical obslf_keyed := KeyedQualifier obslf_key.

Definition bound1lf (W : chsType) :=
  [qualify A : 'Hom(V,W) | (h2mx A)^*t *m h2mx A \is obsmx].
Fact bound1lf_key W : pred_key (bound1lf W). Proof. by []. Qed.
Canonical bound1lf_keyed W := KeyedQualifier (bound1lf_key W).

Definition isolf (W : chsType) :=
  [qualify A : 'Hom(V,W) | (h2mx A)^*t \is unitarymx].
Fact isolf_key W : pred_key (@isolf W). Proof. by []. Qed.
Canonical isolf_keyed W := KeyedQualifier (@isolf_key W).

Definition isovlf (W : chsType) :=
  [qualify A : 'Hom(V,W) | (h2mx A) \is unitarymx].
Fact isovlf_key W : pred_key (@isovlf W). Proof. by []. Qed.
Canonical isovlf_keyed W := KeyedQualifier (@isovlf_key W).

Definition gisolf (W : chsType) :=
  [qualify A : 'Hom(V,W) | ((h2mx A)^*t \is unitarymx) && (h2mx A \is unitarymx)].
Fact gisolf_key W : pred_key (@gisolf W). Proof. by []. Qed.
Canonical gisolf_keyed W := KeyedQualifier (@gisolf_key W).

(* Definition unitarylf :=
  [qualify A : 'End(V) | h2mx A \is unitarymx].
Fact unitarylf_key : pred_key unitarylf. Proof. by []. Qed.
Canonical unitarylf_keyed := KeyedQualifier unitarylf_key. *)

Definition den1lf :=
  [qualify A : 'End(V) | h2mx A \is den1mx].
Fact den1lf_key : pred_key den1lf. Proof. by []. Qed.
Canonical den1lf_keyed := KeyedQualifier den1lf_key.

Definition projlf :=
  [qualify A : 'End(V) | h2mx A \is projmx].
Fact projlf_key : pred_key projlf. Proof. by []. Qed.
Canonical projlf_keyed := KeyedQualifier projlf_key.

Definition proj1lf :=
  [qualify A : 'End(V) | h2mx A \is proj1mx].
Fact proj1lf_key : pred_key proj1lf. Proof. by []. Qed.
Canonical proj1lf_keyed := KeyedQualifier proj1lf_key.

Lemma hermlf_normal A : A \is hermlf -> A \is normallf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/hermmx_normal. Qed.

Lemma psdlf_herm A : A \is psdlf -> A \is hermlf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/psdmx_herm. Qed.
Lemma psdlf_normal A : A \is psdlf -> A \is normallf.
Proof. by move=>/psdlf_herm/hermlf_normal. Qed.

Lemma obslf_bound1 A : A \is obslf -> A \is (bound1lf _).
Proof.
rewrite [in X in X->_]qualifE [in X in _-> X]qualifE=>P1.
rewrite obsmx_psd_eq; apply/andP; split; first by apply: formV_psd.
move: {+}P1=>/obsmxP[]/hermmx_normal/eigen_dec {2 3}-> Pu.
rewrite !adjmxM adjmxK !mulmxA mulmxKtV ?eigen_unitarymx=>[//|//|].
move: (eigen_unitarymx (h2mx A))=>/unitarymxP; rewrite -adjmxE=><-.
rewrite mulmxACA -[X in X *m _ - _]mulmx1 -mulmxBl -mulmxBr -diag_const_mx.
rewrite diag_mx_adj diag_mx_dmul -linearB/=.
apply: nneg_form. apply/nnegmxP=>i j; rewrite !ord1 !mxE.
move: Pu=>/uintmxP=>/(_ 0 j)/andP[] P2 P3.
by rewrite nnegrE -normCKC subr_ge0 expr_le1// ger0_norm.
Qed.
Lemma obslf_psd A : A \is obslf -> A \is psdlf.
Proof. by rewrite [in X in X->_]qualifE [in X in _-> X]qualifE=>/obsmx_psd. Qed.
Lemma obslf_herm A : A \is obslf -> A \is hermlf.
Proof. by move=>/obslf_psd/psdlf_herm. Qed.
Lemma obslf_normal A : A \is obslf -> A \is normallf.
Proof. by move=>/obslf_herm/hermlf_normal. Qed.
Lemma psdlf_bound1lf_obs A : A \is psdlf -> A \is (bound1lf _) -> A \is obslf.
Proof.
rewrite [in X in X->_]qualifE [in X in _ -> X -> _]qualifE [in X in _ -> _ -> X]qualifE.
move=>P1 P2. apply/obsmxP; split. by apply/psdmx_herm/P1.
move: P2=>/obsmxP[] _.
move: (erefl ((h2mx A)^*t *m h2mx A)).
move: {+}P1=>/psdmx_herm/hermmx_normal/eigen_dec{1 2}->.
rewrite !adjmxM !mulmxA mulmxKtV ?eigen_unitarymx=>[//|//|].
rewrite mulmxACA diag_mx_adj diag_mx_dmul.
have P3: (eigenmx (h2mx A))^*t \is unitarymx by rewrite trmxC_unitary eigen_unitarymx.
move=>/(spectral_unique P3)[s <-]/uintmxP/(_ 0) Pj.
apply/uintmxP=>i j; rewrite ord1.
move: (Pj (s^-1 j)%g); rewrite !mxE permKV -normCKC expr_le1// =>/andP[] _.
move: P1=>/psdmxP[] _/nnegmxP/(_ 0 j); rewrite nnegrE=>P1.
by rewrite P1/= ger0_norm.
Qed.

Lemma denlf_obs A : A \is denlf -> A \is obslf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/denmx_obs. Qed.
Lemma denlf_psd A : A \is denlf -> A \is psdlf.
Proof. by move=>/denlf_obs/obslf_psd. Qed.
Lemma denlf_herm A : A \is denlf -> A \is hermlf.
Proof. by move=>/denlf_psd/psdlf_herm. Qed.
Lemma denlf_normal A : A \is denlf -> A \is normallf.
Proof. by move=>/denlf_herm/hermlf_normal. Qed.
Lemma denlf_bound1 A : A \is denlf -> A \is (bound1lf _).
Proof. by move=>/denlf_obs/obslf_bound1. Qed.

Lemma den1lf_den A : A \is den1lf -> A \is denlf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/den1mx_den. Qed.
Lemma den1lf_psd A : A \is den1lf -> A \is psdlf.
Proof. by move=>/den1lf_den/denlf_psd. Qed.
Lemma den1lf_obs A : A \is den1lf -> A \is obslf.
Proof. by move=>/den1lf_den/denlf_obs. Qed.
Lemma den1lf_herm A : A \is den1lf -> A \is hermlf.
Proof. by move=>/den1lf_den/denlf_herm. Qed.
Lemma den1lf_normal A : A \is den1lf -> A \is normallf.
Proof. by move=>/den1lf_herm/hermlf_normal. Qed.
Lemma den1lf_bound1 A : A \is den1lf -> A \is (bound1lf _).
Proof. by move=>/den1lf_obs/obslf_bound1. Qed.

Lemma projlf_obs A : A \is projlf -> A \is obslf.
Proof. by rewrite [in X in X->_]qualifE [in X in _-> X]qualifE=>/projmx_obs. Qed.
Lemma projlf_psd A : A \is projlf -> A \is psdlf.
Proof. by move=>/projlf_obs/obslf_psd. Qed.
Lemma projlf_herm A : A \is projlf -> A \is hermlf.
Proof. by move=>/projlf_obs/obslf_herm. Qed.
Lemma projlf_normal A : A \is projlf -> A \is normallf.
Proof. by move=>/projlf_herm/hermlf_normal. Qed.
Lemma projlf_bound1 A : A \is projlf -> A \is (bound1lf _).
Proof. by move=>/projlf_obs/obslf_bound1. Qed.

Lemma proj1lf_den1 A : A \is proj1lf -> A \is den1lf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/proj1mx_den1. Qed.
Lemma proj1lf_proj A : A \is proj1lf ->  A \is projlf.
Proof. by rewrite qualifE [in X in _-> X]qualifE=>/proj1mx_proj. Qed.
Lemma proj1lf_den A : A \is proj1lf -> A \is denlf.
Proof. by move=>/proj1lf_den1/den1lf_den. Qed.
Lemma proj1lf_psd A : A \is proj1lf -> A \is psdlf.
Proof. by move=>/proj1lf_den/denlf_psd. Qed.
Lemma proj1lf_obs A : A \is proj1lf -> A \is obslf.
Proof. by move=>/proj1lf_den/denlf_obs. Qed.
Lemma proj1lf_herm A : A \is proj1lf -> A \is hermlf.
Proof. by move=>/proj1lf_den/denlf_herm. Qed.
Lemma proj1lf_normal A : A \is proj1lf -> A \is normallf.
Proof. by move=>/proj1lf_herm/hermlf_normal. Qed.
Lemma proj1lf_bound1 A : A \is proj1lf -> A \is (bound1lf _).
Proof. by move=>/proj1lf_obs/obslf_bound1. Qed.

Lemma isolf_bound1 (W : chsType) B : B \is isolf W -> B \is bound1lf W.
Proof.
rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE.
by move=>/unitarymxP; rewrite -adjmxE adjmxK=>->; rewrite obsmx1.
Qed.
Lemma isolf_normal A : A \is isolf V -> A \is normallf.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE
trmxC_unitary=>/unitarymx_normal.
Qed.
Lemma isolf_giso A : A \is isolf V -> A \is gisolf V.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE
trmxC_unitary=>->.
Qed.

Lemma isovlf_bound1 (W : chsType) B : B \is isovlf W -> B \is bound1lf W.
Proof.
rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE=>P.
apply/obsmx_dot=>u; apply/andP; split;
rewrite !mulmxA -adjmxM -mulmxA !dotV_l2norm ?exprn_ge0//.
rewrite lerXn2r// ?normv_nneg//.
apply/(le_trans (ipqnormP 2 2 _ _)); rewrite i2norm_unitary//.
by case: eqP; rewrite ?mul1r// mul0r.
Qed.
Lemma isovlf_normal A : A \is isovlf V -> A \is normallf.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE=>/unitarymx_normal.
Qed.
Lemma isovlf_giso A : A \is isovlf V -> A \is gisolf V.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE trmxC_unitary=>->.
Qed.

Lemma gisolf_iso (W : chsType) B : B \is gisolf W -> B \is isolf W.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE=>/andP[].
Qed.
Lemma gisolf_isov (W : chsType) B : B \is gisolf W -> B \is isovlf W.
Proof.
by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE=>/andP[].
Qed.
Lemma gisolf_bound1 (W : chsType) B : B \is gisolf W -> B \is bound1lf W.
Proof. by move=>/gisolf_iso/isolf_bound1. Qed.

Lemma isolf_isovlf_giso (W : chsType) B :
  B \is isolf W -> B \is isovlf W -> B \is gisolf W.
Proof. by rewrite ![B \is _]qualifE=>->->. Qed.

Lemma den1lf_projlf_proj1 A : A \is den1lf -> A \is projlf ->  A \is proj1lf.
Proof.
rewrite qualifE [in X in _-> X]qualifE=>/den1mxP[]P1 /eqP P2 P3.
by move: (projmx_tr P3)=>/esym/eqP; rewrite P2 pnatr_eq1=>P4;
rewrite qualifE; apply/proj1mxP.
Qed.

End LFunPred.

Arguments normallf {V}.
Arguments hermlf {V}.
Arguments psdlf {V}.
Arguments denlf {V}.
Arguments bound1lf {V W}.
Arguments obslf {V}.
Arguments isolf {V W}.
Arguments isovlf {V W}.
Arguments gisolf {V W}.
Arguments den1lf {V}.
Arguments projlf {V}.
Arguments proj1lf {V}.
Definition unitarylf {V : chsType} := @isolf V V.

Section LFunPredIso.
Variable (U : chsType).
Implicit Type (A : 'End(U)).

Lemma unitarylf_bound1 A : A \is unitarylf -> A \is bound1lf.
Proof. exact: isolf_bound1. Qed.

Lemma unitarylf_iso A : A \is unitarylf -> A \is isolf.
Proof. by []. Qed.

Lemma unitarylf_isov A : A \is unitarylf -> A \is isovlf.
Proof. by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE adjmx_unitary. Qed.

Lemma unitarylf_giso A : A \is unitarylf -> A \is gisolf.
Proof. exact: isolf_giso. Qed.

Lemma isolf_unitary A : A \is isolf -> A \is unitarylf.
Proof. by []. Qed.

Lemma isovlf_unitary A : A \is isovlf -> A \is unitarylf.
Proof. by rewrite [in X in X -> _]qualifE [in X in _-> X]qualifE adjmx_unitary. Qed.

Lemma isolf_le_dim (V : chsType) (A : 'Hom(U,V)) : 
  A \is isolf -> (dim U <= dim V)%N.
Proof. by rewrite qualifE=>/unitary_dim. Qed.

Lemma isovlf_le_dim (V : chsType) (A : 'Hom(U,V)) : 
  A \is isovlf -> (dim V <= dim U)%N.
Proof. by rewrite qualifE=>/unitary_dim. Qed.

Lemma gisolf_unitary A : A \is gisolf -> A \is unitarylf.
Proof. exact: gisolf_iso. Qed.

Lemma gisolf_eq_dim (V : chsType) (A : 'Hom(U,V)) : 
  A \is gisolf -> dim U = dim V.
Proof.
move=>P; apply/eqP; rewrite eqn_leq; apply/andP; split.
- exact: isolf_le_dim (gisolf_iso P).
- exact: isovlf_le_dim (gisolf_isov P).
Qed.

Lemma isolf_giso_dim (V : chsType) (A : 'Hom(U,V)) :
  A \is isolf -> dim U = dim V -> A \is gisolf.
Proof.
rewrite qualifE [in X in _ -> _ -> X]qualifE=>+ Pd.
set mA := h2mx A; move: mA; case: (dim V) / Pd => mA.
by rewrite trmxC_unitary=>->.
Qed.

Lemma isovlf_giso_dim (V : chsType) (A : 'Hom(U,V)) :
  A \is isovlf -> dim U = dim V -> A \is gisolf.
Proof.
rewrite qualifE [in X in _ -> _ -> X]qualifE=>+ Pd.
set mA := h2mx A; move: mA; case: (dim V) / Pd => mA.
by rewrite trmxC_unitary=>->.
Qed.

End LFunPredIso.

Section LFunRandComp.

Lemma ranklf_Ir {U V W : chsType} (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  B \is isovlf -> \Rank (A \o B) = \Rank A.
Proof. by rewrite qualifE !lfrankE h2mx_comp; exact: mxrank_mulmxU. Qed.

Lemma ranklf_Il {U V W : chsType} (A : 'Hom(U,V)) (B : 'Hom(V,W)) :
  B \is isolf -> \Rank (B \o A) = \Rank A.
Proof.
rewrite qualifE !lfrankE h2mx_comp -mxrank_adj adjmxM=>/mxrank_unitary P1.
by rewrite mxrankMfree ?mxrank_adj// /row_free P1.
Qed. 

Lemma rankUlf {U V : chsType} (A : 'Hom(U,V)) (B : 'End(V)) :
  B \is unitarylf -> \Rank (B \o A) = \Rank A.
Proof. by exact: ranklf_Il. Qed.

Lemma ranklfU {U V : chsType} (A : 'Hom(U,V)) (B : 'End(U)) :
  B \is unitarylf -> \Rank (A \o B) = \Rank A.
Proof. by move=>/unitarylf_isov; exact: ranklf_Ir. Qed.

End LFunRandComp.

(* lfun hierarchy *)
HB.mixin Record isNormalLf (V : chsType) (f : 'End(V)) :=
  { is_normallf : f \is normallf}.

#[short(type="normalfType")]
HB.structure Definition NormalLf (V : chsType) := 
  { f of isNormalLf V f}.

HB.mixin Record Normal_isHermLf (V : chsType) f of NormalLf V f :=
  { is_hermlf : f \is hermlf}.

#[short(type="hermfType")]
HB.structure Definition HermLf (V : chsType) := 
  { f of NormalLf V f & Normal_isHermLf V f}.

HB.mixin Record Herm_isPsdLf (V : chsType) f of HermLf V f :=
  { is_psdlf : f \is psdlf}.

#[short(type="psdfType")]
HB.structure Definition PsdLf (V : chsType) := 
  { f of HermLf V f & Herm_isPsdLf V f}.

HB.mixin Record isBound1Lf (U V : chsType) (f : 'Hom(U,V)) :=
  { is_bound1lf : f \is bound1lf}.

#[short(type="bound1fType")]
HB.structure Definition Bound1Lf (U V : chsType) := 
  { f of isBound1Lf U V f}.

#[short(type="obsfType")]
HB.structure Definition ObsLf (V : chsType) := 
  { f of PsdLf V f & @Bound1Lf V V f}.

HB.mixin Record Obs_isDenLf (V : chsType) f of ObsLf V f :=
  { is_denlf : f \is denlf}.

#[short(type="denfType")]
HB.structure Definition DenLf (V : chsType) := 
  { f of ObsLf V f & Obs_isDenLf V f}.

HB.mixin Record Den_isDen1Lf (V : chsType) f of DenLf V f :=
  { is_den1lf : f \is den1lf}.

#[short(type="den1fType")]
HB.structure Definition Den1Lf (V : chsType) := 
  { f of DenLf V f & Den_isDen1Lf V f}.

HB.mixin Record Obs_isProjLf (V : chsType) f of ObsLf V f :=
  { is_projlf : f \is projlf}.

#[short(type="projfType")]
HB.structure Definition ProjLf (V : chsType) := 
  { f of ObsLf V f & Obs_isProjLf V f}.

#[short(type="proj1fType")]
HB.structure Definition Proj1Lf (V : chsType) := 
  { f of ProjLf V f & Den1Lf V f}.

HB.mixin Record Bound1_isIsoLf (U V : chsType) f of @Bound1Lf U V f :=
  { is_isolf : f \is isolf}.

#[short(type="isofType")]
HB.structure Definition IsoLf (U V : chsType) := 
  { f of @Bound1Lf U V f & Bound1_isIsoLf U V f}.

HB.mixin Record Bound1_isIsovLf (U V : chsType) f of @Bound1Lf U V f :=
  { is_isovlf : f \is isovlf}.

#[short(type="isovfType")]
HB.structure Definition IsovLf (U V : chsType) := 
  { f of @Bound1Lf U V f & Bound1_isIsovLf U V f}.

(* HB.mixin Record Iso_isGisoLf (U V : chsType) f of @IsoLf U V f :=
  { is_gisolf : f \is gisolf}. *)

#[short(type="gisofType")]
HB.structure Definition GisoLf (U V : chsType) := 
  { f of @IsoLf U V f & @IsovLf U V f}.

#[non_forgetful_inheritance]
HB.instance Definition _ (U : chsType) (f : isofType U U) := 
  isNormalLf.Build U f (isolf_normal (@is_isolf _ _ f)).

#[non_forgetful_inheritance]
HB.instance Definition _ (U : chsType) (f : isovfType U U) := 
  isNormalLf.Build U f (isovlf_normal (@is_isovlf _ _ f)).

#[non_forgetful_inheritance]
HB.instance Definition _ (U : chsType) (f : gisofType U U) := 
  isNormalLf.Build U f (isolf_normal (@is_isolf _ _ f)).

(* factories *)
HB.factory Record isHermLf (U : chsType) (f : 'End(U)) := {
  is_hermlf : f \is hermlf;
}.
HB.builders Context U f of isHermLf U f.
  HB.instance Definition _ := isNormalLf.Build U f (hermlf_normal is_hermlf).
  HB.instance Definition _ := Normal_isHermLf.Build U f is_hermlf.
HB.end.

HB.factory Record isPsdLf (U : chsType) (f : 'End(U)) := {
  is_psdlf : f \is psdlf;
}.
HB.builders Context U f of isPsdLf U f.
  HB.instance Definition _ := isHermLf.Build U f (psdlf_herm is_psdlf).
  HB.instance Definition _ := Herm_isPsdLf.Build U f is_psdlf.
HB.end.

HB.factory Record Psd_isObsLf (U : chsType) f of PsdLf U f :=
  { is_obslf : f \is obslf}.
HB.builders Context U f of Psd_isObsLf U f.
  HB.instance Definition _ := isBound1Lf.Build U U f (obslf_bound1 is_obslf).
  HB.instance Definition _ := ObsLf.Class (PsdLf.on f) (Bound1Lf.on f).
HB.end.

HB.factory Record isObsLf (U : chsType) (f : 'End(U)) := {
  is_obslf : f \is obslf;
}.
HB.builders Context U f of isObsLf U f.
  HB.instance Definition _ := isPsdLf.Build U f (obslf_psd is_obslf).
  HB.instance Definition _ := Psd_isObsLf.Build U f is_obslf.
HB.end.

HB.factory Record isDenLf (U : chsType) (f : 'End(U)) := {
  is_denlf : f \is denlf;
}.
HB.builders Context U f of isDenLf U f.
  HB.instance Definition _ := isObsLf.Build U f (denlf_obs is_denlf).
  HB.instance Definition _ := Obs_isDenLf.Build U f is_denlf.
HB.end.

HB.factory Record isDen1Lf (U : chsType) (f : 'End(U)) := {
  is_den1lf : f \is den1lf;
}.
HB.builders Context U f of isDen1Lf U f.
  HB.instance Definition _ := isDenLf.Build U f (den1lf_den is_den1lf).
  HB.instance Definition _ := Den_isDen1Lf.Build U f is_den1lf.
HB.end.

HB.factory Record isProjLf (U : chsType) (f : 'End(U)) := {
  is_projlf : f \is projlf;
}.
HB.builders Context U f of isProjLf U f.
  HB.instance Definition _ := isObsLf.Build U f (projlf_obs is_projlf).
  HB.instance Definition _ := Obs_isProjLf.Build U f is_projlf.
HB.end.

HB.factory Record isProj1Lf (U : chsType) (f : 'End(U)) := {
  is_proj1lf : f \is proj1lf;
}.
HB.builders Context U f of isProj1Lf U f.
  HB.instance Definition _ := isDen1Lf.Build U f (proj1lf_den1 is_proj1lf).
  HB.instance Definition _ := Obs_isProjLf.Build U f (proj1lf_proj is_proj1lf).
HB.end.

HB.factory Record isIsoLf (U V : chsType) (f : 'Hom(U,V)) := {
  is_isolf : f \is isolf;
}.
HB.builders Context U V f of isIsoLf U V f.
  HB.instance Definition _ := isBound1Lf.Build U V f (isolf_bound1 is_isolf).
  HB.instance Definition _ := Bound1_isIsoLf.Build U V f is_isolf.
HB.end.

HB.factory Record isIsovLf (U V : chsType) (f : 'Hom(U,V)) := {
  is_isovlf : f \is isovlf;
}.
HB.builders Context U V f of isIsovLf U V f.
  HB.instance Definition _ := isBound1Lf.Build U V f (isovlf_bound1 is_isovlf).
  HB.instance Definition _ := Bound1_isIsovLf.Build U V f is_isovlf.
HB.end.

HB.factory Record isGisoLf (U V : chsType) (f : 'Hom(U,V)) := {
  is_gisolf : f \is gisolf;
}.
HB.builders Context U V f of isGisoLf U V f.
  HB.instance Definition _ := isBound1Lf.Build U V f (gisolf_bound1 is_gisolf).
  HB.instance Definition _ := Bound1_isIsoLf.Build U V f (gisolf_iso is_gisolf).
  HB.instance Definition _ := Bound1_isIsovLf.Build U V f (gisolf_isov is_gisolf).
HB.end.

HB.factory Record isUnitaryLf (U : chsType) (f : 'End(U)) := {
  is_unitarylf : f \is unitarylf;
}.
HB.builders Context U f of isUnitaryLf U f.
  HB.instance Definition _ := isGisoLf.Build U U f (unitarylf_giso is_unitarylf).
  HB.instance Definition _ := isNormalLf.Build U f (isolf_normal is_unitarylf).
HB.end.

Section LfSubType.
Variable (U V : chsType).

Section LfBuild.
Variable (x : 'End(U)) (y : 'Hom(U,V)).

Definition NormalLf_Build (H : x \is normallf) :=
  NormalLf.Pack (NormalLf.Class (isNormalLf.Axioms_ x H)).
Definition HermLf_Build (H : x \is hermlf) :=
  HermLf.Pack (HermLf.Class (Normal_isHermLf.Axioms_ 
    (isNormalLf.Axioms_ x (hermlf_normal H)) H)).
Definition PsdLf_Build (H : x \is psdlf) :=
  PsdLf.Pack (PsdLf.Class (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ 
  (isNormalLf.Axioms_ x (psdlf_normal H)) (psdlf_herm H)) H)).
Definition ObsLf_Build (H : x \is obslf) :=
  ObsLf.Pack (ObsLf.Class (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ 
  (isNormalLf.Axioms_ x (obslf_normal H)) (obslf_herm H)) (obslf_psd H)) 
  (isBound1Lf.Axioms_ _ x (obslf_bound1 H))).
Definition DenLf_Build (H : x \is denlf) :=
  DenLf.Pack (DenLf.Class (@Obs_isDenLf.Axioms_ _ _ _ _
  (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ (isNormalLf.Axioms_ x 
  (denlf_normal H)) (denlf_herm H)) (denlf_psd H))
  (isBound1Lf.Axioms_ _ x (denlf_bound1 H)) H)).
Definition Den1Lf_Build (H : x \is den1lf) :=
  Den1Lf.Pack (Den1Lf.Class (Den_isDen1Lf.Axioms_
  (@Obs_isDenLf.Axioms_ _ _ _ _
  (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ (isNormalLf.Axioms_ x 
  (den1lf_normal H)) (den1lf_herm H)) (den1lf_psd H))
  (isBound1Lf.Axioms_ _ x (den1lf_bound1 H)) (den1lf_den H)) H)).
Definition ProjLf_Build (H : x \is projlf) :=
  ProjLf.Pack (ProjLf.Class (@Obs_isProjLf.Axioms_ _ _ _ _ 
  (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ (isNormalLf.Axioms_ x 
  (projlf_normal H)) (projlf_herm H)) (projlf_psd H))
  (isBound1Lf.Axioms_ _ x (projlf_bound1 H)) H)).
Definition Proj1Lf_Build (H : x \is proj1lf) :=
  Proj1Lf.Pack (Proj1Lf.Class (@Obs_isProjLf.Axioms_ _ _ _ _ 
  (Herm_isPsdLf.Axioms_ (Normal_isHermLf.Axioms_ (isNormalLf.Axioms_ x 
  (proj1lf_normal H)) (proj1lf_herm H)) (proj1lf_psd H))
  (isBound1Lf.Axioms_ _ x (proj1lf_bound1 H)) (proj1lf_proj H))
  (Den_isDen1Lf.Axioms_
  (Obs_isDenLf.Axioms_ _ (proj1lf_den H)) (proj1lf_den1 H))).
Definition Bound1Lf_Build (H : y \is bound1lf) :=
  Bound1Lf.Pack (Bound1Lf.Class (isBound1Lf.Axioms_ _ y H)).
Definition IsoLf_Build (H : y \is isolf) :=
  IsoLf.Pack (IsoLf.Class (Bound1_isIsoLf.Axioms_ y 
  (isBound1Lf.Axioms_ _ y (isolf_bound1 H)) H)).
Definition IsovLf_Build (H : y \is isovlf) :=
  IsovLf.Pack (IsovLf.Class (Bound1_isIsovLf.Axioms_ y 
  (isBound1Lf.Axioms_ _ y (isovlf_bound1 H)) H)).
Definition GisoLf_Build (H : y \is gisolf) :=
  GisoLf.Pack (GisoLf.Class (Bound1_isIsoLf.Axioms_ y (isBound1Lf.Axioms_ _ y 
  (gisolf_bound1 H)) (gisolf_iso H)) 
  (Bound1_isIsovLf.Axioms_ y (isBound1Lf.Axioms_ _ y 
  (gisolf_bound1 H)) (gisolf_isov H))).
Definition UnitaryLf_Build (H : x \is unitarylf) :=
  GisoLf.Pack (GisoLf.Class (Bound1_isIsoLf.Axioms_ x 
  (isBound1Lf.Axioms_ _ x (unitarylf_bound1 H)) (unitarylf_iso H)) 
  (Bound1_isIsovLf.Axioms_ x 
  (isBound1Lf.Axioms_ _ x (unitarylf_bound1 H)) (unitarylf_isov H))).

Lemma NormalLf_BuildE (H : x \is normallf) : x = NormalLf_Build H.
Proof. by []. Qed.
Lemma HermLf_BuildE (H : x \is hermlf) : x = HermLf_Build H.
Proof. by []. Qed.
Lemma PsdLf_BuildE (H : x \is psdlf) : x = PsdLf_Build H.
Proof. by []. Qed.
Lemma Bound1Lf_BuildE (H : y \is bound1lf) : y = Bound1Lf_Build H.
Proof. by []. Qed.
Lemma ObsLf_BuildE (H : x \is obslf) : x = ObsLf_Build H.
Proof. by []. Qed.
Lemma DenLf_BuildE (H : x \is denlf) : x = DenLf_Build H.
Proof. by []. Qed.
Lemma Den1Lf_BuildE (H : x \is den1lf) : x = Den1Lf_Build H.
Proof. by []. Qed.
Lemma ProjLf_BuildE (H : x \is projlf) : x = ProjLf_Build H.
Proof. by []. Qed.
Lemma Proj1Lf_BuildE (H : x \is proj1lf) : x = Proj1Lf_Build H.
Proof. by []. Qed.
Lemma IsovLf_BuildE (H : y \is isovlf) : y = IsovLf_Build H.
Proof. by []. Qed.
Lemma IsoLf_BuildE (H : y \is isolf) : y = IsoLf_Build H.
Proof. by []. Qed.
Lemma GisoLf_BuildE (H : y \is gisolf) : y = GisoLf_Build H.
Proof. by []. Qed.
Lemma UnitaryLf_BuildE (H : x \is unitarylf) : x = UnitaryLf_Build H.
Proof. by []. Qed.

End LfBuild.

(* subtype *)
(* we define all types as a subtype of lfun instead of their hierarchy *)
Program Definition normalf_subType := 
  @isSub.Build 'End(U) (fun f => f \is normallf) (normalfType U) 
  (@NormalLf.sort U) NormalLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_normallf _ u) (X _ (@is_normallf _ u)).
by case: u=>/= u [[Pu1]] Pu2; rewrite (eq_irrelevance Pu1 Pu2).
Qed.
HB.instance Definition _ := normalf_subType.
HB.instance Definition _ := [Equality of (normalfType U) by <:].
HB.instance Definition _ := [Choice of (normalfType U) by <:].

Program Definition hermf_subType := @isSub.Build 'End(U) 
  (fun f => f \is hermlf) (hermfType U) (@HermLf.sort U) 
  HermLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_hermlf _ u) (X _ (@is_hermlf _ u)).
by case: u=>/= u [[Pu1]] [Pu2] Pu3; 
  rewrite /HermLf_Build (eq_irrelevance Pu2 Pu3) (eq_irrelevance (_ _) Pu1).
Qed.
HB.instance Definition _ := hermf_subType.
HB.instance Definition _ := [Equality of (hermfType U) by <:].
HB.instance Definition _ := [Choice of (hermfType U) by <:].

Program Definition psdf_subType := @isSub.Build 'End(U) 
  (fun f => f \is psdlf) (psdfType U) (@PsdLf.sort U) 
  PsdLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_psdlf _ u) (X _ (@is_psdlf _ u)).
by case: u=>/= u [[Pu1]] [Pu2] [Pu3] Pu4;
  rewrite /PsdLf_Build (eq_irrelevance Pu3 Pu4)
  (eq_irrelevance (_ _) Pu1) (eq_irrelevance (_ _) Pu2).
Qed.
HB.instance Definition _ := psdf_subType.
HB.instance Definition _ := [Equality of (psdfType U) by <:].
HB.instance Definition _ := [Choice of (psdfType U) by <:].

Program Definition bound1f_subType := 
  @isSub.Build 'Hom(U,V) (fun f => f \is bound1lf) (bound1fType U V) 
  (@Bound1Lf.sort U V) Bound1Lf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_bound1lf _ _ u) (X _ (@is_bound1lf _ _ u)).
by case: u=>/= u [[Pu1]] Pu2; rewrite (eq_irrelevance Pu1 Pu2).
Qed.
HB.instance Definition _ := bound1f_subType.
HB.instance Definition _ := [Equality of (bound1fType U V) by <:].
HB.instance Definition _ := [Choice of (bound1fType U V) by <:].

Program Definition obsf_subType := @isSub.Build 'End(U) 
  (fun f => f \is obslf) (obsfType U) (@ObsLf.sort U) 
  ObsLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u.
move: (psdlf_bound1lf_obs (@is_psdlf _ u) (@is_bound1lf _ _ u))=>Pu.
by move: (X _ Pu); case: u Pu =>/= u [[Pu1]] [Pu2] [Pu3] [Pu4] Pu5;
  rewrite /ObsLf_Build (eq_irrelevance (_ _) Pu1) (eq_irrelevance (_ _) Pu2) 
    (eq_irrelevance (_ _) Pu3) (eq_irrelevance (_ _) Pu4).
Qed.
HB.instance Definition _ := obsf_subType.
HB.instance Definition _ := [Equality of (obsfType U) by <:].
HB.instance Definition _ := [Choice of (obsfType U) by <:].

Program Definition denf_subType := @isSub.Build 'End(U) 
  (fun f => f \is denlf) (denfType U) (@DenLf.sort U) 
  DenLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u. move: (@is_denlf _ u) (X _ (@is_denlf _ u)).
by case: u=>/= u [[Pu1]] [Pu2] [Pu3] [Pu4] [Pu5] Pu6;
  rewrite /DenLf_Build (eq_irrelevance Pu5 Pu6) (eq_irrelevance (_ _) Pu1) 
    (eq_irrelevance (_ _) Pu2) (eq_irrelevance (_ _) Pu3) 
    (eq_irrelevance (_ _) Pu4).
Qed.
HB.instance Definition _ := denf_subType.
HB.instance Definition _ := [Equality of (denfType U) by <:].
HB.instance Definition _ := [Choice of (denfType U) by <:].

Program Definition den1f_subType := @isSub.Build 'End(U) 
  (fun f => f \is den1lf) (den1fType U) (@Den1Lf.sort U) 
  Den1Lf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u. move: (@is_den1lf _ u) (X _ (@is_den1lf _ u)).
by case: u=>/= u [[Pu1]] [Pu2] [Pu3] [Pu4] [Pu5] [Pu6] Pu7;
  rewrite /Den1Lf_Build (eq_irrelevance Pu6 Pu7) (eq_irrelevance (_ _) Pu1) 
    (eq_irrelevance (_ _) Pu2) (eq_irrelevance (_ _) Pu3) 
    (eq_irrelevance (_ _) Pu4) (eq_irrelevance (_ _) Pu5).
Qed.
HB.instance Definition _ := den1f_subType.
HB.instance Definition _ := [Equality of (den1fType U) by <:].
HB.instance Definition _ := [Choice of (den1fType U) by <:].

Program Definition projf_subType := @isSub.Build 'End(U) 
  (fun f => f \is projlf) (projfType U) (@ProjLf.sort U) 
  ProjLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u. move: (@is_projlf _ u) (X _ (@is_projlf _ u)).
by case: u=>/= u [[Pu1]] [Pu2] [Pu3] [Pu4] [Pu5] Pu6;
  rewrite /ProjLf_Build (eq_irrelevance Pu5 Pu6) (eq_irrelevance (_ _) Pu1) 
    (eq_irrelevance (_ _) Pu2) (eq_irrelevance (_ _) Pu3) 
    (eq_irrelevance (_ _) Pu4).
Qed.
HB.instance Definition _ := projf_subType.
HB.instance Definition _ := [Equality of (projfType U) by <:].
HB.instance Definition _ := [Choice of (projfType U) by <:].

Program Definition proj1f_subType := @isSub.Build 'End(U) 
  (fun f => f \is proj1lf) (proj1fType U) (@Proj1Lf.sort U) 
  Proj1Lf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (den1lf_projlf_proj1 (@is_den1lf _ u) (@is_projlf _ u))=>Pu.
move: (X _ Pu); case: u Pu
  =>/= u [[Pu1]] [Pu2] [Pu3] [Pu4] [Pu5] [Pu6] [Pu7] Pu8.
by rewrite /Proj1Lf_Build (eq_irrelevance (_ _) Pu1)
    (eq_irrelevance (_ _) Pu2) (eq_irrelevance (_ _) Pu3) 
    (eq_irrelevance (_ _) Pu4) (eq_irrelevance (_ _) Pu5) 
    (eq_irrelevance (_ _) Pu6) (eq_irrelevance (_ _) Pu7).
Qed.
HB.instance Definition _ := proj1f_subType.
HB.instance Definition _ := [Equality of (proj1fType U) by <:].
HB.instance Definition _ := [Choice of (proj1fType U) by <:].

Program Definition isof_subType := 
  @isSub.Build 'Hom(U,V) (fun f => f \is isolf) (isofType U V) 
  (@IsoLf.sort U V) IsoLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_isolf _ _ u) (X _ (@is_isolf _ _ u)).
by case: u=>/= u [[Pu1]] [Pu2] Pu3; rewrite /IsoLf_Build 
  (eq_irrelevance Pu2 Pu3) (eq_irrelevance (_ _) Pu1).
Qed.
HB.instance Definition _ := isof_subType.
HB.instance Definition _ := [Equality of (isofType U V) by <:].
HB.instance Definition _ := [Choice of (isofType U V) by <:].

Program Definition isovf_subType := 
  @isSub.Build 'Hom(U,V) (fun f => f \is isovlf) (isovfType U V) 
  (@IsovLf.sort U V) IsovLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (@is_isovlf _ _ u) (X _ (@is_isovlf _ _ u)).
by case: u=>/= u [[Pu1]] [Pu2] Pu3; rewrite /IsovLf_Build 
  (eq_irrelevance Pu2 Pu3) (eq_irrelevance (_ _) Pu1).
Qed.
HB.instance Definition _ := isovf_subType.
HB.instance Definition _ := [Equality of (isovfType U V) by <:].
HB.instance Definition _ := [Choice of (isovfType U V) by <:].

Program Definition gisof_subType := 
  @isSub.Build 'Hom(U,V) (fun f => f \is gisolf) (gisofType U V) 
  (@IsoLf.sort U V) GisoLf_Build _ (fun _ _ => erefl).
Next Obligation.
move=>f X u; move: (isolf_isovlf_giso (@is_isolf _ _ u) (@is_isovlf _ _ u))=>Pu.
move: (X _ Pu); case: u Pu =>/= u [[Pu1]] [Pu2] [Pu3] Pu4.
by rewrite /GisoLf_Build (eq_irrelevance (_ _) Pu1) 
  (eq_irrelevance (_ _) Pu2)(eq_irrelevance (_ _) Pu3).
Qed.
HB.instance Definition _ := gisof_subType.
HB.instance Definition _ := [Equality of (gisofType U V) by <:].
HB.instance Definition _ := [Choice of (gisofType U V) by <:].

End LfSubType.

Reserved Notation "''FB1'" .
Reserved Notation "''FB1_' S"     (at level 8, S at level 2, format "''FB1_' S").
Reserved Notation "''FB1_' ( S )" (at level 8).
Reserved Notation "''FB1_' ( S , T )" (at level 8, format "''FB1_' ( S ,  T )").
Reserved Notation "''FB1[' H ]_ S"    (at level 8, S at level 2).
Reserved Notation "''FB1[' H ]_ ( S )"     (at level 8).
Reserved Notation "''FB1[' H ]_ ( S , T )" (at level 8).
Reserved Notation "''FB1' ( S )"  (at level 8, format "''FB1' ( S )").
Reserved Notation "''FB1' ( S , T )"  (at level 8, format "''FB1' ( S ,  T )").
Reserved Notation "''FIv'" .
Reserved Notation "''FIv_' S"     (at level 8, S at level 2, format "''FIv_' S").
Reserved Notation "''FIv_' ( S )" (at level 8).
Reserved Notation "''FIv_' ( S , T )" (at level 8, format "''FIv_' ( S ,  T )").
Reserved Notation "''FIv[' H ]_ S"    (at level 8, S at level 2).
Reserved Notation "''FIv[' H ]_ ( S )"     (at level 8).
Reserved Notation "''FIv[' H ]_ ( S , T )" (at level 8).
Reserved Notation "''FIv' ( S )"  (at level 8, format "''FIv' ( S )").
Reserved Notation "''FIv' ( S , T )"  (at level 8, format "''FIv' ( S ,  T )").
Reserved Notation "''FGI'" .
Reserved Notation "''FGI_' S"     (at level 8, S at level 2, format "''FGI_' S").
Reserved Notation "''FGI_' ( S )" (at level 8).
Reserved Notation "''FGI_' ( S , T )" (at level 8, format "''FGI_' ( S ,  T )").
Reserved Notation "''FGI[' H ]_ S"    (at level 8, S at level 2).
Reserved Notation "''FGI[' H ]_ ( S )"     (at level 8).
Reserved Notation "''FGI[' H ]_ ( S , T )" (at level 8).
Reserved Notation "''FGI' ( S )"  (at level 8, format "''FGI' ( S )").
Reserved Notation "''FGI' ( S , T )"  (at level 8, format "''FGI' ( S ,  T )").

Notation "''FN'  ( V )"     := (normalfType V) : type_scope.
Notation "''FH'  ( V )"     := (hermfType V) : type_scope.
Notation "''F+'  ( V )"     := (psdfType V) : type_scope.
Notation "''FB1' ( U , V )" := (bound1fType U V) : type_scope.
Notation "''FB1' ( V )"     := (bound1fType V V) : type_scope.
Notation "''FO'  ( V )"     := (obsfType V) : type_scope.
Notation "''FD'  ( V )"     := (denfType V) : type_scope.
Notation "''FI'  ( U , V )" := (isofType U V) : type_scope.
Notation "''FI'  ( V )"     := (isofType V V) (only parsing) : type_scope.
Notation "''FIv' ( U , V )" := (isovfType U V) : type_scope.
Notation "''FIv' ( V )"     := (isovfType V V) (only parsing) : type_scope.
Notation "''FGI' ( U , V )" := (gisofType U V) : type_scope.
Notation "''FGI' ( V )"     := (gisofType V V) (only parsing) : type_scope.
Notation "''FU'  ( V )"     := (gisofType V V) : type_scope.
Notation "''FD1' ( V )"     := (den1fType V) : type_scope.
Notation "''FP'  ( V )"     := (projfType V) : type_scope.
Notation "''FP1' ( V )"     := (proj1fType V) : type_scope.
Notation "''FN'"  := ('FN(_))  (only parsing) : type_scope.
Notation "''FH'"  := ('FH(_))  (only parsing) : type_scope.
Notation "''F+'"  := ('F+(_))  (only parsing) : type_scope.
Notation "''FB1'"  := ('FB1(_,_))  (only parsing) : type_scope.
Notation "''FO'"  := ('FO(_))  (only parsing) : type_scope.
Notation "''FD'"  := ('FD(_))  (only parsing) : type_scope.
Notation "''FI'"  := ('FI(_,_))  (only parsing) : type_scope.
Notation "''FIv'" := ('FIv(_,_))  (only parsing) : type_scope.
Notation "''FGI'" := ('FGI(_,_))  (only parsing) : type_scope.
Notation "''FU'"  := ('FU(_))  (only parsing) : type_scope.
Notation "''FD1'" := ('FD1(_)) (only parsing) : type_scope.
Notation "''FP'"  := ('FP(_))  (only parsing) : type_scope.
Notation "''FP1'" := ('FP1(_)) (only parsing) : type_scope.

Module LfunExports.
#[deprecated(since="mathcomp 2.0.0", note="Use NormalLf.clone instead.")]
Notation "[ 'normal' 'of' f 'as' g ]" := (NormalLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use NormalLf.clone instead.")]
Notation "[ 'normal' 'of' f ]" := (NormalLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use HermLf.clone instead.")]
Notation "[ 'herm' 'of' f 'as' g ]" := (HermLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use HermLf.clone instead.")]
Notation "[ 'herm' 'of' f ]" := (HermLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use PsdLf.clone instead.")]
Notation "[ 'psd' 'of' f 'as' g ]" := (PsdLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use PsdLf.clone instead.")]
Notation "[ 'psd' 'of' f ]" := (PsdLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Bound1Lf.clone instead.")]
Notation "[ 'bound1' 'of' f 'as' g ]" := (Bound1Lf.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Bound1Lf.clone instead.")]
Notation "[ 'bound1' 'of' f ]" := (Bound1Lf.clone _ _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use ObsLf.clone instead.")]
Notation "[ 'obs' 'of' f 'as' g ]" := (ObsLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use ObsLf.clone instead.")]
Notation "[ 'obs' 'of' f ]" := (ObsLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use DenLf.clone instead.")]
Notation "[ 'den' 'of' f 'as' g ]" := (DenLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use DenLf.clone instead.")]
Notation "[ 'den' 'of' f ]" := (DenLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Den1Lf.clone instead.")]
Notation "[ 'den1' 'of' f 'as' g ]" := (Den1Lf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Den1Lf.clone instead.")]
Notation "[ 'den1' 'of' f ]" := (Den1Lf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use ProjLf.clone instead.")]
Notation "[ 'proj' 'of' f 'as' g ]" := (ProjLf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use ProjLf.clone instead.")]
Notation "[ 'proj' 'of' f ]" := (ProjLf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Proj1Lf.clone instead.")]
Notation "[ 'proj1' 'of' f 'as' g ]" := (Proj1Lf.clone _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use Proj1Lf.clone instead.")]
Notation "[ 'proj1' 'of' f ]" := (Proj1Lf.clone _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use IsoLf.clone instead.")]
Notation "[ 'iso' 'of' f 'as' g ]" := (IsoLf.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use IsoLf.clone instead.")]
Notation "[ 'iso' 'of' f ]" := (IsoLf.clone _ _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use GisoLf.clone instead.")]
Notation "[ 'isov' 'of' f 'as' g ]" := (IsovLf.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use IsovLf.clone instead.")]
Notation "[ 'isov' 'of' f ]" := (IsovLf.clone _ _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use GisovLf.clone instead.")]
Notation "[ 'giso' 'of' f 'as' g ]" := (GisoLf.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use GisoLf.clone instead.")]
Notation "[ 'giso' 'of' f ]" := (GisoLf.clone _ _ f _) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use GisoLf.clone instead.")]
Notation "[ 'unitary' 'of' f 'as' g ]" := (GisoLf.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use GisoLf.clone instead.")]
Notation "[ 'unitary' 'of' f ]" := (GisoLf.clone _ _ f _) : form_scope.
End LfunExports.
HB.export LfunExports.

Arguments is_normallf [V] s.
Arguments is_hermlf [V] s.
Arguments is_psdlf [V] s.
Arguments is_bound1lf [U V] s.
Arguments is_denlf [V] s.
Arguments is_den1lf [V] s.
Arguments is_projlf [V] s.
Arguments is_isovlf [U V] s.
Arguments is_isolf [U V] s.

Lemma is_obslf (V : chsType) (f : 'FO(V)) : f%:VF \is obslf.
Proof. by move: (is_psdlf f) (is_bound1lf f); exact: psdlf_bound1lf_obs. Qed. 
Lemma is_unitarylf (V : chsType) (f : 'FU(V)) : f%:VF \is unitarylf.
Proof. by move: (is_isolf f)=>/isolf_unitary. Qed.
Lemma is_proj1lf (V : chsType) (f : 'FP1(V)) : f%:VF \is proj1lf.
Proof. by move: (is_den1lf f) (is_projlf f); exact: den1lf_projlf_proj1. Qed.  
Lemma is_gisolf (U V : chsType) (f : 'FGI(U,V)) : f%:VF \is gisolf.
Proof. by move: (is_isolf f) (is_isovlf f); exact: isolf_isovlf_giso. Qed. 

Section LfPredReflect.
Variable (V: chsType) (A : 'End(V)).
Implicit Type (U W T: chsType).

Lemma lf_psd_decomp :
  exists (M1 M2 M3 M4 : 'End(V)) , M1 \is psdlf /\ M2 \is psdlf 
  /\ M3 \is psdlf /\ M4 \is psdlf /\ A = M1 - M2 + 'i *: M3 - 'i *: M4.
Proof.
move: (mx_psd_decomp (h2mx A))=>[M1 [M2 [M3 [M4]]]] [P1 [P2 [P3 [P4]]]] P5.
exists (mx2h M1). exists (mx2h M2). exists (mx2h M3). exists (mx2h M4).
do ? split.
1,2,3,4: by rewrite qualifE/= mx2hK ?P1 ?P2 ?P3 ?P4.
by rewrite -linearB/= -!linearZ/= -!linearD/= -linearB/= -P5 h2mxK.
Qed.

Lemma hermlf_psd_decomp :
  A \is hermlf -> exists A1 A2, A1 \is psdlf /\
  A2 \is psdlf /\ A1 - A2 = A.
Proof.
rewrite qualifE=>/hermmx_psd_decomp[M1 [M2] [P1] [P2] P3].
exists (mx2h M1); exists (mx2h M2); do ! split;
by rewrite 1?qualifE ?mx2hK ?P1 ?P2 // -linearB/= P3 h2mxK.
Qed.

Lemma psdlf_decomp : A \is psdlf -> 
  exists (v : 'I_(dim V) -> V), A = \sum_i [> v i ; v i <].
Proof.
rewrite qualifE=>/diag_decomp_absorb.
set v := fun k => sqrtC _ *: _.
rewrite/==>P. exists (fun k=> c2h (v k)).
apply/h2mx_inj; rewrite P linear_sum.
by apply eq_bigr=>i _; rewrite outp_canonicalE /= mx2hK !c2hK.
Qed.

Lemma normallfP : reflect (A \o A^A = A^A \o A) (A \is normallf).
Proof.
rewrite qualifE adj_lfunE;
apply/(iffP idP)=>[/normalmxP P|/(f_equal h2mx)].
by apply/h2mx_inj; rewrite !h2mx_comp mx2hK P.
by rewrite !h2mx_comp mx2hK=>/normalmxP.
Qed.

Lemma normallfE : (A \is normallf) = (A \o A^A == A^A \o A).
Proof. by apply/eqb_iff; split=>[/normallfP/eqP->|/eqP/normallfP]. Qed.

Lemma isolfP U W (B : 'Hom(U,W)) :
  reflect (B^A \o B = \1) (B \is isolf).
Proof.
rewrite qualifE adj_lfunE;
apply/(iffP idP)=>[/unitarymxP P|/(f_equal h2mx)].
by apply/h2mx_inj; rewrite h2mx_comp h2mx1 mx2hK -P -adjmxE adjmxK.
by rewrite h2mx_comp mx2hK h2mx1 -[X in _ *m X]adjmxK=>/unitarymxP.
Qed.

Lemma isolfE U W (B : 'Hom(U,W)) : (B \is isolf) = (B^A \o B == \1).
Proof. by apply/eqb_iff; split=>[/isolfP/eqP->|/eqP/isolfP]. Qed.

Lemma isovlfP U W (B : 'Hom(U,W)) :
  reflect (B \o B^A = \1) (B \is isovlf).
Proof.
rewrite qualifE adj_lfunE;
apply/(iffP idP)=>[/unitarymxP P|/(f_equal h2mx)].
by apply/h2mx_inj; rewrite h2mx_comp h2mx1 mx2hK -P -adjmxE.
by rewrite h2mx_comp mx2hK h2mx1=>/unitarymxP.
Qed.

Lemma isovlfE U W (B : 'Hom(U,W)) : (B \is isovlf) = (B \o B^A == \1).
Proof. by apply/eqb_iff; split=>[/isovlfP/eqP->|/eqP/isovlfP]. Qed.

Lemma gisolf_isoP U W (B : 'Hom(U,W)) :
  reflect (B \is isolf /\ B \is isovlf) (B \is gisolf).
Proof. by rewrite ![B \is _]qualifE; apply/(iffP andP). Qed.

Lemma gisolf_isoE U W (B : 'Hom(U,W)) :
  (B \is gisolf) = (B \is isolf) && (B \is isovlf).
Proof. by apply/eqb_iff; split=>[/gisolf_isoP[]->->|/andP/gisolf_isoP]. Qed.

Lemma gisolfP U W (B : 'Hom(U,W)) :
  reflect (B^A \o B = \1 /\ B \o B^A = \1) (B \is gisolf).
Proof. by apply/(iffP (gisolf_isoP _)); rewrite isolfE isovlfE=>[[/eqP+/eqP]]. Qed.

Lemma gisolfE (W : chsType) (B : 'Hom(V,W)) : 
  (B \is gisolf) = (B^A \o B == \1) && (B \o B^A == \1).
Proof. by rewrite gisolf_isoE isolfE isovlfE. Qed.

Lemma hermlfP : reflect (A^A = A) (A \is hermlf).
Proof.
rewrite qualifE adj_lfunE; apply/(iffP idP)=>[/hermmxP <-|/(f_equal h2mx)].
by rewrite h2mxK. by rewrite mx2hK=>/esym/hermmxP.
Qed.

Lemma hermlfE : (A \is hermlf) = (A^A == A).
Proof. by apply/eqb_iff; split=>[/hermlfP/eqP->|/eqP/hermlfP]. Qed.

Lemma hermlf_dotP :
  reflect (forall v, [< v ; A v >] \is Num.real) (A \is hermlf).
Proof.
rewrite qualifE; apply/(iffP (hermmx_dot _))=>P u; 
  last move: (P (c2h u)).
all: by rewrite dotp_mulmx applyfh !c2hK -trace_mx11 mulmxA.
Qed.

Lemma psdlfP : 
  reflect (forall v, [< v ; A v >] >= 0) (A \is psdlf). 
Proof.
apply (iffP idP); rewrite qualifE.
move=>/psdmx_dot P v. move: P =>/(_ (h2c v)).
2: move=>P; apply/psdmx_dot=>u; move: (P (c2h u))%VF.
all: by rewrite nnegrE dotp_mulmx applyfh !c2hK trace_mx11 mulmxA.
Qed.

Lemma hermlf_trlf : A \is hermlf -> \Tr A \is Num.real.
Proof.
rewrite qualifE=>P1; rewrite lftrace.unlock; apply/sum_real=>i _.
move: P1=>/hermmx_dot/(_ (delta_mx i 0)).
by rewrite dotp_mulmx/= applyfh h2c_eb c2hK mulmxA trace_mx11.
Qed.

Lemma psdlf_trlf : A \is psdlf -> 0 <= \Tr A.
Proof. by move/psdlfP=>P; rewrite lftrace.unlock sumr_ge0. Qed.

Lemma denlfP : reflect (A \is psdlf /\ \Tr A <= 1) (A \is denlf). 
Proof.
rewrite qualifE [_ \is denlf]qualifE lftrace_ebE;
by apply (iffP (denmxP _)).
Qed.

Lemma denlfE : (A \is denlf) = ((A \is psdlf) && (\Tr A <= 1)).
Proof. by apply/eqb_iff; split=>[/denlfP[->->]|/andP/denlfP]. Qed.

Lemma denlf_trlf : A \is denlf -> \Tr A <= 1.
Proof. by move=>/denlfP[]. Qed.

Lemma obslf_dotP :
  reflect (forall v, 0 <= [< v ; A v >] <= [< v ; v >]) (A \is obslf).
Proof.
rewrite qualifE; apply/(iffP (obsmx_dot _))=>P u; 
  last move: (P (c2h u)).
all: by rewrite !dotp_mulmx !applyfh !c2hK -!trace_mx11 mulmxA.
Qed.

Lemma obslfP : 
  reflect (A \is psdlf /\ forall u, [<u ; A u>] <= [< u; u >]) (A \is obslf). 
Proof.
apply/(iffP obslf_dotP)=>[H | + v].
  by split; first apply/psdlfP; move=>v; move: (H v)=>/andP[].
by move=>[]/psdlfP/(_ v) -> /(_ v) ->.
Qed.

Lemma bound1lf_obsE U (B : 'Hom(V,U)) :
  B \is bound1lf = (B^A \o B \is obslf).
Proof. by rewrite [LHS]qualifE [RHS]qualifE h2mx_comp adj_lfunE mx2hK. Qed.

Lemma unitarylfP : reflect (A^A \o A = \1) (A \is unitarylf).
Proof. by apply/(iffP (isolfP _)). Qed.

Lemma unitarylfPV : reflect (A \o A^A = \1) (A \is unitarylf).
Proof.
rewrite qualifE; apply/(iffP (unitarymxPV _))=>[P|/(f_equal h2mx)].
apply/h2mx_inj.
all: by rewrite h2mx_comp adj_lfunE h2mx1 mx2hK -{1}[h2mx A]adjmxK.
Qed.

Lemma unitarylfE : (A \is unitarylf) = (A^A \o A == \1).
Proof. by apply/eqb_iff; rewrite eq_iff; split=>/unitarylfP. Qed.

Lemma unitarylfEV : (A \is unitarylf) = (A \o A^A == \1).
Proof. by apply/eqb_iff; rewrite eq_iff; split=>/unitarylfPV. Qed.

Lemma lfun_eq0P U (B : 'End(U)) : 
  reflect (forall u, [< u ; B u >] = 0) (B == 0).
Proof.
apply/(iffP eqP)=>[-> u|P]; first by rewrite lfunE/= dotp0.
apply/h2mx_inj/eqP; rewrite h2mx0; apply/mx_dot_eq0=>u.
by move: (P (c2h u)); rewrite !dotp_mulmx applyfh !c2hK mulmxA trace_mx11.
Qed.

Lemma isolf_dotP U W (B : 'Hom(U,W)) :
  reflect (forall u, [< B u ; B u>] = [< u; u >]) (B \is isolf).
Proof.
apply/(iffP (isolfP _))=>[P u|P].
  by rewrite -adj_dotEl -comp_lfunE P lfunE.
apply/subr0_eq/eqP/lfun_eq0P=>u.
by rewrite !lfunE/= lfunE/= lfunE/= lfunE/= dotpBr adj_dotEr P addrN.
Qed.

Lemma isolf_dot U W  (f : 'Hom(U,W)) u : 
  f \is isolf -> [< f u; f u >] = [< u; u >].
Proof. by move=>/isolf_dotP. Qed.

Lemma isof_dot U W (f : 'FI(U,W)) u : 
  [< f u; f u >] = [< u; u >].
Proof. by apply/isolf_dotP/is_isolf. Qed.

Lemma isolf_adj U W (B : 'Hom(U,W)) : B^A \is isolf = (B \is isovlf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_adj adjmxK. Qed.

Lemma isovlf_adj U W (B : 'Hom(U,W)) : B^A \is isovlf = (B \is isolf).
Proof. by rewrite -isolf_adj adjfK. Qed.

Lemma isovlf_dotP U W (B : 'Hom(U,W)) :
  reflect (forall u, [< B^A u ; B^A u>] = [< u; u >]) (B \is isovlf).
Proof. by rewrite -isolf_adj; apply/isolf_dotP. Qed.

Lemma isovlf_dot U W  (f : 'Hom(U,W)) u : 
  f \is isovlf -> [< f^A u; f^A u >] = [< u; u >].
Proof. by move=>/isovlf_dotP. Qed.

Lemma isovf_dot U W (f : 'FIv(U,W)) u : 
  [< f^A u; f^A u >] = [< u; u >].
Proof. by apply/isovlf_dotP/is_isovlf. Qed.

Lemma unitarylf_dotP : 
  reflect (forall u, [< A u ; A u>] = [< u; u >]) (A \is unitarylf). 
Proof. exact: isolf_dotP. Qed.

Lemma idemr_01 (T : fieldType) (x : T) : 
  (x ^+2 == x) = ((x == 0) || (x == 1)).
Proof. by rewrite -subr_eq0 -{2}(mul1r x) -mulrBl mulf_eq0 subr_eq0 orbC. Qed.

Lemma boolmx_dmul (T : numClosedFieldType) m n (M : 'M[T]_(m,n)) :
  M \is a boolmx <-> M .* M = M.
split.
move=>/boolmxP P; apply/matrixP=> i j; rewrite mxE.
by move: (P i j); rewrite -idemr_01 expr2=>/eqP.
move=>/matrixP P; apply/boolmxP=> i j.
by move: (P i j)=>/eqP; rewrite mxE -expr2 idemr_01.
Qed.

Lemma projmxP_id (T : numClosedFieldType) m (B : 'M[T]_m) : 
  reflect (B \is hermmx /\ (B *m B = B)) (B \is projmx).
Proof.
apply(iffP (projmxP _))=>[[P1 P2]|[P1 P2]]; split=>//; 
move: P1=>/hermmx_normal/eigen_dec P1; [|move: P2].
  rewrite P1 !mulmxA mulmxKtV// mulmxACA diag_mx_dmul.
  by do 3 f_equal; apply/boolmx_dmul.
rewrite {1 2 3}P1 !mulmxA mulmxKtV// mulmxUC// mulmxKtV// -mulmxA mulUmx//.
by rewrite mulmxA mulKtVmx// diag_mx_dmul=>/diag_mx_inj/boolmx_dmul.
Qed.

Lemma projlfP : reflect (A^A = A /\ (A \o A = A)) (A \is projlf).
Proof.
apply(iffP idP)=>[H0|[/hermlfP P1 P2]].
split. by apply/hermlfP/projlf_herm.
by apply/h2mx_inj; rewrite h2mx_comp; move: H0; rewrite qualifE=>/projmxP_id[_ ].
rewrite qualifE; apply/projmxP_id; split.
by move: P1; rewrite qualifE.
by move: P2=>/(f_equal h2mx); rewrite h2mx_comp.
Qed.

Lemma projlfE : (A \is projlf) = ((A^A == A) && (A \o A == A)).
Proof.
apply/eqb_iff; split=>[/projlfP[->->]|/andP[/eqP?/eqP?]];
by rewrite ?eqxx//; apply/projlfP; split.
Qed.

Lemma projlf_psdP : reflect (A \is psdlf /\ (A \o A = A)) (A \is projlf).
Proof.
apply(iffP idP)=>[H0|[P1 P2]].
by split; [apply/projlf_psd | move: H0=>/projlfP[]].
by apply/projlfP; split=>//; apply/hermlfP/psdlf_herm.
Qed.

Lemma projlf_psdE : (A \is projlf) = ((A \is psdlf) && (A \o A == A)).
Proof.
apply/eqb_iff; split=>[/projlf_psdP[->->]//=|/andP[?/eqP?]]; 
by apply/projlf_psdP; split.
Qed.

Lemma den1lfP : reflect (A \is psdlf /\ \Tr A = 1) (A \is den1lf).
Proof.
apply(iffP idP).
by rewrite qualifE=>/den1mxP=>[[P1 /eqP P2]]; 
  split; rewrite ?lftrace_ebE 1?qualifE.
rewrite qualifE lftrace_ebE=>[[P1 P2]]; 
by rewrite qualifE; apply/den1mxP; split=>//; apply/eqP.
Qed.

Lemma den1lfE : (A \is den1lf) = ((A \is psdlf) && (\Tr A == 1)).
Proof.
apply/eqb_iff; split=>[/den1lfP[->->]//=|/andP[?/eqP?]]; 
by apply/den1lfP; split.
Qed.

(* generalize bi-isolf *)
Lemma isofK U W (F : 'Hom(U,W)) (u : 'FI(U,V)) :
  F \o u^A \o u = F.
Proof.
by move: (is_isolf u)=>/isolfP; rewrite -comp_lfunA=>->;
rewrite comp_lfun1r.
Qed.

Lemma isofE U W (u : 'FI(U,W)) : u^A \o u = \1.
Proof. by apply/isolfP/is_isolf. Qed.

Lemma isoKf U W (F : 'Hom(V,U)) (u : 'FI(U,W)) :
  u^A \o u \o F = F.
Proof. by rewrite isofE comp_lfun1l. Qed.

Lemma isofKE U W (u : 'FI(U,W)) x : u^A (u x) = x.
Proof. by rewrite -comp_lfunE isofE lfunE. Qed.

Lemma isovfK U W (F : 'Hom(U,W)) (u : 'FIv(V,U)) :
  F \o u \o u^A = F.
Proof.
by move: (is_isovlf u)=>/isovlfP; rewrite -comp_lfunA=>->;
rewrite comp_lfun1r.
Qed.

Lemma isovfE U W (u : 'FIv(U,W)) : u \o u^A = \1.
Proof. by apply/isovlfP/is_isovlf. Qed.

Lemma isovKf U W (F : 'Hom(V,W)) (u : 'FIv(U,W)) :
  u \o u^A \o F = F.
Proof. by rewrite isovfE comp_lfun1l. Qed.

Lemma isovfKE U W (u : 'FIv(U,W)) x : u (u^A x) = x.
Proof. by rewrite -comp_lfunE isovfE lfunE. Qed.

Lemma gisofKl U W (F : 'Hom(U,W)) (u : 'FGI(U,V)) :
  F \o u^A \o u = F.
Proof. by rewrite isofK. Qed.

Lemma gisofKr U W (F : 'Hom(U,W)) (u : 'FGI(V,U)) :
  F \o u \o u^A = F.
Proof. by rewrite isovfK. Qed.

Lemma gisofEl U W (u : 'FGI(U,W)) : u^A \o u = \1.
Proof. by rewrite isofE. Qed.

Lemma gisofEr U W (u : 'FGI(U,W)) : u \o u^A = \1.
Proof. by rewrite isovfE. Qed.

Lemma gisoKfl U W (F : 'Hom(V,U)) (u : 'FGI(U,W)) :
  u^A \o u \o F = F.
Proof. by rewrite isoKf. Qed.

Lemma gisoKfr U W (F : 'Hom(V,W)) (u : 'FGI(U,W)) :
  u \o u^A \o F = F.
Proof. by rewrite isovKf. Qed.

Lemma gisofKEl U W (u : 'FGI(U,W)) x : u^A (u x) = x.
Proof. by rewrite isofKE. Qed.

Lemma gisofKEr U W (u : 'FGI(U,W)) x : u (u^A x) = x.
Proof. by rewrite isovfKE. Qed.

Lemma unitaryfKl U (F : 'Hom(V,U)) (u : 'FU(V)) :
  F \o u^A \o u = F.
Proof. exact: gisofKl. Qed.

Lemma unitaryfKr U (F : 'Hom(V,U)) (u : 'FU(V)) :
  F \o u \o u^A = F.
Proof. exact: gisofKr. Qed.

Lemma unitaryfEl (u : 'FU(V)) : u^A \o u = \1.
Proof. by rewrite isofE. Qed.

Lemma unitaryfEr (u : 'FU(V)) : u \o u^A = \1.
Proof. by rewrite gisofEr. Qed.

Lemma unitaryKfl U (F : 'Hom(V,U)) (u : 'FU(U)) :
  u^A \o u \o F = F.
Proof. by rewrite isoKf. Qed.

Lemma unitaryKfr U (F : 'Hom(V,U)) (u : 'FU(U)) :
  u \o u^A \o F = F.
Proof. by rewrite isovKf. Qed.

Lemma unitaryfKEl (u : 'FU(V)) x : u^A (u x) = x.
Proof. exact: gisofKEl. Qed.

Lemma unitaryfKEr (u : 'FU(V)) x : u (u^A x) = x.
Proof. exact: gisofKEr. Qed.

Lemma isof_inj U (u : 'FI(V,U)) : injective u.
Proof. by move=>x y /(f_equal u^A); rewrite !isofKE. Qed.

Lemma gisof_bij U (u : 'FGI(V,U)) : bijective u.
Proof. by exists (u^A)=>x; rewrite ?gisofKEl ?gisofKEr. Qed.

Lemma unitaryf_inj (u : 'FU(V)) : injective u.
Proof. exact: isof_inj. Qed.

Lemma unitaryf_bij (u : 'FU(V)) : bijective u.
Proof. exact: gisof_bij. Qed.

End LfPredReflect.

Lemma normalfE U (f : 'FN(U)) : f \o f^A = f^A \o f.
Proof. by apply/normallfP/is_normallf. Qed.

Arguments isof_inj {V U u}.
Arguments gisof_bij {V U u}.
Arguments unitaryf_inj {V u}.
Arguments unitaryf_bij {V u}.

Section Bound1Lf.

Lemma bound1lfP (U V : chsType) (B : 'Hom(U, V)) :
  reflect (forall u, [<B u ; B u>] <= [< u; u >]) (B \is bound1lf).
Proof.
rewrite bound1lf_obsE; apply/(iffP (obslfP _)).
by move=>[] _ ? u; rewrite -adj_dotEr -comp_lfunE.
move=>?; split=>[|u]; last by rewrite lfunE/= adj_dotEr.
by rewrite qualifE h2mx_comp adj_lfunE mx2hK formV_psd.
Qed.

Lemma bound1lf_normP (U V : chsType) (B : 'Hom(U, V)) :
  reflect (forall v, `|B v| <= `|v|) (B \is bound1lf).
Proof.
apply/(iffP (bound1lfP _))=>P u; move: (P u);
by rewrite !dotp_norm ler_pXn2r// ?nnegrE.
Qed.

Lemma bound1lf_dot (U V : chsType) (B : 'Hom(U, V)) u :
  B \is bound1lf -> [<B u ; B u>] <= [< u; u >].
Proof. by move=>/bound1lfP/(_ u). Qed.

Lemma bound1lf_i2normE (U V : chsType) (B : 'Hom(U, V)) :
  B \is bound1lf = (schnorm 0 (h2mx B) <= 1).
Proof.
apply/eqb_iff; split=>[/bound1lf_normP P|P1].
- have P1 (v : 'cV_(dim U)) : l2norm (h2mx B *m v) <= l2norm v
    by move: (P (c2h v)); rewrite !hnorm_l2norm applyfh !c2hK.
  rewrite sch0norm_i2norm; move: (i2norm_exist (h2mx B))=>[v <-].
  have [ -> | /eqP Pv ] := @eqP _ v 0.
    by rewrite normv0 invr0 mulr0.
  by rewrite ler_pdivrMr ?mul1r// lt_neqAle eq_sym normv_eq0 Pv/=.
- apply/bound1lf_normP=>v; rewrite !hnorm_l2norm applyfh c2hK.
  by apply/(le_trans (i2norm_dotr _ _))/ler_piMl=>//; rewrite i2norm_sch0norm.
Qed.
End Bound1Lf.

Section Projlf.
Variable (H : chsType).

Lemma psdf_trlf (A : 'F+(H)) : 0 <= \Tr A.
Proof. apply/psdlf_trlf/is_psdlf. Qed.

Lemma denf_trlf (A : 'FD(H)) : \Tr A <= 1.
Proof. apply/denlf_trlf/is_denlf. Qed.

Lemma den1lf_trlf (A : 'End(H)) : A \is den1lf -> \Tr A = 1.
Proof. by move=>/den1lfP[]. Qed.
Lemma den1f_trlf (A : 'FD1(H)) : \Tr A = 1.
Proof. by apply/den1lf_trlf/is_den1lf. Qed.

Lemma projlf_trlf (A : 'End(H)) : A \is projlf -> \Tr A = (\Rank A)%:R.
Proof. by rewrite qualifE lftrace_ebE lfrankE=>/projmx_tr. Qed.
Lemma projf_trlf (A : 'FP(H)) : \Tr A = (\Rank A)%:R.
Proof. apply/projlf_trlf/is_projlf. Qed.
Lemma projlf_rank (A : 'End(H)) : A \is projlf -> (\Rank A)%:R = \Tr A.
Proof. by move=>/projlf_trlf. Qed.
Definition projf_rank A := esym (projf_trlf A).

Lemma proj1lf_rankP (A : 'End(H)) : 
  reflect (A \is projlf /\ \Rank A = 1%N) (A \is proj1lf).
Proof.
rewrite qualifE lfrankE [X in reflect _ X]qualifE.
by apply/(iffP (proj1mxP _))=>[[P1 /eqP]|[P1 P2]]; split=>//; apply/eqP.
Qed.
Lemma proj1lf_rankE (A : 'End(H)) : 
  (A \is proj1lf) = ((A \is projlf) && (\Rank A == 1%N)).
Proof.
by apply/eqb_iff; split=>[/proj1lf_rankP[->->]//=|];
  move=>/andP[?/eqP?]; apply/proj1lf_rankP.
Qed.
Lemma proj1lf_rank (P : 'End(H)) : P \is proj1lf -> \Rank P = 1%N.
Proof. by move=>/proj1lf_rankP[]. Qed.
Lemma proj1f_rank (P : 'FP1(H)) : \Rank P = 1%N.
Proof. apply/proj1lf_rank/is_proj1lf. Qed.

Lemma proj1lfP (A : 'End(H)) : 
  reflect (A \is projlf /\ \Tr A = 1) (A \is proj1lf).
Proof.
apply/(iffP (proj1lf_rankP _))=>[[P1 P2]|[P1/eqP P2]]; split=>//.
by rewrite projlf_trlf// P2. by move: P2;
rewrite projlf_trlf// pnatr_eq1=>/eqP.
Qed.
Lemma proj1lfE (A : 'End(H)) : 
  (A \is proj1lf) = ((A \is projlf) && (\Tr A == 1)).
Proof. by apply/eqb_iff; split=>[/proj1lfP[->->]//=|/andP[?/eqP?]]; apply/proj1lfP. Qed.
Lemma proj1lf_trlf (P : 'End(H)) : P \is proj1lf -> \Tr P = 1.
Proof. by move=>/proj1lfP[]. Qed.
Lemma proj1f_trlf (P : 'FP1(H)) : \Tr P = 1.
Proof. apply/proj1lf_trlf/is_proj1lf. Qed.

Lemma hermlf_adjE (P : 'End(H)) : P \is hermlf -> P^A = P.
Proof. by move=>/hermlfP. Qed.
Lemma hermf_adjE (P : 'FH(H)) : P^A = P.
Proof. apply/hermlf_adjE/is_hermlf. Qed.

Lemma projlf_idem (A : 'End(H)) : A \is projlf -> A \o A = A.
Proof. by move=>/projlfP[]. Qed.
Lemma projf_idem (A : 'FP(H)) : A \o A = A.
Proof. apply/projlf_idem/is_projlf. Qed.
Lemma projlf_idemE (A : 'End(H)) x : A \is projlf -> A (A x) = A x.
Proof. by move=>/projlf_idem{3}<-; rewrite lfunE. Qed.
Lemma projf_idemE (A : 'FP(H)) x : A (A x) = A x.
Proof. by rewrite -[in RHS]projf_idem lfunE. Qed.

Lemma hermlf_dotE (P : 'End(H)) x y :
  P \is hermlf -> [< P x ; y >] = [< x ; P y >].
Proof. by move=>/hermlf_adjE; rewrite -adj_dotEl=>->. Qed.
Lemma hermf_dotE (P : 'FH(H)) x y : [< P x ; y >] = [< x ; P y >].
Proof. by apply/hermlf_dotE/is_hermlf. Qed.

Lemma hermf_dot (A : 'FH(H)) v : [< v ; A v >] \is Num.real.
Proof. by move: v; apply/hermlf_dotP/is_hermlf. Qed.

Lemma psdf_dot (A : 'F+(H)) v : 0 <= [< v ; A v >].
Proof. by move: v; apply/psdlfP/is_psdlf. Qed.

Lemma obsf_dot (A : 'FO(H)) v : 0 <= [< v ; A v >] <= [< v ; v >].
Proof. by move: v; apply/obslf_dotP/is_obslf. Qed.

Lemma projlf_dot (P : 'End(H)) x : P \is projlf -> [< x ; P x >] = `|P x|^+2.
Proof.
by move=>P1; rewrite -dotp_norm -adj_dotEr hermlf_adjE ?projlf_idemE//;
apply/projlf_herm.
Qed.
Lemma projf_dot (P : 'FP(H)) x : [< x ; P x >] = `|P x|^+2.
Proof. by apply/projlf_dot/is_projlf. Qed.

Lemma bound1f_dot G (f : 'FB1(H,G)) v : [< f v ; f v >] <= [< v ; v >].
Proof. by apply/bound1lfP/is_bound1lf. Qed.
Lemma bound1f_norm G (f : 'FB1(H,G)) v : `|f v| <= `|v|.
Proof. by apply/bound1lf_normP/is_bound1lf. Qed.

End Projlf.

Section RankExtra.
Implicit Type (U V : chsType).

Lemma isolf_rank U V (A : 'Hom(U, V)) :
  A \is isolf -> \Rank A = dim U.
Proof. by rewrite qualifE=>/mxrank_unitary<-; rewrite mxrank_adj lfrankE. Qed.

Lemma isof_rank U V (A : 'FI(U, V)) : \Rank A = dim U.
Proof. by rewrite isolf_rank // is_isolf. Qed.

Lemma isovlf_rank U V (A : 'Hom(U, V)) :
  A \is isovlf -> \Rank A = dim V.
Proof. by rewrite -isolf_adj=>/isolf_rank <-; rewrite ranklf_adj. Qed.

Lemma isovf_rank U V (A : 'FIv(U, V)) : \Rank A = dim V.
Proof. by rewrite isovlf_rank // is_isovlf. Qed.

Lemma unitarylf_rank U (A : 'End(U)) :
  A \is unitarylf -> \Rank A = dim U.
Proof. exact: isolf_rank. Qed.

Lemma unitaryf_rank U (A : 'FU(U)) : \Rank A = dim U.
Proof. by rewrite unitarylf_rank // is_unitarylf. Qed.
End RankExtra.

(* predicates defined here are all base-free. *)
Section CanonicalLfunPred.
Variable (V : chsType).
Lemma normallf_h2mx (A : 'End(V)) :
  (A \is normallf) = (h2mx A \is normalmx).
Proof. by rewrite qualifE. Qed.
Lemma hermlf_h2mx (A : 'End(V)) :
  (A \is hermlf) = (h2mx A \is hermmx).
Proof. by rewrite qualifE. Qed.
Lemma psdlf_h2mx (A : 'End(V)) :
  (A \is psdlf) = (h2mx A \is psdmx).
Proof. by rewrite qualifE. Qed.
Lemma denlf_h2mx (A : 'End(V)) :
  (A \is denlf) = (h2mx A \is denmx).
Proof. by rewrite qualifE. Qed.
Lemma obslf_h2mx (A : 'End(V)) :
  (A \is obslf) = (h2mx A \is obsmx).
Proof. by rewrite qualifE. Qed.
Lemma bound1lf_h2mx (W : chsType) (A : 'Hom(V,W)) :
  (A \is bound1lf) = ((h2mx A)^*t *m h2mx A \is obsmx).
Proof. by rewrite qualifE. Qed.
Lemma isolf_h2mx (W : chsType) (A : 'Hom(V,W)) :
  (A \is isolf) = ((h2mx A)^*t \is unitarymx).
Proof. by rewrite qualifE. Qed.
Lemma isovlf_h2mx (W : chsType) (A : 'Hom(V,W)) :
  (A \is isovlf) = (h2mx A \is unitarymx).
Proof. by rewrite qualifE. Qed.
Lemma gisolf_h2mx (W : chsType) (A : 'Hom(V,W)) :
  (A \is gisolf) = ((h2mx A)^*t \is unitarymx) && (h2mx A \is unitarymx).
Proof. by rewrite qualifE. Qed.
Lemma den1lf_h2mx (A : 'End(V)) :
  (A \is den1lf) = (h2mx A \is den1mx).
Proof. by rewrite qualifE. Qed.
Lemma projlf_h2mx (A : 'End(V)) :
  (A \is projlf) = (h2mx A \is projmx).
Proof. by rewrite qualifE. Qed.
Lemma proj1lf_h2mx (A : 'End(V)) :
  (A \is proj1lf) = (h2mx A \is proj1mx).
Proof. by rewrite qualifE. Qed.
Lemma unitarylf_h2mx (A : 'End(V)) :
  (A \is unitarylf) = (h2mx A \is unitarymx).
Proof. by rewrite /unitarylf isolf_h2mx adjmx_unitary. Qed.

End CanonicalLfunPred.

Lemma onb_coeff_inj (U V : hermitianType) (ou : 'ONB(U)) (ov : 'ONB(V)) :
  injective (fun f : 'Hom(U,V) => \matrix_(i,j) [< ov i ; f (ou j) >]).
Proof.
move=>f g P; apply/(intro_onb ou)=>j; apply/(intro_onbl ov)=>i.
by move: (congr1 (fun M : 'M[C]_(dim V,dim U) => M i j) P); rewrite !mxE.
Qed.

Lemma onb_coeff_adj (U V : hermitianType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (f : 'Hom(U,V)) :
  (\matrix_(i,j) [< ou i ; f^A (ov j) >]) =
    (\matrix_(i,j) [< ov i ; f (ou j) >])^*t.
Proof. by apply/matrixP=>i j; rewrite !adjmxE !mxE adj_dotEr conj_dotp. Qed.

Lemma onb_coeff_comp (U V W : hermitianType)
    (ou : 'ONB(U)) (ov : 'ONB(V)) (ow : 'ONB(W))
    (f : 'Hom(W,V)) (g : 'Hom(U,W)) :
  (\matrix_(i,j) [< ov i ; (f \o g) (ou j) >]) =
    (\matrix_(i,j) [< ov i ; f (ow j) >]) *m
    (\matrix_(i,j) [< ow i ; g (ou j) >]).
Proof.
apply/matrixP=>i j; rewrite !mxE lfunE/=.
rewrite {1}[g (ou j)](onb_vec ow) linear_sum dotp_sumr.
by apply eq_bigr=>k _; rewrite !mxE linearZ dotpZr mulrC.
Qed.

Lemma onb_coeff1 (U : hermitianType) (o : 'ONB(U)) :
  (\matrix_(i,j) [< o i ; (\1 : 'End(U)) (o j) >]) = 1%:M.
Proof. by apply/matrixP=>i j; rewrite !mxE lfunE onb_dot. Qed.

Lemma onb_coeffB (U V : hermitianType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (f g : 'Hom(U,V)) :
  (\matrix_(i,j) [< ov i ; (f - g) (ou j) >]) =
    (\matrix_(i,j) [< ov i ; f (ou j) >]) -
    (\matrix_(i,j) [< ov i ; g (ou j) >]).
Proof. by apply/matrixP=>i j; rewrite !mxE !lfunE/= !lfunE/= dotpBr. Qed.

Lemma onb_coeff_outp (U V : hermitianType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (u : V) (v : U) :
  (\matrix_(i,j) [< ov i ; [>u;v<] (ou j) >]) =
    (\col_i [< ov i ; u >]) *m (\col_i [< ou i ; v >])^*t.
Proof.
by apply/matrixP=>i j; rewrite !mxE big_ord1 !adjmxE !mxE outpE dotpZr conj_dotp mulrC.
Qed.


Section LFunPredONB.
Context (V : chsType).

Lemma onb_normallf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is normallf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is normalmx).
Proof.
by rewrite normallfE qualifE -(inj_eq (@onb_coeff_inj _ _ o o))
  !(onb_coeff_comp o o o) !onb_coeff_adj.
Qed.

Lemma onb_hermlf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is hermlf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is hermmx).
Proof.
rewrite hermlfE -(inj_eq (@onb_coeff_inj _ _ o o)) onb_coeff_adj eq_sym.
by apply/eqb_iff; split=>[/eqP/hermmxP|/hermmxP<-].
Qed.

Lemma onb_psdlf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is psdlf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is psdmx).
Proof.
rewrite qualifE onb_operator_coeff.
set B := change_onb eb o.
have PB : B \is unitarymx := change_onb_unitary eb o.
have E : B *m (B^*t *m h2mx A *m B) *m B^*t = h2mx A.
  by rewrite !mulmxA unitarymxK// mul1mx -mulmxA unitarymxK// mulmx1.
apply/eqb_iff; split=>P.
  exact: (formV_psdmx B P).
rewrite -E; exact: (form_psdmx B P).
Qed.

Lemma onb_denlf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is denlf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is denmx).
Proof.
rewrite denlfE (onb_psdlf_h2mx o) (lftrace_onbE o).
by apply/eqb_iff; split=>[/andP/denmxP|/denmxP[->->]].
Qed.

Lemma onb_obslf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is obslf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is obsmx).
Proof.
rewrite qualifE onb_operator_coeff; apply/eqb_iff; split.
  move=>/obsmx_dot H; apply/obsmx_dot=>v.
  move: (H (change_onb eb o *m v)).
  by rewrite adjmxM !mulmxA mulmxKtV ?change_onb_unitary.
move=>/obsmx_dot H; apply/obsmx_dot=>v.
move: (H ((change_onb eb o)^*t *m v)).
rewrite adjmxM adjmxK -!mulmxA.
by rewrite ![change_onb eb o *m ((change_onb eb o)^*t *m _)]mulmxA
  !unitarymxK ?change_onb_unitary ?mul1mx.
Qed.

Lemma onb_bound1lf_h2mx (W : chsType) (ov : 'ONB(V)) (ow : 'ONB(W))
    (A : 'Hom(V,W)) :
  (A \is bound1lf) =
  (((\matrix_(i,j) [< ow i ; A (ov j) >])^*t *m
    (\matrix_(i,j) [< ow i ; A (ov j) >])) \is obsmx).
Proof.
by rewrite bound1lf_obsE (onb_obslf_h2mx ov)
  (onb_coeff_comp ov ov ow) onb_coeff_adj.
Qed.

Lemma onb_isolf_h2mx (U W : chsType) (ou : 'ONB(U)) (ow : 'ONB(W))
    (A : 'Hom(U,W)) :
  (A \is isolf) = ((\matrix_(i,j) [< ow i ; A (ou j) >])^*t \is unitarymx).
Proof.
rewrite isolfE -(inj_eq (@onb_coeff_inj _ _ ou ou)) onb_coeff1
  (onb_coeff_comp ou ou ow) onb_coeff_adj.
rewrite qualifE.
pose M : 'M[C]_(dim W,dim U) := \matrix_(i,j) [< ow i ; A (ou j) >].
change ((M^*t *m M == 1%:M) = (M^*t *m (M^*t)^*t == 1%:M)).
by rewrite adjmxK.
Qed.

Lemma onb_isovlf_h2mx (U W : chsType) (ou : 'ONB(U)) (ow : 'ONB(W))
    (A : 'Hom(U,W)) :
  (A \is isovlf) = ((\matrix_(i,j) [< ow i ; A (ou j) >]) \is unitarymx).
Proof. by rewrite -isolf_adj (onb_isolf_h2mx ow ou) onb_coeff_adj adjmxK. Qed.

Lemma onb_gisolf_h2mx (W : chsType) (ov : 'ONB(V)) (ow : 'ONB(W))
    (A : 'Hom(V,W)) :
  (A \is gisolf) = ((\matrix_(i,j) [< ow i ; A (ov j) >]) \is unitarymx) &&
    ((\matrix_(i,j) [< ow i ; A (ov j) >])^*t \is unitarymx).
Proof. by rewrite gisolf_isoE (onb_isolf_h2mx ov ow) (onb_isovlf_h2mx ov ow) andbC. Qed.

Lemma onb_unitarylf_h2mx (o1 o2 : 'ONB(V)) (A : 'End(V)) :
  (A \is unitarylf) = ((\matrix_(i,j) [< o2 i ; A (o1 j) >]) \is unitarymx).
Proof. by rewrite -adjmx_unitary -(onb_isolf_h2mx o1 o2). Qed.

Lemma onb_den1lf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is den1lf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is den1mx).
Proof.
rewrite den1lfE (onb_psdlf_h2mx o) (lftrace_onbE o).
by apply/eqb_iff; split=>[/andP/den1mxP|/den1mxP/andP].
Qed.

Lemma onb_projlf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is projlf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is projmx).
Proof.
rewrite projlfE -!(inj_eq (@onb_coeff_inj _ _ o o))
  (onb_coeff_comp o o o) onb_coeff_adj eq_sym.
apply/eqb_iff; split=>[/andP[/eqP/hermmxP?/eqP?]|/projmxP_id[/hermmxP<-->]];
by rewrite ?eqxx//; apply/projmxP_id.
Qed.

Lemma onb_proj1lf_h2mx (o : 'ONB(V)) (A : 'End(V)) :
  (A \is proj1lf) = ((\matrix_(i,j) [< o i ; A (o j) >]) \is proj1mx).
Proof.
rewrite proj1lf_rankE (onb_projlf_h2mx o) (lfrank_onbE o o).
by apply/eqb_iff; split=>[/andP/proj1mxP|/proj1mxP/andP].
Qed.

End LFunPredONB.



Section LFunHierarchy.
Variable (V: chsType).
Implicit Type (U W T : chsType).

Lemma projlf0 : (0 : 'End(V)) \is projlf.
Proof. by apply/projlfP; rewrite linear0 comp_lfun0l. Qed.
HB.instance Definition _ := isProjLf.Build V 0 projlf0.
Lemma denlf0 : (0 : 'End(V)) \is denlf.
Proof. apply/denlfP; split. apply/is_psdlf. by rewrite linear0. Qed.
HB.instance Definition _ := Obs_isDenLf.Build V 0 denlf0.

Lemma projlf1 : (\1 : 'End(V)) \is projlf.
Proof. by apply/projlfP; rewrite adjf1 comp_lfun1l. Qed.
HB.instance Definition _ := isProjLf.Build V \1 projlf1.
Lemma unitarylf1 : (\1 : 'End(V)) \is unitarylf.
Proof. by apply/unitarylfP; rewrite adjf1 comp_lfun1l. Qed.
HB.instance Definition _ := Bound1_isIsoLf.Build V V \1 (unitarylf_iso unitarylf1).
HB.instance Definition _ := Bound1_isIsovLf.Build V V \1 (unitarylf_isov unitarylf1).

Lemma normallf_adj (A:'End(V)) : A^A \is normallf = (A \is normallf).
Proof. by rewrite !normallfE adjfK eq_sym. Qed.
Lemma normallfZ (c : C) (A : 'End(V)) : A \is normallf -> c *: A \is normallf.
Proof. by rewrite !normallfE adjfZ -!comp_lfunZl -!comp_lfunZr !scalerA mulrC=>/eqP->. Qed.
Lemma normallfN (A : 'End(V)) : - A \is normallf = (A \is normallf).
Proof. by rewrite !normallfE adjfN/= !comp_lfunNl !comp_lfunNr !opprK. Qed.

Lemma hermlf_adj (A:'End(V)) : A^A \is hermlf = (A \is hermlf).
Proof. by rewrite !hermlfE adjfK eq_sym. Qed.
Lemma hermlfD (A B : 'End(V)) : A \is hermlf -> B \is hermlf -> A + B \is hermlf.
Proof. by move=>/hermlfP P1/hermlfP P2; apply/hermlfP; rewrite adjfD P1 P2. Qed.
Lemma hermlfN (A : 'End(V)) : - A \is hermlf = (A \is hermlf).
Proof. by rewrite !hermlfE raddfN/= eqr_opp. Qed.
Lemma hermlf_sum I (r : seq I) (P : pred I) (f : I -> 'End(V)) :
  (forall i, P i -> f i \is hermlf) -> \sum_(i <- r | P i) f i \is hermlf.
Proof.
move=>IH; elim: r=>[|r i IH1]; first by rewrite big_nil is_hermlf.
by rewrite big_cons; case E: (P r)=>[|//]; apply hermlfD=>[|//]; apply IH.
Qed.

Lemma psdlf_adj (A:'End(V)) : A^A \is psdlf = (A \is psdlf).
Proof. by rewrite qualifE/= [RHS]qualifE adj_lfunE mx2hK psdmx_adj. Qed.
Lemma psdlfD (A B : 'End(V)) : A \is psdlf -> B \is psdlf -> A + B \is psdlf.
Proof.
by move=>/psdlfP P1/psdlfP P2; apply/psdlfP=>v;
rewrite lfunE/= dotpDr addr_ge0.
Qed.
Lemma psdlf_sum I (r : seq I) (P : pred I) (f : I -> 'End(V)) :
  (forall i, P i -> f i \is psdlf) -> \sum_(i <- r | P i) f i \is psdlf.
Proof.
move=>IH; elim: r=>[|r i IH1]; first by rewrite big_nil is_psdlf.
by rewrite big_cons; case E: (P r)=>[|//]; apply psdlfD=>[|//]; apply IH.
Qed.

Lemma bound1lf_adj U W (B : 'Hom(U,W)) : B^A \is bound1lf = (B \is bound1lf).
Proof. by rewrite !bound1lf_i2normE adj_lfunE mx2hK schnorm_adjmx. Qed.
Lemma bound1lf_comp U W T (A : 'Hom(U,W)) (B : 'Hom(T,U)) :
  A \is bound1lf -> B \is bound1lf -> A \o B \is bound1lf.
Proof.
move=>/bound1lfP PA /bound1lfP PB; apply/bound1lfP=>u.
by rewrite lfunE/=; apply/(le_trans (PA _))/PB.
Qed.

Lemma obslf_adj (A:'End(V)) : A^A \is obslf = (A \is obslf).
Proof. by rewrite qualifE/= [RHS]qualifE adj_lfunE mx2hK obsmx_adj. Qed.

Lemma denlf_adj (A:'End(V)) : A^A \is denlf = (A \is denlf).
Proof. by rewrite qualifE/= [RHS]qualifE adj_lfunE mx2hK denmx_adj. Qed.

Lemma den1lf_adj (A:'End(V)) : A^A \is den1lf = (A \is den1lf).
Proof.
apply/eqb_iff; split=>/den1lfP P; apply/den1lfP; move: P;
by rewrite psdlf_adj lftrace_adj=>[[->/(f_equal Num.conj_op)]];
rewrite ?conjCK conjC1.
Qed.

Lemma projlf_adj (A:'End(V)) : A^A \is projlf = (A \is projlf).
Proof.
apply/eqb_iff; split=>/projlfP; rewrite ?adjfK=>[[P1 P2]]; apply/projlfP; 
by split; apply/adjf_inj; rewrite ?adjf_comp ?adjfK.
Qed.

Lemma proj1lf_adj (A:'End(V)) : A^A \is proj1lf = (A \is proj1lf).
Proof.
apply/eqb_iff; split=>/proj1lf_rankP P; apply/proj1lf_rankP; 
by move: P; rewrite projlf_adj ranklf_adj.
Qed.

Lemma isolf_comp U W T (A : 'Hom(U,W)) (B : 'Hom(T,U)) :
  A \is isolf -> B \is isolf -> A \o B \is isolf.
Proof.
move=>/isolfP PA /isolfP PB.
by apply/isolfP; rewrite adjf_comp comp_lfunA comp_lfunACA PA comp_lfun1r PB.
Qed.

Lemma isovlf_comp U W T (A : 'Hom(U,W)) (B : 'Hom(T,U)) :
  A \is isovlf -> B \is isovlf -> A \o B \is isovlf.
Proof. by rewrite -!isolf_adj adjf_comp=>/[swap]; exact: isolf_comp. Qed. 

Lemma gisolf_comp U W T (A : 'Hom(U,W)) (B : 'Hom(T,U)) :
  A \is gisolf -> B \is gisolf -> A \o B \is gisolf.
Proof.
rewrite !gisolf_isoE=>/andP[]??/andP[]??; apply/andP; 
by split; [apply/isolf_comp|apply/isovlf_comp].
Qed.
Lemma gisolf_adj U W (A : 'Hom(U,W)) : A^A \is gisolf = (A \is gisolf).
Proof. by rewrite qualifE/= [RHS]qualifE adj_lfunE mx2hK adjmxK andbC. Qed.

Lemma unitarylf_comp (A B : 'End(V)): 
  A \is unitarylf -> B \is unitarylf -> A \o B \is unitarylf.
Proof. exact: isolf_comp. Qed.
Lemma unitarylf_adj (A:'End(V)) : A^A \is unitarylf = (A \is unitarylf).
Proof. by rewrite qualifE/= [RHS]qualifE adj_lfunE mx2hK trmxC_unitary. Qed.

Lemma normalf_adj (A : 'FN(V)) : A^A \is normallf.
Proof. by rewrite normallf_adj is_normallf. Qed.
Lemma normalfZ (c : C) (A : 'FN(V)) : (c *: A%:VF) \is normallf.
Proof. by apply/normallfZ/is_normallf. Qed.
Lemma normalfN (A : 'FN(V)) : (-A%:VF) \is normallf.
Proof. by rewrite normallfN is_normallf. Qed.
HB.instance Definition _ (A : 'FN(V)) := isNormalLf.Build V (A^A) (normalf_adj A).
HB.instance Definition _ (c : C) (A : 'FN(V)) :=
  isNormalLf.Build V (c *: A%:VF) (normalfZ c A).
HB.instance Definition _ (A : 'FN(V)) := isNormalLf.Build V (-A%:VF) (normalfN A).

Lemma hermf_adj (A : 'FH(V)) : A^A \is hermlf.
Proof. by rewrite hermlf_adj is_hermlf. Qed.
Lemma hermfD (A B : 'FH(V)) : A%:VF + B \is hermlf.
Proof. apply/hermlfD; apply/is_hermlf. Qed.
Lemma hermfN (A : 'FH(V)) : - A%:VF \is hermlf.
Proof. by rewrite hermlfN is_hermlf. Qed.
Lemma hermf_sum I (r : seq I) (P : pred I) (f : I -> 'FH(V)) :
  \sum_(i <- r | P i) (f i)%:VF \is hermlf.
Proof. by apply/hermlf_sum=>i _; apply/is_hermlf. Qed.
HB.instance Definition _ (A : 'FH(V)) := Normal_isHermLf.Build V (A^A) (hermf_adj A).
HB.instance Definition _ (A B : 'FH(V)) := isHermLf.Build V (A%:VF + B) (hermfD A B).
HB.instance Definition _ (A : 'FH(V)) := Normal_isHermLf.Build V (-A%:VF) (hermfN A).
HB.instance Definition _ I (r : seq I) (P : pred I) (f : I -> 'FH(V)) := 
  isHermLf.Build V (\sum_(i <- r | P i) (f i)%:VF) (hermf_sum r P f).

(* psdf_add : defined later *)
Lemma psdf_adj (A : 'F+(V)) : A^A \is psdlf.
Proof. by rewrite psdlf_adj is_psdlf. Qed.
Lemma psdfD (A B : 'F+(V)) : A%:VF + B \is psdlf.
Proof. apply/psdlfD; apply/is_psdlf. Qed.
Lemma psdf_sum I (r : seq I) (P : pred I) (f : I -> 'F+(V)) :
  \sum_(i <- r | P i) (f i)%:VF \is psdlf.
Proof. by apply/psdlf_sum=>i _; apply/is_psdlf. Qed.
HB.instance Definition _ (A : 'F+(V)) := Herm_isPsdLf.Build V (A^A) (psdf_adj A).
HB.instance Definition _ (A B : 'F+(V)) := Herm_isPsdLf.Build V (A%:VF + B) (psdfD A B).
HB.instance Definition _ I (r : seq I) (P : pred I) (f : I -> 'F+(V)) := 
  Herm_isPsdLf.Build V (\sum_(i <- r | P i) (f i)%:VF) (psdf_sum r P f).

Lemma bound1f_adj U W (B : 'FB1(U,W)) : B^A \is bound1lf.
Proof. by rewrite bound1lf_adj is_bound1lf. Qed.
Lemma bound1f_comp U W T (A : 'FB1(U,W)) (B : 'FB1(T,U)) : A \o B \is bound1lf.
Proof. by rewrite bound1lf_comp ?is_bound1lf. Qed.
HB.instance Definition _ U W (B : 'FB1(U,W)) := isBound1Lf.Build W U (B^A) (bound1f_adj B).
HB.instance Definition _ U W T (A : 'FB1(U,W)) (B : 'FB1(T,U)) := 
  isBound1Lf.Build _ _ (A \o B) (bound1f_comp A B).

HB.instance Definition _ (A : 'FO(V)) := ObsLf.Class (PsdLf.on (A^A)) (Bound1Lf.on (A^A)).
Lemma obsf_adj (A : 'FO(V)) : A^A \is obslf. Proof. apply/is_obslf. Qed.

Lemma denf_adj (A : 'FD(V)) : A^A \is denlf.
Proof. by rewrite denlf_adj is_denlf. Qed.
HB.instance Definition _ (A : 'FD(V)) := Obs_isDenLf.Build V (A^A) (denf_adj A).

Lemma den1f_adj (A : 'FD1(V)) : A^A \is den1lf.
Proof. by rewrite den1lf_adj is_den1lf. Qed.
HB.instance Definition _ (A : 'FD1(V)) := Den_isDen1Lf.Build V (A^A) (den1f_adj A).

Lemma projf_adj (A : 'FP(V)) : A^A \is projlf.
Proof. by rewrite projlf_adj is_projlf. Qed.
HB.instance Definition _ (A : 'FP(V)) := Obs_isProjLf.Build V (A^A) (projf_adj A).

HB.instance Definition _ (A : 'FP1(V)) := Proj1Lf.Class (ProjLf.on (A^A)) (Den1Lf.on (A^A)).
Lemma proj1f_adj (A : 'FP1(V)) : A^A \is proj1lf. Proof. apply/is_proj1lf. Qed.

Lemma isof_comp U W T (A : 'FI(U,W)) (B : 'FI(T,U)) : A \o B \is isolf.
Proof. by rewrite isolf_comp ?is_isolf. Qed.
HB.instance Definition _ U W T (A : 'FI(U,W)) (B : 'FI(T,U)) := 
  Bound1_isIsoLf.Build _ _ (A \o B) (isof_comp A B).
Lemma isof_adj U W (A : 'FI(U,W)) : A^A \is isovlf.
Proof. by rewrite isovlf_adj is_isolf. Qed.
HB.instance Definition _ U W (A : 'FI(U,W)) := 
  Bound1_isIsovLf.Build _ _ A^A (isof_adj A).

Lemma isovf_comp U W T (A : 'FIv(U,W)) (B : 'FIv(T,U)) : A \o B \is isovlf.
Proof. by rewrite isovlf_comp ?is_isovlf. Qed.
HB.instance Definition _ U W T (A : 'FIv(U,W)) (B : 'FIv(T,U)) := 
  Bound1_isIsovLf.Build _ _ (A \o B) (isovf_comp A B).
Lemma isovf_adj U W (A : 'FIv(U,W)) : A^A \is isolf.
Proof. by rewrite isolf_adj is_isovlf. Qed.
HB.instance Definition _ U W (A : 'FIv(U,W)) := 
  Bound1_isIsoLf.Build _ _ A^A (isovf_adj A).

HB.instance Definition _ U W (A : 'FGI(U,W)) := 
  GisoLf.Class (IsoLf.on (A^A)) (IsovLf.on (A^A)).
HB.instance Definition _ U W T (A : 'FGI(U,W)) (B : 'FGI(T,U)) := 
  GisoLf.Class (IsoLf.on (A \o B)) (IsovLf.on (A \o B)).
Lemma gisof_adj U W (B : 'FGI(U,W)) : B^A \is gisolf.
Proof. by rewrite is_gisolf. Qed.
Lemma gisof_comp U W T (A : 'FGI(U,W)) (B : 'FGI(T,U)) : A \o B \is gisolf.
Proof. by rewrite is_gisolf. Qed.

Lemma unitaryf_comp (A B : 'FU(V)) : A \o B \is unitarylf. Proof. by apply/is_unitarylf. Qed.
Lemma unitaryf_adj (A : 'FU(V)) : A^A \is unitarylf. Proof. by apply/is_unitarylf. Qed.

(* same as unitaryfEl ?? *)
Lemma unitaryf_form (A : 'FU(V)) : A^A \o A = \1.
Proof. apply/unitarylfP/is_unitarylf. Qed.
Lemma unitaryf_formV (A : 'FU(V)) : A \o A^A = \1.
Proof. apply/unitarylfPV/is_unitarylf. Qed.

Lemma unitaryf_sym (A : 'FU(V)) u v : (A^A u == v)%VF = (A v == u).
Proof.
by apply/eqb_iff; rewrite !eq_iff; split=><-; 
rewrite -comp_lfunE ?unitaryf_form ?unitaryf_formV lfunE.
Qed.

End LFunHierarchy.

Section LFunHierarchy2.
Variable (V: chsType).
Implicit Type (U W T : chsType).


Lemma normallf_tr (A:'End(V)) : A^T \is normallf = (A \is normallf).
Proof. by rewrite !normallfE lfTAC -!trf_comp eq_sym (can_eq (@trfK _ _)). Qed.
Lemma normallf_conj (A:'End(V)) : A^C \is normallf = (A \is normallf).
Proof. by rewrite conjfAT normallf_tr normallf_adj. Qed.
Lemma hermlf_tr (A:'End(V)) : A^T \is hermlf = (A \is hermlf).
Proof. by rewrite !hermlfE lfTAC (can_eq (@trfK _ _)). Qed.
Lemma hermlf_conj (A:'End(V)) : A^C \is hermlf = (A \is hermlf).
Proof. by rewrite conjfAT hermlf_tr hermlf_adj. Qed.
Lemma psdlf_conj (A:'End(V)) : A^C \is psdlf = (A \is psdlf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_conj psdmx_conj. Qed.
Lemma psdlf_tr (A:'End(V)) : A^T \is psdlf = (A \is psdlf).
Proof. by rewrite trfAC psdlf_conj psdlf_adj. Qed.
Lemma bound1lf_conj U W (B : 'Hom(U,W)) : 
  conj_lfun B \is bound1lf = (B \is bound1lf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_conj mxCAC -conjmxM obsmx_conj. Qed.  
Lemma bound1lf_tr U W (B : 'Hom(U,W)) : 
  tr_lfun B \is bound1lf = (B \is bound1lf).
Proof. by rewrite trfAC bound1lf_conj bound1lf_adj. Qed.
Lemma obslf_tr (A:'End(V)) : A^T \is obslf = (A \is obslf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_tr obsmx_tr. Qed.  
Lemma obslf_conj (A:'End(V)) : A^C \is obslf = (A \is obslf).
Proof. by rewrite conjfAT obslf_tr obslf_adj. Qed.
Lemma denlf_tr (A:'End(V)) : A^T \is denlf = (A \is denlf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_tr denmx_tr. Qed.  
Lemma denlf_conj (A:'End(V)) : A^C \is denlf = (A \is denlf).
Proof. by rewrite conjfAT denlf_tr denlf_adj. Qed.
Lemma den1lf_tr (A:'End(V)) : A^T \is den1lf = (A \is den1lf).
Proof.
apply/eqb_iff; split=>/den1lfP P; apply/den1lfP; move: P;
by rewrite psdlf_tr lftrace_tr.
Qed.
Lemma den1lf_conj (A:'End(V)) : A^C \is den1lf = (A \is den1lf).
Proof. by rewrite conjfAT den1lf_tr den1lf_adj. Qed.
Lemma projlf_tr (A:'End(V)) : A^T \is projlf = (A \is projlf).
Proof.
apply/eqb_iff; split=>/projlfP[P1 P2]; apply/projlfP;
by split; apply/(@trf_inj _ _); rewrite ?trf_comp ?lfATC ?trfK.
Qed.
Lemma projlf_conj (A:'End(V)) : A^C \is projlf = (A \is projlf).
Proof. by rewrite conjfAT projlf_tr projlf_adj. Qed.
Lemma proj1lf_tr (A:'End(V)) : A^T \is proj1lf = (A \is proj1lf).
Proof.
apply/eqb_iff; split=>/proj1lf_rankP P; apply/proj1lf_rankP; 
by move: P; rewrite projlf_tr ranklf_tr.
Qed.
Lemma proj1lf_conj (A:'End(V)) : A^C \is proj1lf = (A \is proj1lf).
Proof. by rewrite conjfAT proj1lf_tr proj1lf_adj. Qed.
Lemma isolf_conj U W (B : 'Hom(U,W)) : 
  conj_lfun B \is isolf = (B \is isolf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_conj mxCAC conjC_unitary. Qed.
Lemma isovlf_conj U W (B : 'Hom(U,W)) : 
  conj_lfun B \is isovlf = (B \is isovlf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_conj conjC_unitary. Qed.
Lemma isolf_tr U W (B : 'Hom(U,W)) : 
  tr_lfun B \is isolf = (B \is isovlf).
Proof. by rewrite trfAC isolf_conj isolf_adj. Qed.
Lemma isovlf_tr U W (B : 'Hom(U,W)) : 
  tr_lfun B \is isovlf = (B \is isolf).
Proof. by rewrite trfAC isovlf_conj isovlf_adj. Qed.
Lemma gisolf_conj U W (A : 'Hom(U,W)) : 
  conj_lfun A \is gisolf = (A \is gisolf).
Proof. by rewrite !gisolf_isoE isolf_conj isovlf_conj. Qed.
Lemma gisolf_tr U W (A : 'Hom(U,W)) : 
  tr_lfun A \is gisolf = (A \is gisolf).
Proof. by rewrite trfAC gisolf_conj gisolf_adj. Qed.
Lemma unitarylf_tr (A:'End(V)) : A^T \is unitarylf = (A \is unitarylf).
Proof. by rewrite qualifE [RHS]qualifE h2mx_tr mxTAC trmx_unitary. Qed.
Lemma unitarylf_conj (A:'End(V)) : A^C \is unitarylf = (A \is unitarylf).
Proof. by rewrite conjfAT unitarylf_tr unitarylf_adj. Qed.

Lemma normalf_tr (A : 'FN(V)) : A^T \is normallf.
Proof. by rewrite normallf_tr is_normallf. Qed.
Lemma normalf_conj (A : 'FN(V)) : A^C \is normallf.
Proof. by rewrite normallf_conj is_normallf. Qed.
Lemma hermf_tr (A : 'FH(V)) : A^T \is hermlf.
Proof. by rewrite hermlf_tr is_hermlf. Qed.
Lemma hermf_conj (A : 'FH(V)) : A^C \is hermlf.
Proof. by rewrite hermlf_conj is_hermlf. Qed.
Lemma psdf_conj (A : 'F+(V)) : A^C \is psdlf.
Proof. by rewrite psdlf_conj is_psdlf. Qed.
Lemma psdf_tr (A : 'F+(V)) : A^T \is psdlf.
Proof. by rewrite psdlf_tr is_psdlf. Qed.
Lemma bound1f_conj U W (B : 'FB1(U,W)) : 
  conj_lfun B \is bound1lf.
Proof. by rewrite bound1lf_conj is_bound1lf. Qed.
Lemma bound1f_tr U W (B : 'FB1(U,W)) : 
  tr_lfun B \is bound1lf.
Proof. by rewrite bound1lf_tr is_bound1lf. Qed.
Lemma denf_conj (A : 'FD(V)) : A^C \is denlf.
Proof. by rewrite denlf_conj is_denlf. Qed.
Lemma denf_tr (A : 'FD(V)) : A^T \is denlf.
Proof. by rewrite denlf_tr is_denlf. Qed.
Lemma den1f_conj (A : 'FD1(V)) : A^C \is den1lf.
Proof. by rewrite den1lf_conj is_den1lf. Qed.
Lemma den1f_tr (A : 'FD1(V)) : A^T \is den1lf.
Proof. by rewrite den1lf_tr is_den1lf. Qed.
Lemma projf_conj (A : 'FP(V)) : A^C \is projlf.
Proof. by rewrite projlf_conj is_projlf. Qed.
Lemma projf_tr (A : 'FP(V)) : A^T \is projlf.
Proof. by rewrite projlf_tr is_projlf. Qed.
Lemma isof_conj U W (B : 'FI(U,W)) : 
  conj_lfun B \is isolf.
Proof. by rewrite isolf_conj is_isolf. Qed.
Lemma isof_tr U W (B : 'FI(U,W)) : 
  tr_lfun B \is isovlf.
Proof. by rewrite isovlf_tr is_isolf. Qed.
Lemma isovf_conj U W (B : 'FIv(U,W)) : 
  conj_lfun B \is isovlf.
Proof. by rewrite isovlf_conj is_isovlf. Qed.
Lemma isovf_tr U W (B : 'FIv(U,W)) : 
  tr_lfun B \is isolf.
Proof. by rewrite isolf_tr is_isovlf. Qed.

HB.instance Definition _ (A : 'FN(V)) := isNormalLf.Build V (A^T) (normalf_tr A).
HB.instance Definition _ (A : 'FN(V)) := isNormalLf.Build V (A^C) (normalf_conj A).
HB.instance Definition _ (A : 'FH(V)) := Normal_isHermLf.Build V (A^T) (hermf_tr A).
HB.instance Definition _ (A : 'FH(V)) := Normal_isHermLf.Build V (A^C) (hermf_conj A).
HB.instance Definition _ (A : 'F+(V)) := Herm_isPsdLf.Build V (A^T) (psdf_tr A).
HB.instance Definition _ (A : 'F+(V)) := Herm_isPsdLf.Build V (A^C) (psdf_conj A).
HB.instance Definition _ U W (B : 'FB1(U,W)) := 
  isBound1Lf.Build U W (conj_lfun B) (bound1f_conj B).
HB.instance Definition _ U W (B : 'FB1(U,W)) := 
  isBound1Lf.Build W U (tr_lfun B) (bound1f_tr B).
HB.instance Definition _ (A : 'FO(V)) := ObsLf.Class (PsdLf.on (A^T)) (Bound1Lf.on (A^T)).
HB.instance Definition _ (A : 'FO(V)) := ObsLf.Class (PsdLf.on (A^C)) (Bound1Lf.on (A^C)).
HB.instance Definition _ (A : 'FD(V)) := Obs_isDenLf.Build V (A^T) (denf_tr A).
HB.instance Definition _ (A : 'FD(V)) := Obs_isDenLf.Build V (A^C) (denf_conj A).
HB.instance Definition _ (A : 'FD1(V)) := Den_isDen1Lf.Build V (A^T) (den1f_tr A).
HB.instance Definition _ (A : 'FD1(V)) := Den_isDen1Lf.Build V (A^C) (den1f_conj A).
HB.instance Definition _ (A : 'FP(V)) := Obs_isProjLf.Build V (A^T) (projf_tr A).
HB.instance Definition _ (A : 'FP(V)) := Obs_isProjLf.Build V (A^C) (projf_conj A).
HB.instance Definition _ (A : 'FP1(V)) := Proj1Lf.Class (ProjLf.on (A^T)) (Den1Lf.on (A^T)).
HB.instance Definition _ (A : 'FP1(V)) := Proj1Lf.Class (ProjLf.on (A^C)) (Den1Lf.on (A^C)).
HB.instance Definition _ U W (B : 'FI(U,W)) := 
  Bound1_isIsoLf.Build U W (conj_lfun B) (isof_conj B).
HB.instance Definition _ U W (B : 'FI(U,W)) := 
  Bound1_isIsovLf.Build W U (tr_lfun B) (isof_tr B).
HB.instance Definition _ U W (B : 'FIv(U,W)) := 
  Bound1_isIsovLf.Build U W (conj_lfun B) (isovf_conj B).
HB.instance Definition _ U W (B : 'FIv(U,W)) := 
  Bound1_isIsoLf.Build W U (tr_lfun B) (isovf_tr B).
HB.instance Definition _ U W (B : 'FGI(U,W)) := 
  GisoLf.Class (IsoLf.on (tr_lfun B)) (IsovLf.on (tr_lfun B)).
HB.instance Definition _ U W (B : 'FGI(U,W)) := 
  GisoLf.Class (IsoLf.on (conj_lfun B)) (IsovLf.on (conj_lfun B)).

Lemma obsf_conj (A : 'FO(V)) : A^C \is obslf. Proof. apply/is_obslf. Qed.
Lemma obsf_tr (A : 'FO(V)) : A^T \is obslf. Proof. apply/is_obslf. Qed.
Lemma proj1f_conj (A : 'FP1(V)) : A^C \is proj1lf. Proof. apply/is_proj1lf. Qed.
Lemma proj1f_tr (A : 'FP1(V)) : A^T \is proj1lf. Proof. apply/is_proj1lf. Qed.
Lemma gisof_conj U W (B : 'FGI(U,W)) : conj_lfun B \is gisolf.
Proof. by apply/is_gisolf. Qed.
Lemma gisof_tr U W (B : 'FGI(U,W)) : tr_lfun B \is gisolf.
Proof. by apply/is_gisolf. Qed.
Lemma unitaryf_conj (A : 'FU(V)) : A^C \is unitarylf. Proof. by apply/is_unitarylf. Qed.
Lemma unitaryf_tr (A : 'FU(V)) : A^T \is unitarylf. Proof. by apply/is_unitarylf. Qed.

End LFunHierarchy2.

(* unitary invariant norm for chsType; induced norm for chsType *)
(* although we define lpnorm (element-wise) and ipqnorm (induced) for matrix *)
(* we here only define unitary-invariant norms, i.e., schnorm                *)
(*    (todo: ky-fan norm if needed)                                          *)

HB.lock
Definition ipqfnorm (p q : R) (U V : chsType) (A : 'Hom(U,V)) 
  := ipqnorm p q (h2mx A).

HB.lock
Definition schfnorm (p : R) (U V : chsType) (A : 'Hom(U,V)) 
  := schnorm p (h2mx A).

Notation "\I_ ( p , q ) | M |" := (ipqfnorm p q M) (format "\I_ ( p , q ) |  M  |") : lfun_scope.
Notation ipfnorm p := (ipqfnorm p p) (only parsing).
Notation "\I_ ( p ) | M |" := (ipqfnorm p p M) (format "\I_ ( p ) |  M  |") : lfun_scope.
Notation "\I_ p | M |" := (ipfnorm p M) (format "\I_ p |  M  |") : lfun_scope.

Notation "'\S_' ( p ) | M |" := (schfnorm p M) (format "\S_ ( p ) |  M  |") : lfun_scope.
Notation "'\S_' p | M |" := (schfnorm p M) (format "\S_ p |  M  |") : lfun_scope.
(* Frobenius norm or the Hilbert–Schmidt norm, also the l2fnorm *)
Notation fbfnorm := (schfnorm 2) (only parsing).
Notation "'\Fb|' M |" := (fbfnorm M) (format "\Fb|  M  |") : lfun_scope.
Notation l2fnorm := (schfnorm 2) (only parsing).
Notation "'\L2|' M |" := (fbfnorm M) (only parsing).
(* nuclear norm or trace norm, or the Ky Fan n-norm *)
Notation trfnorm := (schfnorm 1) (only parsing).
Notation "'\Tr|' M |" := (trfnorm M) (format "\Tr|  M  |") : lfun_scope.
(* operator norm (induced 2-norm or schnorm oo-norm). While generally induced *)
(* norm is not unitary invariant, and i2norm = schnorm oo, we choose the      *)
(* later one for representing operator norm *)
Notation opfnorm := (schfnorm 0) (only parsing).
Notation "'\Op|' M |" := (opfnorm M) (format "\Op|  M  |") : lfun_scope.
Notation i2fnorm := (schfnorm 0) (only parsing).
Notation "'\I2|' M |" := (schfnorm 0 M) (only parsing) : lfun_scope.

Section InducedNorm.

Section basic_properties.
Variable (U V : chsType) (p q : R).
Implicit Type (A B : 'Hom(U,V)).
Local Notation "`[ x ]" := (ipqfnorm p q x).

Lemma ipqfnorm_triangle A B : `[ A + B ] <= `[ A ] + `[ B ].
Proof. by rewrite ipqfnorm.unlock linearD/= ler_ipqnormD. Qed.
Definition ler_ipqfnormD := ipqfnorm_triangle.

Lemma ipqfnorm0_eq0 A : `[ A ] = 0 -> A = 0.
Proof.
by rewrite ipqfnorm.unlock=>/ipqnorm0_eq0/(f_equal mx2h); rewrite h2mxK linear0.
Qed.

Lemma ipqfnormZ a A : `[ a *: A ] = `|a| * `[ A ].
Proof. by rewrite ipqfnorm.unlock linearZ/= ipqnormZ. Qed.

HB.instance Definition _ := isVNorm.Build C 'Hom(U,V) 
  (@ipqfnorm p q U V) ipqfnorm_triangle ipqfnorm0_eq0 ipqfnormZ.

Definition ipqfnorm0         := @normv0        C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm0P        := @normv0P       C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_eq0      := @normv_eq0     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnormMn        := @normvMn       C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnormN         := @normvN        C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_ge0      := @normv_ge0     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_nneg     := @normv_nneg    C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_real     := @normv_real    C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_gt0      := @normv_gt0     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ler_ipqfnormB     := @lev_normB     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ler_ipqfdistD     := @lev_distD     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfdistC         := @distvC        C 'Hom(U,V) (@ipqfnorm p q U V).
Definition lerB_ipqfnormD    := @levB_normD    C 'Hom(U,V) (@ipqfnorm p q U V).
Definition lerB_ipqfdist     := @levB_dist     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ler_dist_ipqfdist := @lev_dist_dist C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ler_ipqfnorm_sum  := @normv_sum     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_id       := @normv_id      C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_le0      := @normv_le0     C 'Hom(U,V) (@ipqfnorm p q U V).
Definition ipqfnorm_lt0      := @normv_lt0     C 'Hom(U,V) (@ipqfnorm p q U V).

End basic_properties.

Section inherited.
Variable (U V W T: chsType).

Lemma ipqfnorm_plt1E p q : p < 1 -> @ipqfnorm p q = ipqfnorm 0 q.
Proof. by move=>Pp; rewrite ipqfnorm.unlock ipqnorm_plt1E. Qed.

Lemma ipqfnorm_qlt1E p q : q < 1 -> @ipqfnorm p q = ipqfnorm p 0.
Proof. by move=>Pp; rewrite ipqfnorm.unlock ipqnorm_qlt1E. Qed.

Lemma ipqfnorm_pqlt1E p q : p < 1 -> q < 1 -> @ipqfnorm p q = ipqfnorm 0 0.
Proof. by move=>Pp Pq; rewrite ipqfnorm.unlock ipqnorm_pqlt1E. Qed.

Lemma ipqfnormP p q (A : 'Hom(U,V)) v :
  hpnorm q (A v) <= ipqfnorm p q A * hpnorm p v.
Proof. by rewrite hpnorm.unlock ipqfnorm.unlock applyfh c2hK ipqnormP. Qed.

Lemma ipqfnormPV p q (A : 'Hom(U,V)) v :
  hpnorm q (A v) / hpnorm p v <= ipqfnorm p q A.
Proof. by rewrite hpnorm.unlock ipqfnorm.unlock applyfh c2hK ipqnormPV. Qed.

Lemma ipfnormP p (A : 'Hom(U,V)) v :
  hpnorm p (A v) <= ipqfnorm p p A * hpnorm p v.
Proof. by rewrite hpnorm.unlock ipqfnorm.unlock applyfh c2hK ipnormP. Qed.

Lemma ipnormPV p (A : 'Hom(U,V)) v :
  hpnorm p (A v) / hpnorm p v <= ipqfnorm p p A.
Proof. by rewrite hpnorm.unlock ipqfnorm.unlock applyfh c2hK ipnormPV. Qed.

Lemma ipqfnormM p q r (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  ipqfnorm p q (A \o B) <= ipqfnorm r q A * ipqfnorm p r B.
Proof. by rewrite ipqfnorm.unlock h2mx_comp ipqnormM. Qed.
Definition ipfnormM p := ipqfnormM p p p.

(* TOOD : move to mcextra *)
Lemma castmx_mulrG (R : ringType) m n n' p p' (eqn: n = n') (eqp: p = p') 
  (A: 'M[R]_(m,n')) (B: 'M_(n,p)) :
  A *m castmx (eqn, eqp) B = castmx (erefl, eqp) (castmx (erefl, esym eqn) A *m B).
Proof. by case: p' / eqp; case: n' / eqn A => A; rewrite !castmx_id. Qed.

Lemma castmx_mullG (R : ringType) m m' n p p' (eqm: m = m') (eqp : p = p') 
  (A: 'M[R]_(p,m)) (B: 'M_(m',n)) :
  castmx (eqp, eqm) A *m B = castmx (eqp, erefl) (A *m castmx (esym eqm, erefl) B).
Proof. by case: p' / eqp; case: m' / eqm B => B; rewrite !castmx_id. Qed.

Lemma ipqfnorm_tens_h2mx (UW : tchsType U W) (VT : tchsType V T) p q A B :
  ipqfnorm p q (A \⊗ B : 'Hom(UW,VT)) = ipqnorm p q (h2mx A *t h2mx B).
Proof.
rewrite ipqfnorm.unlock tenf_h2mx !thmxU_basisE castmx_funE adjmx_perm/=.
rewrite castmx_mulrG ipqnorm_castmx ipqnorm_permMr castmx_mullG !ipqnorm_castmx.
by rewrite ipqnorm_permMl ipqnorm_castmx.
Qed.

Lemma ipqfnorm_tens (UW : tchsType U W) (VT : tchsType V T) p q A B :
  ipqfnorm p q A * ipqfnorm p q B <= ipqfnorm p q (A \⊗ B : 'Hom(UW,VT)).
Proof. by rewrite ipqfnorm_tens_h2mx ipqfnorm.unlock ipqnorm_tens. Qed.

Lemma ipqfnorm_swapl (UW : tchsType U W) (VT : tchsType V T) (TV : tchsType T V) p q (A : 'Hom(UW,VT)) :
  ipqfnorm p q (swapf \o A : 'Hom(UW,TV)) = ipqfnorm p q A.
Proof.
rewrite ipqfnorm.unlock h2mx_comp swapf_h2mx !thmxU_basisE.
rewrite castmx_funE/= castmx_mull castmx_mul castmx_mullG ipqnorm_castmx.
rewrite -!mulmxA ipqnorm_permMl swapmx_permE castmx_mullG ipqnorm_castmx.
by rewrite ipqnorm_permMl ipqnorm_castmx adjmx_perm ipqnorm_permMl ipqnorm_castmx.
Qed.

Lemma ipqfnorm_swapr (UW : tchsType U W) (VT : tchsType V T) (WU : tchsType W U) p q (A : 'Hom(UW,VT)) :
  ipqfnorm p q (A \o swapf : 'Hom(WU,VT)) = ipqfnorm p q A.
Proof.
rewrite ipqfnorm.unlock h2mx_comp swapf_h2mx !thmxU_basisE.
rewrite castmx_funE/= castmx_mull castmx_mul castmx_mulrG ipqnorm_castmx.
rewrite !mulmxA adjmx_perm ipqnorm_permMr swapmx_permE castmx_mulrG ipqnorm_castmx.
by rewrite ipqnorm_permMr ipqnorm_castmx ipqnorm_permMr ipqnorm_castmx.
Qed.

Lemma i1fnorm_tens (UW : tchsType U W) (VT : tchsType V T) A B :
  ipfnorm 1 (A \⊗ B : 'Hom(UW,VT)) = ipfnorm 1 A * ipfnorm 1 B.
Proof. by rewrite ipqfnorm_tens_h2mx ipqfnorm.unlock i1norm_tens. Qed.

Lemma i0fnorm_tens (UW : tchsType U W) (VT : tchsType V T) A B :
  ipfnorm 0 (A \⊗ B : 'Hom(UW,VT)) = ipfnorm 0 A * ipfnorm 0 B.
Proof. by rewrite ipqfnorm_tens_h2mx ipqfnorm.unlock i0norm_tens. Qed.

Lemma ipqfnorm_conj p q (A : 'Hom(U,V)) :
  ipqfnorm p q A^C = ipqfnorm p q A.
Proof. by rewrite ipqfnorm.unlock h2mx_conj ipqnorm_conjmx. Qed.

End inherited.

Lemma ipqfnorm_swap U V W T (UW : tchsType U W) (VT : tchsType V T) (WU : tchsType W U) 
  (TV : tchsType T V) p q (A : 'Hom(UW,VT)) :
    ipqfnorm p q (swapf \o A \o swapf : 'Hom(WU,TV)) = ipqfnorm p q A.
Proof. by rewrite ipqfnorm_swapr ipqfnorm_swapl. Qed.

Lemma ipfnorm1_cond (U : chsType) p : 
  ipqfnorm p p (\1 : 'End(U)) = (dim U != 0)%:R.
Proof. by rewrite ipqfnorm.unlock h2mx1 ipnorm1. Qed.

Lemma ipfnorm1 (U : chsType) p : ipqfnorm p p (\1 : 'End(U)) = 1.
Proof. by rewrite ipfnorm1_cond gt_eqF//; exact: dim_proper. Qed.

Lemma ipqfnorm_exist_cond (U V : chsType) p q (A : 'Hom(U,V)) :
  ipqfnorm p q A = 0 \/
    exists v, hpnorm p v = 1 /\ hpnorm q (A v) = ipqfnorm p q A.
Proof.
move: (ipqnorm_exist p q (h2mx A))=>[v Pv].
have [/eqP E|E] := boolP (v == 0).
  by left; rewrite ipqfnorm.unlock -Pv E normv0 invr0 mulr0.
right; exists (\l_p| v |^-1 *: c2h v); split.
  by rewrite hpnormZ hpnorm.unlock c2hK ger0_norm ?invr_ge0// mulVf// normv_eq0 E.
by rewrite linearZ/= hpnormZ ger0_norm ?invr_ge0// mulrC 
  applyfh c2hK hpnorm.unlock c2hK ipqfnorm.unlock.
Qed.

Lemma ipqfnorm_exist (U : chsType) (V : chsType) p q (A : 'Hom(U,V)) :
  exists v, hpnorm p v = 1 /\ hpnorm q (A v) = ipqfnorm p q A.
Proof.
move: (ipqfnorm_exist_cond p q A)=>[|//].
move=>/normv0_eq0->; exists (default_eb U); 
by rewrite hpnorm_eb lfunE/= !normv0.
Qed.
Definition ipfnorm_exist U V p := @ipqfnorm_exist U V p p.

Lemma ipqfnorm_sup (U V : chsType) p q (f : 'Hom(U,V)) : 
  ipqfnorm p q f = 
    csup [set x | exists v : U, hpnorm p v = 1 /\ hpnorm q (f v) = x].
Proof.
have [dU|] := ltnP 0%N (dim U).
  apply/esym; apply/ExtNumTopology.ubound_supremumE=>/=[|y Py].
    by move=>x/=[v[]Pv <-]; rewrite -[leRHS]mulr1 -Pv; apply ipqfnormP.
  move: (ipqfnorm_exist_cond p q f)=>[|[v [] Pv <-]].
    move: Py=>/[swap]/normv0_eq0->/(_ 0)/=.
    rewrite normv0; apply.
    have PU : (dim U - 1).+1 = dim U by rewrite -addn1 subnK.
    by exists (eb (cast_ord PU ord0)); rewrite hpnorm_eb lfunE/= hpnorm0.  
  move: (Py \h_q|f v|)=>/=; apply; by exists v.
rewrite leqn0=>/eqP dU.
rewrite ipqfnorm.unlock mx_dim0_cond ?dU ?eqxx ?orbT// normv0.
rewrite /csup /ExtNumTopology.etsup.
set A := [set x | _]%classic.
suff -> : A = set0 by rewrite supremum0.
apply/eqP; rewrite -[_ == _]negbK; apply/negP=>/set0P[?].
rewrite /A/==>[[v [/esym/eqP]]]; 
by rewrite hpnorm.unlock mx_dim0_cond ?dU ?eqxx// normv0 oner_eq0.
Qed.

End InducedNorm.

#[global] Hint Extern 0 (is_true (0 <= ipqfnorm _ _ _)) 
  => apply: ipqfnorm_ge0 : core.
#[global] Hint Extern 0 (is_true (ipqfnorm _ _ _ \is Num.nneg)) 
  => apply: ipqfnorm_nneg : core.

Lemma schfnorm_h2mx (p : R) (U V : chsType) (A : 'Hom(U,V)) :
  schfnorm p A = schnorm p (h2mx A).
Proof. by rewrite schfnorm.unlock. Qed.

Section Schfnorm.
Implicit Type (U V W : chsType) (p q r : R).

Lemma schfnorm_plt1E p :
  p < 1 -> @schfnorm p = @schfnorm 0.
Proof. by move=>Pp; rewrite schfnorm.unlock schnorm_plt1E. Qed.

Lemma schfnormUl p U V W (f : 'FI(U,V)) (g : 'Hom(W,U)) :
  schfnorm p (f \o g) = schfnorm p g.
Proof.
by rewrite schfnorm.unlock h2mx_comp schnormUl_cond// -isolf_h2mx is_isolf.
Qed.

Lemma schfnormUr p U V W (f : 'FIv(U,V)) (g : 'Hom(V,W)) :
  schfnorm p (g \o f) = schfnorm p g.
Proof.
by rewrite schfnorm.unlock h2mx_comp schnormUr// -isovlf_h2mx is_isovlf.
Qed.

Lemma onb_schfnorm_h2mx p (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (A : 'Hom(U,V)) :
  schfnorm p A = schnorm p (\matrix_(i,j) [< ov i ; A (ou j) >]).
Proof.
by rewrite schfnorm.unlock onb_operator_coeff schnormUr ?change_onb_unitary//
  schnormUl ?change_onb_adj_unitary.
Qed.

Lemma schfnorm_tr p U V (A : 'Hom(U,V)) :
  schfnorm p (tr_lfun A) = schfnorm p A.
Proof.
by rewrite schfnorm.unlock h2mx_tr schnorm_trmx.
Qed.

Lemma schfnorm_adj p U V (A : 'Hom(U,V)) :
  schfnorm p (A^A) = schfnorm p A.
Proof. by rewrite schfnorm.unlock h2mx_adj schnorm_adjmx. Qed.

Lemma schfnorm_conj p U V (A : 'Hom(U,V)) :
  schfnorm p (conj_lfun A) = schfnorm p A.
Proof. by rewrite schfnorm.unlock h2mx_conj schnorm_conjmx. Qed.

Lemma schfnormM_ge p (q : ecindexType p) U V (A : 'Hom(U,V)) B :
  `| \Tr (A \o B) | <= schfnorm p A * schfnorm q B.
Proof. by rewrite schfnorm.unlock lftrace_ebE h2mx_comp schnormM_ge. Qed.

Lemma schfnormV_existl p (q : ecindexType p) U V (B : 'Hom(U,V)) :
  exists A, `| \Tr (A \o B) | / schfnorm p A = schfnorm q B.
Proof.
move: (schnorm_existsl q (h2mx B))=>[A PA].
by exists (mx2h A); rewrite schfnorm.unlock lftrace_ebE h2mx_comp mx2hK.
Qed.

Lemma schfnormV_existr p (q : ecindexType p) U V (B : 'Hom(U,V)) :
  exists A, `| \Tr (A \o B) | / schfnorm q A = schfnorm p B.
Proof. apply/(schfnormV_existl p). Qed.

Lemma schfnorm_triangle p U V (A B : 'Hom(U,V)) :
  schfnorm p (A + B) <= schfnorm p A + schfnorm p B.
Proof. by rewrite schfnorm.unlock linearD/= schnorm_triangle. Qed.
Definition ler_schfnormD := schfnorm_triangle.

Lemma schfnorm0_eq0 p U V (A : 'Hom(U,V)) :
  schfnorm p A = 0 -> A = 0.
Proof. by rewrite schfnorm.unlock=>/schnorm0_eq0/(f_equal mx2h); rewrite h2mxK mx2h0. Qed.

Lemma schfnormZ p U V (c : C) (A : 'Hom(U,V)) :
  schfnorm p (c *: A) = `|c| * schfnorm p A.
Proof. by rewrite schfnorm.unlock linearZ/= schnormZ. Qed.

HB.instance Definition _ p U V := isVNorm.Build C 'Hom(U,V) (@schfnorm p U V)
  (@schfnorm_triangle p U V) (@schfnorm0_eq0 p U V) (@schfnormZ p U V).

(* inherited properties *)
Section basic_properties.
Variable (p : R) (U V : chsType).

Definition schfnorm0         := @normv0        C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm0P        := @normv0P       C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_eq0      := @normv_eq0     C 'Hom(U,V) (@schfnorm p U V).
Definition schfnormMn        := @normvMn       C 'Hom(U,V) (@schfnorm p U V).
Definition schfnormN         := @normvN        C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_ge0      := @normv_ge0     C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_nneg     := @normv_nneg    C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_real     := @normv_real    C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_gt0      := @normv_gt0     C 'Hom(U,V) (@schfnorm p U V).
Definition ler_schfnormB     := @lev_normB     C 'Hom(U,V) (@schfnorm p U V).
Definition ler_schfdistD     := @lev_distD     C 'Hom(U,V) (@schfnorm p U V).
Definition schfdistC         := @distvC        C 'Hom(U,V) (@schfnorm p U V).
Definition lerB_schfnormD    := @levB_normD    C 'Hom(U,V) (@schfnorm p U V).
Definition lerB_schfdist     := @levB_dist     C 'Hom(U,V) (@schfnorm p U V).
Definition ler_dist_schfdist := @lev_dist_dist C 'Hom(U,V) (@schfnorm p U V).
Definition ler_schfnorm_sum  := @normv_sum     C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_id       := @normv_id      C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_le0      := @normv_le0     C 'Hom(U,V) (@schfnorm p U V).
Definition schfnorm_lt0      := @normv_lt0     C 'Hom(U,V) (@schfnorm p U V).

End basic_properties.

Lemma schfnorm_ge_schf0 p U V (A : 'Hom(U,V)) : schfnorm 0 A <= schfnorm p A.
Proof. by rewrite schfnorm.unlock schnorm_gep0. Qed.
Definition schf0norm_le_schf := schfnorm_ge_schf0.

Lemma schf0norm_ge_schf p U V (A : 'Hom(U,V)) :
  0 <= p -> schfnorm p A / ((\Rank A)%:R `^ p^-1)%:C <= schfnorm 0 A.
Proof. by rewrite schfnorm.unlock lfrankE; exact: schnorm_lep0_rank. Qed.

Lemma schfnorm_le_schf0 p U V (A : 'Hom(U,V)) :
  0 <= p -> schfnorm p A <= ((\Rank A)%:R `^ p^-1)%:C * schfnorm 0 A.
Proof. by rewrite schfnorm.unlock lfrankE; exact: schnorm_p0ge_rank. Qed.

Lemma schfnorm_cvg1R U V (A : 'Hom(U,V)) :
  ((fun p => schfnorm p A) @ 1^'+ --> schfnorm 1 A)%classic.
Proof. by rewrite schfnorm.unlock; exact: schnorm_cvg1R. Qed.

Lemma schfnorm_cvg1 U V (A : 'Hom(U,V)) :
  ((fun p : nat => schfnorm (1+p%:R^-1) A) @ \oo --> schfnorm 1 A)%classic.
Proof. by rewrite schfnorm.unlock; exact: schnorm_cvg1. Qed.

Lemma schfnorm_is_cvg1 U V (A : 'Hom(U,V)) :
  cvgn (fun p : nat => schfnorm (1+p%:R^-1) A).
Proof. by rewrite schfnorm.unlock; exact: schnorm_is_cvg1. Qed.

Lemma schfnorm_cvg0 U V (A : 'Hom(U,V)) :
  ((fun p : nat => schfnorm (p.+1)%:R A) @ \oo --> schfnorm 0 A)%classic.
Proof. by rewrite schfnorm.unlock; exact: schnorm_cvg0. Qed.

Lemma schfnorm_is_cvg0 U V (A : 'Hom(U,V)) :
  cvgn (fun p : nat => schfnorm (p.+1)%:R A).
Proof. by rewrite schfnorm.unlock; exact: schnorm_is_cvg0. Qed.

Lemma schfnorm_formC p U V (A : 'Hom(U,V)) :
  schfnorm p (A^A \o A) = schfnorm p (A \o A^A).
Proof. by rewrite schfnorm.unlock !h2mx_comp h2mx_adj schnorm_formC. Qed.

Lemma continuous_schfnorm p U V (A : 'Hom(U,V)) :
  1 < p -> {for p, continuous (fun p0 : R => schfnorm p0 A)}.
Proof. by rewrite schfnorm.unlock; exact: continuous_schnorm. Qed.

Lemma schfnorm_nincr (p1 p2 : R) U V (A : 'Hom(U,V)) :
  1 <= p1 <= p2 -> schfnorm p1 A >= schfnorm p2 A.
Proof. by rewrite schfnorm.unlock; exact: schnorm_nincr. Qed.

Lemma schfnorm_ndecr (p1 p2 : R) U V (A : 'Hom(U,V)) :
  1 <= p1 <= p2 ->     schfnorm p1 A / ((\Rank A)%:R `^ p1^-1)%:C 
                    <= schfnorm p2 A / ((\Rank A)%:R `^ p2^-1)%:C.
Proof. by rewrite schfnorm.unlock lfrankE; exact: schnorm_ndecr. Qed.

Lemma schfnorm1_plt1 p U  :
  p < 1 -> schfnorm p (\1 : 'End(U)) = (dim U != 0)%:R.
Proof. by rewrite schfnorm.unlock h2mx1; exact: schnorm1_plt1. Qed.

Lemma schfnorm1_pge1 p U :
  1 <= p -> schfnorm p (\1 : 'End(U)) = ((dim U)%:R `^ p^-1)%:C.
Proof. by rewrite schfnorm.unlock h2mx1; exact: schnorm1_pge1. Qed.

Lemma schfnorm_tens p U V W T (UW : tchsType U W) (VT : tchsType V T) A B :
  schfnorm p (A \⊗ B : 'Hom(UW,VT)) = schfnorm p A * schfnorm p B.
Proof.
by rewrite schfnorm.unlock tenf_h2mx 
  schnormUr// schnormUl_cond// schnorm_tens.
Qed.

Lemma schfnorm_swapl p U V W T (UW : tchsType U W) (VT : tchsType V T) (TV : tchsType T V) 
  (A : 'Hom(UW,VT)) : schfnorm p (swapf \o A : 'Hom(UW,TV)) = schfnorm p A.
Proof.
rewrite schfnorm.unlock h2mx_comp swapf_h2mx -!mulmxA.
by rewrite !schnormUl_cond// ?adjmxK// swapmx_adj swapmx_unitary.
Qed.

Lemma schfnorm_swapr p U V W T (UW : tchsType U W) (VT : tchsType V T) (WU : tchsType W U) 
  (A : 'Hom(UW,VT)) : schfnorm p (A \o swapf : 'Hom(WU,VT)) = schfnorm p A.
Proof.
rewrite schfnorm.unlock h2mx_comp swapf_h2mx !mulmxA.
by rewrite !schnormUr// ?adjmxK// swapmx_unitary.
Qed.

Lemma schfnorm_swap p U V W T (UW : tchsType U W) (VT : tchsType V T) (WU : tchsType W U) 
  (TV : tchsType T V) (A : 'Hom(UW,VT)) :
    schfnorm p (swapf \o A \o swapf : 'Hom(WU,TV)) = schfnorm p A.
Proof. by rewrite schfnorm_swapr schfnorm_swapl. Qed.

Lemma schfnorm_ptracef1_plt1 p U V W (UV : tchsType U V) (UW : tchsType U W) (A : 'Hom(UV,UW)) :
  p < 1 -> schfnorm p (ptracef1 A) <= (dim U)%:R * schfnorm p A.
Proof.
rewrite schfnorm.unlock ptracef1_h2mx=>P.
apply/(le_trans (schnorm_ptrace1_plt1 _ P)).
by rewrite schnormUr// schnormUl_cond// adjmxK.
Qed.

Lemma schfnorm_ptracef2_plt1 p U V W (UV : tchsType U V) (UW : tchsType W V) (A : 'Hom(UV,UW)) :
  p < 1 -> schfnorm p (ptracef2 A) <= (dim V)%:R * schfnorm p A.
Proof.
rewrite schfnorm.unlock ptracef2_h2mx=>P.
apply/(le_trans (schnorm_ptrace2_plt1 _ P)).
by rewrite schnormUr// schnormUl_cond// adjmxK.
Qed.

Lemma schfnorm_ptracef1_pge1 p U V W (UV : tchsType U V) (UW : tchsType U W) (A : 'Hom(UV,UW)) :
  1 <= p -> schfnorm p (ptracef1 A) <= (((dim U)%:R) `^ ((p-1)/p))%:C * schfnorm p A.
Proof.
rewrite schfnorm.unlock ptracef1_h2mx=>P.
apply/(le_trans (schnorm_ptrace1_pge1 _ P)).
by rewrite schnormUr// schnormUl_cond// adjmxK.
Qed.

Lemma schfnorm_ptracef2_pge1 p U V W (UV : tchsType U V) (UW : tchsType W V) (A : 'Hom(UV,UW)) :
  1 <= p -> schfnorm p (ptracef2 A) <= (((dim V)%:R) `^ ((p-1)/p))%:C * schfnorm p A.
Proof.
rewrite schfnorm.unlock ptracef2_h2mx=>P.
apply/(le_trans (schnorm_ptrace2_pge1 _ P)).
by rewrite schnormUr// schnormUl_cond// adjmxK.
Qed.

Lemma schfnorm_hoelder_gen p q r U V W (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  (0 <= p) -> (0 <= q) -> ((r == 0) || (1 <= r)) -> 
  (p^-1 + q^-1 = r^-1)%R ->
  schfnorm r (A \o B) <= schfnorm p A * schfnorm q B.
Proof. by rewrite schfnorm.unlock h2mx_comp; exact: schnorm_hoelder_gen. Qed.

Lemma schfnorm_hoelder p (q : ecindexType p) U V W (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  schfnorm 1 (A \o B) <= schfnorm p A * schfnorm q B.
Proof. by rewrite schfnorm.unlock h2mx_comp; exact: schnorm_hoelder. Qed.

Lemma schfnormMr p U V W (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  schfnorm p (A \o B) <= schfnorm 0 A * schfnorm p B.
Proof. by rewrite schfnorm.unlock h2mx_comp; exact: schnormM0r. Qed.

Lemma schfnormMl p U V W (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  schfnorm p (A \o B) <= schfnorm p A * schfnorm 0 B.
Proof. by rewrite schfnorm.unlock h2mx_comp; exact: schnormM0l. Qed.

Lemma schfnormM p U V W (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  schfnorm p (A \o B) <= schfnorm p A * schfnorm p B.
Proof. by rewrite schfnorm.unlock h2mx_comp; exact: schnormM. Qed.

Lemma schfnorm_outp_ns p U V (u : 'NS(U)) (v : 'NS(V)) :
  schfnorm p [> u ; v <] = 1.
Proof.
pose fu (W : chsType) (w : 'NS(W)) (i : 'I_1) := w : (W : hermitianType).
have fu_dot W w : forall i j, [< fu W w i ; fu W w j >] = (i == j)%:R.
  by move=>i j; rewrite ns_dot !ord1 eqxx.
pose ou1 W w := ponb_ext (PONB_Build (fu_dot W w)).
move: (fun W w => @onb_card _ _ (ou1 W w))=>/= Pu.
pose ou2 W w i := ou1 W w (enum_val (cast_ord (esym (Pu W w)) i)).
have ou_dot W w : forall i j, [< ou2 W w i ; ou2 W w j >] = (i == j)%:R.
  by move=>i j /=; rewrite /ou2 onb_dot (inj_eq enum_val_inj) 
    (inj_eq (@cast_ord_inj _ _ _)) eq_sym.
pose ou W w := ONB_Build (ou_dot W w) (card_ord _).
pose ui W w := cast_ord (Pu W w) (enum_rank (inl 0)).
have uE W w : ou W w (ui W w) = w by rewrite -ONB_BuildE /ou2 /ou1 
  cast_ord_comp cast_ord_id enum_rankK ponb_extE.
rewrite (onb_schfnorm_h2mx p (ou V v) (ou U u)) onb_coeff_outp.
have Eu : (\col_i [< ou U u i ; u >]) = delta_mx (ui U u) 0.
  by apply/matrixP=>i j; rewrite !mxE -(@uE U u) onb_dot ord1 eqxx andbT.
have Ev : (\col_i [< ou V v i ; v >]) = delta_mx (ui V v) 0.
  by apply/matrixP=>i j; rewrite !mxE -(@uE V v) onb_dot ord1 eqxx andbT.
by rewrite Eu Ev adjmx_delta mul_delta_mx schnorm_delta.
Qed.

Lemma schfnorm_outp p U V (u : U) (v : V) :
  schfnorm p [> u ; v <] = `|u| * `|v|.
Proof.
have [->|/eqP Pu] := (@eqP _ u 0); first by rewrite linear0l normv0 normr0 mul0r.
have [->|/eqP Pv] := (@eqP _ v 0); first by rewrite linear0r normv0 normr0 mulr0.
pose nu := `|u|^-1 *: u.
have nun : [< nu; nu >] = 1.
  change ([< normd u ; normd u >] = 1).
  by rewrite dotp_norm norm_normd Pu expr1n.
pose nv := `|v|^-1 *: v.
have nvn : [< nv; nv >] = 1.
  change ([< normd v ; normd v >] = 1).
  by rewrite dotp_norm norm_normd Pv expr1n.
pose pu : 'NS(U) := NS_Build nun.
pose pv : 'NS(V) := NS_Build nvn.
have {1}-> : u = `|u| *: (pu : (U : hermitianType)).
  by rewrite -NS_BuildE scalerA mulfV ?scale1r// normr_eq0.
have {1}-> : v = `|v| *: (pv : (V : hermitianType)).
  by rewrite -NS_BuildE scalerA mulfV ?scale1r// normr_eq0.
by rewrite outpZl outpZr !schfnormZ schfnorm_outp_ns mulr1 conj_Creal ?normr_real ?normr_id.
Qed.

Lemma schfnorm_existl p (q : ecindexType p) (U V : chsType) (B : 'Hom(U,V)) :
  exists2 A, schfnorm p A = 1 & `| \Tr (A \o B) | = schfnorm q B.
Proof.
move: (schfnormV_existl q B)=>[A].
have [->|/eqP PA PB] := @eqP _ (\S_p|A|) 0.
  rewrite invr0 mulr0=>/esym/normv0_eq0->.
  exists [> default_eb U ; default_eb V <];
  by rewrite ?schfnorm_outp_ns// comp_lfun0r normv0 linear0 normr0.
exists (\S_p|A|^-1 *: A).
  by rewrite normvZ/= ger0_norm ?invr_ge0 ?normv_ge0// mulVf.
by rewrite linearZl/= linearZ/= normrM ger0_norm 1?mulrC// invr_ge0 normv_ge0.
Qed.

Lemma schfnorm_existr p (q : ecindexType p) (U V : chsType) (B : 'Hom(U,V)) :
  exists2 A, schfnorm q A = 1 & `| \Tr (A \o B) | = schfnorm p B.
Proof. apply/(schfnorm_existl p). Qed.

Lemma schfnorm_iso_pge1 p U V (A : 'Hom(U, V)) :
  1 <= p -> A \is isolf -> schfnorm p A = ((dim U)%:R `^ p^-1)%:C.
Proof.
move=>Pp P; move: {+}P; rewrite qualifE=>/unitarymxP; rewrite -adjmxE adjmxK=>PA.
rewrite schfnorm.unlock (schnormf_pge1_E (@leqnn _))// majorization.svd_fRE/=.
have Pi (i : 'I_(\rank (h2mx A))) : svd_f (h2mx A) i = 1.
  case: i=>i; rewrite -rank_formV PA=>Pi.
  apply/(@pexpIrn _ 2)=>//; rewrite ?nnegrE// -svd_f_formV PA.
  move: (svds_d_scale (dim U) (1 : C));
  move=>/matrixP/(_ 0 (widen_ord (rank_leq_col _) (Ordinal Pi))).
  by rewrite mxE svds_dE/= expr1n normr1.
under eq_bigr do rewrite Pi/= powR1.
by rewrite sumr_const card_ord -[in RHS](isolf_rank P) lfrank.unlock.
Qed.

Lemma schfnorm_isov_pge1 p U V (A : 'Hom(U, V)) :
  1 <= p -> A \is isovlf -> schfnorm p A = ((dim V)%:R `^ p^-1)%:C.
Proof.
move=>Pp; rewrite -isolf_adj=>/(schfnorm_iso_pge1 Pp).
by rewrite schfnorm_adj.
Qed.

Lemma schfnormPV p U V (A : 'Hom(U, V)) (v : U) :
  `| A v | / `| v | <= schfnorm p A.
Proof.
rewrite schfnorm.unlock !hnorm_l2norm applyfh c2hK.
apply/(le_trans (i2normPV _ _)).
by rewrite i2norm_sch0norm schnorm_gep0.
Qed.

Lemma schfnormP p U V (A : 'Hom(U, V)) (v : U) :
  `| A v | <= schfnorm p A * `| v |.
Proof.
rewrite schfnorm.unlock !hnorm_l2norm applyfh c2hK.
apply/(le_trans (i2normP _ _)).
by rewrite i2norm_sch0norm ler_wpM2r// schnorm_gep0.
Qed.

Definition opfnorm0 := schfnorm0 0.
Definition opfnorm0P := schfnorm0P 0.
Definition opfnorm_eq0 := schfnorm_eq0 0.
Definition opfnormMn := schfnormMn 0.
Definition opfnormN := schfnormN 0.
Definition opfnorm_ge0 := schfnorm_ge0 0.
Definition opfnorm_nneg := schfnorm_nneg 0.
Definition opfnorm_real := schfnorm_real 0.
Definition opfnorm_gt0 := schfnorm_gt0 0.
Definition ler_opfnormB := ler_schfnormB 0.
Definition ler_opfdistD := ler_schfdistD 0.
Definition opfdistC := schfdistC 0.
Definition lerB_opfnormD := lerB_schfnormD 0.
Definition lerB_opfdist := lerB_schfdist 0.
Definition ler_dist_opfdist := ler_dist_schfdist 0.
Definition ler_opfnorm_sum := ler_schfnorm_sum 0.
Definition opfnorm_id := schfnorm_id 0.
Definition opfnorm_le0 := schfnorm_le0 0.
Definition opfnorm_lt0 := schfnorm_lt0 0.
Definition opfnormUl := schfnormUl 0.
Definition opfnormUr := schfnormUr 0.
Definition onb_opfnorm_h2mx := onb_schfnorm_h2mx 0.
Definition opfnorm_h2mx := schfnorm_h2mx 0.
Definition opfnorm_tr := schfnorm_tr 0.
Definition opfnorm_adj := schfnorm_adj 0.
Definition opfnorm_conj := schfnorm_conj 0.
Definition opfnorm_triangle := schfnorm_triangle 0.
Definition ler_opfnormD := opfnorm_triangle.
Definition opfnorm0_eq0 := schfnorm0_eq0 (p := 0).
Definition opfnormZ := schfnormZ 0.
Definition opfnorm_formC := schfnorm_formC 0.
Definition opfnorm_tens := schfnorm_tens 0.
Definition opfnorm_swapl := schfnorm_swapl 0.
Definition opfnorm_swapr := schfnorm_swapr 0.
Definition opfnorm_swap := schfnorm_swap 0.
Definition opfnormM := schfnormM 0.
Definition opfnorm_outp_ns := schfnorm_outp_ns 0.
Definition opfnorm_outp := schfnorm_outp 0.
Definition opfnormPV := schfnormPV 0.
Definition opfnormP := schfnormP 0.

Definition trfnorm0 := schfnorm0 1.
Definition trfnorm0P := schfnorm0P 1.
Definition trfnorm_eq0 := schfnorm_eq0 1.
Definition trfnormMn := schfnormMn 1.
Definition trfnormN := schfnormN 1.
Definition trfnorm_ge0 := schfnorm_ge0 1.
Definition trfnorm_nneg := schfnorm_nneg 1.
Definition trfnorm_real := schfnorm_real 1.
Definition trfnorm_gt0 := schfnorm_gt0 1.
Definition ler_trfnormB := ler_schfnormB 1.
Definition ler_trfdistD := ler_schfdistD 1.
Definition trfdistC := schfdistC 1.
Definition lerB_trfnormD := lerB_schfnormD 1.
Definition lerB_trfdist := lerB_schfdist 1.
Definition ler_dist_trfdist := ler_dist_schfdist 1.
Definition ler_trfnorm_sum := ler_schfnorm_sum 1.
Definition trfnorm_id := schfnorm_id 1.
Definition trfnorm_le0 := schfnorm_le0 1.
Definition trfnorm_lt0 := schfnorm_lt0 1.
Definition trfnormUl := schfnormUl 1.
Definition trfnormUr := schfnormUr 1.
Definition onb_trfnorm_h2mx := onb_schfnorm_h2mx 1.
Definition trfnorm_h2mx := schfnorm_h2mx 1.
Definition trfnorm_tr := schfnorm_tr 1.
Definition trfnorm_adj := schfnorm_adj 1.
Definition trfnorm_conj := schfnorm_conj 1.
Definition trfnorm_triangle := schfnorm_triangle 1.
Definition ler_trfnormD := trfnorm_triangle.
Definition trfnorm0_eq0 := schfnorm0_eq0 (p := 1).
Definition trfnormZ := schfnormZ 1.
Definition trfnorm_formC := schfnorm_formC 1.
Definition trfnorm_tens := schfnorm_tens 1.
Definition trfnorm_swapl := schfnorm_swapl 1.
Definition trfnorm_swapr := schfnorm_swapr 1.
Definition trfnorm_swap := schfnorm_swap 1.
Definition trfnormMr := schfnormMr 1.
Definition trfnormMl := schfnormMl 1.
Definition trfnormM := schfnormM 1.
Definition trfnorm_outp_ns := schfnorm_outp_ns 1.
Definition trfnorm_outp := schfnorm_outp 1.
Definition trfnormPV := schfnormPV 1.
Definition trfnormP := schfnormP 1.

Definition fbfnorm0 := schfnorm0 2.
Definition fbfnorm0P := schfnorm0P 2.
Definition fbfnorm_eq0 := schfnorm_eq0 2.
Definition fbfnormMn := schfnormMn 2.
Definition fbfnormN := schfnormN 2.
Definition fbfnorm_ge0 := schfnorm_ge0 2.
Definition fbfnorm_nneg := schfnorm_nneg 2.
Definition fbfnorm_real := schfnorm_real 2.
Definition fbfnorm_gt0 := schfnorm_gt0 2.
Definition ler_fbfnormB := ler_schfnormB 2.
Definition ler_fbfdistD := ler_schfdistD 2.
Definition fbfdistC := schfdistC 2.
Definition lerB_fbfnormD := lerB_schfnormD 2.
Definition lerB_fbfdist := lerB_schfdist 2.
Definition ler_dist_fbfdist := ler_dist_schfdist 2.
Definition ler_fbfnorm_sum := ler_schfnorm_sum 2.
Definition fbfnorm_id := schfnorm_id 2.
Definition fbfnorm_le0 := schfnorm_le0 2.
Definition fbfnorm_lt0 := schfnorm_lt0 2.
Definition fbfnormUl := schfnormUl 2.
Definition fbfnormUr := schfnormUr 2.
Definition onb_fbfnorm_h2mx := onb_schfnorm_h2mx 2.
Definition fbfnorm_h2mx := schfnorm_h2mx 2.
Definition fbfnorm_tr := schfnorm_tr 2.
Definition fbfnorm_adj := schfnorm_adj 2.
Definition fbfnorm_conj := schfnorm_conj 2.
Definition fbfnorm_triangle := schfnorm_triangle 2.
Definition ler_fbfnormD := fbfnorm_triangle.
Definition fbfnorm0_eq0 := schfnorm0_eq0 (p := 2).
Definition fbfnormZ := schfnormZ 2.
Definition fbfnorm_formC := schfnorm_formC 2.
Definition fbfnorm_tens := schfnorm_tens 2.
Definition fbfnorm_swapl := schfnorm_swapl 2.
Definition fbfnorm_swapr := schfnorm_swapr 2.
Definition fbfnorm_swap := schfnorm_swap 2.
Definition fbfnormMr := schfnormMr 2.
Definition fbfnormMl := schfnormMl 2.
Definition fbfnormM := schfnormM 2.
Definition fbfnorm_outp_ns := schfnorm_outp_ns 2.
Definition fbfnorm_outp := schfnorm_outp 2.
Definition fbfnormPV := schfnormPV 2.
Definition fbfnormP := schfnormP 2.

Lemma opfnorm_i2f (U V : chsType) : @schfnorm 0 U V = @ipqfnorm 2 2 U V.
Proof.
by apply/funext=>A; rewrite opfnorm_h2mx ipqfnorm.unlock sch0norm_i2norm.
Qed.

Lemma i2fnorm_opf (U V : chsType) : @ipqfnorm 2 2 U V = @schfnorm 0 U V.
Proof. by rewrite opfnorm_i2f. Qed.

Lemma opfnormM_ge U V (A : 'Hom(U,V)) B :
  `| \Tr (A \o B) | <= opfnorm A * trfnorm B.
Proof. exact: schfnormM_ge. Qed.

Lemma opfnormV_exist U V (B : 'Hom(U,V)) :
  exists A, `| \Tr (A \o B) | / trfnorm A = opfnorm B.
Proof. exact: schfnormV_existl. Qed.

Lemma opfnorm_exist (U V : chsType) (B : 'Hom(U,V)) :
  exists2 A, trfnorm A = 1 & `| \Tr (A \o B) | = opfnorm B.
Proof. exact: schfnorm_existl. Qed.

Definition opfnorm_le_schf := schfnorm_ge_schf0.
Definition opfnorm_ge_schf := schf0norm_ge_schf.
Definition schfnorm_le_opf := schfnorm_le_schf0.

Lemma opfnorm1_cond U : opfnorm (\1 : 'End(U)) = (dim U != 0)%:R.
Proof. by rewrite schfnorm1_plt1. Qed.

Lemma opfnorm1 (U : chsType) : opfnorm (\1 : 'End(U)) = 1.
Proof. by rewrite schfnorm1_plt1// -lt0n dim_proper. Qed.

Lemma opfnorm_ptracef1 U V W (UV : tchsType U V) (UW : tchsType U W) (A : 'Hom(UV,UW)) :
  opfnorm (ptracef1 A) <= (dim U)%:R * opfnorm A.
Proof. by apply/schfnorm_ptracef1_plt1. Qed.

Lemma opfnorm_ptracef2 U V W (UV : tchsType U V) (UW : tchsType W V) (A : 'Hom(UV,UW)) :
  opfnorm (ptracef2 A) <= (dim V)%:R * opfnorm A.
Proof. by apply/schfnorm_ptracef2_plt1. Qed.

Lemma opfnormPV_exist U V (A : 'Hom(U, V)) :
       exists v : U, `| A v | / `| v | = \Op| A |.
Proof.
move: (i2norm_exist (h2mx A))=>[v Pv].
exists (c2h v); rewrite schfnorm.unlock sch0norm_i2norm.
by rewrite !hnorm_l2norm applyfh !c2hK.
Qed.

Lemma opfnormP_exist (U : chsType) V (A : 'Hom(U, V)) :
       exists2 v : U, `|v| = 1 & `| A v | = \Op| A |.
Proof.
move: (opfnormPV_exist A)=>[v Pv].
case E: (v == 0).
  move: E Pv=>/eqP->; rewrite linear0 normr0 mul0r.
  move=>/esym/normv0_eq0=>->.
  exists (default_eb U); 
  by rewrite ?default_eb_norm// lfunE/= normr0 normv0.
exists (`| v |^-1 *: v).
  change (`| normd v | = 1).
  by rewrite norm_normd E.
by rewrite linearZ/= hnormZ normfV normr_id mulrC.
Qed.

Lemma opfnorm_dot_ns U V (A : 'Hom(U, V)) (u : 'NS(U)) (v : 'NS(V)) :
  `| [< (v : (V : hermitianType)) ; A (u : (U : hermitianType)) >] | <= \Op| A |.
Proof.
apply/(le_trans (hnorm_cauchy _ _))/(le_trans _ (opfnormPV A (u : (U : hermitianType)))).
by rewrite !ns_norm mul1r divr1.
Qed.

Lemma opfnorm_dot U V (A : 'Hom(U, V)) u v :
  `| [< v ; A u >] | <= `|v| * \Op| A | * `|u|.
Proof.
rewrite -mulrA; apply/(le_trans (hnorm_cauchy _ _))/ler_wpM2l=>//.
by apply/opfnormP.
Qed.

Lemma opfnorm_existr V (U W : chsType) (M : 'Hom(U,V)) : 
  exists2 A : 'Hom(W,U), (fbfnorm A = 1) & (fbfnorm (M \o A) = opfnorm M).
Proof.
case E: (dim V == 0).
  exists [> default_eb U; default_eb W <];
  by rewrite ?fbfnorm_outp_ns// schfnorm.unlock !mx_dim0_cond ?E// !normv0.
have PE : dim V = (dim V - 1).+1 := esym (@dim_proper_cast V).
move: (i2norm_existsr (castmx (PE, esym dim_proper_cast) (h2mx M)) (dim W - 1))=>[A PA1 PA2].
exists (mx2h (castmx (dim_proper_cast, dim_proper_cast) A)).
  by rewrite schfnorm.unlock mx2hK schnorm_castmx fbnorm_l2norm.
rewrite schfnorm.unlock h2mx_comp mx2hK fbnorm_l2norm castmx_mulrG lpnorm_castmx.
move: PA2; rewrite [in X in X -> _]castmx_mullG lpnorm_castmx 
  esymK castmx_mulrG lpnorm_castmx=>->.
by rewrite ipqnorm_castmx sch0norm_i2norm.
Qed.

Lemma opfnorm_existl (U V : chsType) W (M : 'Hom(W,U)) : 
  exists2 A : 'Hom(U,V), (fbfnorm A = 1) & (fbfnorm (A \o M) = opfnorm M).
Proof.
move: (opfnorm_existr V M^A)=>[A PA1 PA2].
by exists A^A; rewrite -fbfnorm_adj ?adjfK// adjf_comp adjfK PA2 opfnorm_adj.
Qed.

Lemma opfnorm_iso_cond U V (A : 'Hom(U, V)) :
  A \is isolf -> opfnorm A = (dim U != 0)%:R.
Proof.
rewrite isolf_h2mx schfnorm.unlock=>/i2norm_unitary; 
by rewrite i2norm_adjmx sch0norm_i2norm.
Qed.

Lemma opfnorm_isof_cond U V (A : 'FI(U, V)) :
  opfnorm A = (dim U != 0)%:R.
Proof. by apply/opfnorm_iso_cond/is_isolf. Qed.

Lemma opfnorm_iso (U : chsType) V (A : 'Hom(U, V)) :
  A \is isolf -> opfnorm A = 1.
Proof. by move=>/opfnorm_iso_cond->; rewrite gtn_eqF ?dim_proper. Qed.

Lemma opfnorm_isof (U : chsType) V (A : 'FI(U, V)) :
  opfnorm A = 1.
Proof. by apply/opfnorm_iso/is_isolf. Qed.

Lemma opfnorm_isov_cond U V (A : 'Hom(U, V)) :
  A \is isovlf -> opfnorm A = (dim V != 0)%:R.
Proof. by move=>PA; rewrite -opfnorm_adj opfnorm_iso_cond ?isolf_adj. Qed.

Lemma opfnorm_isovf_cond U V (A : 'FIv(U, V)) :
  opfnorm A = (dim V != 0)%:R.
Proof. by apply/opfnorm_isov_cond/is_isovlf. Qed.

Lemma opfnorm_isov U (V : chsType) (A : 'Hom(U, V)) :
  A \is isovlf -> opfnorm A = 1.
Proof. by move=>PA; rewrite -opfnorm_adj opfnorm_iso ?isolf_adj. Qed.

Lemma opfnorm_isovf U (V : chsType) (A : 'FIv(U, V)) :
  opfnorm A = 1.
Proof. by apply/opfnorm_isov/is_isovlf. Qed.

Lemma opfnorm_unitary_cond U (A : 'End(U)) :
  A \is unitarylf -> opfnorm A = (dim U != 0)%:R.
Proof. by apply/opfnorm_iso_cond. Qed.

Lemma opfnorm_unitaryf_cond U (A : 'FU(U)) :
  opfnorm A = (dim U != 0)%:R.
Proof. by apply/opfnorm_isof_cond. Qed.

Lemma opfnorm_unitary (U : chsType) (A : 'End(U)) :
  A \is unitarylf -> opfnorm A = 1.
Proof. by apply/opfnorm_iso. Qed.

Lemma opfnorm_unitaryf (U : chsType) (A : 'FU(U)) :
  opfnorm A = 1.
Proof. by apply/opfnorm_unitary/is_unitarylf. Qed.

Definition opfnorm_le_trf := (opfnorm_le_schf 1).
Definition trfnorm_ge_opf := opfnorm_le_trf.
Definition opfnorm_le_fbf := (opfnorm_le_schf 2).
Definition fbfnorm_ge_opf := opfnorm_le_fbf.

Lemma opfnorm_ge_trf U V (A : 'Hom(U, V)) :
  trfnorm A / (\Rank A)%:R <= opfnorm A.
Proof. by move: (schf0norm_ge_schf A ler01); rewrite invr1 powRr1// natrC. Qed.

Lemma opfnorm_ge_fbf U V (A : 'Hom(U, V)) :
  fbfnorm A / sqrtC (\Rank A)%:R <= opfnorm A.
Proof. by move: (@schf0norm_ge_schf 2 _ _ A); rewrite powR12_sqrtCV ?natrC//; apply. Qed.

Lemma trfnorm_le_opf U V (A : 'Hom(U, V)) :
  trfnorm A <=  (\Rank A)%:R * opfnorm A.
Proof. by move: (schfnorm_le_schf0 A ler01); rewrite invr1 powRr1// natrC. Qed.

Lemma fbfnorm_le_opf U V (A : 'Hom(U, V)) :
  fbfnorm A <= sqrtC (\Rank A)%:R * opfnorm A.
Proof. by move: (@schfnorm_le_schf0 2 _ _ A); rewrite powR12_sqrtCV ?natrC//; apply. Qed.

Lemma trfnorm_ge_schf p U V (B : 'Hom(U,V)) :
  schfnorm p B <= trfnorm B.
Proof.
have [Pp|Pp] := ltP p 1.
  by rewrite schfnorm_plt1E// opfnorm_le_trf.
by apply/schfnorm_nincr; rewrite Pp lexx.
Qed.
Definition schfnorm_le_trf := trfnorm_ge_schf.

Lemma trfnorm_le_schf p U V (B : 'Hom(U,V)) :
  1 <= p -> trfnorm B <= ((\Rank B)%:R `^ (1-p^-1))%:C * schfnorm p B.
Proof.
move=>Pp; move: (@schfnorm_ndecr 1 p _ _ B); rewrite Pp lexx=>/(_ isT).
have [|Pr] := boolP (\Rank B == 0)%N.
  by rewrite ranklf_eq0=>/eqP->; rewrite !normv0 mulr0.
rewrite invr1 ler_pdivrMr; last first.
by rewrite -mulrA mulrC -realcI -realcM -powRN -powRD 1?addrC// pnatr_eq0 Pr implybT.
by rewrite powRr1// natrC ltr0n lt0n.
Qed.

Lemma schfnorm_ge_trf p U V (B : 'Hom(U,V)) :
  1 <= p -> trfnorm B / ((\Rank B)%:R `^ (1-p^-1))%:C <= schfnorm p B.
Proof.
have [+ _|Pr Pp] := boolP (\Rank B == 0)%N.
  by rewrite ranklf_eq0=>/eqP->; rewrite !normv0 mul0r.
rewrite ler_pdivrMr 1?mulrC ?trfnorm_le_schf// ltc0R powR_gt0// ltr0n.
by rewrite lt0n.
Qed.

Lemma trfnorm_ge_fbf U V (A : 'Hom(U, V)) :
  fbfnorm A <= trfnorm A.
Proof. by apply/trfnorm_ge_schf. Qed.

Lemma trfnorm_le_fbf U V (A : 'Hom(U, V)) :
  trfnorm A <= sqrtC (\Rank A)%:R * fbfnorm A.
Proof.
apply/(le_trans (trfnorm_le_schf (p := 2) _ _)); first by rewrite mulr2n lerDl.
by rewrite [X in X - _]splitr div1r addrK powR12_sqrtCV// natrC.
Qed.

Lemma fbfnorm_le_trf  U V (A : 'Hom(U, V)) :
  trfnorm A / sqrtC (\Rank A)%:R <= fbfnorm A.
Proof.
case E: (\Rank A == 0).
  by move: E; rewrite ranklf_eq0=>/eqP->; rewrite !schfnorm0 mul0r.
by rewrite ler_pdivrMr 1?mulrC ?trfnorm_le_fbf// sqrtC_gt0 ltr0n lt0n E.
Qed.

Lemma fbfnorm1 U : fbfnorm (\1 : 'End(U)) = sqrtC ((dim U)%:R).
Proof. by rewrite schfnorm1_pge1 ?ler1n// powR12_sqrtCV// natrC. Qed.

Lemma trfnorm1 U : trfnorm (\1 : 'End(U)) = (dim U)%:R.
Proof. by rewrite schfnorm1_pge1// invr1 powRr1// natrC. Qed.

Lemma fbfnorm_ptracef1 U V W (UV : tchsType U V) (UW : tchsType U W) (A : 'Hom(UV,UW)) :
  fbfnorm (ptracef1 A) <= sqrtC (dim U)%:R * fbfnorm A.
Proof. 
apply/(le_trans (schfnorm_ptracef1_pge1 _ _));
by rewrite ?ler1n// {1}mulr2n addrK div1r powR12_sqrtCV// natrC.
Qed.

Lemma fbfnorm_ptracef2 U V W (UV : tchsType U V) (UW : tchsType W V) (A : 'Hom(UV,UW)) :
  fbfnorm (ptracef2 A) <= sqrtC (dim V)%:R * fbfnorm A.
Proof. 
apply/(le_trans (schfnorm_ptracef2_pge1 _ _));
by rewrite ?ler1n// {1}mulr2n addrK div1r powR12_sqrtCV// natrC.
Qed.

Lemma trfnorm_ptrace1 U V W (UV : tchsType U V) (UW : tchsType U W) (A : 'Hom(UV,UW)) :
  trfnorm (ptracef1 A) <= trfnorm A.
Proof.
apply/(le_trans (schfnorm_ptracef1_pge1 _ _))=>//.
by rewrite subrr mul0r powRr0 mul1r.
Qed.

Lemma trfnorm_ptracef2 U V W (UV : tchsType U V) (UW : tchsType W V) (A : 'Hom(UV,UW)) :
  trfnorm (ptracef2 A) <= trfnorm A.
Proof.
apply/(le_trans (schfnorm_ptracef2_pge1 _ _))=>//.
by rewrite subrr mul0r powRr0 mul1r.
Qed.

Lemma fbfnorm_dotV U V (A : 'Hom(U,V)) :
  fbfnorm A = sqrtC (\Tr (A^A \o A)).
Proof. by rewrite schfnorm.unlock fbnorm_dotV lftrace_ebE h2mx_comp h2mx_adj. Qed.

Lemma fbfnorm_dot U V (A : 'Hom(U,V)) :
  fbfnorm A = sqrtC (\Tr (A \o A^A)).
Proof. by rewrite fbfnorm_dotV lftraceC. Qed.

Lemma fbfnormM_ge U V (A : 'Hom(U,V)) B :
  `|\Tr (A \o B)| <= \Fb| A | * \Fb| B |.
Proof. by apply schfnormM_ge. Qed.

Lemma trfnormM_ge U V (A : 'Hom(U,V)) B :
  `| \Tr (A \o B) | <= \Tr| A | * \Op| B |.
Proof. by apply schfnormM_ge. Qed.

Lemma fbfnormV_exist U V (B : 'Hom(U,V)) :
  exists A, `| \Tr (A \o B) | / fbfnorm A = fbfnorm B.
Proof. exact: schfnormV_existl. Qed.

Lemma fbfnorm_exist (U V : chsType) (B : 'Hom(U,V)) :
  exists2 A, fbfnorm A = 1 & `| \Tr (A \o B) | = fbfnorm B.
Proof. exact: schfnorm_existl. Qed.

Lemma trfnormV_exist U V (B : 'Hom(U,V)) :
  exists A, `| \Tr (A \o B) | / opfnorm A = trfnorm B.
Proof. exact: schfnormV_existl. Qed.

Lemma trfnorm_exist (U V : chsType) (B : 'Hom(U,V)) :
  exists2 A, opfnorm A = 1 & `| \Tr (A \o B) | = trfnorm B.
Proof. exact: schfnorm_existl. Qed.

Lemma opfnorm_h2mx_i2 (U V : chsType) (A : 'Hom(U,V)) :
  opfnorm A = i2norm (h2mx A).
Proof. by rewrite opfnorm_h2mx sch0norm_i2norm. Qed.

Lemma fbfnorm_h2mx_l2 (U V : chsType) (A : 'Hom(U,V)) :
  fbfnorm A = l2norm (h2mx A).
Proof. by rewrite fbfnorm_h2mx fbnorm_l2norm. Qed.

Lemma onb_opfnorm_h2mx_i2 (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V)) (A : 'Hom(U,V)) :
  opfnorm A = i2norm (\matrix_(i,j) [< ov i ; A (ou j) >]).
Proof. by rewrite (onb_opfnorm_h2mx ou ov) sch0norm_i2norm. Qed.

Lemma onb_fbfnorm_h2mx_l2 (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V)) (A : 'Hom(U,V)) :
  fbfnorm A = l2norm (\matrix_(i,j) [< ov i ; A (ou j) >]).
Proof. by rewrite (onb_fbfnorm_h2mx ou ov) fbnorm_l2norm. Qed.

Lemma trfnorm_ge_trlf U (A : 'End(U)) : `| \Tr A | <= trfnorm A.
Proof. by rewrite trfnorm_h2mx lftrace_ebE trnorm_ge_tr. Qed.

Lemma trfnorm_psd U (A : 'End(U)) : A \is psdlf -> \Tr| A | = \Tr A.
Proof.
rewrite psdlf_h2mx lftrace_ebE trfnorm_h2mx.
apply/psdmx_trnorm.
Qed.

Lemma trfnorm_psdf U (A : 'F+(U)) : \Tr| A | = \Tr A.
Proof. by rewrite trfnorm_psd ?is_psdlf. Qed.

Lemma trfnorm_den U (A : 'End(U)) : A \is denlf -> \Tr| A | <= 1.
Proof. by move=>PA; rewrite trfnorm_psd ?denlf_psd// denlf_trlf. Qed.

Lemma trfnorm_denf U (A : 'FD(U)) : \Tr| A | <= 1.
Proof. by apply/trfnorm_den/is_denlf. Qed.

Lemma trfnorm_den1 U (A : 'End(U)) : A \is den1lf -> \Tr| A | = 1.
Proof. by move=>PA; rewrite trfnorm_psd ?den1lf_psd// den1lf_trlf. Qed.

Lemma trfnorm_den1f U (A : 'FD1(U)) : \Tr| A | = 1.
Proof. by apply/trfnorm_den1/is_den1lf. Qed.

Lemma trfnorm_form U V (f : 'Hom(U,V)) A : 
  `| \Tr (formlf f A ) | <= \Tr| A | * \Tr (f \o f^A ).
Proof.
rewrite formlfE !lftrace_ebE !h2mx_comp -[h2mx f]adjmxK h2mx_adj.
by rewrite schfnorm.unlock trnorm_inner.
Qed.

Lemma trfnormD_psd U (A B : 'End(U)) : 
  A \is psdlf -> B \is psdlf -> 
    trfnorm A  + trfnorm B = trfnorm (A + B).
Proof.
rewrite ![_ \is psdlf]qualifE=>P1 P2.
by rewrite schfnorm.unlock linearD/= trnormD_eq ?le_lownerE ?subr0 ?P1 ?P2.
Qed.

Lemma trfnormD_psdf U (A B : 'F+(U)) :
    trfnorm A  + trfnorm B = trfnorm (A%:VF + B).
Proof. by rewrite trfnormD_psd// is_psdlf. Qed.

Lemma trfnorm_iso U V (A : 'Hom(U, V)) :
  A \is isolf -> trfnorm A = (dim U)%:R.
Proof. by move=>PA; rewrite schfnorm_iso_pge1// invr1 powRr1// natrC. Qed.

Lemma trfnorm_isof U V (A : 'FI(U, V)) :
  trfnorm A = (dim U)%:R.
Proof. by apply/trfnorm_iso/is_isolf. Qed.

Lemma trfnorm_isov U V (A : 'Hom(U, V)) :
  A \is isovlf -> trfnorm A = (dim V)%:R.
Proof. by move=>PA; rewrite -trfnorm_adj trfnorm_iso ?isolf_adj ?ranklf_adj. Qed.

Lemma trfnorm_isovf U V (A : 'FIv(U, V)) :
  trfnorm A = (dim V)%:R.
Proof. by apply/trfnorm_isov/is_isovlf. Qed.

Lemma trfnorm_unitary U (A : 'End(U)) :
  A \is unitarylf -> trfnorm A = (dim U)%:R.
Proof. exact: trfnorm_iso. Qed.

Lemma trfnorm_unitaryf U (A : 'FU(U)) :
  trfnorm A = (dim U)%:R.
Proof. exact: trfnorm_isof. Qed.

Lemma fbfnorm_iso U V (A : 'Hom(U, V)) :
  A \is isolf -> fbfnorm A = sqrtC (dim U)%:R.
Proof. by move=>PA; rewrite schfnorm_iso_pge1// ?ler1Sn// powR12_sqrtCV// natrC. Qed.

Lemma fbfnorm_isof U V (A : 'FI(U, V)) :
  fbfnorm A = sqrtC (dim U)%:R.
Proof. by apply/fbfnorm_iso/is_isolf. Qed.

Lemma fbfnorm_isov U V (A : 'Hom(U, V)) :
  A \is isovlf -> fbfnorm A = sqrtC (dim V)%:R.
Proof. by move=>PA; rewrite -fbfnorm_adj fbfnorm_iso ?isolf_adj ?ranklf_adj. Qed.

Lemma fbfnorm_isovf U V (A : 'FIv(U, V)) :
  fbfnorm A = sqrtC (dim V)%:R.
Proof. by apply/fbfnorm_isov/is_isovlf. Qed.

Lemma fbfnorm_unitary U (A : 'End(U)) :
  A \is unitarylf -> fbfnorm A = sqrtC (dim U)%:R.
Proof. exact: fbfnorm_iso. Qed.

Lemma fbfnorm_unitaryf U (A : 'FU(U)) :
  fbfnorm A = sqrtC (dim U)%:R.
Proof. exact: fbfnorm_isof. Qed.

End Schfnorm.

#[global] Hint Extern 0 (is_true (0 <= schfnorm _ _)) 
  => apply: schfnorm_ge0 : core.
#[global] Hint Extern 0 (is_true (schfnorm _ _ \is Num.nneg)) 
  => apply: schfnorm_nneg : core.

Section LfNormExtra.
Implicit Type (U V W : chsType).

HB.instance Definition _ U V := @Num.Zmodule_isNormed.Build C 'Hom(U,V) 
  (@trfnorm U V) (@trfnorm_triangle U V) (@trfnorm0_eq0 U V) (@trfnormMn U V) (@trfnormN U V).

Lemma trfnormE U V : @normr C 'Hom(U,V) = @trfnorm U V.
Proof. by []. Qed.

Lemma bound1lf_opfnormE U V (f : 'Hom(U,V)) :
  f \is bound1lf = (opfnorm f <= 1).
Proof. by rewrite bound1lf_i2normE schfnorm.unlock. Qed.

Lemma opfnorm_bound1 U V (f : 'Hom(U,V)) :
  f \is bound1lf -> (opfnorm f <= 1).
Proof. by rewrite bound1lf_opfnormE. Qed.

Lemma opfnorm_bound1f U V  (f : 'FB1(U,V)) :
  opfnorm f <= 1.
Proof. by apply/opfnorm_bound1/is_bound1lf. Qed.

End LfNormExtra.

(* lowner order as the default order of linear funcitons *)
Section LownerorderLfun.
Context {V: chsType}.
Implicit Type (f g h : 'End(V)).

Definition lef_def f g := (g - f) \is psdlf.
(* Definition ltf_def f g := (g != f) && (lef_def f g). *)

Lemma lef_def_mx f g : lef_def f g = (h2mx f ⊑ h2mx g).
Proof. by rewrite /lef_def qualifE linearB/= le_lownerE. Qed.

(* Lemma ltf_def_mx f g : ltf_def f g = (h2mx f ⊏ h2mx g).
Proof. by rewrite /ltf_def lt_def (can_eq (@h2mxK _ _)) lef_def_mx. Qed.

Lemma ltf_def_def : forall f g, ltf_def f g = (g != f) && (lef_def f g).
Proof. by rewrite /lef_def. Qed. *)

Lemma lef_def_anti : antisymmetric lef_def.
Proof. by move=>x y; rewrite !lef_def_mx -eq_le=>/eqP/h2mx_inj. Qed.

Lemma lef_def_refl : reflexive lef_def.
Proof. by move=>x; rewrite lef_def_mx. Qed.

Lemma lef_def_trans : transitive lef_def.
Proof. by move=>x y z; rewrite !lef_def_mx; apply le_trans. Qed.

HB.instance Definition _ := Order.Le_isPOrder.Build ring_display 'End(V)
  lef_def_refl lef_def_anti lef_def_trans.

(* HB.instance Definition _ := [SubChoice_isSubPOrder of 'F+(V) by <: with ring_display]. *)
HB.instance Definition _ := [SubChoice_isSubPOrder of 'FD(V) by <: with ring_display].
HB.instance Definition _ := [SubChoice_isSubPOrder of 'FO(V) by <: with ring_display].

Lemma lef_h2mx f g : f ⊑ g = (h2mx f ⊑ h2mx g).
Proof. by rewrite {1}/Order.le/= lef_def_mx. Qed.

Lemma ltf_h2mx f g : f ⊏ g = (h2mx f ⊏ h2mx g).
Proof. by rewrite !lt_def lef_h2mx (inj_eq h2mx_inj). Qed.

Lemma lef_add2rP h f g : f ⊑ g -> (f + h) ⊑ (g + h).
Proof. by rewrite addrC /Order.le/= /lef_def opprD addrA addrK. Qed.

Lemma lef_pscale2lP (e : C) f g : 0 < e -> f ⊑ g -> (e *: f) ⊑ (e *: g).
Proof. rewrite !lef_h2mx !linearZ/=; exact: lev_pscale2lP. Qed.

Lemma pscalef_lge0 f (a : C) : 
  (0 : 'End(V)) ⊏ f -> (0 : 'End(V)) ⊑ a *: f = (0 <= a).
Proof. rewrite lef_h2mx ltf_h2mx linear0 linearZ/=; exact: pscalev_lge0. Qed.

HB.instance Definition _ := POrderedLmodule_isVOrder.Build C 'End(V) lef_add2rP lef_pscale2lP.
HB.instance Definition _ := VOrder_isCan.Build C 'End(V) pscalef_lge0.

Lemma lefE f g : f ⊑ g = (g - f \is psdlf).
Proof. by rewrite {1}/Order.le/=. Qed.

Lemma lef_dot f g : f ⊑ g <-> forall v, [<v ; f v>] <= [<v ; g v >].
Proof.
rewrite {1}/Order.le [in X in X <-> _]/= /lef_def. 
split=>[/psdlfP P v|P]; last apply/psdlfP=>v.
all: by move: (P v); rewrite !lfunE/= !lfunE/= linearB/= subr_ge0.
Qed.

Local Notation "0" := (0 : 'End(V)).

(* Properties of the psdlf subset. *)
Lemma psdlfE f : (f \is psdlf) = (0 ⊑ f). Proof. by rewrite lefE subr0. Qed.
Lemma psdlf_ge0 f : f \is psdlf -> 0 ⊑ f. Proof. by rewrite psdlfE. Qed.
Lemma psdf_ge0 (f : 'F+(V)) : 0 ⊑ f. Proof. apply/psdlf_ge0/is_psdlf. Qed.
Lemma gef0_psd f : 0 ⊑ f -> f \is psdlf.  Proof. by rewrite psdlfE => ->. Qed.
Lemma gtf0_psd f : 0 ⊏ f -> f \is psdlf.  Proof. by move=> /ltW/gef0_psd. Qed.

Lemma onb_lef_h2mx (o : 'ONB(V)) f g :
  f ⊑ g = ((\matrix_(i,j) [< o i ; f (o j) >]) ⊑
             (\matrix_(i,j) [< o i ; g (o j) >])).
Proof. by rewrite lefE le_lownerE (onb_psdlf_h2mx o) onb_coeffB. Qed.

Lemma onb_ltf_h2mx (o : 'ONB(V)) f g :
  f ⊏ g = ((\matrix_(i,j) [< o i ; f (o j) >]) ⊏
             (\matrix_(i,j) [< o i ; g (o j) >])).
Proof. by rewrite !lt_neqAle -onb_lef_h2mx (inj_eq (@onb_coeff_inj _ _ o o)). Qed.

Lemma psdf_le0 (f : 'F+(V)) : f%:VF ⊑ 0 -> f = 0 :> 'End(V).
Proof. by move=>P; apply/le_anti; rewrite P psdf_ge0. Qed.

Lemma gef0_formV f : 0 ⊑ f -> exists g, f = g^A \o g.
Proof.
rewrite -psdlfE qualifE=>/psdmx_form[B PB]; exists (mx2h B^*t).
by apply/h2mx_inj; rewrite adj_lfunE h2mx_comp !mx2hK adjmxK.
Qed.

(* TODO : rename gef0_form_dec *)
Lemma gef0_form f : 0 ⊑ f -> exists g, f = g \o g^A.
Proof. by move=>/gef0_formV[g Pg]; exists g^A; rewrite adjfK. Qed.

Lemma gtf0_pd f : reflect (0 ⊑ f /\ exists v, [<v ; f v>] != 0%R) (0 ⊏ f).
Proof.
rewrite lt_def; apply/(iffP andP); move=>[P1 P2]; split=>//.
move: P1=>/eqP; rewrite not_existsP; apply contra_not=>P1.
move: P2=>/gef0_formV[g Pg]; apply/lfunP=>v; move: (P1 v)=>/negP. 
rewrite negbK Pg lfunE/= -adj_dotEl adjfK dotp_eq0=>/eqP->.
by rewrite !lfunE/= linear0.
by move: P2=>[v]; apply contraNN=>/eqP->; rewrite lfunE/= linear0.
Qed.

Lemma gtf0_pdP f : reflect (0 ⊑ f /\ exists v, 0%:R < [<v ; f v>]) (0 ⊏ f).
Proof.
apply/(iffP (gtf0_pd f)); move=>[fge0 [v Pv]]; split=>//; exists v.
by rewrite lt0r Pv/=; apply/psdlfP; rewrite psdlfE.
by apply/lt0r_neq0.
Qed.

Lemma trlf0_eq0 f : reflect (0 ⊑ f /\ \Tr f = 0%R) (f == 0).
Proof.
apply/(iffP eqP)=>[->|]; first by rewrite linear0.
rewrite -psdlfE qualifE lftrace_ebE=>[[P1]].
by rewrite -psdmx_trnorm// =>/trnorm0_eq0/(f_equal mx2h); rewrite h2mxK mx2h0.
Qed.

Lemma lef01 : 0 ⊑ \1.
Proof. by apply lef_dot=>v; rewrite !lfunE/= linear0 ge0_dotp. Qed.

Lemma lef_adj (x y : 'End(V)) : (x^A ⊑ y^A) = (x ⊑ y).
Proof. by rewrite -subv_ge0 -psdlfE -linearB/= psdlf_adj psdlfE subv_ge0. Qed.

Lemma lef_conj (x y : 'End(V)) : 
  (conj_lfun x ⊑ conj_lfun y) = (x ⊑ y).
Proof. by rewrite -subv_ge0 -psdlfE -linearB/= psdlf_conj psdlfE subv_ge0. Qed.
Lemma lef_tr (x y : 'End(V)) : 
  (tr_lfun x ⊑ tr_lfun y) = (x ⊑ y).
Proof. by rewrite !hermitian.trfAC lef_conj lef_adj. Qed.

Lemma lef_trlf f g : f ⊑ g -> \Tr f <= \Tr g.
Proof. by rewrite lefE=>/psdlf_trlf; rewrite linearB/= subr_ge0. Qed.

Definition NnegZProp (T : numDomainType) (U : lmodType T) (P : U -> Prop) :=
  forall c : T, 0%R <= c -> forall x : U, P x -> P (c *: x).

Lemma psdlfZ (c : C) (x : 'End(V)) : 0%R <= c -> x \is psdlf -> c*:x \is psdlf.
Proof.
by rewrite qualifE=>P1 /(psdmxZ P1);
rewrite -linearZ/= [in X in _ -> X]qualifE.
Qed.

Lemma denlf_psdlf_eq_nnegz (P : 'End(V) -> Prop) : NnegZProp P ->
  (forall x, x \is denlf -> P x) <-> (forall x, x \is psdlf -> P x).
Proof.
move=>IH; split=>[H x Px|H x /denlf_psd/H//].
have Pt : \Tr x >= 0%R by move: Px; rewrite psdlfE=>/lef_trlf; rewrite linear0.
have ->: (x = \Tr x *: ((\Tr x)^-1 *: x)).
  case E: (\Tr x == 0%R); last by rewrite scalerA mulfV ?E// scale1r.
  by move: (conj Px (eqP E)); rewrite psdlfE=>/trlf0_eq0/eqP->; rewrite !scaler0.
apply/IH=>//; apply/H/denlfP; split.
  by apply/psdlfZ=>//; rewrite invr_ge0.
rewrite !linearZ/=; case E: (\Tr x == 0%R).
by move: E=>/eqP->; rewrite mulr0.
by rewrite mulVf// E.
Qed.

Lemma denlf_denf_eq_prop (P : 'End(V) -> Prop) :
  (forall x, x \is denlf -> P x) <-> (forall x : 'FD, P x).
Proof.
split; first by move=>H x; apply/H/is_denlf.
move=>H x Px; have ->: x = DenLf_Build Px by apply/val_inj. apply/H.
Qed.

Lemma psdlf_psdf_eq_prop (P : 'End(V) -> Prop) :
  (forall x, x \is psdlf -> P x) <-> (forall x : 'F+, P x).
Proof.
split; first by move=>H x; apply/H/is_psdlf.
move=>H x Px; have ->: x = PsdLf_Build Px by apply/val_inj. apply/H.
Qed.

Lemma trlf_compr_le_nnegz f g : 
  NnegZProp (fun x : 'End(V) => \Tr (f \o x) <= \Tr (g \o x)).
Proof.
by move=>/= c Pc x Px; rewrite -!comp_lfunZr !linearZ/=; apply/ler_wpM2l.
Qed.

Lemma lef_dentr f g :
  reflect (forall x, x \is denlf -> \Tr (f \o x) <= \Tr (g \o x)) (f ⊑ g).
Proof.
rewrite lef_h2mx; apply/(iffP (@le_lownerE_dentr _ _ _ _))=>P x Px.
rewrite !lftrace_ebE !h2mx_comp P=>[|//]; by move: Px; rewrite qualifE.
have: mx2h x \is denlf by rewrite qualifE mx2hK.
by move=>/P; rewrite !lftrace_ebE !h2mx_comp/= mx2hK.
Qed.

Lemma lef_psdtr f g :
  reflect (forall x, x \is psdlf -> \Tr (f \o x) <= \Tr (g \o x)) (f ⊑ g).
Proof.
by apply/(iffP (lef_dentr _ _)); 
  rewrite (denlf_psdlf_eq_nnegz (@trlf_compr_le_nnegz f g)).
Qed.

Lemma lef_obstr f g : 
  reflect (forall x, x \is obslf -> \Tr (f \o x) <= \Tr (g \o x))	(f ⊑ g).
Proof.
apply/(iffP idP)=>[/lef_psdtr P x /obslf_psd/P//|P].
by apply/lef_dentr=>x /denlf_obs/P.
Qed.

Lemma lef_trden f g : 
  reflect (forall x : 'FD(V), \Tr (f \o x) <= \Tr (g \o x)) (f ⊑ g).
Proof.
apply/(iffP (lef_dentr _ _))=>[H x|H x P].
by apply/H/is_denlf. by move: (H (DenLf_Build P)).
Qed.

Lemma lef_trobs f g : 
  reflect (forall x : 'FO(V), \Tr (f \o x) <= \Tr (g \o x)) (f ⊑ g).
Proof.
apply/(iffP (lef_obstr _ _))=>[H x|H x P].
by apply/H/is_obslf. by move: (H (ObsLf_Build P)).
Qed.

Lemma gtf0_trlfP f :
  reflect (0 ⊑ f /\ (\Tr f) > 0%R) (0 ⊏ f).
Proof.
rewrite [_ ⊏ f]lt_def; apply/(iffP andP)=>[[P1 P2]|[P1 P2]]; split=>//; last first.
move: P2; apply/contraTN=>/eqP->; by rewrite linear0 ltxx.
rewrite lt_def psdlf_trlf ?psdlfE// andbT; move: P1; apply/contraNN=>/eqP.
rewrite lftrace.unlock=>P4. move: (gef0_formV P2)=>[g Pg].
have P3 : forall i, true -> (fun i=>[< eb i; f (eb i) >]) i = 0%R.
by apply: psumr_eq0P=>// i _; rewrite Pg lfunE adj_dotEr/= ge0_dotp.
suff: g = 0 by rewrite Pg=>->; rewrite comp_lfun0r.
apply/(intro_onb eb)=>i/=; rewrite lfunE/=; apply/eqP.
by rewrite -dotp_eq0 -adj_dotEr -comp_lfunE -Pg; apply/eqP/P3.
Qed.

End LownerorderLfun.

Lemma ltf01 (V : chsType) : (0 : 'End(V)) ⊏ \1.
Proof. by rewrite lt_def lef01 (oner_neq0 ('End(V) : ringType)). Qed.

Section LownerorderForm.
Variable (U V: chsType) .

Lemma formV_gef0 (f : 'Hom(U,V)) :  (0 : 'End(V)) ⊑ f \o f^A.
Proof. by rewrite -psdlfE; apply/psdlfP=>v; rewrite lfunE/= -adj_dotEl ge0_dotp. Qed.

Lemma form_gef0 (f : 'Hom(U,V)) : (0 : 'End(U)) ⊑ f^A \o f.
Proof.
by rewrite -psdlfE; apply/psdlfP=>v;
rewrite lfunE/= -adj_dotEl adjfK ge0_dotp.
Qed.

Lemma form_eq0 (f : 'Hom(U,V)) : f^A \o f == 0 = (f == 0).
Proof.
apply/eqb_iff; rewrite !eq_iff; split=>[P1|->]; last by rewrite comp_lfun0r.
apply/lfunP=>v; rewrite lfunE/=; apply/eqP;
by rewrite -normr_eq0 hnormE -adj_dotEl -comp_lfunE P1 lfunE/= linear0l sqrtC0.
Qed.

Lemma formV_eq0 (f : 'Hom(U,V)) : f \o f^A == 0 = (f == 0).
Proof. 
apply/eqb_iff; rewrite !eq_iff; split=>[P1|->]; last by rewrite comp_lfun0l.
apply/adjf_inj/lfunP=>v; rewrite raddf0 lfunE/=; apply/eqP.
by rewrite -normr_eq0 hnormE adj_dotEl -comp_lfunE P1 lfunE/= linear0 sqrtC0.
Qed.

Lemma lef_formV (g1 g2: 'End(U)) (f: 'Hom(U,V))  :
  g1 ⊑ g2 -> f \o g1 \o f^A ⊑ f \o g2 \o f^A.
Proof.
move=>/lef_dot=>P; apply/lef_dot=>v; move: (P (f^A v)).
by rewrite !lfunE/= !lfunE/= -!adj_dotEl.
Qed.

Lemma lef_form (g1 g2: 'End(U)) (f: 'Hom(V,U)) :
  g1 ⊑ g2 -> f^A \o g1 \o f ⊑ f^A \o g2 \o f.
Proof. by move=>/(@lef_formV _ _ f^A); by rewrite !adjfK. Qed.

(* TODO : rename gef0_formV *)
Lemma gef0_formfV (g: 'End(U)) (f: 'Hom(U,V))  :
  (0 : 'End(_)) ⊑ g -> (0 : 'End(_)) ⊑ f \o g \o f^A.
Proof. by move=>/(lef_formV f); rewrite comp_lfun0r comp_lfun0l. Qed.

(* TODO : rename gef0_form *)
Lemma gef0_formf (g: 'End(U)) (f: 'Hom(V,U))  :
  (0 : 'End(_)) ⊑ g -> (0 : 'End(_)) ⊑ f^A \o g \o f.
Proof. by move=>/(lef_form f); rewrite comp_lfun0r comp_lfun0l. Qed.

End LownerorderForm.

Section LownerorderExtra.
Variable (U: chsType).

Lemma obslfE (f: 'End(U)) :
  f \is obslf = (((0 : 'End(U)) ⊑ f) && (f ⊑ \1)).
Proof. by rewrite !lef_h2mx qualifE obsmx_psd_eq !le_lownerE h2mx1 linear0 subr0. Qed.

Lemma psdlf_TrM (f g: 'End(U)) : 
  f \is psdlf -> g \is psdlf -> 0%:R <= \Tr (f \o g).
Proof.
rewrite !psdlfE=>/gef0_formV[h ->] /(lef_formV h)/lef_trlf.
by rewrite comp_lfun0r comp_lfun0l linear0 [\Tr (_ \o h^A)]lftraceC comp_lfunA.
Qed.

Lemma denf_ges0 (x : 'FD(U)) : (0%:VF : 'FD) ⊑ x.
Proof. by rewrite leEsub/= -psdlfE; apply/denlf_psd/is_denlf. Qed.

Lemma denf_ge0 (x : 'FD(U)) : (0 : 'End(U)) ⊑ x.
Proof. by move: (denf_ges0 x); rewrite leEsub. Qed.

Lemma denf_le1 (x : 'FD(U)) : (x : 'End(U)) ⊑ \1.
Proof. 
rewrite lefE; apply/psdlfP=>u.
rewrite lfunE/= lfunE/= lfunE/= linearB/= subr_ge0.
by move: (is_denlf x)=>/denlf_obs/obslfP[_ P]. 
Qed.

Lemma obsf_ges0 (x : 'FO(U)) : (0%:VF : 'FO) ⊑ x.
Proof. by rewrite leEsub/= -psdlfE; apply/obslf_psd/is_obslf. Qed.

Lemma obsf_ge0 (x : 'FO(U)) : (0 : 'End(U)) ⊑ x.
Proof. by move: (obsf_ges0 x); rewrite leEsub. Qed.

Lemma obsf_les1 (x : 'FO(U)) : x ⊑ \1.
Proof.
rewrite leEsub/= lefE; move: (is_obslf x)=>/obslfP[_ P].
by apply/psdlfP=>u; rewrite lfunE/= !lfunE/= linearB/= subr_ge0 P.
Qed.

Lemma obslf_le1 (x : 'End(U)) : x \is obslf -> x ⊑ \1.
Proof. by rewrite obslfE=>/andP[]. Qed.

Lemma obsf_le1 (x : 'FO(U)) : (x : 'End(U)) ⊑ \1.
Proof. apply/obslf_le1/is_obslf. Qed.

Lemma obslf_lefP (A : 'End(U)) : 
  reflect (0%:VF ⊑ A /\ (A ⊑ \1)) (A \is obslf).
Proof. by rewrite obslfE; apply/(iffP andP). Qed.

Lemma lfun_neq0P (V : chsType) (f : 'Hom(U,V)) : 
  reflect (exists v, [< f v ; f v >] != 0) (f != 0).
Proof.
apply/(iffP negP); rewrite not_existsP; apply contra_not.
by move=>P; apply/eqP/lfunP=>u; move: (P u)=>/negP;
rewrite negbK dotp_eq0 lfunE/==>/eqP.
by move=>/eqP-> x; rewrite lfunE/= linear0 eqxx.
Qed.

Lemma bound1lf_form_le1 (V : chsType) (f : 'Hom(U,V)) :
  f \is bound1lf = (f^A \o f <= \1).
Proof. by rewrite bound1lf_obsE obslfE form_gef0. Qed.

Lemma bound1lf_formV_le1 (V : chsType) (f : 'Hom(V,U)) :
  f \is bound1lf = (f \o f^A <= \1).
Proof. by rewrite -bound1lf_adj bound1lf_form_le1 adjfK. Qed.

Lemma bound1f_form_le1 V (f : 'FB1(U,V)) : f^A \o f <= \1.
Proof. by rewrite -bound1lf_form_le1 is_bound1lf. Qed.

Lemma bound1f_formV_le1 V (f : 'FB1(V,U)) : f \o f^A <= \1.
Proof. by rewrite -bound1lf_formV_le1 is_bound1lf. Qed.

Lemma trfnormD_gef0 (f g : 'End(U)) : 
  0%:VF ⊑ f -> 0%:VF ⊑ g -> \Tr|f + g| = \Tr|f| + \Tr|g|.
Proof. by rewrite -!psdlfE=>Pf Pg; rewrite trfnormD_psd ?Pf ?Pg. Qed.

Lemma trfnorm_ler (f g : 'End(U)) : 0%:VF ⊑ f -> f ⊑ g -> \Tr|f| <= \Tr|g|.
Proof. by move=>P1 P2; rewrite -[g](addrNK f) trfnormD_gef0 ?subv_ge0// lerDr. Qed.

Lemma psdlf_ub (A : 'End(U)) : A \is psdlf -> A <= (\Tr A) *: \1.
Proof.
move=>PA; rewrite lef_dot=>v; rewrite lfunE/= dotpZr lfunE/= mulrC.
rewrite -[leLHS]ger0_norm; first by apply/psdlfP.
apply/(le_trans (opfnorm_dot _ _ _)).
rewrite mulrAC dotp_norm expr2.
apply: ler_wpM2l.
  by apply: mulr_ge0; apply: normr_ge0.
by rewrite -trfnorm_psd// trfnorm_ge_opf.
Qed.

Lemma hermlf_ub p (A : 'End(U)) :
  A \is hermlf -> A <= \S_p| A | *: \1.
Proof.
move=>PA; apply/(le_trans (y := \Op|A| *: \1)).
  apply/lef_dot=>v; apply/(le_trans (y := `|[< v ; A v >]|)).
    by apply/real_ler_norm/hermlf_dotP.
  rewrite lfunE/= lfunE/= dotpZr dotp_norm expr2 mulrCA.
  apply/(le_trans (hnorm_cauchy _ _))/ler_wpM2l=>//; apply/opfnormP.
by rewrite -subv_ge0 -scalerBl scalev_ge0 ?lef01// subr_ge0 opfnorm_le_schf.
Qed.

Lemma hermlf_lb p (A : 'End(U)) :
  A \is hermlf -> - \S_p| A | *: \1 <= A.
Proof.
rewrite -hermlfN=>/(hermlf_ub p); rewrite normvN/= -subv_ge0 opprK addrC=>P.
by rewrite -subv_ge0 scaleNr opprK.
Qed.

Lemma isofM_le1 V W (f : 'FI(V,W)) : f \o f^A <= \1.
Proof.
apply/lef_dot=>u; rewrite !lfunE/= -adj_dotEl !dotp_norm lerXn2r ?nnegrE//.
apply: (le_trans (opfnormP _ _)); rewrite opfnorm_adj opfnorm_isof_cond.
by case: eqP; rewrite ?mul0r// mul1r.
Qed.

Lemma isolfM_le1 (V : chsType) (f : 'Hom(U,V)) : 
  f \is isolf -> f \o f^A <= \1.
Proof. by move=>Pf; move: (isofM_le1 (IsoLf_Build Pf)). Qed.

Lemma isovfM_le1 V (f : 'FIv(U,V)) : f^A \o f <= \1.
Proof. by rewrite -[X in _ \o X]adjfK isofM_le1. Qed.

Lemma isovlfM_le1 (V : chsType) (f : 'Hom(U,V)) : 
  f \is isovlf -> f^A \o f <= \1.
Proof. by move=>Pf; move: (isovfM_le1 (IsovLf_Build Pf)). Qed.

Lemma isolfA_dot (V : chsType) (f : 'Hom(U,V)) u : 
  f \is isolf -> [< f^A u; f^A u >] <= [< u; u >].
Proof. by move=>/isolfM_le1/lef_dot/(_ u); rewrite !lfunE/= adj_dotEl. Qed. 

Lemma isofA_dot V  (f : 'FI(U,V)) u : 
  [< f^A u; f^A u >] <= [< u; u >].
Proof. by apply/isolfA_dot/is_isolf. Qed.

Lemma isovlfA_dot (V : chsType) (f : 'Hom(U,V)) u : 
  f \is isovlf -> [< f u; f u >] <= [< u; u >].
Proof. by move=>/isovlfM_le1/lef_dot/(_ u); rewrite !lfunE/= -adj_dotEr. Qed. 

Lemma isovfA_dot V  (f : 'FIv(U,V)) u : 
  [< f u; f u >] <= [< u; u >].
Proof. by apply/isovlfA_dot/is_isovlf. Qed.

Lemma formlf_lef (V : chsType) (N : 'Hom(U,V)) (A B : 'End(U)) :
  A <= B -> formlf N A <= formlf N B.
Proof. by rewrite formlf.unlock; exact: lef_formV. Qed.

Lemma trlfM_ge0 (f: 'End(U)) (g: 'End(U)) :
  0%:VF ⊑ f -> 0%:VF ⊑ g -> 0 <= \Tr (f \o g).
Proof.
move/gef0_formV=>[f' ->]/gef0_formV[g' ->].
rewrite comp_lfunA lftraceC. apply/psdlf_trlf.
by rewrite psdlfE -{2}(adjfK f') -comp_lfunA -adjf_comp comp_lfunA formV_gef0.
Qed.

End LownerorderExtra.

Lemma formlf_bound1f_le1 (U V : chsType) (N : 'FB1(U,V)) (A : 'End(U)) :
  A <= \1 -> formlf N A <= \1.
Proof.
move=>/(formlf_lef N) P; apply: (le_trans P).
by rewrite formlf1E bound1f_formV_le1.
Qed.

Section OutpPred.
Variable (H : chsType).

Lemma outp_ge0 (v : H) : (0 : 'End(H)) ⊑ [> v ; v <].
Proof. 
apply/lef_dot=>u; rewrite lfunE/= linear0 outpE 
  linearZ/= -conj_dotp -normCKC exprn_ge0//.
Qed.
Lemma outp_psd (v : H) : [> v ; v <] \is psdlf.
Proof. by rewrite psdlfE outp_ge0. Qed.
HB.instance Definition _ v := isPsdLf.Build H [> v ; v <] (@outp_psd v).

Lemma outp_bound1 (E : chsType) (u : 'PS(H)) (v : 'PS(E)) :
  [> u ; v <] \is bound1lf.
Proof.
rewrite bound1lf_opfnormE opfnorm_outp -[leRHS]mul1r.
by apply/ler_pM; rewrite ?normr_ge0 ?ps_norm.
Qed.
HB.instance Definition _ (E : chsType) (u : 'PS(H)) (v : 'PS(E)) := 
  isBound1Lf.Build E H [> u ; v <] (outp_bound1 u v).
HB.instance Definition _ (u : 'PS(H)) := 
  ObsLf.Class (PsdLf.on [> u ; u <]) (Bound1Lf.on [> u ; u <]).
Lemma outp_den (v : 'PS(H)) : [> v ; v <] \is denlf.
Proof. by apply/denlfP; split; [apply/is_psdlf | rewrite outp_trlf ps_dot]. Qed.
HB.instance Definition _ (v : 'PS(H)) := Obs_isDenLf.Build 
  H [> v ; v <] (@outp_den v).

Lemma outp_proj1 (v : 'NS(H)) : [> v; v <] \is proj1lf.
Proof.
apply/proj1lfP; split; last by rewrite outp_trlf ns_dot.
by apply/projlfP; rewrite adj_outp outp_comp ns_dot scale1r.
Qed.
HB.instance Definition _ (v : 'NS(H)) := Obs_isProjLf.Build 
  H [> v ; v <] (proj1lf_proj (@outp_proj1 v)).
HB.instance Definition _ (v : 'NS(H)) := Den_isDen1Lf.Build 
  H [> v ; v <] (proj1lf_den1 (@outp_proj1 v)).

Lemma outp_le1 (v : H) : [< v ; v >] <= 1 -> [> v; v <] ⊑ \1.
Proof.
move=>P. apply/lef_dot=>u; rewrite outpE dotpZr -conj_dotp -normCKC.
by apply: (le_trans (CauchySchwartz _ _)); rewrite lfunE/= ler_piMr// ge0_dotp.
Qed.
Lemma ns_outp_le1 (v : 'NS(H)) : [> v; v <] ⊑ \1.
Proof. by apply outp_le1; rewrite ns_dot. Qed.

Lemma outp_norm (u : H) : \Tr|[> u ; u <]| = `|u|^+2.
Proof. by rewrite trfnorm_psdf/= outp_trlf dotp_norm. Qed.

Lemma outp_ns_norm (u : 'NS(H)) : \Tr|[> u ; u <]| = 1.
Proof. by rewrite outp_norm ns_norm expr1n. Qed.

End OutpPred.

Lemma sumponb_out (U : chsType) (F : finType) (p : 'PONB(F;U)) :
  \sum_i [> p i ; p i <] <= \1.
Proof.
by rewrite -(sumonb_out (ponb_ext p)) big_sumType/= levDl sumv_ge0// =>??; 
rewrite outp_ge0.
Qed.

Section CplmtPred.
Variable (U : chsType).

Lemma cplmt_normal (P : 'FN(U)) : cplmt P \is normallf.
Proof.
apply/normallfP; rewrite /cplmt linearB/= adjf1 !linearBl/= !linearBr/=.
rewrite !comp_lfun1r !comp_lfun1l !opprB -!addrA; f_equal.
rewrite addrC addrA; f_equal; rewrite addrC; f_equal.
by apply/normallfP/is_normallf.
Qed.
HB.instance Definition _ (P : 'FN(U)) := isNormalLf.Build 
  U (cplmt P) (cplmt_normal P).

Lemma cplmt_herm (P : 'FH(U)) : cplmt P \is hermlf.
Proof. by apply/hermlfP; rewrite /cplmt linearB/= adjf1 hermf_adjE. Qed.
HB.instance Definition _ (P : 'FH(U)) := Normal_isHermLf.Build 
  U (cplmt P) (cplmt_herm P).

Lemma cplmt_obs (P : 'FO(U)) : cplmt P \is obslf.
Proof. 
by move: (is_obslf P); rewrite !obslfE subv_ge0 levBlDr levDl=>/andP[->->].
Qed.
HB.instance Definition _ (P : 'FO(U)) := 
  Herm_isPsdLf.Build U (cplmt P) (obslf_psd (cplmt_obs P)).
HB.instance Definition _ (P : 'FO(U)) := 
  Psd_isObsLf.Build U (cplmt P) (cplmt_obs P).

Lemma cplmt_proj (P : 'FP(U)) : cplmt P \is projlf.
Proof.
apply/projlfP; split. apply/hermlfP/obslf_herm/is_obslf.
rewrite /cplmt linearBl/= !linearBr/= !comp_lfun1l comp_lfun1r.
by move: (is_projlf P)=>/projlfP[_ ->]; rewrite addrN subr0.  
Qed.
HB.instance Definition _ (P : 'FP(U)) := 
  Obs_isProjLf.Build U (cplmt P) (cplmt_proj P).

Lemma cplmt_lef (P Q : 'End(U)) : (cplmt Q ⊑ cplmt P) = (P ⊑ Q).
Proof. by rewrite levBlDl addrA levBrDl levD2r. Qed. 

Lemma cplmt_ltf (P Q : 'End(U)) : (cplmt Q < cplmt P) = (P < Q).
Proof. by rewrite ltvBlDl addrA ltvBrDl ltvD2r. Qed. 

End CplmtPred.

Section FormlfPred.
Variable (U V : chsType).

(* since formlf is herm for all u, we do not claim the instance of normal *)
(* to avoid conflicts *)
Lemma formlf_normal (u : 'FI(U,V)) (A : 'FN) :
  formlf u A \is normallf.
Proof.
rewrite formlf.unlock; apply/normallfP.
rewrite !adjf_comp !adjfK !comp_lfunA !isofK comp_lfunACA.
by rewrite -[comp_lfun (comp_lfun u A) A^A]comp_lfunA normalfE.
Qed.
(* HB.instance Definition _ (u : 'FI(U,V)) (A : 'FN) :=
  isNormalLf.Build _ (formlf u A) (@formlf_normal u A). *)

Lemma formlf_herm (u : 'Hom(U,V)) (A : 'FH) :
  formlf u A \is hermlf.
Proof. by apply/hermlfP; rewrite formlf.unlock !adjf_comp adjfK hermf_adjE comp_lfunA. Qed.
HB.instance Definition _ (u : 'Hom(U,V)) (A : 'FH) :=
  isHermLf.Build _ (formlf u A) (@formlf_herm u A).

Lemma formlf_psd (u : 'Hom(U,V)) (A : 'F+) :
  formlf u A \is psdlf.
Proof.
apply/psdlfP=>v; rewrite formlf.unlock lfunE/= lfunE/= -adj_dotEl.
by apply/psdlfP/is_psdlf.
Qed.
HB.instance Definition _ (u : 'Hom(U,V)) (A : 'F+) :=
  Herm_isPsdLf.Build _ (formlf u A) (@formlf_psd u A).

Lemma formlf_bound1 (u : 'FB1(U,V)) (A : 'FB1) :
  formlf u A \is bound1lf.
Proof. by rewrite formlf.unlock; apply/is_bound1lf. Qed.
HB.instance Definition _ (u : 'FB1(U,V)) (A : 'FB1) :=
  isBound1Lf.Build V V (formlf u A) (@formlf_bound1 u A).

HB.instance Definition _ (u : 'FB1(U,V)) (A : 'FO) := 
  ObsLf.Class (PsdLf.on (formlf u A)) (Bound1Lf.on (formlf u A)).

Lemma formlf_obs (u : 'FB1(U,V)) (A : 'FO) :
  formlf u A \is obslf.
Proof. by apply/is_obslf. Qed.

Lemma formlf_den (u : 'FB1(U,V)) (A : 'FD) :
  formlf u A \is denlf.
Proof.
apply/denlfP; split; rewrite -?trfnorm_psd ?is_psdlf// -[leRHS]mulr1.
rewrite formlf.unlock; apply/(le_trans (trfnormMl _ _))/ler_pM=>//.
rewrite -[leRHS]mulr1; apply/(le_trans (trfnormMr _ _))/ler_pM=>//.
1,3: apply/opfnorm_bound1f. apply/trfnorm_denf.
Qed.
HB.instance Definition _ (u : 'FB1(U,V)) (A : 'FD) :=
  Obs_isDenLf.Build _ (formlf u A) (@formlf_den u A).

Lemma formlf_den1 (u : 'FI(U,V)) (A : 'FD1) :
  formlf u A \is den1lf.
Proof.
apply/den1lfP; split. apply/is_psdlf.
by rewrite formlf.unlock lftraceC comp_lfunA isofE comp_lfun1l den1f_trlf.
Qed.
HB.instance Definition _ (u : 'FI(U,V)) (A : 'FD1) :=
  Den_isDen1Lf.Build _ (formlf u A) (@formlf_den1 u A).

Lemma formlf_proj (u : 'FI(U,V)) (A : 'FP) :
  formlf u A \is projlf.
Proof.
apply/projlfP; split. apply/hermf_adjE.
by rewrite formlf.unlock !comp_lfunA isofK comp_lfunACA projf_idem.
Qed.
HB.instance Definition _ (u : 'FI(U,V)) (A : 'FP) :=
  Obs_isProjLf.Build _ (formlf u A) (@formlf_proj u A).

HB.instance Definition _ (u : 'FI(U,V)) (A : 'FP1) := Proj1Lf.Class
  (ProjLf.on (formlf u A)) (Den1Lf.on (formlf u A)).

Lemma bound1lf_ps (f : 'FB1(U,V)) (v : 'PS(U)) :
  [< f (v : (U : hermitianType)) ; f (v : (U : hermitianType)) >] <= 1.
Proof.
move: (is_bound1lf f)=>/bound1lfP/(_ (v : (U : hermitianType))) P1.
apply/(le_trans P1)/ps_dot.
Qed.

HB.instance Definition _ (f : 'FB1(U,V)) (v : 'PS(U)) := 
  isPartialState.Build V (f (v : (U : hermitianType))) (bound1lf_ps f v).

Lemma isolf_ns (f : 'FI(U,V)) (v : 'NS(U)) :
  [< f (v : (U : hermitianType)) ; f (v : (U : hermitianType)) >] = 1.
Proof. by rewrite -adj_dotEl isofKE ns_dot. Qed.

HB.instance Definition _ (f : 'FI(U,V)) (v : 'NS(U)) := 
  Partial_isNormalState.Build V (f (v : (U : hermitianType))) (isolf_ns f v).

End FormlfPred.

Import HermitianTopology.

Module Import LfunTopology.
Import Pointed.Exports Filtered.Exports Topological.Exports Uniform.Exports
  PseudoMetric.Exports.
Import Complete.Exports CompletePseudoMetric.Exports CTopology.
Import NormedVector.Exports VNorm.Exports ComplexField.

Section LfunTopology.
Variable (U V: chsType).

Local Notation F := 'Hom(U,V).

HB.instance Definition _ := isPointed.Build F 0.
HB.instance Definition _ := hasNbhs.Build F (nbhs_ball_ (ball_ (fun x => `|x|))).
HB.instance Definition _ := Nbhs_isPseudoMetric.Build C F
    nbhs_ball_normE ball_norm_center ball_norm_symmetric ball_norm_triangle erefl.
HB.instance Definition _ := NormedZmod_PseudoMetric_eq.Build C F erefl.
HB.instance Definition _ := isPseudoMetricNormedZmodule.Build C F.
HB.instance Definition _ :=
  PseudoMetricNormedZmod_Lmodule_isNormedModule.Build C F (@trfnormZ U V).
HB.instance Definition _ := Complete.copy F (F : normedVectType C).

End LfunTopology.
End LfunTopology.

Module HermitianTopology.
Export HermitianTopology.
Export LfunTopology.
End HermitianTopology.

Lemma onb_coeff_is_linear (U V : hermitianType) (ou : 'ONB(U)) (ov : 'ONB(V)) :
  linear (fun f : 'Hom(U,V) => \matrix_(i,j) [< ov i ; f (ou j) >]).
Proof.
move=>a f g; apply/matrixP=>i j.
by rewrite !mxE !lfunE/= !lfunE/= dotpPr.
Qed.

Lemma onb_reconstruct_is_linear (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V)) :
  linear (fun M : 'M[C]_(dim V,dim U) =>
    @mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t)).
Proof. by move=>a M N; rewrite !(linearP,linearPl,linearPr). Qed.

Lemma onb_coeff_bij (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V)) :
  bijective (fun f : 'Hom(U,V) => \matrix_(i,j) [< ov i ; f (ou j) >]).
Proof.
exists (fun M => @mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t)).
  move=>f; apply/h2mx_inj; rewrite mx2hK onb_operator_coeff.
  by rewrite !mulmxA unitarymxK ?change_onb_unitary// mul1mx
    -mulmxA unitarymxK ?change_onb_unitary// mulmx1.
move=>M; rewrite onb_operator_coeff mx2hK.
by rewrite !mulmxA unitarymxKV ?change_onb_unitary// mul1mx
  -mulmxA unitarymxKV ?change_onb_unitary// mulmx1.
Qed.

Lemma onb_reconstruct_bij (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V)) :
  bijective (fun M : 'M[C]_(dim V,dim U) =>
    @mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t)).
Proof.
exists (fun f : 'Hom(U,V) => \matrix_(i,j) [< ov i ; f (ou j) >]).
  move=>M; rewrite onb_operator_coeff mx2hK.
  by rewrite !mulmxA unitarymxKV ?change_onb_unitary// mul1mx
    -mulmxA unitarymxKV ?change_onb_unitary// mulmx1.
move=>f; apply/h2mx_inj; rewrite mx2hK onb_operator_coeff.
by rewrite !mulmxA unitarymxK ?change_onb_unitary// mul1mx
  -mulmxA unitarymxK ?change_onb_unitary// mulmx1.
Qed.

Section LfunTopologyTheory.
Local Open Scope classical_set_scope.
(* since trivial mx is not normedModType, we cannot use linear_continuous *)
(* linear_continuous : U -> mx   mx -> U *)

Variable (U V : chsType).
Variable (ou : 'ONB('I_(dim U); U)) (ov : 'ONB('I_(dim V); V)).

Lemma lfun_hausdorff : hausdorff_space 'Hom(U,V).
Proof. exact: Vhausdorff. Qed.

Lemma f2mx_continuous : continuous (@f2mx _ U V : 'Hom(U,V) -> _).
Proof. exact: linear_to_mx_continuous. Qed.

Lemma vecthom_continuous : continuous (@Hom _ U V : _ -> 'Hom(U,V)).
Proof. exact: linear_of_mx_continuous. Qed.

Lemma f2mx_cvgnE (f : nat -> 'Hom(U,V)) (a : 'Hom(U,V)) :
  f @ \oo --> a = ((f2mx \o f)%FUN @ \oo --> f2mx a).
Proof. apply: (bijective_to_mx_cvgnE (f := (f2mx : 'Hom(U,V) -> _)) _ f2mx_bij); exact: linearP. Qed.

Lemma f2mx_is_cvgnE (f : nat -> 'Hom(U,V)) :
  cvgn f = cvgn (f2mx \o f)%FUN.
Proof. apply: (bijective_to_mx_is_cvgnE (f := (f2mx : 'Hom(U,V) -> _)) _ f2mx_bij); exact: linearP. Qed.

Lemma f2mx_limnE (f : nat -> 'Hom(U,V)) :
  cvgn f -> limn (f2mx \o f)%FUN = f2mx (limn f).
Proof. apply: (bijective_to_mx_limnE (f := (f2mx : 'Hom(U,V) -> _)) _ f2mx_bij); exact: linearP. Qed.

Lemma onb_h2mx_continuous :
  continuous (fun f : 'Hom(U,V) => \matrix_(i,j) [< ov i ; f (ou j) >]).
Proof. exact: (linear_to_mx_continuousP (onb_coeff_is_linear ou ov)). Qed.

Lemma onb_mx2h_continuous :
  continuous (fun M : 'M[C]_(dim V,dim U) =>
    @mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t)).
Proof. exact: (linear_of_mx_continuousP (onb_reconstruct_is_linear ou ov)). Qed.

Lemma onb_h2mx_cvgnE (f : nat -> 'Hom(U,V)) (a : 'Hom(U,V)) :
  f @ \oo --> a =
  ((fun n => \matrix_(i,j) [< ov i ; f n (ou j) >]) @ \oo -->
    (\matrix_(i,j) [< ov i ; a (ou j) >])).
Proof. exact: (bijective_to_mx_cvgnE (onb_coeff_is_linear ou ov) (onb_coeff_bij ou ov)). Qed.

Lemma onb_h2mx_is_cvgnE (f : nat -> 'Hom(U,V)) :
  cvgn f = cvgn (fun n => \matrix_(i,j) [< ov i ; f n (ou j) >]).
Proof. exact: (bijective_to_mx_is_cvgnE (onb_coeff_is_linear ou ov) (onb_coeff_bij ou ov)). Qed.

Lemma onb_h2mx_limnE (f : nat -> 'Hom(U,V)) :
  cvgn f -> limn (fun n => \matrix_(i,j) [< ov i ; f n (ou j) >]) =
    (\matrix_(i,j) [< ov i ; (limn f) (ou j) >]).
Proof. exact: (bijective_to_mx_limnE (onb_coeff_is_linear ou ov) (onb_coeff_bij ou ov)). Qed.

Lemma onb_mx2h_cvgnE (f : nat -> 'M[C]_(dim V,dim U)) (a : 'M[C]_(dim V,dim U)) :
  f @ \oo --> a =
  ((fun n => @mx2h U V (change_onb eb ov *m f n *m (change_onb eb ou)^*t)) @ \oo -->
    @mx2h U V (change_onb eb ov *m a *m (change_onb eb ou)^*t)).
Proof. exact: (bijective_of_mx_cvgnE (onb_reconstruct_is_linear ou ov) (onb_reconstruct_bij ou ov)). Qed.

Lemma onb_mx2h_is_cvgnE (f : nat -> 'M[C]_(dim V,dim U)) :
  cvgn f = cvgn (fun n => @mx2h U V
    (change_onb eb ov *m f n *m (change_onb eb ou)^*t)).
Proof. exact: (bijective_of_mx_is_cvgnE (onb_reconstruct_is_linear ou ov) (onb_reconstruct_bij ou ov)). Qed.

Lemma onb_mx2h_limnE (f : nat -> 'M[C]_(dim V,dim U)) :
  cvgn f -> limn (fun n => @mx2h U V
    (change_onb eb ov *m f n *m (change_onb eb ou)^*t)) =
  @mx2h U V (change_onb eb ov *m limn f *m (change_onb eb ou)^*t).
Proof. exact: (bijective_of_mx_limnE (onb_reconstruct_is_linear ou ov) (onb_reconstruct_bij ou ov)). Qed.

End LfunTopologyTheory.

Section CanonicalLfunTopologyTheory.
Local Open Scope classical_set_scope.
Variables (U V : chsType).

Lemma h2mx_continuous : continuous (@h2mx U V).
Proof. exact: linear_to_mx_continuous. Qed.

Lemma mx2h_continuous : continuous (@mx2h U V).
Proof. exact: linear_of_mx_continuous. Qed.

Lemma h2mx_cvgnE (f : nat -> 'Hom(U,V)) (a : 'Hom(U,V)) :
  f @ \oo --> a = ((@h2mx U V \o f)%FUN @ \oo --> @h2mx U V a).
Proof. apply: (bijective_to_mx_cvgnE _ h2mx_bij); exact: linearP. Qed.

Lemma h2mx_is_cvgnE (f : nat -> 'Hom(U,V)) :
  cvgn f = cvgn (@h2mx U V \o f)%FUN.
Proof. apply: (bijective_to_mx_is_cvgnE _ h2mx_bij); exact: linearP. Qed.

Lemma h2mx_limnE (f : nat -> 'Hom(U,V)) :
  cvgn f -> limn (@h2mx U V \o f)%FUN = @h2mx U V (limn f).
Proof. apply: (bijective_to_mx_limnE _ h2mx_bij); exact: linearP. Qed.

Lemma mx2h_cvgnE (f : nat -> 'M__) (a : 'M__) :
  f @ \oo --> a = ((@mx2h U V \o f)%FUN @ \oo --> @mx2h U V a).
Proof. apply: (bijective_of_mx_cvgnE _ mx2h_bij); exact: linearP. Qed.

Lemma mx2h_is_cvgnE (f : nat -> 'M__) :
  cvgn f = cvgn (@mx2h U V \o f)%FUN.
Proof. apply: (bijective_of_mx_is_cvgnE _ mx2h_bij); exact: linearP. Qed.

Lemma mx2h_limnE (f : nat -> 'M__) :
  cvgn f -> limn (@mx2h U V \o f)%FUN = @mx2h U V (limn f).
Proof. apply: (bijective_of_mx_limnE _ mx2h_bij); exact: linearP. Qed.

Lemma schfnorm_continuous p : continuous (@schfnorm p U V).
Proof.
have ->: @schfnorm p U V = (@schnorm _ p _ _ \o @h2mx _ _)%FUN.
  by apply/funext=>x; rewrite /= schfnorm.unlock.
apply/continuous_comp_simp; first by exact: linear_to_mx_continuous.
apply/schnorm_continuous.
Qed.

End CanonicalLfunTopologyTheory.


Section LfunVOrderFinNomredMod.
Local Open Scope classical_set_scope.
Variable (U : chsType).

Lemma closed_gef0 : closed [set x : 'End(U) | (0 : 'End(U)) ⊑ x].
Proof.
rewrite (_ : mkset _ = h2mx @^-1` [set y | (0 : 'M__) ⊑ y]).
by apply/funext=>y/=; rewrite lef_h2mx linear0.
apply: closed_comp=>[x _|]; [apply: h2mx_continuous | apply: cmxclosed_ge].
Qed.

Definition lfun_vorderFinNormedModMixin := 
  NormedVector_isVOrderNormedVector.Build C 'End(U) closed_gef0.
Canonical lfpred_lfun__canonical__extnum_VOrderNormedVector := 
  VOrderNormedVector.Pack (VOrderNormedVector.Class lfun_vorderFinNormedModMixin).

End LfunVOrderFinNomredMod.

Section ClosedLfSet.
Local Open Scope classical_set_scope.
Variable (U : chsType).

Lemma closed_lef (g : 'End(U)) : closed [set f : 'End(U) | f ⊑ g].
Proof. exact: closed_lev. Qed.

Lemma closed_gef (g : 'End(U)) : closed [set f : 'End(U) | g ⊑ f].
Proof. exact: closed_gev. Qed.

Lemma closed_psdlf : closed [set f : 'End(U) | f \is psdlf].
Proof.
rewrite (_ : mkset _ = [set y | (0 : 'End(U)) ⊑ y]).
by apply/funext=>y/=; rewrite psdlfE. apply: closed_gev.
Qed.

Lemma trlf_continuous : continuous (@lftrace U).
Proof. exact: linear_continuous. Qed.

Lemma closed_letrlf (x : C) : closed [set f : 'End(U) | \Tr f <= x].
Proof.
rewrite (_ : mkset _ = (@lftrace U) @^-1` [set y | y <= x])%classic.
by apply/funext=>y. apply: closed_linear. apply/cclosed_le.
Qed.

Lemma closed_getrf (x : C) : closed [set f : 'End(U) | x <= \Tr f].
Proof.
rewrite (_ : mkset _ = (@lftrace U) @^-1` [set y | x <= y])%classic.
by apply/funext=>y. apply: closed_linear. apply/cclosed_ge.
Qed.

Lemma closed_denlf : closed [set f : 'End(U) | f \is denlf].
Proof.
rewrite (_ : mkset _ = [set f | f \is psdlf] `&` [set f | \Tr f <= 1]).
by apply/funext=>y/=; rewrite propeqE; split=>[/denlfP//|P]; apply/denlfP.
apply closedI. apply closed_psdlf. apply closed_letrlf.
Qed.

Lemma closed_obslf : closed [set f : 'End(U) | f \is obslf]%classic.
Proof.
rewrite (_ : mkset _ = [set f | (0:'End(U)) ⊑ f] `&` [set f | f ⊑ \1]).
by apply/funext=>y/=; rewrite obslfE propeqE; split=>[/andP//|P]; apply/andP.
apply closedI. apply closed_gef. apply closed_lef.
Qed.
End ClosedLfSet.

Module LfunCPO.
Local Open Scope classical_set_scope.

(* FD and FO are CPO *)
Section LfunCPO.
Local Close Scope lfun_scope.
Variable (V: chsType).

Definition df2f (x : 'FD(V)) := x : 'End(V).
Definition of2f (x : 'FO(V)) := x : 'End(V).

Definition dflub (u : nat -> 'FD(V)) : 'FD(V) :=
  match limn (df2f \o u) \is denlf =P true with
  | ReflectT isden => DenLf_Build isden
  | _ => (0 : 'End(V)) : 'FD
  end.

Definition oflub (u : nat -> 'FO(V)) : 'FO(V) :=
  match limn (of2f \o u) \is obslf =P true with
  | ReflectT isobs => ObsLf_Build isobs
  | _ => (0 : 'End(V)) : 'FO
  end.

Lemma chaindf2f (u : nat -> 'FD(V)) : chain u -> nondecreasing_seq (df2f \o u).
Proof. by move=>/chain_homo P m n Pmn; move: (P _ _ Pmn); rewrite leEsub. Qed.

Lemma chaindf_lb (u : nat -> 'FD(V)) : lbounded_by (0:'End(V))%VF (df2f \o u).
Proof. move=>i; apply: denf_ge0. Qed.

Lemma chaindf_ub (u : nat -> 'FD(V)) : ubounded_by (\1:'End(V))%VF (df2f \o u).
Proof. by move=>i; apply: denf_le1. Qed.

Lemma chainof2f (u : nat -> 'FO(V)) : chain u -> nondecreasing_seq (of2f \o u).
Proof. by move=>/chain_homo P m n Pmn; move: (P _ _ Pmn); rewrite leEsub. Qed.

Lemma chainof_lb (u : nat -> 'FO(V)) : lbounded_by (0:'End(V))%VF (of2f \o u).
Proof. by move=>i; apply: obsf_ge0. Qed.

Lemma chainof_ub (u : nat -> 'FO(V)) : ubounded_by (\1:'End(V))%VF (of2f \o u).
Proof. by move=>i; apply: obsf_le1. Qed.

Lemma limn_denlf (u : nat -> 'FD(V)) : 
  cvgn (df2f \o u) -> [set x | x \is denlf] (limn (df2f \o u)).
Proof.
move=>P; apply: (@closed_cvg _ _ _ eventually_filter (df2f \o u) _ _ _ _)=>//.
apply closed_denlf. by apply: nearW=>x; rewrite /=/df2f is_denlf.
Qed.

Lemma limn_obslf (u : nat -> 'FO(V)) : 
  cvgn (of2f \o u) -> [set x | x \is obslf] (limn (of2f \o u)).
Proof.
move=>P; apply: (@closed_cvg _ _ _ eventually_filter (of2f \o u) _ _ _ _)=>//.
apply closed_obslf. by apply: nearW=>x; rewrite /=/of2f is_obslf.
Qed.

Lemma dflub_lub : forall c : nat -> 'FD(V), chain c -> (forall i, c i ⊑ dflub c) 
  /\ (forall x, (forall i, c i ⊑ x) -> dflub c ⊑ x).
Proof.
move=>c Pc. move: (chaindf2f Pc) (chaindf_ub c)=>P1 P2.
move: (vnondecreasing_is_cvgn P1 P2)=>P3.
move: (nondecreasing_cvgn_lev P1 P3)=>P4.
rewrite /dflub; case: eqP=>P5; last by exfalso; apply P5; apply limn_denlf.
split. by move=>i; rewrite leEsub/= P4.
by move=>x Px; rewrite leEsub/=; apply: limn_lev.
Qed.

Lemma dflub_ub : forall c : nat -> 'FD(V), chain c -> (forall i, c i ⊑ dflub c).
Proof. by move=>c /dflub_lub=>[[P1]]. Qed.

Lemma dflub_least : forall c : nat -> 'FD(V), 
  chain c -> forall x, (forall i, c i ⊑ x) -> dflub c ⊑ x.
Proof. by move=>c /dflub_lub=>[[_ ]]. Qed.

Lemma oflub_lub : forall c : nat -> 'FO(V), chain c -> (forall i, c i ⊑ oflub c) 
  /\ (forall x, (forall i, c i ⊑ x) -> oflub c ⊑ x).
Proof.
move=>c Pc. move: (chainof2f Pc) (chainof_ub c)=>P1 P2.
move: (vnondecreasing_is_cvgn P1 P2)=>P3.
move: (nondecreasing_cvgn_lev P1 P3)=>P4.
rewrite /oflub; case: eqP=>P5; last by exfalso; apply P5; apply limn_obslf.
split. by move=>i; rewrite leEsub/= P4.
by move=>x Px; rewrite leEsub; apply: limn_lev.
Qed.

Lemma oflub_ub : forall c : nat -> 'FO(V), chain c -> (forall i, c i ⊑ oflub c).
Proof. by move=>c /oflub_lub=>[[P1]]. Qed.

Lemma oflub_least : forall c : nat -> 'FO(V), 
  chain c -> forall x, (forall i, c i ⊑ x) -> oflub c ⊑ x.
Proof. by move=>c /oflub_lub=>[[_ ]]. Qed.

End LfunCPO.

Module Import Exports.
HB.instance Definition _ (V : chsType) := isCpo.Build ring_display 
  'FD(V) (@denf_ges0 V) (@dflub_ub V) (@dflub_least V).
HB.instance Definition _ (V : chsType) := isCpo.Build ring_display 
  'FO(V) (@obsf_ges0 V) (@oflub_ub V) (@oflub_least V).
End Exports.

End LfunCPO.
Export LfunCPO.Exports.

Section Continuous.
Local Open Scope classical_set_scope.

Lemma lfun_comp_continuous {U V W : chsType} :
  continuous (fun z : 'Hom(U,V) * 'Hom(W,U) => z.1 \o z.2).
Proof.
by apply/bilinear_continuousP; intros; rewrite ?(linearBl, linearBr)// trfnormM.
Qed.

Lemma lfun_continuous {U V : chsType} :
  continuous (fun z : 'Hom(U,V) * U => z.1 z.2).
Proof.
apply/bilinear_continuousP; intros.
by rewrite linearB. by rewrite lfunE/= lfunE. apply: trfnormP.
Qed.

Lemma tenf_continuous {U1 U2 V1 V2} {UV1 : tchsType U1 V1} {UV2 : tchsType U2 V2} :
  continuous (fun z : 'Hom(U1,U2) * 'Hom(V1,V2) => z.1 \⊗ z.2 : 'Hom(UV1,UV2)).
Proof.
apply/bilinear_continuousP; intros; 
by rewrite ?(linearBl, linearBr)// !trfnormE trfnorm_tens.
Qed.

Lemma ptracef1_continuous {U V1 V2} {UV1 : tchsType U V1} {UV2 : tchsType U V2} :
  continuous (@ptracef1 _ _ _ UV1 UV2).
Proof. by apply/linear_continuousP=>a u v; rewrite linearP. Qed.

Lemma ptracef2_continuous {U1 U2 V} {UV1 : tchsType U1 V} {UV2 : tchsType U2 V} :
  continuous (@ptracef2 _ _ _ UV1 UV2).
Proof. by apply/linear_continuousP=>a u v; rewrite linearP. Qed.

Section LFun.
Variable (U V : chsType) (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f: T -> 'Hom(U,V)) (g : 'Hom(U,V)) (x : T -> U) (y : U).

Lemma lfun_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i (x i)) @ F --> g y.
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@lfun_continuous _ _ (g,y)).
Qed.

Lemma lfun_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i y) @ F --> g y.
Proof. by move=>P; apply: lfun_cvg=>//; apply: cvg_cst. Qed.

Lemma lfun_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g (x i)) @ F --> g y.
Proof. by move=>P; apply: lfun_cvg=>//; apply: cvg_cst. Qed.

Lemma lfun_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i (x i)) @ F).
Proof.
by move=>??; apply/cvg_ex;
exists (lim (f @ F) (lim (x @ F))); apply: lfun_cvg.
Qed.  

Lemma lfun_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i y) @ F).
Proof. by move=>P; apply: lfun_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma lfun_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g (x i)) @ F).
Proof. by move=>P; apply: lfun_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma lfun_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i (x i)) @ F) = lim (f @ F) (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: lfun_cvg. Qed.

Lemma lfun_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i y) @ F) = lim (f @ F) y.
Proof. by move=>?; apply: cvg_lim=>//; apply: lfun_cvgl. Qed.

Lemma lfun_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g (x i)) @ F) = g (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: lfun_cvgr. Qed.
End LFun.

Section Lfun_comp.
Variable (U V W : chsType) (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f: T -> 'Hom(U,V)) (g : 'Hom(U,V)) (x : T -> 'Hom(W,U)) (y : 'Hom(W,U)).

Lemma lfun_comp_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i \o x i) @ F --> g \o y.
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@lfun_comp_continuous _ _ _ (g,y)).
Qed.

Lemma lfun_comp_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i \o y) @ F --> g \o y.
Proof. by move=>P; apply: lfun_comp_cvg=>//; apply: cvg_cst. Qed.

Lemma lfun_comp_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g \o (x i)) @ F --> g \o y.
Proof. by move=>P; apply: lfun_comp_cvg=>//; apply: cvg_cst. Qed.

Lemma lfun_comp_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i \o x i) @ F).
Proof.
by move=>??; apply/cvg_ex; exists (lim (f @ F) \o (lim (x @ F)));
apply: lfun_comp_cvg.
Qed.  

Lemma lfun_comp_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i \o y) @ F).
Proof. by move=>P; apply: lfun_comp_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma lfun_comp_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g \o (x i)) @ F).
Proof. by move=>P; apply: lfun_comp_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma lfun_comp_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i \o x i) @ F) = lim (f @ F) \o (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: lfun_comp_cvg. Qed.

Lemma lfun_comp_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i \o y) @ F) = lim (f @ F) \o y.
Proof. by move=>?; apply: cvg_lim=>//; apply: lfun_comp_cvgl. Qed.

Lemma lfun_comp_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g \o (x i)) @ F) = g \o (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: lfun_comp_cvgr. Qed.
End Lfun_comp.

Section tenf_cvg.
Variable (U1 U2 V1 V2 : chsType) (UV1 : tchsType U1 V1) (UV2 : tchsType U2 V2).
Variable (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f : T -> 'Hom(U1,U2)) (g : 'Hom(U1,U2)).
Implicit Type (x : T -> 'Hom(V1,V2)) (y : 'Hom(V1,V2)).

Local Notation E := 'Hom(UV1, UV2).

Lemma tenf_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i \⊗ x i : E) @ F --> g \⊗ y.
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@tenf_continuous _ _ _ _ _ _ (g,y)).
Qed.

Lemma tenf_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i \⊗ y : E) @ F --> g \⊗ y.
Proof. by move=>P; apply: tenf_cvg=>//; apply: cvg_cst. Qed.

Lemma tenf_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g \⊗ (x i) : E) @ F --> g \⊗ y.
Proof. by move=>P; apply: tenf_cvg=>//; apply: cvg_cst. Qed.

Lemma tenf_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i \⊗ x i : E) @ F).
Proof.
by move=>??; apply/cvg_ex; exists (lim (f @ F) \⊗ (lim (x @ F)));
apply: tenf_cvg.
Qed.  

Lemma tenf_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i \⊗ y : E) @ F).
Proof. by move=>P; apply: tenf_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma tenf_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g \⊗ (x i) : E) @ F).
Proof. by move=>P; apply: tenf_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma tenf_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i \⊗ x i : E) @ F) = lim (f @ F) \⊗ (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: tenf_cvg. Qed.

Lemma tenf_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i \⊗ y : E) @ F) = lim (f @ F) \⊗ y.
Proof. by move=>?; apply: cvg_lim=>//; apply: tenf_cvgl. Qed.

Lemma tenf_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g \⊗ (x i) : E) @ F) = g \⊗ (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: tenf_cvgr. Qed.

End tenf_cvg.

Section schfnorm_cvg.
Variable (U V : chsType) (p : R).
Variable (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f : T -> 'Hom(U,V)) (g : 'Hom(U,V)).

Lemma schfnorm_cvg {FF} f g :
  f @ F --> g -> (fun i => schfnorm p (f i)) @ F --> schfnorm p g.
Proof. by apply: continuous_cvg; exact: schfnorm_continuous. Qed.

Lemma schfnorm_is_cvg {FF} f :
  cvg (f @ F) -> cvg ((fun i => schfnorm p (f i)) @ F).
Proof.
by move=>?; apply/cvg_ex; exists (schfnorm p (lim (f @ F)));
apply: schfnorm_cvg.
Qed.  

Lemma schfnorm_lim {PF} f : cvg (f @ F) ->
  lim ((fun i => schfnorm p (f i)) @ F) = schfnorm p (lim (f @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: schfnorm_cvg. Qed.

End schfnorm_cvg.

Definition opfnorm_continuous U V := @schfnorm_continuous U V 0.
Definition opfnorm_cvg U V := @schfnorm_cvg U V 0.
Definition opfnorm_is_cvg U V := @schfnorm_is_cvg U V 0.
Definition opfnorm_lim U V := @schfnorm_lim U V 0.
Definition trfnorm_continuous U V := @schfnorm_continuous U V 1.
Definition trfnorm_cvg U V := @schfnorm_cvg U V 1.
Definition trfnorm_is_cvg U V := @schfnorm_is_cvg U V 1.
Definition trfnorm_lim U V := @schfnorm_lim U V 1.
Definition fbfnorm_continuous U V := @schfnorm_continuous U V 2.
Definition fbfnorm_cvg U V := @schfnorm_cvg U V 2.
Definition fbfnorm_is_cvg U V := @schfnorm_is_cvg U V 2.
Definition fbfnorm_lim U V := @schfnorm_lim U V 2.

Section ptracef1_cvg.
Variable (U V1 V2 : chsType) (UV1 : tchsType U V1) (UV2 : tchsType U V2).
Variable (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f : T -> 'Hom(UV1,UV2)) (g : 'Hom(UV1,UV2)).

Lemma ptracef1_cvg {FF} f g :
  f @ F --> g -> (fun i => ptracef1 (f i)) @ F --> ptracef1 g.
Proof. by apply: continuous_cvg; exact: ptracef1_continuous. Qed.

Lemma ptracef1_is_cvg {FF} f :
  cvg (f @ F) -> cvg ((fun i => ptracef1 (f i)) @ F).
Proof.
by move=>?; apply/cvg_ex; exists (ptracef1 (lim (f @ F)));
apply: ptracef1_cvg.
Qed.  

Lemma ptracef1_lim {PF} f : cvg (f @ F) ->
  lim ((fun i => ptracef1 (f i)) @ F) = ptracef1 (lim (f @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: ptracef1_cvg. Qed.

End ptracef1_cvg.

Section ptracef2_cvg.
Variable (U1 U2 V : chsType) (UV1 : tchsType U1 V) (UV2 : tchsType U2 V).
Variable (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f : T -> 'Hom(UV1,UV2)) (g : 'Hom(UV1,UV2)).

Lemma ptracef2_cvg {FF} f g :
  f @ F --> g -> (fun i => ptracef2 (f i)) @ F --> ptracef2 g.
Proof. by apply: continuous_cvg; exact: ptracef2_continuous. Qed.

Lemma ptracef2_is_cvg {FF} f :
  cvg (f @ F) -> cvg ((fun i => ptracef2 (f i)) @ F).
Proof.
by move=>?; apply/cvg_ex; exists (ptracef2 (lim (f @ F)));
apply: ptracef2_cvg.
Qed.  

Lemma ptracef2_lim {PF} f : cvg (f @ F) ->
  lim ((fun i => ptracef2 (f i)) @ F) = ptracef2 (lim (f @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: ptracef2_cvg. Qed.

End ptracef2_cvg.

End Continuous.





Lemma onb_norm (U : hermitianType) (F : finType) (onb : 'ONB(F; U)) (v : U) :
  `|v| = sqrtC (\sum_i `|[< onb i; v >]|^+2).
Proof.
rewrite (hnorm_onbE onb); congr (sqrtC _); apply eq_bigr=>i _.
by rewrite -conj_dotp norm_conjC.
Qed.

Definition default_iso (U V : chsType) (dc : (dim U <= dim V)%N) :=
  mx2h (castmx ((subnKC dc), erefl) (col_mx 1%:M 0)) .
Lemma default_iso_iso U V dc : @default_iso U V dc \is isolf.
Proof.
rewrite qualifE mx2hK; apply/unitarymxP.
rewrite -!adjmxE !castmx_funE/= adjmxK castmx_mul.
rewrite adjmxE tr_col_mx map_row_mx -!adjmxE mul_row_col.
by rewrite mulmx0 addr0 adjmx1 mulmx1 castmx_id.
Qed.
HB.instance Definition _ U V dc := 
  isIsoLf.Build _ _ _ (@default_iso_iso U V dc).

Definition default_isov (U V : chsType) (dc : (dim V <= dim U)%N) :=
  mx2h (castmx (erefl, (subnKC dc)) (row_mx 1%:M 0)) .
Lemma default_isov_isov U V dc : @default_isov U V dc \is isovlf.
Proof.
rewrite qualifE mx2hK; apply/unitarymxP.
rewrite -!adjmxE !castmx_funE/= castmx_mul.
rewrite adjmxE tr_row_mx map_col_mx -!adjmxE mul_row_col.
by rewrite mul0mx addr0 adjmx1 mulmx1 castmx_id.
Qed.
HB.instance Definition _ U V dc := 
  isIsovLf.Build _ _ _ (@default_isov_isov U V dc).

Definition default_giso (U V : chsType) (dc : dim U = dim V) :=
  mx2h (castmx (dc, erefl) 1%:M).
Lemma default_giso_giso (U V : chsType) (dc : dim U = dim V) :
  default_giso dc \is gisolf.
Proof. by rewrite qualifE mx2hK !castmx_funE adjmx1 unitarymx1. Qed.
HB.instance Definition _ U V dc := 
  isGisoLf.Build _ _ _ (@default_giso_giso U V dc).

Lemma default_giso_adj (U V : chsType) (dc : dim U = dim V) :
  (default_giso dc)^A = default_giso (esym dc).
Proof.
rewrite /default_giso adj_lfunE mx2hK castmx_funE/= adjmx1.
by f_equal; move: dc {+}dc=>P1; case: _ / P1=>dc; rewrite !castmx_id.
Qed.

Section TensorLfunOrder.
Variable (U V : chsType) (UV : tchsType U V).
Implicit Type (x : 'End(U)) (y : 'End(V)).

Lemma tenf_ge0 x y :
  0%:VF ⊑ x -> 0%:VF ⊑ y -> 0%:VF ⊑ (x \⊗ y : 'End(UV)).
Proof.
move=>/gef0_formV[f1 Pf] /gef0_formV[g1 Pg].
by rewrite Pf Pg -(tenf_comp UV) -tenf_adj form_gef0.
Qed.

Lemma tenf_eq0 x y : ((x \⊗ y : 'End(UV)) == 0) = (x == 0) || (y == 0).
Proof.
apply/Bool.eq_iff_eq_true; split.
move=>/eqP/lfunP P1. case: eqP=>//=; move=>/eqP/lfun_neq0P[v /negPf Pv].
apply/eqP/lfunP=>a; apply/intro_dotl=>b;
move: (P1 (tenv v a))=>/intro_dotl/(_ (tenv (x v) b))/eqP.
by rewrite tenf_apply tenv_dot !lfunE/= !linear0 mulf_eq0 Pv/==>/eqP.
by move=>/orP[/eqP->|/eqP->]; rewrite ?linear0l ?linear0r eqxx.
Qed.

Lemma ptenf_rge0 x y : 
  0%:VF ⊏ x -> (0%:VF ⊑ (x \⊗ y : 'End(UV))) = (0%:VF ⊑ y).
Proof.
move=>/gtf0_pdP[xge0 [v Pv]].
apply/Bool.eq_iff_eq_true; split; last by apply: tenf_ge0=>//.
move/lef_dot=>P1. apply/lef_dot=>u.
move: (P1 (tenv v u)).
by rewrite tenf_apply tenv_dot !lfunE/= !linear0 pmulr_rge0.
Qed.

Lemma ptenf_lge0 y x :
  0%:VF ⊏ y -> (0%:VF ⊑ (x \⊗ y : 'End(UV))) = (0%:VF ⊑ x).
Proof.
move=>/gtf0_pdP[xge0 [v Pv]].
apply/Bool.eq_iff_eq_true; split=>[/lef_dot P1|P1]; last by apply: tenf_ge0.
apply/lef_dot=>u; move: (P1 (tenv u v)).
by rewrite tenf_apply tenv_dot !lfunE/= !linear0 pmulr_lge0.
Qed.

HB.instance Definition _ := isBRegVOrder.Build C
  'End(U) 'End(V) 'End(UV) (@tenf U U V V UV UV)
  (fun y => additive_linear (linear_tenfr UV UV y)) 
  (fun x => additive_linear (linear_tenf UV UV x)) 
  tenf_eq0 ptenf_rge0 ptenf_lge0.

End TensorLfunOrder.

Section TensorPred.

Section Iso.
Variable (U1 U2 V1 V2 : chsType) (UV1 : tchsType U1 V1) (UV2 : tchsType U2 V2).

Lemma tenf_bound1 f g : f \is bound1lf -> g \is bound1lf -> 
  (f \⊗ g : 'Hom(UV1,UV2)) \is bound1lf.
Proof. by rewrite !bound1lf_opfnormE opfnorm_tens -{3}[1]mulr1; apply/ler_pM. Qed.

Lemma tenf_bound1f (f g : 'FB1) : (f \⊗ g : 'Hom(UV1,UV2)) \is bound1lf.
Proof. by apply/tenf_bound1; apply/is_bound1lf. Qed.

HB.instance Definition _  (f g : 'FB1) :=
  isBound1Lf.Build UV1 UV2 (f \⊗ g) (tenf_bound1f f g).

Lemma tenf_iso f g : f \is isolf -> g \is isolf -> 
  (f \⊗ g : 'Hom(UV1,UV2)) \is isolf.
Proof. by rewrite !isolfE tenf_adj tenf_comp -tenf11 =>/eqP->/eqP->. Qed.  

Lemma tenf_isof (f g : 'FI) : (f \⊗ g : 'Hom(UV1,UV2)) \is isolf.
Proof. by apply/tenf_iso; apply/is_isolf. Qed.

HB.instance Definition _  (f g : 'FI) :=
  Bound1_isIsoLf.Build UV1 UV2 (f \⊗ g) (tenf_isof f g).

Lemma tenf_isov f g : f \is isovlf -> g \is isovlf -> 
  (f \⊗ g : 'Hom(UV1,UV2)) \is isovlf.
Proof. by rewrite !isovlfE tenf_adj tenf_comp -tenf11 =>/eqP->/eqP->. Qed.  

Lemma tenf_isovf (f g : 'FIv) : (f \⊗ g : 'Hom(UV1,UV2)) \is isovlf.
Proof. by apply/tenf_isov; apply/is_isovlf. Qed.

HB.instance Definition _  (f g : 'FIv) :=
  Bound1_isIsovLf.Build UV1 UV2 (f \⊗ g) (tenf_isovf f g).

HB.instance Definition _ (f g : 'FGI) :=
  GisoLf.Class (IsoLf.on (f \⊗ g : 'Hom(UV1,UV2))) (IsovLf.on (f \⊗ g)).

Lemma tenf_giso f g : f \is gisolf -> g \is gisolf -> 
  (f \⊗ g : 'Hom(UV1,UV2)) \is gisolf.
Proof. by move=>Pf Pg; move: (is_gisolf (GisoLf_Build Pf \⊗ GisoLf_Build Pg)). Qed.

Lemma tenf_gisof (f g : 'FGI) : (f \⊗ g : 'Hom(UV1,UV2)) \is gisolf.
Proof. by apply/is_gisolf. Qed.

End Iso.

Lemma tenf_unitary U V (UV : tchsType U V) f g : f \is unitarylf -> g \is unitarylf -> 
  (f \⊗ g : 'End(UV)) \is unitarylf.
Proof. by exact: tenf_iso. Qed.

Lemma tenf_unitaryf U V (UV : tchsType U V) (f g : 'FU) : 
  (f \⊗ g : 'End(UV)) \is unitarylf.
Proof. by apply/is_unitarylf. Qed.

Section EndPred.
Variable (U V : chsType) (UV : tchsType U V).

Lemma tenf_normal f g : f \is normallf -> g \is normallf -> 
  (f \⊗ g : 'End(UV)) \is normallf.
Proof. by rewrite !normallfE tenf_adj !tenf_comp=>/eqP->/eqP->. Qed.

Lemma tenf_normalf (f g : 'FN) : (f \⊗ g : 'End(UV)) \is normallf.
Proof. by apply/tenf_normal; apply/is_normallf. Qed.

HB.instance Definition _  (f g : 'FN) :=
  isNormalLf.Build UV (f \⊗ g) (tenf_normalf f g).

Lemma tenf_herm f g : f \is hermlf -> g \is hermlf -> 
  (f \⊗ g : 'End(UV)) \is hermlf.
Proof. by rewrite !hermlfE tenf_adj=>/eqP->/eqP->. Qed.

Lemma tenf_hermf (f g : 'FH) : (f \⊗ g : 'End(UV)) \is hermlf.
Proof. by apply/tenf_herm; apply/is_hermlf. Qed.

HB.instance Definition _  (f g : 'FH) :=
  Normal_isHermLf.Build UV (f \⊗ g) (tenf_hermf f g).

Lemma tenf_psd f g : f \is psdlf -> g \is psdlf -> 
  (f \⊗ g : 'End(UV)) \is psdlf.
Proof. by rewrite !psdlfE=>??; apply bregv_ge0. Qed.

Lemma tenf_psdf (f g : 'F+) : (f \⊗ g : 'End(UV)) \is psdlf.
Proof. by apply/tenf_psd; apply/is_psdlf. Qed.

HB.instance Definition _  (f g : 'F+) :=
  Herm_isPsdLf.Build UV (f \⊗ g) (tenf_psdf f g).

HB.instance Definition _ (f g : 'FO) :=
  ObsLf.Class (PsdLf.on (f \⊗ g : 'End(UV))) (Bound1Lf.on (f \⊗ g)).

Lemma tenf_obs f g : f \is obslf -> g \is obslf -> 
  (f \⊗ g : 'End(UV)) \is obslf.
Proof. by move=>Pf Pg; move: (is_obslf (ObsLf_Build Pf \⊗ ObsLf_Build Pg)). Qed.

Lemma tenf_obsf (f g : 'FO) : (f \⊗ g : 'End(UV)) \is obslf.
Proof. by apply/is_obslf. Qed.

Lemma tenf_den f g : f \is denlf -> g \is denlf -> 
  (f \⊗ g : 'End(UV)) \is denlf.
Proof.
rewrite !denlfE tenf_trlf=>/andP[P1 P2]/andP[P3 P4].
apply/andP; split; first by apply/tenf_psd.
by rewrite mulr_ile1// psdlf_trlf.
Qed.

Lemma tenf_denf (f g : 'FD) : (f \⊗ g : 'End(UV)) \is denlf.
Proof. by apply/tenf_den; apply/is_denlf. Qed.

HB.instance Definition _  (f g : 'FD) :=
  Obs_isDenLf.Build UV (f \⊗ g) (tenf_denf f g).

Lemma tenf_den1 f g : f \is den1lf -> g \is den1lf -> 
  (f \⊗ g : 'End(UV)) \is den1lf.
Proof.
rewrite !den1lfE tenf_trlf=>/andP[P1 /eqP ->]/andP[P3 /eqP ->];
by rewrite mulr1 eqxx andbT tenf_psd.
Qed.

Lemma tenf_den1f (f g : 'FD1) : (f \⊗ g : 'End(UV)) \is den1lf.
Proof. by apply/tenf_den1; apply/is_den1lf. Qed.

HB.instance Definition _  (f g : 'FD1) :=
  Den_isDen1Lf.Build UV (f \⊗ g) (tenf_den1f f g).

Lemma tenf_proj f g : f \is projlf -> g \is projlf -> 
  (f \⊗ g : 'End(UV)) \is projlf.
Proof.
rewrite !projlfE tenf_adj tenf_comp;
by do 2 move=>/andP[/eqP -> /eqP ->]; apply/andP; split.
Qed.

Lemma tenf_projf (f g : 'FP) : (f \⊗ g : 'End(UV)) \is projlf.
Proof. by apply/tenf_proj; apply/is_projlf. Qed.

HB.instance Definition _  (f g : 'FP) :=
  Obs_isProjLf.Build UV (f \⊗ g) (tenf_projf f g).

HB.instance Definition _ (f g : 'FP1) :=
  Proj1Lf.Class (ProjLf.on (f \⊗ g : 'End(UV))) (Den1Lf.on (f \⊗ g)).

Lemma tenf_proj1 f g : f \is proj1lf -> g \is proj1lf -> 
  (f \⊗ g : 'End(UV)) \is proj1lf.
Proof. by move=>Pf Pg; move: (is_proj1lf (Proj1Lf_Build Pf \⊗ Proj1Lf_Build Pg)). Qed.

Lemma tenf_proj1f (f g : 'FP1) : (f \⊗ g : 'End(UV)) \is proj1lf.
Proof. by apply/is_proj1lf. Qed.

End EndPred.
End TensorPred.

Definition trace_nincr (U V : chsType) (F:finType) (f : F -> 'Hom(U,V)) 
  := (\sum_i ((f i)^A \o (f i)) ⊑ \1)%VF.

Definition trace_presv (U V : chsType) (F:finType) (f : F -> 'Hom(U,V)) 
  := (\sum_i ((f i)^A \o (f i)) == \1)%VF.

Lemma trace_presv_nincr (U V : chsType) (F:finType) (f : F -> 'Hom(U,V)) :
  trace_presv f -> trace_nincr f.
Proof. by rewrite /trace_presv /trace_nincr=>/eqP->. Qed.

(* trace nonincreasing *)
HB.mixin Record isTraceNincr (U V : chsType) (F : finType) (f : F -> 'Hom(U,V)) := {
  is_trnincr : trace_nincr f;
}.

#[short(type="tnType")]
HB.structure Definition TraceNincr (U V : chsType) (F : finType) :=
  { f of isTraceNincr U V F f}.

Notation "''TN' ( F ; S , T )" := (tnType S T F) : type_scope.
Notation "''TN' ( F ; S )"     := ('TN(F; S, S)) : type_scope.
Notation "''TN'" := ('TN(_; _, _)) (only parsing): type_scope.

Module TraceNincrExports.
#[deprecated(since="mathcomp 2.0.0", note="Use TraceNincr.clone instead.")]
Notation "[ 'TN' 'of' f 'as' g ]" := (@TraceNincr.clone _ _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use TraceNincr.clone instead.")]
Notation "[ 'TN' 'of' f ]" := (@TraceNincr.clone _ _ _ f _) : form_scope.
End TraceNincrExports.
HB.export TraceNincrExports.

HB.mixin Record TraceNincr_isQMeasure (U V : chsType) (F : finType) 
  f of isTraceNincr U V F f := {
  is_qmeasure : trace_presv f;
}.

#[short(type="qmType")]
HB.structure Definition QMeasure (U V : chsType) (F : finType) :=
  { f of @TraceNincr U V F f & TraceNincr_isQMeasure U V F f}.

HB.factory Record isQMeasure (U V : chsType) (F : finType) (f : F -> 'Hom(U,V)) := {
  is_qmeasure : trace_presv f; 
}.
HB.builders Context U V F f of isQMeasure U V F f.
  HB.instance Definition _ := isTraceNincr.Build U V F f (trace_presv_nincr is_qmeasure).
  HB.instance Definition _ := TraceNincr_isQMeasure.Build U V F f is_qmeasure.
HB.end.

Notation "''QM' ( F ; S , T )" := (qmType S T F) : type_scope.
Notation "''QM' ( F ; S )"     := ('QM(F; S, S)) : type_scope.
Notation "''QM'" := ('QM(_; _, _)) (only parsing): type_scope.
Notation tpType := qmType (only parsing).

Module QMeasureExports.
#[deprecated(since="mathcomp 2.0.0", note="Use QMeasure.clone instead.")]
Notation "[ 'QM' 'of' f 'as' g ]" := (@QMeasure.clone _ _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use QMeasure.clone instead.")]
Notation "[ 'QM' 'of' f ]" := (@QMeasure.clone _ _ _ f _) : form_scope.
End QMeasureExports.
HB.export QMeasureExports.

Section QMBuild.
Variable (U V : chsType) (F : finType) (f : F -> 'Hom(U,V)).

Definition TraceNincr_Build (H : trace_nincr f) :=
  TraceNincr.Pack (TraceNincr.Class (isTraceNincr.Axioms_ V F f H)).
Definition QMeasure_Build (H : trace_presv f) :=
  QMeasure.Pack (QMeasure.Class (TraceNincr_isQMeasure.Axioms_ F f 
    (isTraceNincr.Axioms_ V F f (trace_presv_nincr H)) H)).

Lemma TraceNincr_BuildE (tn : trace_nincr f) : f = TraceNincr_Build tn.
Proof. by []. Qed.
Lemma QMeasure_BuildE (tp : trace_presv f) : f = QMeasure_Build tp.
Proof. by []. Qed.
End QMBuild.

Lemma mulmx_diag_colrow (T : comRingType) m n p 
  (A : 'M[T]_(m,n)) (B : 'M[T]_(n,p)) (D : 'rV_n) :
    A *m diag_mx D *m B = \sum_i D 0 i *: (col i A *m row i B).
Proof.
clear; rewrite -mulmxA mulmx_colrow.
by apply eq_bigr => i _; rewrite row_diag_mul linearZr.
Qed.

Lemma unitary_rowMcol (T : numClosedFieldType) m (u : 'M[T]_m) i :
  u \is unitarymx -> (row i u^*t *m col i u) 0 0 = 1.
Proof.
by move=>/unitarymxPV/matrixP/(_ i i); rewrite -{2}[u]adjmxK dot_dotmxE 
  dotmxE -adjmxE adj_row adjmxK=>->; rewrite mxE eqxx.
Qed.

Section TNQMTheory.
Variable (U V : chsType).

Lemma trNincrP (F : finType) (A B : 'TN(F;U,V)) : A =1 B <-> A = B.
Proof.
split=>[/funext|->//]. case: A=>A[[P1]]/=; case: B=>B[[P2]]/= eqAB.
by move: P1; rewrite eqAB=>P1; rewrite (eq_irrelevance P1 P2).
Qed.

Lemma qmeasureP (F : finType) (A B : 'QM(F;U,V)) : A =1 B <-> A = B.
Proof.
split=>[/funext|->//]. case: A=>A[[PA1]][PA2]/=; case: B=>B[[PB1]][PB2]/= eqAB.
by move: PA1 PA2; rewrite eqAB=>PA1 PA2;
rewrite (eq_irrelevance PA1 PB1) (eq_irrelevance PA2 PB2).
Qed.
Definition trPresvP := qmeasureP.

Definition is_trpresv := @is_qmeasure.

Lemma qmeasure_tpE (F : finType) (A : 'QM(F;U,V)) :
  \sum_i ((A i)^A \o A i) = \1.
Proof. apply/eqP/is_qmeasure. Qed.

Lemma tn_trlf_psd (F : finType) (A : 'TN(F;U,V)) x :
  x \is psdlf -> \sum_i \Tr (A i \o x \o (A i)^A) <= \Tr x.
Proof.
under eq_bigr do rewrite lftraceC comp_lfunA.
rewrite -linear_sum/= -linear_suml/= -{3}(comp_lfun1l x)=>Px.
by apply/lef_psdtr=>[|//]; apply/is_trnincr.
Qed.

Lemma qm_trlf (F : finType) (A : 'QM(F;U,V)) x :
  \sum_i \Tr (A i \o x \o (A i)^A) = \Tr x.
Proof. 
under eq_bigr do rewrite lftraceC comp_lfunA.
by rewrite -linear_sum/= -linear_suml/= qmeasure_tpE comp_lfun1l.
Qed.
Definition tp_trlf := qm_trlf.

Lemma scalemx_le m (a b: C) : a <= b -> (a%:M : 'M_m) ⊑ b%:M.
Proof.
move=>P1; rewrite le_lownerE; apply/psdmx_dot=>u.
rewrite mulmxBr !mul_mx_scalar -scalerBl -scalemxAl linearZ/= nnegrE.
apply mulr_ge0. by rewrite subr_ge0. by rewrite formV_tr_ge0.
Qed.

Definition dualqm (F : finType) (f : F -> 'Hom(U,V)) (O : F -> 'End(V)) :=
  \sum_i ((f i)^A \o (O i) \o (f i)).

Lemma dualqm_obslf (F: finType) (M : 'TN(F;U,V)) (Of : F -> 'FO(V)) :
  dualqm M Of \is obslf.
Proof.
rewrite obslfE. apply/andP. split.
by rewrite sumv_ge0// =>i _; rewrite gef0_formf// obsf_ge0.
move: (@is_trnincr _ _ _ M); apply/le_trans.
rewrite /dualqm lev_sum// =>i _; rewrite -{2}[(M i)^A]comp_lfun1r.
by apply/lef_form/obsf_le1.
Qed.
HB.instance Definition _ F M O := 
  isObsLf.Build _ _ (@dualqm_obslf F M O).
(* Canonical dualqm_obsfType U V F M O := ObsLf_Build (@dualqm_obslf U V F M O). *)

Lemma formlf_sum_bound1 (F : finType) (N : 'TN(F;U,V)) 
  (W X : chsType) (A : 'FB1(V,W)) (B : 'FB1(X,U)) (C : F -> 'FB1(X)) :
    (forall i j, i != j -> (N i)^A \o N j = 0) ->
    (\sum_i (N i \o (N i)^A) <= \1) ->
      \sum_i formlf (A \o N i \o B) (C i) \is bound1lf.
Proof.
move=>Pij PN.
rewrite bound1lf_form_le1 -formlf1EV adjf_sum.
under eq_bigr do rewrite formlf_adj -comp_lfunA -formlf_comp formlfE -comp_lfunA.
rewrite -linear_sumr/= -formlf_comp; apply/formlf_bound1f_le1.
rewrite -linear_suml/= -formlf_comp formlf1EV.
apply: (le_trans (formlf_lef _ (bound1f_form_le1 A))).
under eq_bigr do rewrite -formlf_comp formlfE.
rewrite formlf_sum_diag.
by move=>i j /Pij nij; rewrite comp_lfun1r adjf_comp adjfK 
  comp_lfunA [LHS]comp_lfunACA nij comp_lfun0r comp_lfun0l.
apply/(le_trans _ PN)/lev_sum=>i _.
rewrite -formlf1E -comp_lfunA -formlf_comp; apply/formlf_lef.
rewrite [in X in formlf X \1]formlfE -!comp_lfunA -!formlf_comp.
apply/formlf_bound1f_le1/formlf_bound1f_le1/formlf_bound1f_le1.
apply: (le_trans _ (@is_trnincr _ _ _ N)).
by rewrite (bigD1 i)//= formlf1EV levDl sumv_ge0// =>j _; rewrite form_gef0.
Qed.

End TNQMTheory.

HB.lock Definition sumoutp (H G : hermitianType) (F : finType) (l : F -> C) 
  (f : F -> H) (g : F -> G) : 'Hom(H,G) := 
  (\sum_i (l i) *: [> g i ; f i <]).
Canonical sumoutp_unlockable := Unlockable sumoutp.unlock.

Section CastFinFun.

Definition castfun (F G : finType) (eqc : #|F| = #|G|) (T : Type) (f : F -> T) :=
  (fun i : G => f (enum_val (cast_ord (esym eqc) (enum_rank i)))).
Lemma castfun_id (F : finType) erefl_c T (f : F -> T) :
  castfun erefl_c f = f.
Proof. by apply/funext=>i; rewrite/castfun cast_ord_id enum_rankK. Qed.
Lemma castfun_comp (F G K: finType) (eqf : #|F| = #|G|) (eqg : #|G| = #|K|) 
  T (f : F -> T) : 
  castfun eqg (castfun eqf f) = castfun (etrans eqf eqg) f.
Proof.
apply/funext=>i; rewrite /castfun enum_valK cast_ord_comp.
by rewrite (eq_irrelevance (etrans (esym eqg) (esym eqf)) (esym (etrans eqf eqg))).
Qed.
Lemma castfun_const (F G : finType) (eqc : #|F| = #|G|) (T : Type) (x : T) :
  castfun eqc (fun=>x) = (fun=>x).
Proof. by []. Qed.

Lemma castfun_ponb (H : hermitianType) (F G : finType) (eqc : #|F| = #|G|) (f : 'PONB(F;H)) :
  forall i j, [< (castfun eqc f) i ; (castfun eqc f) j >] = (i == j)%:R.
Proof.
by move=>i j; rewrite /castfun onb_dot enum_ord_eq enum_valK 
  cast_ord_comp cast_ord_id (can_eq enum_rankK).
Qed.
HB.instance Definition _ (H : hermitianType) (F G : finType) eqc (f : 'PONB(F;H)) :=
  isPONB.Build H G (castfun eqc f) (@castfun_ponb H F G eqc f).

Lemma castfun_card (H : hermitianType) (F G : finType) (eqc : #|F| = #|G|) (f : 'ONB(F;H)) :
  #|G| = dim H.
Proof. by rewrite -eqc (@onb_card H F f). Qed.
HB.instance Definition _ (H : hermitianType) (F G : finType) eqc (f : 'ONB(F;H)) :=
  isFullDim.Build H G (castfun eqc f) (@castfun_card H F G eqc f).

(* standard form of decomposition *)
(* Fact sumoutp_key : unit. Proof. by []. Qed. *)

Lemma sumoutpE H G F l f g : 
  @sumoutp H G F l f g = \sum_i (l i) *: [> g i ; f i <].
Proof. by rewrite sumoutp.unlock. Qed.

Lemma sumoutp_adj (H G : hermitianType) (F : finType) (l : F -> C) 
  (f : F -> H) (g : F -> G) :
  (sumoutp l f g)^A = sumoutp (fun i=>(l i)^*) g f.
Proof.
rewrite !sumoutpE raddf_sum; apply eq_bigr=>i _.
by rewrite/=adjfZ adj_outp; simpc.
Qed.

Lemma sumoutp_comp (H G K: hermitianType) (F : finType) (l l' : F -> C) 
  (f : 'PONB(F;H)) (g : F -> G) (h : F -> K):
  (sumoutp l f g) \o (sumoutp l' h f) = sumoutp (fun i=>l i * l' i) h g.
Proof.
rewrite !sumoutpE linear_suml; apply eq_bigr=>i _.
rewrite /= linear_sumr (bigD1 i)//= big1=>[j/negPf nj|];
rewrite/= -!(comp_lfunZl, comp_lfunZr) outp_comp onb_dot.
by rewrite eq_sym nj scale0r !scaler0.
by rewrite eqxx !scalerA mulr1 addr0.
Qed.

Lemma sumoutp_apply (H G : hermitianType) (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : F -> G) i :
  (sumoutp l f g) (f i) = l i *: g i.
Proof.
by rewrite sumoutpE sum_lfunE (bigD1 i)//= big1=>[j/negPf nj|];
rewrite -outpZl outpE onb_dot ?nj ?scale0r// eqxx scale1r addr0.
Qed.

Lemma sumoutp_applyC (H G : hermitianType) (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : F -> G) i :
  (sumoutp l f g) (ponb_compl f i) = 0.
Proof.
rewrite sumoutpE sum_lfunE big1// =>j _.
by rewrite lfunE/= outpE ponb_ortho_compl scale0r scaler0.
Qed.

Lemma sumoutp_compl H (F : finType) (f : 'PONB(F;H)) :
  sumoutp (fun=>1) f f + sumoutp (fun=>1) (ponb_compl f) (ponb_compl f) = \1.
Proof.
apply/(intro_onb (ponb_ext f))=>/= i.
rewrite !lfunE/=; case: i=>i; rewrite ?ponb_extCE ?ponb_extE 
  ?sumoutp_apply ?sumoutp_applyC scale1r ?add0r//.
rewrite sumoutpE sum_lfunE big1 ?addr0// =>j _.
by rewrite scale1r outpE ponb_ortho_complV scale0r.
Qed.

End CastFinFun.

Section SumoutpLinear.
Variable (H G : hermitianType) (F : finType).
Implicit Type (l : F -> C) (f : F -> H) (g : F -> G) (c : C).

Lemma sumoutpZ c l f g :
  c *: (sumoutp l f g) = sumoutp (fun i=> c * (l i)) f g.
Proof.
by rewrite !sumoutpE raddf_sum; apply eq_bigr=>i _; rewrite/= scalerA.
Qed.

Lemma sumoutpZl c l f g :
  c *: (sumoutp l f g) = sumoutp l (fun i=>c^* *: f i) g.
Proof.
by rewrite !sumoutpE raddf_sum; apply eq_bigr=>i _; rewrite/= outpZr conjCK !scalerA mulrC.
Qed.

Lemma sumoutpZr c l f g :
  c *: (sumoutp l f g) = sumoutp l f (fun i=>c *: g i).
Proof.
by rewrite !sumoutpE raddf_sum; apply eq_bigr=>i _; rewrite/= outpZl !scalerA mulrC.
Qed.

Lemma sumoutpD l l' f g :
  (sumoutp l f g) + (sumoutp l' f g)= sumoutp (fun i=>l i + l' i) f g.
Proof.
by rewrite !sumoutpE -big_split/=; under eq_bigr do rewrite -scalerDl.
Qed.

Lemma sumoutpDl l f f' g :
  (sumoutp l f g) + (sumoutp l f' g)= sumoutp l (fun i=>f i + f' i) g.
Proof.
by rewrite !sumoutpE -big_split/=; under eq_bigr do rewrite/= -scalerDr -outpDr.
Qed.

Lemma sumoutpDr l f g g' :
  (sumoutp l f g) + (sumoutp l f g')= sumoutp l f (fun i=>g i + g' i).
Proof.
by rewrite !sumoutpE -big_split/=; under eq_bigr do rewrite -scalerDr -outpDl.
Qed.

Lemma sumoutpN l f g :
  - (sumoutp l f g)= sumoutp (fun i=>- l i) f g.
Proof.
by rewrite !sumoutpE linear_sum/=; under eq_bigr do rewrite -scaleNr.
Qed.

Lemma sumoutpNl l f g :
  - (sumoutp l f g)= sumoutp l (fun i=>- f i) g.
Proof.
by rewrite !sumoutpE linear_sum/=; under [RHS]eq_bigr do rewrite/= outpNr scalerN.
Qed.

Lemma sumoutpNr l f g :
  - (sumoutp l f g)= sumoutp l f (fun i=>- g i).
Proof.
by rewrite !sumoutpE linear_sum/=; under [RHS]eq_bigr do rewrite/= outpNl scalerN.
Qed.

End SumoutpLinear.

Section sumoutp_property1.
Variable (H : chsType).
Implicit Type (G : chsType).

Lemma sumoutp_eq (G : chsType) (F : finType) (l l' : F -> C) 
  (f : F -> H) (g : F -> G) :
    l =1 l' -> sumoutp l f g = sumoutp l' f g.
Proof. by move=>P; rewrite !sumoutpE; apply eq_bigr=>i _; rewrite P. Qed.
Lemma sumoutp_cast (G : chsType) (F K: finType) (eqc : #|F| = #|K|) 
  (l : F -> C) (f : F -> H) (g : F -> G) :
  sumoutp (castfun eqc l) (castfun eqc f) (castfun eqc g) = sumoutp l f g.
Proof.
pose h i := enum_val (cast_ord (esym eqc) (enum_rank i)).
rewrite sumoutp.unlock (reindex h)//. 
exists (fun i=>enum_val (cast_ord eqc (enum_rank i)))=>i _;
by rewrite /h enum_valK cast_ord_comp cast_ord_id enum_rankK.
Qed.

Lemma sumoutp_schfnorm G (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : 'PONB(F;G)) p :
    schfnorm p (sumoutp l f g) = lpnorm p (\row_(i < #|F|) l (enum_val i)).
Proof.
pose mU := \matrix_(i < dim H,j < #|F|) h2c (f (enum_val j)) i 0.
pose mV := \matrix_(i < dim G,j < #|F|) h2c (g (enum_val j)) i 0.
suff mUU : mU^*t \is unitarymx.
suff mUV : mV^*t \is unitarymx.
set mv := \row_(j < #|F|) l (enum_val j).
have PmA : h2mx (sumoutp l f g) = mV *m diag_mx mv *m mU^*t.
  rewrite sumoutpE linear_sum/= mulmx_diag_colrow big_enum_val/=.
  apply eq_bigr=>i _; rewrite linearZ/= h2mx_outp mxE; f_equal.
  by apply/matrixP=>j k; rewrite !mxE !big_ord1 !mxE.
by rewrite schfnorm.unlock PmA schnormUr// schnormUl_cond// schnorm_diag.
all: apply/unitarymxP/matrixP=>j k;
  rewrite -adjmxE adjmxK mulmx_rowcol -adj_col !mxE -(inj_eq enum_val_inj).
1: rewrite -(onb_dot g). 2: rewrite -(onb_dot f).
all: by rewrite dotp_mulmx mxE; apply eq_bigr=>??; rewrite !mxE.
Qed.

Lemma sumoutp_opfnorm G (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : 'PONB(F;G)) :
    opfnorm (sumoutp l f g) = 0 \/ exists i, opfnorm (sumoutp l f g) = `|l i|.
Proof.
rewrite sumoutp_schfnorm.
have [/eqP PF|] := boolP (#|F| == 0).
  by left; rewrite mx_dim0_cond ?PF ?orbT// lpnorm0.
rewrite -lt0n=>/card_gt0P[i _].
right; rewrite lpnorm.unlock lpnormrc.unlock ltr01.
rewrite (bigmax_eq_arg 0 (ord0,enum_rank i))//= ord1 mxE.
by set j := enum_val _; exists j; rewrite normrcE.
Qed.

Lemma sumoutp_trfnorm G (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : 'PONB(F;G)) :
    trfnorm (sumoutp l f g) = \sum_i `|l i|.
Proof.
rewrite sumoutp_schfnorm l1normE big_ord1 [RHS]big_enum_val/=.
by under eq_bigr do rewrite mxE.
Qed.

Lemma sumoutp_fbfnorm G (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : 'PONB(F;G)) :
    fbfnorm (sumoutp l f g) = sqrtC (\sum_i `|l i| ^+ 2).
Proof.
rewrite sumoutp_schfnorm l2normE big_ord1 [in RHS]big_enum_val/=.
by under eq_bigr do rewrite mxE.
Qed.

Lemma sumoutp_normal (F : finType) (f : 'PONB(F;H)) (l : F -> C) :
  sumoutp l f f \is normallf.
Proof.
apply/normallfP; rewrite sumoutp_adj !sumoutpE linear_sumr linear_suml.
apply eq_bigr=>i _ /=; rewrite linear_suml linear_sumr.
apply eq_bigr=>j _ /=; rewrite linearZr linearZl linearZl linearZr.
do 2 f_equal; rewrite /= !outp_comp !onb_dot eq_sym.
by case: eqP=>[->//|]; rewrite !scale0r.
Qed.
HB.instance Definition _ (F : finType) (f : 'PONB(F;H)) l :=
  isNormalLf.Build H (sumoutp l f f) (@sumoutp_normal F f l).

Lemma sumoutp_herm (F : finType) (f : F -> H) (l : F -> C) 
  (P : forall i, l i \is Num.real) :
  sumoutp l f f \is hermlf.
Proof.
apply/hermlfP; rewrite sumoutpE raddf_sum; apply eq_bigr=>i _.
by rewrite /=adjfZ adj_outp conj_Creal.
Qed.
Definition sumoutp_hermfType F f l P := HermLf_Build (@sumoutp_herm F f l P).

Lemma sumoutp_psd (F : finType) (f : F -> H) (l : F -> C) 
  (P : forall i, 0 <= l i) :
  sumoutp l f f \is psdlf.
Proof.
rewrite sumoutpE psdlf_sum// =>i _.
by rewrite psdlfZ// outp_psd.
Qed.
Definition sumoutp_psdfType F f l P := PsdLf_Build (@sumoutp_psd F f l P).

Lemma sumoutp_obs (F : finType) (f : 'PONB(F;H)) (l : F -> C) 
  (P : forall i, 0 <= l i <= 1) :
  sumoutp l f f \is obslf.
Proof.
apply/obslf_lefP; split.
by rewrite -psdlfE sumoutp_psd// =>i; move: (P i)=>/andP[].
apply/(le_trans _ (sumponb_out f)).
rewrite sumoutpE lev_sum// =>i _.
rewrite -[leRHS]scale1r -subv_ge0 -scalerBl -psdlfE psdlfZ ?outp_psd//.
by rewrite subr_ge0; move: (P i)=>/andP[].
Qed.
Definition sumoutp_obsfType F f l P := ObsLf_Build (@sumoutp_obs F f l P).

Lemma sumoutp_den (F : finType) (f : F -> H) (l : F -> C) 
  (P1 : forall i, 0 <= l i) (P2 : \sum_i l i * [< f i ; f i >] <= 1) :
  sumoutp l f f \is denlf.
Proof.
apply/denlfP; split; first by apply/sumoutp_psd.
by rewrite sumoutpE linear_sum/=; under eq_bigr do rewrite linearZ/= outp_trlf.
Qed.
Definition sumoutp_denfType F f l P1 P2 := DenLf_Build (@sumoutp_den F f l P1 P2).

Lemma sumoutp_den1 (F : finType) (f : F -> H) (l : F -> C) 
  (P1 : forall i, 0 <= l i) (P2 : \sum_i l i * [< f i ; f i >] = 1) :
  sumoutp l f f \is den1lf.
Proof.
apply/den1lfP; split; first by apply/sumoutp_psd.
by rewrite sumoutpE linear_sum/=; under eq_bigr do rewrite linearZ/= outp_trlf.
Qed.
Definition sumoutp_den1fType F f l P1 P2 := Den1Lf_Build (@sumoutp_den1 F f l P1 P2).

Lemma sumoutp_proj (F : finType) (f : 'PONB(F;H)) :
  sumoutp (fun=>1) f f \is projlf.
Proof.
apply/projlfP; split; first by apply/hermlfP/sumoutp_herm=>x; rewrite real1.
rewrite sumoutpE linear_suml; apply eq_bigr=>i _.
by rewrite linear_sumr (bigD1 i)//= big1=>[j/negPf nj|];
rewrite ?scale1r outp_comp onb_dot ?eqxx ?addr0 ?scale1r// eq_sym nj scale0r.
Qed.
HB.instance Definition _ (F : finType) (f : 'PONB(F;H)) :=
  isProjLf.Build H (sumoutp (fun=>1) f f) (@sumoutp_proj F f).

Lemma sumoutp_unitary (F : finType) (f g : 'ONB(F;H))
  (l : F -> C) (P : forall i, `|l i| = 1) :
  sumoutp l f g \is unitarylf.
Proof.
apply/unitarylfP; rewrite sumoutp_adj sumoutp_comp -(sumonb_out f) sumoutpE.
by apply eq_bigr=>i _; rewrite -normCKC P expr1n scale1r.
Qed.
Definition sumoutp_unitaryfType F f g l P := UnitaryLf_Build (@sumoutp_unitary F f g l P).

Lemma sumoutp_trlf (F : finType) l (f : 'PONB(F;H)) :
  \Tr (sumoutp l f f) = \sum_i (l i).
Proof.
rewrite sumoutpE linear_sum/=;
by under eq_bigr do rewrite/= linearZ/= outp_trlf ns_dot mulr1.
Qed.

Lemma sumoutp_cst_trlf (F : finType) (f : 'PONB(F;H)) (c : C):
  \Tr (sumoutp (fun=>c) f f) = c * #|F|%:R.
Proof. by rewrite sumoutp_trlf sumr_const mulr_natr. Qed.

Lemma sumoutp1_trlf (F : finType) (f : 'PONB(F;H)) :
  \Tr (sumoutp (fun=>1) f f) = #|F|%:R.
Proof. by rewrite sumoutp_cst_trlf mul1r. Qed.

End sumoutp_property1.

Section sumoutp_property2.

Variable (H G : chsType).

Lemma sumoutp_bound1 (F : finType) (f : 'PONB(F;H)) (g : 'PONB(F;G)) 
  (l : F -> C) (P : forall i, `|l i| <= 1) :
  sumoutp l f g \is bound1lf.
Proof.
rewrite bound1lf_form_le1 sumoutp_adj sumoutp_comp obslf_le1//.
apply/sumoutp_obs=>i; rewrite -normCKC exprn_ge0//= -[leRHS]mulr1.
by rewrite -expr2 ler_pXn2r// nnegrE.
Qed.
Definition sumoutp_bound1fType F f g l P := Bound1Lf_Build (@sumoutp_bound1 F f g l P).

Lemma sumoutp_iso (F : finType) (f : 'ONB(F;H)) (g : 'PONB(F;G)) 
  (l : F -> C) (P : forall i, `|l i| = 1) :
  sumoutp l f g \is isolf.
Proof.
apply/isolfP; rewrite sumoutp_adj sumoutp_comp.
under eq_fun do rewrite -normCKC P expr1n.
rewrite sumoutpE; under eq_bigr do rewrite scale1r; exact: sumonb_out.
Qed.
Definition sumoutp_isofType F f g l P := IsoLf_Build (@sumoutp_iso F f g l P).

Lemma sumoutp_isov (F : finType) (f : 'PONB(F;H)) (g : 'ONB(F;G)) 
  (l : F -> C) (P : forall i, `|l i| = 1) :
  sumoutp l f g \is isovlf.
Proof.
apply/isovlfP; rewrite sumoutp_adj sumoutp_comp.
under eq_fun do rewrite -normCK P expr1n.
rewrite sumoutpE; under eq_bigr do rewrite scale1r; exact: sumonb_out.
Qed.
Definition sumoutp_isovfType F f g l P := IsovLf_Build (@sumoutp_isov F f g l P).

Lemma sumoutp_giso (F : finType) (f : 'ONB(F;H)) (g : 'ONB(F;G)) 
  (l : F -> C) (P : forall i, `|l i| = 1) :
  sumoutp l f g \is gisolf.
Proof. by rewrite gisolf_isoE sumoutp_iso// sumoutp_isov. Qed.
Definition sumoutp_gisofType F f g l P := GisoLf_Build (@sumoutp_giso F f g l P).

End sumoutp_property2.

Lemma ranklf_le_dom (H G : chsType) (U : 'Hom(H,G)) : (\Rank U <= dim H)%N.
Proof. by rewrite lfrankE rank_leq_col. Qed.
Lemma ranklf_le_codom (H G : chsType) (U : 'Hom(H,G)) : (\Rank U <= dim G)%N.
Proof. by rewrite lfrankE rank_leq_row. Qed.

Section SpectralDecomposition.
Variable (H : chsType).

Definition eigenvec (U : 'End(H)) i :=
  c2h (col i (eigenmx (h2mx U))).
Definition eigenval (U : 'End(H)) i :=
  spectral_diag (h2mx U) 0 i.

Lemma eigenvec_onb (U : 'End(H)) i j : 
  [< eigenvec U i ; eigenvec U j >] = (i == j)%:R.
Proof.
by rewrite dotp_mulmx !c2hK adjmxE tr_col map_row -mulmx_rowcol -adjmxE
  unitarymxKV /eigenmx ?trmxC_unitary ?spectral_unitarymx// mxE.
Qed.

HB.instance Definition _ (U : 'End(H)) :=
  isPONB.Build H 'I_(dim H) (eigenvec U) (@eigenvec_onb U).
HB.instance Definition _ (U : 'End(H)) :=
  isFullDim.Build H 'I_(dim H) (eigenvec U) (@card_ord _).
HB.instance Definition _ (U : 'End(H)) (i : 'I_(dim H)) := 
  NormalState.copy (eigenvec U i) ((eigenvec U : 'PONB) i : 'NS).

Local Notation spectral U := (sumoutp (eigenval U) (eigenvec U) (eigenvec U)).

Lemma eigenP U : U \is normallf -> U = spectral U.
Proof.
rewrite normallf_h2mx=>/eigen_dec P.
apply/h2mx_inj; rewrite sumoutpE P linear_sum/= .
rewrite mulmx_colrow; apply eq_bigr=>i _.
rewrite col_diag_mul linearZ/= /eigenval /eigenvec -scalemxAl; f_equal.
by rewrite outp_canonicalE /= mx2hK c2hK !adjmxE tr_col map_row.
Qed.

Lemma eigenE (U : 'FN) : U%:VF = spectral U.
Proof. by rewrite -eigenP// ?is_normallf. Qed.

Lemma eigen_trlfP U : U \is normallf -> \Tr U = \sum_i (eigenval U i).
Proof. by move=>/eigenP=>{1}->; rewrite sumoutp_trlf. Qed.
Lemma eigen_trlf (U : 'FN) : \Tr U = \sum_i (eigenval U i).
Proof. by apply/eigen_trlfP/is_normallf. Qed.

(* relation to norm *)
Lemma eigenval_opfnormP U : U \is normallf -> 
  opfnorm U = 0 \/ exists i, opfnorm U = `|eigenval U i|.
Proof. by move=>/eigenP {1 2}->; apply sumoutp_opfnorm. Qed.
Lemma eigenval_opfnorm (U : 'FN) :
  opfnorm U = 0 \/ exists i, opfnorm U = `|eigenval U i|.
Proof. by apply/eigenval_opfnormP/is_normallf. Qed.

Lemma eigenval_trfnormP U : U \is normallf -> 
  trfnorm U = \sum_i `|eigenval U i|.
Proof. by move=>/eigenP {1}->; apply sumoutp_trfnorm. Qed.
Lemma eigenval_trfnorm (U : 'FN) :
  trfnorm U = \sum_i `|eigenval U i|.
Proof. by apply/eigenval_trfnormP/is_normallf. Qed.

Lemma eigenval_fbfnormP U : U \is normallf ->
  fbfnorm U = sqrtC (\sum_i `|eigenval U i| ^+ 2).
Proof. by move=>/eigenP {1}->; apply sumoutp_fbfnorm. Qed.
Lemma eigenval_fbfnorm (U : 'FN) :
  fbfnorm U = sqrtC (\sum_i `|eigenval U i| ^+ 2).
Proof. by apply/eigenval_fbfnormP/is_normallf. Qed.

Lemma eigenP_unitary U : U \is unitarylf -> U = spectral U.
Proof. by move=>/isolf_normal/eigenP. Qed.
Lemma eigenP_herm U : U \is hermlf -> U = spectral U.
Proof. by move=>/hermlf_normal/eigenP. Qed.
Lemma eigenE_unitary (U : 'FU(H)) : U%:VF = spectral U.
Proof. by rewrite -eigenE. Qed.
Lemma eigenE_herm (U : 'FH(H)) : U%:VF = spectral U.
Proof. by rewrite -eigenE. Qed.

Lemma eigenval_unitary U : U \is unitarylf -> forall i, `|eigenval U i| = 1.
Proof. by rewrite isolf_h2mx adjmx_unitary=>/unitarymx_spectral_diag. Qed.
Lemma eigenval_unitaryf (U : 'FU(H)) i : `|eigenval U i| = 1.
Proof. by apply/eigenval_unitary/is_unitarylf. Qed.

Lemma eigenval_herm U : U \is hermlf -> forall i, eigenval U i \is Num.real.
Proof. by rewrite hermlf_h2mx=>/hermmx_spectral_diag/realmxP/(_ 0). Qed.
Lemma eigenval_hermf (U : 'FH(H)) i : eigenval U i \is Num.real.
Proof. by apply/eigenval_herm/is_hermlf. Qed.

Lemma eigenval_psd U : U \is psdlf -> forall i, 0 <= eigenval U i.
Proof. by move=>+ i; rewrite psdlf_h2mx=>/psdmxP[] _ /nnegmxP/(_ 0 i); rewrite nnegrE. Qed.
Lemma eigenval_psdf (U : 'F+(H)) i : 0 <= eigenval U i.
Proof. by apply/eigenval_psd/is_psdlf. Qed.

Lemma eigenval_obs U : U \is obslf -> forall i, 0 <= eigenval U i <= 1.
Proof. by rewrite obslf_h2mx=>/obsmxP[] _ /uintmxP/(_ 0). Qed.
Lemma eigenval_obsf (U : 'FO(H)) i : 0 <= eigenval U i <= 1.
Proof. by apply/eigenval_obs/is_obslf. Qed.

Lemma eigenval_den U : U \is denlf -> \sum_i eigenval U i <= 1.
Proof. by move=>PU; rewrite -eigen_trlfP ?denlf_trlf// denlf_normal. Qed.
Lemma eigenval_denf (U : 'FD(H)) : \sum_i eigenval U i <= 1.
Proof. by apply/eigenval_den/is_denlf. Qed.

Lemma eigenval_den1 U : U \is den1lf -> \sum_i eigenval U i = 1.
Proof. by move=>PU; rewrite -eigen_trlfP ?den1lf_trlf// den1lf_normal. Qed.
Lemma eigenval_den1f (U : 'FD1(H)) : \sum_i eigenval U i = 1.
Proof. by apply/eigenval_den1/is_den1lf. Qed.

Lemma eigenval_proj U : U \is projlf -> 
  forall i, eigenval U i = 0 \/ eigenval U i = 1.
Proof.
move=>+ i; rewrite projlf_h2mx=>/projmxP[] _ /boolmxP/(_ 0 i);
by move=>/orP[/eqP|/eqP]; [left|right].
Qed.
Lemma eigenval_projf (U : 'FP(H)) i : eigenval U i = 0 \/ eigenval U i = 1.
Proof. by apply/eigenval_proj/is_projlf. Qed.

(* compact eigen decomposition : \Rank U rather than the whole space *)

Definition eigen_index_sig (U : 'End(H)) : finType := 
    {i : 'I_(dim H) | eigenval U i != 0}.

Definition eigen_index (U : 'End(H)) : 'I_(\Rank U) -> 'I_(dim H) :=
  match \Rank U =P #|eigen_index_sig U| with
  | ReflectT equ => fun i => val (enum_val (cast_ord equ i))
  | ReflectF _ => fun i => widen_ord (ranklf_le_dom U) i
  end.

Lemma widen_ord_inj n m le_n_m : injective (@widen_ord n m le_n_m).
Proof. by move=>i j /(f_equal val)/= P; apply/val_inj=>//. Qed.

Lemma eigen_index_inj (U : 'End(H)) : injective (@eigen_index U).
Proof.
by move=>i j; rewrite /eigen_index; case: eqP=>
  [?/val_inj/enum_val_inj/cast_ord_inj|?/widen_ord_inj].
Qed.

Definition eigvec (U : 'End(H)) i := eigenvec U (@eigen_index U i).
Definition eigval (U : 'End(H)) i := eigenval U (@eigen_index U i).

Lemma eigvec_ponb (U : 'End(H)) i j : 
  [< @eigvec U i ; @eigvec U j >] = (i == j)%:R.
Proof. by rewrite/eigvec onb_dot (inj_eq (@eigen_index_inj _)). Qed.

HB.instance Definition _ (U : 'End(H)) :=
  isPONB.Build H 'I_(\Rank U) (@eigvec U) (@eigvec_ponb U).
HB.instance Definition _ (U : 'End(H)) (i : 'I_(\Rank U)) := 
  NormalState.copy (@eigvec U i) ((@eigvec U : 'PONB) i : 'NS).

Local Notation cspectral U := (sumoutp (@eigval U) (@eigvec U) (@eigvec U)).
(* Definition spectral U := (sumoutp (@eigval U) (@eigvec U) (@eigvec U)). *)

Lemma eigen_index_card (U : 'End(H)) : U \is normallf -> 
  \Rank U = #|eigen_index_sig U|.
Proof.
rewrite qualifE; move=>/eigen_dec P.
rewrite /eigen_index_sig card_sig -[RHS]muln1 -sum_nat_const lfrankE.
rewrite P mxrank_mulmxUC ?mxrank_mulUmx ?spectral_unitarymx// rank_diag_mx /eigenval.
rewrite (bigID (fun i=>(spectral_diag (h2mx U) 0 i != 0)))/= [X in (_ + X)%N]big1 ?addn0.
by move=>i/negbNE/eqP->; rewrite eqxx.
by apply eq_bigr=>i; rewrite inE=>->.
Qed.

Lemma eigP (U : 'End(H)) : U \is normallf -> U = cspectral U.
Proof.
move=>P; rewrite {1}(eigenP P) !sumoutpE.
rewrite (bigID (fun i=>(spectral_diag (h2mx U) 0 i != 0))) [in LHS]/= [X in (_ + X)]big1 ?addr0.
by rewrite /eigenval; move=>i/negbNE/eqP->; rewrite scale0r.
rewrite -[LHS]big_sig /eigval /eigvec /eigen_index.
case: eqP=>//[P2|]; last by rewrite -eigen_index_card.
apply: reindex; exists (fun i=> cast_ord (esym P2) (enum_rank i));
by move=>x _; rewrite 1?enum_valK cast_ord_comp cast_ord_id// enum_rankK.
Qed.

Lemma eigE (U : 'FN) : U%:VF = cspectral U.
Proof. by rewrite -eigP// ?is_normallf. Qed.

Lemma eigP_herm U : U \is hermlf -> U = cspectral U.
Proof. by move=>/hermlf_normal/eigP. Qed.
Lemma eigE_herm (U : 'FH(H)) : U%:VF = cspectral U.
Proof. by rewrite -eigE. Qed.

Lemma eigval_neq0P (U : 'End(H)) : 
  U \is normallf -> (forall i, @eigval U i != 0).
Proof.
move=>P i; rewrite /eigval /eigen_index; case: eqP; last by rewrite -eigen_index_card.
move=>P1/=; case: (enum_val (cast_ord P1 i))=>x IH//.
Qed.
Lemma eigval_eq0P (U : 'End(H)) : 
  U \is normallf -> (forall i, @eigval U i == 0 = false).
Proof. by move=>/eigval_neq0P +i; move=>/(_ i)/negPf. Qed.

Lemma eigval_neq0 (U : 'FN(H)) i : @eigval U i != 0.
Proof. by apply/eigval_neq0P/is_normallf. Qed.
Lemma eigval_eq0 (U : 'FN(H)) i : @eigval U i == 0 = false.
Proof. by apply/eigval_eq0P/is_normallf. Qed.

Lemma eig_trlfP U : U \is normallf -> \Tr U = \sum_i (@eigval U i).
Proof.
move=>P; rewrite (eigen_trlfP P).
rewrite (bigID (fun i=>(spectral_diag (h2mx U) 0 i != 0))) [in LHS]/= [X in (_ + X)]big1 ?addr0.
by rewrite /eigenval; move=>i/negbNE/eqP.
rewrite -[LHS]big_sig /eigval /eigvec /eigen_index.
case: eqP=>//[P2|]; last by rewrite -eigen_index_card.
apply: reindex; exists (fun i=> cast_ord (esym P2) (enum_rank i));
by move=>x _; rewrite 1?enum_valK cast_ord_comp cast_ord_id// enum_rankK.
Qed.

Lemma eig_trlf (U : 'FN) : \Tr U = \sum_i (@eigval U i).
Proof. by apply/eig_trlfP/is_normallf. Qed.

(* relation to norm *)
Lemma eigval_opfnormP U : U \is normallf -> 
  opfnorm U = 0 \/ exists i, opfnorm U = `|@eigval U i|.
Proof. by move=>/eigP {1 4}->; apply sumoutp_opfnorm. Qed.
Lemma eigval_opfnorm (U : 'FN) :
  opfnorm U = 0 \/ exists i, opfnorm U = `|@eigval U i|.
Proof. by apply/eigval_opfnormP/is_normallf. Qed.

Lemma eigval_trfnormP U : U \is normallf -> 
  trfnorm U = \sum_i `|@eigval U i|.
Proof. by move=>/eigP {1}->; apply sumoutp_trfnorm. Qed.
Lemma eigval_trfnorm (U : 'FN) :
  trfnorm U = \sum_i `|@eigval U i|.
Proof. by apply/eigval_trfnormP/is_normallf. Qed.

Lemma eigval_fbfnormP U : U \is normallf ->
  fbfnorm U = sqrtC (\sum_i `|@eigval U i| ^+ 2).
Proof. by move=>/eigP {1}->; apply sumoutp_fbfnorm. Qed.
Lemma eigval_fbfnorm (U : 'FN) :
  fbfnorm U = sqrtC (\sum_i `|@eigval U i| ^+ 2).
Proof. by apply/eigval_fbfnormP/is_normallf. Qed.

Lemma eigval_herm U i : U \is hermlf -> @eigval U i \is Num.real.
Proof. by move=>P; apply/eigenval_herm. Qed.
Lemma eigval_hermf (U : 'FH(H)) i : @eigval U i \is Num.real.
Proof. by apply/eigenval_hermf. Qed.

Lemma eigval_psd U i : U \is psdlf -> 0 < @eigval U i.
Proof. by move=>P; rewrite lt_neqAle eq_sym ?eigenval_psd// eigval_neq0P//= psdlf_normal. Qed.
Lemma eigval_psdf (U : 'F+(H)) i : 0 < @eigval U i.
Proof. by apply/eigval_psd/is_psdlf. Qed.

Lemma eigval_obs U i : U \is obslf -> 0 < @eigval U i <= 1.
Proof. by move=>P; rewrite lt_neqAle eq_sym ?eigval_neq0P/= ?eigenval_obs// obslf_normal. Qed.
Lemma eigval_obsf (U : 'FO(H)) i : 0 < @eigval U i <= 1.
Proof. by apply/eigval_obs/is_obslf. Qed.

Lemma eigval_den U : U \is denlf -> \sum_i @eigval U i <= 1.
Proof. by move=>PU; rewrite -eig_trlfP ?denlf_trlf// denlf_normal. Qed.
Lemma eigval_denf (U : 'FD(H)) : \sum_i @eigval U i <= 1.
Proof. by apply/eigval_den/is_denlf. Qed.

Lemma eigval_den1 U : U \is den1lf -> \sum_i @eigval U i = 1.
Proof. by move=>PU; rewrite -eig_trlfP ?den1lf_trlf// den1lf_normal. Qed.
Lemma eigval_den1f (U : 'FD1(H)) : \sum_i @eigval U i = 1.
Proof. by apply/eigval_den1/is_den1lf. Qed.

Lemma eigval_proj U i : U \is projlf -> @eigval U i = 1.
Proof.
move=>PU; move: {+}PU=>/eigenval_proj/(_ (@eigen_index U i))[/eqP|//].
by rewrite -/(eigval _) eigval_eq0P// projlf_normal.
Qed.
Lemma eigval_projf (U : 'FP(H)) i : @eigval U i = 1.
Proof. by apply/eigval_proj/is_projlf. Qed.

Lemma eigP_proj U : U \is projlf -> U = sumoutp (fun=>1) (@eigvec U) (@eigvec U).
Proof.
move=>PU; rewrite {1}(eigP (projlf_normal PU)).
by apply/sumoutp_eq=>i; apply/eigval_proj.
Qed.
Lemma eigE_proj (U : 'FP(H)) : U%:VF = sumoutp (fun=>1) (@eigvec U) (@eigvec U).
Proof. by apply/eigP_proj/is_projlf. Qed.

Lemma eigen_index_P1 (U : 'FP1(H)) : #|'I_(\Rank U) | = #|'I_1|.
Proof. by rewrite proj1f_rank. Qed.
Definition eigvec_proj1 (U : 'FP1(H)) := castfun (eigen_index_P1 U) (@eigvec U) ord0.
Lemma eigE_proj1 (U : 'FP1(H)) : U%:VF = [> eigvec_proj1 U ; eigvec_proj1 U <].
Proof.
rewrite {1}eigE_herm/= -(sumoutp_cast (eigen_index_P1 U)).
rewrite sumoutpE big_ord1 -[RHS]scale1r; f_equal.
by rewrite /castfun eigval_proj ?is_projlf.
Qed.
Lemma eigvec_proj1_ns (U : 'FP1(H)) : [< eigvec_proj1 U ; eigvec_proj1 U >] = 1.
Proof. by rewrite -outp_trlf -eigE_proj1 proj1f_trlf. Qed.
HB.instance Definition _ U := isNormalState.Build H (eigvec_proj1 U)
  (@eigvec_proj1_ns U).

End SpectralDecomposition.

Arguments eigval {H} U i.
Arguments eigvec {H} U i.

Section RankExtra.
Variable (F G H : chsType).

Lemma ranklfM_max (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (\Rank (A \o B) <= dim F)%N.
Proof. by rewrite lfrankE h2mx_comp; exact: mulmx_max_rank. Qed.

Lemma ranklfM_maxl (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (\Rank (A \o B) <= \Rank A)%N.
Proof. by rewrite !lfrankE h2mx_comp; exact: mxrankM_maxl. Qed.

Lemma ranklfM_maxr (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (\Rank (A \o B) <= \Rank B)%N.
Proof. by rewrite !lfrankE h2mx_comp; exact: mxrankM_maxr. Qed.

Lemma ranklfM_min (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (\Rank A + \Rank B - dim F <= \Rank (A \o B))%N.
Proof. by rewrite !lfrankE h2mx_comp; exact: mxrank_mul_min. Qed.

Lemma ranklfM0_max (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  A \o B = 0 -> (\Rank A + \Rank B <= dim F)%N.
Proof. by move=>/(f_equal h2mx); rewrite !lfrankE h2mx_comp linear0; exact: mulmx0_rank_max. Qed.

Lemma ranklfM1_max (B : 'Hom(F,G)) (A : 'Hom(G,H)) (C : 'Hom(H,F)) :
  A \o B \o C = \1 -> (dim H <= \Rank B)%N.
Proof. by move=>/(f_equal h2mx); rewrite lfrankE !h2mx_comp h2mx1; exact: mulmx1_min_rank. Qed.

Lemma ranklf_Frobenius (I : chsType) (A : 'Hom(F,G)) (B : 'Hom(H,F)) (C : 'Hom(I,H)) :
  (\Rank (A \o B) + \Rank (B \o C) <= \Rank B + \Rank (A \o B \o C))%N.
Proof. by rewrite !lfrankE !h2mx_comp; exact: mxrank_Frobenius. Qed.

Lemma ranklfMfreel (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (dim F <= \Rank B)%N -> \Rank (A \o B) = \Rank A.
Proof.
rewrite !lfrankE row_leq_rank h2mx_comp; exact: mxrankMfree.
Qed.

Lemma ranklfMfreer (A : 'Hom(F,G)) (B : 'Hom(H,F)) :
  (dim F <= \Rank A)%N -> \Rank (A \o B) = \Rank B.
Proof.
rewrite !lfrankE -mxrank_tr row_leq_rank h2mx_comp=>P.
by rewrite -mxrank_tr trmx_mul mxrankMfree// mxrank_tr.
Qed.

Lemma ranklf_le_minn (A : 'Hom(F,G)) :
  (\Rank A <= minn (dim G) (dim F))%N.
Proof. by rewrite leq_min ranklf_le_dom ranklf_le_codom. Qed.

Lemma ranklfD (f g : 'Hom(F,G)) :
  (\Rank (f + g)%R <= \Rank f + \Rank g)%N.
Proof. by rewrite !lfrankE linearD/= mxrank_add. Qed.

Lemma ranklfZ a (f : 'Hom(F,G)) :
  (\Rank (a *: f)%R <= \Rank f)%N.
Proof. by rewrite !lfrankE linearZ/= mxrank_scale. Qed.

Lemma ranklfZ_nz a (f : 'Hom(F,G)) :
  a != 0%R -> \Rank (a *: f)%R = \Rank f.
Proof. by rewrite !lfrankE linearZ/=; apply: mxrank_scale_nz. Qed.

Lemma ranklf_sum I (r : seq I) (P : pred I) (f : I -> 'Hom(F,G)) :
  (\Rank (\sum_(i <- r | P i) f i)%R <= \sum_(i <- r | P i) \Rank (f i))%N.
Proof.
elim/big_rec2: _ => [|i y1 y2 _ Py]; first by rewrite ranklf0.
by apply/(leq_trans (ranklfD _ _)); rewrite leq_add2l.
Qed.

Lemma outp_rank (u : F) (v : G) : (\Rank [> u ; v <] <= 1)%N.
Proof.
rewrite lfrank.unlock h2mx_outp.
by apply/(leq_trans (mxrankM_maxl _ _))/rank_leq_col.
Qed.

Lemma outp_rank_nz (u : F) (v : G) : 
u != 0 -> v != 0 -> \Rank [> u ; v <] = 1.
Proof.
move=>Pu Pv; apply/le_anti/andP; split; first by apply/outp_rank.
by rewrite /Order.le/= lt0n ranklf_eq0 outp_eq0 negb_or Pu Pv.
Qed.

End RankExtra.

Section RankSumoutp.

Lemma sumoutp_rank (U V : chsType) (F : finType) 
  (l : F -> C) (f : F -> U) (g : F -> V) :
    (\Rank (sumoutp l f g) <= #|F|)%N.
Proof.
rewrite sumoutpE; apply/(leq_trans (ranklf_sum _ _ _)).
rewrite -[leqRHS]muln1 -sum_nat_const; apply/leq_sum=>i _.
apply/(leq_trans (ranklfZ _ _))/outp_rank.
Qed.

Lemma sumoutp_rank_eq (U V : chsType) (F : finType) 
  (l : F -> C) (f : 'PONB(F;U)) (g : 'PONB(F;V)) :
    (forall i, l i != 0) -> \Rank (sumoutp l f g) = #|F|.
Proof.
pose mU : 'M_(dim U, #|F|):= \matrix_(i,j) h2c (f (enum_val j)) i 0.
pose mV : 'M_(dim V, #|F|):= \matrix_(i,j) h2c (g (enum_val j)) i 0.
pose mD : 'M_(#|F|) := diag_mx (\row_i l (enum_val i)).
move=>Pl; rewrite lfrankE.
have -> : h2mx (sumoutp l f g) = mV *m mD *m mU^*t.
  rewrite sumoutpE linear_sum/= mulmx_diag_colrow big_enum_val/=.
  apply eq_bigr=>i _; rewrite linearZ/= h2mx_outp.
  apply/matrixP=>j k; rewrite mxE 2![in RHS]mxE -adj_col.
  by do ! f_equal; apply/matrixP=>? ?; rewrite !mxE ord1.
rewrite mxrank_mulmxU; last rewrite -[mV]adjmxK mxrank_mulUCmx.
1,2: apply/unitarymxP; rewrite -!adjmxE adjmxK; apply/matrixP=>i j;
  rewrite mulmx_rowcol [RHS]mxE -(inj_eq enum_val_inj).
1: rewrite -(onb_dot f). 2: rewrite -(onb_dot g).
1,2: rewrite dotp_mulmx -adj_col; do ! f_equal;
  by apply/matrixP=>? ?; rewrite !mxE ord1.
rewrite rank_diag_mx -[RHS]muln1 -sum_nat_const/= [RHS]big_enum_val/=.
by apply eq_bigr=>i _; rewrite mxE Pl.
Qed.

End RankSumoutp.

(* compact svd; square svd *)
HB.lock
Definition csvdf_u (U V : chsType) (A : 'Hom(U,V)) (i : 'I_(\Rank A)) :=
  c2h (col (cast_ord (lfrankE A) i) (csvd_v (h2mx A))).
Arguments csvdf_u {U V} A i.

HB.lock
Definition csvdf_v (U V : chsType) (A : 'Hom(U,V)) (i : 'I_(\Rank A)) :=
  c2h (col (cast_ord (lfrankE A) i) (csvd_u (h2mx A))).
Arguments csvdf_v {U V} A i.

HB.lock
Definition csvdf_d (U V : chsType) (A : 'Hom(U,V)) (i : 'I_(\Rank A)) :=
  csvd_d (h2mx A) 0 (cast_ord (lfrankE A) i).
Arguments csvdf_d {U V} A i.

HB.lock
Definition svdf_u (U V : chsType) (A : 'Hom(U,V)) (i : 'I_(dim U)) :=
  c2h (col i (svd_v (h2mx A))).
Arguments svdf_u {U V} A i.

HB.lock
Definition svdf_v (U V : chsType) (A : 'Hom(U,V)) (i : 'I_(dim V)) :=
  c2h (col i (svd_u (h2mx A))).
Arguments svdf_v {U V} A i.

HB.lock
Definition svdf_d (U : chsType) (A : 'End(U)) (i : 'I_(dim U)) :=
  svds_d (h2mx A) 0 i.
Arguments svdf_d {U} A i.

HB.lock
Definition svdf_f (U V : chsType) (A : 'Hom(U,V)) := 
  svd_f (h2mx A).

(* TODO : unfinished *)
Section SingularValueDecomposition1.
Variable (U V : chsType).
Implicit Type (A : 'Hom(U,V)).

Lemma csvdfE A : A = sumoutp (csvdf_d A) (csvdf_u A) (csvdf_v A).
Proof.
apply/h2mx_inj; rewrite sumoutpE (csvdE (h2mx A)) mulmx_diag_colrow linear_sum.
rewrite (big_ord_cast (lfrankE A)); apply eq_bigr=>/= i _.
rewrite linearZ/= h2mx_outp csvdf_d.unlock csvdf_u.unlock csvdf_v.unlock.
by rewrite !c2hK adj_col.
Qed.

Lemma csvdf_u_ponb A : forall i j, [< csvdf_u A i ; csvdf_u A j >] = (i == j)%:R.
Proof.
move=>i j; rewrite dotp_mulmx csvdf_u.unlock !c2hK adj_col -mulmx_rowcol.
by rewrite -{2}[csvd_v _]adjmxK unitarymxK// mxE (inj_eq (@cast_ord_inj _ _ _)).
Qed.
HB.instance Definition _ A := isPONB.Build U _ (csvdf_u A) (@csvdf_u_ponb A).
HB.instance Definition _ A (i : 'I_(\Rank A)) := 
  NormalState.copy (csvdf_u A i) ((csvdf_u A : 'PONB) i : 'NS).

Lemma csvdf_v_ponb A : forall i j, [< csvdf_v A i ; csvdf_v A j >] = (i == j)%:R.
Proof.
move=>i j; rewrite dotp_mulmx csvdf_v.unlock !c2hK adj_col -mulmx_rowcol.
by rewrite -{2}[csvd_u _]adjmxK unitarymxK// mxE (inj_eq (@cast_ord_inj _ _ _)).
Qed.
HB.instance Definition _ A := isPONB.Build V _ (csvdf_v A) (@csvdf_v_ponb A).
HB.instance Definition _ A i := 
  NormalState.copy (csvdf_v A i) ((csvdf_v A : 'PONB) i : 'NS).

Lemma svdf_u_ponb A : forall i j, [< svdf_u A i ; svdf_u A j >] = (i == j)%:R.
Proof.
move=>i j; rewrite dotp_mulmx svdf_u.unlock !c2hK adj_col -mulmx_rowcol.
by rewrite -{2}[svd_v _]adjmxK unitarymxK// mxE.
Qed.
HB.instance Definition _ A := isPONB.Build U _ (svdf_u A) (@svdf_u_ponb A).
HB.instance Definition _ A := isFullDim.Build U _ (svdf_u A) (card_ord _).
HB.instance Definition _ A i := 
  NormalState.copy (svdf_u A i) ((svdf_u A : 'PONB) i : 'NS).

Lemma svdf_v_ponb A : forall i j, [< svdf_v A i ; svdf_v A j >] = (i == j)%:R.
Proof.
move=>i j; rewrite dotp_mulmx svdf_v.unlock !c2hK adj_col -mulmx_rowcol.
by rewrite unitarymxKV// mxE.
Qed.
HB.instance Definition _ A := isPONB.Build V _ (svdf_v A) (@svdf_v_ponb A).
HB.instance Definition _ A := isFullDim.Build V _ (svdf_v A) (card_ord _).
HB.instance Definition _ A i := 
  NormalState.copy (svdf_v A i) ((svdf_v A : 'PONB) i : 'NS).

Lemma csvdf_apply A i : A (csvdf_u A i) = csvdf_d A i *: (csvdf_v A i).
Proof. by rewrite {1}(csvdfE A) sumoutp_apply. Qed.

Lemma csvdf_d_gt0 A i : 0 < csvdf_d A i.
Proof. by rewrite csvdf_d.unlock. Qed.
Lemma csvdf_d_pos A i : csvdf_d A i \is Num.pos.
Proof. apply/csvdf_d_gt0. Qed.
Lemma csvdf_d_ge0 A i : 0 <= csvdf_d A i.
Proof. by apply/ltW/csvdf_d_gt0. Qed.
Lemma csvdf_d_nneg A i : csvdf_d A i \is Num.nneg.
Proof. apply/csvdf_d_ge0. Qed.
Lemma csvdf_d_neq0 A i : csvdf_d A i != 0.
Proof. by move: (csvdf_d_gt0 i); rewrite lt_neqAle eq_sym=>/andP[]. Qed.
Lemma csvdf_d_eq0 A i : csvdf_d A i == 0 = false.
Proof. by move: (csvdf_d_neq0 i)=>/negPf. Qed.

Lemma csvdf_applyV A i : A^A (csvdf_v A i) = csvdf_d A i *: (csvdf_u A i).
Proof.
by rewrite {1}(csvdfE A) sumoutp_adj sumoutp_apply 
  conj_Creal// ger0_real// csvdf_d_ge0.
Qed.

Lemma csvdf_d_decreasing A (i j : 'I_(\Rank A)) :
  (i <= j)%N -> csvdf_d A i >= csvdf_d A j.
Proof.
rewrite csvdf_d.unlock=>Pij; apply/rv_nincrP=>[|//=].
by apply/svd_diag_nincr/csvd_d_svd_diag.
Qed.

Lemma csvdf_dE A i: csvdf_d A i = svdf_f A i.
Proof. by rewrite csvdf_d.unlock svdf_f.unlock csvdr_dE/=. Qed.

(* 
Lemma csvdf_d_unique A (F : finType) (f : F -> C) (u : 'PONB(F; U)) (v : 'PONB(F; V)) :
  (forall i, 0 < f i) -> A = sumoutp f u v -> 
    exists s : {injective }, forall i, `|f i| = csvdf_d A (s i).
Proof. *)

Lemma csvdf_d_unique A f (u : 'PONB('I_(\Rank A); U)) (v : 'PONB('I_(\Rank A); V)) :
  A = sumoutp f u v -> exists s : 'S_(\Rank A), forall i, `|f i| = csvdf_d A (s i).
Proof.
pose mU := \matrix_(i,j) h2c (u j) i 0.
pose mV := \matrix_(i,j) h2c (v j) i 0.
suff mUU : mU^*t \is unitarymx.
suff mUV : mV^*t \is unitarymx.
pose mv := \row_i f i =>PA.
have PmA : h2mx A = mV *m diag_mx mv *m mU^*t.
  move: PA=>/(f_equal h2mx)->.
  rewrite sumoutpE linear_sum/= mulmx_diag_colrow.
  apply eq_bigr=>i _; rewrite linearZ/= h2mx_outp mxE; f_equal.
  by apply/matrixP=>j k; rewrite !mxE !big_ord1 !mxE.
move: (csvd_d_unique_permv (esym (lfrankE A)) mUV mUU PmA).
move=>/permv_sym/permvP[s Ps].
exists s => i; move: Ps=>/matrixP/(_ 0 i).
rewrite !mxE=><-; rewrite csvdf_d.unlock csvdr_d.unlock.
by rewrite !castmxE/=; f_equal; rewrite esymK cast_ord_id.
all: apply/unitarymxP/matrixP=>j k;
  rewrite -adjmxE adjmxK mulmx_rowcol -adj_col !mxE.
1: rewrite -(onb_dot v). 2: rewrite -(onb_dot u).
all: by rewrite dotp_mulmx mxE; apply eq_bigr=>??; rewrite !mxE.
Qed.

Lemma csvdf_d_uniqueV A f (u : 'PONB('I_(\Rank A); U)) (v : 'PONB('I_(\Rank A); V)) :
  A = sumoutp f u v -> exists s : 'S_(\Rank A), forall i, csvdf_d A i = `|f (s i)|.
Proof.
move=>/csvdf_d_unique[s Ps].
by exists (s^-1)%g=>i; rewrite Ps permKV.
Qed.

(* relation to norm *)
Lemma csvdf_d_opfnorm A :
  opfnorm A = 0 \/ exists i, opfnorm A = `|csvdf_d A i|.
Proof. by rewrite {1 4}(csvdfE A); apply sumoutp_opfnorm. Qed.

Lemma csvdf_d_trfnorm A : 
  trfnorm A = \sum_i `|csvdf_d A i|.
Proof. by rewrite {1}(csvdfE A); apply sumoutp_trfnorm. Qed.

Lemma csvdf_d_fbfnormP A : 
  fbfnorm A = sqrtC (\sum_i `|csvdf_d A i| ^+ 2).
Proof. by rewrite {1}(csvdfE A); apply sumoutp_fbfnorm. Qed.

Lemma csvdf_d_bound1 A : A \is bound1lf -> forall i, csvdf_d A i <= 1.
Proof.
move=>/bound1lfP /[swap] i /(_ (csvdf_u A i)).
rewrite !csvdf_apply dotpZl dotpZr mulrA !ns_dot mulr1 -normCKC.
by rewrite expr_le1// ger0_norm// csvdf_d_ge0.
Qed.
Lemma csvdf_d_bound1f (A : 'FB1(U,V)) : forall i, csvdf_d A i <= 1.
Proof. by apply/csvdf_d_bound1/is_bound1lf. Qed.

Lemma csvdf_d_iso A : A \is isolf -> forall i, csvdf_d A i = 1.
Proof.
move=>/isolf_dotP /[swap] i /(_ (csvdf_u A i))/eqP.
rewrite !csvdf_apply dotpZl dotpZr mulrA !ns_dot mulr1 -normCKC.
by rewrite sqrp_eq1// ger0_norm ?csvdf_d_ge0// =>/eqP.
Qed.
Lemma csvdf_d_isof (A : 'FI(U,V)) : forall i, csvdf_d A i = 1.
Proof. by apply/csvdf_d_iso/is_isolf. Qed.

Lemma csvdf_d_isov A : A \is isovlf -> forall i, csvdf_d A i = 1.
Proof.
move=>/isovlf_dotP /[swap] i /(_ (csvdf_v A i))/eqP.
rewrite !csvdf_applyV dotpZl dotpZr mulrA !ns_dot mulr1 -normCKC.
by rewrite sqrp_eq1// ger0_norm ?csvdf_d_ge0// =>/eqP.
Qed.
Lemma csvdf_d_isovf (A : 'FIv(U,V)) : forall i, csvdf_d A i = 1.
Proof. by apply/csvdf_d_isov/is_isovlf. Qed.

Lemma csvdf_d_giso A : A \is gisolf -> forall i, csvdf_d A i = 1.
Proof. by move=>/gisolf_iso/csvdf_d_iso. Qed.
Lemma csvdf_d_gisof (A : 'FGI(U,V)) : forall i, csvdf_d A i = 1.
Proof. by apply/csvdf_d_iso/is_isolf. Qed.

Lemma csvdf_index_FI (B : 'FI(U,V)) : #|'I_(\Rank B) | = #|'I_(dim U)|.
Proof. by rewrite isof_rank. Qed.
Definition csvdf_u_FI (B : 'FI(U,V)) := castfun (csvdf_index_FI B) (csvdf_u B).
HB.instance Definition _ B := PONB.copy (csvdf_u_FI B) 
  (castfun (csvdf_index_FI B) (csvdf_u B)).
HB.instance Definition _ B i := 
  NormalState.copy (csvdf_u_FI B i) ((csvdf_u_FI B : 'PONB) i : 'NS).
HB.instance Definition _ B := isFullDim.Build _ _ (csvdf_u_FI B) (card_ord _).
Definition csvdf_v_FI (B : 'FI(U,V)) := castfun (csvdf_index_FI B) (csvdf_v B).
HB.instance Definition _ B := PONB.copy (csvdf_v_FI B) 
  (castfun (csvdf_index_FI B) (csvdf_v B)).
HB.instance Definition _ B i := 
  NormalState.copy (csvdf_v_FI B i) ((csvdf_v_FI B : 'PONB) i : 'NS).
HB.instance Definition _ (B : 'FGI(U,V)) := isFullDim.Build _ _ 
  (csvdf_v_FI B) (etrans (card_ord _) (gisolf_eq_dim (is_gisolf B))).

Lemma csvdfE_iso (B : 'FI(U,V)) : 
  B = sumoutp (fun=>1) (csvdf_u_FI B) (csvdf_v_FI B) :> 'Hom(U,V).
Proof.
rewrite {1}(csvdfE B); rewrite -(sumoutp_cast (csvdf_index_FI B)).
by apply/sumoutp_eq=>i; rewrite /castfun csvdf_d_isof.
Qed.

Lemma csvdf_index_FIv (B : 'FIv(U,V)) : #|'I_(\Rank B) | = #|'I_(dim V)|.
Proof. by rewrite isovf_rank. Qed.
Definition csvdf_u_FIv (B : 'FIv(U,V)) := castfun (csvdf_index_FIv B) (csvdf_u B).
HB.instance Definition _ B := PONB.copy (csvdf_u_FIv B) 
  (castfun (csvdf_index_FIv B) (csvdf_u B)).
HB.instance Definition _ B i := 
  NormalState.copy (csvdf_u_FIv B i) ((csvdf_u_FIv B : 'PONB) i : 'NS).
HB.instance Definition _ (B : 'FGI(U,V)) := isFullDim.Build _ _ 
  (csvdf_u_FIv B) (etrans (card_ord _) (esym (gisolf_eq_dim (is_gisolf B)))).
Definition csvdf_v_FIv (B : 'FIv(U,V)) := castfun (csvdf_index_FIv B) (csvdf_v B).
HB.instance Definition _ B := PONB.copy (csvdf_v_FIv B) 
  (castfun (csvdf_index_FIv B) (csvdf_v B)).
HB.instance Definition _ B i := 
  NormalState.copy (csvdf_v_FIv B i) ((csvdf_v_FIv B : 'PONB) i : 'NS).
HB.instance Definition _ B := isFullDim.Build _ _ (csvdf_v_FIv B) (card_ord _).

Lemma csvdfE_isov (B : 'FIv(U,V)) : 
  B = sumoutp (fun=>1) (csvdf_u_FIv B) (csvdf_v_FIv B) :> 'Hom(U,V).
Proof.
rewrite {1}(csvdfE B); rewrite -(sumoutp_cast (csvdf_index_FIv B)).
by apply/sumoutp_eq=>i; rewrite /castfun csvdf_d_isovf.
Qed.

End SingularValueDecomposition1.

Section SingularValueDecomposition2.
Variable (U : chsType).
Implicit Type (A : 'End(U)).

Lemma csvdf_d_unitary A : A \is unitarylf -> forall i, csvdf_d A i = 1.
Proof. exact: csvdf_d_iso. Qed.
Lemma csvdf_d_unitaryf (A : 'FU(U)) : forall i, csvdf_d A i = 1.
Proof. by apply/csvdf_d_unitary/is_unitarylf. Qed.

Lemma csvd_uv_psd (T : numClosedFieldType) m (A : 'M[T]_m) r (eqr : \rank A = r) : 
  A \is psdmx -> csvdr_u A eqr = csvdr_v A eqr.
Proof.
move=>/svd_uv_psd P; apply/adjmx_inj; apply/matrixP=>i j.
move: (csvd_d_gt0 _ eqr 0 i); rewrite lt_neqAle eq_sym=>/andP[]/eqP + _.
rewrite csvdr_d.unlock csvdr_v.unlock csvdr_u.unlock !castmxE/=.
rewrite !(mxE, castmxE)/= !cast_ord_id !esymK.
set k := cast_ord _ _; set kl := cast_ord _ _; set kr := cast_ord _ _.
move => Pk; f_equal.
have -> : kl = cast_ord (minn_id _) k by apply/val_inj.
move: (P (cast_ord (minn_id m) k)).
rewrite /svds_d castmxE/= cast_ord_comp !cast_ord_id=>[[//|/matrixP/(_ j 0)]].
by rewrite !mxE=>->; f_equal; apply/val_inj.
Qed.

Lemma csvdf_uv_psd A : A \is psdlf -> csvdf_u A = csvdf_v A.
Proof.
rewrite qualifE=>/csvd_uv_psd P.
by rewrite csvdf_u.unlock csvdf_v.unlock; apply/funext=>i; rewrite P.
Qed.
Lemma csvdf_uv_psdf (A : 'F+(U)) : csvdf_u A = csvdf_v A.
Proof. apply/csvdf_uv_psd/is_psdlf. Qed.

Lemma csvdf_d_normal_perm A : A \is normallf -> 
  exists s : 'S_(\Rank A), forall i, csvdf_d A i = `|eigval A (s i)|.
Proof.
move=>PA; move: (eigP PA)=>/csvdf_d_uniqueV[s Ps].
by exists s=>i; rewrite Ps.
Qed.

Lemma csvdf_d_psd_perm A : A \is psdlf -> 
  exists s : 'S_(\Rank A), forall i, csvdf_d A i = eigval A (s i).
Proof.
move=>PA; move: (eigP (psdlf_normal PA))=>/csvdf_d_uniqueV[s Ps].
by exists s=>i; rewrite Ps ger0_norm//; apply/ltW; rewrite eigval_psd.
Qed.

Lemma csvdf_trlfP A : A \is psdlf -> \Tr A = \sum_i (csvdf_d A i).
Proof.
move=>PA; move: {+}PA=>/csvdf_d_psd_perm[s Ps].
by rewrite eig_trlfP ?psdlf_normal// (reindex_perm s)/=; apply eq_bigr=>i _.
Qed.

Lemma csvdf_trlf (A : 'F+(U)) : \Tr A = \sum_i (csvdf_d A i).
Proof. by apply/csvdf_trlfP/is_psdlf. Qed.

Lemma csvdf_d_obs A : A \is obslf -> forall i, csvdf_d A i <= 1.
Proof.
move=>PA i; move: (csvdf_d_psd_perm (obslf_psd PA))=>[s]->.
by move: PA=>/eigval_obs=>/(_ (s i))/andP[].
Qed.

Lemma csvdf_d_den A : A \is denlf -> \sum_i csvdf_d A i <= 1.
Proof. by move=>PA; rewrite -csvdf_trlfP ?denlf_trlf// ?denlf_psd. Qed.

Lemma csvdf_d_den1 A : A \is den1lf -> \sum_i csvdf_d A i = 1.
Proof. by move=>PA; rewrite -csvdf_trlfP ?den1lf_trlf// ?den1lf_psd. Qed.

Lemma csvdf_d_proj A : A \is projlf -> forall i, csvdf_d A i = 1.
Proof.
move=>PA i; move: (csvdf_d_psd_perm (projlf_psd PA))=>[s]->.
by move: PA=>/eigval_proj.
Qed.

End SingularValueDecomposition2.

Section SingularValueDecomposition3.
Variable (U : chsType).
Implicit Type (A : 'End(U)).

Lemma svdfE A : A = sumoutp (svdf_d A) (svdf_u A) (svdf_v A).
Proof.
apply/h2mx_inj; rewrite sumoutpE linear_sum/= [LHS]svdsE mulmx_diag_colrow.
apply eq_bigr=>i _; rewrite linearZ/= h2mx_outp svdf_d.unlock.
by rewrite svdf_v.unlock svdf_u.unlock !c2hK adj_col.
Qed.

Lemma svdf_d_opfnorm A :
  opfnorm A = 0 \/ exists i, opfnorm A = `|svdf_d A i|.
Proof. by rewrite {1 2}(svdfE A); apply sumoutp_opfnorm. Qed.

Lemma svdf_d_trfnorm A : 
  trfnorm A = \sum_i `|svdf_d A i|.
Proof. by rewrite {1}(svdfE A); apply sumoutp_trfnorm. Qed.

Lemma svdf_d_fbfnormP A : 
  fbfnorm A = sqrtC (\sum_i `|svdf_d A i| ^+ 2).
Proof. by rewrite {1}(svdfE A); apply sumoutp_fbfnorm. Qed.

Lemma svdf_uv_psd A : A \is psdlf -> 
  forall i, svdf_d A i != 0 -> svdf_u A i = svdf_v A i.
Proof.
rewrite qualifE=>/svd_uv_psd P i.
rewrite svdf_d.unlock svdf_u.unlock svdf_v.unlock.
by move: (P i)=>[-> /eqP //|->].
Qed.
Lemma svdf_uv_psdf (A : 'F+(U)) i : svdf_d A i != 0 -> svdf_u A i = svdf_v A i.
Proof. apply/svdf_uv_psd/is_psdlf. Qed.

Lemma svdf_d_unique A f (u v : 'ONB(U)) :
  A = sumoutp f u v -> exists s : 'S_(dim U), forall i, `|f i| = svdf_d A (s i).
Proof.
pose mU := \matrix_(i,j) h2c (u j) i 0.
pose mV := \matrix_(i,j) h2c (v j) i 0.
suff mUU : mU \is unitarymx.
suff mUV : mV \is unitarymx.
pose mv := \row_i f i =>PA.
have PmA : h2mx A = mV *m diag_mx mv *m mU^*t.
  move: PA=>/(f_equal h2mx)->.
  rewrite sumoutpE linear_sum/= mulmx_diag_colrow.
  apply eq_bigr=>i _; rewrite linearZ/= h2mx_outp mxE; f_equal.
  by apply/matrixP=>j k; rewrite !mxE !big_ord1 !mxE.
move: (svds_d_unique_permv mUV mUU PmA).
move=>/permv_sym/permvP[s Ps].
exists s => i; move: Ps=>/matrixP/(_ 0 i).
by rewrite !mxE=><-; rewrite svdf_d.unlock.
all: apply/unitarymxPV/matrixP=>j k;
  rewrite mulmx_rowcol -adj_col !mxE.
1: rewrite -(onb_dot v). 2: rewrite -(onb_dot u).
all: by rewrite dotp_mulmx mxE; apply eq_bigr=>??; rewrite !mxE.
Qed.

Lemma svdf_d_uniqueV A f (u v : 'ONB(U)) :
  A = sumoutp f u v -> exists s : 'S_(dim U), forall i, svdf_d A i = `|f (s i)|.
Proof.
move=>/svdf_d_unique[s Ps].
by exists (s^-1)%g=>i; rewrite Ps permKV.
Qed.

Lemma svdf_d_normal_perm A : A \is normallf -> 
  exists s : 'S_(dim U), forall i, svdf_d A i = `|eigenval A (s i)|.
Proof.
move=>PA; move: (eigenP PA)=>/svdf_d_uniqueV[s Ps].
by exists s=>i; rewrite Ps.
Qed.

Lemma svdf_d_psd_perm A : A \is psdlf -> 
  exists s : 'S_(dim U), forall i, svdf_d A i = eigenval A (s i).
Proof.
move=>PA; move: (eigenP (psdlf_normal PA))=>/svdf_d_uniqueV[s Ps].
by exists s=>i; rewrite Ps ger0_norm//; rewrite eigenval_psd.
Qed.

Lemma svdf_trlfP A : A \is psdlf -> \Tr A = \sum_i (svdf_d A i).
Proof.
move=>PA; move: {+}PA=>/svdf_d_psd_perm[s Ps].
by rewrite eigen_trlfP ?psdlf_normal// (reindex_perm s)/=; apply eq_bigr=>i _.
Qed.

Lemma svdf_trlf (A : 'F+(U)) : \Tr A = \sum_i (svdf_d A i).
Proof. by apply/svdf_trlfP/is_psdlf. Qed.

Lemma svdf_apply A i : A (svdf_u A i) = svdf_d A i *: (svdf_v A i).
Proof. by rewrite {1}(svdfE A) sumoutp_apply. Qed.

Lemma svdf_d_ge0 A i : 0 <= svdf_d A i.
Proof. by rewrite svdf_d.unlock. Qed.
Lemma svdf_d_nneg A i : svdf_d A i \is Num.nneg.
Proof. apply/svdf_d_ge0. Qed.

Lemma svdf_applyV A i : A^A (svdf_v A i) = svdf_d A i *: (svdf_u A i).
Proof.
by rewrite {1}(svdfE A) sumoutp_adj sumoutp_apply 
  conj_Creal// ger0_real// svdf_d_ge0.
Qed.

Lemma svdf_d_decreasing A (i j : 'I_(dim U)) :
  (i <= j)%N -> svdf_d A i >= svdf_d A j.
Proof.
rewrite svdf_d.unlock=>Pij; apply/rv_nincrP=>[|//=].
by apply/svd_diag_nincr/svds_d_svd_diag.
Qed.

Lemma svdf_dE A i: svdf_d A i = svdf_f A i.
Proof. by rewrite svdf_d.unlock svdf_f.unlock svds_dE/=. Qed.

Lemma svdf_d_unitary A : A \is unitarylf -> forall i, svdf_d A i = 1.
Proof.
move=>PA i; move: (isolf_normal PA)=>/svdf_d_normal_perm [s /(_ i)] ->.
by rewrite eigenval_unitary.
Qed.
Lemma svdf_d_unitaryf (A : 'FU(U)) i : svdf_d A i = 1.
Proof. by apply/svdf_d_unitary/is_unitarylf. Qed.

Lemma svdf_d_obs A : A \is obslf -> forall i, svdf_d A i <= 1.
Proof. 
move=>PA i; move: (obslf_normal PA)=>/svdf_d_normal_perm [s /(_ i)] ->.
by move: PA=>/eigenval_obs/(_ (s i))=>/andP[]/ger0_norm->.
Qed.
Lemma svdf_d_obsf (A : 'FO(U)) i : svdf_d A i <= 1.
Proof. by apply/svdf_d_obs/is_obslf. Qed.

Lemma svdf_d_den A : A \is denlf -> \sum_i svdf_d A i <= 1.
Proof. by move=>PA; rewrite -svdf_trlfP ?denlf_trlf// denlf_psd. Qed.
Lemma svdf_d_denf (A : 'FD(U)) : \sum_i svdf_d A i <= 1.
Proof. by apply/svdf_d_den/is_denlf. Qed.

Lemma svdf_d_den1 A : A \is den1lf -> \sum_i svdf_d A i = 1.
Proof. by move=>PU; rewrite -svdf_trlfP ?den1lf_trlf// den1lf_psd. Qed.
Lemma svdf_d_den1f (A : 'FD1(U)) : \sum_i svdf_d A i = 1.
Proof. by apply/svdf_d_den1/is_den1lf. Qed.

Lemma svdf_d_proj A : A \is projlf -> 
  forall i, svdf_d A i = 0 \/ svdf_d A i = 1.
Proof.
move=>PA i; move: (projlf_psd PA)=>/svdf_d_psd_perm [s /(_ i)] ->.
by apply/eigenval_proj.
Qed.
Lemma svdf_d_projf (A : 'FP(U)) i : svdf_d A i = 0 \/ svdf_d A i = 1.
Proof. by apply/svdf_d_proj/is_projlf. Qed.

End SingularValueDecomposition3.

#[global] Hint Extern 0 (is_true (0 < csvdf_d _ _)) 
  => apply: csvdf_d_gt0 : core.
#[global] Hint Extern 0 (is_true (csvdf_d _ _ \is Num.pos))
  => apply: csvdf_d_pos : core.
#[global] Hint Extern 0 (is_true (0 <= csvdf_d _ _)) 
  => apply: csvdf_d_ge0 : core.
#[global] Hint Extern 0 (is_true (csvdf_d _ _ \is Num.nneg))
  => apply: csvdf_d_nneg : core.
#[global] Hint Extern 0 (is_true (csvdf_d _ _ != 0)) 
  => apply: csvdf_d_neq0 : core.
#[global] Hint Extern 0 (is_true (0 <= svdf_d _ _)) 
  => apply: svdf_d_ge0 : core.
#[global] Hint Extern 0 (is_true (svdf_d _ _ \is Num.nneg))
  => apply: svdf_d_nneg : core.
