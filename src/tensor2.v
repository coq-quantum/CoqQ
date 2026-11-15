From HB Require Import structures.
From mathcomp Require Import all_ssreflect fingroup perm all_algebra spectral
  sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.real_closed Require Import mxtens.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.analysis Require Import topology normedtype.
Require Import hermitian mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Import VectorInternalTheory numFieldTopology.Exports numFieldNormedType.Exports.
Import HermitianTopology.

(**md**************************************************************************)
(* # Binary tensor products of Hermitian spaces                               *)
(*                                                                            *)
(* Abstract and canonical binary tensor spaces, with vector and operator      *)
(* tensors, swap maps and partial traces. Abstract constructions allow        *)
(* dimension zero.                                                            *)
(*                                                                            *)
(* ## Tensor-space interfaces                                                 *)
(*                                                                            *)
(*    tHermitianType, U ⊗h V == Hermitian tensor spaces for hermitianType     *)
(*                              factors U, V. The HB class is                 *)
(*                              TensorHermitianSpace.                         *)
(*           tenv u v, u ⊗ v == bilinear vector tensor with product inner     *)
(*                              product.                                      *)
(*                  dim_prod == dim UV = dim U * dim V.                       *)
(*           tchsType, U ⊗ V == positive-dimensional tensor spaces for        *)
(*                              chsType factors, with canonical product       *)
(*                              basis. The HB class is TensorCHS.             *)
(*                   teb_map == bijection from pairs of canonical             *)
(*                              factor-basis indices to tensor-basis indices. *)
(*           'TONB(UV;ou,ov) == bases of UV compatible with the supplied      *)
(*                              factor bases ou, ov. The HB class is          *)
(*                              TensorONB.                                    *)
(*       tonb_map, tonb_perm == index maps for a supplied tensor-product      *)
(*                              basis.                                        *)
(*     tenv_onbasis UV ou ov == product basis indexed by pairs of             *)
(*                              factor-basis indices.                         *)
(*                                                                            *)
(* ## Concrete spaces and swap                                                *)
(*                                                                            *)
(*   default_hermitianType n == a standard n-dimensional Hermitian space.     *)
(*        default_chsType Hn == its canonical Hermitian structure for Hn : 0  *)
(*                              < n.                                          *)
(*    default_tHermitianType == concrete tensor space of hermitianType        *)
(*                              factors.                                      *)
(*  default_tchsType, U ⊗d V == concrete canonical tensor space of chsType    *)
(*                              factors.                                      *)
(*                     swapf == linear map interchanging tensor factors.      *)
(*                    swapmx == matrix interchanging Kronecker-product        *)
(*                              indices.                                      *)
(*                                                                            *)
(* ## Linear maps and partial traces                                          *)
(*                                                                            *)
(*          tenf f g, f \⊗ g == tensor product of linear maps on              *)
(*                              hermitianType spaces.                         *)
(*      ptracef1 f, \Tr_1(f) == trace over the common first factor, leaving a *)
(*                              map on the second factors.                    *)
(*      ptracef2 f, \Tr_2(f) == trace over the common second factor, leaving  *)
(*                              a map on the first factors.                   *)
(*                     thmxU == transition between canonical tensor           *)
(*                              coordinates and Kronecker-product             *)
(*                              coordinates.                                  *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*               tenf_unique == a linear map is the tensor of f and g when it *)
(*                              acts as f and g on every pure tensor.         *)
(*                  tenf_adj == taking adjoints commutes with tensoring       *)
(*                              linear maps.                                  *)
(* ptracef1_unique, ptracef2_unique                                           *)
(*                           == a linear map with the prescribed              *)
(*                              trace-on-tensors law is the partial trace;    *)
(*                              the traced factor is a chsType.               *)
(*                    swapfK == swapping the two factors twice gives the      *)
(*                              identity.                                     *)
(*                                                                            *)
(* TensorHermitianSpace fixes the bilinear tensor map and product inner       *)
(* product. TensorCHS additionally fixes the canonical product basis;         *)
(* supplied ONBs use TensorONB without changing conjugation or transpose.     *)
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

(* TODO : move to mxpred *)
Lemma  delta_mx_tens (R : ringType) m n p q (i j k l : 'I__) : 
  @delta_mx R m n i j *t @delta_mx R p q k l = 
    delta_mx (mxtens_index (i,k)) (mxtens_index (j,l)).
Proof.
apply/matrix_tenP=>a b c d; rewrite tensmxE !mxE.
by rewrite !(inj_eq (@mxtens_index_inj _ _)) -!pair_eqE/= andbACA -natrM mulnb.
Qed.

(* tHermitianType carries tensor products without a chosen canonical basis.
   tchsType adds a compatible canonical product basis and positive dimension.
   Supplied ONBs occur in the TONB interfaces; coordinate operations and
   thmxU use only the canonical bases from hermitian.v. *)
HB.mixin Record isTensorHermitianSpace 
  (U V : hermitianType) T of HermitianSpace T := {
  tenv : U -> V -> T;
  linear_tenv : forall u, linear (tenv u);
  linear_tenvr : forall u, linear (tenv^~ u);
  tenv_dot : forall (u1 u2 : U) (v1 v2 : V), 
            [< tenv u1 v1 ; tenv u2 v2 >] = [< u1 ; u2 >] * [< v1 ; v2 >];
  dim_prod : (dim T = dim U * dim V)%N;
}.

#[short(type="tHermitianType")]
HB.structure Definition TensorHermitianSpace U V :=
  { T of HermitianSpace T & isTensorHermitianSpace U V T }.

Notation "U '⊗h' V" := (tHermitianType U V) 
  (at level 45, left associativity) : type_scope.
Notation "u ⊗ v" := (tenv u v) (at level 45, left associativity) : lfun_scope.

#[non_forgetful_inheritance]
HB.instance Definition _ (U V : hermitianType) (E : U ⊗h V) := 
  Num.NormedZmodule.copy E ((E : hermitianType) : normedZmodType C).

#[non_forgetful_inheritance]
HB.instance Definition _ (U V : hermitianType) (E : U ⊗h V) :=
  CompleteNormedModule.copy E ((E : hermitianType) : completeNormedModType C).

HB.mixin Record TensorCHS_withTONB
  (U V : chsType) T of CanonicalHermitianSpace T & TensorHermitianSpace U V T := {
  teb_map : ('I_(dim U) * 'I_(dim V)) -> 'I_(dim T);
  teb_prod : forall (i : 'I_(dim U)) (j : 'I_(dim V)), 
    tenv (eb i) (eb j) = eb (teb_map (i, j));
}.

#[short(type="tchsType")]
HB.structure Definition TensorCHS (U V : chsType) :=
  { T of CanonicalHermitianSpace T & TensorHermitianSpace U V T & 
    TensorCHS_withTONB U V T }.

Module TensorCHSExports.
#[deprecated(since="mathcomp 2.0.0", note="Use TensorCHS.clone instead.")]
Notation "[ 'tchsType' 'of' T 'for' cT ]" := (TensorCHS.clone _ _ T%type cT)
  (at level 0, format "[ 'tchsType'  'of'  T  'for'  cT ]") : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use TensorCHS.clone instead.")]
Notation "[ 'tchsType' 'of' T ]" := (TensorCHS.clone _ _ T%type _)
  (at level 0, format "[ 'tchsType'  'of'  T ]") : form_scope.
End TensorCHSExports.
HB.export TensorCHSExports.

Notation "U '⊗' V" := (tchsType U V) 
  (at level 45, left associativity) : type_scope.

#[non_forgetful_inheritance]
HB.instance Definition _ (U V : chsType) (E : U ⊗ V) := 
  Num.NormedZmodule.copy E ((E : chsType) : normedZmodType C).

#[non_forgetful_inheritance]
HB.instance Definition _ (U V : chsType) (E : U ⊗ V) := 
  CompleteNormedModule.copy E ((E : chsType) : completeNormedModType C).

HB.factory Record isTensorCHS 
  (U V : chsType) T of CanonicalHermitianSpace T := {
  tenv : U -> V -> T;
  linear_tenv : forall u, linear (tenv u);
  linear_tenvr : forall u, linear (tenv^~ u);
  tenv_dot : forall (u1 u2 : U) (v1 v2 : V), 
            [< tenv u1 v1 ; tenv u2 v2 >] = [< u1 ; u2 >] * [< v1 ; v2 >];
  dim_prod : (dim T = dim U * dim V)%N;
  teb_map : ('I_(dim U) * 'I_(dim V)) -> 'I_(dim T);
  teb_prod : forall (i : 'I_(dim U)) (j : 'I_(dim V)), 
    tenv (eb i) (eb j) = eb (teb_map (i, j));
}.

HB.builders Context U V T of isTensorCHS U V T.
  HB.instance Definition _ := @isTensorHermitianSpace.Build U V T tenv 
    linear_tenv linear_tenvr tenv_dot dim_prod.
  HB.instance Definition _ := @TensorCHS_withTONB.Build U V T
    teb_map teb_prod.
HB.end.

Section TensorCHSType.
Variable (U V : chsType) (UV : U ⊗ V).

Lemma tensor2_dim_proper : (dim UV  > 0)%N.
Proof. by rewrite dim_prod muln_gt0 !dim_proper. Qed.

(* Positive dimension is inherited from the canonical tensor space. *)

End TensorCHSType.

(* Tensor ONB *) 
HB.mixin Record isTensorONB (U V : hermitianType) (UV : U ⊗h V) 
  (ou : 'ONB(U)) (ov : 'ONB(V)) f of @ONB UV 'I_(dim UV) f := {
  tonb_map : ('I_(dim U) * 'I_(dim V)) -> 'I_(dim UV);
  tonb_prod : forall (i : 'I_(dim U)) (j : 'I_(dim V)), 
    (ou i) ⊗ (ov j) = f (tonb_map (i, j));
}.

#[short(type="tonbType")]
HB.structure Definition TensorONB (U V : hermitianType) (UV : U ⊗h V)
  (ou : 'ONB(U)) (ov : 'ONB(V)) :=
  { f of @ONB UV 'I_(dim UV) f & @isTensorONB U V UV ou ov f}.

Notation "''TONB' ( UV ; ou , ov )" := (@tonbType _ _ UV ou ov) : type_scope.
Notation "''TONB'" := ('TONB(_;_,_)) (only parsing) : type_scope.

Module TensorONBExports.
#[deprecated(since="mathcomp 2.0.0", note="Use TensorONB.clone instead.")]
Notation "[ 'TONB' 'of' f 'as' g ]" := (@TensorONB.clone _ _ _ _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use TensorONB.clone instead.")]
Notation "[ 'TONB' 'of' f ]" := (@TensorONB.clone _ _ _ _ _ f _) : form_scope.
End TensorONBExports.
HB.export TensorONBExports.

Arguments tonb_map {U V UV ou ov}.
HB.instance Definition _ U V (UV : U ⊗ V) := 
  isTensorONB.Build U V UV eb eb eb (@teb_prod U V UV).

HB.instance Definition _ U V (UV : U ⊗h V) u := 
  GRing.isLinear.Build C V UV *:%R (@tenv U V UV u) (linear_tenv u).

HB.instance Definition _ U V (UV : U ⊗h V) := bilinear_isBilinear.Build C U V UV
  *:%R *:%R (@tenv U V UV) (linear_tenvr, linear_tenv).

Section TensorHermitian.
Variable (U V : hermitianType) (UV : U ⊗h V).

Definition tenv_fun (F G : finType) (f : F -> U) (g : G -> V) :=
  (fun i => (f i.1) ⊗ (g i.2) : UV).

Lemma tenv_ponb (F G : finType) (f : 'PONB(F;U)) (g : 'PONB(G;V)) i j :
  [< tenv_fun f g i; tenv_fun f g j >] = (i == j)%:R.
Proof.
case: i; case: j=>i i' j j'.
rewrite /tenv_fun/= tenv_dot !onb_dot -pair_eqE/=.
by do 2 case: eqP=>_; rewrite ?mulr1 ?mulr0.
Qed.

HB.instance Definition _ (F G : finType) (f : 'PONB(F;U)) (g : 'PONB(G;V)) := 
  isPONB.Build UV (F * G)%type (tenv_fun f g) (@tenv_ponb F G f g).

Lemma tenv_card (F G : finType) (f : 'ONB(F;U)) (g : 'ONB(G;V)) :
  #|{: F * G}| = dim UV.
Proof. by rewrite card_prod (@onb_card _ _ f) (@onb_card _ _ g) dim_prod. Qed.

HB.instance Definition _ (F G : finType) (f : 'ONB(F;U)) (g : 'ONB(G;V)) :=
  isFullDim.Build UV (F * G)%type (tenv_fun f g) (tenv_card f g).

Definition tenv_onbasis (F G : finType) (f : 'ONB(F;U)) (g : 'ONB(G;V))
  : onbType _ _ := (tenv_fun f g).

Lemma tenv_norm u v : `|u ⊗ v : UV| = `|u| * `|v|.
Proof. by rewrite !hnormE tenv_dot sqrtCM ?nnegrE// dotp_norm exprn_ge0. Qed.

Lemma intro_dot2l (u v : UV) :
  (forall w1 w2, [< w1 ⊗ w2 ; u >] = [< w1 ⊗ w2 ; v >]) <-> u = v.
Proof.
split=>[H|->//].
apply/(intro_onbl (tenv_onbasis hermeb hermeb))=>/=[[i j]].
by rewrite /tenv_fun/= H.
Qed.

Lemma intro_dot2r (u v : UV) :
  (forall w1 w2, [< u ; w1 ⊗ w2 >] = [< v ; w1 ⊗ w2 >]) <-> u = v.
Proof.
split=>[|->//]; rewrite -intro_dot2l=> P w1 w2.
by apply (can_inj conjCK); rewrite !conj_dotp.
Qed.

Lemma intro_dot2 (G : hermitianType) (g h : 'Hom(UV,G)) :
  (forall w1 w2, g (w1 ⊗ w2) = h (w1 ⊗ w2)) <-> g = h.
Proof.
split=>[H|->//].
apply/(intro_onb (tenv_onbasis hermeb hermeb))=>/=[[i j]].
by rewrite /tenv_fun/= H.
Qed.

Lemma tenv_ps (u : 'PS(U)) (v : 'PS(V)) : 
  [< (u : U) ⊗ (v : V) : UV ; (u : U) ⊗ (v : V) >] <= 1%:R.
Proof. by rewrite tenv_dot -[1]mul1r ler_pM// ?ps_dot// ge0_dotp. Qed.
HB.instance Definition _ (u : 'PS(U)) (v : 'PS(V)) :=
  isPartialState.Build UV ((u : U) ⊗ (v : V) : UV) (tenv_ps u v).

Lemma tenv_ns (u : 'NS(U)) (v : 'NS(V)) : 
  [< (u : U) ⊗ (v : V) : UV ; (u : U) ⊗ (v : V) >] = 1%:R.
Proof. by rewrite tenv_dot !ns_dot mulr1. Qed.
HB.instance Definition _ (u : 'NS(U)) (v : 'NS(V)) :=
  Partial_isNormalState.Build UV ((u : U) ⊗ (v : V) : UV) (tenv_ns u v).

Lemma tenv_eq0 u v : (u ⊗ v : UV) == 0 = (u == 0) || (v == 0).
Proof. by rewrite -!dotp_eq0 tenv_dot mulf_eq0. Qed.

End TensorHermitian.

Section TONB_perm.
Variable (U V : hermitianType) (UV : U ⊗h V).
Variable (ou : 'ONB(U)) (ov : 'ONB(V)) (ouv : 'TONB(UV; ou, ov)).

Definition tonb_permV_fun (i : 'I_(dim U * dim V)) :=
  cast_ord (@dim_prod U V UV) (tonb_map ouv (mxtens_unindex i)).

Lemma tonb_permV_inj : injective tonb_permV_fun.
Proof.
move=>i j; case: (mxtens_indexP i)=>i1 i2; case: (mxtens_indexP j)=>j1 j2.
move=>/cast_ord_inj; rewrite !mxtens_indexK=>/eqP P; f_equal; apply/eqP.
have: [< ouv (tonb_map ouv (i1, i2)) : UV ; ouv (tonb_map ouv (j1, j2)) >] = 1.
  by rewrite onb_dot P.
rewrite -!tonb_prod tenv_dot !onb_dot -natrM mulnb -pair_eqE/=.
case: eqP=>//=[]; first case: eqP=>// _.
all: by move=>_ /esym/eqP; rewrite oner_eq0.
Qed.

Definition tonb_permV : 'S_(dim U * dim V) := perm tonb_permV_inj.
End TONB_perm.

HB.lock
Definition tonb_perm U V (UV : U ⊗h V) ou ov (ouv : 'TONB(UV; ou, ov))
  := ((tonb_permV ouv)^-1)%g.

HB.lock
Definition tonb_mapV U V (UV : U ⊗h V) ou ov (ouv : 'TONB(UV; ou, ov)) i := 
    mxtens_unindex (tonb_perm ouv (cast_ord (@dim_prod U V UV) i)).

Arguments tonb_perm {U V UV ou ov ouv}.
Arguments tonb_permV {U V UV ou ov ouv}.
Arguments tonb_map {U V UV ou ov s}.
Arguments tonb_mapV {U V UV ou ov ouv}.

Notation tonb_permV' ouv := (@tonb_permV _ _ _ _ _ ouv) (only parsing).
Notation tonb_perm' ouv := (@tonb_perm _ _ _ _ _ ouv) (only parsing).
Notation tonb_map' ouv := (@tonb_map _ _ _ _ _ ouv) (only parsing).
Notation tonb_mapV' ouv := (@tonb_mapV _ _ _ _ _ ouv) (only parsing).

Section TONB.
Variable (U V : hermitianType) (UV : U ⊗h V).
Variable (ou : 'ONB(U)) (ov : 'ONB(V)) (ouv : 'TONB(UV; ou, ov)).

Lemma tonb_permE i : tonb_perm' ouv i = 
  mxtens_index (tonb_mapV' ouv (cast_ord (esym (@dim_prod U V UV)) i)).
Proof.
by rewrite tonb_mapV.unlock cast_ord_comp etrans_esymV cast_ord_id mxtens_unindexK.
Qed.

Lemma tonb_permVE i : tonb_permV' ouv i = 
  cast_ord (@dim_prod U V UV) (tonb_map' ouv (mxtens_unindex i)).
Proof. by rewrite permE. Qed.

Lemma tonb_permK : cancel (tonb_perm' ouv) (tonb_permV' ouv).
Proof. by move=>i; rewrite tonb_perm.unlock permKV. Qed.

Lemma tonb_permVK : cancel (tonb_permV' ouv) (tonb_perm' ouv).
Proof. by move=>i; rewrite tonb_perm.unlock permK. Qed.

Lemma tonb_mapK : cancel (tonb_map' ouv) (tonb_mapV' ouv).
Proof.
move=>i; rewrite tonb_mapV.unlock -[ i]mxtens_indexK; f_equal.
by rewrite -[RHS]tonb_permVK tonb_permVE.
Qed.

Lemma tonb_mapVK : cancel (tonb_mapV' ouv) (tonb_map' ouv).
Proof.
move=>i; rewrite tonb_mapV.unlock; apply/(@cast_ord_inj _ _ dim_prod).
by rewrite -[RHS]tonb_permK tonb_permVE.
Qed.

Lemma tonb_map_inj : injective (tonb_map' ouv).
Proof. apply/(can_inj tonb_mapK). Qed.

Lemma tonb_mapV_inj : injective (tonb_mapV' ouv).
Proof. apply/(can_inj tonb_mapVK). Qed.

Lemma tonb_prodV i : ouv i = (ou (tonb_mapV' ouv i).1) ⊗ (ov (tonb_mapV' ouv i).2).
Proof. by rewrite (tonb_prod (s := ouv)) -surjective_pairing tonb_mapVK. Qed.

End TONB.

Arguments tonb_prod {U V UV} [ou ov] s.
Arguments tonb_map_inj {U V UV ou ov} ouv.
Arguments tonb_mapV_inj {U V UV ou ov} ouv.

Notation teb_perm UV := (@tonb_perm _ _ UV eb eb eb).
Notation teb_permV UV := (@tonb_permV _ _ UV eb eb eb).
Notation teb_mapV UV := (@tonb_mapV _ _ UV eb eb eb).

Section TONB_eb.
Variable (U V : chsType) (UV : U ⊗ V).

Definition teb_permE := (@tonb_permE U V UV eb eb eb).

Lemma teb_permVE i : teb_permV UV i = 
  cast_ord (@dim_prod U V UV) (teb_map (mxtens_unindex i)).
Proof. exact: tonb_permVE. Qed.

Lemma teb_mapK : cancel teb_map (teb_mapV UV).  Proof. exact: tonb_mapK. Qed.
Lemma teb_mapVK : cancel (teb_mapV UV) teb_map. Proof. exact: tonb_mapVK. Qed.
Lemma teb_map_inj : injective (teb_map (s := UV)). Proof. exact: tonb_map_inj. Qed.

Definition teb_permK := (@tonb_permK U V UV eb eb eb).
Definition teb_permVK := (@tonb_permVK U V UV eb eb eb).
Definition teb_mapV_inj := (@tonb_mapV_inj U V UV eb eb eb).
Definition teb_prodV := (@tonb_prodV U V UV eb eb eb).

End TONB_eb.

Arguments teb_prod {U V s}.
Arguments teb_map_inj {U V UV}.
Arguments teb_mapV_inj {U V UV}.

Lemma adjmx_unitary_cond [C : numClosedFieldType] m n (U : 'M[C]_(m,n)) :
  m = n -> (U^*t \is unitarymx) = (U \is unitarymx).
Proof. by move=>Pmn; case: n / Pmn U => U; rewrite adjmx_unitary. Qed.

Section swapmx.

Definition swapmx {R : ringType} {m n} : 'M[R]_(m * n, n * m) :=
  \matrix_(i,j) (((mxtens_unindex i).2 == (mxtens_unindex j).1) && 
                 ((mxtens_unindex i).1 == (mxtens_unindex j).2))%:R.

Lemma swapmx_permE (R : ringType) m n :
  @swapmx R m n = castmx (mulnC _ _, erefl) (perm_mx (perm_swap^-1)%g).
Proof.
apply/matrixP=>i j; case: (mxtens_indexP i)=>[i1 i2]; 
case: (mxtens_indexP j)=>[j1 j2].
rewrite mxE !mxtens_indexK/= castmxE/= cast_ord_id !mxE.
rewrite (can2_eq (@permK _ _) (@permKV _ _)) invgK permE /perm_swap_fun.
rewrite mxtens_indexK/= (eq_irrelevance (esym _) (mulnC _ _)).
rewrite (inj_eq (@cast_ord_inj _ _ _)) (inj_eq (@mxtens_index_inj _ _)).
by rewrite -pair_eqE/= andbC.
Qed.

Lemma swapmx_unitary (R : numClosedFieldType) m n : 
  @swapmx R m n \is unitarymx.
Proof. by rewrite swapmx_permE castmx_funE perm_mx_unitary. Qed.

Lemma swapmx_adj (R : numClosedFieldType) m n : 
  (@swapmx R m n)^*t = swapmx.
Proof. by apply/matrixP=>i j; rewrite !mxE conj_Creal// eq_sym andbC eq_sym. Qed.

Lemma mxswapE (R : ringType) m n p q A :
  @mxswap R m n p q A = swapmx *m A *m swapmx.
Proof.
apply/matrixP=>i j.
case: (mxtens_indexP i)=>[i1 i2]; case: (mxtens_indexP j)=>[j1 j2].
rewrite !mxE (bigD1 (mxtens_index (j2,j1)))// !mxtens_indexK/=.
rewrite mxE (bigD1 (mxtens_index (i2,i1)))//= !big1=>[k/negPf|k/negPf|].
1,2: case: (mxtens_indexP k)=>[k1 k2]; rewrite !mxE !mxtens_indexK /= 
  (inj_eq (@mxtens_index_inj _ _)) -pair_eqE/=.
by rewrite eq_sym andbC eq_sym andbC=>->; rewrite mul0r.
by rewrite andbC=>->; rewrite mulr0.
by rewrite !mxE !mxtens_indexK/= !eqxx mulr1 mul1r !addr0.
Qed.

Lemma swapmxE (R : comRingType) m n (u : 'cV[R]_m) (v : 'cV_n) :
  swapmx *m (u *t v) = v *t u.
Proof.
apply/matrix_tenP=>i j ? ?; rewrite tensmxE_mid tensmxE.
rewrite pair_big/= (bigD1 (j,i))//= big1=>[k /negPf|].
  by rewrite eq_sym mxE !mxtens_indexK/= -pair_eqE/==>->; rewrite mul0r.
by rewrite mxE !mxtens_indexK/= !eqxx mul1r tensmxE addr0 mulrC !ord1.  
Qed.

End swapmx.

Section TensorVectorLinear.
Variable (U V : hermitianType) (UV : U ⊗h V).

Lemma tenv0 u : u ⊗ 0 = 0 :> UV.
Proof. exact: linear0r. Qed.
Lemma ten0v v : 0 ⊗ v = 0 :> UV.
Proof. exact: linear0l. Qed.
Lemma tenv00 : 0 ⊗ 0 = 0 :> UV.
Proof. exact: linear0l. Qed.
Lemma tenvNl v u : (-u) ⊗ v = - (u ⊗ v) :> UV.
Proof. exact: linearNl. Qed.
Lemma tenvBl w u v : (u-v) ⊗ w = u ⊗ w - v ⊗ w :> UV.
Proof. exact: linearBl. Qed.
Lemma tenvDl w u v : (u+v) ⊗ w = u ⊗ w + v ⊗ w :> UV.
Proof. exact: linearDl. Qed.
Lemma tenvZl v (c: C) u : (c*:u) ⊗ v = c *: (u ⊗ v) :> UV.
Proof. exact: linearZl_LR. Qed.
Lemma tenvPl w (c: C) u v : 
  (c*:u+v) ⊗ w = c *: (u ⊗ w) + v ⊗ w :> UV.
Proof. exact: linearPl. Qed.
Lemma tenvMnl v u n : (u *+ n) ⊗ v = (u ⊗ v) *+ n :> UV.
Proof. exact: linearMnl. Qed.
Lemma tenvMNnl v u n : (u *- n) ⊗ v = (u ⊗ v) *- n :> UV.
Proof. exact: linearMNnl. Qed.
Lemma tenv_suml L r (P : pred L) (F: L -> U) u : 
  (\sum_(i <- r | P i) F i) ⊗ u = \sum_(i <- r | P i) ((F i) ⊗ u) :> UV.
Proof. exact: linear_suml. Qed.
Lemma tenvNr u v : u ⊗ (-v) = - (u ⊗ v) :> UV.
Proof. exact: linearNr. Qed.
Lemma tenvBr w u v : w ⊗ (u-v) = w ⊗ u - w ⊗ v :> UV.
Proof. exact: linearBr. Qed.
Lemma tenvDr w u v : w ⊗ (u+v) = w ⊗ u + w ⊗ v :> UV.
Proof. exact: linearDr. Qed.
Lemma tenvZr v (c: C) u : v ⊗ (c*:u) = c *: (v ⊗ u) :> UV.
Proof. exact: linearZ_LR. Qed.
Lemma tenvPr w (c: C) u v : 
  w ⊗ (c *: u + v) = c *: (w ⊗ u) + (w ⊗ v) :> UV.
Proof. exact: linearPr. Qed.
Lemma tenvMnr v u n : v ⊗ (u *+ n) = (v ⊗ u) *+ n :> UV.
Proof. exact: linearMnr. Qed.
Lemma tenvMNnr v u n : v ⊗ (u *- n) = (v ⊗ u) *- n :> UV.
Proof. exact: linearMNnr. Qed.
Lemma tenv_sumr L r (P : pred L) u (F: L -> V)  : 
  u ⊗ (\sum_(i <- r | P i) F i) = \sum_(i <- r | P i) (u ⊗ (F i)) :> UV.
Proof. exact: linear_sumr. Qed.

Lemma tenvZS (a : C) u1  u2  :
  (a *: u1) ⊗ u2 = u1 ⊗ (a *: u2) :> UV.
Proof. by rewrite linearZl_LR linearZr. Qed.

End TensorVectorLinear.

Section TensorContinuous.
Local Open Scope classical_set_scope.
Implicit Type (U V : hermitianType).

Lemma tenv_continuous {U V} {UV : U ⊗h V} :
  continuous (fun z : U * V => z.1 ⊗ z.2 : UV).
Proof.
by apply/bilinear_continuousP; intros; rewrite ?(linearBl, linearBr)// tenv_norm.
Qed.

Section tenv_cvg.
Variable (U V : hermitianType) (UV : U ⊗h V).
Variable (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Implicit Type (f: T -> U) (g : U) (x : T -> V) (y : V).

Lemma tenv_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i ⊗ x i : UV) @ F --> (g ⊗ y : UV).
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@tenv_continuous _ _ _ (g,y)).
Qed.

Lemma tenv_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i ⊗ y : UV) @ F --> (g ⊗ y : UV).
Proof. by move=>P; apply: tenv_cvg=>//; apply: cvg_cst. Qed.

Lemma tenv_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g ⊗ (x i) : UV) @ F --> (g ⊗ y : UV).
Proof. by move=>P; apply: tenv_cvg=>//; apply: cvg_cst. Qed.

Lemma tenv_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i ⊗ x i : UV) @ F).
Proof.
by move=>??; apply/cvg_ex; exists (lim (f @ F) ⊗ (lim (x @ F)));
apply: tenv_cvg.
Qed.  

Lemma tenv_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i ⊗ y : UV) @ F).
Proof. by move=>P; apply: tenv_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma tenv_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g ⊗ (x i) : UV) @ F).
Proof. by move=>P; apply: tenv_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma tenv_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i ⊗ x i : UV) @ F) = lim (f @ F) ⊗ (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: tenv_cvg. Qed.

Lemma tenv_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i ⊗ y : UV) @ F) = lim (f @ F) ⊗ y.
Proof. by move=>?; apply: cvg_lim=>//; apply: tenv_cvgl. Qed.

Lemma tenv_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g ⊗ (x i) : UV) @ F) = g ⊗ (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: tenv_cvgr. Qed.

End tenv_cvg.

End TensorContinuous.

(* Coefficients in a supplied tensor ONB are a permutation matrix. *)
Lemma tonb_coeff_perm (U V : hermitianType) (UV : U ⊗h V)
  (ou : 'ONB(U)) (ov : 'ONB(V)) (ouv : 'TONB(UV; ou, ov)) :
  (\matrix_(i,j) [< ouv i ;
      ou (mxtens_unindex j).1 ⊗ ov (mxtens_unindex j).2 >]
      : 'M[C]_(dim UV, dim U * dim V)) =
  castmx (esym (@dim_prod U V UV), erefl) (perm_mx (tonb_perm' ouv)).
Proof.
apply/matrixP=>i j; case: (mxtens_indexP j)=>[j1 j2].
rewrite mxE mxtens_indexK/= (tonb_prod ouv) onb_dot castmxE/= cast_ord_id esymK mxE.
rewrite mxE [in RHS]eq_sym -(can2_eq (@tonb_permVK U V UV ou ov ouv)
  (@tonb_permK U V UV ou ov ouv)) tonb_permVE.
by rewrite (inj_eq (@cast_ord_inj _ _ _)) mxtens_indexK eq_sym.
Qed.

Section DefaultHermitian.
Variable (n : nat).

Let T := {ffun 'I_n -> C^o}.
#[local] Definition tdotp (v1 v2 : T) := \sum_i (v1 i)^* * v2 i.

#[local] Lemma ge0_tdotp : forall v, 0 <= tdotp v v.
Proof. by move=>v; rewrite /tdotp sumr_ge0//==>? _; rewrite -normCKC exprn_ge0. Qed.

#[local] Lemma tdotp_eq0 : forall v, (tdotp v v == 0) = (v == 0).
Proof.
move=>v; apply/eqb_iff; split=>[/eqP/psumr_eq0P H|/eqP->].
apply/eqP/ffunP=>i; apply/eqP; rewrite ffunE -normr_eq0 -sqrf_eq0 normCKC H//;
by move =>j _; rewrite -normCKC exprn_ge0.
by rewrite /tdotp big1// =>i _; rewrite ffunE mulr0.
Qed.

#[local] Lemma conj_tdotp : forall u v, (tdotp u v)^* = tdotp v u.
Proof.
move=>u v; rewrite /tdotp rmorph_sum; apply eq_bigr=>i _.
by rewrite rmorphM /= conjCK mulrC.
Qed.

#[local] Lemma linear_tdotp : forall u, linear_for *%R (tdotp u).
Proof.
move=>u a x y; rewrite /tdotp mulr_sumr -big_split; apply eq_bigr=> i _.
by rewrite !ffunE /GRing.scale/= mulrDr mulrCA.
Qed.

#[local] Lemma dim_ffun : dim T = n.
Proof. by rewrite /dim/= /dim/= card_ord muln1. Qed.

Let teb (i : 'I_(dim T)) : T := 
    [ffun j => (j == cast_ord dim_ffun i)%:R].

#[local] Lemma teb_dot : forall i j, tdotp (teb i) (teb j) = (i == j)%:R.
Proof.
move=>i j; rewrite /tdotp (bigD1 (cast_ord dim_ffun i))//= 
  big1=>[k/negPf nk|]; first by rewrite !ffunE nk conjC0 mul0r.
by rewrite !ffunE eqxx conjC1 mul1r addr0.
Qed.

HB.instance Definition _ := Vector.copy T {ffun 'I_n -> C^o}.
Definition default_hermitianMixin := @Vector_isHermitianSpace.Build T tdotp
  ge0_tdotp tdotp_eq0 conj_tdotp linear_tdotp.
Definition default_hermitianType : hermitianType := 
  (HB.pack T default_hermitianMixin).

Lemma dim_default : dim default_hermitianType = n.
Proof. by rewrite /dim/= /dim/= card_ord muln1. Qed.

Hypothesis (Hn : (n > 0)%N).

#[local] Lemma tdim_proper : (dim default_hermitianType > 0)%N.
Proof. by rewrite dim_default. Qed.

Definition default_chsMixin := @HermitianSpace_isCanonical.Build
  default_hermitianType teb teb_dot tdim_proper.
Definition default_chsType : chsType := HB.pack default_hermitianType default_chsMixin.

Lemma dim_default_chs : dim default_chsType = n.
Proof. exact: dim_default. Qed.

End DefaultHermitian.

Section DefaultTensorHermitian.
Variable (U V : hermitianType).
Notation UV := (default_hermitianType (dim U * dim V)%N).

#[local] Definition ttenv (u : U) (v : V) : UV :=
  [ffun k => [< hermitian_eb (mxtens_unindex k).1 ; u >] *
             [< hermitian_eb (mxtens_unindex k).2 ; v >]].

#[local] Lemma linear_ttenv : forall u, linear (ttenv u).
Proof.
move=>u a v w; apply/ffunP=>k.
by rewrite /ttenv !ffunE dotpPr mulrDr mulrCA.
Qed.

#[local] Lemma linear_ttenvr : forall v, linear (ttenv^~ v).
Proof.
move=>v a u w; apply/ffunP=>k.
by rewrite /ttenv !ffunE dotpPr mulrDl /GRing.scale/= mulrA.
Qed.

#[local] Lemma hermitian_eb_dotE (E : hermitianType) (u v : E) :
  \sum_i ([< hermitian_eb i ; u >])^* * [< hermitian_eb i ; v >] = [< u ; v >].
Proof.
rewrite {2}[u](onb_vec hermeb) dotp_suml; apply eq_bigr=>i _.
by rewrite dotpZl.
Qed.

#[local] Lemma ttenv_dot : forall (u1 u2 : U) (v1 v2 : V),
  [< ttenv u1 v1 ; ttenv u2 v2 >] = [< u1 ; u2 >] * [< v1 ; v2 >].
Proof.
move=>u1 u2 v1 v2; rewrite /dotp/= /tdotp.
under eq_bigr do rewrite /ttenv !ffunE rmorphM mulrACA.
rewrite reindex_mxtens_index.
under eq_bigr do rewrite mxtens_indexK.
rewrite pair_bigV/=.
under eq_bigr do rewrite -mulr_sumr.
by rewrite -mulr_suml !hermitian_eb_dotE.
Qed.

Definition default_tHermitianMixin := @isTensorHermitianSpace.Build
  U V UV ttenv linear_ttenv linear_ttenvr ttenv_dot (dim_default _).
Definition default_tHermitianType : tHermitianType U V :=
  HB.pack UV default_tHermitianMixin.

End DefaultTensorHermitian.

Arguments default_tHermitianType {U V}.

Section DefaultTensorCHS.
Variable (U V : chsType).
Notation UV := (@default_tHermitianType U V).

#[local] Definition tensor_default_eb (k : 'I_(dim UV)) : UV :=
  (eb (mxtens_unindex (cast_ord (@dim_prod U V UV) k)).1) ⊗
  (eb (mxtens_unindex (cast_ord (@dim_prod U V UV) k)).2).

#[local] Lemma tensor_default_eb_dot i j :
  [< tensor_default_eb i ; tensor_default_eb j >] = (i == j)%:R.
Proof.
rewrite /tensor_default_eb tenv_dot !eb_dot -natrM mulnb.
change (((mxtens_unindex (cast_ord (@dim_prod U V UV) i) ==
  mxtens_unindex (cast_ord (@dim_prod U V UV) j))%:R : C) = (i == j)%:R).
by rewrite (inj_eq (can_inj (@mxtens_unindexK _ _)))
  (inj_eq (@cast_ord_inj _ _ _)).
Qed.

Lemma tensor_default_dim_pos : (0 < dim U * dim V)%N.
Proof. by rewrite muln_gt0 !dim_proper. Qed.

#[local] Lemma tensor_default_dim_proper : (0 < dim UV)%N.
Proof. by rewrite dim_prod tensor_default_dim_pos. Qed.

Definition default_tensor_chsMixin := @HermitianSpace_isCanonical.Build
  UV tensor_default_eb tensor_default_eb_dot tensor_default_dim_proper.
Let UVc : chsType := HB.pack UV default_tensor_chsMixin.

Let tteb_map (i : 'I_(dim U) * 'I_(dim V)) : 'I_(dim UVc) :=
  cast_ord (esym (@dim_prod U V UV)) (mxtens_index i).

#[local] Lemma tteb_prod : forall (i : 'I_(dim U)) (j : 'I_(dim V)),
  @tenv U V UV (eb i) (eb j) = @eb UVc (tteb_map (i, j)).
Proof.
move=>i j; rewrite /tteb_map /eb/= /tensor_default_eb.
by rewrite cast_ord_comp etrans_esymV cast_ord_id mxtens_indexK.
Qed.

Definition default_tchsMixin := @isTensorCHS.Build
  U V UVc (@tenv U V UV) (@linear_tenv U V UV) (@linear_tenvr U V UV)
  (@tenv_dot U V UV) (@dim_prod U V UV) tteb_map tteb_prod.
Definition default_tchsType : tchsType U V := HB.pack UVc default_tchsMixin.

Lemma default_tchs_tenv (u : U) (v : V) :
  (u ⊗ v : default_tchsType) = (u ⊗ v : UV).
Proof. by []. Qed.

End DefaultTensorCHS.

Arguments default_tchsType {U V}.
Notation "U '⊗d' V" := (@default_tchsType U V)
  (at level 45, left associativity).


HB.lock
Definition swapf {U V} {UV : U ⊗h V} {VU : V ⊗h U} : 'Hom(UV,VU) :=
  \sum_i\sum_j [> hermeb j ⊗ hermeb i ; hermeb i ⊗ hermeb j <].

HB.lock
Definition tenf (U1 U2 V1 V2 : hermitianType) 
  (UV1 : U1 ⊗h V1) (UV2 : U2 ⊗h V2) 
  (f : 'Hom(U1, U2)) (g : 'Hom(V1, V2)) : 'Hom(UV1, UV2) :=  
  \sum_i\sum_j ([< hermeb i.1 ; f (hermeb i.2) >] * 
               [< hermeb j.1 ; g (hermeb j.2) >]) *: 
               [> (hermeb i.1) ⊗ (hermeb j.1) ; 
                  (hermeb i.2) ⊗ (hermeb j.2) <].

(* tenf_unique is proved later *)

Arguments tenf [U1 U2 V1 V2 UV1 UV2] f g.
Notation "f \⊗ g" := (tenf f g) (at level 45, left associativity) : lfun_scope.

HB.lock
Definition ptracef1 (U V1 V2 : hermitianType)
  (UV1 : U ⊗h V1) (UV2 : U ⊗h V2) (f : 'Hom(UV1, UV2)) : 'Hom(V1,V2) :=
  \sum_i\sum_j [< hermeb i ⊗ hermeb j.1 ; 
                    f (hermeb i ⊗ hermeb j.2) >] *: 
               [> hermeb j.1 ; hermeb j.2 <].

HB.lock
Definition ptracef2 (U1 U2 V : hermitianType)
  (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V) (f : 'Hom(UV1, UV2)) : 'Hom(U1,U2) :=
  \sum_i\sum_j [< hermeb j.1 ⊗ hermeb i ; 
                    f (hermeb j.2 ⊗ hermeb i) >] *: 
               [> hermeb j.1 ; hermeb j.2 <].

Notation "'\Tr_1' ( f ) " := (ptracef1 f) : lfun_scope.
Notation "'\Tr_2' ( f ) " := (ptracef2 f) : lfun_scope.


(* uniqueness of tenf, ptracef1, ptracef2 *)
Section TensorLFun.
Variable (U1 U2 V1 V2 : hermitianType).
Variable (UV1 : U1 ⊗h V1) (UV2 : U2 ⊗h V2).

Local Notation "f \⊗ g" := (@tenf U1 U2 V1 V2 UV1 UV2 f g).

Lemma tenf_apply f g u v : (f \⊗ g) (u ⊗ v) = (f u) ⊗ (g v).
Proof.
rewrite {2}(onb_lfun2 hermeb hermeb f).
rewrite {2}(onb_lfun2 hermeb hermeb g).
rewrite exchange_big pair_big/= exchange_big pair_big/=.
rewrite tenf.unlock !sum_lfunE linear_suml; apply eq_bigr=>[[i1 i2] _]/=.
rewrite sum_lfunE linear_sumr; apply eq_bigr=>[[j1 j2] _]/=.
rewrite !lfunE/= linearZl linearZr/= scalerA; f_equal.
by rewrite !outpE tenv_dot linearZl linearZr/= scalerA.
Qed.

Lemma tenf_unique (f : 'Hom(U1, U2)) (g : 'Hom(V1, V2)) (fg : 'Hom(UV1, UV2)) :
  (forall u v, fg (u ⊗ v) = (f u) ⊗ (g v)) -> fg = f \⊗ g.
Proof. by move=>H; apply/intro_dot2=>w1 w2; rewrite H tenf_apply. Qed.

Lemma linear_tenf f : linear (@tenf U1 U2 V1 V2 UV1 UV2 f).
Proof.
move=>a g1 g2; apply/intro_dot2=>w1 w2.
by rewrite lfunE/= lfunE/= !tenf_apply -linearPr lfunE/= lfunE/=.
Qed.

HB.instance Definition _ f := GRing.isLinear.Build 
  C 'Hom(V1,V2) 'Hom(UV1, UV2) _ (tenf f) (linear_tenf f).

Lemma linear_tenfr g : linear (@tenf U1 U2 V1 V2 UV1 UV2 ^~ g).
Proof.
move=>a f1 f2; apply/intro_dot2=>w1 w2.
by rewrite lfunE/= lfunE/= !tenf_apply -linearPl lfunE/= lfunE/=.
Qed.

HB.instance Definition _ := bilinear_isBilinear.Build C 'Hom(U1,U2) 'Hom(V1,V2)
  'Hom(UV1, UV2) *:%R *:%R (@tenf U1 U2 V1 V2 UV1 UV2) (linear_tenfr, linear_tenf).

Lemma tenf_out u v w t : [> u ; v <] \⊗ [> w ; t <] = [> u ⊗ w; v ⊗ t <].
Proof.
apply/intro_dot2=>w1 w2.
by rewrite outpE tenf_apply !outpE linearZl/= linearZr/= tenv_dot scalerA.
Qed.

End TensorLFun.


Section swapf.

Lemma swapfE U V UV VU u v : @swapf U V UV VU (u ⊗ v) = v ⊗ u.
Proof.
apply/(intro_onbl (tenv_onbasis _ hermeb hermeb))=>/=i.
rewrite /tenv_fun swapf.unlock exchange_big pair_big/= sum_lfunE 
  dotp_sumr (bigD1 i)//= big1=>[j/negPf nj|];
rewrite outpE dotpZr !tenv_dot !hermeb_dot ?eqxx ?mulr1 ?addr0 1?mulrC//.
by rewrite -natrM mulnb; move: nj; rewrite eq_sym -pair_eqE/==>->; rewrite mul0r.
Qed.

Lemma swapfEf U1 U2 V1 V2 UV1 VU1 UV2 VU2 A B : 
  @swapf U1 V1 UV1 VU1 \o (A \⊗ B) \o @swapf U2 V2 UV2 VU2 = B \⊗ A.
Proof. by apply/intro_dot2=>w1 w2; rewrite lfunE/= lfunE/= swapfE !tenf_apply swapfE. Qed.

Lemma swapfK U V UV VU : (@swapf U V UV VU \o @swapf V U VU UV)%VF = \1.
Proof. by apply/intro_dot2=>w1 w2; rewrite !lfunE/= !swapfE. Qed.

Lemma swapfKr U V UV VU (W : hermitianType) (f : 'Hom(_,W)) :
  f \o @swapf U V UV VU \o swapf = f.
Proof. by rewrite -comp_lfunA swapfK comp_lfun1r. Qed.

Lemma swapfKl U V UV VU (W : hermitianType) (f : 'Hom(W,_)) :
  @swapf U V UV VU \o swapf \o f = f.
Proof. by rewrite swapfK comp_lfun1l. Qed.

Lemma swapf_idem U V UV VU u : @swapf U V UV VU (swapf u) = u.
Proof. by rewrite -comp_lfunE swapfK lfunE. Qed.

Lemma swapf_adj U V UV VU : (@swapf U V UV VU)^A = swapf.
Proof.
apply/intro_dot2=>w1 w2; apply/intro_dot2l=>u1 u2.
by rewrite adj_dotEr !swapfE !tenv_dot mulrC.
Qed.

Lemma ptracef1E2 U V1 V2 UV1 UV2 VU1 VU2 f :
  @ptracef1 U V1 V2 UV1 UV2 f = @ptracef2 V1 V2 U VU1 VU2 (swapf \o f \o swapf).
Proof.
rewrite ptracef2.unlock exchange_big ptracef1.unlock exchange_big.
by apply eq_bigr=>i _ /=; under [RHS]eq_bigr do 
  rewrite lfunE/= swapfE lfunE/= -adj_dotEl swapf_adj swapfE.
Qed.

Lemma ptracef2E1 U1 U2 V UV1 UV2 VU1 VU2 f :
  @ptracef2 U1 U2 V UV1 UV2 f = @ptracef1 V U1 U2 VU1 VU2 (swapf \o f \o swapf).
Proof. by rewrite (ptracef1E2 UV1 UV2) !comp_lfunA swapfKl swapfKr. Qed.

End swapf.

Section GenericTensorOperations.
Variable (U U1 U2 V V1 V2 : hermitianType).
Lemma tenf11 (UV : U ⊗h V) : \1 \⊗ \1 = \1 :> 'End(UV).
Proof. by apply/intro_dot2=>w1 w2; rewrite tenf_apply !lfunE. Qed.

Lemma tenf_adj (UV1 : U1 ⊗h V1) (UV2 : U2 ⊗h V2) f g : 
  (f \⊗ g)^A = tenf f^A g^A :> 'Hom(UV2, UV1).
Proof.
apply/intro_dot2=>w1 w2; apply/intro_dot2l=>v1 v2.
by rewrite adj_dotEr !tenf_apply !tenv_dot !adj_dotEr.
Qed.

Lemma tenf_comp (UV : U ⊗h V) (UV1 : U1 ⊗h V1) (UV2 : U2 ⊗h V2) f1 f2 g1 g2 :
  (f1 \⊗ f2 : 'Hom(UV,UV2)) \o (g1 \⊗ g2) = (f1 \o g1) \⊗ (f2 \o g2) :> 'Hom(UV1, UV2).
Proof. by apply/intro_dot2=>u v; rewrite lfunE/= !tenf_apply !lfunE. Qed.


End GenericTensorOperations.

Section TensorLinear.
Variable (U1 U2 V1 V2 : hermitianType).
Variable (UV1 : U1 ⊗h V1) (UV2 : U2 ⊗h V2).

Local Notation F := 'Hom(UV1, UV2).

Lemma tenf0 f : f \⊗ 0 = 0 :> F.
Proof. exact: linear0r. Qed.
Lemma ten0f g : 0 \⊗ g = 0 :> F.
Proof. exact: linear0l. Qed.
Lemma tenf00 : 0 \⊗ 0 = 0 :> F.
Proof. exact: linear0r. Qed.
Lemma tenfDl g f1 f2 : (f1 + f2) \⊗ g = (f1 \⊗ g) + (f2 \⊗ g) :> F.
Proof. exact: linearDl. Qed.
Lemma tenfDr f g1 g2 : f \⊗ (g1 + g2) = (f \⊗ g1) + (f \⊗ g2) :> F.
Proof. exact: linearDr. Qed.
Lemma tenfNl g f : (- f) \⊗ g = - (f \⊗ g) :> F.
Proof. exact: linearNl. Qed.
Lemma tenfNr f g : f \⊗ (- g) = - (f \⊗ g) :> F.
Proof. exact: linearNr. Qed.
Lemma tenfZl g (c: C) f : (c *: f) \⊗ g = c *: (f \⊗ g) :> F.
Proof. exact: linearZl_LR. Qed.
Lemma tenfZr f (c: C) g : f \⊗ (c *: g) = c *: (f \⊗ g) :> F.
Proof. exact: linearZr. Qed.
Lemma tenfBl g f1 f2 : (f1 - f2) \⊗ g = f1 \⊗ g - f2 \⊗ g :> F.
Proof. exact: linearBl. Qed.
Lemma tenfBr f g1 g2 : f \⊗ (g1 - g2) = f \⊗ g1 - f \⊗ g2 :> F.
Proof. exact: linearBr. Qed.
Lemma tenfPl g (c: C) f1 f2: (c *: f1 + f2) \⊗ g = c *: (f1 \⊗ g) + (f2 \⊗ g) :> F.
Proof. exact: linearPl. Qed.
Lemma tenfPr f (c: C) g1 g2 : f \⊗ (c *: g1 + g2) = c *: (f \⊗ g1) + (f \⊗ g2) :> F.
Proof. exact: linearPr. Qed.
Lemma tenfMnl g f n : (f *+ n) \⊗ g = (f \⊗ g) *+ n :> F.
Proof. exact: linearMnl. Qed.
Lemma tenfMnr f g n : f \⊗ (g *+ n) = (f \⊗ g) *+ n :> F.
Proof. exact: linearMnr. Qed.
Lemma tenfMNnl g f n : (f *- n) \⊗ g = (f \⊗ g) *- n :> F.
Proof. exact: linearMNnl. Qed.
Lemma tenfMNnr f g n : f \⊗ (g *- n) = (f \⊗ g) *- n :> F.
Proof. exact: linearMNnr. Qed.
Lemma tenf_suml g I r (P: pred I) (E: I -> 'Hom(U1,U2)) :
 (\sum_(i <- r | P i) E i) \⊗ g = \sum_(i <- r | P i) (E i \⊗ g) :> F.
Proof. exact: linear_suml. Qed.
Lemma tenf_sumr f I r (P: pred I) (E: I -> 'Hom(V1,V2)) :
 f \⊗ (\sum_(i <- r | P i) E i) = \sum_(i <- r | P i) (f \⊗ E i) :> F.
Proof. exact: linear_sumr. Qed.

Lemma tenfZS (a : C) f g :
  (a *: f) \⊗ g = f \⊗ (a *: g) :> F.
Proof. by rewrite linearZl_LR linearZr. Qed.

End TensorLinear.

Section PTrace1LFun.
Variable (U V1 V2 : hermitianType).
Variable (UV1 : U ⊗h V1) (UV2 : U ⊗h V2).

Lemma ptracef1_linear : linear (@ptracef1 U V1 V2 UV1 UV2).
Proof.
move=>a x y; rewrite ptracef1.unlock !pair_big/= scaler_sumr -big_split.
by apply eq_bigr=>? _ /=; rewrite lfunE/= lfunE/= linearP/= scalerA scalerDl.
Qed.

HB.instance Definition _ := GRing.isLinear.Build
  C 'Hom(UV1,UV2) 'Hom(V1,V2) _ (@ptracef1 U V1 V2 UV1 UV2) ptracef1_linear.

Lemma ptracef1_outp (u1 u2 : U) (v1 : V1) (v2 : V2) :
  \Tr_1 ([> u2 ⊗ v2 ; u1 ⊗ v1 <] : 'Hom(UV1,UV2)) =
    [< u1 ; u2 >] *: [> v2 ; v1 <].
Proof.
rewrite ptracef1.unlock.
transitivity (\sum_i ([< hermeb i ; u2 >] * [< u1 ; hermeb i >]) *: [> v2 ; v1 <]).
  apply eq_bigr=>i _; rewrite [X in _ = _ *: X](onb_lfun2 hermeb hermeb).
  rewrite scaler_sumr; under [RHS]eq_bigr do rewrite scaler_sumr.
  rewrite [RHS]exchange_big pair_big/=; apply eq_bigr=>[[j1 j2]] _ /=.
  rewrite !outpE !dotpZr !tenv_dot scalerA.
  congr (_ *: _).
  by rewrite mulrACA [[< hermeb i ; u2 >] * [< u1 ; hermeb i >]]mulrC.
rewrite -scaler_suml; congr (_ *: _).
rewrite {2}[u2](onb_vec hermeb) dotp_sumr.
by apply eq_bigr=>i _; rewrite dotpZr.
Qed.
End PTrace1LFun.

Section PTrace2LFun.
Variable (U1 U2 V : hermitianType).
Variable (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V).

Lemma ptracef2_linear : linear (@ptracef2 U1 U2 V UV1 UV2).
Proof.
move=>a x y; rewrite ptracef2.unlock !pair_big/= scaler_sumr -big_split.
by apply eq_bigr=>? _ /=; rewrite lfunE/= lfunE/= linearP/= scalerA scalerDl.
Qed.

HB.instance Definition _ := GRing.isLinear.Build
  C 'Hom(UV1,UV2) 'Hom(U1,U2) _ (@ptracef2 U1 U2 V UV1 UV2) ptracef2_linear.

Lemma ptracef2_outp (u1 : U1) (u2 : U2) (v1 v2 : V) :
  \Tr_2 ([> u2 ⊗ v2 ; u1 ⊗ v1 <] : 'Hom(UV1,UV2)) =
    [< v1 ; v2 >] *: [> u2 ; u1 <].
Proof.
rewrite ptracef2.unlock.
transitivity (\sum_i ([< hermeb i ; v2 >] * [< v1 ; hermeb i >]) *: [> u2 ; u1 <]).
  apply eq_bigr=>i _; rewrite [X in _ = _ *: X](onb_lfun2 hermeb hermeb).
  rewrite scaler_sumr; under [RHS]eq_bigr do rewrite scaler_sumr.
  rewrite [RHS]exchange_big pair_big/=; apply eq_bigr=>[[j1 j2]] _ /=.
  rewrite !outpE !dotpZr !tenv_dot scalerA.
  congr (_ *: _).
  rewrite mulrACA [[< hermeb i ; v2 >] * [< v1 ; hermeb i >]]mulrC.
  exact: mulrC.
rewrite -scaler_suml; congr (_ *: _).
rewrite {2}[v2](onb_vec hermeb) dotp_sumr.
by apply eq_bigr=>i _; rewrite dotpZr.
Qed.
End PTrace2LFun.

Section PTrace1Uniqueness.
Variable (U V1 V2 : hermitianType).
Variable (UV1 : U ⊗h V1) (UV2 : U ⊗h V2).

Lemma ptracef1_outp_unique (f : {linear 'Hom(UV1,UV2) -> 'Hom(V1,V2)}) :
  (forall (u1 u2 : U) (v1 : V1) (v2 : V2),
    f [> u2 ⊗ v2 ; u1 ⊗ v1 <] = [< u1 ; u2 >] *: [> v2 ; v1 <]) ->
  f =1 @ptracef1 U V1 V2 UV1 UV2.
Proof.
move=>H g; rewrite [g](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)).
rewrite pair_big/= !linear_sum/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZ/=; congr (_ *: _).
by rewrite /tenv_fun H ptracef1_outp.
Qed.

Lemma ptracef1_outp_uniqueP (f : 'Hom(UV1,UV2) -> 'Hom(V1,V2)) :
  linear f -> (forall (u1 u2 : U) (v1 : V1) (v2 : V2),
    f [> u2 ⊗ v2 ; u1 ⊗ v1 <] = [< u1 ; u2 >] *: [> v2 ; v1 <]) ->
  f =1 @ptracef1 U V1 V2 UV1 UV2.
Proof. by move=>Pf; rewrite (linearlfE Pf); apply/ptracef1_outp_unique. Qed.
End PTrace1Uniqueness.

Section PTrace2Uniqueness.
Variable (U1 U2 V : hermitianType).
Variable (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V).

Lemma ptracef2_outp_unique (f : {linear 'Hom(UV1,UV2) -> 'Hom(U1,U2)}) :
  (forall (u1 : U1) (u2 : U2) (v1 v2 : V),
    f [> u2 ⊗ v2 ; u1 ⊗ v1 <] = [< v1 ; v2 >] *: [> u2 ; u1 <]) ->
  f =1 @ptracef2 U1 U2 V UV1 UV2.
Proof.
move=>H g; rewrite [g](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)).
rewrite pair_big/= !linear_sum/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZ/=; congr (_ *: _).
by rewrite /tenv_fun H ptracef2_outp.
Qed.

Lemma ptracef2_outp_uniqueP (f : 'Hom(UV1,UV2) -> 'Hom(U1,U2)) :
  linear f -> (forall (u1 : U1) (u2 : U2) (v1 v2 : V),
    f [> u2 ⊗ v2 ; u1 ⊗ v1 <] = [< v1 ; v2 >] *: [> u2 ; u1 <]) ->
  f =1 @ptracef2 U1 U2 V UV1 UV2.
Proof. by move=>Pf; rewrite (linearlfE Pf); apply/ptracef2_outp_unique. Qed.
End PTrace2Uniqueness.

Section PTrace1Trace.
Variable (U : chsType) (V1 V2 : hermitianType).
Variable (UV1 : U ⊗h V1) (UV2 : U ⊗h V2).

Lemma ptracef1_tens (A : 'End(U)) (B : 'Hom(V1,V2)) :
  \Tr_1 (A \⊗ B : 'Hom(UV1,UV2)) = \Tr A *: B.
Proof.
rewrite ptracef1.unlock.
under eq_bigr do under eq_bigr do rewrite tenf_apply tenv_dot -scalerA.
under eq_bigr do rewrite -scaler_sumr pair_bigV/= exchange_big -onb_lfun2.
by rewrite -scaler_suml -onb_trlf.
Qed.

Lemma ptracef1_unique (f : {linear 'Hom(UV1,UV2) -> 'Hom(V1,V2)}) :
  (forall (A : 'End(U)) (B : 'Hom(V1,V2)), f (A \⊗ B) = \Tr A *: B) ->
    f =1 @ptracef1 U V1 V2 UV1 UV2.
Proof.
move=>H; apply/ptracef1_outp_unique=>u1 u2 v1 v2.
by rewrite -tenf_out H outp_trlf.
Qed.

Lemma ptracef1_uniqueP (f : 'Hom(UV1,UV2) -> 'Hom(V1,V2)) :
  linear f -> (forall (A : 'End(U)) (B : 'Hom(V1,V2)), f (A \⊗ B) = \Tr A *: B) ->
    f =1 @ptracef1 U V1 V2 UV1 UV2.
Proof. by move=>Pf; rewrite (linearlfE Pf); apply/ptracef1_unique. Qed.
End PTrace1Trace.

Section PTrace2Trace.
Variable (U1 U2 : hermitianType) (V : chsType).
Variable (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V).

Lemma ptracef2_tens (A : 'Hom(U1,U2)) (B : 'End(V)) :
  \Tr_2 (A \⊗ B : 'Hom(UV1,UV2)) = \Tr B *: A.
Proof.
rewrite ptracef2.unlock.
under eq_bigr do under eq_bigr do rewrite tenf_apply tenv_dot mulrC -scalerA.
under eq_bigr do rewrite -scaler_sumr pair_bigV/= exchange_big -onb_lfun2.
by rewrite -scaler_suml -onb_trlf.
Qed.

Lemma ptracef2_unique (f : {linear 'Hom(UV1,UV2) -> 'Hom(U1,U2)}) :
  (forall (A : 'Hom(U1,U2)) (B : 'End(V)), f (A \⊗ B) = \Tr B *: A) ->
    f =1 @ptracef2 U1 U2 V UV1 UV2.
Proof.
move=>H; apply/ptracef2_outp_unique=>u1 u2 v1 v2.
by rewrite -tenf_out H outp_trlf.
Qed.

Lemma ptracef2_uniqueP (f : 'Hom(UV1,UV2) -> 'Hom(U1,U2)) :
  linear f -> (forall (A : 'Hom(U1,U2)) (B : 'End(V)), f (A \⊗ B) = \Tr B *: A) ->
    f =1 @ptracef2 U1 U2 V UV1 UV2.
Proof. by move=>Pf; rewrite (linearlfE Pf); apply/ptracef2_unique. Qed.
End PTrace2Trace.

Lemma ptracef1_adj (U V1 V2 : hermitianType)
    (UV1 : U ⊗h V1) (UV2 : U ⊗h V2) (A : 'Hom(UV1,UV2)) :
  ptracef1 (A^A) = (ptracef1 A)^A.
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb) (tenv_onbasis UV2 hermeb hermeb)).
rewrite pair_big/= !linear_sum/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZ/=; f_equal.
by rewrite /tenv_fun/= adj_outp !ptracef1_outp linearZ/= conj_dotp adj_outp.
Qed.

Lemma ptracef2_adj (U1 U2 V : hermitianType)
    (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V) (A : 'Hom(UV1,UV2)) :
  ptracef2 (A^A) = (ptracef2 A)^A.
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb) (tenv_onbasis UV2 hermeb hermeb)).
rewrite pair_big/= !linear_sum/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZ/=; f_equal.
by rewrite /tenv_fun/= adj_outp !ptracef2_outp linearZ/= conj_dotp adj_outp.
Qed.

HB.lock
Definition thmxU {U V : chsType} {UV : U ⊗ V}
  : 'M[C]_(dim UV, dim U * dim V) :=
  \sum_i h2c (eb i.1 ⊗ eb i.2 : UV) *m delta_mx 0 (mxtens_index i).

Lemma thmxU_unitary (U V : chsType) (UV : U ⊗ V) :
  @thmxU U V UV \is unitarymx.
Proof.
apply/unitarymxP; rewrite thmxU.unlock.
transitivity (\sum_i h2c (eb i.1 ⊗ eb i.2 : UV) *m
                         (h2c (eb i.1 ⊗ eb i.2 : UV))^*t).
  rewrite mulmx_suml; apply eq_bigr=>[i _] /=.
  rewrite -mulmxA; f_equal;
  rewrite !raddf_sum/= (bigD1 i)//= big1=>[j/negPf nji|];
  rewrite -adjmxE adjmxM mulmxA adjmx_delta
    mul_delta_mx_cond (inj_eq (@mxtens_index_inj _ _)).
    by rewrite eq_sym nji mulr0n mul0mx.
  rewrite eqxx mulr1n addr0 -[RHS]mul1mx; f_equal.
  by apply/matrixP=>??; rewrite !mxE !ord1 eqxx.
rewrite -(@h2mx1 UV) -(sumonb_out (tenv_fun UV eb eb)) linear_sum.
by apply eq_bigr=>i _; rewrite /tenv_fun/= /tenv_fun h2mx_outp.
Qed.

Lemma thmxUA_unitary (U V : chsType) (UV : U ⊗ V) :
  (@thmxU U V UV)^*t \is unitarymx.
Proof. by rewrite adjmx_unitary_cond ?dim_prod// thmxU_unitary. Qed.

#[global] Hint Extern 0 (is_true (thmxU \is unitarymx)) =>
  apply: thmxU_unitary : core.
#[global] Hint Extern 0 (is_true (thmxU^*t \is unitarymx)) =>
  apply: thmxUA_unitary : core.

Lemma thmxU_basisE (U V : chsType) (UV : U ⊗ V) :
  @thmxU U V UV =
  castmx (esym (@dim_prod U V UV), erefl) (perm_mx (teb_perm UV)).
Proof.
apply/matrixP=>i j; case: (mxtens_indexP j)=>[j1 j2].
rewrite thmxU.unlock summxE castmxE/= cast_ord_id esymK !mxE.
rewrite (bigD1 (j1,j2))//= big1=>[[k1 k2] /negPf nk|]/=;
  rewrite mxE big_ord1 mxE !eqxx/= ?(inj_eq (@mxtens_index_inj _ _)) 1?eq_sym ?nk ?mulr0//.
rewrite mulr1 addr0 teb_prod h2c_eb mxE eqxx andbT.
rewrite -(can2_eq (@teb_permVK U V UV) (@teb_permK U V UV)) teb_permVE.
by rewrite (inj_eq (@cast_ord_inj _ _ _)) mxtens_indexK eq_sym.
Qed.

Lemma tenv_h2c (U V : chsType) (UV : U ⊗ V) u v :
  h2c (u ⊗ v : UV) = @thmxU U V UV *m (h2c u *t h2c v).
Proof.
rewrite [u](onb_vec eb) !(linear_suml, linear_sum)/=; apply eq_bigr=>i _.
rewrite !(linearZl, linearZ)/=; f_equal.
rewrite [v](onb_vec eb) !(linear_sumr, linear_sum)/=; apply eq_bigr=>j _.
rewrite !(linearZr, linearZ)/=; f_equal.
rewrite !h2c_eb thmxU.unlock linear_suml/= (bigD1 (i,j))//= big1=>[k /negPf nk|].
  by rewrite delta_mx_tens -mulmxA mul_delta_mx_cond
    (inj_eq (@mxtens_index_inj _ _)) nk mulr0n mulmx0.
rewrite delta_mx_tens -mulmxA mul_delta_mx addr0.
by apply/matrixP=>k l; rewrite mxE/= big_ord1 mxE !ord1 eqxx mulr1.
Qed.

Lemma tenv_c2h (U V : chsType) (UV : U ⊗ V) (mu mv : 'cV__) :
  c2h (@thmxU U V UV *m (mu *t mv)) =
    (c2h mu) ⊗ (c2h mv).
Proof. by apply/h2c_inj; rewrite c2hK tenv_h2c !c2hK. Qed.

Lemma tenv_conj (U V : chsType) (UV : U ⊗ V) u v :
  conjv (u ⊗ v : UV) = conjv u ⊗ conjv v.
Proof.
apply/h2c_inj.
rewrite conjv.unlock !(tenv_h2c) !c2hK.
rewrite conjmxM -conjmx_tens; f_equal.
rewrite thmxU_basisE castmx_funE; f_equal.
by apply/matrixP=>i j; rewrite !mxE conj_Creal.
Qed.

Lemma swapf_h2mx (U V : chsType) (UV : U ⊗ V) (VU : V ⊗ U) :
  h2mx (@swapf U V UV VU) =
    @thmxU V U VU *m swapmx *m (@thmxU U V UV)^*t.
Proof.
apply/mx2h_inj; rewrite h2mxK.
apply/intro_dot2=>w1 w2;
rewrite swapfE applyfh mx2hK tenv_h2c mulmxA.
by rewrite mulmxKtV// ?dim_prod// -mulmxA swapmxE tenv_c2h !h2cK.
Qed.

Lemma tenf_h2mx (U1 U2 V1 V2 : chsType)
    (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2)
    (f : 'Hom(U1,U2)) (g : 'Hom(V1,V2)) :
  h2mx (f \⊗ g : 'Hom(UV1,UV2)) =
    @thmxU U2 V2 UV2 *m (h2mx f *t h2mx g) *m (@thmxU U1 V1 UV1)^*t.
Proof.
rewrite (onb_lfun2 eb eb f) pair_big/= !(linear_sum, linear_suml)/=.
apply eq_bigr=>i _; rewrite !(linearZ,linearZl)/=; f_equal.
rewrite (onb_lfun2 eb eb g) pair_big/= !(linear_sum, linear_suml, linear_sumr)/=.
apply eq_bigr=>j _; rewrite !(linearZ,linearZl,linearZr)/=; f_equal.
rewrite tenf_out !h2mx_outp -tensmx_mul -adjmx_tens -!mulmxA -adjmxM mulmxA.
by rewrite -!tenv_h2c.
Qed.

Lemma tenf_mx2h (U1 U2 V1 V2 : chsType)
    (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2)
    (mf : 'M[C]_(dim U2,dim U1)) (mg : 'M[C]_(dim V2,dim V1)) :
  @mx2h UV1 UV2 (@thmxU U2 V2 UV2 *m (mf *t mg) *m (@thmxU U1 V1 UV1)^*t) =
    (mx2h mf) \⊗ (mx2h mg).
Proof. by apply/h2mx_inj; rewrite tenf_h2mx !mx2hK. Qed.

Lemma tenf_conj (U1 U2 V1 V2 : chsType)
    (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2)
    (f : 'Hom(U1,U2)) (g : 'Hom(V1,V2)) :
  conj_lfun (f \⊗ g : 'Hom(UV1,UV2)) = conj_lfun f \⊗ conj_lfun g.
Proof.
apply/intro_dot2=>u1 u2.
by rewrite tenf_apply !conjfE tenv_conj tenf_apply tenv_conj.
Qed.

Lemma tenf_tr (U1 U2 V1 V2 : chsType)
    (UV1 : U1 ⊗ V1) (UV2 : U2 ⊗ V2)
    (f : 'Hom(U1,U2)) (g : 'Hom(V1,V2)) :
  tr_lfun (f \⊗ g : 'Hom(UV1,UV2)) = tr_lfun f \⊗ tr_lfun g.
Proof. by rewrite !trfAC tenf_adj tenf_conj. Qed.

Lemma swapf_conj (U V : chsType) (UV : U ⊗ V) (VU : V ⊗ U) :
  conj_lfun (@swapf U V UV VU) = swapf.
Proof.
apply/intro_dot2=>w1 w2.
by rewrite conjfE tenv_conj !swapfE tenv_conj !conjvK.
Qed.

Lemma swapf_tr (U V : chsType) (UV : U ⊗ V) (VU : V ⊗ U) :
  tr_lfun (@swapf U V UV VU) = swapf.
Proof. by rewrite trfAC swapf_adj swapf_conj. Qed.


Lemma ptracef1_h2mx (U V1 V2 : chsType)
    (UV1 : U ⊗ V1) (UV2 : U ⊗ V2) (f : 'Hom(UV1,UV2)) :
  h2mx (@ptracef1 U V1 V2 UV1 UV2 f) =
    ptrace1 ((@thmxU U V2 UV2)^*t *m h2mx f *m (@thmxU U V1 UV1)).
Proof.
apply/mx2h_inj/esym; rewrite h2mxK; move: f.
apply/ptracef1_uniqueP=>[a f g|A B].
  by rewrite !(linearP,linearPl,linearPr).
by rewrite tenf_h2mx !mulmxA mulmxKtV ?mulKtVmx//
  ?dim_prod// ptrace1_tens linearZ/= h2mxK -lftrace_ebE.
Qed.

Lemma ptracef2_h2mx (U1 U2 V : chsType)
    (UV1 : U1 ⊗ V) (UV2 : U2 ⊗ V) (f : 'Hom(UV1,UV2)) :
  h2mx (@ptracef2 U1 U2 V UV1 UV2 f) =
    ptrace2 ((@thmxU U2 V UV2)^*t *m h2mx f *m (@thmxU U1 V UV1)).
Proof.
apply/mx2h_inj/esym; rewrite h2mxK; move: f.
apply/ptracef2_uniqueP=>[a f g|A B].
  by rewrite !(linearP,linearPl,linearPr).
by rewrite tenf_h2mx !mulmxA mulmxKtV ?mulKtVmx//
  ?dim_prod// ptrace2_tens linearZ/= h2mxK -lftrace_ebE.
Qed.


Lemma ptracef1_conj (U V1 V2 : chsType)
    (UV1 : U ⊗ V1) (UV2 : U ⊗ V2) (A : 'Hom(UV1,UV2)) :
  ptracef1 (conj_lfun A) = conj_lfun (ptracef1 A).
Proof.
rewrite [A](onb_lfun2 eb eb) pair_big/= !linear_sum/=.
apply eq_bigr=>[[a b]] _ /=; rewrite !linearZ/=; f_equal.
rewrite conj_outp !conjv_eb (@teb_prodV U V1 UV1) (@teb_prodV U V2 UV2).
rewrite !ptracef1_outp linearZ/= conj_outp !conjv_eb conj_dotp.
by rewrite !onb_dot eq_sym.
Qed.

Lemma ptracef2_conj (U1 U2 V : chsType)
    (UV1 : U1 ⊗ V) (UV2 : U2 ⊗ V) (A : 'Hom(UV1,UV2)) :
  ptracef2 (conj_lfun A) = conj_lfun (ptracef2 A).
Proof.
rewrite [A](onb_lfun2 eb eb) pair_big/= !linear_sum/=.
apply eq_bigr=>[[a b]] _ /=; rewrite !linearZ/=; f_equal.
rewrite conj_outp !conjv_eb (@teb_prodV U1 V UV1) (@teb_prodV U2 V UV2).
rewrite !ptracef2_outp linearZ/= conj_outp !conjv_eb conj_dotp.
by rewrite !onb_dot eq_sym.
Qed.

Lemma ptracef1_tr (U V1 V2 : chsType)
    (UV1 : U ⊗ V1) (UV2 : U ⊗ V2) (A : 'Hom(UV1,UV2)) :
  ptracef1 (tr_lfun A) = tr_lfun (ptracef1 A).
Proof. by rewrite !trfAC ptracef1_conj ptracef1_adj. Qed.

Lemma ptracef2_tr (U1 U2 V : chsType)
    (UV1 : U1 ⊗ V) (UV2 : U2 ⊗ V) (A : 'Hom(UV1,UV2)) :
  ptracef2 (tr_lfun A) = tr_lfun (ptracef2 A).
Proof. by rewrite !trfAC ptracef2_conj ptracef2_adj. Qed.

(* Canonical trace formulas use the fixed trace from hermitian.v. *)
Section TensorTrace.
Variable (U V : chsType) (UV : U ⊗ V).

Lemma tenf_trlf (f : 'End(U)) (g : 'End(V)) :
  \Tr (f \⊗ g : 'End(UV)) = \Tr f * \Tr g.
Proof.
by rewrite !lftrace_ebE tenf_h2mx mxtrace_mulC
  mulmxA mulKtVmx// ?dim_prod// mxtrace_tens.
Qed.

Lemma trlf_ptrace1f (A : 'End(UV)) : \Tr A = \Tr (\Tr_1 (A)).
Proof.
by rewrite !lftrace_ebE ptracef1_h2mx
  -tr_ptrace1 mxtrace_mulC mulmxA multVKmx.
Qed.

Lemma trlf_ptrace2f (A : 'End(UV)) : \Tr A = \Tr (\Tr_2 (A)).
Proof.
by rewrite !lftrace_ebE ptracef2_h2mx
  -tr_ptrace2 mxtrace_mulC mulmxA multVKmx.
Qed.
End TensorTrace.

Definition ptracef1E2_default (U V1 V2 : hermitianType)
    (UV1 : U ⊗h V1) (UV2 : U ⊗h V2) :=
  @ptracef1E2 U V1 V2 UV1 UV2
    (@default_tHermitianType V1 U) (@default_tHermitianType V2 U).

Definition ptracef2E1_default (U1 U2 V : hermitianType)
    (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V) :=
  @ptracef2E1 U1 U2 V UV1 UV2
    (@default_tHermitianType V U1) (@default_tHermitianType V U2).

Section GenericPTraceBimodule.
Variable (U U1 U2 V V1 V2 : hermitianType).

Lemma ptracef1_comp1r (UV1 : U ⊗h V1) (UV2 : U ⊗h V2) (UV : U ⊗h V)
  (A : 'Hom(UV1,UV2)) (B : 'Hom(V,V1)) :
  \Tr_1 (A \o (\1 \⊗ B : 'Hom(UV, UV1))) = \Tr_1 (A) \o B.
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)) pair_big/=.
rewrite !linear_suml !linear_sum !linear_suml/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZl_LR !linearZ !linearZl_LR/=; congr (_ *: _).
by rewrite /tenv_fun outp_compl tenf_adj tenf_apply adjf1 !lfunE
  !ptracef1_outp -comp_lfunZl outp_compl.
Qed.

Lemma ptracef1_comp1l (UV1 : U ⊗h V1) (UV2 : U ⊗h V2) (UV : U ⊗h V)
  (A : 'Hom(UV1,UV2)) (B : 'Hom(V2,V)) :
  \Tr_1 ((\1 \⊗ B : 'Hom(UV2, UV)) \o A) = B \o \Tr_1 (A).
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)) pair_big/=.
rewrite ?linear_sumr !linear_sum ?linear_sumr/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite ?linearZr !linearZ ?linearZr/=; congr (_ *: _).
by rewrite /tenv_fun outp_compr tenf_apply !lfunE
  !ptracef1_outp -comp_lfunZr outp_compr.
Qed.

Lemma ptracef2_comp1r (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V) (UV : U ⊗h V)
  (A : 'Hom(UV1,UV2)) (B : 'Hom(U,U1)) :
  \Tr_2 (A \o (B \⊗ \1 : 'Hom(UV, UV1))) = \Tr_2 (A) \o B.
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)) pair_big/=.
rewrite !linear_suml !linear_sum !linear_suml/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZl_LR !linearZ !linearZl_LR/=; congr (_ *: _).
by rewrite /tenv_fun outp_compl tenf_adj tenf_apply adjf1 !lfunE
  !ptracef2_outp -comp_lfunZl outp_compl.
Qed.

Lemma ptracef2_comp1l (UV1 : U1 ⊗h V) (UV2 : U2 ⊗h V) (UV : U ⊗h V)
  (A : 'Hom(UV1,UV2)) (B : 'Hom(U2,U)) :
  \Tr_2 ((B \⊗ \1 : 'Hom(UV2, UV)) \o A) = B \o \Tr_2 (A).
Proof.
rewrite [A](onb_lfun2 (tenv_onbasis UV1 hermeb hermeb)
  (tenv_onbasis UV2 hermeb hermeb)) pair_big/=.
rewrite ?linear_sumr !linear_sum ?linear_sumr/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite ?linearZr !linearZ ?linearZr/=; congr (_ *: _).
by rewrite /tenv_fun outp_compr tenf_apply !lfunE
  !ptracef2_outp -comp_lfunZr outp_compr.
Qed.
End GenericPTraceBimodule.
