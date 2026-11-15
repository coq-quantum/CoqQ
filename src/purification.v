From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
Require Import mcextra mcaextra notation mxpred hermitian tensor2 lfpred.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.

(**md**************************************************************************)
(* # Vectorization, Schmidt decomposition and purification                    *)
(*                                                                            *)
(* Bipartite vectors and their associated linear maps, Schmidt                *)
(* decompositions, purifications and couplings through partial traces.        *)
(*                                                                            *)
(* ## Vectorization                                                           *)
(*                                                                            *)
(*               lf2vec UV f == \sum_i f (eb i) ⊗ eb i, for U :               *)
(*                              hermitianType, V : chsType, UV : U ⊗h V and f *)
(*                              : 'Hom(V,U).                                  *)
(*                  vec2lf u == inverse vectorization to a map V -> U, using  *)
(*                              the canonical basis of V.                     *)
(*                lf2vec_out == vectorization of [> u ; v <] is u ⊗ conjv v.  *)
(*                                                                            *)
(* ## Schmidt decomposition                                                   *)
(*                                                                            *)
(*             schmidt_num u == rank of vec2lf u, for chsType factors.        *)
(*             schmidt_d u i == positive Schmidt coefficients, indexed below  *)
(*                              schmidt_num u.                                *)
(*  schmidt_u u, schmidt_v u == orthonormal families in the two factors.      *)
(*               schmidt_dec == finite Schmidt decomposition, including the   *)
(*                              zero vector via an empty sum; positive        *)
(*                              coefficients and orthonormal factors are      *)
(*                              proved separately.                            *)
(*          schmidt_num_onbE == Schmidt number computed in arbitrary supplied *)
(*                              factor bases.                                 *)
(*                                                                            *)
(* ## Purifications                                                           *)
(*                                                                            *)
(*               purify UV r == predicate on u : UV asserting ptracef2 [> u ; *)
(*                              u <] = r; defined for hermitianType factors.  *)
(*                   purifyP == reflection of the purification marginal       *)
(*                              equation.                                     *)
(*               purify_rank == marginal rank equals Schmidt number, for      *)
(*                              chsType factors.                              *)
(*               purify_free == unitary equivalence of purifications in the   *)
(*                              same tensor space, without normalization      *)
(*                              assumptions.                                  *)
(*            purify_existsP == purification existence when a                 *)
(*                              positive-semidefinite operator has rank at    *)
(*                              most the purifying dimension; the sufficiency *)
(*                              direction of the rank criterion.              *)
(*             purify_exists == positive-semidefinite operators on a chsType  *)
(*                              admit purifications in a tensor square.       *)
(*                                                                            *)
(* ## Couplings                                                               *)
(*                                                                            *)
(*           coupling UV u v == predicate on r asserting ptracef2 r = u and   *)
(*                              ptracef1 r = v; positivity is a separate      *)
(*                              hypothesis.                                   *)
(*                 couplingP == reflection of the two marginal equations.     *)
(*             coupling_trlf == the two marginals of a coupling have equal    *)
(*                              trace.                                        *)
(*             trlf_coupling == equal-trace positive-semidefinite operators   *)
(*                              admit a positive-semidefinite coupling.       *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*        schmidt_num_unique == Schmidt rank is the number of nonzero         *)
(*                              coefficients in any decomposition with        *)
(*                              orthonormal factor families; this does not    *)
(*                              assert uniqueness of the factors.             *)
(*          lf2vecK, vec2lfK == vectorization and its inverse cancel in both  *)
(*                              directions; only the second factor needs a    *)
(*                              canonical basis.                              *)
(*                                                                            *)
(* Schmidt and purification theorems use chsType factors. The marginal        *)
(* predicates purify and coupling themselves use hermitianType; coupling does *)
(* not impose positivity.                                                     *)
(*                                                                            *)
(* References: Watrous, The Theory of Quantum Information, Sec. 1.1.3         *)
(* (Schmidt decomposition), Thm. 2.10 (purification existence) and Thm. 2.12  *)
(* (unitary equivalence). purify_free is not the fidelity maximization        *)
(* theorem of Uhlmann.                                                        *)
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

HB.lock
Definition lf2vec (U : hermitianType) (V : chsType) (UV : U ⊗h V)
  (f : 'Hom(V,U)) : UV :=
  \sum_i (f (eb i) ⊗ eb i).
Arguments lf2vec {U V} UV f.

HB.lock
Definition vec2lf (U : hermitianType) (V : chsType) (UV : U ⊗h V) 
  (u : UV) : 'Hom(V,U) :=
  \sum_i ([< hermeb i.1 ⊗ eb i.2 ; u >] *: [> hermeb i.1 ; eb i.2 <]).
Arguments vec2lf {U V UV} u.

Section Vectorization.
Variable (U : hermitianType) (V : chsType) (UV : U ⊗h V).

Lemma lf2vec_linear : linear (lf2vec UV).
Proof.
move=>a f g; rewrite lf2vec.unlock linear_sum/= -big_split/=.
by apply eq_bigr=>i _; rewrite lfunE/= lfunE/= tenvPl.
Qed.
HB.instance Definition _ := 
  GRing.isLinear.Build C 'Hom(V,U) UV *:%R (lf2vec UV) lf2vec_linear.

Lemma vec2lf_linear : linear (@vec2lf U V UV).
Proof.
move=>a u v; rewrite vec2lf.unlock linear_sum/= -big_split/=.
by apply eq_bigr=>i _; rewrite dotpPr scalerDl scalerA.
Qed.
HB.instance Definition _ := 
  GRing.isLinear.Build C UV 'Hom(V,U) *:%R (vec2lf) vec2lf_linear.

Lemma lf2vec_out u v : lf2vec UV [> u ; v <] = u ⊗ hermitian.conjv v.
Proof.
rewrite lf2vec.unlock [hermitian.conjv v](onb_vec eb) linear_sumr/=.
by apply eq_bigr=>i _; rewrite outpE tenvZl tenvZr conjv_dotr hermitian.conjv_eb.
Qed.

Lemma vec2lf_out u v : vec2lf (u ⊗ v : UV) = [> u ; hermitian.conjv v <].
Proof.
rewrite vec2lf.unlock {2}[u](onb_vec hermeb) [hermitian.conjv v](onb_vec eb).
rewrite pair_bigV/= linear_suml/=; apply eq_bigr=>i _.
rewrite linear_sumr/=; apply eq_bigr=>j _.
by rewrite tenv_dot outpZl outpZr scalerA conj_dotp conjv_dotl hermitian.conjv_eb.
Qed.

Lemma lf2vecK : cancel (lf2vec UV) (vec2lf).
Proof.
move=>f; rewrite [f](onb_lfun2 eb hermeb) pair_big/= !linear_sum/=.
by apply eq_bigr=>[[i j]] _; rewrite !linearZ/= lf2vec_out vec2lf_out conjvK.
Qed.

Lemma vec2lfK : cancel (vec2lf) (lf2vec UV).
Proof.
move=>u; rewrite [u](onb_vec (tenv_onbasis UV hermeb eb)) !linear_sum.
by apply eq_bigr=>[[i j]] _; rewrite !linearZ/= /tenv_fun/= vec2lf_out lf2vec_out conjvK.
Qed.

Definition vec2lf_inj := can_inj vec2lfK.
Definition lf2vec_inj := can_inj lf2vecK.

Lemma vec2lf_dot (u : UV) (v : V) (w : U) :
  [< w ; vec2lf u (conjv v) >] = [< w ⊗ v ; u >].
Proof.
rewrite [u](onb_vec (tenv_onbasis UV hermeb eb)) linear_sum/= sum_lfunE !dotp_sumr.
apply eq_bigr=>[[i j]] _.
rewrite linearZ/= lfunE/= /tenv_fun/= vec2lf_out outpE !dotpZr tenv_dot.
by rewrite conjv_dotl conjvK; congr (_ * _); rewrite mulrC.
Qed.

End Vectorization.

HB.lock
Definition schmidt_num (U V : chsType) (UV : U ⊗h V) (u : UV) :=
  \Rank (vec2lf u).

Lemma schmidt_numE (U V : chsType) (UV : U ⊗h V) (u : UV) : 
  schmidt_num u = \Rank (vec2lf u).
Proof. by rewrite schmidt_num.unlock. Qed.

Definition schmidt_numE_herm := @schmidt_numE.

Lemma schmidt_num_onbE (U V : chsType) (UV : U ⊗h V)
    (ou : 'ONB(U)) (ov : 'ONB(V)) (u : UV) :
  schmidt_num u = \Rank (\sum_i
    [< ou i.1 ⊗ ov i.2 ; u >] *: [> ou i.1 ; ov i.2 <]).
Proof.
have HC i j : [< conjv (ov i) ; conjv (ov j) >] = (i == j)%:R.
  by rewrite conjv_dotl conjvK onb_dot eq_sym.
pose ovC := ONB_Build HC (card_ord (dim V)).
pose M : 'M[C]_(dim U,dim V) := \matrix_(i,j) [< ou i ⊗ ov j ; u >].
have HG : (\sum_i [< ou i.1 ⊗ ov i.2 ; u >] *: [> ou i.1 ; ov i.2 <]) =
    @mx2h V U (change_onb eb ou *m M *m (change_onb eb ov)^*t).
  rewrite onb_operator_reconstruct pair_big/=.
  by apply eq_bigr=>[[i j]] _; rewrite /M mxE.
rewrite schmidt_numE (lfrank_onbE ovC ou) HG lfrankE mx2hK.
rewrite mxrank_mulmxUC ?change_onb_unitary// mxrank_mulUmx ?change_onb_unitary//.
congr (\rank _); apply/matrixP=>i j.
by rewrite !mxE /ovC -ONB_BuildE vec2lf_dot /M.
Qed.

HB.lock
Definition schmidt_d (U V : chsType) (UV : U ⊗h V) (u : UV) (i : 'I_(schmidt_num u)) :=
  csvdf_d (vec2lf u) (cast_ord (schmidt_numE u) i).
Arguments schmidt_d {U V UV} u i.

HB.lock
Definition schmidt_u (U V : chsType) (UV : U ⊗h V) (u : UV) (i : 'I_(schmidt_num u)) :=
  csvdf_v (vec2lf u) (cast_ord (schmidt_numE u) i).
Arguments schmidt_u {U V UV} u i.

HB.lock
Definition schmidt_v (U V : chsType) (UV : U ⊗h V) (u : UV) (i : 'I_(schmidt_num u)) :=
  hermitian.conjv (csvdf_u (vec2lf u) (cast_ord (schmidt_numE u) i)).
Arguments schmidt_v {U V UV} u i.

Section SchmidtDecomposition.
Variable (U V : chsType) (UV : U ⊗h V).

Lemma schmidt_dec (u : UV) : 
  u = \sum_i schmidt_d u i *: (schmidt_u u i ⊗ schmidt_v u i). 
Proof.
apply/vec2lf_inj; rewrite [LHS]csvdfE sumoutpE/=.
rewrite schmidt_d.unlock schmidt_u.unlock schmidt_v.unlock/=.
rewrite (reindex_cast_ord (esym (schmidt_numE u)))/= linear_sum/=.
apply eq_bigr=>i _.
by rewrite cast_ord_comp etrans_esymV cast_ord_id linearZ/= vec2lf_out conjvK.
Qed.

Lemma schmidt_d_gt0 (u : UV) i : 0 < schmidt_d u i.
Proof. by rewrite schmidt_d.unlock. Qed.
Lemma schmidt_d_pos (u : UV) i : schmidt_d u i \is Num.pos.
Proof. apply/schmidt_d_gt0. Qed.
Lemma schmidt_d_ge0 (u : UV) i : 0 <= schmidt_d u i.
Proof. by apply/ltW/schmidt_d_gt0. Qed.
Lemma schmidt_d_nneg (u : UV) i : schmidt_d u i \is Num.nneg.
Proof. apply/schmidt_d_ge0. Qed.
Lemma schmidt_d_neq0 (u : UV) i : schmidt_d u i != 0.
Proof. by move: (schmidt_d_gt0 i); rewrite lt_neqAle eq_sym=>/andP[]. Qed.
Lemma schmidt_d_eq0 (u : UV) i : schmidt_d u i == 0 = false.
Proof. by move: (schmidt_d_neq0 i)=>/negPf. Qed.

Lemma schmidt_u_onb (u : UV) i j :
  [< schmidt_u u i ; schmidt_u u j >] = (i == j)%:R.
Proof. by rewrite schmidt_u.unlock onb_dot (inj_eq (@cast_ord_inj _ _ _)). Qed.
Lemma schmidt_v_onb (u : UV) i j :
  [< schmidt_v u i ; schmidt_v u j >] = (i == j)%:R.
Proof.
by rewrite schmidt_v.unlock conjv_dotl conjvK 
  onb_dot (inj_eq (@cast_ord_inj _ _ _)) eq_sym.
Qed.
HB.instance Definition _ u :=
  isPONB.Build U 'I_(schmidt_num u) (schmidt_u u) (@schmidt_u_onb u).
HB.instance Definition _ u :=
  isPONB.Build V 'I_(schmidt_num u) (schmidt_v u) (@schmidt_v_onb u).
HB.instance Definition _ u i := 
  NormalState.copy (schmidt_u u i) ((schmidt_u u : 'PONB) i : 'NS).
HB.instance Definition _ u i := 
  NormalState.copy (schmidt_v u i) ((schmidt_v u : 'PONB) i : 'NS).

(* schmidt number is unique for any non-trivial schmidt decomposition *)
Lemma schmidt_num_unique (u : UV) (F : finType) (l : F -> C) 
  (f : 'PONB(F;U)) (g : 'PONB(F;V)) :
  (forall i, l i != 0) -> \sum_i l i *: (f i ⊗ g i) = u ->
    #|F| = schmidt_num u.
Proof.
move=>Pf /(f_equal (vec2lf))/(f_equal (fun x => \Rank x)).
rewrite linear_sum/=; under eq_bigr do rewrite linearZ/= vec2lf_out.
rewrite -sumoutpE/=; set ou := fun _ => _.
have Pou i j : [< ou i; ou j >] = (i == j)%:R.
  by rewrite /ou conjv_dotl conjvK onb_dot eq_sym.
by rewrite (PONB_BuildE Pou) sumoutp_rank_eq/= ?card_ord// schmidt_numE.
Qed.

End SchmidtDecomposition.

#[global] Hint Extern 0 (is_true (0 < schmidt_d _ _)) 
  => apply: schmidt_d_gt0 : core.
#[global] Hint Extern 0 (is_true (schmidt_d _ _ \is Num.pos))
  => apply: schmidt_d_pos : core.
#[global] Hint Extern 0 (is_true (0 <= schmidt_d _ _)) 
  => apply: schmidt_d_ge0 : core.
#[global] Hint Extern 0 (is_true (schmidt_d _ _ \is Num.nneg))
  => apply: schmidt_d_nneg : core.
#[global] Hint Extern 0 (is_true (schmidt_d _ _ != 0)) 
  => apply: schmidt_d_neq0 : core.

Section PurificationDefinition.
Variable (U V : hermitianType) (UV : U ⊗h V).

Definition purify (r : 'End(U)):=
  [qualify v : UV | ptracef2 [> v ; v <] == r].
Fact purify_key r : pred_key (purify r). Proof. by []. Qed.
Canonical purify_keyed r := KeyedQualifier (purify_key r).

Lemma purifyP r u :
  reflect (ptracef2 [> u ; u <] = r) (u \is purify r).
Proof. by rewrite qualifE; apply/(iffP eqP). Qed.

End PurificationDefinition.

Arguments purify {U V} UV r.

Section Purification.
Variable (U V : chsType) (UV : U ⊗h V).
Local Notation purify := (@purify U V UV).

Lemma purify_psd r u : u \is purify r -> r \is psdlf.
Proof.
move=>/purifyP<-; rewrite [u]schmidt_dec !linear_sum/=.
under eq_bigr do rewrite linear_suml linear_sum/=.
apply psdlf_sum=>i _; rewrite (bigD1 i)//= big1=>[j /negPf nj|];
rewrite linearZ/= linearZl/= scalerA linearZ/= -tenf_out ptracef2_tens outp_trlf onb_dot.
  by rewrite eq_sym nj scale0r scaler0.
rewrite eqxx scale1r addr0 -normCKC.
by apply: psdlfZ; [apply: exprn_ge0 | apply: outp_psd].
Qed.

Lemma purifyE r u : u \is purify r -> 
  r = sumoutp (fun i => (schmidt_d u i) ^+ 2) (schmidt_u u) (schmidt_u u).
Proof.
move=>/purifyP Pr.
rewrite -Pr {1 2}(schmidt_dec u) sumoutpE !linear_sum/=.
apply eq_bigr=>i _. 
rewrite linear_suml/= linear_sum (bigD1 i)//= big1 =>[j /negPf nj|];
rewrite outpZl outpZr scalerA linearZ/=  -tenf_out ptracef2_tens outp_trlf onb_dot.
  by rewrite eq_sym nj scale0r scaler0.
by rewrite -normCK eqxx scale1r addr0 ger0_norm.
Qed.

Lemma purify_rank r u : u \is purify r -> \Rank r = schmidt_num u.
Proof.
move=>/purifyE/(f_equal lfrank); rewrite sumoutp_rank_eq ?card_ord// =>i.
by rewrite gt_eqF// exprn_gt0.
Qed.

Lemma purify_free r u v :
  u \is purify r -> v \is purify r -> 
    exists (U : 'FU(V)), (\1 \⊗ U) u = v.
Proof.
move=>Pu Pv; move: (purify_rank Pu) (purify_rank Pv)=>Pu0 Pv0.
move: {+}Pu0 {+}Pv0 (purifyE Pu) (purifyE Pv).
rewrite -[\Rank r]card_ord -{1}[schmidt_num u]card_ord -{1}[schmidt_num v]card_ord.
move=>/esym Pu1 /esym Pv1.
rewrite -(sumoutp_cast Pu1) -(sumoutp_cast Pv1).
set a := castfun Pu1 (schmidt_d u); set uu := castfun _ (schmidt_u _) => Pu2.
set b := castfun Pv1 (schmidt_d v); set vv := castfun _ (schmidt_u _) => Pv2.
set ww := castfun Pu1 (schmidt_v u); set tt := castfun Pv1 (schmidt_v v).
pose Ut := \sum_i (a i.1) / (b i.2) * [< vv i.2 ; uu i.1 >] *: [> ww i.1 ; tt i.2 <]
           + \sum_i [> ponb_compl ww i ; ponb_compl tt i <].
have Ut_u : Ut \is unitarylf.
  apply/unitarylfP; rewrite /Ut adjfD adjf_sum comp_lfunDl !comp_lfunDr.
  rewrite -(sumoutp_compl tt) !sumoutpE !adjf_sum; f_equal; last first.
    rewrite !linear_suml/= big1 ?add0r=>[i _|].
      rewrite linear_sumr/= big1// =>j _; 
      by rewrite adj_outp linearZr/= outp_comp ponb_ortho_complV scale0r scaler0.
    apply eq_bigr=>i _; rewrite adj_outp linear_sumr/= (bigD1 i)//= big1=>[j/negPf nj|];
    by rewrite outp_comp onb_dot ?eqxx ?addr0// eq_sym nj scale0r.
  rewrite !linear_suml [in X in _ + X]big1/=.
    move=>i _; rewrite linear_sumr big1// =>k _ /=.
    by rewrite adjfZ linearZl/= adj_outp outp_comp ponb_ortho_compl scale0r scaler0.
  rewrite addr0 pair_bigV/= -/tt exchange_big/=; apply eq_bigr=>i _.
  transitivity (\sum_k (((b i)^* * b k)^-1 * [<vv k ; r (vv i) >]) *: [> tt i ;  tt k <]).
    under eq_bigr do rewrite pair_bigV/= exchange_big/= linear_sumr/=.
    rewrite exchange_big/=; apply eq_bigr=>j _.
    rewrite {9}Pu2 sumoutpE/= sum_lfunE linear_sumr/= mulr_sumr scaler_suml.
    apply eq_bigr=>k _; rewrite linear_sumr/= (bigD1 k)//= big1=>[l /negPf nl |];
    rewrite adjfZ adj_outp linearZl linearZr/= outp_comp onb_dot.
      by rewrite eq_sym nl scale0r !scaler0.
    rewrite eqxx scale1r addr0 rmorphM/= conj_dotp scalerA mulrACA.
    rewrite lfunE/= dotpZr [in RHS]mulrA; do 2 f_equal.
      rewrite rmorphM/= fmorphV mulrACA mulrC invfM; f_equal.
      by rewrite /a /castfun -normCKC ger0_norm.
    by rewrite outpE dotpZr mulrC.
  rewrite (bigD1 i)//= big1=>[j /negPf nj | ];
  rewrite {1}Pv2 sumoutp_apply dotpZr onb_dot.
    by rewrite nj !mulr0 scale0r.
  rewrite eqxx mulr1 addr0 -normCKC ger0_norm;
  by rewrite /b /castfun// mulVf// gt_eqF// exprn_gt0.
exists (UnitaryLf_Build Ut_u)^A.
have -> : u = \sum_i a i *: (uu i ⊗ ww i).
  rewrite (schmidt_dec u) /a /uu /ww /castfun/= (reindex_cast_ord Pu0)/=.
  apply eq_bigr=>i _; rewrite enum_rank_ord enum_val_ord !cast_ord_comp;
  by do ! f_equal; apply eq_irrelevance.
have -> : v = \sum_i b i *: (vv i ⊗ tt i).
  rewrite (schmidt_dec v) /b /vv /tt /castfun/= (reindex_cast_ord Pv0)/=.
  apply eq_bigr=>i _; rewrite enum_rank_ord enum_val_ord !cast_ord_comp;
  by do ! f_equal; apply eq_irrelevance.
have Pb i : b i *: vv i = \sum_j ((a j)^+2 / b i * [< uu j ; vv i >]) *: uu j.
  transitivity ((b i)^-1 *: (r (vv i))).
    by rewrite Pv2 sumoutp_apply scalerA /b /castfun expr2 mulrA mulVf// mul1r.
  rewrite {1}Pu2 sumoutpE sum_lfunE scaler_sumr; apply eq_bigr=>j _.
  by rewrite lfunE scalerA/= outpE scalerA [_^-1 * _]mulrC.
under [RHS]eq_bigr do rewrite -tenvZl Pb linear_suml/=.
rewrite exchange_big linear_sum/=; apply eq_bigr=>i _.
rewrite linearZ/= tenf_apply lfunE/= /Ut adjfD lfunE/= !adjf_sum !sum_lfunE.
rewrite [X in _ + X]big1 ?addr0=>[j _|].
  by rewrite adj_outp outpE ponb_ortho_complV scale0r.
rewrite pair_bigV/= (bigD1 i)//= [X in _ + X]big1=>[j/negPf nj|].
  by rewrite big1// =>k _; rewrite adjfZ adj_outp lfunE/= outpE onb_dot nj scale0r scaler0.
rewrite addr0 linear_sumr linear_sum/=; apply eq_bigr=>j _.
rewrite adjfZ adj_outp lfunE/= outpE ns_dot scale1r tenvZl tenvZr scalerA.
rewrite !rmorphM/= !mulrA conj_dotp; do 3 f_equal.
  by rewrite -normCK ger0_norm /a /castfun.
by rewrite conj_Creal// ger0_real// invr_ge0 /b /castfun.
Qed.

Lemma purify_existsP r : 
  (\Rank r <= dim V)%N -> r \is psdlf ->
    exists u, u \is purify r.
Proof.
move=>Pd Pr.
exists (\sum_i sqrtC (eigval r i) *: (eigvec r i ⊗ eb (widen_ord Pd i))).
apply/purifyP.
rewrite linear_suml linear_sum/= [RHS](eigE (PsdLf_Build Pr)) sumoutpE.
apply eq_bigr=>/= i _.
rewrite !linear_sum (bigD1 i)//= big1// =>[j /negPf nj|];
rewrite outpZl outpZr scalerA linearZ/= -tenf_out ptracef2_tens outp_trlf onb_dot.
  by rewrite (inj_eq (@widen_ord_inj _ _ Pd)) nj scale0r scaler0.
rewrite eqxx scale1r addr0 conj_Creal ?gtr0_real// ?sqrtC_gt0 ?eigval_psd//.
by rewrite -expr2 sqrtCK.
Qed.

End Purification.

Lemma purify_exists (U : chsType) (UU : U ⊗h U) (r : 'F+(U)) : 
  exists u, u \is purify UU r.
Proof. by apply/purify_existsP; [apply/ranklf_le_dom | apply/is_psdlf]. Qed.

Section CouplingDefinition.
Variable (U V : hermitianType) (UV : U ⊗h V).

Definition coupling (u : 'End(U)) (v : 'End(V)) :=
  [qualify r : 'End(UV) | (ptracef2 r == u) && (ptracef1 r == v)].
Fact coupling_key u v : pred_key (coupling u v). Proof. by []. Qed.
Canonical coupling_keyed u v := KeyedQualifier (coupling_key u v).

Lemma couplingP u v r :
  reflect (ptracef2 r = u /\ ptracef1 r = v) (r \is coupling u v).
Proof. by rewrite qualifE; apply/(iffP andP); move=>[/eqP + /eqP]. Qed.

End CouplingDefinition.

Arguments coupling {U V} UV u v.

Section Coupling.
Variable (U V : chsType) (UV : U ⊗h V).
Local Notation coupling := (@coupling U V UV).

Lemma coupling_trlf u v r :
  r \is coupling u v -> \Tr u = \Tr v.
Proof.
move=>/couplingP[]<-<-.
rewrite [r](onb_lfun2 (tenv_onbasis UV eb eb) (tenv_onbasis UV eb eb)).
rewrite pair_big/= !linear_sum/=; apply eq_bigr=>[[[a b][c d]]] _ /=.
rewrite !linearZ/=; f_equal.
by rewrite /tenv_fun/= ptracef2_outp ptracef1_outp !linearZ/= !outp_trlf mulrC.
Qed.

Lemma trlf_neq0_coupling u v :
  \Tr u != 0 -> \Tr u = \Tr v -> exists r, r \is coupling u v.
Proof.
move=>Pu Puv; exists ((\Tr u)^-1 *: (u \⊗ v)).
apply/couplingP; split.
  by rewrite linearZ/= ptracef2_tens scalerA -Puv mulVf// scale1r.
by rewrite linearZ/= ptracef1_tens scalerA mulVf// scale1r.
Qed.

End Coupling.

Section CouplingPositive.
Variable (U V : chsType) (UV : U ⊗ V).
Local Notation coupling := (@coupling U V UV).

Lemma trlf_coupling (u v : 'F+) :
  \Tr u = \Tr v -> exists r : 'F+(UV), r%:VF \is coupling u v.
Proof.
have [/eqP Pu|] := boolP (\Tr u == 0).
  move: (conj (psdf_ge0 u) Pu)=>/trlf0_eq0/eqP{2}->.
  rewrite Pu=>/esym Pv; move: (conj (psdf_ge0 v) Pv)=>/trlf0_eq0/eqP->.
  by exists 0%:VF; apply/couplingP; rewrite !linear0.
move=>Pu Puv; pose r := ((\Tr u)^-1 *: (u \⊗ v : 'End(UV))).
have Pr : r \is psdlf by apply/psdlfZ; rewrite ?is_psdlf// invr_ge0 psdf_trlf.
exists (PsdLf_Build Pr); apply/couplingP; split.
  by rewrite linearZ/= ptracef2_tens scalerA -Puv mulVf// scale1r.
by rewrite linearZ/= ptracef1_tens scalerA mulVf// scale1r.
Qed.

End CouplingPositive.