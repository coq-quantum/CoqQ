From HB Require Import structures.
From mathcomp Require Import all_ssreflect fingroup perm all_algebra spectral
  interval_inference sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.real_closed Require Import mxtens.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.analysis Require Import topology normedtype sequences exp.
Require Import mcextra mcaextra notation hermitian cpo mxpred extnum ctopology
  svd mxnorm hermitian tensor2 lfpred purification superop.
Import Order.TTheory GRing.Theory Num.Theory Num.Def MxLownerOrder.
Import VectorInternalTheory.

(******************************************************************************)
(*                 Fundamental Concepts for Quantum Framework                 *)
(* This file gives most of the mathematical objects of quantum computation    *)
(* based on linear function representation, that is, all the things are       *)
(* defined and represented by linear maps 'Hom                                *)
(* -------------------------------------------------------------------------- *)
(* Linear function properties and subtypes. U and V are chsType.              *)
(*                   \Tr f := trace of f                                      *)
(*                 \Rank f := rank of f                                       *)
(*                    f^⟂ := complement of f, i.e., \1 - f                    *)
(* Predicates on 'End(U) / Structure notation                                 *)
(*     normallf   'FN      := Normal, i.e., f \o f^A = f^A \o f               *)
(*     hermlf     'FH      := Hermitian, i.e., f^A = f                        *)
(*     psdlf      'F+      := positive-semidefinite                           *)
(*     obslf      'FO      := observable, psdlf and f ⊑ \1                    *)
(*     denlf      'FD      := partial density operator, psdlf and \Tr f <= 1  *)
(*     den1lf     'FD1     := density operator, psdlf and \Tr f = 1           *)
(*     projlf     'FP      := projection, f \o f = f & f^A = f                *)
(*     proj1lf    'FP1     := rank 1 projection, projlf & \Rank f = 1         *)
(*     unitarylf  'FU      := unitary, f^A \o f = \1                          *)
(* Predicates on 'Hom(U,V) / Structure notation                               *)
(*     isolf      'FI      := isometry, f^A \o f = \1                         *)
(*     gisolf     'FGI     := global isometry, f^A \o f = \1 & f \o f^A = \1  *)
(*                                                                            *)
(*    normalfType U , 'FH(U)  == interface type for normal lfun               *)
(*                               The HB class is NormalLf                     *)
(*      hermfType U , 'FH(U)  == interface type for hermitian lfun            *)
(*                               The HB class is HermLf                       *)
(*       psdfType U , 'F+(U)  == interface type for positive-semidefinite lfun*)
(*                               The HB class is PsdLf                        *)
(*       obsfType U , 'FO(U)  == interface type for observable lfun           *)
(*                               The HB class is ObsLf                        *)
(*       denfType U , 'FD(U)  == interface type for partial density operator  *)
(*                               The HB class is DenLf                        *)
(*      den1fType U , 'FD1(U) == interface type for density operator          *)
(*                               The HB class is Den1Lf                       *)
(*      projfType U , 'FP(U)  == interface type for projection lfun           *)
(*                               The HB class is ProjLf                       *)
(*     proj1fType U , 'FP1(U) == interface type for rank 1 projection lfun    *)
(*                               The HB class is Proj1Lf                      *)
(*   isofType U V , 'FI(U,V)  == interface type for isometry lfun             *)
(*                               The HB class is IsoLf                        *)
(*  gisofType U V , 'FGI(U,V) == interface type for global isometry lfun      *)
(*                               The HB class is GisoLf                       *)
(*                                                                            *)
(* All above interface type are declared as                                   *)
(* subtype of 'End(U) or 'Hom(U,V) instead of their hierarchy                 *)
(* -------------------------------------------------------------------------- *)
(* super-operators: linear function from 'End(U) -> 'End(V).                  *)
(*                'SO(U,V) := type of super-operator ; coercion to 'Hom       *)
(*                     \:1 := identity super-operator (= \1)                  *)
(*                  E :o F := composition of super-operator                   *)
(*                            (E :o F)(x) = E(F(x))                           *)
(*                  E o: F := composition of super-operator                   *)
(*                            (E o: F)(x) = F(E(x))                           *)
(*               krausso f := with (f : F -> 'Hom(U,V))                       *)
(*                            build super-operator E s.t.                     *)
(*                            E x = \sum_i (f i) \o x \o (f i)^A              *)
(*                formso f := with (f : 'Hom(U,V))                            *)
(*                            build super-operator E s.t.                     *)
(*                            E x = f \o x \o f^A                             *)
(*               ifso f br := with (f : F -> 'Hom(U,V))                       *)
(*                                 (br : forall i : F, 'SO(V,W))              *)
(*                            build super-operator E s.t.                     *)
(*                            E x = \sum_i (br i) ((f i) \o x \o (f i)^A)     *)
(*                dualso E := build super-operator E^*o s.t.                  *)
(*                            \Tr (E x \o A) = \Tr (x \o (E^*o A))            *)
(*                            via choi matrix                                 *)
(*    whileso_iter M b D n := with (M : bool -> 'End(U)) (b : bool)           *)
(*                                 (D : 'SO(U)) (n : nat)                     *)
(*                            nth iteration of                                *)
(*                                ifso M (fun i => if i==b then D else 0)     *)
(*           whileso M b D := lim (whileso_iter M b D)                        *)
(*                            limit exists if trace_nincr M & D is CPTN       *)
(*   Theory between super-operator and choi matrix.                           *)
(*               so2choi E := choi matrix of super-operator E                 *)
(*               choi2so M := super-operator build from choi matrix M         *)
(*                            so2choi (choi2so M) = M                         *)
(*                            choi2so (so2choi E) = E                         *)
(*               krausop E := build the kraus operator of E                   *)
(*                            krausso (krausop E) = E if E is cpmap           *)
(* -------------------------------------------------------------------------- *)
(* Provide U V W : chsType, F : finType                                       *)
(*                                                                            *)
(*           trace_nincr f := with (f : F -> 'Hom(U,V))                       *)
(*                            trace nonincreasing, i.e.,                      *)
(*                            \sum_i ((f i)^A \o (f i)) ⊑ \1)%VF              *)
(*           trace_presv f := with (f : F -> 'Hom(U,V))                       *)
(*                            trace preserving, i.e.,                         *)
(*                            (\sum_i ((f i)^A \o (f i)) == \1)%VF            *)
(*                 cpmap E == so2choi is psdmx                                *)
(*                            E is completely positive                        *)
(*                 tnmap E == E is trace-nonincreasing, i.e.,                 *)
(*                            \Tr (E x) <= \Tr x provided 0 <= x (psdlf)      *)
(*                 tpmap E == E is trace-preserving, i.e.,                    *)
(*                            \Tr (E x) = \Tr x                               *)
(*                  cptn E == so2choi is psdmx && ptrace (so2choi ⊑ 1%:M)     *)
(*                         == cpmap E & tnmap E                               *)
(*                            E is completely positive and trace nonincreaing *)
(*                            i.e., E is CPTN                                 *)
(*                  cptp E == so2choi is psdmx && ptrace (so2choi = 1%:M)     *)
(*                         == cpmap E & tpmap E                               *)
(*                            E is completely positive and trace perserving   *)
(*                            i.e., E is CPTP                                 *)
(* -------------------------------------------------------------------------- *)
(*             'PONB(F; U) := interface type of ponbasis function f : F -> U  *)
(*                            The HB class is PONB                            *)
(*                            parital orthnormal basis, i.e.,                 *)
(*                            forall i j : F, [< f i ; f j >] = (i == j)      *)
(*              'ONB(F; U) := interface type of onbasis function f : F -> U   *)
(*                            The HB class is ONB                             *)
(*                            orthonormal basis, i.e., #|F| = dim U and       *)
(*                            forall i j : F, [< f i ; f j >] = (i == j)      *)
(*                  'PS(U) := interface type of partial state                 *)
(*                            The HB class is PartialState                    *)
(*                            [< v ; v >] <= 1, i.e., `|v| <= 1               *)
(*                  'NS(U) := interface type of normalized state              *)
(*                            The HB class is NormalState                     *)
(*                            [< v ; v >] = 1, i.e., `|v| = 1                 *)
(*             'TN(F; U,V) := interface type of trace-nonincreasing function  *)
(*                            f : F -> 'Hom(U,V), trace_nincr f               *)
(*                            The HB class is TraceNincr                      *)
(*             'QM(F; U,V) := interface type of trace-perserving function     *)
(*                            f : F -> 'Hom(U,V), trace_presv f               *)
(*                            such function also is considered as quantum     *)
(*                            measurement, i.e., POVM                         *)
(*                            The HB class is QMeasure                        *)
(*                'CP(U,V) := interface type of completely positive           *)
(*                            super-operator, i.e., cpmap                     *)
(*                            The HB class is CPMap                           *)
(*                'QO(U,V) := interface type of quantum operation, i.e.,      *)
(*                            completely positive and trace nonincreaing,     *)
(*                            cptn, i.e., cpmap & tnmap                       *)
(*                            The HB class is QOperation                      *)
(*                'QC(U,V) := interface type of quantum channel, i.e.,        *)
(*                            completely positive and trace perservingl       *)
(*                            cptp, i.e., cpmap & tpmap                       *)
(*                            The HB class is QChannel                        *)
(* -------------------------------------------------------------------------- *)
(* Topology / Vector Order                                                    *)
(*   U, 'Hom(U,V), 'SO(U,V) :   normedVectType, CompleteNormedModule           *)
(*                        U :   hnorm (induced by inner product)              *)
(*                'Hom(U,V) :   trace norm                                    *)
(*                 'SO(U,V) :   induced trace norm, i.e., sup (`|E x| / `|x|) *)
(*                    f ⊑ g := (g - f) \is psdlf                              *)
(*                    E ⊑ F := (F - E) \is cpmap                              *)
(*   'FD(U), 'FO(U), 'QO(U) :  forms CPO (complete partial order)             *)
(* -------------------------------------------------------------------------- *)
(* Others:                                                                    *)
(*     Ranking function : define for total correctness of program             *)
(*     Provide a lot of Canonical Structure, e.g.,                            *)
(*         \1 is canonical to 'FH 'F+ 'FU 'FO 'FP                             *)
(*         and can apply theory of these structures to \1 directly            *)
(******************************************************************************)

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope fset_scope.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Notation C := hermitian.C.
Local Notation R := hermitian.R.

(* Compatibility results for the original quantum import path.  The
   structures, coordinates, predicates and superoperators are shared with
   the newer modules exported above. *)
Lemma lftrace_baseE (H : chsType) (f : 'End(H)) :
  \Tr f = \sum_i [< eb i ; f (eb i) >].
Proof. by rewrite lftrace.unlock. Qed.

Lemma dotp_ebl (H: chsType) (u: H) i : [< eb i; u >] = ((h2c u) i 0).
Proof.
by rewrite (dec_eb u) dotp_mulmx h2c_eb adjmx_delta delta_mx_mulEr eqxx mul1r.
Qed.

Lemma dotp_ebr (H: chsType) (u: H) i : [< u; eb i >] = ((h2c u) i 0)^*.
Proof. by rewrite -conj_dotp dotp_ebl. Qed.

Lemma intro_eb (H G: chsType) (f g: 'Hom(H,G)) : 
  (forall i, f (eb i) = g (eb i)) <-> f = g.
Proof.
split=>[P|->//]; apply/lfunP=>u; rewrite (dec_eb u) !linear_sum/=.
by apply eq_bigr=>i _; rewrite !linearZ/= P.
Qed.

Lemma eb_out (H G: chsType) i j : 
  [> eb i ; eb j <] = mx2h (delta_mx i j) :> 'Hom(H,G).
Proof.
by apply/intro_eb=>k; rewrite outpE eb_dot applyfh mx2hK 
  h2c_eb mul_delta_mx_cond -[in RHS]scaler_nat linearZ/= c2h_eb.
Qed.

Lemma sumeb_out (H: chsType) : \sum_i [> eb i; eb i <] = \1%VF :> 'End(H).
Proof.
apply/h2mx_inj; rewrite h2mx1 mx1_sum_delta linear_sum;
by under eq_bigr do rewrite eb_out/= mx2hK.
Qed.

Definition delta_lf (H G: chsType) i j : 'Hom(H,G) := [> eb i; eb j <].

Lemma delta_lfE (H G: chsType) i j :
  (delta_lf i j : 'Hom(H,G)) = mx2h (delta_mx i j).
Proof. exact: eb_out. Qed.

Lemma delta_lf_eb (H G: chsType) i j k :
  (delta_lf i j : 'Hom(H,G)) (eb k) = (k == j)%:R *: eb i.
Proof. by rewrite /delta_lf outpE eb_dot eq_sym. Qed.

Lemma comp_delta_lf_cond (H G W: chsType) i j k l :
  ((delta_lf i j : 'Hom(G,W)) \o
   (delta_lf k l : 'Hom(H,G)) = (j == k)%:R *: delta_lf i l)%VF.
Proof. by rewrite /delta_lf outp_comp eb_dot. Qed.

Lemma comp_delta_lf (H G W: chsType) i j k :
  ((delta_lf i j : 'Hom(G,W)) \o (delta_lf j k : 'Hom(H,G)) = delta_lf i k)%VF.
Proof. by rewrite comp_delta_lf_cond eqxx scale1r. Qed.

Lemma trlf_deltar (H G: chsType) (f: 'Hom(H,G)) i j :
  \Tr (f \o delta_lf i j) = [< eb j; f (eb i) >].
Proof.
rewrite lftrace_baseE (bigD1 j)// big1/=.
by move=>k /negPf nkj; rewrite lfunE/= delta_lf_eb nkj scale0r !linear0.
by rewrite lfunE/= delta_lf_eb eqxx scale1r addr0.
Qed.

Lemma lfun_sum_delta (H G: chsType) (f: 'Hom(H,G)) :
  f = \sum_j\sum_i [< eb i; f (eb j) >] *: delta_lf i j.
Proof.
apply/h2mx_inj. rewrite [LHS]matrix_sum_delta linear_sum exchange_big/=.
apply eq_bigr=>i _; rewrite linear_sum; apply eq_bigr=>j _.
by rewrite linearZ/= delta_lfE mx2hK h2mx_dec.
Qed.

Lemma ranklf_BIr {U V W : chsType} (A : 'Hom(U,V)) (B : 'Hom(W,U)) :
  B \is gisolf -> \Rank (A \o B) = \Rank A.
Proof. by move=>/gisolf_isov; exact: ranklf_Ir. Qed.

Section PONBColumnCompatibility.
Variable (H : chsType) (F : finType) (f : 'PONB(F;H)).
Lemma ponb2mx_col i : col i (ponb2mx f) =
  (\col_j coord (vonbasis {: H}) j (f (enum_val i))).
Proof. by apply/matrixP=>j k; rewrite !mxE. Qed.
Lemma ponb2mx_colV i :
  (\col_j coord (vonbasis {: H}) j (f i)) = col (enum_rank i) (ponb2mx f).
Proof. by rewrite ponb2mx_col enum_rankK. Qed.
End PONBColumnCompatibility.
Section ONBTheory.
Variable (H : chsType) (F : finType) (f : 'ONB(F;H)).


Local Notation "'''' i" := (cast_ord (@onb_card _ _ f) (enum_rank i)) (at level 2).
Definition onb2eb : 'End(H) := \sum_i [> eb ''i ; f i <].
Definition eb2onb : 'End(H) := \sum_i [> f i ; eb ''i <].

Lemma onb2eb_adj : onb2eb^A = eb2onb.
Proof. by rewrite /onb2eb /eb2onb raddf_sum/=; under eq_bigr do rewrite adj_outp. Qed.
Lemma eb2onb_adj : eb2onb^A = onb2eb.
Proof. by rewrite -onb2eb_adj adjfK. Qed.

Lemma onb2eb_unitary : onb2eb \is unitarylf.
Proof.
apply/unitarylfPV; rewrite onb2eb_adj /onb2eb /eb2onb linear_sumr/=.
rewrite [LHS](eq_bigr (fun i=>[> eb ''i; eb ''i <])).
by move=>i _; rewrite linear_sumlz/= (bigD1 i)//= big1=>[j/negPf nj|];
rewrite outp_comp onb_dot ?nj ?scale0r// eqxx scale1r addr0.
symmetry; rewrite -sumeb_out; apply: reindex; apply bij_ord_enum.
Qed.

End ONBTheory.

Lemma so_ebP (U V : chsType) (E F : 'SO(U,V)) :
  (forall i j, E [> eb i ; eb j <] = F [> eb i ; eb j <]) <-> E = F.
Proof. split=>[P|->//]; apply/(so_onbP eb)=>i j; exact: P. Qed.
Definition krausso_fun (U V : hermitianType) (F : finType)
  (f : F -> 'Hom(U,V)) := @opsum_fun U V F f f.
Lemma krausso_fun_is_linear (U V : hermitianType) (F : finType)
  (f : F -> 'Hom(U,V)) : linear (krausso_fun f).
Proof. exact: opsum_fun_is_linear. Qed.
Definition dualso_krausso := @dualso_kraus.
Definition dualso_formso := @dualso_form.
Definition eb_trlf := @lftrace_baseE.
Definition lftrace1 := @hermitian.lftrace1.
Definition ponb_dot := @onb_dot.
Definition eb_card (H : chsType) := @onb_card H 'I_(dim H) (@eb H).

(* Old operator-norm names denote the single Schatten operator norm. *)
Definition i2fnorm0_eq0 := @opfnorm0_eq0.
Definition i2fnorm_triangle := @opfnorm_triangle.
Definition i2fnormZ := @opfnormZ.
Definition i2fnorm_adj := @opfnorm_adj.
Definition i2fnorm_conj := @opfnorm_conj.
Definition i2fnorm_tr := @opfnorm_tr.
Definition i2fnormM := @opfnormM.
Definition i2fnormUl := @opfnormUl.
Definition i2fnormUr := @opfnormUr.
Definition bound1lf_i2fnormE := @bound1lf_opfnormE.
Definition bound1f_i2fnorm := @opfnorm_bound1f.
Definition i2fnorm_iso := @opfnorm_iso.
Definition i2fnorm_isof := @opfnorm_isof.
Definition i2fnorm_unitary := @opfnorm_unitary.
Definition i2fnorm1 := @opfnorm1.
Definition i2fnormP := @opfnormP.
Definition isofEr_le1 := @isofM_le1.
Lemma i2fnorm_trfnorm (U V : chsType) (f : 'Hom(U,V)) :
  i2fnorm f <= `|f|.
Proof. rewrite trfnormE; exact: opfnorm_le_trf. Qed.
Definition opfnorm_trfnorm := @i2fnorm_trfnorm.
Lemma gisofA_dot (U V : chsType) (f : 'FGI(U,V)) u :
  [< f^A u ; f^A u >] = [< u ; u >].
Proof. exact: isof_dot. Qed.
Lemma trfnorm_gisof (U V : chsType) (f : 'FGI(U,V)) :
  `|f%:VF| = (dim V)%:R.
Proof. rewrite trfnormE; exact: trfnorm_isovf. Qed.
Lemma trlf_trfnorm (U : chsType) (f : 'End(U)) : `|\Tr f| <= `|f|.
Proof. rewrite trfnormE; exact: trfnorm_ge_trlf. Qed.
Lemma psd_trfnorm (U : chsType) (f : 'End(U)) :
  f \is psdlf -> `|f| = \Tr f.
Proof. rewrite trfnormE; exact: trfnorm_psd. Qed.

Section LfunNormExtra.
Variable (U : chsType).


Definition chs_default_vect : U := eb (cast_ord dim_proper_cast ord0).

Definition trfnorm_set (f : 'End(U)) : set C := [set x | exists g : 'End(U), i2fnorm g = 1 /\ `|\Tr (f \o g) | = x].

Lemma trfnorm_set_has_sup f : has_sup (trfnorm_set f).
Proof. split.
exists (`|\Tr (f \o \1) |).
by exists \1; split=>//; rewrite i2fnorm1 .
exists `|f|=>?[x [Px <-]]; apply/(le_trans (trlf_trfnorm _))/(le_trans (trfnormMl _ _)).
by rewrite Px mulr1.
Qed.

Lemma trfnorm_csup (f : 'End(U)) : `|f| = csup (trfnorm_set f).
Proof.
apply/le_anti/andP; split.
apply/(csup_upper_bound (trfnorm_set_has_sup _)).
move: (svdsE (h2mx f))=>Pf.
exists (mx2h ((svd_v (h2mx f)) *m (svd_u (h2mx f))^*t)); split.
apply: i2fnorm_unitary; rewrite qualifE mx2hK trmxC_unitary; apply/mul_unitarymx;
by rewrite ?trmxC_unitary svd_pE.
rewrite !lftrace_ebE{2}/Num.norm/=schfnorm.unlock h2mx_comp mx2hK {1 4}Pf.
rewrite trnormUr; first by rewrite trmxC_unitary svd_pE.
rewrite trnormUl ?svd_pE// mulmxA mulmxKtV// ?svd_pE//.
rewrite -mulmxA mxtrace_mulC mulmxKtV// ?svd_pE//.
rewrite psdmx_trnorm ?ger0_norm//.
apply/diagmx_nnegmx_psd/svd_diag_nneg/svds_d_svd_diag.
by rewrite mxtrace_diag sumr_ge0//==>i _; apply/svd_diag_ge0/svds_d_svd_diag.
apply/(csup_least_ubound (trfnorm_set_has_sup _))=>e[x [Px <-]].
by apply/(le_trans (trlf_trfnorm _))/(le_trans (trfnormMl _ _)); rewrite Px mulr1.
Qed.

Lemma trfnorm_add (f g : 'End(U)) : 0%:VF ⊑ f -> 0%:VF ⊑ g ->
  `|f + g| = `|f| + `|g|.
Proof.
move=>P1 P2; rewrite !psd_trfnorm ?psdlfE ?linearD=>[|||//].
rewrite -(addr0 0) levD=>[||//].
1,3: apply/P1. all: apply/P2.
Qed.


End LfunNormExtra.

Arguments chs_default_vect {U}.

Section SOTraceNorm.
Variable (U V: chsType).

(* arbitrary norm, just used for normed space *)
Local Notation F := 'SO(U,V).
Definition trsfnorm (f: F) := \tr| f2mx (so_val f) |.

Lemma trsfnorm0_eq0 (f: F) : trsfnorm f = 0 -> f = 0.
Proof. by move/trnorm0_eq0=>P1; apply/val_inj/f2mx_inj; rewrite P1/= soK linear0. Qed.

Lemma trsfnorm_triangle (f g: F) : trsfnorm (f + g) <= trsfnorm f + trsfnorm g.
Proof. by rewrite /trsfnorm soK !linearD/=; exact: trnorm_triangle. Qed.

Lemma trsfnormZ (a: C) (f: F) : trsfnorm (a *: f) = `|a| * trsfnorm f.
Proof. by rewrite /trsfnorm soK !linearZ/=; exact: trnormZ. Qed.

HB.instance Definition _ := isVNorm.Build C F trsfnorm
  trsfnorm_triangle trsfnorm0_eq0 trsfnormZ.

Lemma trsfnormMn (f: F) n : trsfnorm (f *+ n) = trsfnorm f *+ n.
Proof. exact: normvMn. Qed.

Lemma trsfnormN (f: F) : trsfnorm (- f) = trsfnorm f.
Proof. exact: normvN. Qed.

Lemma trnorm_map m n p q (f : 'M[C]_(m,n) -> 'M[C]_(p,q)) :
  linear f -> bijective f -> exists c : C, c > 0 /\ (forall x, \tr| f x | <= c * \tr| x |).
Proof.
move=>lf [g fK gK]; move: (linearlfE lf)=>Pf; set Lf := GRing.Linear.Pack _ in Pf.
move: (@can2_linear _ _ _ Lf)=>/=/(_ g fK gK) lg.
pose mn x := \tr| f x |.
have meq0 : forall x, mn x = 0 -> x = 0.
  by move=>x/normv0_eq0; rewrite -{2}(fK x)/==>->; rewrite (linearlfE lg) linear0.
have mtrg : forall x y, mn (x + y) <= mn x + mn y.
  by move=>x y; rewrite /mn (linearlfE lf) linearD lev_normD.
have mZ : forall (a: C) (x : 'M_(m,n)), mn (a *: x) = `|a| * mn x.
  by move=>a x; rewrite /mn (linearlfE lf) linearZ normvZ.
pose mvn := VNorm.Pack (VNorm.Class (isVNorm.Build C 'M[C]_(m,n) mn mtrg meq0 mZ)).
move: (cmnorm_bounded mvn (@trnorm _ _))=>[c /= cgt0 Pml].
exists c=>//.
Qed.

Lemma sobounded_apply_trsfnorm :
  exists c, (c > 0 /\ forall (f : 'SO(U,V)) x, `|f x| <= c * (trsfnorm f) * `|x|).
Proof.
rewrite /normr/= schfnorm.unlock /trsfnorm.
set f1 := (h2mx \o @r2v _ 'End(V))%FUN.
have lf1 : linear f1 by move=>a b c; rewrite /f1 linearP.
have bf1 : bijective f1.
by exists (@v2r _ 'End(V) \o mx2h)%FUN;
move=>x/=; rewrite /f1/= ?h2mxK ?r2vK// v2rK mx2hK.
move: (trnorm_map lf1 bf1)=>[c1 [c1gt0 Pc1]].
set f2 := (@v2r _ 'End(U) \o mx2h)%FUN.
have lf2 : linear f2 by move=>a b c; rewrite /f2 linearP.
have bf2 : bijective f2.
by exists (h2mx \o @r2v _ 'End(U))%FUN;
move=>x/=; rewrite /f2/= ?v2rK ?mx2hK// h2mxK r2vK.
move: (trnorm_map lf2 bf2)=>[c2 [c2gt0 Pc2]].
have c12gt0 : (c1 * c2 > 0) by apply mulr_gt0.
exists (c1 * c2); split=>// f x.
rewrite /fun_of_superof [in so_val f x]unlock/=.
apply: (le_trans (Pc1 _)). rewrite -!mulrA ler_pM2l// -trnorm_adjmx adjmxM.
apply: (le_trans (trnormMl _ _)).
rewrite trnorm_adjmx i2norm_adjmx [X in _ <= X]mulrC -mulrA.
apply ler_wpM2l. apply/trnorm_ge0. apply: (le_trans (i2norm_trnorm _)).
by move: (Pc2 (h2mx x)); rewrite /f2/= h2mxK mulrC.
Qed.

End SOTraceNorm.


(* https://arxiv.org/pdf/quant-ph/0411077.pdf *)
(* Remark: currently we only use it for CP map, so we choice induced trace norm *)
(* Note that, `|Phi| = `|Phi|^H = `|Phi|_diamond for CP map Phi *)
(* so we can change it to `|Phi|^H or `|Phi|_diamond *)
Section InducedTraceNorm.
Variable (U V : chsType).
Implicit Type (f g : 'SO(U,V)).

Definition itnorm_set f : set C := 
    [set x : C | exists y, `|y| = 1 /\ x = `|f y|].
Definition itnorm_set_ns f : set C :=
    [set x : C | exists v : U, `|v| = 1 /\ x = `|f [> v ; v <]|].
Definition itnorm_set_psd f : set C :=
    [set x : C | exists y : 'End(U), y \is psdlf /\ `|y| = 1 /\ x = `|f y|].

Let u1 : U := eb (cast_ord dim_proper_cast ord0).
#[local] Lemma u1_norm : `| [> u1; u1 <] | = 1.
Proof. by rewrite trfnormE outp_norm ns_norm expr1n. Qed.
Local Hint Resolve u1_norm : core.
#[local] Lemma u1_psd : [> u1; u1 <] \is psdlf.
Proof. apply: outp_psd. Qed.
Local Hint Resolve u1_psd : core.

Lemma itnorm_set_has_sup f : has_sup (itnorm_set f).
Proof.
split. exists (`|f  [> u1; u1 <] |).
rewrite/itnorm_set/=; exists [> u1; u1 <]; do ! split=>//.
move: (sobounded_apply_trsfnorm U V)=>[c [cgt0 /(_ f) Pc]].
exists (c * trsfnorm f)=>e; rewrite/itnorm_set/==>[[x []Px ->]].
by apply: (le_trans (Pc x)); rewrite Px mulr1.
Qed.

Lemma itnorm_set_psd_sub_itnorm_set f : 
  (itnorm_set_psd f `<=` itnorm_set f)%classic.
Proof. by move=>x[v [_ [Pv ->]]]; exists v; split. Qed.

Lemma itnorm_set_ns_sub_itnorm_set_psd f : 
  (itnorm_set_ns f `<=` itnorm_set_psd f)%classic.
Proof.
move=>x[v [Pv ->]]; exists [> v ; v <]; split; first by apply/is_psdlf.
by rewrite trfnormE outp_norm Pv expr1n.
Qed.

Lemma itnorm_set_ns_has_sup f : has_sup (itnorm_set_ns f).
Proof.
split; last first.
move: (itnorm_set_has_sup f)=>[] _ [e Pe]; exists e=>x Px; 
by apply/Pe/itnorm_set_psd_sub_itnorm_set/itnorm_set_ns_sub_itnorm_set_psd.
exists (`|f [> chs_default_vect ; chs_default_vect <]|).
by exists chs_default_vect; rewrite ns_norm.
Qed.

Lemma itnorm_set_psd_has_sup f : has_sup (itnorm_set_psd f).
Proof.
split; last first.
move: (itnorm_set_has_sup f)=>[] _ [e Pe]; exists e=>x Px; 
by apply/Pe/itnorm_set_psd_sub_itnorm_set.
apply: (subset_nonempty (@itnorm_set_ns_sub_itnorm_set_psd f)).
by move: (itnorm_set_ns_has_sup f)=>[].
Qed.

Definition itnorm f := csup (itnorm_set f).

#[local] Lemma itnormPB f (x : 'End(U)) : `|f x| <= itnorm f * `|x|.
Proof.
case E: (x == 0); first by move: E=>/eqP->; rewrite !linear0 !normr0 mulr0.
move: E=>/eqP/eqP Py; rewrite mulrC -ler_pdivrMl ?normr_gt0// mulrC.
apply: (csup_upper_bound (itnorm_set_has_sup f)); exists (`|x|^-1 *: x); split;
by rewrite /normr/= ?normvZV// linearZ/= normvZ/=
  ger0_norm ?invr_ge0 ?normv_ge0// mulrC.
Qed.

#[local] Lemma itnorm0 : itnorm 0 = 0.
Proof.
apply/le_anti/andP; split.
apply: (csup_least_ubound (itnorm_set_has_sup _))=>x[]/= y[] _ ->.
by rewrite soE normr0.
apply: (csup_upper_bound (itnorm_set_has_sup _)).
by exists [> u1; u1 <]; rewrite soE normr0 u1_norm.
Qed.

Lemma itnorm0_eq0 f : itnorm f = 0 -> f = 0.
Proof.
move=>Pf; apply/superopP=>/=y; rewrite soE.
by move: (itnormPB f y); rewrite Pf mul0r normr_le0=>/eqP.
Qed.

Lemma itnorm_triangle f g : itnorm (f + g) <= itnorm f + itnorm g.
Proof.
apply: (csup_least_ubound (itnorm_set_has_sup _))=>x[]/= y[]Py ->.
rewrite soE; apply/(le_trans (ler_normD _ _))/lerD; 
by apply/(le_trans (@itnormPB _ _)); rewrite Py mulr1.
Qed.

Lemma itnormZ (a: C) f : itnorm (a *: f) = `|a| * itnorm f.
Proof.
apply/le_anti/andP; split.
apply: (csup_least_ubound (itnorm_set_has_sup _))=>x[]/= y[]Py ->.
rewrite soE {1}/Num.norm/= trfnormZ ler_wpM2l// -[itnorm f]mulr1 -Py;
apply/itnormPB.
case E: (a == 0); first by move: E=>/eqP->;
rewrite scale0r itnorm0 normr0 mul0r.
move: E=>/eqP/eqP=>E; rewrite -ler_pdivlMl ?normr_gt0//.
apply: (csup_least_ubound (itnorm_set_has_sup _))=>x[]/= y[]Py ->.
rewrite ler_pdivlMl ?normr_gt0//.
apply: (csup_upper_bound (itnorm_set_has_sup _)).
by exists y; split=>//; rewrite soE /normr/= normvZ/=.
Qed.

HB.instance Definition _ := isVNorm.Build C 'SO(U,V) 
  itnorm itnorm_triangle itnorm0_eq0 itnormZ.

Lemma itnormMn f n : itnorm (f *+ n) = itnorm f *+ n.
Proof. exact: normvMn. Qed.

Lemma itnormN f : itnorm (- f) = itnorm f.
Proof. exact: normvN. Qed.

HB.instance Definition _ := @Num.Zmodule_isNormed.Build C 'SO(U,V) 
  itnorm itnorm_triangle itnorm0_eq0 itnormMn itnormN.

Lemma itnormE f : itnorm f = `|f|. Proof. by []. Qed.

Lemma itnormP f x : `|f x| <= `|f| * `|x|. Proof. exact: itnormPB. Qed.
Lemma itnormPD f x : `|f x| / `|x| <= `|f|.
Proof.
case E: (x == 0); first by move: E=>/eqP->; rewrite normr0 invr0 mulr0.
rewrite ler_pdivrMr ?normr_gt0 ?E//; exact: itnormP.
Qed.

Lemma itnorm_ler f (e : C) : (forall x, `|f x| <= e * `|x|) -> `|f| <= e.
Proof.
move=>P1; apply: (csup_least_ubound (itnorm_set_has_sup _))=>?[]/= y[]Py ->.
by rewrite -[e]mulr1 -Py; apply/P1.
Qed.

Lemma itnorm_ger f (e : C) :
  (exists x, x != 0 /\ `|f x| = e * `|x|) -> e <= `|f|.
Proof.
move=>[x [Px1 Px2]]; apply: (csup_upper_bound (itnorm_set_has_sup _)).
exists (`|x|^-1 *: x); split; rewrite /normr/=; first by rewrite normvZV.
move: Px2; rewrite linearZ/= normvZ/= ger0_norm ?invr_ge0 ?normv_ge0// /normr/==>->.
by rewrite mulrC mulfK// normv_eq0.
Qed.

Lemma itnorm_def f (e : C) : 
  (forall x, `|f x| <= e * `|x|) -> (exists x, x != 0 /\ `|f x| = e * `|x|) 
    -> `|f| = e.
Proof. by move=>??; apply/le_anti/andP; split; [apply: itnorm_ler|apply: itnorm_ger]. Qed.

Lemma trfnorm_existsr (W T: chsType) (A : 'Hom(W,T)) : exists2 B : 'Hom(T,W), 
  i2fnorm B = 1 & `|A| = `|\Tr(A \o B) |.
Proof.
clear. 
move: (trnorm_exists (castmx (esym dim_proper_cast, esym dim_proper_cast) (h2mx A)))=>[B0].
pose B1 := (castmx (dim_proper_cast, dim_proper_cast) B0).
have ->: B0 = (castmx (esym dim_proper_cast, esym dim_proper_cast) B1). 
  by rewrite/B1 castmx_comp castmx_id.
move: B1=>B1; rewrite castmx_mul !castmx_funE/==>PB1 PB2.
exists (mx2h B1); first by rewrite opfnorm_h2mx_i2 mx2hK.
by rewrite trfnormE schfnorm.unlock !lftrace_ebE h2mx_comp mx2hK mxtrace_mulC PB2.
Qed.

Lemma trfnorm_lbound (W T: chsType) (A : 'Hom(W,T)) (B : 'Hom(T,W)) : 
  i2fnorm B = 1 -> `|\Tr(A \o B) | <= `|A|.
Proof.
rewrite opfnorm_h2mx_i2 !lftrace_ebE h2mx_comp {2}/normr/= schfnorm.unlock=>PB.
by apply/(le_trans (trnormM_gel _ _)); rewrite PB mulr1.
Qed.


Lemma cpmap_csup_psdE f : (f \is cpmap) -> `| f | = csup (itnorm_set_psd f).
Proof.
move=>Pf; rewrite /normr/=/itnorm.
apply/le_anti/andP; split; last first.
  move: (csup_least_ubound (itnorm_set_psd_has_sup f))
    =>/(_ (csup (itnorm_set f)))->//= i Pi.
  move: (csup_upper_bound (itnorm_set_has_sup f))=>/(_ i)->//=.
  move: Pi; rewrite/itnorm_set_psd/=/itnorm_set/==>[[y [Py1 []Py2 Py3]]].
  by exists y; split.
move: (csup_least_ubound (itnorm_set_has_sup f))
  =>/(_ (csup (itnorm_set_psd f)))->//= i.
rewrite /itnorm_set/==>[[y [Py1 Py2]]].
rewrite trfnormE schfnorm.unlock in Py1.
move: (trfnorm_existsr (f y))=>[x Px1 Px2].
rewrite opfnorm_h2mx_i2 in Px1.
move: {+}Pf=>/cpmap_so2choiP/krausso2choiK; set A := (choi2kraus (so2choi f)) => PA.
pose my := h2mx y. set mx := h2mx x in Px1. pose mA := (fun i => h2mx (A i)).
pose yl := (svd_u my *m diag_mx (svds_d my) *m (svd_u my)^*t).
pose yr := (svd_v my *m diag_mx (svds_d my) *m (svd_v my)^*t).
pose xl := (svd_u mx *m diag_mx (svds_d mx) *m (svd_u mx)^*t).
pose xr := (svd_v mx *m diag_mx (svds_d mx) *m (svd_v mx)^*t).
have mAE k : h2mx (A k) = mA k by [].
have: `|f y|^+2 <= `|\Tr (f (mx2h yl) \o (mx2h xr)) | * `|\Tr (f (mx2h yr) \o (mx2h xl)) |.
  rewrite Px2 !lftrace_ebE -PA !kraussoE !linear_sumlz !linear_sum/=.
  under eq_bigr do rewrite !h2mx_comp h2mx_adj [h2mx y]svdsE [h2mx x]svdsE -/mx -/my mAE.
  (* mulmx_diag_colrow mulmx_diag_colrow !(linear_sumr, linear_sum)/=. *)
  under [in X in _ <= X * _]eq_bigr do
    rewrite !h2mx_comp mx2hK mx2hK h2mx_adj mAE /yl /xr.
  under [in X in _ <= _ * X]eq_bigr do
    rewrite !h2mx_comp mx2hK mx2hK h2mx_adj mAE /yr /xl.
  have RE1 m n B (Uy Vy : 'M[C]_m) Y (Ux Vx : 'M[C]_n) X :
    \tr (B *m (Uy *m diag_mx (svds_d Y) *m Vy^*t) *m 
    B^*t *m (Ux *m diag_mx (svds_d X) *m Vx^*t)) = \sum_k 
    (sqrtC ((svds_d X) 0 k.1 * (svds_d Y) 0 k.2) * (row k.1 Vx^*t *m B *m col k.2 Uy) 0 0) *
    (sqrtC ((svds_d X) 0 k.1 * (svds_d Y) 0 k.2) * (row k.1 Ux^*t *m B *m col k.2 Vy) 0 0)^*.
      rewrite !mulmx_diag_colrow !linear_sumr/= linear_sum;
      under [LHS]eq_bigr do rewrite !linear_sumlz/= linear_sum/=.
      rewrite pair_big/=; apply eq_bigr =>k _.
      rewrite linearZ/= linearZr/= linearZ/= 2!linearZl_LR/= linearZ/= mulrA !mulmxA 
        mxtrace_mulC !mulmxA -mulmxA -mulmxA [X in _ *m X]mulmxA trace_mx11 mxE big_ord1.
      rewrite conjcM !mulrA. f_equal.
      rewrite [RHS]mulrC mulrA; f_equal.
      rewrite -normCKC ger0_norm ?sqrtCK// sqrtC_ge0 mulr_ge0//;
      apply/svd_diag_ge0/svds_d_svd_diag.
      by rewrite -mxE_adj !adjmxM adj_row adj_col adjmxK mulmxA.
  under eq_bigr do rewrite RE1. rewrite pair_big.
  apply: (le_trans (Cauchy_Schwarz_C _ _ _ _)).
  have Pe (a b : C) : a = b -> a <= b by move=>->.
  apply/Pe; f_equal; under [in RHS]eq_bigr do rewrite RE1; rewrite pair_big ger0_norm.
  1,3: apply sumr_ge0=>k _; rewrite mulrC -normCKC exprn_ge0//.
  by apply eq_bigr=>k _; rewrite normCKC mulrC.
  by apply eq_bigr=>k _; rewrite normCKC conjCK.
move=>P; rewrite -(@ler_pXn2r _ 2)// ?nnegrE ?Py2//.
  apply: (le_trans (y := `|f [> u1; u1 <]|))=>//.
  apply: (csup_upper_bound (itnorm_set_psd_has_sup f)).
  by exists [> u1; u1 <]; do ! split.
apply/(le_trans P); rewrite expr2 ler_pM//; 
  (apply: (le_trans (trfnorm_lbound _ _)); 
    first by rewrite opfnorm_h2mx_i2 mx2hK /xr/xl i2normUr// i2normUl// -i2norm_svds);
  apply: (csup_upper_bound (itnorm_set_psd_has_sup f)); 
  [exists (mx2h yl) | exists (mx2h yr)]; 
  (do ! split; first by rewrite qualifE mx2hK /yr; 
    apply/nneg_form/svd_diag_nneg/svds_d_svd_diag);
  by rewrite /yl/yr/normr/=schfnorm.unlock mx2hK 
    trnormUr ?trnormUl -?trnorm_svds ?trmxC_unitary ?svd_pE.
Qed.


Lemma cpmap_csup_nsE f : (f \is cpmap) -> `| f | = csup (itnorm_set_ns f).
Proof.
move=>Pf; rewrite (cpmap_csup_psdE Pf).
apply/le_anti/andP; split; last first.
  move: (csup_least_ubound (itnorm_set_ns_has_sup f))
    =>/(_ (csup (itnorm_set_psd f)))->//= i Pi.
  move: (csup_upper_bound (itnorm_set_psd_has_sup f))=>/(_ i)->//=.
  move: Pi; rewrite/itnorm_set_psd/=/itnorm_set_ns/==>[[y [Py1 Py2]]].
  exists [> y ; y <]; do ! split. apply/outp_psd.
  by rewrite trfnormE outp_norm Py1 expr1n. apply/Py2.
move: (csup_least_ubound (itnorm_set_psd_has_sup f))
  =>/(_ (csup (itnorm_set_ns f)))->//= i [x []Px1 []Px2 Px3].
move: {+}Px1; rewrite qualifE=>/psdmx_herm/hermmx_normal/eigen_dec=>P2.
have P3: `|x| = \sum_(i | spectral_diag (h2mx x) 0 i != 0) spectral_diag (h2mx x) 0 i.
  rewrite /normr/=schfnorm.unlock psdmx_trnorm. by move: Px1; rewrite qualifE.
  rewrite {1}P2 mxtrace_mulC mulmxA unitarymxKV// mul1mx mxtrace_diag.
  by rewrite [RHS]big_mkcond/=; apply eq_bigr => j _; case: eqP.
have P4 j : 0 <= spectral_diag (h2mx x) 0 j.
  by move: Px1; rewrite qualifE=>/psdmxP[] _ /nnegmxP/(_ 0 j); rewrite nnegrE.
pose v i := c2h (col i (eigenmx (h2mx x))).
have Pv j : `|v j| = 1 by
  rewrite hnormE dotp_mulmx /v c2hK adj_col unitary_rowMcol// sqrtC1.
have Px: `|f x| <= \sum_(i | spectral_diag (h2mx x) 0 i != 0) 
  spectral_diag (h2mx x) 0 i * `|f [> v i ; v i <]|.
  rewrite -{1}[x]h2mxK {1}P2 mulmx_diag_colrow !linear_sum/=.
  apply: (le_trans (ler_norm_sum _ _ _));
  rewrite [X in _ <= X]big_mkcond; apply ler_sum=>j _.
  case: eqP=>[->| _ ]; first by rewrite scale0r !linear0/= normr0.
  rewrite/= !linearZ/= /normr/= normvZ/= ler_pM=>[// | | | | //].
  apply/normv_ge0. rewrite ger0_norm//. 
  by rewrite outp_canonicalE /v c2hK adj_col.
rewrite Px3; apply: (le_trans Px). rewrite -[X in X <= _]mulr1 -invr1 -Px2 P3.
apply: (le_trans (divf_ave_le_max _ _ _)).
  by move=>j _; rewrite realM// ger0_real.
  by move=>j Pj; rewrite lt_neqAle eq_sym Pj/=.
case: bigmax_eq_elemP.
  apply: (le_trans (y := `|f [> u1; u1 <]|))=>//.
  apply: (csup_upper_bound (itnorm_set_ns_has_sup f)).
  exists u1; do ! split; by rewrite ns_norm.
move=>j _ Pj; rewrite mulrC mulKf//.  
apply: (csup_upper_bound (itnorm_set_ns_has_sup f)).
by exists (v j); do ! split.
Qed.

Lemma itnorm_ler_psd f (e : C) : (f \is cpmap) ->
  (forall x, x \is psdlf -> `|f x| <= e * `|x|) -> `|f| <= e.
Proof.
move=>P1 P2; rewrite cpmap_csup_psdE//.
apply: (csup_least_ubound (itnorm_set_psd_has_sup _))=>?[]/= y[]Py1 []Py2 ->.
by move: (P2 y Py1); rewrite Py2 mulr1.
Qed.

Lemma itnorm_def_psd f (e : C) : (f \is cpmap) ->
     (forall x, x \is psdlf -> `|f x| <= e * `|x|)
  -> (exists x, x != 0 /\ `|f x| = e * `|x|) 
  -> `|f| = e.
Proof.
by move=>???; apply/le_anti/andP; split;
[apply: itnorm_ler_psd|apply: itnorm_ger].
Qed.

Lemma itnorm_ler_ns f (e : C) : (f \is cpmap) ->
  (forall u, `|u| = 1 -> `|f [> u ; u <]| <= e) -> `|f| <= e.
Proof.
move=>P1 P2; rewrite cpmap_csup_nsE//.
by apply: (csup_least_ubound (itnorm_set_ns_has_sup _))=>?[]/= y[]Py ->; apply/P2.
Qed.

Lemma itnorm_def_ns f (e : C) : (f \is cpmap) ->
  (forall u, `|u| = 1 -> `|f [> u ; u <]| <= e ) -> (exists x, x != 0 /\ `|f x| = e * `|x|) 
    -> `|f| = e.
Proof. by move=>???; apply/le_anti/andP; split; [apply: itnorm_ler_ns|apply: itnorm_ger]. Qed.

End InducedTraceNorm.

Lemma itnormM (U V W: chsType) (A : 'SO(U,V)) (B : 'SO(V,W)) :
  `|B :o A| <= `|B| * `|A|.
Proof.
apply: itnorm_ler=>x; rewrite soE. apply: (le_trans (itnormP _ _)).
rewrite -mulrA ler_wpM2l//; apply: itnormP.
Qed.

(* choinorm of super operator : fact: choinorm f + g = choinorm f + choinorm g *)
(* if both f and g are CP map *)
Section ChoiNormDef.
Variable (U V : chsType).
Implicit Type (f g : 'SO(U,V)).

Definition choinorm f := \tr| so2choi f | / (dim U)%:R.

Lemma dim_proper_gt0 (R : numDomainType): (0 : R) < (dim U)%:R.
Proof. by rewrite ltr0n dim_proper. Qed.

Lemma choinorm0_eq0 f : choinorm f = 0 -> f = 0.
Proof.
move=>/eqP; rewrite/choinorm mulf_eq0 invr_eq0 =>/orP[/eqP/trnorm0_eq0 P| P].
by rewrite -(so2choiK f) P linear0.
by move: P (@dim_proper U); rewrite pnatr_eq0=>/eqP->.
Qed.

Lemma choinorm_triangle f g : choinorm (f + g) <= choinorm f + choinorm g.
Proof.
rewrite/choinorm linearD/= -mulrDl ler_pM2r//.
by rewrite invr_gt0 dim_proper_gt0. exact: trnorm_triangle.
Qed.

Lemma choinormZ (a: C) f : choinorm (a *: f) = `|a| * choinorm f.
Proof. by rewrite /choinorm linearZ/= trnormZ mulrA. Qed.

HB.instance Definition _ := isVNorm.Build C 'SO(U,V) choinorm
  choinorm_triangle choinorm0_eq0 choinormZ.

Lemma choinormMn f n : choinorm (f *+ n) = choinorm f *+ n.
Proof. exact: normvMn. Qed.

Lemma choinormN f : choinorm (- f) = choinorm f.
Proof. exact: normvN. Qed.

End ChoiNormDef.

Module HermitianTopology.
Export hermitian.HermitianTopology lfpred.HermitianTopology.
Import Pointed.Exports Filtered.Exports Topological.Exports Uniform.Exports
  PseudoMetric.Exports.
Import Complete.Exports CompletePseudoMetric.Exports CTopology.
Import NormedVector.Exports VNorm.Exports ComplexField.

Section SuperopTopology.
Variable (U V: chsType).

Local Notation F := 'SO(U,V).

HB.instance Definition _ := isPointed.Build F 0.
HB.instance Definition _ := hasNbhs.Build F (nbhs_ball_ (ball_ (fun x => `|x|))).
HB.instance Definition _ := Nbhs_isPseudoMetric.Build C F
    nbhs_ball_normE ball_norm_center ball_norm_symmetric ball_norm_triangle erefl.
HB.instance Definition _ := NormedZmod_PseudoMetric_eq.Build C F erefl.
HB.instance Definition _ := isPseudoMetricNormedZmodule.Build C F.
HB.instance Definition _ :=
  PseudoMetricNormedZmod_Lmodule_isNormedModule.Build C F (@itnormZ U V).
HB.instance Definition _ := Complete.copy F (F : normedVectType C).

End SuperopTopology.

Section Theory.
Local Open Scope classical_set_scope.


Implicit Type (U V : chsType).


Lemma superop_hausdorff U V : hausdorff_space 'SO(U,V).
Proof. exact: Vhausdorff. Qed.


End Theory.

End HermitianTopology.

Import HermitianTopology.

Section ClosedSOSet.
Local Open Scope classical_set_scope.
Variable (U V : chsType).
Implicit Type (f g : 'SO(U,V)).

Lemma so2choi_continuous : continuous (@so2choi U V).
Proof. apply: (bijective_to_mx_continuous _ so2choi_bij); exact: linearP. Qed.

Lemma choi2so_continuous : continuous (@choi2so U V).
Proof. apply: (bijective_of_mx_continuous _ choi2so_bij); exact: linearP. Qed.

Lemma so2choi_cvgE (f : nat -> 'SO(U,V)) (a : 'SO(U,V)) :
  f @ \oo --> a = ((@so2choi U V \o f)%FUN @ \oo --> so2choi a).
Proof. apply: (bijective_to_mx_cvgnE _ so2choi_bij); exact: linearP. Qed.

Lemma so2choi_is_cvgE (f : nat -> 'SO(U,V)) :
  cvgn f = cvgn (@so2choi U V \o f)%FUN.
Proof. apply: (bijective_to_mx_is_cvgnE _ so2choi_bij); exact: linearP. Qed.

Lemma so2choi_limE (f : nat -> 'SO(U,V)) :
  cvgn f -> limn (@so2choi U V \o f)%FUN = so2choi (limn f).
Proof. apply: (bijective_to_mx_limnE _ so2choi_bij); exact: linearP. Qed.

Lemma closed_geso0 : closed [set E | (0 : 'SO(U,V)) ⊑ E].
Proof.
rewrite (_ : mkset _ = (@so2choi U V) @^-1` [set y | (0 : 'M__) ⊑ y]).
by apply/funext=>y/=; rewrite leso_mx linear0.
apply: closed_to_mx_linear. apply: cmxclosed_ge.
Qed.

HB.instance Definition superop_vorderNormedVectMixin := 
  NormedVector_isVOrderNormedVector.Build C 'SO(U,V) closed_geso0.
Canonical quantum_soperop__canonical__extnum_VOrderNormedVector := 
  VOrderNormedVector.Pack (VOrderNormedVector.Class superop_vorderNormedVectMixin).

(* qo is a closed set among all super operators *)
Lemma closed_isqo : closed [set f : 'SO(U,V) | f \is cptn].
Proof.
rewrite (_ : mkset _ = ((@so2choi U V) @^-1` [set y | (0 : 'M__) ⊑ y]) `&` 
  ((@so2choi U V) @^-1` [set y | ptrace2 y ⊑ 1%:M])).
apply/funext=>y/=; rewrite qualifE qualifE propeqE [y \is tnmap]qualifE 
  /Order.le/= /lownerle subr0; split=>[/andP//|[->->//]].
apply closedI; apply: closed_to_mx_linear. apply: cmxclosed_ge.
move: (@cmxclosed_le _ _ (1%:M : 'M[C]_(dim U))).
apply: cmxclosed_comp. exact: linearP.
Qed.
End ClosedSOSet.

Section Continuous.

Lemma bounded_near_cst {K : numFieldType} (V : normedModType K) (x : V):
  \forall x0 \near nbhs +oo, \forall x1 \near x, `|x1| <= x0.
Proof.
exists (`|x|+1); split; first by rewrite ger0_real// addr_ge0.
move=>M PM; have: (x --> x)%classic by apply: cvg_refl.
move=>/fcvgrPdist_lt/(_ 1 ltr01); rewrite near_simpl=>Py.
near=>y. have Pxy: `|x - y| < 1 by near: y.
apply/ltW/(lt_trans _ PM). rewrite -ltrBlDl.
by apply/(le_lt_trans (lerB_dist _ _)); rewrite -normrN opprB.
Unshelve. end_near.
Qed.

Lemma bilinear_continuousP {K : numFieldType} {U V W : normedModType K} 
  (f : U -> V -> W) :
  (forall a b c, f a b - f a c = f a (b - c)) ->
  (forall a b c, f a c - f b c = f (a - b) c) ->
  (forall a b, `|f a b| <= `|a| * `|b|) ->
  continuous (fun z : U * V => f z.1 z.2).
Proof.
move=>H1 H2 H3 [/= k x]; apply/cvgrPdist_lt => _/posnumP[e]; near +oo_K => M.
have M0 : 0 < M by [].
near=> l z => /=.
rewrite (@distm_lt_split _ _ (f k z))// ?(H1, H2).
rewrite (@le_lt_trans _ _ (M * `|x - z|)) ?ler_wpM2r -?ltr_pdivlMl//.
apply/(le_trans (H3 _ _))/ler_wpM2r=>[//|].
by apply/ltW; near: M; exists `|k|; split=>//.
by near: z; apply: cvgr_dist_lt; rewrite // mulrC divr_gt0.
rewrite (@le_lt_trans _ _ (`|k - l| * M)) ?ler_wpM2l -?ltr_pdivlMr//.
apply/(le_trans (H3 _ _))/ler_wpM2l=>[//|].
by near: z; rewrite near_simpl/=; near: M; apply: bounded_near_cst.
by near: l; apply: cvgr_dist_lt; rewrite // divr_gt0.
Unshelve. all: end_near.
Qed.


Lemma so_comp_continuous {U V W : chsType} :
  continuous (fun z : 'SO(U,V) * 'SO(W,U) => z.1 :o z.2).
Proof.
by apply/bilinear_continuousP; intros; rewrite ?(linearBl, linearBr)// itnormM.
Qed.

Lemma so_compr_continuous {U V W : chsType} :
  continuous (fun z : 'SO(U,V) * 'SO(V,W) => z.1 o: z.2).
Proof.
by apply/bilinear_continuousP; intros;
rewrite ?(linearBl, linearBr)// comp_soErl mulrC itnormM.
Qed.


Lemma so_continuous {U V : chsType} :
  continuous (fun z : 'SO(U,V) * 'End(U) => z.1 z.2).
Proof.
apply/bilinear_continuousP; intros.
by rewrite linearB. by rewrite soE/= soE. apply: itnormP.
Qed.

Variable (U V W: chsType) (T : Type) (F : set_system T).
Implicit Type (FF : Filter F) (PF : ProperFilter F).
Local Open Scope classical_set_scope.

Section SO.
Implicit Type (f: T -> 'SO(U,V)) (g : 'SO(U,V)) (x : T -> 'End(U)) (y : 'End(U)).

Lemma so_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i (x i)) @ F --> g y.
Proof.
move=> ? ?; apply: continuous2_cvg => //;
exact: @so_continuous _ _ (g,y).
Qed.

Lemma so_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i y) @ F --> g y.
Proof. by move=>P; apply: so_cvg=>//; apply: cvg_cst. Qed.

Lemma so_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g (x i)) @ F --> g y.
Proof. by move=>P; apply: so_cvg=>//; apply: cvg_cst. Qed.

Lemma so_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i (x i)) @ F).
Proof.
by move=>??; apply/cvg_ex;
exists (lim (f @ F) (lim (x @ F))); apply: so_cvg.
Qed.  

Lemma so_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i y) @ F).
Proof. by move=>P; apply: so_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g (x i)) @ F).
Proof. by move=>P; apply: so_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i (x i)) @ F) = lim (f @ F) (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: so_cvg. Qed.

Lemma so_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i y) @ F) = lim (f @ F) y.
Proof. by move=>?; apply: cvg_lim=>//; apply: so_cvgl. Qed.

Lemma so_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g (x i)) @ F) = g (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: so_cvgr. Qed.
End SO.


Section SO_comp.
Implicit Type (f: T -> 'SO(U,V)) (g : 'SO(U,V)) (x : T -> 'SO(W,U)) (y : 'SO(W,U)).

Lemma so_comp_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i :o x i) @ F --> g :o y.
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@so_comp_continuous _ _ _ (g,y)).
Qed.

Lemma so_comp_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i :o y) @ F --> g :o y.
Proof. by move=>P; apply: so_comp_cvg=>//; apply: cvg_cst. Qed.

Lemma so_comp_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g :o (x i)) @ F --> g :o y.
Proof. by move=>P; apply: so_comp_cvg=>//; apply: cvg_cst. Qed.

Lemma so_comp_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i :o x i) @ F).
Proof.
by move=>??; apply/cvg_ex;
exists (lim (f @ F) :o (lim (x @ F)));
apply: so_comp_cvg.
Qed.  

Lemma so_comp_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i :o y) @ F).
Proof. by move=>P; apply: so_comp_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_comp_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g :o (x i)) @ F).
Proof. by move=>P; apply: so_comp_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_comp_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i :o x i) @ F) = lim (f @ F) :o (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: so_comp_cvg. Qed.

Lemma so_comp_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i :o y) @ F) = lim (f @ F) :o y.
Proof. by move=>?; apply: cvg_lim=>//; apply: so_comp_cvgl. Qed.

Lemma so_comp_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g :o (x i)) @ F) = g :o (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: so_comp_cvgr. Qed.
End SO_comp.

Section SO_compr.
Implicit Type (f: T -> 'SO(U,V)) (g : 'SO(U,V)) (x : T -> 'SO(V,W)) (y : 'SO(V,W)).

Lemma so_compr_cvg {FF} f g x y :
  f @ F --> g -> x @ F --> y -> (fun i => f i o: x i) @ F --> g o: y.
Proof.
by move=> ? ?; apply: continuous2_cvg => //;
exact: (@so_compr_continuous _ _ _ (g,y)).
Qed.

Lemma so_compr_cvgl {FF} y f g :
  f @ F --> g -> (fun i => f i o: y) @ F --> g o: y.
Proof. by move=>P; apply: so_compr_cvg=>//; apply: cvg_cst. Qed.

Lemma so_compr_cvgr {FF} g x y :
  x @ F --> y -> (fun i => g o: (x i)) @ F --> g o: y.
Proof. by move=>P; apply: so_compr_cvg=>//; apply: cvg_cst. Qed.

Lemma so_compr_is_cvg {FF} f x :
  cvg (f @ F) -> cvg (x @ F) -> cvg ((fun i => f i o: x i) @ F).
Proof.
by move=>??; apply/cvg_ex; exists (lim (f @ F) o: (lim (x @ F)));
apply: so_compr_cvg.
Qed.  

Lemma so_compr_is_cvgl {FF} y f :
  cvg (f @ F) -> cvg ((fun i => f i o: y) @ F).
Proof. by move=>P; apply: so_compr_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_compr_is_cvgr {FF} g x :
  cvg (x @ F) -> cvg ((fun i => g o: (x i)) @ F).
Proof. by move=>P; apply: so_compr_is_cvg=>//; apply: is_cvg_cst. Qed.

Lemma so_compr_lim {PF} f x : cvg (f @ F) -> cvg (x @ F) -> 
  lim ((fun i => f i o: x i) @ F) = lim (f @ F) o: (lim (x @ F)).
Proof. by move=>??; apply: cvg_lim=>//; apply: so_compr_cvg. Qed.

Lemma so_compr_liml {PF} y f : cvg (f @ F) ->
  lim ((fun i => f i o: y) @ F) = lim (f @ F) o: y.
Proof. by move=>?; apply: cvg_lim=>//; apply: so_compr_cvgl. Qed.

Lemma so_compr_limr {PF} g x : cvg (x @ F) -> 
  lim ((fun i => g o: (x i)) @ F) = g o: (lim (x @ F)).
Proof. by move=>?; apply: cvg_lim=>//; apply: so_compr_cvgr. Qed.
End SO_compr.


End Continuous.


Section KrausOp.
Variable (U V : chsType).


Lemma is_cptn (x : 'QO(U,V)) : (x : 'SO) \is cptn.
Proof. apply/cptnP; split. apply/is_cpmap. apply/is_tnmap. Qed.
  
Lemma is_cptp (x : 'QC(U,V)) : (x : 'SO) \is cptp.
Proof. apply/cptpP; split. apply/is_cpmap. apply/is_tpmap. Qed.

(* dualso property cp - cp  qo <-> dqo  qc <-> qu *)
Lemma dualso_cp (E : 'CP(U,V)) : E ^*o \is cpmap.
Proof. by rewrite dualso_cpE is_cpmap. Qed.
HB.instance Definition _ (E : 'CP(U,V)) := 
  isCPMap.Build V U E^*o (dualso_cp E).
Lemma dualso_dualtn (E : 'QO(U,V)) : (E^*o)^*o \is tnmap.
Proof. by rewrite dualsoK is_tnmap. Qed.
HB.instance Definition _ (E : 'QO(U,V)) :=
  CPMap_isDTNMap.Build V U E^*o (dualso_dualtn E).
Lemma dualso_tn (E : 'DQO(U,V)) : E^*o \is tnmap.
Proof. by rewrite is_dualtn. Qed.
HB.instance Definition _ (E : 'DQO(U,V)) :=
  CPMap_isTNMap.Build V U E^*o (dualso_tn E).
Lemma dualso_unital (E : 'QC(U,V)) : (E^*o)^*o \is tpmap.
Proof. by rewrite dualsoK is_tpmap. Qed.
HB.instance Definition _ (E : 'QC(U,V)) :=
  DualQO_isUnitalMap.Build V U E^*o (dualso_unital E).
Lemma dualso_tp (E : 'QU(U,V)) : E^*o \is tpmap.
Proof. by rewrite is_dualtp. Qed.
HB.instance Definition _ (E : 'QU(U,V)) :=
  QOperation_isTPMap.Build V U E^*o (dualso_tp E).

Lemma krausso_cp (F : finType) (f : F -> 'Hom(U,V)) :
  krausso f \is cpmap.
Proof. apply/cpmap_so2choiP; exact: krausso2choi_psd. Qed.
HB.instance Definition _ F f := isCPMap.Build U V (krausso f) (@krausso_cp F f).

Lemma formso_dual (f : 'Hom(U,V)) : (formso f)^*o = formso (f^A).
Proof. by rewrite dualso_krausso. Qed.

Lemma formso_cp (f : 'Hom(U,V)) : formso f \is cpmap.
Proof. apply: krausso_cp. Qed.
HB.instance Definition _ f := isCPMap.Build U V (formso f) (formso_cp f).
Lemma formso_tn (f : 'FB1(U,V)) : formso f \is tnmap.
Proof. by rewrite krausso_tnE /trace_nincr big_ord1 bound1f_form_le1. Qed.
HB.instance Definition _ (f : 'FB1(U,V)) := 
  CPMap_isTNMap.Build U V (formso f) (formso_tn f).
Lemma formso_tp (f : 'FI(U,V)) : formso f \is tpmap.
Proof. by rewrite krausso_tpE /trace_presv big_ord1 isofE eqxx. Qed.
HB.instance Definition _ (f : 'FI(U,V)) := 
  QOperation_isTPMap.Build U V (formso f) (formso_tp f).
Lemma formso_dualtn (f : 'FB1(U,V)) : (formso f)^*o \is tnmap.
Proof. by rewrite formso_dual krausso_tnE /trace_nincr big_ord1 adjfK bound1f_formV_le1. Qed.
HB.instance Definition _ (f : 'FB1(U,V)) :=
  CPMap_isDTNMap.Build U V (formso f) (formso_dualtn f).
Lemma formso_unital (f : 'FGI(U,V)) : (formso f)^*o \is tpmap.
Proof. by rewrite formso_dual krausso_tpE /trace_presv big_ord1 adjfK gisofEr. Qed.
HB.instance Definition _ (f : 'FGI(U,V)) :=
  DualQO_isUnitalMap.Build U V (formso f) (formso_unital f).

Lemma krausso_qoP (F : finType) (f : F -> 'Hom(U,V)) :
  trace_nincr f <-> krausso f \is cptn.
Proof. by rewrite qualifE krausso_cp krausso_tnE. Qed.
Lemma krausso_tn (F : finType) (f : 'TN(F;U,V)) :
  krausso f \is tnmap.
Proof. by apply/cptn_tnmap/krausso_qoP/is_trnincr. Qed.
HB.instance Definition _ F (f : 'TN(F;U,V)) :=
  CPMap_isTNMap.Build U V (krausso f) (krausso_tn f).

Lemma krausso_qcP (F : finType) (f : F -> 'Hom(U,V)) :
  trace_presv f <-> krausso f \is cptp.
Proof. by rewrite qualifE krausso_tpE krausso_cp. Qed.
Lemma krausso_tp (F : finType) (f : 'QM(F;U,V)) :
  krausso f \is tpmap.
Proof. apply/cptp_tpmap/krausso_qcP/is_trpresv. Qed.
HB.instance Definition _ F (f : 'QM(F;U,V)) :=
  QOperation_isTPMap.Build U V (krausso f) (krausso_tp f).

Lemma krausopE (x : 'CP(U,V)) : x = krausso (krausop x) :> 'SO.
Proof.
by apply/val_inj; rewrite opsuml.unlock/= !krausso2choiK//; 
  apply: cpmap_so2choiP; apply/is_cpmap.
Qed.


Lemma krausop_tn (x : 'QO(U,V)) : trace_nincr (krausop x).
Proof. by rewrite krausso_qoP -krausopE is_cptn. Qed.
HB.instance Definition _ (x : 'QO(U,V)) := isTraceNincr.Build 
  U V 'I_(dim U * dim V) (krausop x) (krausop_tn x).

Lemma krausop_tp (x : 'QC(U,V)) : trace_presv (krausop x).
Proof. by rewrite krausso_qcP -krausopE is_cptp. Qed.
HB.instance Definition _ (x : 'QC(U,V)) := TraceNincr_isQMeasure.Build 
  U V 'I_(dim U * dim V) (krausop x) (krausop_tp x).

Lemma cp_isqcP (E: 'CP(U,V)) : 
  reflect (forall x, \Tr (E x) = \Tr x) ((E : 'SO) \is cptp).
Proof. by apply/(iffP (cptpP _))=>[[ _ /tpmapP//]|/tpmapP->]; rewrite is_cpmap. Qed.

Lemma cp_isqoP (E : 'CP(U,V)) :
  reflect (forall x, x \is psdlf -> \Tr (E x) <= \Tr x) ((E : 'SO) \is cptn).
Proof.
apply/(iffP (cptnP _)); rewrite -(denlf_psdlf_eq_nnegz _) ?denlf_denf_eq_prop.
1,3: by move=>c Pc/= x Px; rewrite !linearZ/= ler_wpM2l.
by move=>[] _ /tnmapP. by move=>/tnmapP->; rewrite is_cpmap.
Qed.

Lemma cp_isdualtpE (E : 'CP(V,U)) : E^*o \is tpmap = (E \1 == \1).
Proof.
apply/eqb_iff; split=>[|/eqP P]; last first.
  by apply/tpmapP=>x; rewrite -[E^*o x]comp_lfun1r -dualso_trlfEV P comp_lfun1r.
move: (@is_cpmap _ _ E); rewrite -dualso_cpE -{3}(dualsoK E) =>P1.
rewrite (CPMap_BuildE P1) krausopE krausso_tpE /trace_presv=>/eqP <-.
by rewrite dualso_krausE; under eq_bigr do rewrite comp_lfun1r.
Qed.

Lemma cp_isdualtpP (E : 'CP(V,U)) : reflect (E \1 = 1) (E^*o \is tpmap).
Proof. by rewrite cp_isdualtpE; apply/(iffP eqP). Qed.

Lemma cp_isquE (E : 'CP(V,U)) : E^*o \is cptp = (E \1 == \1).
Proof. by rewrite qualifE dualso_cpE is_cpmap/= cp_isdualtpE. Qed.

Lemma cp_isquP (E : 'CP(V,U)) : reflect (E \1 = 1) (E^*o \is cptp).
Proof. by rewrite cp_isquE; apply/(iffP eqP). Qed.

Lemma cp_isdualtnE (E : 'CP(V,U)) : E^*o \is tnmap = (E \1 <= \1).
Proof.
apply/eqb_iff; split=>[|/lef_trden P]; last first.
  apply/tnmapP=>x; rewrite -[E^*o x]comp_lfun1l -dualso_trlfE.
  by apply/(le_trans (P x)); rewrite comp_lfun1l.
move: (@is_cpmap _ _ E); rewrite -dualso_cpE -{3}(dualsoK E) =>P1.
rewrite (krausopE (CPMap_Build P1)) krausso_tnE /trace_nincr.
by apply: le_trans; rewrite dualso_krausE; under eq_bigr do rewrite comp_lfun1r.
Qed.

Lemma cp_isdualtnP (E : 'CP(V,U)) : reflect (E \1 <= 1) (E^*o \is tnmap).
Proof. by rewrite cp_isdualtnE; apply/(iffP idP). Qed.

Lemma cp_isdqoE (E : 'CP(V,U)) : E^*o \is cptn = (E \1 <= \1).
Proof. by rewrite qualifE dualso_cpE is_cpmap/= cp_isdualtnE. Qed.

Lemma cp_isdqoP (E : 'CP(V,U)) : reflect (E \1 <= 1) (E^*o \is cptn).
Proof. by rewrite cp_isdqoE; apply/(iffP idP). Qed.

Lemma qc_trlfE (E: 'QC(U,V)) x : \Tr (E x) = \Tr x.
Proof. apply/cp_isqcP/is_cptp. Qed.

Lemma qo_trlfE (E: 'QO(U,V)) x : x \is psdlf -> \Tr (E x) <= \Tr x.
Proof. apply/cp_isqoP/is_cptn. Qed.

(* TODO : renaming? *)
Lemma qu1_eq1 (E : 'QU(V,U)) : E \1 = \1.
Proof. by apply/eqP; rewrite -cp_isdualtpE is_dualtp. Qed.

Lemma dqo1_le1 (E : 'DQO(V,U)) : E \1 <= \1.
Proof. by apply/eqP; rewrite -cp_isdualtnE is_dualtn. Qed.

Lemma cp_psdP (E : 'CP(U,V)) x : x \is psdlf -> (E x) \is psdlf.
Proof.
rewrite !psdlfE=>P1.
by rewrite krausE/= sumv_ge0// =>i _; apply/gef0_formfV.
Qed.

Lemma cp_ge0 (E: 'CP(U,V)) (x:'End(U)) :
  (0 : 'End(U)) ⊑ x -> (0 : 'End(V)) ⊑ E x.
Proof. rewrite -!psdlfE; exact: cp_psdP. Qed.

Lemma cp_preserve_order (E: 'CP(U,V)) (x y:'End(U)) :
  x ⊑ y -> E x ⊑ E y.
Proof. by rewrite -subv_ge0=>/(cp_ge0 E); rewrite linearB/= subv_ge0. Qed.

Lemma cp_geso0 (E: 'CP(U,V)) : (0 : 'SO) ⊑ E.
Proof.
by rewrite leso_mx linear0 le_lownerE subr0;
apply: cpmap_so2choiP; apply/is_cpmap.
Qed.


Lemma lecpP (E F : 'CP(U,V)) :
  reflect (exists W : 'CP(U,V), (W : 'SO) + E = F) ((E : 'SO) ⊑ F).
Proof.
rewrite -subv_ge0 geso0_cpE; apply/(iffP idP)=>[P1|[W PW]].
by exists (CPMap_Build P1); rewrite /= addrNK.
by rewrite -PW addrK/= is_cpmap.
Qed.

Lemma leqoP (E F : 'QO(U,V)) :
  reflect (exists W : 'QO(U,V), (W : 'SO) + E = F) (E ⊑ F).
Proof.
rewrite leEsub/= -subv_ge0 geso0_cpE; apply/(iffP idP)=>[P1|[W PW]].
have P2: (F : 'SO) - (E : 'SO) \is cptn.
  apply/cptnP; split=>//; apply/tnmapP=>x.
  rewrite !soE linearB/= -[\Tr x]subr0 lerB//.
  by apply/tnmapP/cptn_tnmap/is_cptn.
  by apply/psdlf_trlf/cp_psdP/is_psdlf.
by exists (QOperation_Build P2); rewrite /= addrNK.
by rewrite -PW addrK is_cpmap.
Qed.

Lemma leso_preserve_order (E F : 'SO(U,V)) x:
  E ⊑ F -> (0 : 'End(U)) ⊑ x -> E x ⊑ F x.
Proof.
rewrite -subv_ge0=>/geso0_cpP P1.
rewrite -[in X in _ -> X]subv_ge0 -opp_soE -add_soE (CPMap_BuildE P1).
exact: cp_ge0.
Qed.

(* choinorm *)
Lemma choinorm_ge0_add (f g : 'SO(U,V)) : 
  ((0 : 'SO) ⊑ f) -> ((0 : 'SO) ⊑ g) ->
  choinorm (f + g) = choinorm f + choinorm g.
Proof.
rewrite !leso_mx /Order.le/=/MxLownerOrder.lownerle linear0 !subr0=>Pf Pg.
rewrite/choinorm linearD/= !psdmx_trnorm ?linearD/= ?mulrDl.
apply: psdmxD; [apply: Pf | apply: Pg]. apply: Pf. apply: Pg. by [].
Qed.

Lemma choinorm_cp_add (f g : 'CP(U,V)) : 
  choinorm ((f : 'SO) + g) = choinorm f + choinorm g.
Proof. apply: choinorm_ge0_add; apply/geso0_cpP/is_cpmap. Qed.

Lemma choinorm_ge0_sum (I : Type) (r : seq I) (P : pred I) (F : I -> 'SO(U,V)) :
  (forall i, (0 : 'SO) ⊑ F i) ->
  choinorm (\sum_(i <- r | P i) (F i : 'SO)) = \sum_(i <- r | P i) choinorm (F i).
Proof.
move=>PF.
elim: r=>[|a r IH]; first by rewrite !big_nil normv0.
rewrite !big_cons; case: (P a)=>//; rewrite choinorm_ge0_add ?IH//.
apply: sumv_ge0=>i _. apply: PF. 
Qed.

Lemma choinorm_cp_sum (I : Type) (r : seq I) (P : pred I) (F : I -> 'CP(U,V)) :
  choinorm (\sum_(i <- r | P i) (F i : 'SO)) = \sum_(i <- r | P i) choinorm (F i).
Proof. by apply: choinorm_ge0_sum=>i; apply/geso0_cpP/is_cpmap. Qed.

Lemma choinorm_ge0_le (f g : 'SO(U,V)) : ((0 : 'SO) ⊑ f) ->
  f ⊑ g -> choinorm f <= choinorm g.
Proof.
by move=>P1; rewrite -subv_ge0=>P2; 
  rewrite -[g](addrNK f) choinorm_ge0_add// lerDr normv_ge0.
Qed.

Lemma choinorm_qcP (f : 'SO(U,V)) : f \is cptp -> choinorm f = 1.
Proof.
move=>P; rewrite/choinorm psdmx_trnorm; first by apply: cpmap_so2choiP; apply/cptp_cpmap.
rewrite tr_ptrace2; move: P=>/cptpP[] _ /eqP->; rewrite mxtrace1 mulfV//.
apply/lt0r_neq0/dim_proper_gt0.
Qed.

Lemma choinorm_qoP (f : 'SO(U,V)) : f \is cptn -> choinorm f <= 1.
Proof.
move=>P; rewrite/choinorm psdmx_trnorm; first by apply: cpmap_so2choiP; apply/cptn_cpmap.
rewrite tr_ptrace2; move: P=>/cptnP[] _ /le_lownerE_psdtr/(_ _ (form_psd 1%:M)).
by rewrite mul1mx !adjmx1 !mulmx1 mxtrace1 ler_pdivrMr ?mul1r// dim_proper_gt0.
Qed.

Lemma choinorm_qc (f : 'QC(U,V)) : choinorm f = 1.
Proof. apply/choinorm_qcP/is_cptp. Qed.

Lemma choinorm_qo (f : 'QO(U,V)) : choinorm f <= 1.
Proof. apply/choinorm_qoP/is_cptn. Qed.

(* itnorm *)
Lemma itnorm_qc (f : 'QC(U,V)) : `| f : 'SO | = 1.
Proof.
apply: itnorm_def_ns; first by apply/is_cpmap.
move=>/=u Pu; rewrite psd_trfnorm; first by apply/cp_psdP/is_psdlf.
by rewrite qc_trlfE outp_trlf dotp_norm Pu expr1n.
exists [> chs_default_vect ; chs_default_vect <]; split.
by rewrite -normr_eq0 trfnormE outp_ns_norm oner_neq0.
rewrite psd_trfnorm; first by apply/cp_psdP/is_psdlf.
by rewrite qc_trlfE outp_trlf ns_dot trfnormE outp_ns_norm mulr1.
Qed.

Lemma itnorm_qcP (f : 'SO(U,V)) : f \is cptp ->  `| f | = 1.
Proof. by move=>Pf; move: (itnorm_qc (QChannel_Build Pf)). Qed.

Lemma itnorm_ge0_le (f g : 'SO(U,V)) : ((0 : 'SO) ⊑ f) ->
  f ⊑ g -> `| f | <= `| g |.
Proof.
move=>P1 P2; rewrite itnorm_ler_psd=>[|x Px|//]. by rewrite -geso0_cpE.
apply/(le_trans (y := `|g x|)); last by apply itnormP.
apply/trfnorm_ler. rewrite -psdlfE. move: P1=>/geso0_cpP Pf.
by move: (cp_psdP (CPMap_Build Pf) Px).
by apply/leso_preserve_order=>[//|]; rewrite -psdlfE.
Qed.

Lemma itnorm_qo (f : 'QO(U,V)) : `| f : 'SO | <= 1.
Proof.
apply: itnorm_ler_ns=>[|u Pu]; first by apply/is_cpmap.
rewrite psd_trfnorm. apply/cp_psdP/is_psdlf.
apply: (le_trans (qo_trlfE _ _)); first by apply/is_psdlf.
by rewrite outp_trlf dotp_norm Pu expr1n.
Qed.

Lemma itnorm_qoP (f : 'SO(U,V)) : f \is cptn -> `| f | <= 1.
Proof. by move=>Pf; move: (itnorm_qo (QOperation_Build Pf)). Qed.

Lemma itnorm_ge0_le1P (f : 'SO(U,V)) : ((0 : 'SO) ⊑ f) ->
  `|f : 'SO| <= 1 -> f \is cptn.
Proof.
move=>/geso0_cpP P1 P2; suff: ((CPMap_Build P1 : 'SO) \is cptn) by [].
apply/cp_isqoP=>x Px; rewrite -!psd_trfnorm=>[|//|]; first by apply/cp_psdP.
apply/(le_trans (itnormP _ _))/ler_piMl=>//.
Qed.

End KrausOp.

Lemma dqo_obsP U V (E : 'DQO(U,V)) x : x \is obslf -> E x \is obslf.
Proof.
move=>/obslf_lefP[] P1 P2; apply/obslf_lefP; split.
by apply/cp_ge0. by apply/(le_trans _ (dqo1_le1 E))/cp_preserve_order.
Qed.

Section QOConstruct.
Implicit Type (U V W : chsType).

(* abortso is cp, qo *)
Lemma abortso_formE U V : (0 : 'SO) = formso (0 : 'Hom(U,V)).
Proof. by apply/superopP=>x; rewrite !soE !comp_lfun0l. Qed.
Lemma dualso0 U V : dualso (0: 'SO(U,V)) = 0.
Proof. by rewrite abortso_formE dualso_formso linear0 -abortso_formE. Qed.
Lemma abortso_qo U V : (0 : 'SO(U,V)) \is cptn.
Proof.
apply/cptnP; split. by rewrite abortso_formE is_cpmap.
by apply/tnmapP=>x; rewrite soE linear0 psdlf_trlf ?is_psdlf.
Qed.
HB.instance Definition _ U V := isQOperation.Build U V 0 (abortso_qo U V).
HB.instance Definition _ U V := QOperation.copy (abortso U V) (0 : 'SO(U,V)).
Lemma abortso_dualtn U V : (0 : 'SO(U,V))^*o \is tnmap.
Proof. by rewrite dualso0 is_tnmap. Qed.
HB.instance Definition _ U V := CPMap_isDTNMap.Build U V 0 (abortso_dualtn U V).
HB.instance Definition _ U V := DualQO.copy (abortso U V) (0 : 'SO(U,V)).

(* idso is cp, qo, qc *)
Lemma idso_formE U : \:1 = formso (\1 : 'End(U)).
Proof. by apply/superopP=>x; rewrite !soE adjf1 comp_lfun1l comp_lfun1r. Qed.
Lemma dualso1 U : dualso (\:1 : 'SO(U)) = \:1.
Proof. by rewrite idso_formE dualso_formso adjf1. Qed.
Lemma idso_qc U : (\:1 : 'SO(U)) \is cptp.
Proof.
apply/cptpP; split. by rewrite idso_formE is_cpmap.
by apply/tpmapP=>x; rewrite soE.
Qed.
HB.instance Definition _ U := isQChannel.Build U U \:1 (idso_qc U).
Lemma idso_qu U : (\:1 : 'SO(U))^*o \is tpmap.
Proof. by rewrite dualso1 is_tpmap. Qed.
HB.instance Definition _ U := CPMap_isQUnital.Build U U \:1 (idso_qu U).

(* unitaryso is cp, qo, qc *)
Definition unitaryso U (f: 'FU(U)) := formso f.
HB.instance Definition _ U (f: 'FU(U)) := QChannel.on (unitaryso f).
HB.instance Definition _ U (f: 'FU(U)) := QUnital.on (unitaryso f).

Definition unitarysoE := formsoE.
Lemma unitaryso1 (U : chsType) : unitaryso (\1 : 'End(U)) = \:1.
Proof. by apply/superopP=>x; rewrite formsoE/= comp_lfun1l adjf1 comp_lfun1r soE. Qed.

Lemma dualso_unitary U (f : 'FU(U)) : 
  dualso (unitaryso f) = unitaryso (f^A).
Proof. by rewrite /unitaryso dualso_formso. Qed.

(* initialso is cp, qo, qc *)
Definition initialso (U : hermitianType) (v : U) :=
  krausso (fun i=>[> v ; @hermeb U i <]).
Lemma initialso_basis_out (U : hermitianType) (v a b : U)
  (F : finType) (o : 'ONB(F;U)) :
  krausso (fun i=>[> v ; o i <]) [> a ; b <] = [< b ; a >] *: [> v ; v <].
Proof.
rewrite kraussoE.
under eq_bigr do rewrite adj_outp outp_comp linearZl/= outp_comp scalerA.
rewrite -scaler_suml.
congr (_ *: _).
rewrite {2}(onb_vec o a) dotp_sumr.
by apply eq_bigr=>i _; rewrite dotpZr.
Qed.
Lemma initialso_onb (U : hermitianType) (v : U) (F : finType) (o : 'ONB(F;U)) :
  krausso (fun i=>[> v ; o i <]) = initialso v.
Proof.
apply/(so_onbP (@hermeb U))=>i j.
by rewrite /initialso !initialso_basis_out.
Qed.
HB.instance Definition _ U (v : U) := CPMap.on (initialso v).
Lemma initialso_tn U (v : 'PS(U)) : (@initialso U v) \is tnmap.
Proof.
apply/tnmapP=>x; rewrite soE linear_sum/=.
under eq_bigr do rewrite lftraceC comp_lfunA adj_outp outp_comp linearZl/= linearZ/=.
by rewrite -mulr_sumr -linear_sum/= -linear_sumlz/= sumonb_out 
  comp_lfun1l ler_piMl// ?ps_dot// psdf_trlf.
Qed.
HB.instance Definition _ U (v : 'PS(U)) := CPMap_isTNMap.Build U U 
  (initialso v) (initialso_tn v).
Lemma initialso_qc U (v : 'NS(U)) : (@initialso U v) \is tpmap.
Proof.
apply/tpmapP=>x; rewrite soE linear_sum/=. 
under eq_bigr do rewrite lftraceC comp_lfunA adj_outp outp_comp ns_dot scale1r.
by rewrite -linear_sum/= -linear_sumlz/= sumonb_out comp_lfun1l.
Qed.
HB.instance Definition _ U (v : 'NS(U)) := QOperation_isTPMap.Build U U 
  (initialso v) (initialso_qc v).

Lemma initialsoE (U : chsType) (v : U) x :
  initialso v x = \Tr x *: [> v ; v <].
Proof.
rewrite /initialso kraussoE (onb_trlf (@hermeb U) x)/= scaler_suml.
apply eq_bigr=>i _.
by rewrite adj_outp -comp_lfunA outp_compr outp_comp.
Qed.




Lemma dualso_initialE U (v : U) (x : 'End(U)) :
  dualso (initialso v) x = [<v : U ; x (v : U)>] *: \1.
Proof.
rewrite /initialso dualso_krausE.
under eq_bigr do rewrite adj_outp outp_compl outp_comp adj_dotEl.
by rewrite -linear_sum/= sumonb_out.
Qed.

(* ifso, cp - cp, qo - qo, qc - qc *)
Lemma ifso_cp U V W (F : finType) (f : F -> 'Hom(U, V)) (br : F -> 'CP(V, W)) :
  ifso f br \is cpmap.
Proof.
have ->: (fun x : F => br x : 'SO) = (fun x : F => krausso (krausop (br x))).
apply/funext=>i; exact: krausopE. 
by rewrite ifso_krausso is_cpmap.
Qed.
HB.instance Definition _ U V W (F : finType) f (br : F -> 'CP(V,W)) := 
  isCPMap.Build U W (ifso f br) (@ifso_cp U V W F f br).

Lemma ifso_tn U V W (F : finType) (f : 'TN(F;U,V)) (br : F -> 'QO(V, W)) :
  ifso f br \is tnmap.
Proof.
apply/tnmapP=>x; apply: (le_trans _ (tn_trlf_psd f (is_psdlf x))).
rewrite ifsoE linear_sum/= ler_sum// =>i _.
by apply/qo_trlfE; move: (is_psdlf x); rewrite !psdlfE; exact: gef0_formfV.
Qed.
HB.instance Definition _ U V W (F : finType) (f : 'TN(F;U,V)) (br : F -> 'QO(V, W)) := 
  CPMap_isTNMap.Build U W (ifso f br) (@ifso_tn U V W F f br).

Lemma ifso_tp U V W (F : finType) (f : 'QM(F;U,V)) (br : F -> 'QC(V, W)) :
  ifso f br \is tpmap.
Proof.
apply/tpmapP=>x; rewrite -[RHS](tp_trlf f) ifsoE linear_sum/=.
apply eq_bigr =>i _; apply/qc_trlfE.
Qed.
HB.instance Definition _ U V W (F : finType) (f : 'QM(F;U,V)) (br : F -> 'QC(V, W)) := 
  QOperation_isTPMap.Build U W (ifso f br) (@ifso_tp U V W F f br).

Lemma dualso_comp U V W (E : 'SO(U,V)) (F : 'SO(W,U)) :
  dualso (E :o F) = dualso F :o dualso E.
Proof.
apply/superopP=>A; apply/eqP/trlf_introl=>x.
by rewrite comp_soE -!dualso_trlfE comp_soE.
Qed.

Lemma dualso_compr U V W (E : 'SO(U,V)) (F : 'SO(V,W)) :
  dualso (E o: F) = dualso F o: dualso E.
Proof.
apply/superopP=>A; apply/eqP/trlf_introl=>x.
by rewrite comp_sorE -!dualso_trlfE comp_sorE.
Qed.

(* comp_so, cp - cp, qo - qo, qc - qc *)
Lemma comp_so_cp U V W (E: 'CP(U,V)) (F: 'CP(W,U)) :
  E :o F \is cpmap.
Proof. by rewrite krausopE (krausopE F) comp_krausso is_cpmap. Qed.
HB.instance Definition _ U V W (E: 'CP(U,V)) (F: 'CP(W,U)) := 
  isCPMap.Build W V (E :o F) (comp_so_cp E F).
Lemma comp_so_tn U V W (E: 'QO(U,V)) (F: 'QO(W,U)) :
  E :o F \is tnmap.
Proof.
apply/tnmapP=>x; apply: (le_trans _ (qo_trlfE F (is_psdlf x))).
by rewrite comp_soE qo_trlfE// cp_psdP ?is_psdlf.
Qed.
HB.instance Definition _ U V W (E: 'QO(U,V)) (F: 'QO(W,U)) := 
  CPMap_isTNMap.Build W V (E :o F) (comp_so_tn E F).
Lemma comp_so_tp U V W (E: 'QC(U,V)) (F: 'QC(W,U)) :
  E :o F \is tpmap.
Proof. by apply/tpmapP=>x; rewrite comp_soE !qc_trlfE. Qed.
HB.instance Definition _ U V W (E: 'QC(U,V)) (F: 'QC(W,U)) := 
  QOperation_isTPMap.Build W V (E :o F) (comp_so_tp E F).
Lemma comp_so_dualtn U V W (E: 'DQO(U,V)) (F: 'DQO(W,U)) :
  (E :o F)^*o \is tnmap.
Proof. by rewrite dualso_comp is_tnmap. Qed.
HB.instance Definition _ U V W (E: 'DQO(U,V)) (F: 'DQO(W,U)) := 
  CPMap_isDTNMap.Build W V (E :o F) (comp_so_dualtn E F).
Lemma comp_so_dualtp U V W (E: 'QU(U,V)) (F: 'QU(W,U)) :
  (E :o F)^*o \is tpmap.
Proof. by rewrite dualso_comp is_tpmap. Qed.
HB.instance Definition _ U V W (E: 'QU(U,V)) (F: 'QU(W,U)) := 
  DualQO_isUnitalMap.Build W V (E :o F) (comp_so_dualtp E F).

Lemma comp_sor_cp U V W (E: 'CP(U,V)) (F: 'CP(V,W)) :
  E o: F \is cpmap.
Proof. by rewrite comp_soErl is_cpmap. Qed.
HB.instance Definition _ U V W (E: 'CP(U,V)) (F: 'CP(V,W)) := 
  isCPMap.Build U W (E o: F) (comp_sor_cp E F).
Lemma comp_sor_tn U V W (E: 'QO(U,V)) (F: 'QO(V,W)) :
  E o: F \is tnmap.
Proof. by rewrite comp_soErl is_tnmap. Qed.
HB.instance Definition _ U V W (E: 'QO(U,V)) (F: 'QO(V,W)) := 
  CPMap_isTNMap.Build U W (E o: F) (comp_sor_tn E F).
Lemma comp_sor_tp U V W (E: 'QC(U,V)) (F: 'QC(V,W)) :
  E o: F \is tpmap.
Proof. by rewrite comp_soErl is_tpmap. Qed.
HB.instance Definition _ U V W (E: 'QC(U,V)) (F: 'QC(V,W)) := 
  QOperation_isTPMap.Build U W (E o: F) (comp_sor_tp E F).
Lemma comp_sor_dualtn U V W (E: 'DQO(U,V)) (F: 'DQO(V,W)) :
  (E o: F)^*o \is tnmap.
Proof. by rewrite dualso_compr is_tnmap. Qed.
HB.instance Definition _ U V W (E: 'DQO(U,V)) (F: 'DQO(V,W)) := 
  CPMap_isDTNMap.Build U W (E o: F) (comp_sor_dualtn E F).
Lemma comp_sor_dualtp U V W (E: 'QU(U,V)) (F: 'QU(V,W)) :
  (E o: F)^*o \is tpmap.
Proof. by rewrite dualso_compr is_tpmap. Qed.
HB.instance Definition _ U V W (E: 'QU(U,V)) (F: 'QU(V,W)) := 
  DualQO_isUnitalMap.Build U W (E o: F) (comp_sor_dualtp E F).

Lemma comp_so_ge0 (U V W : chsType) (h : 'SO(U,V)) (g : 'SO(W,U)) :
  0 <= h -> 0 <= g -> 0 <= h :o g.
Proof. 
by rewrite !geso0_cpE=>Ph Pg; rewrite (CPMap_BuildE Ph) (CPMap_BuildE Pg) is_cpmap.
Qed.

Lemma leso_comp2 (U V W : chsType) (f1 f2 : 'SO(U,V)) (g1 g2 : 'SO(W,U)) :
  0 <= f1 -> 0 <= g1 -> f1 <= f2 -> g1 <= g2 -> f1 :o g1 <= f2 :o g2.
Proof.
move=>Pf1 Pg1 Pf12 Pg12.
apply: (le_trans (y := f1 :o g2)); rewrite -subv_ge0 -?linearBr -?linearBl/=; apply: comp_so_ge0.
apply: Pf1. 1,2: by rewrite subv_ge0. apply: (le_trans Pg1 Pg12).
Qed.

Lemma leso_comp2l (U V W : chsType) (f : 'SO(U,V)) (g1 g2 : 'SO(W,U)) :
  0 <= f -> g1 <= g2 -> f :o g1 <= f :o g2.
Proof. by move=>Pf Pg; rewrite -subv_ge0 -linearBr/= comp_so_ge0 ?subv_ge0. Qed.

Lemma leso_comp2r (U V W : chsType) (f1 f2 : 'SO(U,V)) (g : 'SO(W,U)) :
  f1 <= f2 -> 0 <= g -> f1 :o g <= f2 :o g.
Proof. by move=>Pf Pg; rewrite -subv_ge0 -linearBl/= comp_so_ge0 ?subv_ge0. Qed.

(* part of tn / qm *)
Definition elemso U V (F : finType) (f : F -> 'Hom(U,V)) (i : F) := formso (f i).
Lemma elemso_qo U V (F : finType) (f : 'TN(F;U,V)) i : (@elemso U V F f i) \is cptn.
Proof.
apply/cptnP; split. apply/is_cpmap.
apply/tnmapP=>x; rewrite soE lftraceC comp_lfunA -{2}(comp_lfun1l x).
apply/lef_psdtr; last by apply is_psdlf.
apply: (le_trans _ (is_trnincr (s := f))); rewrite (bigD1 i)//= levDl sumv_ge0// =>j _.
by rewrite form_gef0.
Qed.
HB.instance Definition _ U V (F : finType) (f : 'TN(F;U,V)) i := 
  isQOperation.Build U V (elemso f i) (elemso_qo f i).

Lemma elemso_sum U V (F : finType) (f : F -> 'Hom(U,V)) :
  \sum_i (elemso f i) = krausso f.
Proof. by apply/superopP=>x; rewrite !soE; under eq_bigr do rewrite soE. Qed.

Lemma ifso_elemE U V W (F : finType) (f : F -> 'Hom(U,V)) (br : F -> 'SO(V, W)) x:
  ifso f br x = \sum_i ((br i :o elemso f i) x).
Proof. by under eq_bigr do rewrite comp_soE soE; rewrite ifsoE. Qed.

Lemma ifso_elem U V W (F : finType) (f : F -> 'Hom(U,V)) (br : F -> 'SO(V, W)):
  ifso f br = \sum_i (br i :o elemso f i).
Proof. by apply/superopP=>x; rewrite !soE ifso_elemE. Qed.

Lemma elemso_trlf U V (F : finType) (f : 'QM(F;U,V)) x :
  \sum_i \Tr ((elemso f i) x) = \Tr x.
Proof. under eq_bigr do rewrite soE; exact: qm_trlf. Qed.

Lemma dualso_if U V W (F : finType) (f : F -> 'Hom(U,V)) (br : F -> 'SO(V, W)) :
  dualso (ifso f br) = \sum_i dualso (br i :o (elemso f i)).
Proof. by rewrite ifso_elem linear_sum. Qed.


Lemma dualqmE U V (F : finType) (f : F -> 'Hom(U,V)) (O : F -> 'End(V)) :
  dualqm f O = \sum_i ((elemso f i)^*o (O i)).
Proof. by under eq_bigr do rewrite dualso_formE. Qed.

Lemma dualqm_trlfE U V (F : finType) (f : F -> 'Hom(U,V)) (O : F -> 'End(V)) (x : 'End(U)) :
  \sum_i \Tr ((elemso f i) x \o O i) = \Tr (x \o dualqm f O).
Proof.
rewrite /dualqm linear_sumr linear_sum. apply eq_bigr=>i _.
by rewrite dualso_trlfE dualso_formE.
Qed.

Lemma dualqm_trlfEV U V (F : finType) (f : F -> 'Hom(U,V)) (O : F -> 'End(V)) (x : 'End(U)) :
  \sum_i \Tr (O i \o (elemso f i) x) = \Tr (dualqm f O \o x).
Proof. by under eq_bigr do rewrite lftraceC; rewrite dualqm_trlfE lftraceC. Qed.

Lemma bool_index : index_enum bool = [:: true; false].
Proof. by rewrite /index_enum !unlock/=. Qed.

Lemma ifso_boolE U V W (M : bool -> 'Hom(U,V))
  (br : forall (b : bool), 'SO(V,W)) b x :
  ifso M br x = (br b :o elemso M b) x + (br (~~b) :o elemso M (~~b)) x.
Proof.
rewrite ifso_elemE bool_index !big_cons big_nil /= addr0.
by case: b=>[//|]; rewrite addrC.
Qed.
Global Arguments ifso_boolE [U V W M br].

Lemma ifso_bool U V W (M : bool -> 'Hom(U,V))
  (br : forall (b : bool), 'SO(V,W)) b :
  ifso M br = (br b :o elemso M b) + (br (~~b) :o elemso M (~~b)).
Proof. by apply/superopP=>x; rewrite soE -ifso_boolE. Qed.
Global Arguments ifso_bool [U V W M br].

Lemma abortso_eq0 U V : (@abortso U V) = 0.
Proof. by []. Qed.

Lemma addso_cp U V (E F : 'CP(U,V)) : (E : 'SO) + F \is cpmap.
Proof. by rewrite krausopE (krausopE F) addso_krausso is_cpmap. Qed.
HB.instance Definition _ U V (E F : 'CP(U,V)) := isCPMap.Build U V 
  ((E : 'SO) + F) (addso_cp E F).

Lemma sumso_cp U V F (r : seq F) (P : pred F) (f : F -> 'CP(U,V)) :
  \sum_(i <- r | P i) (f i : 'SO) \is cpmap.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cpmap.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (CPMap_BuildE IH) is_cpmap.
Qed.
HB.instance Definition _ U V F (r : seq F) (P : pred F) (f : F -> 'CP(U,V)) := 
  isCPMap.Build U V (\sum_(i <- r | P i) (f i : 'SO)) (sumso_cp r P f).

(* since the projection is bigop, and we already define the sum, the 
   canonical will be ignored, i.e., HB instance won't work *)
Lemma complso_cp U F (r : seq F) (P : pred F) (f : F -> 'CP(U)) :
  \compl_(i <- r | P i) (f i) \is cpmap.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cpmap.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (CPMap_BuildE IH) is_cpmap.
Qed.
Definition complso_cpE U F r P f := CPMap_BuildE (@complso_cp U F r P f).

Lemma complso_qo U F (r : seq F) (P : pred F) (f : F -> 'QO(U)) :
  \compl_(i <- r | P i) (f i) \is cptn.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptn.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QOperation_BuildE IH) is_cptn.
Qed.
Definition complso_qoE U F r P f := QOperation_Build (@complso_qo U F r P f).

Lemma complso_qc U F (r : seq F) (P : pred F) (f : F -> 'QC(U)) :
  \compl_(i <- r | P i) (f i) \is cptp.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptp.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QChannel_BuildE IH) is_cptp.
Qed.
Definition complso_qcE U F r P f := QChannel_Build (@complso_qc U F r P f).

Lemma complso_dqo U F (r : seq F) (P : pred F) (f : F -> 'DQO(U)) :
  (\compl_(i <- r | P i) (f i))^*o \is cptn.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptn.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (DualQO_BuildE IH) is_cptn.
Qed.
Definition complso_dqoE U F r P f := DualQO_Build (@complso_dqo U F r P f).

Lemma complso_qu U F (r : seq F) (P : pred F) (f : F -> 'QU(U)) :
  (\compl_(i <- r | P i) (f i))^*o \is cptp.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptp.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QUnital_BuildE IH) is_cptp.
Qed.
Definition complso_quE U F r P f := QUnital_Build (@complso_qu U F r P f).

Lemma comprso_cp U F (r : seq F) (P : pred F) (f : F -> 'CP(U)) :
  \compr_(i <- r | P i) (f i) \is cpmap.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cpmap.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (CPMap_BuildE IH) is_cpmap.
Qed.
Definition comprso_cpE U F r P f := CPMap_BuildE (@comprso_cp U F r P f).

Lemma comprso_qo U F (r : seq F) (P : pred F) (f : F -> 'QO(U)) :
  \compr_(i <- r | P i) (f i) \is cptn.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptn.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QOperation_BuildE IH) is_cptn.
Qed.
Definition comprso_qoE U F r P f := QOperation_BuildE (@comprso_qo U F r P f).
(* qo is ok, but cp won't work *)
HB.instance Definition _ U F (r : seq F) (P : pred F) (f : F -> 'QO(U)) := 
  isQOperation.Build U U (\compr_(i <- r | P i) (f i)) (comprso_qo r P f).

Lemma comprso_qc U F (r : seq F) (P : pred F) (f : F -> 'QC(U)) :
  \compr_(i <- r | P i) (f i) \is cptp.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptp.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QChannel_BuildE IH) is_cptp.
Qed.
Definition comprso_qcE U F r P f := QChannel_BuildE (@comprso_qc U F r P f).
(* qc is ok, but cp won't work *)
HB.instance Definition _ U F (r : seq F) (P : pred F) (f : F -> 'QC(U)) := 
  QOperation_isTPMap.Build U U (\compr_(i <- r | P i) (f i)) (cptp_tpmap (comprso_qc r P f)).

Lemma comprso_dqo U F (r : seq F) (P : pred F) (f : F -> 'DQO(U)) :
  (\compr_(i <- r | P i) (f i))^*o \is cptn.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptn.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (DualQO_BuildE IH) is_cptn.
Qed.
Definition comprso_dqoE U F r P f := DualQO_Build (@comprso_dqo U F r P f).
HB.instance Definition _ U F (r : seq F) (P : pred F) (f : F -> 'DQO(U)) := 
  isDualQO.Build U U (\compr_(i <- r | P i) (f i)) (comprso_dqo r P f).

Lemma comprso_qu U F (r : seq F) (P : pred F) (f : F -> 'QU(U)) :
  (\compr_(i <- r | P i) (f i))^*o \is cptp.
Proof.
elim: r=>[|x r IH]; first by rewrite big_nil is_cptp.
by rewrite big_cons; case: (P x)=>[|//]; rewrite (QUnital_BuildE IH) is_cptp.
Qed.
Definition comprso_quE U F r P f := QUnital_Build (@comprso_qu U F r P f).
HB.instance Definition _ U F (r : seq F) (P : pred F) (f : F -> 'QU(U)) := 
  DualQO_isUnitalMap.Build U U (\compr_(i <- r | P i) (f i)) (cptp_tpmap (comprso_qu r P f)).

End QOConstruct.

Section leso_extra.
Implicit Type (U V : chsType).

Lemma leso01 U : (0 : 'SO) ⊑ (\:1 : 'SO(U)).
Proof. by apply/cp_geso0. Qed.
Lemma qc_neq0 U V (E : 'QC(U,V)) : (E : 'SO) != 0.
Proof.
apply/eqP=>P; move: P=>/(f_equal (@dualso _ _))/superopP/(_ \1)/eqP.
by rewrite dualso0 qu1_eq1 soE oner_eq0.
Qed.
Lemma qc_gt0 U V (E : 'QC(U,V)) : (0 : 'SO) ⊏ E.
Proof. by rewrite lt_def qc_neq0 cp_geso0. Qed.
Lemma idso_neq0 U : (\:1 : 'SO(U)) != 0. Proof. exact: qc_neq0. Qed.
Lemma ltso01 U : (0 : 'SO(U)) ⊏ \:1. Proof. exact: qc_gt0. Qed.

Lemma so_neq0P U V (E : 'SO(U,V)) : 
  reflect (exists f, E f != 0) (E != 0).
Proof.
apply/(iffP negP); rewrite not_existsP; apply contra_not.
by move=>P; apply/eqP/superopP=>u; move: (P u)=>/negP; rewrite negbK soE=>/eqP.
by move=>/eqP-> x; rewrite soE/= eqxx.
Qed.


Lemma ge0_krausE U V (E : 'SO(U,V)) x : (0:'SO) ⊑ E ->
  E x = \sum_i ((krausop E i) \o x \o (krausop E i)^A)%VF.
Proof. by move=>/geso0_cpP P; move: (krausE (CPMap_Build P) x). Qed.


End leso_extra.

Section QOQMDenObs.
Implicit Type (U V: chsType).

Lemma qoge0 U V (E: 'QO(U,V)) : ((0 : 'SO) : 'QO) ⊑ E.
Proof. by rewrite leEsub/= cp_geso0. Qed.

Lemma cp_psdlf U V (E : 'CP(U,V)) (x : 'F+(U)) : E x \is psdlf.
Proof. apply/cp_psdP/is_psdlf. Qed.
HB.instance Definition _ U V (E : 'CP(U,V)) (x : 'F+(U)) := 
  isPsdLf.Build V (E x) (cp_psdlf E x).

Lemma dqo_obslf U V (E : 'DQO(U,V)) (O : 'FO(U)) : E O \is obslf.
Proof. by apply/dqo_obsP/is_obslf. Qed.
Canonical dqo_obsfType U V E O := ObsLf_Build (@dqo_obslf U V E O).

Lemma qo_denlf U V (E : 'QO(U,V)) (x : 'FD(U)) : E x \is denlf.
Proof.
apply/denlfP; split. apply/cp_psdP/denlf_psd/is_denlf.
apply: (le_trans _ (denf_trlf x)); apply/qo_trlfE/denlf_psd/is_denlf.
Qed.
Canonical qo_denfType U V E x := DenLf_Build (@qo_denlf U V E x).

Lemma qc_den1lf U V (E : 'QC(U,V)) (x : 'FD1(U)) : E x \is den1lf.
Proof.
apply/den1lfP; split. apply: cp_psdlf.
by rewrite qc_trlfE den1lf_trlf// is_den1lf.
Qed.
Canonical qc_den1fType U V E x := Den1Lf_Build (@qc_den1lf U V E x).


Canonical dualqm_obsfType U V F M O := ObsLf_Build (@dualqm_obslf U V F M O).

Lemma elem_sum_trlfE U V (F: finType) (M : 'QM(F;U,V)) x :
  \sum_i \Tr (elemso M i x) = \Tr x.
Proof. by rewrite -linear_sum/= -sum_soE elemso_sum qc_trlfE. Qed.

Lemma qo_ubound (U V: chsType) (E: 'QO(U,V)) : 
  (E : 'SO) ⊑ (choi2so (dim U)%:R%:M)%VF.
Proof.
move: (is_cptn E)=>/cptnP[P1 P2].
rewrite /= leso_mx choi2soK; apply (le_trans (lemx_psd_ub P1)).
apply/scalemx_le; rewrite tr_ptrace2; move: P2=>/lemx_trace P2.
by apply (le_trans P2); rewrite mxtrace_scalar.
Qed.

End QOQMDenObs.

Module QOCPO.

Section QOCPOProof.
Local Close Scope lfun_scope.
Variable (U V: chsType).
Local Open Scope classical_set_scope.

Local Notation qosort := (@QOperation.sort U V).

Definition qolub (u : nat -> 'QO(U,V)) :=
  match limn (qosort \o u) \is cptn =P true with
  | ReflectT is_qo => QOperation_Build is_qo
  | _ => (0 : 'SO(U,V))
  end.

Lemma chainqomap (u: nat -> 'QO(U,V)) :
  chain u -> nondecreasing_seq (qosort \o u).
Proof. by move=>/chain_homo P m n Pmn; move: (P _ _ Pmn). Qed.

Lemma chainqo_lb (u : nat -> 'QO(U,V)) : lbounded_by (0:'SO(U,V)) (qosort \o u).
Proof. by move=>i/=; rewrite cp_geso0. Qed.

Lemma chainqo_ub (u : nat -> 'QO(U,V)) : 
  ubounded_by (choi2so (dim U)%:R%:M)%VF (qosort \o u).
Proof. move=>i/=; apply qo_ubound. Qed.

Lemma lim_qo (u : nat -> 'QO(U,V)) : 
  cvgn (qosort \o u) -> [set x : 'SO(U,V) | x \is cptn] (limn (qosort \o u)).
Proof.
move=>P; apply: (@closed_cvg _ _ _ eventually_filter (qosort \o u) _ _ _ _)=>//.
apply closed_isqo. by apply: nearW=>x/=; apply is_cptn.
Qed.

Lemma chainqo_cvg : forall c : nat -> 'QO(U,V), chain c ->
  cvgn (qosort \o c).
Proof.
move=>c Pc. move: (chainqomap Pc) (chainqo_ub c)=>P1 P2.
by apply (vnondecreasing_is_cvgn P1 P2).
Qed.

Lemma qolub_lub : forall c : nat -> 'QO(U,V), chain c -> (forall i, c i ⊑ qolub c) 
  /\ (forall x, (forall i, c i ⊑ x) -> qolub c ⊑ x).
Proof.
move=>c Pc. move: (chainqomap Pc) (chainqo_cvg Pc)=>P1 P3.
move: (nondecreasing_cvgn_lev P1 P3)=>P4.
rewrite /qolub; case: eqP=>P5; last by exfalso; apply P5; apply lim_qo.
split. by move=>i; rewrite leEsub/= P4.
move=>x Px. rewrite leEsub/=.
by apply: (@limn_lev _ _ _ (qosort x) _ P3)=>i; move: (Px i).
Qed.

Lemma qolub_ub : forall c : nat -> 'QO(U,V), chain c -> (forall i, c i ⊑ qolub c).
Proof. by move=>c /qolub_lub=>[[P1]]. Qed.

Lemma qolub_least : forall c : nat -> 'QO(U,V), 
  chain c -> forall x, (forall i, c i ⊑ x) -> qolub c ⊑ x.
Proof. by move=>c /qolub_lub=>[[_ ]]. Qed.

Definition qo_cpoMixin := isCpo.Build ring_display 'QO(U,V) 
  (@qoge0 U V) qolub_ub qolub_least.

End QOCPOProof.

Module Exports.

HB.instance Definition _ (U V : chsType) := (@qo_cpoMixin U V).

Lemma qolubE (U V : chsType) : forall c : nat -> 'QO(U,V), 
  chain c -> limn ((@QOperation.sort U V) \o c)%FUN = lub c.
Proof.
move=>c Pc. rewrite /lub/= /qolub. case: eqP=>//.
by move: (chainqo_cvg Pc)=>/lim_qo/= ->.
Qed.

End Exports.
End QOCPO.

Import QOCPO.Exports.

Fixpoint whileso_iter (U: chsType) (M: bool -> 'End(U)) (b : bool) (D: 'SO(U)) (n : nat) :=
  match n with
  | O => (0 : 'SO(U))
  | S n => ifso M (fun b' => if b' == b then (whileso_iter M b D n) :o D else \:1)
  end.

HB.lock Definition whileso (U: chsType) (M: bool -> 'End(U)) b (D: 'SO(U)) :=
  limn (whileso_iter M b D).

Section QOWhile.
Variable (U: chsType).
Local Open Scope lfun_scope.

Fixpoint whileso_incr (M: bool -> 'End(U)) (b : bool) (D: 'SO(U)) (n : nat) :=
  match n with
  | O => \:1
  | S n => (whileso_incr M b D n) :o (D :o (elemso M b)) 
  end.

Lemma whileso_incrED (M: bool -> 'End(U)) b (D: 'SO(U)) n :
  (whileso_incr M b D n.+1) = (whileso_incr M b D n) :o (D :o (elemso M b)).
Proof. by []. Qed.

Lemma whileso_incrE (M: bool -> 'End(U)) b (D: 'SO(U)) n :
  (whileso_incr M b D n.+1) = (D :o (elemso M b)) :o (whileso_incr M b D n).
Proof.
elim: n=>[|n IH]. by rewrite /= comp_so1l comp_so1r.
by rewrite whileso_incrED {1}IH whileso_incrED !comp_soA.
Qed.

Lemma neqb (b : bool) : ~~ b == b = false.
Proof. by case: b. Qed.

Lemma whileso_iter_incrEx (M: bool -> 'End(U)) b (D: 'SO(U)) (n: nat) x :
  whileso_iter M b D n x = (elemso M (~~b)) (\sum_(i < n) (whileso_incr M b D i x)).
Proof.
elim: n x=>[x|n IH x]; first by rewrite big_ord0 linear0 /= soE.
rewrite (ifso_boolE b) eqxx neqb -/whileso_iter !comp_soE soE big_ord_recl /= IH.
rewrite -linearD/= soE addrC. do 2 f_equal. 
apply eq_bigr=>i _. by rewrite !comp_soE.
Qed.

Lemma whileso_iter_incrE (M: bool -> 'End(U)) b (D: 'SO(U)) (n: nat) :
  whileso_iter M b D n = (elemso M (~~b)) :o (\sum_(i < n) (whileso_incr M b D i)).
Proof. by apply/superopP=>x; rewrite soE sum_soE whileso_iter_incrEx. Qed.

Lemma whileso_iterEx (M: bool -> 'End(U)) b (D: 'SO(U)) (n: nat) x :
  whileso_iter M b D n.+1 x = whileso_iter M b D n x + 
    ((elemso M (~~b)) :o (whileso_incr M b D n)) x.
Proof. by rewrite !whileso_iter_incrEx big_ord_recr/= linearD comp_soE. Qed.

Lemma whileso_iterE (M: bool -> 'End(U)) b (D: 'SO(U)) (n: nat) :
  whileso_iter M b D n.+1 = whileso_iter M b D n + 
    ((elemso M (~~b)) :o (whileso_incr M b D n)).
Proof. by apply/superopP=>x; rewrite soE whileso_iterEx. Qed.

Lemma whilso_incr_cp (M: bool -> 'End(U)) b (D: 'CP(U)) (n : nat) :
  whileso_incr M b D n \is cpmap.
Proof.
elim: n=>[|n IH]; first by rewrite /= is_cpmap.
by rewrite whileso_incrE (CPMap_BuildE IH) is_cpmap.
Qed.
HB.instance Definition _ (M: bool -> 'End(U)) b (D: 'CP(U)) (n : nat) :=
  isCPMap.Build U U (whileso_incr M b D n) (whilso_incr_cp M b D n).

Lemma whilso_incr_tn (M: 'TN(bool;U)) b (D: 'QO(U)) (n : nat) :
  whileso_incr M b D n \is tnmap.
Proof.
apply/cptn_tnmap; elim: n=>[|n IH]; first by rewrite /= is_cptn.
by rewrite whileso_incrE (QOperation_BuildE IH) is_cptn.
Qed.
HB.instance Definition _ (M: 'TN(bool;U)) b (D: 'QO(U)) (n : nat) :=
  CPMap_isTNMap.Build U U (whileso_incr M b D n) (whilso_incr_tn M b D n).

Lemma whileso_iter_cp (M: bool -> 'End(U)) b (D: 'CP(U)) (n : nat) :
  whileso_iter M b D n \is cpmap.
Proof.
elim: n=>[|n IH]; first by rewrite /= is_cpmap.
by rewrite whileso_iterE (CPMap_BuildE IH) is_cpmap.
Qed.
HB.instance Definition _ (M: bool -> 'End(U)) b (D: 'CP(U)) (n : nat) :=
  isCPMap.Build U U (whileso_iter M b D n) (whileso_iter_cp M b D n).

(* match : makes canonical of ifso fails *)
Lemma whileso_iter_tn (M: 'TN(bool;U)) b (D: 'QO(U)) (n : nat) :
  whileso_iter M b D n \is tnmap.
Proof.
apply/cptn_tnmap; elim: n=>[|n IH/=]; first by rewrite /= is_cptn.
suff ->: (fun b' => if b' == b then whileso_iter M b D n :o D else \:1)
  = (fun b' => if b' == b then ((QOperation_Build IH) :o D : 'QO) else (\:1 : 'QO)).
apply: is_cptn. by apply/funext=>b'; case: eqP.
Qed.
HB.instance Definition _ (M: 'TN(bool;U)) b (D: 'QO(U)) (n : nat) :=
CPMap_isTNMap.Build U U (whileso_iter M b D n) (whileso_iter_tn M b D n).

(* whileso_iter is nondecreasing *)
Lemma whileso_iter_chain (M: bool -> 'End(U)) b (D: 'CP(U)) : chain (whileso_iter M b D).
Proof. by rewrite /chain=>i; rewrite whileso_iterE levDl; apply/cp_geso0. Qed.

Lemma whileso_iter_homo (M: bool -> 'End(U)) b (D: 'CP(U)) : 
  nondecreasing_seq (whileso_iter M b D).
Proof. by apply/chain_homo/whileso_iter_chain. Qed.

Lemma whileso_iter_ub (M: 'TN(bool;U)) b (D: 'QO(U)) : 
  ubounded_by (choi2so (dim U)%:R%:M) (whileso_iter M b D).
Proof. by move=>i; apply/qo_ubound. Qed.

Lemma whileso_is_cvg (M: 'TN(bool;U)) b (D: 'QO(U)) : 
  cvgn (whileso_iter M b D).
Proof.
apply: (vnondecreasing_is_cvgn (whileso_iter_homo _ b _) (whileso_iter_ub M b D)).
Qed.

Lemma whileso_cvgn (M: 'TN(bool;U)) b (D: 'QO(U)) : 
  (whileso_iter M b D @ \oo --> whileso M b D)%classic.
Proof. by rewrite whileso.unlock; exact: whileso_is_cvg. Qed.

Lemma whileso_qo (M: 'TN(bool;U)) b (D: 'QO(U)) :
  whileso M b D \is cptn.
Proof.
rewrite whileso.unlock.
suff : [set x : 'SO(U) | x \is cptn]%classic (limn (whileso_iter M b D)) by [].
apply: (@closed_cvg _ _ _ eventually_filter (whileso_iter M b D) _ _ _ _)=>//.
apply closed_isqo. by apply: nearW=>x/=; apply is_cptn.
by apply whileso_is_cvg.
Qed.
HB.instance Definition _ (M: 'TN(bool;U)) b (D: 'QO(U)) := 
  isQOperation.Build U U (whileso M b D) (whileso_qo M b D).

Lemma whileso_ub (M: 'TN(bool;U)) b (D: 'QO(U)) i : whileso_iter M b D i ⊑ whileso M b D.
Proof.
rewrite whileso.unlock.
apply/(nondecreasing_cvgn_lev (whileso_iter_homo _ b _))/whileso_is_cvg.
Qed.

Lemma whileso_least (M: 'TN(bool;U)) b (D: 'QO(U)) x :
  (forall i, whileso_iter M b D i ⊑ x) -> whileso M b D ⊑ x.
Proof. by move=>/(limn_lev (@whileso_is_cvg M b D)); rewrite whileso.unlock. Qed.

Lemma whileso_lim (M: bool -> 'End(U)) b (D: 'SO(U)) : 
  limn (whileso_iter M b D) = whileso M b D.
Proof. by rewrite whileso.unlock. Qed.

End QOWhile.

Section QOWhileRanking.
Variable (U: chsType) (M: 'TN(bool;U)) (b: bool) (D: 'QO(U)).

Definition ranking_function (P: 'FO(U)) 
(t : C -> 'FD(U) -> nat) :=
  forall e, e > 0 ->
  (forall x : 'FD(U), (t e ((D :o elemso M b) x : 'FD) <= t e x)%N /\
  (\Tr (P \o x) >= e -> (t e ((D :o elemso M b) x : 'FD) < t e x)%N)).


Lemma nat_well_founded (tt : nat -> nat) : 
  (forall n : nat, (tt n.+1 < tt n)%N) -> False.
Proof.
move=>H.
have P n: (tt n >= 0 -> tt n <= tt 0 - n)%N.
elim: n=>[_|n IH]. by rewrite subn0.
move=>P1. move: (leq_ltn_trans P1 (H _))=> P3.
move: {+}P3=>/ltnW/IH P2. move: (leq_trans P3 P2)=>P4.
rewrite -(leq_add2r 1) addn1. apply (leq_trans (H _)).
apply (leq_trans P2).
rewrite -addn1 -subnA. by rewrite addn1. 
rewrite -leq_psubRL//. by rewrite addn1 subn1.
move: (leq0n (tt (tt 0%N)))=>/P. rewrite subnn leqn0=>/eqP P1.
move: (H (tt 0%N)). by rewrite P1.
Qed.

Fixpoint minpred (P : nat -> bool) m :=
  if (P m) then
    match m with
    | O => 0%N
    | S m' => (minpred P m')
    end
  else m.+1.

Lemma minpred0 (P : nat -> bool) m : ((minpred P m) <= m.+1)%N.
Proof.
elim: m=>[/=|n IH/=]. by case: (P 0%N).
case: (P n.+1)=>//. by apply (leq_trans IH).
Qed.

Lemma minpred6 (P : nat -> bool) m : P m -> ((minpred P m) <= m)%N.
Proof.
case: m=>/=. by move=>->.
move=>n ->. apply minpred0.
Qed.

Lemma minpred5 (P : nat -> bool) m n : ((minpred P m) <= n)%N -> (n <= m)%N -> P n.
Proof.
elim: m. rewrite /=leqn0=>+/eqP P1. rewrite P1; by case E: (P 0%N).
move=>m IH. rewrite /=. case E: (P m.+1).
rewrite [in X in _ -> X]leq_eqVlt. case: eqP=>[->//|_ P1/= P2].
by apply IH.
move=>P1 P2. move: (leq_ltn_trans P2 P1). by rewrite ltnn.
Qed.

Lemma discrete_nat : @nbhs nat _ = principal_filter.
Proof. exact: nbhs_principalE. Qed.

Lemma nat_hausdorff : hausdorff_space nat.
Proof. exact: discrete_hausdorff. Qed.

Lemma minpred4 (P : nat -> bool) m : 
  (forall n, (m <= n)%N -> P n) -> limn (minpred P) = minpred P m.
Proof.
move=>H.
suff: ((minpred P) @ \oo --> (minpred P m))%classic.
by move/(cvg_lim nat_hausdorff)=>/=->.
rewrite -(cvg_shiftn m)/=.
have->: (fun n : nat => minpred P (n + m)) = (fun=>minpred P m).
apply/funext=>x. elim: x=>[|n IH]. by rewrite add0n.
by rewrite addSn/= H ?IH// leqW// leq_addl.
apply: cvg_cst.
Qed.

Lemma minpredP (P : nat -> bool) m :
  (forall n, (m <= n)%N -> P n) -> (limn (minpred P) <= m)%N.
Proof. move=>H. rewrite (minpred4 H) minpred6// H//. Qed.

Lemma minpred2 (P : nat -> bool) m :
  (forall n, (m <= n)%N -> P n) -> (forall n, (n >= (limn (minpred P)))%N -> P n).
Proof.
move=>H n. rewrite (minpred4 H)=>P1.
case E: (~~ (n < m))%N. move: E. rewrite -leqNgt. apply H.
move: E=>/negbFE/ltnW. by apply minpred5.
Qed.

Lemma minpred3 (P : nat -> bool) m :
  (forall n, (m <= n)%N -> P n) -> (forall n, ~~ P n -> (n < (limn (minpred P)))%N).
Proof.
move=>H n. apply contraNT. rewrite -leqNgt. apply (minpred2 H).
Qed.

Lemma rankingP (P: 'FO(U)) :
  (exists t, ranking_function P t) <-> 
  (forall x : 'FD(U), (fun n=>\Tr (P \o (whileso_incr M b D n) x)) @ \oo --> 0)%classic.
Proof.
have P0 : forall n (y : 'FD(U)), (whileso_incr M b D n.+1 y) = 
  (D :o elemso M b) (whileso_incr M b D n y : 'FD) :> 'FD.
by move=>n y; apply/val_inj; rewrite /= -whileso_incrED whileso_incrE soE.
split.
apply: contraPP. rewrite -existsNP -forallNP=>[[y Px] t].
move: Px. rewrite ccvgn_subseqPN=>[[e [h [Ph [egt0 /= Pn]]]]].
rewrite /ranking_function -existsNP.
exists e. rewrite not_implyP.
split=>//. move=>/all_and2 [P11 P12].
pose t1 n := t e (whileso_incr M b D n y : 'FD).
have Pt1 n : (t1 n.+1 <= t1 n)%N by rewrite /t1 P0 P11.
have Pt2 : forall m n, (n >= m -> t1 n <= t1 m)%N.
move=>m n /subnK => <-. elim: (n - m)%N => //= l ih.
rewrite addSn. apply: (leq_trans _ ih). apply Pt1. 
pose tt n := (t1 (h n)).
have Pc: forall n, (tt n.+1 < tt n)%N.
move=>n. rewrite /tt.
apply: (@leq_ltn_trans (t1 (h n).+1)).
by apply Pt2. rewrite /t1 P0. apply P12.
rewrite -[X in _ <= X]ger0_norm. apply trlfM_ge0; rewrite -psdlfE.
apply/obslf_psd/is_obslf. apply/denlf_psd/is_denlf.
by move: (Pn n); rewrite subr0.
apply (nat_well_founded Pc).
move=>H1.
pose Q c (x : 'FD(U)) := (fun n=> \Tr (P \o (whileso_incr M b D n) x) < c).
exists (fun c x => (limn (minpred (Q c x)))).
split.
all: move: (H1 x); rewrite ccvgn_limnP=>/(_ _ H)[N Pn];
have P1: (forall n, (N <= n)%N -> Q e x n)
by move=>n len; move: (Pn n len); rewrite /Q subr0 -[X in _ -> X < _]ger0_norm// 
?trlfM_ge0//=; [apply/obsf_ge0 | apply/denf_ge0].
all: have P3 n : Q e x n.+1 = (Q e ((D :o elemso M b) x : 'FD) n)
by rewrite /Q whileso_incrED/= soE.
move: (minpred2 P1)=>P2. apply/minpredP=>n len. rewrite -P3.
apply P2. apply (leq_trans len). by [].
move: (minpred2 P1)=>P2 P4.
have P5: (limn (minpred (Q e x)) > 0)%N.
apply (minpred3 P1). rewrite /Q -real_leNgt/= ?soE//.
by apply gtr0_real. by apply ger0_real; apply: (le_trans _ P4); apply/ltW.
have P7 : forall n m, (n <= m = (n.+1 <= m.+1))%N. by [].
suff P6: limn (minpred (Q e x)) = (limn (minpred (Q e x))).-1.+1.
rewrite P6/= -P7.  
apply/minpredP=>n. rewrite -P3 -ltnS -P6. apply P2.
rewrite  -[_.-1.+1]addn1 -subn1 subnK//.
Qed.

End QOWhileRanking.
(* for quantum programs, we mostly work while. 
Instead of introducing the completeNormedModType of lfun, 
we provide a some lemmas to lim while *)

Section QOWhileLim.
Local Open Scope classical_set_scope.

Lemma while_sf_cvg (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U)) (f: 'End(U) -> C) x :
  scalar f -> ((fun n=>f ((whileso_iter M b D n) x)) @ \oo --> f (whileso M b D x))%classic.
Proof. move=>sf; apply: linear_cvgP=>//; apply: so_cvgl; apply/whileso_cvgn. Qed.

Lemma while_sf_is_cvg (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) (f: 'End(U) -> C) x :
  scalar f -> cvgn (fun n=>f ((whileso_iter M b D n) x)).
Proof. move=>sf; apply: linear_is_cvgP=>//; apply: so_is_cvgl; apply/whileso_is_cvg. Qed.

Lemma while_sf_lim (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) (f: 'End(U) -> C) x :
  scalar f -> limn (fun n=>f ((whileso_iter M b D n) x)) = f (whileso M b D x).
Proof. move=>P. apply/cvg_lim. apply/Chausdorff. by apply/while_sf_cvg. Qed.

Lemma while_sf_ge_near (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) (c: nat -> C) x :
  scalar f -> cvgn c -> (\forall n \near \oo, c n <= f ((whileso_iter M b D n) x))
  -> limn c <= f (whileso M b D x).
Proof.
by move=>sf cc Pn; rewrite -while_sf_lim//; 
apply/ler_climn_near=>[//||//]; apply/while_sf_is_cvg.
Qed.

Lemma while_sf_ge (U: chsType) (M: 'TN(bool;U)) b
        (D: 'QO(U,U)) (f: 'End(U) -> C) (c: nat -> C) x :
  scalar f -> cvgn c -> (forall n, c n <= f ((whileso_iter M b D n) x))
  -> limn c <= f (whileso M b D x).
Proof.
move=>sf cc Pn; rewrite -while_sf_lim//;
apply/ler_climn=>[//||//]; by apply/while_sf_is_cvg.
Qed.

Lemma while_sf_ge_cst_near (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) c x :
  scalar f -> (\forall n \near \oo, c <= f ((whileso_iter M b D n) x))
  -> c <= f (whileso M b D x).
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite ccvgn_limnE=>[[{5}<- P1]] P2 P3; by apply while_sf_ge_near.
Qed.

Lemma while_sf_ge_cst (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) c x :
  scalar f -> (forall n, c <= f ((whileso_iter M b D n) x))
  -> c <= f (whileso M b D x).
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite ccvgn_limnE=>[[{4}<- P1]] P2 P3; by apply while_sf_ge.
Qed.

Lemma while_sf_le_near (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) (c: nat -> C) x :
  scalar f -> cvgn c
  -> (\forall n \near \oo, f ((whileso_iter M b D n) x) <= c n)
  -> f (whileso M b D x) <= limn c.
Proof.
move=>sf cc Pn; rewrite -while_sf_lim//.
by apply/ler_climn_near=>[|//|//]; apply/while_sf_is_cvg.
Qed.

Lemma while_sf_le (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) (c: nat -> C) x :
  scalar f -> cvgn c -> (forall n, f ((whileso_iter M b D n) x) <= c n)
  -> f (whileso M b D x) <= limn c.
Proof.
move=>sf cc Pn; rewrite -while_sf_lim//;
apply/ler_climn=>[|//|//]; by apply/while_sf_is_cvg.
Qed.

Lemma while_sf_le_cst_near (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) c x :
  scalar f -> (\forall n \near \oo, f ((whileso_iter M b D n) x) <= c)
  -> f (whileso M b D x) <= c.
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite ccvgn_limnE=>[[{5}<- P1]] P2 P3; by apply while_sf_le_near.
Qed.

Lemma while_sf_le_cst (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'End(U) -> C) c x :
  scalar f -> (forall n, f ((whileso_iter M b D n) x) <= c)
  -> f (whileso M b D x) <= c.
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite ccvgn_limnE=>[[{4}<- P1]] P2 P3; by apply while_sf_le.
Qed.

Lemma while_sf_eq_near (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f g : 'End(U) -> C) m x c :
  scalar f -> scalar g -> (\forall n \near \oo, 
    f ((whileso_iter M b D n) x) + c = g ((whileso_iter M b D (n+m)%N) x))
  -> f (whileso M b D x) + c = g (whileso M b D x).
Proof.
move=>sf sg /(lim_eq_near (@norm_hausdorff _ _)).
rewrite climnD. by apply while_sf_is_cvg. apply: is_ccvgn_cst.
rewrite climn_cst while_sf_lim// =>->.
move: (@while_sf_cvg _ M b D _ x sg).
by rewrite -(cvg_shiftn m)=>/(cvg_lim (@Chausdorff _)).
Qed.

Lemma while_lf_cvg (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) x :
  ((fun n=>f ((whileso_iter M b D n) x)) @ \oo --> f (whileso M b D x))%classic.
Proof.
apply: continuous_cvg. apply: linear_continuous.
apply: so_cvgl. apply whileso_cvgn.
Qed.

Lemma while_lf_is_cvg (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) x :
  cvgn (fun n=>f ((whileso_iter M b D n) x)).
Proof. by apply/cvg_ex; exists (f (whileso M b D x)); apply while_lf_cvg. Qed.

Lemma while_lf_lim (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) x :
  limn (fun n=>f ((whileso_iter M b D n) x)) = f (whileso M b D x).
Proof. apply/cvg_lim. apply/norm_hausdorff. by apply/while_lf_cvg. Qed.

Lemma while_lf_ge_near (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) (c: nat -> 'End(V)) x :
  cvgn c -> (\forall n \near \oo, c n ⊑ f ((whileso_iter M b D n) x))
  -> limn c ⊑ f (whileso M b D x).
Proof.
by move=>cc Pn; rewrite -while_lf_lim//; 
apply/lev_limn_near=>[//||//]; apply/while_lf_is_cvg.
Qed.

Lemma while_lf_ge (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) (c: nat -> 'End(V)) x :
  cvgn c -> (forall n, c n ⊑ f ((whileso_iter M b D n) x))
  -> limn c ⊑ f (whileso M b D x).
Proof.
move=>cc Pn; rewrite -while_lf_lim//;
apply/lev_limn=>[//||//]; by apply/while_lf_is_cvg.
Qed.

Lemma while_lf_ge_cst_near (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) c x :
  (\forall n \near \oo, c ⊑ f ((whileso_iter M b D n) x))
  -> c ⊑ f (whileso M b D x).
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite cvgn_limnE. apply: norm_hausdorff.
move=>[{5}<- P1] P3; by apply while_lf_ge_near.
Qed.

Lemma while_lf_ge_cst (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) c x :
  (forall n, c ⊑ f ((whileso_iter M b D n) x))
  -> c ⊑ f (whileso M b D x).
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite cvgn_limnE. apply norm_hausdorff.
move=>[{4}<- P1] P3; by apply while_lf_ge.
Qed.

Lemma while_lf_le_near (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) (c: nat -> 'End(V)) x :
  cvgn c -> (\forall n \near \oo, f ((whileso_iter M b D n) x) ⊑ c n)
  -> f (whileso M b D x) ⊑ limn c.
Proof.
move=>cc Pn; rewrite -while_lf_lim//.
by apply/lev_limn_near=>[|//|//]; apply/while_lf_is_cvg.
Qed.

Lemma while_lf_le (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) (c: nat -> 'End(V)) x :
  cvgn c -> (forall n, f ((whileso_iter M b D n) x) ⊑ c n)
  -> f (whileso M b D x) ⊑ limn c.
Proof.
move=>cc Pn; rewrite -while_lf_lim//;
apply/lev_limn=>[|//|//]; by apply/while_lf_is_cvg.
Qed.

Lemma while_lf_le_cst_near (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) c x :
  (\forall n \near \oo, f ((whileso_iter M b D n) x) ⊑ c)
  -> f (whileso M b D x) ⊑ c.
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite cvgn_limnE. apply norm_hausdorff.
move=>[{5}<- P1] P2; by apply while_lf_le_near.
Qed.

Lemma while_lf_le_cst (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f: 'Hom('End(U), 'End(V))) c x :
  (forall n, f ((whileso_iter M b D n) x) ⊑ c)
  -> f (whileso M b D x) ⊑ c.
Proof.
have: ((fun n:nat=>c) @ \oo --> c)%classic by apply: cvg_cst.
rewrite cvgn_limnE. apply norm_hausdorff.
move=>[{4}<- P1] P2; by apply while_lf_le.
Qed.

Lemma while_lf_eq_near (U V: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) 
  (f g : 'Hom('End(U), 'End(V))) m x c :
  (\forall n \near \oo, f ((whileso_iter M b D n) x) + c = g ((whileso_iter M b D (n+m)%N) x))
  -> f (whileso M b D x) + c = g (whileso M b D x).
Proof.
move=>/(lim_eq_near (@norm_hausdorff _ _)).
rewrite limD. by apply while_lf_is_cvg. apply: is_cvg_cst.
rewrite lim_cst ?while_lf_lim// =>->.
move: (@while_lf_cvg _ _ M b D g x).
by rewrite -(cvg_shiftn m)=>/(cvg_lim (@norm_hausdorff _ _)).
Qed.

Lemma whileso_fixpoint (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) : 
  whileso M b D = ifso M (fun b'=> if b' == b then whileso M b D :o D
  else idso).
Proof.
apply/so_psdP=>x. rewrite psdlfE=>Px.
rewrite (ifso_boolE b) eqxx neqb !comp_soE soE.
apply/eqP. rewrite eq_le. apply/andP. split.
2: rewrite -levBrDr.
all: rewrite -[X in X ⊑ _]id_lfunE;
  apply/while_lf_le_cst=>n; rewrite lfunE/=.
case: n=>[|n]; first by rewrite /= soE addv_ge0=>[||//]; 
  [apply/cp_ge0/cp_ge0/cp_ge0 | apply/cp_ge0].
2: move: (whileso_ub M b D n.+1)=>/leso_preserve_order/(_ Px); 
  rewrite levBrDr; apply le_trans.
all: rewrite /= (ifso_boolE b) eqxx neqb !comp_soE soE levD2r.
2: by apply lexx.
apply/leso_preserve_order. apply/whileso_ub. by apply/cp_ge0/cp_ge0.
Qed.

Lemma whileso_incr_while (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) n :
  whileso M b D :o (whileso_incr M b D n) = whileso M b D - whileso_iter M b D n.
Proof.
elim: n=>[|n IH]; first by rewrite /= comp_so1r subr0.
rewrite whileso_incrE whileso_iterE opprD addrA -IH -linearBl/= !comp_soA.
f_equal.
by rewrite {2}whileso_fixpoint (ifso_bool b) eqxx neqb comp_so1l addrK.
Qed.

Lemma whileso_incr_whileE (U: chsType) (M: 'TN(bool;U)) b (D: 'QO(U,U)) n x :
  whileso M b D (whileso_incr M b D n x) = whileso M b D x - whileso_iter M b D n x.
Proof. by move: (whileso_incr_while M b D n)=>/superopP/(_ x); rewrite !soE. Qed.

Lemma whileso_iter_leso (U : chsType) (M : bool -> 'End(U)) (b : bool) (c1 c2 : 'CP(U)) :
  (c1 : 'SO) <= c2 -> forall n, whileso_iter M b c1 n <= whileso_iter M b c2 n.
Proof.
move=>P; elim; first by rewrite /= lexx.
move=>n Pn. rewrite /= !(ifso_bool b) eqxx/= neqb levD ?lexx=>[|//|//].
apply: leso_comp2r; last by apply: cp_geso0.
apply: leso_comp2. 1,2: apply: cp_geso0. apply: Pn. apply: P.
Qed.

Lemma whileso_leso (U : chsType) (M : 'TN(bool;U)) (b : bool) (c1 c2 : 'QO(U)) :
  (c1 : 'SO) <= c2 -> whileso M b c1 <= whileso M b c2.
Proof.
move=>Pc; rewrite whileso.unlock.
apply: lev_limn=>[||n]. 1,2: apply: whileso_is_cvg.
by apply: whileso_iter_leso.
Qed.

Lemma whileso_iter_continuous (U : chsType) (M : bool -> 'End(U)) b n :
  continuous (@whileso_iter U M b ^~ n).
Proof.
move=>/= x; rewrite /continuous_at.
elim: n.  rewrite /=; apply: cvg_cst. apply: nbhs_filter.
move=>i IH /=; rewrite (ifso_bool b)/= eqxx neqb.
under eq_cvg do rewrite (ifso_bool b)/= eqxx neqb.
apply: cvgD. apply: nbhs_filter.
apply: so_comp_cvgl. apply: nbhs_filter.
apply: so_comp_cvg. apply: nbhs_filter. apply: IH. apply: cvg_id.
apply: cvg_cst. apply: nbhs_filter.
Qed.

Lemma whileso_iter_cvg (U : chsType) (M : bool -> 'End(U)) b n 
  (T : Type) (F : set_system T) {FF : Filter F} (f : T -> 'SO) (g : 'SO) :
  f @ F --> g -> (fun i => @whileso_iter U M b (f i) n) @ F --> whileso_iter M b g n.
Proof.
move=>P; have Pi i : whileso_iter M b (f i) n = 
  ((@whileso_iter U M b ^~ n) \o f)%FUN i by [].
under eq_cvg do rewrite Pi.
apply: (continuous_cvg FF _ P). apply: whileso_iter_continuous.
Qed.

Lemma whileso_iter_is_cvg (U : chsType) (M : bool -> 'End(U)) b n 
  (T : Type) (F : set_system T) {FF : Filter F} (f : T -> 'SO) :
   cvg (f @ F) -> cvg ((fun i => @whileso_iter U M b (f i) n) @ F).
Proof.
by move=>?; apply/cvg_ex; 
  exists (whileso_iter M b (lim (f @ F)) n); apply: whileso_iter_cvg.
Qed.

Lemma whileso_iter_limn (U : chsType) (M : bool -> 'End(U)) b n 
  (T : Type) (F : set_system T) {PF : ProperFilter F} (f : T -> 'SO) :
  cvg (f @ F)%classic ->
    (lim ((fun i => @whileso_iter U M b (f i) n) @ F) = 
      whileso_iter M b (lim (f @ F)) n)%classic.
Proof.
by move=>?; apply: cvg_lim=>[//|]; apply: whileso_iter_cvg.
Qed.

End QOWhileLim.

From mathcomp Require Import finset.

Section ComplementChannel.
Variable (U : chsType).
Lemma cplmt_dualC (E: 'QC(U)) (P:'FO(U)) : 
  cplmt (E^*o P) = E^*o (cplmt P).
Proof. by rewrite /cplmt linearB/= qu1_eq1. Qed.
End ComplementChannel.
Lemma formso_comp (U V W : chsType) (f1 : 'Hom(U,V)) (f2 : 'Hom(W,U)) :
  formso f1 :o formso f2 = formso (f1 \o f2).
Proof. by apply/superopP=>A; rewrite soE !formsoE adjf_comp !comp_lfunA. Qed.
Section FormSuperopCompatibility.
Variable (U V : chsType).
Lemma formlf_soE (f : 'Hom(U,V)) A :
  formlf f A = formso f A.
Proof. by rewrite formsoE formlf.unlock. Qed.
End FormSuperopCompatibility.

Section WhileCvg.
Variable (U : chsType) (M0 M1 : 'End(U)).
Hypothesis (M_tn : (M0^A \o M0) + (M1^A \o M1) <= \1).
Implicit Type (f : nat -> 'SO(U)).
(* Variable (f : nat -> 'SO(U)) (fQO : forall i, f i \is cptn). *)

Let whilegso_iter f :=
  (fun n => \sum_(i < n) (formso M0 :o \compr_(j < i) ((f j) :o (formso M1)))).

Lemma comp_so_cpmap (V W X : chsType) (E : 'SO(V,W)) (F : 'SO(X,V)) :
  E \is cpmap -> F \is cpmap -> E :o F \is cpmap.
Proof.
by move=>P1 P2;
rewrite (CPMap_BuildE P1) (CPMap_BuildE P2) is_cpmap.
Qed.

Lemma whilegso_iter_homo f (fQO : forall i, f i \is cptn) :
  nondecreasing_seq (whilegso_iter f).
Proof.
apply/cpo.chain_homo=>i; rewrite /whilegso_iter big_ord_recr/= levDl geso0_cpE.
apply/comp_so_cpmap; first by apply/is_cpmap.
elim/big_rec: _ =>[|j x _ Px]; first by apply/is_cpmap.
rewrite comp_soErl; apply/comp_so_cpmap=>[//|]; apply/comp_so_cpmap.
by apply/cptn_cpmap. apply/is_cpmap.
Qed.

#[local] Lemma M1_den (x : 'FD) : formso M1 x \is denlf.
Proof.
apply/denlfP; split; first by apply/is_psdlf.
apply: (le_trans _ (denf_trlf x)).
rewrite formsoE [leLHS]lftraceC comp_lfunA -{2}(comp_lfun1l x).
apply/lef_trden; rewrite -subv_ge0; apply: (le_trans (y := M0^A \o M0)).
apply: form_gef0. by rewrite levBrDr.
Qed.

#[local] Lemma M01_trlf (x : 'FD) (E : 'SO) (H : E \is tnmap) : 
  \Tr (formso M0 x + E (formso M1 x)) <= \Tr x.
Proof.
apply: (le_trans (y := \Tr (formso M0 x + formso M1 x))).
  by rewrite !linearD/= lerD2l (DenLf_BuildE (M1_den x)); apply/tnmapP.
rewrite linearD/= !formsoE lftraceC [\Tr (_ \o M1^A)]lftraceC.
rewrite !comp_lfunA -linearD/= -comp_lfunDl -{2}(comp_lfun1l x).
by apply/lef_trden/M_tn.
Qed.

Lemma whilegso_iter_tn f n (fQO : forall i, f i \is cptn) :
  whilegso_iter f n \is tnmap.
Proof.
elim: n f fQO.
by move=>f _; rewrite /whilegso_iter big_ord0 is_tnmap.
move=>n IH f Pf; apply/tnmapP=>x.
apply: (le_trans _ (M01_trlf x (cptn_tnmap (Pf 0)))).
rewrite /whilegso_iter big_ord_recl /=
  big_ord0 comp_so1r soE !linearD/= lerD2l.
have P1: f 0 (formso M1 x) \is denlf.
  by rewrite (DenLf_BuildE (M1_den x)) (QOperation_BuildE (Pf 0)) is_denlf.
pose g i := f i.+1.
have Pg i : g i \is cptn by rewrite /g.
move: (IH g Pg)=>/tnmapP/(_ (DenLf_Build P1))/=; apply: le_trans;
rewrite /whilegso_iter !sum_soE !linear_sum/=; apply ler_sum=>i _.
by rewrite /bump leq0n add1n big_ord_recl /=
  comp_soErl comp_soA soE [(_ :o _) x]soE.
Qed.

Lemma whilegso_iter_cptn f n (fQO : forall i, f i \is cptn) :
  whilegso_iter f n \is cptn.
Proof.
apply/cptnP; split; last by apply/whilegso_iter_tn.
rewrite -geso0_cpE; apply: (le_trans (y := whilegso_iter f 0)).
by rewrite /whilegso_iter big_ord0. by apply/whilegso_iter_homo/leq0n.
Qed.

Lemma whilegso_iter_ub f (fQO : forall i, f i \is cptn) : 
  ubounded_by (choi2so (dim U)%:R%:M) (whilegso_iter f).
Proof.
by move=>i; rewrite (QOperation_BuildE (whilegso_iter_cptn i fQO));
apply/qo_ubound.
Qed.

Lemma whilegso_is_cvgn f (fQO : forall i, f i \is cptn) : 
  cvgn (whilegso_iter f).
Proof.
by apply: (vnondecreasing_is_cvgn
  (whilegso_iter_homo fQO) (whilegso_iter_ub fQO)). Qed.

Lemma whilegso_cptn f (fQO : forall i, f i \is cptn) : 
  limn (whilegso_iter f) \is cptn.
Proof.
suff : [set x : 'SO(U) | x \is cptn]%classic (limn (whilegso_iter f)) by [].
apply: (@closed_cvg _ _ _ eventually_filter (whilegso_iter f) _ _ _ _)=>//.
apply closed_isqo. by apply: nearW=>x/=; apply (whilegso_iter_cptn x fQO).
by apply whilegso_is_cvgn.
Qed.

Lemma whilegso_ub f (fQO : forall i, f i \is cptn) n : 
  whilegso_iter f n ⊑ limn (whilegso_iter f).
Proof.
by apply/(nondecreasing_cvgn_lev (whilegso_iter_homo fQO))/whilegso_is_cvgn.
Qed.

Lemma whilegso_least f (fQO : forall i, f i \is cptn) x : 
  (forall i, whilegso_iter f i ⊑ x) -> limn (whilegso_iter f) ⊑ x.
Proof. by move=>/(limn_lev (whilegso_is_cvgn fQO)). Qed.

End WhileCvg.

HB.lock Definition whilegso (U : chsType) (M : bool -> 'End(U)) (f : nat -> 'SO(U)) :=
  limn (fun n => \sum_(i < n) (formso (M false) :o \compr_(j < i) ((f j) :o (formso (M true))))).

Lemma whilegso_fixpoint (U : chsType) (M : 'TN(bool;U)) (f : nat -> 'QO(U)) :
  (whilegso M (fun i : nat => f i.+1) :o f 0%N) :o formso (M true) + formso (M false) =
  whilegso M f.
Proof.
have Pc: cvgn (fun n : nat => \sum_(i < n) (formso (M false) :o \compr_(j < i) (f j.+1 :o formso (M true)))).
  apply: (whilegso_is_cvgn _ (f := (fun i : nat => f i.+1))).
  by move: (@is_trnincr _ _ _ M); rewrite /trace_nincr big_bool/= addrC.
  move=>i; apply/is_cptn.
rewrite whilegso.unlock -so_comp_liml//.
rewrite -so_comp_liml. apply: so_comp_is_cvgl=>//.
rewrite -limDl. apply: so_comp_is_cvgl. apply: so_comp_is_cvgl=>//.
rewrite -[RHS]limn_shiftS; apply: eq_lim=>i.
rewrite /= big_ord_recl/= big_ord0 comp_so1r addrC; f_equal.
rewrite linear_sumlz/= linear_sumlz/=; apply eq_bigr=>j _.
by rewrite bump0 big_ord_recl/= comp_soErl !comp_soA.
Qed.

(* Compatibility names from the newer operator framework. *)


Lemma formso_sumE U V (x : 'CP(U,V)) : x = \sum_i formso (krausop x i) :> 'SO.
Proof.
apply/superopP=>u; rewrite krausE/= soE.
by apply eq_bigr=>i _; rewrite formsoE.
Qed.


