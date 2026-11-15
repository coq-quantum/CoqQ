From HB Require Import structures.
From mathcomp Require Import all_ssreflect perm all_algebra sesquilinear
  spectral.
From quantum.external Require Import complex.
From mathcomp.real_closed Require Import mxtens.
From mathcomp.reals Require Import reals.
From mathcomp.reals_stdlib Require Import Rstruct.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.analysis Require Import topology normedtype sequences exp.
Require Import notation xvector mcextra mcaextra mxpred svd extnum ctopology
  mxnorm.

(**md**************************************************************************)
(* # Finite-dimensional Hermitian spaces                                      *)
(*                                                                            *)
(* Complex inner-product spaces, orthonormal bases, linear maps and vector    *)
(* states. Coordinates use the canonical basis of a chsType.                  *)
(*                                                                            *)
(* ## Spaces and inner products                                               *)
(*                                                                            *)
(*                      R, C == the abstract real field and its complex       *)
(*                              extension R[i].                               *)
(*             hermitianType == vectType over C equipped with an inner        *)
(*                              product; dimension zero is allowed. The HB    *)
(*                              class is HermitianSpace.                      *)
(*     dotp u v, [< u ; v >] == inner product, conjugate-linear in u and      *)
(*                              linear in v.                                  *)
(*             hnorm u, `|u| == the induced norm sqrtC [< u ; u >].           *)
(*                   normd u == normalization of u, with normd 0 = 0.         *)
(*            GramSchmidt vs == normalized Gram-Schmidt, processing the       *)
(*                              sequence from right to left; dependent        *)
(*                              residuals give zero.                          *)
(*                vonbasis A == an orthonormal basis of the vector subspace   *)
(*                              A.                                            *)
(*                   chsType == positive-dimensional hermitianType with a     *)
(*                              canonical orthonormal basis eb. The HB class  *)
(*                              is CanonicalHermitianSpace.                   *)
(*                                                                            *)
(* ## Linear maps and coordinates                                             *)
(*                                                                            *)
(*        'Hom(U,V), 'End(U) == complex linear maps and endomorphisms; (f \o  *)
(*                              g) x = f (g x).                               *)
(*     outp u v, [> u ; v <] == the map x |-> [< v ; x >] *: u.               *)
(*           adj_lfun f, f^A == the adjoint, defined for hermitianType        *)
(*                              spaces.                                       *)
(*                  h2c, c2h == mutually inverse canonical column coordinates *)
(*                              for vectors of a chsType.                     *)
(*                h2mx, mx2h == mutually inverse canonical matrix coordinates *)
(*                              for linear maps between chsType spaces.       *)
(*             conjv v, v^*v == conjugation in the canonical basis.           *)
(*          conj_lfun f, f^C == conjugation in canonical matrix coordinates.  *)
(*            tr_lfun f, f^T == transpose in canonical matrix coordinates.    *)
(*          lftrace f, \Tr f == trace of a chsType endomorphism.              *)
(*         lfrank f, \Rank f == rank of a linear map between chsType spaces.  *)
(*              lfundotp f g == the Hilbert-Schmidt inner product on linear   *)
(*                              maps.                                         *)
(*                                                                            *)
(* ## Orthonormal families and states                                         *)
(*                                                                            *)
(*                'PONB(F;U) == orthonormal families f : F -> U, with [< f i  *)
(*                              ; f j >] = (i == j). The HB class is PONB.    *)
(*                 'ONB(F;U) == orthonormal bases f : F -> U, with #|F| = dim *)
(*                              U. The HB class is ONB.                       *)
(*                    hermeb == a chosen orthonormal basis of a               *)
(*                              hermitianType.                                *)
(*      ponb_compl, ponb_ext == orthonormal complements and completions of    *)
(*                              orthonormal families.                         *)
(*                    'PS(U) == vectors with [< v ; v >] <= 1. The HB class   *)
(*                              is PartialState.                              *)
(*                    'NS(U) == vectors with [< v ; v >] = 1. The HB class is *)
(*                              NormalState.                                  *)
(*          change_onb ou ov == transition matrix between supplied            *)
(*                              orthonormal bases.                            *)
(*                                                                            *)
(* ## Norms and topology                                                      *)
(*                                                                            *)
(*         HermitianTopology == the topology and complete normed structures   *)
(*                              induced by hnorm.                             *)
(*       hpnorm p v, \h_p|v| == p-norm of the canonical coordinates of v :    *)
(*                              chsType.                                      *)
(*         h0norm v, \hoo|v| == maximum norm of the canonical coordinates;    *)
(*                              the p = 0 convention.                         *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*      dotp_onb, hnorm_onbE == finite Parseval identities: inner products    *)
(*                              and squared norms are sums of ONB             *)
(*                              coordinates; dotp_onb assumes both vectors    *)
(*                              lie in its subspace.                          *)
(*            hpnorm_hoelder == finite coordinate Holder inequality at        *)
(*                              conjugate exponents, including 1 and          *)
(*                              infinity.                                     *)
(*           hpnorm_triangle == finite Minkowski inequality for p >= 1; the   *)
(*                              infinity-norm triangle inequality for p < 1.  *)
(*            CauchySchwartz == squared Cauchy-Schwarz inequality on any      *)
(*                              hermitianType, equivalent to hnorm_cauchy.    *)
(* GramSchmidt_basis, GramSchmidt_orthonormal                                 *)
(*                           == Gram-Schmidt preserves a basis; a linearly    *)
(*                              independent input gives an orthonormal        *)
(*                              output.                                       *)
(*                   onb_vec == every vector expands in any supplied ONB      *)
(*                              using inner-product coefficients.             *)
(*        change_onb_unitary == transition matrices between supplied ONBs are *)
(*                              unitary.                                      *)
(* lftrace_onbE, lfrank_onbE == trace and rank computed in supplied ONBs      *)
(*                              agree with canonical-coordinate definitions,  *)
(*                              for chsType spaces.                           *)
(*                                                                            *)
(* Adjoints and outer products need no canonical basis. Conjugation and       *)
(* transpose use eb; supplied ONBs change coordinates through unitary         *)
(* transition matrices.                                                       *)
(*                                                                            *)
(* Here p < 1 uses the maximum norm, including p = 0 for infinity; it does    *)
(* not denote an l_p quasi-norm.                                              *)
(*                                                                            *)
(* References: Treil, Linear Algebra Done Wrong, Ch. 5 (Cauchy-Schwarz,       *)
(* Gram-Schmidt and Parseval); Viaclovsky, Measure and Integration, Lecture   *)
(* 14 (Holder and Minkowski).                                                 *)
(******************************************************************************)

Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Import VectorInternalTheory.
Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

(* ------------------------------------------------------------------------- *)
(* Local Open Scope complex_scope. *)
Local Open Scope ring_scope.

(* Seal the standard real construction so clients keep using an abstract R. *)
HB.lock Definition R : realType := (Real.clone Rdefinitions.R _).
Definition C := R[i].

HB.mixin Record Vector_isHermitianSpace T of Vector C T := {
  dotp : T -> T -> C;
  ge0_dotp    : forall v, 0 <= dotp v v;
  dotp_eq0    : forall v, (dotp v v == 0) = (v == 0);
  conj_dotp   : forall u v, (dotp u v)^* = dotp v u;
  linear_dotp : forall u, linear_for *%R (dotp u);
}.

#[short(type="hermitianType")]
HB.structure Definition HermitianSpace :=
  { T of Vector C T & Vector_isHermitianSpace T }.

Module HermitianSpaceExports.
#[deprecated(since="mathcomp 2.0.0", note="Use HermitianSpace.clone instead.")]
Notation "[ 'hermitianType' 'of' T 'for' cT ]" := (HermitianSpace.clone T%type cT)
  (at level 0, format "[ 'hermitianType'  'of'  T  'for'  cT ]") : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use HermitianSpace.clone instead.")]
Notation "[ 'hermitianType' 'of' T ]" := (HermitianSpace.clone T%type _)
  (at level 0, format "[ 'hermitianType'  'of'  T ]") : form_scope.
End HermitianSpaceExports.
HB.export HermitianSpaceExports.

(* ------------------------------------------------------------------------- *)

Notation "[< u ; v >]" := (dotp u v).
Notation antilinear f := (linear_for (Num.conj_op \; *:%R) f).

(* ------------------------------------------------------------------------- *)
Section HermitianSpaceTheory.
Context {E : hermitianType}.

Implicit Types (u v w : E) (a b : C).

Lemma dotp00 : [< (0 : E); 0 >] = 0.
Proof. by apply/eqP; rewrite dotp_eq0. Qed.

HB.instance Definition _ u := GRing.isLinear.Build C E C
  *%R (dotp u) (linear_dotp u).

Lemma antilinear_dotpr u : linear_for (Num.conj_op \; *%R) ((dotp)^~ u).
Proof. by move=>a v w /=; rewrite -conj_dotp linearP/= rmorphD/= rmorphM/= !conj_dotp. Qed.

HB.instance Definition _ := bilinear_isBilinear.Build C E E C
  (Num.conj_op \; *%R) *%R dotp (antilinear_dotpr, linear_dotp).

Lemma dot0p u : [< 0; u >] = 0. Proof. exact: linear0l. Qed.
Lemma dotpNl w : {morph (dotp^~ w) : u / -u}. Proof. exact: linearNl. Qed.
Lemma dotpBl w : {morph (dotp^~ w) : u v / u - v}. Proof. exact: linearBl. Qed.
Lemma dotpDl w : {morph (dotp^~ w) : u v / u + v}. Proof. exact: linearDl. Qed.
Lemma dotpMnl w n : {morph (dotp^~ w) : u / u *+ n}. Proof. exact: linearMnl. Qed.
Lemma dotpMNnl w n : {morph (dotp^~ w) : u / u *- n}. Proof. exact: linearMNnl. Qed.
Lemma dotp0 u : [< u; 0 >] = 0. Proof. exact: linear0. Qed.
Lemma dotpNr w : {morph dotp w : u / -u}. Proof. exact: linearN. Qed.
Lemma dotpBr w : {morph dotp w : u v / u - v}. Proof. exact: linearB. Qed.
Lemma dotpDr w : {morph dotp w : u v / u + v}. Proof. exact: linearD. Qed.
Lemma dotpMnr w n : {morph dotp w : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma dotpMNnr w n : {morph dotp w : u / u *- n}. Proof. exact: linearMNn. Qed.

Lemma dotpZl x u v : [< x *: u; v >] = x^* * [< u; v >].
Proof. exact: linearZl_LR. Qed.

Lemma dotpPl x u v w : [< x *: u + v ; w >] = x^* * [< u; w >] + [< v; w >].
Proof. exact: linearPl. Qed.

Lemma dotp_suml (I : Type) (r : seq I) P (F : I -> E) u :
  [< \sum_(v <- r | P v) F v; u >] = \sum_(v <- r | P v) [< F v; u >].
Proof. exact: linear_sumlz. Qed.

Lemma dotpZr x u v : [< u; x *: v >] = x * [< u; v >].
Proof. exact: linearZ. Qed.

Lemma dotpPr x u v w : [< u; x *: v + w >] = x * [< u; v >] + [< u; w >].
Proof. exact: linearP. Qed.

Lemma dotp_sumr (I : Type) (r : seq I) P (F : I -> E) u :
  [< u; \sum_(v <- r | P v) F v >] = \sum_(v <- r | P v) [< u; F v >].
Proof. exact: linear_sum. Qed.

Lemma dotpD u v : [< u + v; u + v >] =
  [< u; u >] + [< v; v >] + ([< u; v >] + [< u; v >]^*).
Proof.
rewrite !(dotpDr, dotpDl) conj_dotp -!addrA; congr (_ + _).
by rewrite [RHS]addrC addrCA !addrA.
Qed.

Lemma real_dotpp u : [< u; u >] \is Num.real.
Proof. by apply/CrealP; rewrite conj_dotp. Qed.

End HermitianSpaceTheory.

(* ========================================================================= *)
Section CauchySchwartz.
Context {E : hermitianType}.

Local Notation "`<| u |>" := (sqrtC [< u; u >]) (at level 2).

Lemma CauchySchwartz (u v : E) :
  `|[< u; v >]| ^+ 2 <= [< u; u >] * [< v; v >].
Proof.
case: (v =P 0) => [->|/eqP nz_v].
- by rewrite dotp0 normr0 expr0n /= dotp0 mulr0.
pose P (t : C) : C := `<|u + t *: v|>^+2.
have PE t: P t = `<|u|>^+2 + t * [< u; v >]
    + t^* * [< u; v >]^* + `|t|^+2 * `<|v|>^+2.
- rewrite /P !sqrtCK !(dotpDl, dotpDr) !addrA !(dotpZr, dotpZl).
  by rewrite conj_dotp !mulrA normCK.
pose t0 : C := - ([< u; v >]^* / `<| v |>^+2).
pose K := `|[< u; v >]|^+2 / `<| v |>^+2.
have {}PE: P t0 = `<|u|>^+2 - K - K + K.
- rewrite {}PE; congr (_ + _ + _ + _); rewrite {}/K {}/t0.
  - by rewrite mulNr mulrAC -normCKC.
  - rewrite rmorphN !mulNr rmorphM/= mulrAC conjCK -normCK.
    by rewrite conj_Creal // rpredV sqrtCK real_dotpp.
  - rewrite normrN normrM normfV !sqrtCK norm_conjC.
    rewrite exprMn exprVn -mulrA; congr (_ * _).
    rewrite ger0_norm ?ge0_dotp // mulrC expr2 invfM !mulrA.
    by rewrite divff ?div1r // dotp_eq0.
have: 0 <= P t0 by rewrite /P sqrtCK ge0_dotp.
rewrite PE addrNK subr_ge0 {PE}/K !sqrtCK ler_pdivrMr //.
by rewrite lt0r ge0_dotp dotp_eq0 nz_v.
Qed.

Lemma CauchySchwartz_sqrt (u v : E) :
  `|[< u; v >]| <= sqrtC [< u; u >] * sqrtC [< v; v >].
Proof.
rewrite -ler_sqr; try by rewrite nnegrE ?mulr_ge0 // sqrtC_ge0 ge0_dotp.
rewrite exprMn !sqrtCK; exact: CauchySchwartz.
Qed.

End CauchySchwartz.

(* ========================================================================= *)
Section HermitianNormedSpace.
Context {E : hermitianType}.

Definition hnorm (u : E) := sqrtC [< u; u >].

Local Lemma hnormE_r (u : E) : hnorm u = sqrtC `|[<u; u>]|.
Proof. by rewrite /hnorm ger0_norm // ge0_dotp. Qed.

Program Definition hermitian_normedZmodMixin :=
  @Num.Zmodule_isNormed.Build C E hnorm _ _ _ _.

Next Obligation.
move=> /= u v; suff: hnorm (u + v) <= hnorm u + hnorm v by [].
(* rewrite -[lec _ _]/(hnorm (u + v) <= hnorm u + hnorm v). *)
rewrite -ler_sqr; try by rewrite nnegrE 1?addr_ge0 // sqrtC_ge0 ge0_dotp.
rewrite !hnormE_r sqrrD !sqrtCK !(dotpDr, dotpDl) mulr2n !addrA.
apply: (le_trans (ler_normD _ _)); rewrite lerD2r.
rewrite -!addrA; apply: (le_trans (ler_normD _ _)); rewrite lerD2l.
apply: (le_trans (ler_normD _ _)); rewrite -!hnormE_r.
rewrite -conj_dotp norm_conjC -!mulr2n lerMn2r /=.
exact: CauchySchwartz_sqrt.
Qed.

Next Obligation.
by move=> x /eqP; rewrite sqrtC_eq0 dotp_eq0 => /eqP.
Qed.

Next Obligation.
move=> x n; elim: n => [|n ih].
- by rewrite /hnorm !mulr0n dotp00 sqrtC0.
rewrite !mulrS -{}ih; apply: (pexpIrn (lt0n 2));
  try by rewrite nnegrE 1?addr_ge0 // sqrtC_ge0 ge0_dotp.
rewrite sqrrD !sqrtCK dotpD [RHS]addrAC; congr (_ + _).
rewrite {2}linearMn rmorphMn/= conj_dotp -linearMn /= -mulr2n.
congr (_ *+ _); rewrite /hnorm ![in RHS](dotpMnr, dotpMnl).
rewrite -mulrnA -mulr_natr natrM -expr2 sqrtCM.
- by rewrite nnegrE ge0_dotp.
- by rewrite nnegrE -realEsqr realn.
by rewrite mulrA -expr2 sqrCK ?ler0n // sqrtCK mulr_natr -dotpMnr.
Qed.

Next Obligation.
by move=> x; rewrite /hnorm !(dotpNl, dotpNr) opprK.
Qed.

#[non_forgetful_inheritance]
HB.instance Definition _ := hermitian_normedZmodMixin.

Lemma hnormE (u : E) : `|u| = sqrtC [< u; u >].
Proof. by []. Qed.

Lemma hnormZ (k : C) (u : E) : `|k *: u| = `|k| * `|u|.
Proof.
rewrite hnormE dotpZl dotpZr mulrA sqrtCM.
- by rewrite nnegrE -normCKC -realEsqr normr_real.
- by rewrite nnegrE ge0_dotp.
- by rewrite [_^* * _]mulrC -normC_def -hnormE.
Qed.

Lemma dotp_norm (u : E) : [< u; u >] = `|u|^+2.
Proof. by rewrite hnormE sqrtCK. Qed.

(* norm and dot compared to 1 *)
Lemma hnorm_le1 v : `|v| <= 1 = ([< v ; v >] <= 1).
Proof. by rewrite dotp_norm -{2}(expr1n _ 2%N) ler_pXn2r// nnegrE. Qed.
Lemma hnorm_eq1 v : `|v| == 1 = ([<v ; v>] == 1).
Proof. by rewrite dotp_norm -{2}(expr1n _ 2%N) eqrXn2. Qed.

End HermitianNormedSpace.

(* ========================================================================= *)
Section Orthonormal.
Context {E : hermitianType}.

Definition orthonormal (vs : seq E) :=
  [forall i : 'I_(size vs),
    [forall j : 'I_(size vs),
      [< vs`_i; vs`_j >] == (i == j)%:R]].

Lemma orthonormalP (vs : seq E) :
  reflect
    (forall i j, (i < size vs)%N -> (j < size vs)%N ->
       [< vs`_i; vs`_j >] = (i == j)%:R)
    (orthonormal vs).
Proof. apply: (iffP idP) => [|h].
- move=> /'forall_'forall_eqP /= h i j lti ltj.
  by apply: (h (Ordinal lti) (Ordinal ltj)).
- by apply/'forall_'forall_eqP=> -[i lti] [j ltj]; apply: h.
Qed.

Lemma orthonormal_nil : orthonormal [::].
Proof. by apply/orthonormalP. Qed.

Lemma orthonormal_cons v vs :
     orthonormal vs
  -> {in vs, forall u, [< u; v >] = 0}
  -> [< v; v >] = 1
  -> orthonormal (v :: vs).
Proof.
move=> on_vs idp_v_vs nmd_v; apply/orthonormalP.
move=> i j /=; rewrite !ltnS; wlog: i j / (i <= j)%N => [wlog cpi cpj|].
- case: (leqP i j) => [?|/ltnW le_ji]; first by apply/wlog.
  by rewrite [X in (_ X)%:R]eq_sym -[_%:R]conjC_nat -conj_dotp wlog.
move=> + _; case: i j => [|i] [|j] //=; last rewrite ltnS.
- by move=> _ lt_j_vs; rewrite (rwP eqP) -conjC_eq0 conj_dotp idp_v_vs 1?mem_nth.
- move=> /[swap] /[dup] lt_j_vs /[swap] /leq_ltn_trans /[apply] lt_i_vs.
  by apply/orthonormalP.
Qed.

Lemma orthonormal_perm us vs :
     perm_eq us vs
  -> orthonormal us
  -> orthonormal vs.
Proof.
rewrite perm_sym => /(tuple_permP (s := vs) (t := in_tuple us)) [p vsE].
move/orthonormalP => on_us; apply/orthonormalP=> i j.
rewrite {1 2}vsE size_tuple => lti ltj.
have /= := on_us (p (Ordinal lti)) (p (Ordinal ltj)).
rewrite (inj_eq (inj_comp (@ord_inj _) perm_inj)) -val_eqE /= => <- //.
suff vs_nth k (h : (k < size us)%N) : vs`_k = us`_(p (Ordinal h)).
- by congr [< _; _ >]; apply/vs_nth.
by rewrite vsE (nth_mktuple _ _ (Ordinal h)) (tnth_nth 0).
Qed.

Lemma orthonormal_nz v vs : orthonormal vs -> v \in vs -> v != 0.
Proof.
move/orthonormalP=> on_vs /(nthP 0)[i lti <-].
by rewrite -dotp_eq0 on_vs // eqxx oner_eq0.
Qed.

Lemma orthonormal_uniq vs : orthonormal vs -> uniq vs.
Proof.
move=> /[dup] => on_vs; apply/contraLR => /uniqPn.
move=> /(_ 0)[i [j]] [lt_ij ltj eq]; apply/negP.
move=> /orthonormalP /(_ i j (ltn_trans lt_ij ltj) ltj).
rewrite eq ltn_eqF //= (rwP eqP) dotp_eq0; apply/negP => {i lt_ij eq}.
by apply/(orthonormal_nz on_vs)/mem_nth.
Qed.

Lemma orthonormal_dotp vs w1 w2 :
  orthonormal vs -> w1 \in vs -> w2 \in vs -> [< w1; w2 >] = (w1 == w2)%:R.
Proof.
move=> /[dup] on_vs /orthonormalP=> on_vsP /(nthP 0)[k1 lt1 <-].
move=> /(nthP 0)[k2 lt2 <-]; rewrite on_vsP // nth_uniq //.
by apply/orthonormal_uniq.
Qed.

Definition onbasis_of (A : {vspace E}) (vs : seq E) :=
  basis_of A vs && orthonormal vs.
End Orthonormal.

(* ========================================================================= *)
Section GramSchmidt.
Context {E : hermitianType}.

Definition normd (u : E) := `|u|^-1 *: u.

Lemma normd0 : normd 0 = 0.
Proof. by rewrite /normd scaler0. Qed.

Lemma norm_normd (u : E) : `|normd u| = (u != 0)%:R.
Proof.
case: eqP=> /= [->|/eqP nz_u]; first by rewrite normd0 normr0.
by  rewrite /normd hnormZ mulrC normfV normr_id divff ?normr_eq0.
Qed.

Lemma dotp_norml (u v : E) :
  [< normd u; v >] = `|u|^-1 * [< u; v >].
Proof. by rewrite /normd dotpZl fmorphV/= conj_Creal ?normr_real. Qed. (* norm_conjC *)

Lemma dotp_normr (u v : E) :
  [< u; normd v >] = `|v|^-1 * [< u; v >].
Proof. by rewrite /normd dotpZr. Qed.

Lemma span_normd (x : E) : (<[normd x]> = <[x]>)%VS.
Proof.
case: (x =P 0) => [->|/eqP nz_x]; first by rewrite normd0.
by rewrite /normd spanZ // invr_eq0 normr_eq0.
Qed.

Definition GramSchmidt (vs : seq E) :=
  foldr (fun v us => normd (v - \sum_(u <- us) [< u; v >] *: u) :: us) [::] vs.

Lemma GramSchmidt_nil : GramSchmidt [::] = [::].
Proof. by []. Qed.

Lemma GramSchmidt_cons v vs : GramSchmidt (v :: vs) =
  normd (v - \sum_(u <- GramSchmidt vs) [< u; v >] *: u) :: GramSchmidt vs.
Proof. by []. Qed.

Lemma span_consD (u v : E) (vs : seq E) :
  v \in << vs >>%VS -> << (u + v)%R :: vs >>%VS = << u :: vs >>%VS.
Proof.
move=> vin; rewrite (rwP eqP) eqEsubv; apply/andP; split.
- rewrite span_cons subv_add; apply/andP; split; last first.
  - by apply/sub_span/(@mem_behead _ (_ :: vs)).
  by rewrite -memvE span_cons memv_add // memv_line.
rewrite span_cons subv_add; apply/andP; split; last first.
- by apply/sub_span/(@mem_behead _ (_ :: vs)).
rewrite span_cons; apply/memv_addP.
exists (u + v); first by rewrite memv_line.
by exists (-v); rewrite (addrK, rpredN).
Qed.

Lemma GramSchmidt_size (vs : seq E) : size (GramSchmidt vs) = size vs.
Proof. by elim: vs => /= [|v vs ->]. Qed.

Lemma GramSchmidt_span (vs : seq E) : << GramSchmidt vs >>%VS = << vs >>%VS.
Proof.
elim: vs => [|v vs ih] //=; rewrite span_cons span_normd.
rewrite -span_cons span_consD; last first.
- by rewrite -[in LHS]cat1s -[in RHS]cat1s !span_cat ih.
rewrite rpredN big_seq rpred_sum // => x xin.
by apply/rpredZ/memv_span.
Qed.

Lemma GramSchmidt_free (vs : seq E) : free (GramSchmidt vs) = free vs.
Proof. by rewrite /free GramSchmidt_size GramSchmidt_span. Qed.

Lemma GramSchmidt_basis (A : {vspace E}) (vs : seq E) :
  basis_of A (GramSchmidt vs) = basis_of A vs.
Proof. by rewrite /basis_of GramSchmidt_span GramSchmidt_free. Qed.

Lemma GramSchmidt_orthonormal (vs : seq E) :
  free vs -> orthonormal (GramSchmidt vs).
Proof.
elim: vs => [|v vs ih] hfree.
- by rewrite GramSchmidt_nil; apply/orthonormal_nil.
move: hfree; rewrite free_cons => /andP[vindep /[dup] free_vs {}/ih ih].
rewrite GramSchmidt_cons; apply: orthonormal_cons => //.
- move=> w win; rewrite (rwP eqP) dotp_normr mulf_eq0.
  apply/orP; right; apply/eqP; rewrite linearB linear_sum /=.
  move/perm_to_rem: (win) => /(perm_big _) -> /=.
  rewrite big_cons linearZ /= (orthonormal_dotp ih win win) //.
  rewrite eqxx mulr1 opprD addrA subrr sub0r (rwP eqP) oppr_eq0.
  rewrite big_seq big1 // => x xin; rewrite dotpZr.
  rewrite [[< w; x >]](orthonormal_dotp ih win).
  - by apply: mem_rem xin.
  suff /negbTE->: w != x by rewrite mulr0.
  apply/contraTneq: xin => ->; rewrite mem_rem_uniqF //.
  apply/free_uniq; rewrite /free GramSchmidt_span.
  by rewrite GramSchmidt_size.
- rewrite dotp_norm (rwP eqP) sqrf_eq1; apply/orP; left.
  rewrite norm_normd -(rwP eqP) -[1 in RHS]/1%:R.
  congr _%:R; rewrite (rwP eqP) eqb1 subr_eq0.
  apply/contra: vindep => /eqP->; rewrite big_seq.
  apply: rpred_sum=> w /memv_span; rewrite GramSchmidt_span.
  by move=> win; apply/rpredZ.
Qed.

Lemma vonbasis_proof (A : {vspace E}) :
  { vs : (\dim A).-tuple E | onbasis_of A vs }.
Proof.
pose vs := GramSchmidt (vbasis A); have eq: size vs = \dim A.
- by rewrite GramSchmidt_size size_vbasis.
exists (tcast eq (in_tuple vs)); case: (\dim A) / eq => /=.
apply/andP; split; first by rewrite GramSchmidt_basis vbasisP.
by apply/GramSchmidt_orthonormal/(basis_free (vbasisP A)).
Qed.

Definition vonbasis (A : {vspace E}) : (\dim A).-tuple E :=
  nosimpl (projT1 (vonbasis_proof A)).

Lemma vonbasisP (A : {vspace E}) : onbasis_of A (vonbasis A).
Proof. by rewrite /vonbasis; case: vonbasis_proof. Qed.

Lemma ort_free {n} (X: n.-tuple E) : orthonormal X -> free X.
Proof.
move/'forall_'forall_eqP; rewrite size_tuple => ort.
apply/freeP=> K P i; rewrite -(dotp0 X`_i) -{2}P dotp_sumr.
rewrite (bigD1 i) //= big1.
by move=> j /negPf nji; rewrite dotpZr ort eq_sym nji mulr0.
by rewrite dotpZr ort eqxx mulr1 addr0.
Qed.

Lemma ort_onb {n} (X: n.-tuple E) :
  orthonormal X -> onbasis_of <<X>> X.
Proof.
by move=>ort; apply/andP; split=>//; apply/andP; split=>//; apply ort_free.
Qed.

Lemma ort_onbf {n} (X: n.-tuple E) :
  n = \dim {:E} -> orthonormal X -> onbasis_of fullv X.
Proof. 
move=> ndim ort; apply/andP; split => //.
rewrite basisEfree; apply/andP; split; first by apply ort_free.
apply/andP; split; first by apply subvf.
by rewrite size_tuple ndim leqnn.
Qed.

End GramSchmidt.

(* ------------------------------------------------------------------------- *)
Section DotP_ONB.
Context {E : hermitianType}.

Lemma dotp_onb {n} (A : {vspace E}) (u v : E) (vs : n.-tuple E) :
  u \in A -> v \in A -> onbasis_of A vs ->
    [< u; v >] = \sum_i (coord vs i u)^* * coord vs i v.
Proof.
move=> uA vA /andP[bsAvs onAvs]; pose X w i := coord vs i w.
rewrite [in LHS](coord_basis bsAvs uA) [in LHS](coord_basis bsAvs vA).
transitivity (\sum_i (\sum_j (X u i)^* * X v j * [< vs`_i; vs`_j >])).
- rewrite dotp_suml; apply: eq_bigr=> i _.
  rewrite dotp_sumr; apply: eq_bigr=> j _.
  by rewrite !(dotpZl, dotpZr) -!/(X _ _) mulrA.
rewrite pair_big /= (bigID (fun ij => ij.1 == ij.2)) /=.
rewrite [X in _+X]big1 ?addr0 => [[/= i j] ne_ij|].
- rewrite (orthonormalP _ onAvs) ?size_tuple //.
  by rewrite (inj_eq (@ord_inj _)) (negbTE ne_ij) mulr0.
rewrite (reindex (fun i : 'I_n => (i, i))) /=.
- by exists (fun ij => ij.1) => // [[i j] /eqP /= <-].
apply: eq_big => [i|i _]; first by rewrite eqxx.
by rewrite (orthonormalP _ onAvs) ?size_tuple // eqxx mulr1.
Qed.

Lemma intro_dotl (u v: E) : 
  (forall t, [< t ; u >] = [< t ; v >]) <-> u = v.
Proof.
move: (vonbasisP {: E}); set e := (vonbasis fullv) => P.
split; last by move=> ->. move=> P1.
have H: basis_of fullv e. by move/andP: P=> [ll lr].
rewrite (coord_basis H (memvf u)) (coord_basis H (memvf v)).
apply eq_bigr=> i _; suff ->: coord e i u = coord e i v. by [].
move: (P1 e`_i); suff E1: forall x, [< e`_i ; x >] = coord e i x. by rewrite !E1.
move=> x; have P2: free e. by move/andP: H=>[ll lr].
rewrite (dotp_onb (memvf e`_i) (memvf x) P) (bigD1 i) //= big1.
by move=> j /negPf nji; rewrite coord_free // eq_sym nji conjC0 mul0r.
by rewrite coord_free // eqxx conjC1 mul1r addr0.
Qed.

Lemma intro_dotr (u v: E) : 
  (forall t, [< u ; t >] = [< v ; t >]) <-> u = v.
Proof.
split; [| move=>-> //]; rewrite -intro_dotl=> P t.
by apply (can_inj conjCK); rewrite !conj_dotp.
Qed.

End DotP_ONB.

(* hermitianType with a given orthonormal basis *)
(* this orthonormal basis is regarded as computational basis *)
(* the vector/matrix form: c2h (delta_mx i 0) = eb_op i *)

HB.mixin Record HermitianSpace_isCanonical E of HermitianSpace E := {
  eb : 'I_(dim E) -> E;
  eb_dot : forall i j, [< eb i; eb j >] = (i == j)%:R;
  dim_proper : (dim E > 0)%N;
}.

#[short(type="chsType")]
HB.structure Definition CanonicalHermitianSpace :=
  { T of HermitianSpace T & HermitianSpace_isCanonical T }.

Module CanonicalHermitianSpaceExports.
#[deprecated(since="mathcomp 2.0.0", note="Use CanonicalHermitianSpace.clone instead.")]
Notation "[ 'chsType' 'of' T 'for' cT ]" := (CanonicalHermitianSpace.clone T%type cT)
  (at level 0, format "[ 'chsType'  'of'  T  'for'  cT ]") : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use CanonicalHermitianSpace.clone instead.")]
Notation "[ 'chsType' 'of' T ]" := (CanonicalHermitianSpace.clone T%type _)
  (at level 0, format "[ 'chsType'  'of'  T ]") : form_scope.
End CanonicalHermitianSpaceExports.
HB.export CanonicalHermitianSpaceExports.

(* MathComp's generic endomorphism product composes in categorical order.
   Keep CoqQ's forward product on a transparent hom alias; the wrappers also
   preserve that instance when a composed map is an operand. *)
Definition forward_hom (R : nzSemiRingType) (U V : semiVectType R) := 'Hom(U,V).
Identity Coercion forward_hom_hom : forward_hom >-> hom.
#[export] HB.instance Definition _ (R : nzSemiRingType) (U V : semiVectType R) :=
  GRing.Nmodule.copy (@forward_hom R U V) 'Hom(U,V).
#[export] HB.instance Definition _ (R : nzRingType) (U V : vectType R) :=
  GRing.Zmodule.copy (@forward_hom R U V) 'Hom(U,V).
#[export] HB.instance Definition _ (R : comNzSemiRingType) (U V : semiVectType R) :=
  SemiVector.copy (@forward_hom R U V) 'Hom(U,V).
#[export] HB.instance Definition _ (R : comRingType) (U V : vectType R) :=
  Vector.copy (@forward_hom R U V) 'Hom(U,V).
#[export] HB.instance Definition _ (R : comNzSemiRingType) (V : semiVectType R) :=
  GRing.PzSemiRing.copy (@forward_hom R V V) (@lfun_comp_pzSemiRingType R V).
#[export] HB.instance Definition _ (R : comNzSemiRingType) (V : semiVectType R) :=
  GRing.LSemiModule_isLSemiAlgebra.Build R (@forward_hom R V V)
    (fun k x y => comp_lfunZl k x y).
#[export] HB.instance Definition _ (R : comNzSemiRingType) (V : semiVectType R) :=
  GRing.LSemiAlgebra_isSemiAlgebra.Build R (@forward_hom R V V)
    (fun k x y => comp_lfunZr k x y).
#[export] HB.instance Definition _ (R : comNzSemiRingType) (V : nzSemiVectType R) :=
  GRing.PzSemiRing_isNonZero.Build (@forward_hom R V V) (@lfun1_neq0 R V).
Definition forward_id (R : nzSemiRingType) (V : semiVectType R) :
  @forward_hom R V V := id_lfun V.
Definition forward_comp (R : nzSemiRingType) (U V W : semiVectType R)
  (f : @forward_hom R V W) (g : @forward_hom R U V) : @forward_hom R U W :=
  comp_lfun f g.
Definition forward_inv (K : fieldType) (U V : vectType K)
  (f : @forward_hom K U V) : @forward_hom K V U := inv_lfun f.
Notation "''Hom' ( U , V )" := (@forward_hom _ U V) : type_scope.
Notation "''End' ( V )" := (@forward_hom _ V V) : type_scope.
Notation "x %:VF" := (x : 'Hom(_,_))
  (at level 2, left associativity, format "x %:VF") : lfun_scope.
Bind Scope lfun_scope with forward_hom.
Notation "\1" := (@forward_id _ _) : lfun_scope.
Notation "f \o g" := (forward_comp f g) : lfun_scope.
Notation "f ^-1" := (forward_inv f) : lfun_scope.
Notation id_lfun := forward_id.
Notation comp_lfun := forward_comp.
Notation inv_lfun := forward_inv.

(* Keep the usual composition rewrite lemmas on the transparent wrappers. *)
Section ForwardCompositionTheory.
Variables (S : nzSemiRingType) (W U V T : semiVectType S).
Implicit Types (f : 'Hom(V,T)) (g : 'Hom(U,V)) (h : 'Hom(W,U)).
Lemma id_lfunE (u : U) : \1%VF u = u.
Proof. exact: vector.id_lfunE. Qed.
Lemma comp_lfunE f g u : (f \o g)%VF u = f (g u).
Proof. exact: vector.comp_lfunE. Qed.
Lemma comp_lfunA f g h : (f \o (g \o h) = (f \o g) \o h)%VF.
Proof. exact: vector.comp_lfunA. Qed.
Lemma comp_lfun1l f : (\1 \o f)%VF = f.
Proof. exact: vector.comp_lfun1l. Qed.
Lemma comp_lfun1r f : (f \o \1)%VF = f.
Proof. exact: vector.comp_lfun1r. Qed.
Lemma comp_lfun0l g : (0 \o g)%VF = 0 :> 'Hom(U,T).
Proof. exact: vector.comp_lfun0l. Qed.
Lemma comp_lfun0r f : (f \o 0)%VF = 0 :> 'Hom(U,T).
Proof. exact: vector.comp_lfun0r. Qed.
Lemma comp_lfunDl f1 f2 g : ((f1 + f2) \o g = (f1 \o g) + (f2 \o g))%VF.
Proof. exact: vector.comp_lfunDl. Qed.
Lemma comp_lfunDr f g1 g2 : (f \o (g1 + g2) = (f \o g1) + (f \o g2))%VF.
Proof. exact: vector.comp_lfunDr. Qed.
End ForwardCompositionTheory.
Section ForwardCompositionNegation.
Variables (S : nzRingType) (U V T : vectType S).
Implicit Types (f : 'Hom(V,T)) (g : 'Hom(U,V)).
Lemma comp_lfunNl f g : ((- f) \o g = - (f \o g))%VF.
Proof. exact: vector.comp_lfunNl. Qed.
Lemma comp_lfunNr f g : (f \o (- g) = - (f \o g))%VF.
Proof. exact: vector.comp_lfunNr. Qed.
End ForwardCompositionNegation.
Section ForwardCompositionScaling.
Variables (S : comNzSemiRingType) (U V T : semiVectType S).
Implicit Types (f : 'Hom(V,T)) (g : 'Hom(U,V)).
Lemma comp_lfunZl k f g : (k *: (f \o g) = (k *: f) \o g)%VF.
Proof. exact: vector.comp_lfunZl. Qed.
Lemma comp_lfunZr k f g : (k *: (f \o g) = f \o (k *: g))%VF.
Proof. exact: vector.comp_lfunZr. Qed.
End ForwardCompositionScaling.
Section ForwardCompositionBilinear.
Variables (S : comRingType) (U V W : vectType S).
Lemma forward_comp_linear (f : 'Hom(V,W)) : linear (@forward_comp S U V W f).
Proof. by move=> a g h; rewrite comp_lfunDr -comp_lfunZr. Qed.
Lemma forward_comp_linearl (g : 'Hom(U,V)) : linear ((@forward_comp S U V W)^~ g).
Proof. by move=> a f h; rewrite comp_lfunDl -comp_lfunZl. Qed.
#[export] HB.instance Definition _ f := GRing.isLinear.Build S
  'Hom(U,V) 'Hom(U,W) *:%R (@forward_comp S U V W f) (forward_comp_linear f).
#[export] HB.instance Definition _ := bilinear_isBilinear.Build S
  'Hom(V,W) 'Hom(U,V) 'Hom(U,W) *:%R *:%R (@forward_comp S U V W)
  (forward_comp_linearl, forward_comp_linear).
End ForwardCompositionBilinear.
Lemma comp_lfunACA (S : nzSemiRingType)
  (U1 U2 U3 U4 U5 : semiVectType S)
  (A : 'Hom(U4,U5)) (B : 'Hom(U3,U4))
  (C : 'Hom(U2,U3)) (D : 'Hom(U1,U2)) :
  (A \o B \o C \o D = A \o (B \o C) \o D)%VF.
Proof. by rewrite !comp_lfunA. Qed.
Definition lfun_simp :=
  (comp_lfunE, scale_lfunE, opp_lfunE, add_lfunE, sum_lfunE, lfunE).

Section LfunAlgebraComp.

Variables (R : comRingType) (vT : vectType R).
Hypothesis vT_proper : (dim vT > 0) %N.

#[local, non_forgetful_inheritance]
HB.instance Definition _ := SemiVector_isProper.Build R vT vT_proper.

(* Keep forward composition separate from MathComp's default endomorphism product. *)
Definition lfun_comp_type := 'End(vT).
#[local] HB.instance Definition _ := GRing.NzRing.copy lfun_comp_type
  (@lfun_comp_nzRingType R vT vT_proper).
#[local] HB.instance Definition _ := GRing.Lmodule.copy lfun_comp_type 'End(vT).

Definition lfun_comp_lalgMixin := GRing.Lmodule_isLalgebra.Build R
  lfun_comp_type (fun k x y => comp_lfunZl k x y).
#[local] HB.instance Definition _ := lfun_comp_lalgMixin.
Definition lfun_comp_lalgType : lalgType R :=
  GRing.NzLalgebra.clone R lfun_comp_type _.

Definition lfun_comp_algMixin := GRing.Lalgebra_isAlgebra.Build R lfun_comp_type
  (fun k x y => comp_lfunZr k x y).
#[local] HB.instance Definition _ := lfun_comp_algMixin.
Definition lfun_comp_algType : algType R :=
  GRing.NzAlgebra.clone R lfun_comp_type _.

End LfunAlgebraComp.

Section ChsTypeBasic.
Context {E : chsType}.

#[non_forgetful_inheritance]
HB.instance Definition _ := Num.NormedZmodule.copy E
  ((E : hermitianType) : normedZmodType C).

#[non_forgetful_inheritance]
HB.instance Definition _ := SemiVector_isProper.Build C E (@dim_proper E).

Lemma dim_proper_cast : (dim E - 1).+1 = dim E.
Proof. by rewrite -addn1 subnK// dim_proper. Qed.

Canonical chsf_comp_ringType := lfun_comp_nzRingType (@dim_proper E).
#[non_forgetful_inheritance]
HB.instance Definition _ := GRing.NzRing.copy 'End(E) chsf_comp_ringType.
Canonical chsf_comp_lalgType := lfun_comp_lalgType (@dim_proper E).
Canonical chsf_comp_algType := lfun_comp_algType (@dim_proper E).

End ChsTypeBasic.

(* any proper Hermitian Type can construct a chsType *)
(* we do not use this; just show that we can construct chsType *)
Section ConstructiveChsType.
Context {E : hermitianType}.
Hypothesis (dp : (dim E > 0)%N).

Let ce := HermitianSpace.Pack (HermitianSpace.class E).
Definition hermitian_eb i := (tcast (dimvf E) (vonbasis {: E})) ~_ i.

Lemma orthonormal_tupleP n (vs : n.-tuple E) :
  reflect
    (forall i j, [< vs~_i; vs~_j >] = (i == j)%:R)
    (orthonormal vs).
Proof.
apply/(iffP (orthonormalP _))=>IH i j.
by rewrite !(tnth_nth 0) IH// size_tuple.
rewrite size_tuple=>Pi Pj. move: (IH (Ordinal Pi) (Ordinal Pj)).
by rewrite !(tnth_nth 0).
Qed.

Lemma hermitian_eb_onb (i j : 'I_(dim ce)) :
  [< hermitian_eb i; hermitian_eb j >] = (i == j)%:R.
Proof.
move: (vonbasisP {:E})=>/andP[] _/orthonormal_tupleP IH.
by rewrite /hermitian_eb !tcastE IH (inj_eq (@cast_ord_inj _ _ _)).
Qed.

Definition hermitian_chsMixin := HermitianSpace_isCanonical.Build ce hermitian_eb_onb dp.
Definition hermitian_chsType : chsType := HB.pack E hermitian_chsMixin.

End ConstructiveChsType.

(* different from v2r using row vector, h2c usese column vector *)

Definition tuple_eb {E : chsType} := [tuple i => eb i : E].
HB.lock Definition v2hU {E : chsType} := (b2mx (@tuple_eb E))^T.
HB.lock Definition h2vU {E : chsType} := invmx (@v2hU E).
HB.lock Definition h2c {E : chsType} (u : E) := h2vU *m (v2r u)^T.
HB.lock Definition c2h {E : chsType} u : E := r2v (v2hU *m u)^T.
HB.lock Definition conjv {E : chsType} (u : E) := c2h (h2c u)^*m.
HB.lock Definition h2mx {E F : chsType} (f : 'Hom(E,F)) := h2vU *m (f2mx f)^T *m v2hU.
HB.lock Definition mx2h {E F : chsType} f : 'Hom(E,F) := Hom (v2hU *m f *m h2vU)^T.
(* Outer products depend only on the inner product, not a chosen basis. *)
Definition outp_def {E F : hermitianType} (u : F) (v w : E) :=
  [< v ; w >] *: u.

Lemma outp_def_is_linear E F u v : linear (@outp_def E F u v).
Proof. by move=>a x y; rewrite /outp_def dotpPr scalerDl scalerA. Qed.

HB.instance Definition _ (E F : hermitianType) u v :=
  GRing.isLinear.Build C E F *:%R (@outp_def E F u v)
    (outp_def_is_linear u v).

HB.lock Definition outp {E F : hermitianType} (u : F) (v : E) : 'Hom(E,F) :=
  linfun (outp_def u v).

(* The adjoint uses only the inner product, independently of a canonical basis. *)
Definition adj_lfun_fun {E F : hermitianType} (f : 'Hom(E,F)) (v : F) : E :=
  \sum_i [< f (hermitian_eb i) ; v >] *: hermitian_eb i.

Lemma adj_lfun_fun_is_linear E F f : linear (@adj_lfun_fun E F f).
Proof.
move=>a x y; rewrite /adj_lfun_fun scaler_sumr -big_split.
by apply eq_bigr=>i _; rewrite dotpPr scalerDl scalerA.
Qed.
HB.instance Definition _ (E F : hermitianType) f :=
  GRing.isLinear.Build C F E *:%R (@adj_lfun_fun E F f)
    (adj_lfun_fun_is_linear f).

HB.lock Definition adj_lfun {E F : hermitianType} (f : 'Hom(E,F)) : 'Hom(F,E) :=
  linfun (adj_lfun_fun f).

#[local] Lemma adj_lfun_basisE (E : hermitianType) (v : E) :
  v = \sum_i [< hermitian_eb i ; v >] *: hermitian_eb i.
Proof.
pose b := [tuple hermitian_eb i : E | i < dim E].
have Pb : onbasis_of {: E} b.
  apply/ort_onbf; first by rewrite dimvf.
  by apply/orthonormal_tupleP=>i j; rewrite /b !tnthE hermitian_eb_onb.
move: Pb=>/andP[] P1 P2.
rewrite [LHS](coord_basis P1) ?memvf//; apply eq_bigr=>i _.
rewrite /b -tnth_nth tnthE; f_equal.
have Pb : onbasis_of {: E} b by apply/andP.
rewrite (dotp_onb _ _ Pb) ?memvf//.
have ->: hermitian_eb i = b`_i by rewrite /b -tnth_nth tnthE.
under eq_bigr do rewrite (coord_free _ _ (basis_free P1)).
rewrite (bigD1 i)//= big1=>[j /negPf|];
  first by rewrite eq_sym=>->; rewrite conjC0 mul0r.
by rewrite eqxx conjC1 addr0 mul1r.
Qed.

Lemma adj_lfun_dotE (E F : hermitianType) (f : 'Hom(E,F)) u v :
  [< adj_lfun f u ; v >] = [< u ; f v >].
Proof.
rewrite adj_lfun.unlock lfunE /adj_lfun_fun {2}[v]adj_lfun_basisE.
rewrite dotp_suml linear_sum dotp_sumr; apply eq_bigr=>i _.
by rewrite dotpZl conj_dotp linearZ dotpZr/= mulrC.
Qed.
HB.lock Definition tr_lfun {E F : chsType} (f : 'Hom(E,F)) := mx2h (h2mx f)^T.
HB.lock Definition conj_lfun {E F : chsType} (f : 'Hom(E,F)) := mx2h (h2mx f)^*m.

Notation "v ^*v" := (conjv v) : lfun_scope.
Notation "[> u ; v <]" := (outp u v).
Notation "f ^A" := (adj_lfun f) : lfun_scope.
Notation "f ^C" := (conj_lfun f) : lfun_scope.
Notation "f ^T" := (tr_lfun f) : lfun_scope.

Section HermitianIso.
Context {E : chsType}.
Implicit Type (i j : 'I_(dim E)).

Local Notation v2hU := (@v2hU E).
Local Notation h2vU := (@h2vU E).
Local Notation h2c := (@h2c E).
Local Notation c2h := (@c2h E).
Local Notation conjv := (@conjv E).

Lemma onb_tuple_eb : orthonormal (@tuple_eb E).
Proof. by apply/orthonormal_tupleP=>i j; rewrite/= !tnthE eb_dot. Qed.

(* vectType basis to hermitianType basis *)
Lemma v2hU_def : v2hU = \matrix_(j,i) v2r (eb i) 0 j.
Proof. by apply/matrixP=>i j; rewrite mxE v2hU.unlock !mxE tnthE. Qed.

Lemma v2hUE i j : v2hU i j = v2r (eb j) 0 i.
Proof. by rewrite v2hU_def mxE. Qed.

#[local] Lemma span_b2mx n (X : n.-tuple E) : span X = mx2vs (b2mx X).
Proof. by rewrite [@span _ _]unlock tvalK; case: _ / (esym _). Qed.
#[local] Lemma free_b2mx n (X : n.-tuple E) : free X = row_free (b2mx X).
Proof. by rewrite /free /dimv span_b2mx genmxE size_tuple. Qed.

Lemma v2hU_unitmx : v2hU \in unitmx.
Proof.
rewrite v2hU.unlock unitmx_tr -row_free_unit -free_b2mx.
by apply/ort_free/onb_tuple_eb.
Qed.
Lemma h2vU_unitmx : h2vU \in unitmx.
Proof. by rewrite h2vU.unlock unitmx_inv v2hU_unitmx. Qed.

Lemma mulmx_v2h1 : v2hU *m h2vU = 1%:M.
Proof. by rewrite h2vU.unlock mulmxV// v2hU_unitmx. Qed.
Lemma mulmx_h2v1 : h2vU *m v2hU = 1%:M.
Proof. by rewrite h2vU.unlock mulVmx// v2hU_unitmx. Qed.
Lemma mulmx_v2hK n (A : 'M_(n,_)) : A *m v2hU^T *m h2vU^T = A.
Proof. by rewrite -mulmxA -trmx_mul mulmx_h2v1 trmx1 mulmx1. Qed.
Lemma mulmx_h2vK n (A : 'M_(n,_)) : A *m h2vU^T *m v2hU^T = A.
Proof. by rewrite -mulmxA -trmx_mul mulmx_v2h1 trmx1 mulmx1. Qed.
Lemma mulmx_Kv2h n (A : 'M_(_,n)) : v2hU *m h2vU *m A = A.
Proof. by rewrite mulmx_v2h1 mul1mx. Qed.
Lemma mulmx_Kh2v n (A : 'M_(_,n)) : h2vU *m v2hU *m A = A.
Proof. by rewrite mulmx_h2v1 mul1mx. Qed.

Lemma v2r_eb i : v2r (eb i) = delta_mx 0 i *m (v2hU)^T.
Proof.
rewrite v2hU_def; apply/matrixP=>j k.
rewrite mxE (bigD1 i)//= big1=>[l/negPf nl|];
by rewrite !mxE ?nl ?andbF ?mul0r// ord1 !eqxx mul1r addr0.
Qed.

Lemma v2r_ebV i : delta_mx 0 i = v2r (eb i) *m (h2vU)^T.
Proof. by rewrite v2r_eb mulmx_v2hK. Qed.

Lemma h2cE u : h2c u = h2vU *m (v2r u)^T.
Proof. by rewrite h2c.unlock. Qed.
Lemma c2hE u : c2h u = r2v (v2hU *m u)^T.
Proof. by rewrite c2h.unlock. Qed.
Lemma conjvE u : c2h (h2c u)^*m = conjv u.
Proof. by rewrite conjv.unlock. Qed.
Lemma h2cEV u : v2r u = (v2hU *m h2c u)^T.
Proof. by rewrite h2cE mulmxA mulmx_Kv2h trmxK. Qed.
Lemma c2hEV u : r2v u = c2h (h2vU *m u^T).
Proof. by rewrite c2hE !trmx_mul mulmx_h2vK trmxK. Qed.

Lemma h2cK : cancel h2c c2h.
Proof. by move=>u; rewrite h2cE c2hE mulmxA mulmx_Kv2h trmxK v2rK. Qed. 
Lemma c2hK : cancel c2h h2c.
Proof. by move=>u; rewrite h2cE c2hE r2vK trmxK mulmxA mulmx_Kh2v. Qed. 
Lemma h2c_inj : injective h2c. Proof. exact: (can_inj h2cK). Qed.
Lemma c2h_inj : injective c2h. Proof. exact: (can_inj c2hK). Qed.
Lemma h2c_bij : bijective h2c.
Proof. exists c2h; [exact: h2cK| exact: c2hK]. Qed.
Lemma c2h_bij : bijective c2h.
Proof. exists h2c; [exact: c2hK| exact: h2cK]. Qed.
Lemma h2cP : linear h2c.
Proof. by move=>a u v; rewrite !h2cE !linearP/=. Qed.
Lemma c2hP : linear c2h.
Proof. by move=>a u v; rewrite !c2hE !linearP/=. Qed.

HB.instance Definition _ := GRing.isLinear.Build C E 'cV_(dim E) _ h2c h2cP.
HB.instance Definition _ := GRing.isLinear.Build C 'cV_(dim E) E _ c2h c2hP.

Lemma h2c_eb i : h2c (eb i) = delta_mx i 0.
Proof. by rewrite h2cE v2r_eb trmx_mul trmxK mulmxA mulmx_Kh2v trmx_delta. Qed.
Lemma c2h_eb i : c2h (delta_mx i 0) = eb i.
Proof. by apply/h2c_inj; rewrite h2c_eb c2hK. Qed.

Lemma dec_eb (u: E) : u = \sum_i ((h2c u) i 0) *: eb i.
Proof.
apply/h2c_inj; rewrite linear_sum/= [LHS]matrix_sum_delta exchange_big big_ord1.
by apply eq_bigr=>i _; rewrite linearZ/= h2c_eb.
Qed.

Lemma dotp_mulmx (u v: E) : [<u ; v>] = ((h2c u)^*t *m (h2c v)) 0 0.
Proof.
rewrite {1}(dec_eb u) {1}(dec_eb v) /conjmx /trmx mxE dotp_suml.
apply eq_bigr => i _; rewrite dotp_sumr !mxE (bigD1 i) //= big1.
by move=> j /negPf nji; rewrite dotpZl dotpZr eb_dot eq_sym nji !mulr0.
by rewrite dotpZl dotpZr eb_dot eqxx mulr1 addr0.
Qed. 

Lemma intro_ebl (u v: E) : 
  (forall i, [< eb i ; u >] = [< eb i ; v >]) <-> u = v.
Proof.
split; last by move=>->. 
move=> P; rewrite -intro_dotl => t; rewrite (dec_eb t) !dotp_suml.
by apply eq_bigr=>i _; rewrite !dotpZl P.
Qed.

Lemma intro_ebr (u v: E) : 
  (forall i, [< u ; eb i >] = [< v ; eb i >]) <-> u = v.
Proof.
split; [| move=>-> //]; rewrite -intro_ebl=> P t.
by apply (can_inj conjCK); rewrite !conj_dotp.
Qed.

End HermitianIso.

Section HermitianLfun.
Context {E F: chsType}.

Local Notation h2mx := (@h2mx E F).
Local Notation mx2h := (@mx2h E F).

Lemma h2mxE f : h2mx f = h2vU *m (f2mx f)^T *m v2hU.
Proof. by rewrite h2mx.unlock. Qed.
Lemma mx2hE f : mx2h f = Hom (v2hU *m f *m h2vU)^T.
Proof. by rewrite mx2h.unlock. Qed.
Lemma h2mxEV f : f2mx f = (v2hU *m h2mx f *m h2vU)^T.
Proof. by rewrite h2mxE !mulmxA mulmx_Kv2h -mulmxA mulmx_v2h1 mulmx1 trmxK. Qed.
Lemma mx2hEV f : Hom f = mx2h (h2vU *m f^T *m v2hU).
Proof. by rewrite mx2hE !mulmxA mulmx_Kv2h -mulmxA mulmx_v2h1 mulmx1 trmxK. Qed.
Lemma h2mxK : cancel h2mx mx2h.
Proof.
by move=>f; rewrite h2mxE mx2hE !mulmxA mulmx_Kv2h 
 -mulmxA mulmx_v2h1 mulmx1 trmxK f2mxK.
Qed. 
Lemma mx2hK : cancel mx2h h2mx.
Proof.
by move=>f; rewrite h2mxE mx2hE/= trmxK !mulmxA 
  mulmx_Kh2v -mulmxA mulmx_h2v1 mulmx1.
Qed.
Lemma h2mx_inj : injective h2mx. Proof. exact: (can_inj h2mxK). Qed.
Lemma mx2h_inj : injective mx2h. Proof. exact: (can_inj mx2hK). Qed.
Lemma h2mx_bij : bijective h2mx.
Proof. exists mx2h; [exact: h2mxK| exact: mx2hK]. Qed.
Lemma mx2h_bij : bijective mx2h.
Proof. exists h2mx; [exact: mx2hK| exact: h2mxK]. Qed.
Lemma h2mxP : linear h2mx.
Proof. by move=>a f v; rewrite !h2mxE !linearP/= mulmxDl -scalemxAl. Qed.
Lemma mx2hP : linear mx2h.
Proof. exact: (can2_linearP h2mxP h2mxK mx2hK). Qed.

HB.instance Definition _ := GRing.isLinear.Build C 'Hom(E, F) 'M_(dim F, dim E) _ h2mx h2mxP.
HB.instance Definition _ := GRing.isLinear.Build C 'M_(dim F, dim E) 'Hom(E, F) _ mx2h mx2hP.

Lemma applyfh (f : 'Hom(E,F)) u : f u = c2h (h2mx f *m h2c u).
Proof.
by rewrite [@fun_of_lfun _]unlock /= c2hE h2cE h2mxE !mulmxA
  mulmx_Kv2h !trmx_mul !mulmxA mulmx_h2vK !trmxK.
Qed.
Lemma h2mx0 : h2mx 0%VF = 0.
Proof. exact: linear0. Qed.
Lemma mx2h0 : mx2h 0 = 0%VF.
Proof. exact: linear0. Qed.
Lemma h2mx_dec (f : 'Hom(E,F)) i j : h2mx f i j = [<eb i; f (eb j) >].
Proof.
by rewrite dotp_mulmx applyfh c2hK !h2c_eb adjmx_delta 
  delta_mx_mulEr delta_mx_mulEl !eqxx !mul1r.
Qed.
End HermitianLfun.

Section HermitianLfunExtra.
Implicit Type (H G K: chsType).

Lemma h2mx_comp {H G K} (f: 'Hom(H,G)) (g: 'Hom(K,H)) :
  h2mx (f \o g)%VF = h2mx f *m h2mx g.
Proof.
by rewrite h2mxE f2mx_comp trmx_mul !h2mxE 
  -{1}[(f2mx f)^T]mulmx1 -mulmx_v2h1 !mulmxA.
Qed.

Lemma h2mx1 {G} : h2mx (\1%VF : 'End(G)) = 1%:M.
Proof. by apply/mx2h_inj/lfunP=>u; rewrite h2mxK lfunE/= applyfh mx2hK mul1mx h2cK. Qed.  

Lemma mx2h1 {G} : mx2h 1%:M = (\1%VF : 'End(G)).
Proof. by rewrite -h2mx1 h2mxK. Qed.  

End HermitianLfunExtra.

Section OuterProduct.
Context {E F: hermitianType}.

Local Notation outp := (@outp E F).
Local Notation "[> u ; v <]" := (outp u v).

Lemma outpE (u : F) (v w : E) : [> u ; v <] w = [<v ; w >] *: u.
Proof. by rewrite outp.unlock lfunE. Qed.

Lemma linear_outp u : antilinear (outp u).
Proof.
move=>a v w; apply/lfunP=>t.
by rewrite lfunE/= lfunE/= !outpE linearPl/= scalerDl scalerA.
Qed.

HB.instance Definition _ u := GRing.isLinear.Build C E 'Hom(E, F) _ (outp u) (linear_outp u).

Lemma linear_outpr u : linear (outp^~ u).
Proof.
by move=>a v w; apply/lfunP=>t; rewrite lfunE/= lfunE/= !outpE linearP/=.
Qed.

HB.instance Definition _ := bilinear_isBilinear.Build C F E
  'Hom(E, F) *:%R (Num.conj_op \;  *:%R) outp (linear_outpr, linear_outp).

Lemma outp_eq0 (u : F) (v : E) :
  [> u ; v <] == 0 = ((u == 0) || (v == 0)).
Proof.
case Eu: (u == 0); first by move: Eu=>/eqP->; rewrite linear0l eqxx.
case Ev: (v == 0); first by move: Ev=>/eqP->; rewrite linear0r eqxx.
case: eqP=>// /lfunP/(_ v)/eqP.
by rewrite outpE lfunE/= scaler_eq0 Eu dotp_eq0 Ev.
Qed.

Lemma out0p u : [> 0; u <] = 0. Proof. exact: linear0l. Qed.
Lemma outpNl w : {morph (outp^~ w) : u / -u}. Proof. exact: linearNl. Qed.
Lemma outpBl w : {morph (outp^~ w) : u v / u - v}. Proof. exact: linearBl. Qed.
Lemma outpDl w : {morph (outp^~ w) : u v / u + v}. Proof. exact: linearDl. Qed.
Lemma outpMnl w n : {morph (outp^~ w) : u / u *+ n}. Proof. exact: linearMnl. Qed.
Lemma outpMNnl w n : {morph (outp^~ w) : u / u *- n}. Proof. exact: linearMNnl. Qed.
Lemma outp0 u : [> u; 0 <] = 0. Proof. exact: linear0. Qed.
Lemma outpNr w : {morph outp w : u / -u}. Proof. exact: linearN. Qed.
Lemma outpBr w : {morph outp w : u v / u - v}. Proof. exact: linearB. Qed.
Lemma outpDr w : {morph outp w : u v / u + v}. Proof. exact: linearD. Qed.
Lemma outpMnr w n : {morph outp w : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma outpMNnr w n : {morph outp w : u / u *- n}. Proof. exact: linearMNn. Qed.

Lemma outpZl (x : C) u v : [> x *: u; v <] = x *: [> u; v <].
Proof. exact: linearZl_LR. Qed.

Lemma outpPl (x : C) u v w : [> x *: u + v ; w <] = x *: [> u; w <] + [> v; w <].
Proof. exact: linearPl. Qed.

Lemma outp_suml (I : Type) (r : seq I) P (f : I -> F) u :
  [> \sum_(v <- r | P v) f v; u <] = \sum_(v <- r | P v) [> f v; u <].
Proof. exact: linear_sumlz. Qed.

Lemma outpZr (x : C) u v : [> u; x *: v <] = x^* *: [> u; v <].
Proof. exact: linearZ. Qed.

Lemma outpPr (x : C) u v w : [> u; x *: v + w <] = x^* *: [> u; v <] + [> u; w <].
Proof. exact: linearP. Qed.

Lemma outp_sumr (I : Type) (r : seq I) P (f : I -> E) u :
  [> u; \sum_(v <- r | P v) f v <] = \sum_(v <- r | P v) [> u; f v <].
Proof. exact: linear_sum. Qed.

End OuterProduct.

Section CanonicalOuterProduct.
Context {E F : chsType}.

Local Notation outp := (@outp E F).
Local Notation "[> u ; v <]" := (outp u v).

(* Agreement with the original canonical-coordinate outer product. *)
Lemma outp_canonicalE (u : F) (v : E) :
  [> u ; v <] = mx2h (h2c u *m (h2c v)^*t).
Proof.
apply/lfunP=>w; apply/h2c_inj.
rewrite outpE linearZ/= applyfh c2hK mx2hK -mulmxA dotp_mulmx.
by apply/esym/matrixP=>i j; rewrite mxE ord1 big_ord1 !mxE mulrC.
Qed.

Lemma h2mx_eb i j : h2mx [> eb i ; eb j <] = delta_mx i j.
Proof. by rewrite outp_canonicalE mx2hK !h2c_eb adjmx_delta mul_delta_mx. Qed.
Lemma mx2h_eb i j : mx2h (delta_mx i j) = [> eb i ; eb j <].
Proof. by apply/h2mx_inj; rewrite h2mx_eb mx2hK. Qed.

End CanonicalOuterProduct.

Local Open Scope lfun_scope.
Section ConjvTheory.
Context {H: chsType}.

Local Notation conjv := (@conjv H).

Lemma conjv_eb i : (eb i)^*v = (eb i :H).
Proof. by rewrite conjv.unlock h2c_eb conjmx_delta c2h_eb. Qed.  

Lemma conjv_is_antilinear : antilinear conjv.
Proof. by move=>a u v; rewrite conjv.unlock !linearP. Qed.
HB.instance Definition _ := GRing.isLinear.Build C H H _ conjv conjv_is_antilinear.

Lemma conjv0 : conjv 0 = 0. Proof. exact: linear0. Qed.
Lemma conjvN : {morph conjv : u / -u}. Proof. exact: linearN. Qed.
Lemma conjvB : {morph conjv : u v / u - v}. Proof. exact: linearB. Qed.
Lemma conjvD : {morph conjv : u v / u + v}. Proof. exact: linearD. Qed.
Lemma conjvMn n : {morph conjv : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma conjvMNn n : {morph conjv : u / u *- n}. Proof. exact: linearMNn. Qed.
Lemma conjvZ c (u: H) : (c *: u)^*v = c^* *: u^*v. Proof. exact: linearZ. Qed.

Lemma conjvP c (u v: H) : (c *: u + v)^*v = c^* *: u^*v + v^*v.
Proof. exact: linearP. Qed.

Lemma conjv_sum (I : Type) (r : seq I) P (f : I -> H) :
  (\sum_(i <- r | P i) f i)^*v = \sum_(i <- r | P i) (f i)^*v.
Proof. exact: linear_sum. Qed.

Lemma conjvK : involutive conjv.
Proof. by move=> v; rewrite conjv.unlock c2hK conjmxK h2cK. Qed.

Lemma conjv_inj : injective conjv.
Proof. exact (inv_inj conjvK). Qed.

Lemma conjv_dot (u v : H) : [< u^*v ;  v ^*v >] = [< v ; u >].
Proof.
rewrite !dotp_mulmx conjv.unlock !c2hK !mxE.
by apply eq_bigr => i _; rewrite !mxE mulrC conjCK.
Qed.

Lemma conjv_dotr (u v : H) : [< u ; v^*v >] = [< v; u^*v >].
Proof. by rewrite -{1}(conjvK u) conjv_dot. Qed.

Lemma conjv_dotl (u v : H) : [< u^*v ; v >] = [< v^*v; u >].
Proof. by rewrite -{2}(conjvK u) conjv_dot. Qed.

End ConjvTheory.

Lemma adj_lfunE (E F : chsType) (f : 'Hom(E,F)) :
  adj_lfun f = mx2h (h2mx f)^*t.
Proof.
apply/lfunP=>u; apply/intro_dotr=>v.
rewrite adj_lfun_dotE.
by rewrite !dotp_mulmx !applyfh !c2hK mx2hK adjmxM adjmxK mulmxA.
Qed.

Section AdjDotTheory.
Context {H G : hermitianType}.
Implicit Type (f : 'Hom(H,G)) (g : 'Hom(G,H)).
Local Notation adjf := (@adj_lfun H G).

Lemma adj_dotEl f u v : [< f^A u ; v >] = [< u ; f v >].
Proof. exact: adj_lfun_dotE. Qed.

Lemma adj_dotEr f u v : [< u ; f^A v >] = [< f u ; v >].
Proof. by rewrite -conj_dotp -[RHS]conj_dotp -adj_dotEl. Qed.

End AdjDotTheory.

Section AdjLfunTheory.
Context {H G : hermitianType}.
Implicit Type (f : 'Hom(H,G)) (g : 'Hom(G,H)).
Local Notation adjf := (@adj_lfun H G).

Lemma adjfK : cancel adjf (@adj_lfun G H).
Proof.
move=>f; apply/lfunP=>u; apply/intro_dotl=>v.
by rewrite adj_dotEr adj_dotEl.
Qed.

Lemma adjf_inj : injective adjf.
Proof. exact (can_inj adjfK). Qed.

Lemma adjf_is_antilinear : antilinear adjf.
Proof.
move=>a f g /=; apply/lfunP=>u; apply/intro_dotl=>v.
by rewrite adj_dotEr !lfunE/= !lfunE/= dotpDl dotpZl dotpDr dotpZr !adj_dotEr.
Qed.
HB.instance Definition _ := GRing.isLinear.Build C 'Hom(H,G) 'Hom(G,H) _
  adjf adjf_is_antilinear.

Lemma adjf0 : adjf 0%:VF = 0. Proof. exact: linear0. Qed.
Lemma adjfN : {morph adjf : u / -u}. Proof. exact: linearN. Qed.
Lemma adjfB : {morph adjf : u v / u - v}. Proof. exact: linearB. Qed.
Lemma adjfD : {morph adjf : u v / u + v}. Proof. exact: linearD. Qed.
Lemma adjfMn n : {morph adjf : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma adjfMNn n : {morph adjf : u / u *- n}. Proof. exact: linearMNn. Qed.
Lemma adjfZ x f : (x *: f)^A = x^* *: f^A. Proof. exact: linearZ. Qed.

Lemma adjfP x f1 f2 : (x *: f1 + f2)^A = x^* *: f1^A + f2^A.
Proof. exact: linearP. Qed.

Lemma adjf_sum (I : Type) (r : seq I) P (F : I -> 'Hom(H,G)) :
  (\sum_(i <- r | P i) F i)^A = \sum_(i <- r | P i) (F i)^A.
Proof. exact: linear_sum. Qed.

Lemma adjf_comp {K : hermitianType} (f : 'Hom(G,K)) (g : 'Hom(H,G)) :
  ((f \o g)^A = g^A \o f^A)%VF.
Proof.
apply/lfunP=>u; apply/intro_dotl=>v.
by rewrite adj_dotEr !lfunE/= !adj_dotEr.
Qed.

Lemma adjf1 : (\1 : 'Hom(H,H))^A = \1.
Proof. by apply/lfunP=>u; apply/intro_dotl=>v; rewrite adj_dotEr !lfunE. Qed.

End AdjLfunTheory.

Section AdjTrConjLfunTheory.
Context {H G: chsType}.
Implicit Type (f: 'Hom(H, G)) (g : 'Hom(G,H)).

Local Notation adjf := (@adj_lfun H G).
Local Notation conjf := (@conj_lfun H G).
Local Notation trf := (@tr_lfun H G).

Lemma conjfE f u : (f^C u = (f%VF u^*v)^*v)%VF.
Proof. by rewrite !applyfh conj_lfun.unlock mx2hK conjv.unlock !c2hK conjmxM conjmxK. Qed. 

Lemma conjfK : involutive conjf.
Proof. by move=>f; rewrite conj_lfun.unlock mx2hK conjmxK h2mxK. Qed.  

Lemma conjf_inj : injective conjf.
Proof. exact (inv_inj conjfK). Qed.

Lemma conjf_is_antilinear : antilinear conjf.
Proof. by move=> a f g; apply h2mx_inj; rewrite conj_lfun.unlock /= !linearP. Qed.
HB.instance Definition _ := GRing.isLinear.Build C 'Hom(H, G) 'Hom(H, G) _
  conjf conjf_is_antilinear.

Lemma conjf0 : conjf 0%:VF = 0. Proof. exact: linear0. Qed.
Lemma conjfN : {morph conjf : u / -u}. Proof. exact: linearN. Qed.
Lemma conjfB : {morph conjf : u v / u - v}. Proof. exact: linearB. Qed.
Lemma conjfD : {morph conjf : u v / u + v}. Proof. exact: linearD. Qed.
Lemma conjfMn n : {morph conjf : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma conjfMNn n : {morph conjf : u / u *- n}. Proof. exact: linearMNn. Qed.
Lemma conjfZ x f : (x *: f)^C = x^* *: f^C. Proof. exact: linearZ. Qed.

Lemma conjfP x f1 f2 : (x *: f1 + f2)^C = x^* *: f1^C + f2^C.
Proof. exact: linearP. Qed.

Lemma conjf_sum (I : Type) (r : seq I) P (F : I -> 'Hom(H,G)) :
  (\sum_(i <- r | P i) F i)^C = \sum_(i <- r | P i) (F i)^C.
Proof. exact: linear_sum. Qed.

Lemma conjf_comp {K: chsType} (f: 'Hom(G, K)) (g: 'Hom(H, G)) :
  ((f \o g)^C = f^C \o g^C)%VF.
Proof. by apply/h2mx_inj; rewrite conj_lfun.unlock !h2mx_comp !mx2hK conjmxM. Qed.

Lemma conjf1 : (\1 : 'Hom(H,H))^C = \1.
Proof. by apply/h2mx_inj; rewrite conj_lfun.unlock mx2hK h2mx1 conjmx1. Qed.

Lemma trfCA f : f^T = f^C^A.
Proof. by rewrite tr_lfun.unlock !adj_lfunE conj_lfun.unlock mx2hK adjmxCT conjmxK. Qed.

Lemma trfAC f : f^T = f^A^C.
Proof. by rewrite tr_lfun.unlock !adj_lfunE conj_lfun.unlock mx2hK adjmxTC conjmxK. Qed.

Lemma trfK : cancel trf (@tr_lfun G H).
Proof. by move=>f; rewrite tr_lfun.unlock mx2hK trmxK h2mxK. Qed.  

Lemma trf_inj : injective trf.
Proof. exact (can_inj trfK). Qed.

Lemma trf_is_linear : linear trf.
Proof. by move=> a f g; apply/h2mx_inj; rewrite tr_lfun.unlock /= !linearP. Qed.
HB.instance Definition _ := GRing.isLinear.Build C 'Hom(H, G) 'Hom(G, H) _
  trf trf_is_linear.

Lemma trf0 : trf 0%:VF = 0. Proof. exact: linear0. Qed.
Lemma trfN : {morph trf : u / -u}. Proof. exact: linearN. Qed.
Lemma trfB : {morph trf : u v / u - v}. Proof. exact: linearB. Qed.
Lemma trfD : {morph trf : u v / u + v}. Proof. exact: linearD. Qed.
Lemma trfMn n : {morph trf : u / u *+ n}. Proof. exact: linearMn. Qed.
Lemma trfMNn n : {morph trf : u / u *- n}. Proof. exact: linearMNn. Qed.
Lemma trfZ x f : (x *: f)^T = x *: f^T%VF. Proof. exact: linearZ. Qed.

Lemma trfP x f1 f2 : (x *: f1 + f2)^T = x *: f1^T%VF + f2^T%VF.
Proof. exact: linearP. Qed.

Lemma trf_sum (I : Type) (r : seq I) P (F : I -> 'Hom(H,G)) :
  (\sum_(i <- r | P i) F i)^T = \sum_(i <- r | P i) (F i)^T%VF.
Proof. exact: linear_sum. Qed.

Lemma trf_comp {K: chsType} (f: 'Hom(G, K)) (g: 'Hom(H, G)) :
  ((f \o g)^T = g^T \o f^T)%VF.
Proof. by apply/h2mx_inj; rewrite tr_lfun.unlock !h2mx_comp !mx2hK trmx_mul. Qed.

Lemma trf1 : (\1 : 'Hom(H,H))^T = \1.
Proof. by apply/h2mx_inj; rewrite tr_lfun.unlock mx2hK h2mx1 trmx1. Qed.

Lemma tr_dotEl f u v : [< f^T%VF u ; v >] = [< u ; f^C v >].
Proof. by rewrite trfCA adj_dotEl. Qed.

Lemma tr_dotEr f u v : [< u ; f^T%VF v >] = [< f^C u ; v >].
Proof. by rewrite -conj_dotp -[RHS]conj_dotp -tr_dotEl. Qed.

Lemma conj_dotEl f u v : [< f^C u ; v >] = [< u ; f^T%VF v >].
Proof. by rewrite tr_dotEr. Qed.

Lemma conj_dotEr f u v : [< u ; f^C v >] = [< f^T%VF u ; v >].
Proof. by rewrite tr_dotEl. Qed.

Lemma h2mx_adj f : h2mx (f^A) = (h2mx f)^*t.
Proof. by rewrite !adj_lfunE mx2hK. Qed.

Lemma h2mx_tr f : h2mx (f^T) = (h2mx f)^T%R.
Proof. by rewrite tr_lfun.unlock mx2hK. Qed.

Lemma h2mx_conj f : h2mx (f^C) = (h2mx f)^*m.
Proof. by rewrite conj_lfun.unlock mx2hK. Qed.

Lemma mx2h_adj m : mx2h (m^*t) = adjf (mx2h m).
Proof. by rewrite !adj_lfunE mx2hK. Qed.

Lemma mx2h_tr m : mx2h (m^T)%R = trf (mx2h m).
Proof. by rewrite tr_lfun.unlock mx2hK. Qed.

Lemma mx2h_conj m : mx2h (m^*m) = conjf (mx2h m).
Proof. by rewrite conj_lfun.unlock mx2hK. Qed.

End AdjTrConjLfunTheory.

Section AdjTrConjLfunTrans.
Implicit Type (H G: chsType).

Lemma adjfCT H G (f : 'Hom(H,G)) : f^A = f^C^T.
Proof. by rewrite trfCA conjfK. Qed.

Lemma adjfTC H G (f : 'Hom(H,G)) : f^A = f^T^C.
Proof. by rewrite trfAC conjfK. Qed.

Lemma conjfAT H G (f : 'Hom(H,G)) : f^C = f^A^T.
Proof. by rewrite trfAC adjfK. Qed.

Lemma conjfTA H G (f : 'Hom(H,G)) : f^C = f^T^A.
Proof. by rewrite trfCA adjfK. Qed.

Lemma lfCAC H G (f: 'Hom(H, G)) : f^C^A = f^A^C.
Proof. by rewrite -trfCA -trfAC. Qed.

Lemma lfACC H G (f: 'Hom(H, G)) : f^A^C = f^C^A.
Proof. by rewrite -trfCA -trfAC. Qed.

Lemma lfATC H G (f: 'Hom(H, G)) : f^A^T = f^T^A.
Proof. by rewrite -conjfAT -conjfTA. Qed.

Lemma lfTAC H G (f: 'Hom(H, G)) : f^T^A = f^A^T.
Proof. by rewrite -conjfAT -conjfTA. Qed.

Lemma lfCTC H G (f: 'Hom(H, G)) : f^C^T = f^T^C.
Proof. by rewrite -adjfCT -adjfTC. Qed.

Lemma lfTCC H G (f: 'Hom(H, G)) : f^T^C = f^C^T.
Proof. by rewrite -adjfCT -adjfTC. Qed.

End AdjTrConjLfunTrans.

Section OuterProductTheory.
Implicit Type (H G W: hermitianType).

Lemma adj_outp H G (u : H) (v : G) : [> u; v <]^A = [> v; u <].
Proof.
apply/lfunP=>t; apply/intro_dotl=>w.
by rewrite adj_dotEr !outpE linearZ/= linearZl_LR/= conj_dotp mulrC.
Qed.

Lemma outp_compl H G W (u : H) (v : G) (f : 'Hom(W,G)) : 
  [> u ; v <] \o f = [> u ; f^A v <].
Proof. by apply/lfunP=>w; rewrite lfunE/= !outpE -adj_dotEl. Qed.

Lemma outp_compr H G W (u : H) (v : G) (f : 'Hom(H,W)) : 
  f \o [> u ; v <] = [> f u ; v <].
Proof. by apply/lfunP=>w; rewrite lfunE/= !outpE linearZ. Qed.

Lemma outp_comp H G W (u : H) (v w : G) (t : W) : 
  [> u ; v <] \o [> w ; t <] = [< v ; w >] *: [> u ; t <].
Proof. by rewrite outp_compr outpE linearZl_LR. Qed.

Lemma outpD H (u v : H) : [> u + v; u + v <] =
  [> u; u <] + [> v; v <] + ([> u; v <] + [> u; v <]^A).
Proof.
rewrite !(outpDr, outpDl) adj_outp -!addrA; congr (_ + _).
by rewrite [RHS]addrC addrCA !addrA.
Qed.

End OuterProductTheory.

Section CanonicalOuterProductTheory.
Implicit Type (H G : chsType).

Lemma conj_outp H G (u : H) (v : G) : [> u; v <]^C = [> u^*v; v^*v <].
Proof. by apply/lfunP=>t; rewrite conjfE !outpE conjvZ conj_dotp conjv_dotl. Qed.

Lemma tr_outp H G (u : H) (v : G) : [> u; v <]^T = [> v^*v ; u^*v <].
Proof. by rewrite trfAC adj_outp conj_outp. Qed.

End CanonicalOuterProductTheory.

Section ScalarHermitian.

Definition ncfdotp (a b : C^o) :=  a^* * b.

Lemma ncfdotp_ge0 : forall v, 0 <= ncfdotp v v.
Proof. by move=>v; rewrite /ncfdotp -normCKC exprn_ge0. Qed.
Lemma ncfdotp0_eq0 : forall v, (ncfdotp v v == 0) = (v == 0).
Proof. by move=>v; rewrite /ncfdotp -normCKC expf_eq0/= normr_eq0. Qed.
Lemma conj_ncfdotp : forall u v, (ncfdotp u v)^* = ncfdotp v u.
Proof. by move=>u v; rewrite /ncfdotp rmorphM/= conjCK mulrC. Qed.
Lemma linear_ncfdotp : forall u, linear_for *%R (ncfdotp u).
Proof. by move=>w a u v; rewrite /ncfdotp mulrDr /GRing.scale/= mulrCA. Qed.

Definition ncf_regular_hermitianMixin := @Vector_isHermitianSpace.Build C^o
  ncfdotp ncfdotp_ge0 ncfdotp0_eq0 conj_ncfdotp linear_ncfdotp.
HB.instance Definition _ := ncf_regular_hermitianMixin.
#[local] HB.instance Definition _ := HermitianSpace.copy C C^o.

Lemma ncf_dim_proper : (dim C^o > 0)%N.
Proof. by []. Qed.
Definition ncf_eb (i : 'I_(dim C^o)) : C^o := 1.
Lemma ncf_eb_dot i j : [<ncf_eb i ; ncf_eb j >] = (i == j)%:R.
Proof. by rewrite/ncf_eb/= !ord1 /dotp/=/ncfdotp conjC1 mulr1. Qed.
Definition ncf_regular_chsMixin := @HermitianSpace_isCanonical.Build C^o
  ncf_eb ncf_eb_dot ncf_dim_proper.
HB.instance Definition _ := ncf_regular_chsMixin.
#[local] HB.instance Definition _ := CanonicalHermitianSpace.copy C C^o.

End ScalarHermitian.

Lemma mxtrace_delta (R : ringType) m (i j : 'I_m) : 
  \tr (delta_mx i j : 'M[R]__) = (i == j)%:R.
Proof.
rewrite /mxtrace (bigD1 i)//= big1=>[k/negPf nk|];
by rewrite mxE ?nk// eqxx/= addr0.
Qed.

(* linear function forms a Hermitian space *)
(* the norm is l2norm. we do not use it since we later use trace norm *)
Section LfunHermitian.
Context {U V : chsType}.

Let F := 'Hom(U,V).

Definition lfundotp (a b : F) :=  \tr (h2mx (a^A \o b)).

Lemma lfundotp_ge0 v : 0 <= lfundotp v v.
Proof. by rewrite/lfundotp h2mx_comp !adj_lfunE mx2hK mxtrace_mulC; apply/form_tr_ge0. Qed.
Lemma lfundotp0_eq0 v : (lfundotp v v == 0) = (v == 0).
Proof.
rewrite/lfundotp h2mx_comp !adj_lfunE mx2hK mxtrace_mulC -eqb_iff; split.
by move=>/eqP/form_tr_eq0/(f_equal mx2h); rewrite h2mxK mx2h0=>->.
by move=>/eqP->; rewrite h2mx0 mul0mx linear0.
Qed.
Lemma conj_lfundotp u v : (lfundotp u v)^* = lfundotp v u.
Proof. by rewrite/lfundotp !adj_lfunE -mxtrace_adj !h2mx_comp !mx2hK adjmxM adjmxK. Qed.
Lemma linear_lfundotp u : linear_for *%R (lfundotp u).
Proof.
by move=>a v w; rewrite/lfundotp comp_lfunDr !linearD/= -comp_lfunZr !linearZ/=.
Qed.

Definition lfun_hermitianMixin := @Vector_isHermitianSpace.Build 'Hom(U,V)
  lfundotp lfundotp_ge0 lfundotp0_eq0 conj_lfundotp linear_lfundotp.
Definition lfun_hermitianType : hermitianType := (HB.pack 'Hom(U,V) lfun_hermitianMixin).
#[local] HB.instance Definition _ := lfun_hermitianMixin.
#[local] HB.instance Definition _ := Num.NormedZmodule.copy 'Hom(U,V)
  (('Hom(U,V) : hermitianType) : normedZmodType C).

Lemma lfun_dim_proper : (dim 'Hom(U,V) > 0)%N.
Proof. by rewrite/dim/= muln_gt0 !dim_proper. Qed.
Definition lfun_eb (i : 'I_(dim 'Hom(U,V))) : 'Hom(U,V) 
  := [> eb (mxtens_unindex i).2; eb (mxtens_unindex i).1 <].
Lemma lfun_eb_dot i j : [<lfun_eb i ; lfun_eb j >] = (i == j)%:R.
Proof.
rewrite/lfun_eb/dotp/=/lfundotp h2mx_comp adj_outp !outp_canonicalE !mx2hK.
rewrite !h2c_eb !adjmx_delta !mul_delta_mx mul_delta_mx_cond linearMn/= mxtrace_delta.
rewrite -(can_eq (@mxtens_unindexK _ _)) -pair_eqE/=.
by case: eqP=>_; case: eqP.
Qed.

Definition lfun_chsMixin := @HermitianSpace_isCanonical.Build 'Hom(U,V)
  lfun_eb lfun_eb_dot lfun_dim_proper.
Definition lfun_chsType : chsType := HB.pack 'Hom(U,V) lfun_chsMixin.

Lemma lfun_hnormE (u : 'Hom(U,V)) : `|u| = l2normC (h2mx u).
Proof. by rewrite hnormE /dotp/= /lfundotp h2mx_comp l2normC_dotV !adj_lfunE mx2hK. Qed.

End LfunHermitian.

(* Orthonormal families, states, trace, rank, topology and vector norms. *)
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.

HB.mixin Record isPONB (H : hermitianType) (F : finType) (f : F -> H) := {
  onb_dot : forall i j, [< f i ; f j >] = (i == j)%:R;
}.

#[short(type="ponbType")]
HB.structure Definition PONB (H : hermitianType) (F : finType) :=
  { f of isPONB H F f}.

Notation "''PONB' ( F ; S )" := (ponbType S F) : type_scope.
Notation "''PONB'" := ('PONB(_;_)) (only parsing) : type_scope.

Module PONBExports.
#[deprecated(since="mathcomp 2.0.0", note="Use PONB.clone instead.")]
Notation "[ 'PONB' 'of' f 'as' g ]" := (@PONB.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use PONB.clone instead.")]
Notation "[ 'PONB' 'of' f ]" := (@PONB.clone _ _ f _) : form_scope.
End PONBExports.
HB.export PONBExports.

HB.mixin Record isFullDim (H : hermitianType) (F : finType) f of @PONB H F f := {
  onb_card : #|F| = dim H;
}.

#[short(type="onbType")]
HB.structure Definition ONB (H : hermitianType) (F : finType) :=
  { f of @PONB H F f & @isFullDim H F f}.

Notation "''ONB' ( F ; S )" := (onbType S F) : type_scope.
Notation "''ONB' ( U )" := (onbType U 'I_(dim U)) : type_scope.
Notation "''ONB'" := ('ONB(_;_)) (only parsing) : type_scope.

Module ONBExports.
#[deprecated(since="mathcomp 2.0.0", note="Use ONB.clone instead.")]
Notation "[ 'ONB' 'of' f 'as' g ]" := (@ONB.clone _ _ f g) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use ONB.clone instead.")]
Notation "[ 'ONB' 'of' f ]" := (@ONB.clone _ _ f _) : form_scope.
End ONBExports.
HB.export ONBExports.

HB.factory Record isONB (H : hermitianType) (F : finType) (f : F -> H) := {
  onb_dot : forall i j, [< f i ; f j >] = (i == j)%:R;
  onb_card : #|F| = dim H;
}.
HB.builders Context H F f of isONB H F f.
  HB.instance Definition _ := isPONB.Build H F f onb_dot.
  HB.instance Definition _ := isFullDim.Build H F f onb_card.
HB.end.

HB.mixin Record isPartialState (U : hermitianType) (u : U) := {
  ps_dot : [< u ; u >] <= 1;
}.

#[short(type="psType")]
HB.structure Definition PartialState (U : hermitianType) :=
  { u of isPartialState U u }.

Notation "''PS' ( S )" := (psType S) : type_scope.
Notation "''PS'" := ('PS(_)) (only parsing) : type_scope.

Module PartialStateExports.
#[deprecated(since="mathcomp 2.0.0", note="Use PartialState.clone instead.")]
Notation "[ 'PS' 'of' u 'as' v ]" := (@PartialState.clone _ u v) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use PartialState.clone instead.")]
Notation "[ 'PS' 'of' u ]" := (@PartialState.clone _ u _) : form_scope.
End PartialStateExports.
HB.export PartialStateExports.

HB.mixin Record Partial_isNormalState (U : hermitianType) u of PartialState U u := {
  ns_dot : [< u ; u >] = 1;
}.

#[short(type="nsType")]
HB.structure Definition NormalState (U : hermitianType) :=
  { u of PartialState U u & Partial_isNormalState U u}.

Notation "''NS' ( S )" := (nsType S) : type_scope.
Notation "''NS'" := ('NS(_)) (only parsing) : type_scope.

Module NormalStateExports.
#[deprecated(since="mathcomp 2.0.0", note="Use NormalState.clone instead.")]
Notation "[ 'NS' 'of' u 'as' v ]" := (@NormalState.clone _ u v) : form_scope.
#[deprecated(since="mathcomp 2.0.0", note="Use NormalState.clone instead.")]
Notation "[ 'NS' 'of' u ]" := (@NormalState.clone _ u _) : form_scope.
End NormalStateExports.
HB.export NormalStateExports.

HB.factory Record isNormalState (U : hermitianType) (u : U) := {
  ns_dot : [< u ; u >] = 1;
}.
HB.builders Context U u of isNormalState U u.
  Lemma ps_dot : [< u ; u >] <= 1.
  Proof. by rewrite ns_dot. Qed.
  HB.instance Definition _ := isPartialState.Build U u ps_dot.
  HB.instance Definition _ := Partial_isNormalState.Build U u ns_dot.
HB.end.

Program Definition PartialState_subType (U : hermitianType) := 
  @isSub.Build U (fun u => [< u ; u >] <= 1) (psType U) 
  (@PartialState.sort U) (fun (u : U) (H : [< u ; u >] <= 1) => 
  PartialState.Pack (PartialState.Class (isPartialState.Axioms_ u H))) _ (fun _ _ => erefl).
Next Obligation.
move=>U f X u; move: (@ps_dot _ u) (X _ (@ps_dot _ u)).
by case: u=>/= u [[Pu1]] Pu2; rewrite (eq_irrelevance Pu1 Pu2).
Qed.
HB.instance Definition _ (U : hermitianType) := @PartialState_subType U.
HB.instance Definition _ (U : hermitianType) := [Equality of (psType U) by <:].
HB.instance Definition _ (U : hermitianType) := [Choice of (psType U) by <:].

Program Definition NormalState_subType (U : hermitianType) := 
  @isSub.Build U (fun u => [< u ; u >] == 1) (nsType U) 
  (@NormalState.sort U) (fun (u : U) (H : [< u ; u >] == 1) => 
  NormalState.Pack (NormalState.Class 
  (Partial_isNormalState.Axioms_ (isPartialState.Axioms_ u _) (eqP H)))) _ (fun _ _ => erefl).
Next Obligation. by move=>??/eqP->. Qed.
Next Obligation.
move=>U f X u; move: (@ns_dot _ u)=>/eqP Pu; move: (X _ Pu).
case: u Pu=>/= u [[Pu1]] [Pu2] Pu3.
by rewrite (eq_irrelevance (_ Pu3) Pu1) (eq_irrelevance (_ Pu3) Pu2).
Qed.
HB.instance Definition _ (U : hermitianType) := @NormalState_subType U.
HB.instance Definition _ (U : hermitianType) := [Equality of (nsType U) by <:].
HB.instance Definition _ (U : hermitianType) := [Choice of (nsType U) by <:].

Section Build.
Variable (U : hermitianType) (u : U) (F : finType) (f : F -> U).

Definition PONB_Build (H : forall i j, [< f i ; f j >] = (i == j)%:R) :=
  PONB.Pack (PONB.Class (isPONB.Axioms_ F f H)).
Definition ONB_Build (H1 : forall i j, [< f i ; f j >] = (i == j)%:R) 
  (H2 : #|F| = dim U):= ONB.Pack (ONB.Class 
    (isFullDim.Axioms_ f (isPONB.Axioms_ F f H1) H2)).
Definition PS_Build (H : [< u ; u >] <= 1) := 
  PartialState.Pack (PartialState.Class (isPartialState.Axioms_ u H)).
Program Definition NS_Build (H : [< u ; u >] = 1) :=
  NormalState.Pack (NormalState.Class 
  (Partial_isNormalState.Axioms_ (isPartialState.Axioms_ u _) H)).
Next Obligation. by move=>->. Qed.

Lemma PONB_BuildE H : f = PONB_Build H.
Proof. by []. Qed.
Lemma ONB_BuildE H1 H2 : f = ONB_Build H1 H2.
Proof. by []. Qed.
Lemma PS_BuildE H : u = PS_Build H.
Proof. by []. Qed.
Lemma NS_BuildE H : u = NS_Build H.
Proof. by []. Qed.
End Build.

Arguments onb_dot [H F] s i j.
Arguments ps_dot [U] s.
Arguments ns_dot [U] s.

Definition hermeb (E : hermitianType) := (@hermitian_eb E).
Arguments hermeb {E}.
Lemma hermeb_dot (H : hermitianType) i j :
  [< @hermeb H i ; @hermeb H j >] = (i == j)%:R.
Proof. exact: hermitian_eb_onb. Qed.

Section DefaultONB.

HB.instance Definition _ (H : hermitianType) := isONB.Build H 'I_(dim H) 
  (@hermeb H) (@hermeb_dot H) (@card_ord _).

HB.instance Definition _ (H : chsType) := isONB.Build H 'I_(dim H) 
  eb eb_dot (@card_ord _).

End DefaultONB.


Section ONBBasic.
Variable (H : hermitianType) (F : finType) (f : 'ONB(F;H)).

Definition onb_tuple := [tuple f (enum_val i) | i < #|F| ].
Lemma onb_tuple_onbasis : onbasis_of {: H} onb_tuple.
Proof.
apply/ort_onbf; first by rewrite dimvf (@onb_card _ _ f).
apply/orthonormalP=>i j; rewrite size_tuple=>Pi Pj.
transitivity [< onb_tuple ~_ (Ordinal Pi); onb_tuple ~_ (Ordinal Pj) >].
  by rewrite !(tnth_nth 0).
by rewrite !tnth_map !tnth_ord_tuple onb_dot (inj_eq enum_val_inj).
Qed.

Lemma onb_vec (v : H) : v = \sum_i [< f i ; v >] *: f i.
Proof.
move: onb_tuple_onbasis=>/andP[] P1 P2.
rewrite (reindex (@enum_val F xpredT))/=.
  by exists enum_rank=>i _; rewrite ?enum_valK// enum_rankK.
rewrite [LHS](coord_basis P1) ?memvf//; apply eq_bigr=>i _.
rewrite -tnth_nth tnth_map tnth_ord_tuple; f_equal.
rewrite (dotp_onb _ _ onb_tuple_onbasis) ?memvf//.
have ->: f (enum_val i) = onb_tuple`_i.
  by rewrite -tnth_nth tnth_map tnth_ord_tuple.
under eq_bigr do rewrite (coord_free _ _ (basis_free P1)). 
rewrite (bigD1 i)//= big1=>[j /negPf|];
  first by rewrite eq_sym=>->; rewrite conjC0 mul0r.
by rewrite eqxx conjC1 addr0 mul1r.
Qed.

End ONBBasic.

Definition eb_vec (U : chsType) := @onb_vec U _ eb.

Section PONBComplement.
Variable (H : hermitianType) (F : finType) (f : 'PONB(F;H)).

Definition ponb2mx := \matrix_(i < \dim fullv, j < #|F|) 
  coord (vonbasis {: H}) i (f (enum_val j)).

Lemma ponb2mx_unitary : ponb2mx^*t \is unitarymx.
Proof.
apply/unitarymxP/matrixP=>j k.
rewrite -adjmxE adjmxK mulmx_rowcol -adj_col !mxE -(can_eq enum_valK).
under eq_bigr do rewrite !mxE.
by rewrite -(dotp_onb (A := fullv)) ?memvf// ?vonbasisP// onb_dot.
Qed.

Lemma ponb_card : (#|F| <= dim H)%N.
Proof.
move: ponb2mx_unitary (rank_leq_row ponb2mx)=>/mxrank_unitary.
by rewrite mxrank_map mxrank_tr =>->; rewrite dimvf.
Qed.

Definition ponb_compl (i : 'I_(dim H - #|F|)) :=
  \sum_j ((dsubmx (schmidt (col_mx (ponb2mx^*t) (0 : 'M_(dim H - #|F|,_))))) 
            i j)^* *: (vonbasis {: H})`_j.

Definition ponb_ext (i : F + 'I_(dim H - #|F|)%N) :=
  match i with inl j => f j | inr j => ponb_compl j end.

Lemma vonbasis_free (A : {vspace H}): free (vonbasis A).
Proof. by move: (vonbasisP A)=>/andP[] _ /ort_free. Qed.

#[local] Lemma ponb2mx_ext_ort i j :
  \sum_k (schmidt (col_mx (ponb2mx^*t) (0 : 'M_(dim H - #|F|,_)))) i k *
    ((schmidt (col_mx (ponb2mx^*t) (0 : 'M_(dim H - #|F|,_)))) j k)^* = (i == j)%:R.
Proof.
set U := schmidt _; have: U *m U^*t = 1%:M.
  by apply/unitarymxP/schmidt_unitarymx; rewrite dimvf subnKC// ponb_card.
by move=>/matrixP/(_ i j); rewrite !mxE; under eq_bigr do rewrite !mxE.
Qed.

#[local] Lemma ponb2mx_extE i j :
  coord (vonbasis fullv) j (f i) = 
    (schmidt (col_mx ponb2mx^*t 0) (lshift (dim H - #|F|) (enum_rank i)) j)^*.
Proof.
transitivity (ponb2mx j (enum_rank i)); first by rewrite mxE enum_rankK.
by rewrite -[ponb2mx]adjmxK {1}(unitary_ext ponb2mx_unitary) !mxE adjmxK -dimvf.
Qed.

Lemma ponb_compl_ponb i j : [< ponb_compl i ; ponb_compl j >] = (i == j)%:R.
Proof.
rewrite (dotp_onb _ _ (vonbasisP fullv)) ?memvf//.
under eq_bigr do rewrite !(coord_sum_free _ _ (vonbasis_free {: H})) conjCK !mxE.
by rewrite ponb2mx_ext_ort (inj_eq (@rshift_inj _ _)).
Qed.
HB.instance Definition _ :=
  isPONB.Build H 'I_(dim H - #|F|) ponb_compl ponb_compl_ponb.

Lemma ponb_ortho_compl i j : [< f i ; ponb_compl j >] = 0.
Proof.
rewrite (dotp_onb _ _ (vonbasisP fullv)) ?memvf//.
under eq_bigr do rewrite !(coord_sum_free _ _ (vonbasis_free {: H})) 
  ponb2mx_extE conjCK !mxE.
by rewrite ponb2mx_ext_ort eq_lrshift.
Qed.

Lemma ponb_ortho_complV i j : [< ponb_compl i ; f j >] = 0.
Proof. by rewrite -conj_dotp ponb_ortho_compl conjC0. Qed.

Lemma ponb_extE i : ponb_ext (inl i) = f i. Proof. by []. Qed.
Lemma ponb_extCE i : ponb_ext (inr i) = ponb_compl i. Proof. by []. Qed.

Lemma ponb_ext_onb i j : [< ponb_ext i ; ponb_ext j >] = (i == j)%:R.
Proof.
by case: i; case: j=>i j; rewrite /ponb_ext/= ?ponb_compl_ponb 
  ?onb_dot// ?ponb_ortho_compl ?ponb_ortho_complV.
Qed.
Lemma ponb_ext_card : #|{: F + 'I_(dim H - #|F|)%N}| = dim H.
Proof. by rewrite card_sum card_ord addnC subnK// ponb_card. Qed.
HB.instance Definition _ := isONB.Build H (F + 'I_(dim H - #|F|)%N)%type 
  ponb_ext ponb_ext_onb ponb_ext_card.

End PONBComplement.

Section ONBVectorTheory.
Variable (H : hermitianType) (F : finType) (f : 'ONB(F;H)).

Lemma intro_onbl (u v: H) : 
  (forall i, [< f i ; u >] = [< f i ; v >]) <-> u = v.
Proof.
split=>[P|->//]; apply intro_dotl=> t; rewrite (onb_vec f t) !dotp_suml.
by apply eq_bigr=>i _; rewrite !dotpZl P.
Qed.

Lemma intro_onbr (u v: H) : 
  (forall i, [< u ; f i >] = [< v ; f i >]) <-> u = v.
Proof.
split=>[|->//]; rewrite -intro_onbl=> P t.
by apply (can_inj conjCK); rewrite !conj_dotp.
Qed.

Lemma intro_onb (G : vectType C) (g h : 'Hom(H,G)) :
  (forall i, g (f i) = h (f i)) <-> g = h.
Proof.
split=>[P|->//]; apply/lfunP=>u; rewrite (onb_vec f u) !linear_sum/=.
by apply eq_bigr=>i _; rewrite !linearZ/= P.
Qed.

Lemma hnorm_onbE u : 
  `| u | = sqrtC (\sum_i `| [< u ; f i >] | ^+ 2).
Proof.
rewrite hnormE; f_equal; rewrite {2}[u](onb_vec f) dotp_sumr.
by apply eq_bigr=>i _; rewrite dotpZr -conj_dotp -normCKC.
Qed.

End ONBVectorTheory.

Section PartialStateTheory.
Variable (U : hermitianType).
Implicit Types (F : finType).

Lemma ps_norm (v : 'PS(U)) : `|v : U| <= 1.
Proof. by rewrite hnorm_le1 ps_dot. Qed.

Lemma ponb_ns F (f : 'PONB(F;U)) i : [< f i ; f i >] = 1.
Proof. by rewrite onb_dot eqxx. Qed.

#[non_forgetful_inheritance]
HB.instance Definition _ F (f : 'PONB(F;U)) (i : F) := 
  isNormalState.Build U (f i) (ponb_ns f i).

#[non_forgetful_inheritance]
HB.instance Definition _ F (f : 'ONB(F;U)) (i : F) := 
  NormalState.copy (f i) ((f : 'PONB) i : 'NS).

Lemma zero_ps_subproof : [<0 : U ; 0>] <= 1.
Proof. by rewrite linear0 ler01. Qed.
HB.instance Definition _ := isPartialState.Build U 0 zero_ps_subproof.

End PartialStateTheory.

Section NormalizedStateTheory.
Variable (U : hermitianType) (v : 'NS(U)).

Lemma ns_norm : `|v : U| = 1.
Proof. by rewrite hnormE ns_dot sqrtC1. Qed.

Lemma ns_neq0 : (v : U) != 0.
Proof. by rewrite -normr_eq0 ns_norm oner_neq0. Qed.

Lemma ns_eq0F : (v : U) == 0 = false.
Proof. by apply/eqP/eqP; exact: ns_neq0. Qed.

Lemma ns_scale_eq0 (c : C) : c *: (v : U) == 0 = (c == 0).
Proof. by rewrite scaler_eq0 ns_eq0F orbF. Qed.

Lemma ns_scaleI : injective (GRing.scale ^~ (v : U)).
Proof.
by move=>??/eqP; rewrite -subr_eq0 -scalerBl ns_scale_eq0 subr_eq0=>/eqP.
Qed.

End NormalizedStateTheory.

Section DefaultNS.
HB.instance Definition _ (H : hermitianType) (i : 'I_(dim H)) := 
  NormalState.copy (hermeb i) ((hermeb : 'ONB) i : 'NS).

HB.instance Definition _ (H : chsType) (i : 'I_(dim H)) := 
  NormalState.copy (eb i) ((eb : 'ONB) i : 'NS).

End DefaultNS.


Notation "x %:H" := (x : (_ : chsType))
  (at level 2, left associativity, format "x %:H") : ring_scope.
Reserved Notation "'\h_' p | v |" (at level 2, format "'\h_' p |  v  |").
Reserved Notation "'\h_' ( p ) | v |" (at level 2).
Reserved Notation "'\hoo|' v |" (at level 2).
Reserved Notation "'\h1|' v |" (at level 2).
Reserved Notation "'\h2|' v |" (at level 2).
Lemma hnorm_cauchy (E : hermitianType) (u v : E) :
  `| [< u ; v >] | <= `| u | * `| v |.
Proof. by rewrite !hnormE CauchySchwartz_sqrt. Qed.
Definition hnorm_triangle := @ler_normD C.

Local Open Scope lfun_scope.
Lemma adjf_unique (E F : hermitianType) (f : 'Hom(E,F)) (g : F -> E) :
  (forall u v, [< g u ; v >] = [< u ; f v >]) -> g =1 adj_lfun f.
Proof.
move=>H u; apply/intro_dotr=>v.
by rewrite H adj_lfun_dotE.
Qed.

Lemma outp_complV (H G W : hermitianType) (u : H) (v : W) (g : 'Hom(H,G)) :
  [> g u ; v <] = g \o [> u ; v <].
Proof. by rewrite outp_compr. Qed.

Lemma outp_comprV (H G W : hermitianType) (u : H) (v : G) (g : 'Hom(G,W)) :
  [> u ; g v <] = [> u ; v <] \o g^A.
Proof. by rewrite outp_compl adjfK. Qed.

Section PONBDot.
Variable (H : hermitianType) (F : finType) (f : 'PONB(F;H)).

Lemma outpE_onb_cond (G : hermitianType) (v : G) j k : 
  [> v ; f j <] (f k) = (j == k)%:R *: v.
Proof. by rewrite outpE onb_dot. Qed.

Lemma outpE_onb (G : hermitianType) (v : G) j : 
  [> v ; f j <] (f j) = v.
Proof. by rewrite outpE_onb_cond eqxx scale1r. Qed.

Lemma outp_comp_onb_cond (G K : hermitianType) (u : G) (v : K) j k :
  [> u ; f j <] \o [> f k ; v <] = (j == k)%:R *: [> u ; v <].
Proof. by rewrite outp_comp onb_dot. Qed.

Lemma outp_comp_onb (G K : hermitianType) (u : G) (v : K) j :
  [> u ; f j <] \o [> f j ; v <] = [> u ; v <].
Proof. by rewrite outp_comp_onb_cond eqxx scale1r. Qed.

End PONBDot.

Section ONBTheory.
Variable (H : hermitianType) (F : finType) (f : 'ONB(F;H)).

Lemma sumonb_out : \sum_i [> f i ; f i <] = \1.
Proof.
apply/lfunP=>u; rewrite lfunE/= sum_lfunE [RHS](onb_vec f).
by under eq_bigr do rewrite outpE.
Qed.

Lemma onb_lfun (G : hermitianType) (g : 'Hom(H,G)) : g = \sum_i [> g (f i) ; f i <].
Proof.
under eq_bigr do rewrite outp_complV.
by rewrite -linear_sumr/= sumonb_out comp_lfun1r.
Qed.

End ONBTheory.

Lemma sumonb_out_bool (U : hermitianType) (phi : 'ONB(bool; U)) :
  [> phi true ; phi true <] + [> phi false; phi false <] = \1.
Proof. by rewrite -(sumonb_out phi) big_bool. Qed.

Section ONB2Theory.
Variable (U V : hermitianType) (F G : finType) (ou : 'ONB(F;U)) (ov : 'ONB(G;V)).

Lemma onb_lfun2 (E : 'Hom(U,V)) : 
  E = \sum_i \sum_j [< ov j ; E (ou i) >] *: [> ov j ; ou i <].
Proof.
rewrite [LHS](onb_lfun ou); apply eq_bigr=>i _.
by rewrite {1}(onb_vec ov (E (ou i))) linear_suml/=;
under eq_bigr do rewrite linearZl_LR.
Qed.

Lemma onb_lfun2id (E : 'End(U)) : 
  E = \sum_i \sum_j [< ou j ; E (ou i) >] *: [> ou j ; ou i <].
Proof.
rewrite [LHS](onb_lfun ou); apply eq_bigr=>i _.
by rewrite {1}(onb_vec ou (E (ou i))) linear_suml/=;
under eq_bigr do rewrite linearZl_LR.
Qed.

End ONB2Theory.

HB.lock
Definition lftrace (U : chsType) (f : 'End(U)) :=
  \sum_i [< eb i ; f (eb i)>].

Notation "\Tr f" := (@lftrace _ f).

Section LFTrace.
Variable (U : chsType).

Lemma lftrace_is_linear : scalar (@lftrace U).
Proof.
move=>a f g; rewrite lftrace.unlock.
under eq_bigr do rewrite lfunE/= lfunE/= dotpPr.
by rewrite big_split/= mulr_sumr.
Qed.
HB.instance Definition lftrace_linear := GRing.isLinear.Build C 'End(U) C
  *%R (@lftrace U) lftrace_is_linear.

(* independent of the bases *)
Lemma onb_trlf (F : finType) (onb : 'ONB(F;U)) (f : 'End(U)) :
    lftrace f = \sum_i [< onb i ; f (onb i) >].
Proof.
rewrite {1}[f](onb_lfun2id onb) linear_sum; apply eq_bigr=>i _ /=.
transitivity [< onb i; (\sum_k [> eb k ; eb k <]) 
  ((\sum_j [> onb j ; onb j <]) (f (onb i))) >];
  last by rewrite !sumonb_out lfunE/= lfunE.
rewrite !sum_lfunE dotp_sumr lftrace.unlock; apply eq_bigr => j _.
rewrite linear_sum sum_lfunE !dotp_sumr; apply eq_bigr => k _.
by rewrite lfunE/= !outpE !dotpZr -mulrA; f_equal; rewrite mulrC.
Qed.

Lemma lftrace1 : lftrace (\1 : 'End(U)) = (dim U)%:R.
Proof.
rewrite lftrace.unlock.
under eq_bigr do rewrite lfunE/= eb_dot eqxx.
by rewrite sumr_const -[LHS]mulr_natr card_ord mul1r.
Qed.

Lemma lftrace_adj (f: 'End(U)) : \Tr f^A = (\Tr f)^*.
Proof.
rewrite lftrace.unlock raddf_sum.
by under eq_bigr do rewrite -conj_dotp adj_dotEl.
Qed.

Lemma lftraceC (V W : chsType) (f: 'Hom(V,W)) (g: 'Hom(W,V)) :
  \Tr (f \o g) = \Tr (g \o f).
Proof.
rewrite lftrace.unlock -{1}[f]comp_lfun1r.
under eq_bigr do (rewrite -(sumonb_out eb) lfunE/= linear_sumr/= 
  sum_lfunE dotp_sumr; under eq_bigr do rewrite outp_compr outpE dotpZr mulrC).
rewrite exchange_big/=; apply eq_bigr=>i _.
under eq_bigr do rewrite -dotpZr -outpE -outp_compr.
by rewrite lfunE/= -dotp_sumr -sum_lfunE -linear_sumr/= sumonb_out comp_lfun1r.
Qed.

Lemma outp_trlf (u v : U) : \Tr [> u; v <] = [< v; u >].
Proof.
rewrite lftrace.unlock.
under eq_bigr do rewrite outpE dotpZr mulrC -dotpZr -outpE.
by rewrite -dotp_sumr -sum_lfunE sumonb_out lfunE.
Qed.

Lemma trlf_intror (V: chsType) (f1 f2: 'Hom(V,U)) :
  reflect (forall g, \Tr (f1 \o g) = \Tr (f2 \o g)) (f1 == f2).
Proof.
apply/(iffP eqP)=>[->//|P]; apply/(intro_onb eb)=>i.
apply/(intro_onbl eb)=>j.
move: (P [> eb i; eb j <]).
by rewrite !outp_compr !outp_trlf.
Qed.

Lemma trlf_introl (V: chsType)(f1 f2: 'Hom(V,U)) :
reflect (forall g, \Tr (g \o f1) = \Tr (g \o f2)) (f1 == f2).
Proof. 
apply/(iffP eqP)=>[->//|P]. apply/eqP/trlf_intror=>g.
by rewrite lftraceC P lftraceC.
Qed.

End LFTrace.

HB.lock Definition lfrank {U V : chsType} (A : 'Hom(U,V)) :=
  \rank (h2mx A).
Notation "\Rank A" := (lfrank A).

Local Open Scope ring_scope.


(* All coordinate operations below are the original canonical ones. *)
Lemma lftrace_ebE (E : chsType) (f : 'End(E)) :
  \Tr f = \tr (h2mx f).
Proof.
rewrite lftrace.unlock /mxtrace.
by apply eq_bigr=>i _; rewrite h2mx_dec.
Qed.

Lemma lftrace_onbE (E : chsType) (o : 'ONB(E)) (f : 'End(E)) :
  \Tr f = \tr (\matrix_(i,j) [< o i ; f (o j) >]).
Proof.
rewrite (onb_trlf o) /mxtrace.
by apply eq_bigr=>i _; rewrite mxE.
Qed.

Lemma lfrankE (E F : chsType) (f : 'Hom(E,F)) :
  \Rank f = \rank (h2mx f).
Proof. by rewrite lfrank.unlock. Qed.

Lemma h2mx_outp (E F : chsType) (u : F) (v : E) :
  h2mx [> u ; v <] = h2c u *m (h2c v)^*t.
Proof. by rewrite outp_canonicalE mx2hK. Qed.

Lemma mx2h_outp (E F : chsType) mu mv :
  @mx2h E F (mu *m mv^*t) = [> c2h mu ; c2h mv <].
Proof. by rewrite outp_canonicalE !c2hK. Qed.

Lemma hnorm_l2norm (E : chsType) (v : E) : `|v| = l2norm (h2c v).
Proof.
rewrite hnormE dotp_mulmx l2normE mxE; f_equal; apply eq_bigr=>i _.
by rewrite big_ord1 !mxE normCKC.
Qed.

Lemma hnorm_conj (E : chsType) (v : E) : `|v^*v| = `|v|.
Proof. by rewrite !hnormE conjv_dot. Qed.
Definition conjv_norm := @hnorm_conj.

Section RankAndTrace.
Implicit Type (U V : chsType).

Lemma ranklf_adj U V (f : 'Hom(U,V)) : \Rank (f^A) = \Rank f.
Proof. by rewrite !lfrankE h2mx_adj mxrank_adj. Qed.
Lemma ranklf_conj U V (f : 'Hom(U,V)) : \Rank (f^C) = \Rank f.
Proof. by rewrite !lfrankE h2mx_conj mxrank_conj. Qed.
Lemma ranklf_tr U V (f : 'Hom(U,V)) : \Rank (f^T) = \Rank f.
Proof. by rewrite !lfrankE h2mx_tr mxrank_tr. Qed.
Lemma ranklf0 U V : \Rank (0 : 'Hom(U,V)) = 0%N.
Proof. by rewrite lfrankE h2mx0 mxrank0. Qed.
Lemma ranklf1 U : \Rank (\1 : 'End(U)) = dim U.
Proof. by rewrite lfrankE h2mx1 mxrank1. Qed.
Lemma ranklf_eq0 U V (f : 'Hom(U,V)) : (\Rank f == 0) = (f == 0).
Proof. by rewrite lfrankE mxrank_eq0 -(@h2mx0 U V) (inj_eq h2mx_inj). Qed.

Lemma lftrace_tr U (f : 'End(U)) : \Tr (f^T) = \Tr f.
Proof. by rewrite !lftrace_ebE h2mx_tr mxtrace_tr. Qed.
Lemma lftrace_conj U (f : 'End(U)) : \Tr (f^C) = (\Tr f)^*.
Proof. by rewrite !lftrace_ebE h2mx_conj mxtrace_conj. Qed.

End RankAndTrace.

Module ScalarHermitian.
HB.instance Definition _ := HermitianSpace.copy C C^o.
HB.instance Definition _ := CanonicalHermitianSpace.copy C C^o.
End ScalarHermitian.

Module LfunHermitian.
HB.instance Definition _ (U V : chsType) := @lfun_hermitianMixin U V.
HB.instance Definition _ (U V : chsType) := Num.NormedZmodule.copy
  'Hom(U,V) (('Hom(U,V) : hermitianType) : normedZmodType C).
HB.instance Definition _ (U V : chsType) := @lfun_chsMixin U V.
End LfunHermitian.

Definition default_eb (U : chsType) : U :=
  eb (cast_ord dim_proper_cast ord0).

HB.instance Definition _ (U : chsType) :=
  NormalState.copy (@default_eb U) (@eb U (cast_ord dim_proper_cast ord0)).

Lemma default_eb_norm U : `| default_eb U | = 1.
Proof. by rewrite ns_norm. Qed.

Module Import HermitianTopology.
Import Pointed.Exports Filtered.Exports Topological.Exports Uniform.Exports
  PseudoMetric.Exports.
Import Complete.Exports CompletePseudoMetric.Exports CTopology.
Import NormedVector.Exports VNorm.Exports ComplexField.

Section HermitianTopology.
Variable (V : hermitianType).

#[non_forgetful_inheritance]
HB.instance Definition _ := isPointed.Build V 0.
#[non_forgetful_inheritance]
HB.instance Definition _ := hasNbhs.Build V (nbhs_ball_ (ball_ (fun x => `|x|))).
#[non_forgetful_inheritance]
HB.instance Definition _ := Nbhs_isPseudoMetric.Build C V
  nbhs_ball_normE ball_norm_center ball_norm_symmetric ball_norm_triangle erefl.
#[non_forgetful_inheritance]
HB.instance Definition _ := NormedZmod_PseudoMetric_eq.Build C V erefl.
#[non_forgetful_inheritance]
HB.instance Definition _ := isPseudoMetricNormedZmodule.Build C V.
#[non_forgetful_inheritance]
HB.instance Definition _ :=
  PseudoMetricNormedZmod_Lmodule_isNormedModule.Build C V (@hnormZ V).
#[non_forgetful_inheritance]
HB.instance Definition _ := Complete.copy V (V : normedVectType C).

End HermitianTopology.

Section CHSTopology.
Variable (V : chsType).
#[non_forgetful_inheritance]
HB.instance Definition _ := CompleteNormedModule.copy V (V : hermitianType).
End CHSTopology.
End HermitianTopology.

Section HermitianTopologyTheory.
Local Open Scope classical_set_scope.

Lemma hermitian_hausdorff (V : hermitianType) : hausdorff_space V.
Proof. exact: Vhausdorff. Qed.
Lemma chs_hausdorff (V : chsType) : hausdorff_space V.
Proof. exact: Vhausdorff. Qed.

Variable (V : chsType).

Lemma h2c_continuous : continuous (@h2c V).
Proof. apply: (bijective_to_mx_continuous _ (@h2c_bij V)); exact: linearP. Qed.
Lemma c2h_continuous : continuous (@c2h V).
Proof. apply: (bijective_of_mx_continuous _ (@c2h_bij V)); exact: linearP. Qed.
Lemma h2c_cvgnE (u : nat -> V) (a : V) :
  u @ \oo --> a = ((h2c \o u)%FUN @ \oo --> h2c a).
Proof. apply: (bijective_to_mx_cvgnE _ (@h2c_bij V)); exact: linearP. Qed.
Lemma c2h_cvgnE (u : nat -> 'cV_(dim V)) (a : 'cV_(dim V)) :
  u @ \oo --> a = (((@c2h V) \o u)%FUN @ \oo --> @c2h V a).
Proof. apply: (bijective_of_mx_cvgnE _ (@c2h_bij V)); exact: linearP. Qed.
Lemma h2c_is_cvgnE (u : nat -> V) :
  cvgn u = cvgn (h2c \o u)%FUN.
Proof. apply: (bijective_to_mx_is_cvgnE _ (@h2c_bij V)); exact: linearP. Qed.
Lemma c2h_is_cvgnE (u : nat -> 'cV_(dim V)) :
  cvgn u = cvgn ((@c2h V) \o u)%FUN.
Proof. apply: (bijective_of_mx_is_cvgnE _ (@c2h_bij V)); exact: linearP. Qed.
Lemma h2c_limnE (u : nat -> V) :
  cvgn u -> limn (h2c \o u)%FUN = h2c (limn u).
Proof. apply: (bijective_to_mx_limnE _ (@h2c_bij V)); exact: linearP. Qed.
Lemma c2h_limnE (u : nat -> 'cV_(dim V)) :
  cvgn u -> limn ((@c2h V) \o u)%FUN = @c2h V (limn u).
Proof. apply: (bijective_of_mx_limnE _ (@c2h_bij V)); exact: linearP. Qed.
End HermitianTopologyTheory.

Local Open Scope lfun_scope.

HB.lock
Definition hpnorm (p : R) (U : chsType) (A : U) := lpnorm p (h2c A).

Notation "\h_ ( p ) | M |" := (hpnorm p M) : ring_scope.
Notation "\h_ p | M |" := (hpnorm p M) : ring_scope.
Notation h0norm := (hpnorm 0) (only parsing).
Notation "\hoo| M |" := (h0norm M) : ring_scope.
Notation h1norm := (hpnorm 1) (only parsing).
Notation "\h1| M |" := (h1norm M) : ring_scope.
Notation h2norm := (hpnorm 2) (only parsing).
Notation "\h2| M |" := (h2norm M) : ring_scope.

Section HpNorm.
Variable (U : chsType).
Implicit Type (p : R) (u v : U).

Lemma hpnormE : @hpnorm = (fun p U => ((@lpnorm R p _ _) \o h2c)%FUN).
Proof.
do 2 apply/functional_extensionality_dep=>?.
by apply/funext=>v; rewrite hpnorm.unlock.
Qed.

Lemma hpnorm_pSE (p : nat) u :
  hpnorm p.+1%:R u = p.+1.-root (\sum_i `|h2c u i 0| ^+ p.+1).
Proof. by rewrite hpnormE/= lpnorm_pSE pair_bigV/= exchange_big big_ord1. Qed.

Lemma hpnorm_plt1E p :
  p < 1 -> @hpnorm p U = @hpnorm 0 U.
Proof. by move=>Pp; rewrite !hpnormE lpnorm_plt1E. Qed.

Lemma h2norm_norm : @h2norm U = normr.
Proof.
apply/funext=>v; rewrite /normr/= /hnorm dotp_mulmx mxE.
rewrite hpnormE/= l2normE exchange_big big_ord1/=.
by under [in RHS]eq_bigr do rewrite !mxE -normCKC.
Qed.

Lemma hpnorm_plt1 p : p < 1 -> @hpnorm p U = @h0norm U.
Proof. by move=>Pp; rewrite !hpnormE !lpnorm_plt1. Qed.

Lemma h0normE v :
  h0norm v = \big[maxr/0]_i `|h2c v i 0|.
Proof.
under eq_bigr do rewrite -normrcE.
rewrite bigmax_r2c hpnormE/= lpnorm.unlock lpnormrc.unlock ltr01; f_equal.
apply/le_anti/andP; split.
  apply/bigmax_leP; split=>[|[a b] _]; first by apply/bigmax_geP; left.
    by apply/bigmax_geP; right; exists a=>//=; rewrite ord1.
apply/bigmax_leP; split=>[|b _]; first by apply/bigmax_geP; left.
    by apply/bigmax_geP; right; exists (b,0).
Qed.

Lemma h0norm_elem v i : `| h2c v i 0 | <= h0norm v.
Proof. by rewrite hpnormE/= l0norm_elem. Qed.

(* inherited properties *)
Section basic_properties.
Variable (p : R).
Local Notation "`[ x ]" := (hpnorm p x).

Lemma hpnorm0_eq0 u : `[ u ] = 0 -> u = 0.
Proof. by rewrite hpnormE/==>/lpnorm0_eq0/(f_equal c2h); rewrite h2cK linear0. Qed.

Lemma hpnormZ a u : `[ a *: u ] = `|a| * `[ u ].
Proof. by rewrite hpnormE/= linearZ/= lpnormZ. Qed.

Lemma hpnorm_triangle u v : `[ u + v ] <= `[ u ] + `[ v ].
Proof. by rewrite hpnormE/= linearD/= lpnorm_triangle. Qed.
Definition ler_hpnormD := hpnorm_triangle.

HB.instance Definition _ := isVNorm.Build C U (@hpnorm p U)
  hpnorm_triangle hpnorm0_eq0 hpnormZ.

Lemma hpnorm0 : `[ 0 : U ] = 0.
Proof. exact: normv0. Qed.

Lemma hpnorm0P u : reflect (`[ u ] = 0) (u == 0).
Proof. exact: normv0P. Qed.

Definition hpnorm_eq0 u := sameP (`[ u ] =P 0) (hpnorm0P u).

Lemma hpnormMn n u : `[ u *+ n] = `[ u ] *+ n.
Proof. exact: normvMn. Qed.

Lemma hpnormN u : `[ - u ] = `[ u ].
Proof. exact: normvN. Qed.

Lemma hpnorm_ge0 u : `[ u ] >= 0.
Proof. exact: normv_ge0. Qed.

Lemma hpnorm_nneg u : `[ u ] \is Num.nneg.
Proof. exact: normv_nneg. Qed.

Lemma hpnorm_real u : `[ u ] \is Num.real.
Proof. exact: normv_real. Qed.

Lemma hpnorm_gt0 u : `[ u ] > 0 = (u != 0).
Proof. exact: normv_gt0. Qed.

Lemma ler_hpnormB u v : `[u - v] <= `[u] + `[v].
Proof. exact: lev_normB. Qed.

Lemma ler_hpdistD u v w : `[v-w] <= `[v-u] + `[u-w].
Proof. exact: lev_distD. Qed.

Lemma hpdistC u v : `[ u - v ] = `[ v - u ].
Proof. exact: distvC. Qed.

Lemma lerB_hpnormD u v : `[u] - `[v] <= `[u + v].
Proof. exact: levB_normD. Qed.

Lemma lerB_hpdist u v : `[u] - `[v] <= `[u - v].
Proof. exact: levB_dist. Qed.

Lemma ler_dist_hpdist u v : `| `[u] - `[v] | <= `[u - v].
Proof. exact: lev_dist_dist. Qed.

Lemma ler_hpnorm_sum I (r : seq I) (P: pred I) (f : I -> U) :
  `[ \sum_(i <- r | P i) f i ] <= \sum_(i <- r | P i) `[ f i ].
Proof. exact: normv_sum. Qed.

Lemma hpnorm_id u : `| `[u] | = `[u].
Proof. exact: normv_id. Qed.

Lemma hpnorm_le0 u : `[u] <= 0 = (u == 0).
Proof. exact: normv_le0. Qed.

Lemma hpnorm_lt0 u : `[u] < 0 = false.
Proof. exact: normv_lt0. Qed.

Lemma hpnorm_gep0 u : hpnorm 0 u <= hpnorm p u.
Proof. by rewrite !hpnormE/= lpnorm_gep0. Qed.

Lemma hpnorm_lep0 u :
  0 <= p -> hpnorm p u / ((dim U)%:R `^ p^-1)%:C <= hpnorm 0 u.
Proof.
by rewrite !hpnormE/==>Pp; apply/(le_trans _ (lpnorm_lep0 _ Pp)); rewrite muln1.
Qed.

Lemma hpnorm_p0ge u :
  0 <= p -> hpnorm p u <= ((dim U)%:R `^ p^-1)%:C * hpnorm 0 u.
Proof.
by rewrite !hpnormE/==>Pp; apply/(le_trans (lpnorm_p0ge _ Pp)); rewrite muln1.
Qed.

End basic_properties.

Lemma continuous_hpnorm p u : 
  1 < p -> {for p, continuous (fun p0 : R => hpnorm p0 u)}.
Proof. by rewrite hpnormE/=; apply: continuous_lpnorm. Qed.

Lemma hpnorm_continuous p : continuous (@hpnorm p U).
Proof.
rewrite hpnormE/=; apply: continuous_comp_simp.
apply h2c_continuous. apply lpnorm_continuous.
Qed.

Lemma hpnorm_nincr (p1 p2 : R) u :
  1 <= p1 <= p2 -> hpnorm p1 u >= hpnorm p2 u.
Proof. by rewrite !hpnormE/=; exact: lpnorm_nincr. Qed.

Lemma hpnorm_is_cvg u :
  cvgn (fun k : nat => hpnorm k.+1%:R u).
Proof. by rewrite hpnormE/=; exact: lpnorm_is_cvg. Qed.

Lemma hpnorm_cvg u :
  ((fun k => hpnorm k.+1%:R u) @ \oo --> hpnorm 0 u)%classic.
Proof. by rewrite hpnormE/=; exact: lpnorm_cvg. Qed.

Lemma hpnorm_cvg1R u :
  ((fun p => hpnorm p u) @ 1^'+ --> hpnorm 1 u)%classic.
Proof. by rewrite hpnormE/=; exact: lpnorm_cvg1R. Qed.

Lemma hpnorm_cvg1 u :
  ((fun p : nat => hpnorm (1+p%:R^-1) u) @ \oo --> hpnorm 1 u)%classic.
Proof. by rewrite hpnormE/=; exact: lpnorm_cvg1. Qed.

Lemma hpnorm_is_cvg1 u :
  cvgn (fun p : nat => hpnorm (1+p%:R^-1) u).
Proof. by rewrite hpnormE/=; exact: lpnorm_is_cvg1. Qed.

Lemma hpnorm_ndecr (p1 p2 : R) u :
  1 <= p1 <= p2 -> 
  hpnorm p1 u / ((dim U)%:R `^ p1^-1)%:C <= hpnorm p2 u / ((dim U)%:R `^ p2^-1)%:C.
Proof. by move=>/(lpnorm_ndecr (h2c u)); rewrite muln1 hpnormE. Qed.

Lemma hpnorm_conj p u : hpnorm p (u^*v) = hpnorm p u.
Proof. by rewrite conjv.unlock hpnormE/= c2hK lpnorm_conjmx. Qed.

Lemma hpnorm_eb p i : hpnorm p (eb i : U) = 1.
Proof. by rewrite hpnormE/= h2c_eb lpnorm_delta. Qed.

Lemma hpnorm_hoelder p (q : ecindexType p) u v :
  `| [< u ; v >] | <= hpnorm p u * hpnorm q v.
Proof.
rewrite hpnormE/= -lpnorm_adjmx dotp_mulmx -l1norm11.
by apply/lpnorm_hoelder.
Qed.

Lemma hpnorm_cauchy u v :
  `| [< u ; v >] | <= h2norm u * h2norm v.
Proof. by exact: hpnorm_hoelder. Qed.

Section H0H1H2Norm.

Definition h0norm_ge0 := (hpnorm_ge0 (0 : R)).
Definition h0norm_nneg := (hpnorm_nneg (0 : R)).
Definition h0norm_conj := (hpnorm_conj (0 : R)).
Definition h0norm_triangle := (hpnorm_triangle (0 : R)).
Definition ler_h0normD := h0norm_triangle.
Definition h0norm_eb := (hpnorm_eb (0 : R)).
Definition h1norm_ge0 := (hpnorm_ge0 (1 : R)).
Definition h1norm_nneg := (hpnorm_nneg (1 : R)).
Definition h1norm_conj := (hpnorm_conj (1 : R)).
Definition h1norm_triangle := (hpnorm_triangle (1 : R)).
Definition ler_h1normD := h1norm_triangle.
Definition h1norm_eb := (hpnorm_eb (1 : R)).
Definition h2norm_ge0 := (hpnorm_ge0 (2 : R)).
Definition h2norm_nneg := (hpnorm_nneg (2 : R)).
Definition h2norm_conj := (hpnorm_conj (2 : R)).
Definition h2norm_triangle := (hpnorm_triangle (2 : R)).
Definition ler_h2normD := h2norm_triangle.
Definition h2norm_eb := (hpnorm_eb (2 : R)).

Lemma dot_h2norm u : [< u ; u >] = h2norm u ^+2.
Proof. by rewrite h2norm_norm dotp_norm. Qed.

Lemma h2norm_dot u : h2norm u = sqrtC [< u ; u >].
Proof. by rewrite h2norm_norm hnormE. Qed.

Lemma h2normE (F : finType) (f : 'ONB(F;U)) u : 
  h2norm u = sqrtC (\sum_i `| [< u ; f i >] | ^+ 2).
Proof. by rewrite h2norm_norm; exact: hnorm_onbE. Qed.

Lemma h2norm_le_h1 u : h2norm u <= h1norm u.
Proof. by rewrite hpnormE l2norm_le_l1. Qed.

Lemma h1norm_le_h2 u : h1norm u <= sqrtC (dim U)%:R * h2norm u.
Proof.
rewrite hpnormE/=.
by move: (l1norm_le_l2 (h2c u)); rewrite muln1.
Qed. 

End H0H1H2Norm.
End HpNorm.

#[global] Hint Extern 0 (is_true (0 <= hpnorm _ _)) => 
  apply: hpnorm_ge0 : core.
#[global] Hint Extern 0 (is_true (hpnorm _ _ \is Num.nneg)) => 
  apply: hpnorm_nneg : core.

Section HNorm.
Variable (U : chsType).
Implicit Type (u v : U).

Definition hnorm_h2norm := esym (@h2norm_norm U).

Lemma hnorm_ge_h0 u : hpnorm 0 u <= `| u |.
Proof. by rewrite hnorm_h2norm hpnorm_gep0. Qed.

Lemma hnorm_le_h0 u : `| u | / sqrtC (dim U)%:R <= hpnorm 0 u.
Proof. by rewrite hnorm_h2norm -natrC -powR12_sqrtCV// hpnorm_lep0. Qed.

Lemma hnorm_le_h0V u : `| u | <= sqrtC (dim U)%:R * hpnorm 0 u.
Proof. by rewrite hnorm_h2norm -natrC -powR12_sqrtCV// hpnorm_p0ge. Qed. 

Lemma hnorm_gep p u : 2 <= p -> `|u| >= hpnorm p u.
Proof. by move=>Pp; rewrite hnorm_h2norm hpnorm_nincr// Pp andbT ler1Sn. Qed.

Lemma hnorm_lep p u : 1 <= p <= 2 -> `|u| <= hpnorm p u.
Proof. move=>Pp; rewrite hnorm_h2norm hpnorm_nincr// Pp andbT ler1Sn. Qed.

Lemma hnorm_eb i : `| eb i : U | = 1.
Proof. by rewrite hnorm_h2norm hpnorm_eb. Qed.
Definition eb_norm := hnorm_eb.

Lemma hnorm_le_h1 u : `| u | <= h1norm u.
Proof. by rewrite hnorm_h2norm h2norm_le_h1. Qed.

Lemma hnorm_ge_h1 u : h1norm u <= sqrtC (dim U)%:R *  `| u |.
Proof. by rewrite hnorm_h2norm h1norm_le_h2. Qed.

End HNorm.

(* Change of orthonormal basis using the fixed canonical coordinates. *)

Definition change_onb {U : hermitianType} (ou ov : 'ONB(U)) : 'M[C]_(dim U) :=
  \matrix_(i,j) [< ou i ; ov j >].

Lemma change_onb_refl (U : hermitianType) (o : 'ONB(U)) : change_onb o o = 1%:M.
Proof. by apply/matrixP=>i j; rewrite /change_onb !mxE onb_dot. Qed.

Lemma change_onb_adj (U : hermitianType) (ou ov : 'ONB(U)) :
  (change_onb ou ov)^*t = change_onb ov ou.
Proof. by apply/matrixP=>i j; rewrite /change_onb !mxE conj_dotp. Qed.

Lemma change_onb_mul (U : hermitianType) (ou ov ow : 'ONB(U)) :
  change_onb ou ov *m change_onb ov ow = change_onb ou ow.
Proof.
apply/matrixP=>i j; rewrite /change_onb !mxE.
rewrite [in RHS](onb_vec ov (ow j)) dotp_sumr.
by apply eq_bigr=>k _; rewrite !mxE dotpZr mulrC.
Qed.

Lemma change_onb_unitary (U : hermitianType) (ou ov : 'ONB(U)) :
  change_onb ou ov \is unitarymx.
Proof.
apply/unitarymxP.
by rewrite -adjmxE change_onb_adj change_onb_mul change_onb_refl.
Qed.

Lemma change_onb_adj_unitary (U : hermitianType) (ou ov : 'ONB(U)) :
  (change_onb ou ov)^*t \is unitarymx.
Proof. by rewrite change_onb_adj; apply: change_onb_unitary. Qed.

Lemma change_onb_canonicalE (U : chsType) (o : 'ONB(U)) i j :
  change_onb eb o i j = h2c (o j) i 0.
Proof.
rewrite /change_onb mxE dotp_mulmx h2c_eb adjmx_delta.
by rewrite delta_mx_mulEr eqxx mul1r.
Qed.

Lemma change_onb_canonical (U : chsType) (ou ov : 'ONB(U)) :
  change_onb ou ov = (change_onb eb ou)^*t *m change_onb eb ov.
Proof. by rewrite change_onb_adj change_onb_mul. Qed.

Lemma onb_vector_coeff (U : chsType) (o : 'ONB(U)) (v : U) :
  (\matrix_(i,j) [< o i ; v >] : 'cV[C]_(dim U)) =
    (change_onb eb o)^*t *m h2c v.
Proof.
apply/matrixP=>i j; rewrite [j]ord1 !mxE dotp_mulmx mxE.
apply eq_bigr=>k _.
rewrite [in LHS]mxE [in LHS]mxE -change_onb_canonicalE.
by rewrite [in RHS]mxE [in RHS]mxE.
Qed.

Lemma onb_vector_reconstruct (U : chsType) (o : 'ONB(U))
    (v : 'cV[C]_(dim U)) :
  c2h (change_onb eb o *m v) = \sum_i v i 0 *: o i.
Proof.
apply/h2c_inj; rewrite c2hK linear_sum/=.
apply/matrixP=>i j; rewrite [j]ord1 !mxE summxE.
by apply eq_bigr=>k _; rewrite change_onb_canonicalE linearZ/= mxE mulrC.
Qed.

Lemma onb_vector_change (U : chsType) (ou ov : 'ONB(U)) (v : U) :
  (change_onb eb ov)^*t *m h2c v =
    change_onb ov ou *m ((change_onb eb ou)^*t *m h2c v).
Proof. by rewrite mulmxA !change_onb_adj change_onb_mul. Qed.

Lemma onb_vector_coeff_basis (U : chsType) (o : 'ONB(U)) i :
  (change_onb eb o)^*t *m h2c (o i) = delta_mx i 0.
Proof.
rewrite -onb_vector_coeff; apply/matrixP=>j k.
by rewrite !mxE onb_dot eq_sym [k]ord1 eqxx andbT.
Qed.

Local Open Scope lfun_scope.

Lemma onb_operator_adj (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (f : 'Hom(U,V)) :
  (change_onb eb ou)^*t *m h2mx (f^A) *m change_onb eb ov =
    ((change_onb eb ov)^*t *m h2mx f *m change_onb eb ou)^*t.
Proof. by rewrite h2mx_adj !adjmxM adjmxK !mulmxA. Qed.

Lemma onb_operator_outp (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
    (u : V) (v : U) :
  (change_onb eb ov)^*t *m h2mx [>u;v<] *m change_onb eb ou =
    ((change_onb eb ov)^*t *m h2c u) *m
    ((change_onb eb ou)^*t *m h2c v)^*t.
Proof. by rewrite h2mx_outp adjmxM adjmxK !mulmxA. Qed.

Lemma onb_operator_change (U V : chsType)
    (ou ou' : 'ONB(U)) (ov ov' : 'ONB(V)) (f : 'Hom(U,V)) :
  (change_onb eb ov')^*t *m h2mx f *m change_onb eb ou' =
    change_onb ov' ov *m
      ((change_onb eb ov)^*t *m h2mx f *m change_onb eb ou) *m
      change_onb ou ou'.
Proof.
rewrite !change_onb_adj !mulmxA change_onb_mul.
by rewrite -2!mulmxA change_onb_mul mulmxA.
Qed.

Lemma onb_operator_comp (U V W : chsType)
    (ou : 'ONB(U)) (ov : 'ONB(V)) (ow : 'ONB(W))
    (f : 'Hom(W,V)) (g : 'Hom(U,W)) :
  (change_onb eb ov)^*t *m h2mx (f \o g) *m change_onb eb ou =
    ((change_onb eb ov)^*t *m h2mx f *m change_onb eb ow) *m
    ((change_onb eb ow)^*t *m h2mx g *m change_onb eb ou).
Proof.
rewrite h2mx_comp !change_onb_adj -!mulmxA.
by rewrite [change_onb eb ow *m _]mulmxA change_onb_mul change_onb_refl mul1mx.
Qed.

Lemma onb_operator_apply (U V : chsType)
    (ou : 'ONB(U)) (ov : 'ONB(V)) (f : 'Hom(U,V)) (u : U) :
  (change_onb eb ov)^*t *m h2c (f u) =
    ((change_onb eb ov)^*t *m h2mx f *m change_onb eb ou) *m
    ((change_onb eb ou)^*t *m h2c u).
Proof.
rewrite applyfh c2hK !change_onb_adj -!mulmxA.
by rewrite [change_onb eb ou *m _]mulmxA change_onb_mul change_onb_refl mul1mx.
Qed.

Lemma onb_operator_identity (U : chsType) (o : 'ONB(U)) :
  (change_onb eb o)^*t *m h2mx (\1 : 'End(U)) *m change_onb eb o = 1%:M.
Proof. by rewrite h2mx1 mulmx1 change_onb_adj change_onb_mul change_onb_refl. Qed.

Lemma onb_operator_reconstruct_adj (U V : chsType)
    (ou : 'ONB(U)) (ov : 'ONB(V)) (m : 'M[C]_(dim V, dim U)) :
  mx2h (change_onb eb ou *m m^*t *m (change_onb eb ov)^*t) =
    (mx2h (change_onb eb ov *m m *m (change_onb eb ou)^*t))^A.
Proof. by rewrite -mx2h_adj !adjmxM adjmxK !mulmxA. Qed.

Lemma onb_operator_coeff (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
  (f : 'Hom(U,V)) :
  (\matrix_(i,j) [< ov i ; f (ou j) >] : 'M[C]_(dim V,dim U)) =
    (change_onb eb ov)^*t *m h2mx f *m change_onb eb ou.
Proof.
apply/matrixP=>i j; rewrite mxE dotp_mulmx applyfh c2hK -mulmxA !mxE.
apply eq_bigr=>k _.
rewrite !adjmxE !mxE -(change_onb_canonicalE ov k i).
congr (_ * _); first by rewrite /change_onb mxE.
apply eq_bigr=>l _; by rewrite change_onb_canonicalE.
Qed.

Lemma onb_operator_reconstruct (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
  (M : 'M[C]_(dim V,dim U)) :
  @mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t) =
    \sum_i \sum_j M i j *: [> ov i ; ou j <].
Proof.
have Hu := change_onb_unitary eb ou.
have Hv := change_onb_unitary eb ov.
have HC : (\matrix_(i,j) [< ov i ;
    (@mx2h U V (change_onb eb ov *m M *m (change_onb eb ou)^*t)) (ou j) >]) = M.
  by rewrite onb_operator_coeff mx2hK !mulmxA unitarymxKV//
    mul1mx -mulmxA unitarymxKV// mulmx1.
rewrite [LHS](onb_lfun2 ou ov) exchange_big.
apply eq_bigr=>i _; apply eq_bigr=>j _; congr (_ *: _).
by move: HC=>/matrixP/(_ i j); rewrite mxE.
Qed.

Lemma change_onb_mx2h (U : chsType) (ou ov : 'ONB(U)) :
  @mx2h U U (change_onb eb ov *m (change_onb eb ou)^*t) =
    \sum_i [> ov i ; ou i <].
Proof.
move: (onb_operator_reconstruct ou ov (1%:M : 'M[C]_(dim U))).
rewrite mulmx1=>->; apply eq_bigr=>i _.
rewrite (bigD1 i)//= mxE eqxx scale1r.
rewrite [X in _ + X]big1 ?addr0// =>j /negPf nji.
by rewrite mxE eq_sym nji scale0r.
Qed.

Section ONBOperatorInvariants.
Import LfunHermitian.
Local Open Scope lfun_scope.

Lemma lfrank_onbE (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
  (f : 'Hom(U,V)) :
  \Rank f = \rank (\matrix_(i,j) [< ov i ; f (ou j) >] : 'M[C]_(dim V,dim U)).
Proof.
rewrite lfrankE onb_operator_coeff.
by rewrite mxrank_mulmxU ?change_onb_unitary// mxrank_mulUCmx ?change_onb_unitary.
Qed.

Lemma lfun_hnorm_onbE (U V : chsType) (ou : 'ONB(U)) (ov : 'ONB(V))
  (f : 'Hom(U,V)) :
  `|f| = l2norm (\matrix_(i,j) [< ov i ; f (ou j) >] : 'M[C]_(dim V,dim U)).
Proof.
rewrite lfun_hnormE l2normCE onb_operator_coeff.
by rewrite l2normUr ?change_onb_unitary// l2normUl ?change_onb_adj_unitary.
Qed.

End ONBOperatorInvariants.
