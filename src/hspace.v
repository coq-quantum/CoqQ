From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear spectral.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.analysis Require Import topology normedtype.
Require Import mcextra mcaextra notation hermitian mxpred extnum ctopology svd
  mxnorm lfpred superop quantum orthomodular.

(**md**************************************************************************)
(* # Subspaces of a Hermitian space                                           *)
(*                                                                            *)
(* Subspaces of a chsType, represented by orthogonal projectors, with spans,  *)
(* kernels, supports and an orthomodular lattice structure.                   *)
(*                                                                            *)
(* ## Subspaces and lattice operations                                        *)
(*                                                                            *)
(*                {hspace H} == subspaces of H : chsType; coercion to their   *)
(*                              projector in 'End(H) and to the predicate v   *)
(*                              \in U.                                        *)
(*          hspace_of_proj P == the subspace associated with the orthogonal   *)
(*                              projector P.                                  *)
(*            dimh U, \Dim U == dimension of U, the rank of its projector.    *)
(*              hs2vs, vs2hs == conversions to and from MathComp vector       *)
(*                              subspaces.                                    *)
(*              hspace0, `0` == the zero subspace.                            *)
(*              hspace1, `1` == the whole space.                              *)
(*                      ~` U == the orthogonal complement of U.               *)
(*                   U `|` V == join: the subspace spanned by U and V.        *)
(*                   U `&` V == meet: intersection of U and V.                *)
(*                   U `\` V == orthogonal difference U `&` (~` (U `&` V)).   *)
(*         U `<=` V, U `<` V == inclusion and strict inclusion.               *)
(*                \cup, \cap == finite joins and meets in hspace_scope.       *)
(* HspaceOrthoModularLattice == orthomodular lattice instances for {hspace    *)
(*                              H}.                                           *)
(*                                                                            *)
(* ## Spans and linear maps                                                   *)
(*                                                                            *)
(*            hline v, <[v]> == the subspace spanned by v.                    *)
(*            spanh v, <<v>> == the span of a finite family v : F -> H.       *)
(*                  pinvlf A == the matrix-derived inverse operation used for *)
(*                              support projectors.                           *)
(*      supplf A, cosupplf A == domain-support and image projectors.          *)
(*        supph A, cosupph A == the corresponding domain-support and image    *)
(*                              subspaces.                                    *)
(*                    kerh A == kernel of A, the vectors killed by A; equal   *)
(*                              to ~` supph A.                                *)
(*                  cokerh A == the orthogonal cokernel ~` cosupph A,         *)
(*                              consisting of vectors killed by A^A.          *)
(*                 formh f U == the image of U under the isometry f.          *)
(*                                                                            *)
(* ## Arbitrary families                                                      *)
(*                                                                            *)
(*                 Pclosed X == closure of the classical set X under complex  *)
(*                              linear combinations.                          *)
(*          extract_hspace X == the subspace represented by a Pclosed         *)
(*                              classical set X.                              *)
(*            bigcaph, \caps == intersections indexed by an arbitrary         *)
(*                              classical set.                                *)
(*            bigcuph, \cups == joins indexed by an arbitrary classical set.  *)
(*               ohspace F s == orthogonality of the finite family enumerated *)
(*                              by s.                                         *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(* heigenE, spectral_allPmx, spectralPA                                       *)
(*                           == finite spectral theorem: heigenE decomposes a *)
(*                              subspace projector; spectral_allPmx and       *)
(*                              spectralPA assume normality and use full or   *)
(*                              nonzero eigenvector sums.                     *)
(*                hsOU, hsOI == De Morgan laws for orthogonal complements of  *)
(*                              subspace joins and meets.                     *)
(*          hs_modl, hs_modr == modular laws for subspaces, under the stated  *)
(*                              inclusion hypothesis.                         *)
(*            hs2vsK, vs2hsK == projector subspaces and MathComp vector       *)
(*                              subspaces are mutually inverse                *)
(*                              representations.                              *)
(*                    dimhUI == Grassmann dimension formula: dim(join) +      *)
(*                              dim(meet) = dim U + dim V.                    *)
(*                    cuphID == U is the join of U `&` V and its orthogonal   *)
(*                              difference U `\` V.                           *)
(*           extract_correct == a Pclosed classical set and its extracted     *)
(*                              subspace have exactly the same members.       *)
(*                                                                            *)
(* The lattice is orthomodular; its orthogonal complement and difference are  *)
(* defined by the inner product.                                              *)
(*                                                                            *)
(* Grassmann formula: Casanellas, Vector Spaces, p. 34; the same dimension    *)
(* identity holds here for complex subspaces.                                 *)
(******************************************************************************)

Import Order.TTheory GRing.Theory Num.Theory ComplexField Num.Def.
Import complex VectorInternalTheory HermitianTopology.

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

(* -------------------------------------------------------------------- *)
Local Open Scope set_scope.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.

Local Notation C := hermitian.C.
Local Notation R := hermitian.R.

Declare Scope hspace_scope.
Local Open Scope ring_scope.

Reserved Notation "{ 'hspace' V }" (at level 0, format "{ 'hspace'  V }").

(* use notations of `<=` *)
Reserved Notation "A `&` B" (at level 48, left associativity).
Reserved Notation "A `|` B" (at level 52, left associativity).
Reserved Notation "A `\` B" (at level 50, left associativity).
Reserved Notation "A `=>` B" (at level 70, no associativity).
Reserved Notation "A `&&` B" (at level 70, no associativity).
Reserved Notation "A `<=` B" (at level 70, no associativity).
Reserved Notation "A `<` B" (at level 70, no associativity).
Reserved Notation "x '_|_' y" (at level 69, no associativity).
Reserved Notation "x '_C_' y" (at level 69, no associativity).
Reserved Notation "`0`".
Reserved Notation "`1`".
Reserved Notation "~` x" (at level 35, right associativity).

(* since we already use bigcup and bigcap for finset, we here use cup and cap for hspace *)
Reserved Notation "\cup_ i F"
  (at level 41, F at level 41, i at level 0,
           format "'[' \cup_ i '/  '  F ']'").
Reserved Notation "\cup_ ( i <- r | P ) F"
  (at level 41, F at level 41, i, r at level 50,
           format "'[' \cup_ ( i  <-  r  |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( i <- r ) F"
  (at level 41, F at level 41, i, r at level 50,
           format "'[' \cup_ ( i  <-  r ) '/  '  F ']'").
Reserved Notation "\cup_ ( m <= i < n | P ) F"
  (at level 41, F at level 41, m, i, n at level 50,
           format "'[' \cup_ ( m  <=  i  <  n  |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( m <= i < n ) F"
  (at level 41, F at level 41, i, m, n at level 50,
           format "'[' \cup_ ( m  <=  i  <  n ) '/  '  F ']'").
Reserved Notation "\cup_ ( i | P ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cup_ ( i  |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( i : t | P ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cup_ ( i   :  t   |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( i : t ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cup_ ( i   :  t ) '/  '  F ']'").
Reserved Notation "\cup_ ( i < n | P ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \cup_ ( i  <  n  |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( i < n ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \cup_ ( i  <  n ) '/  '  F ']'").
Reserved Notation "\cup_ ( i 'in' A | P ) F"
  (at level 41, F at level 41, i, A at level 50,
           format "'[' \cup_ ( i  'in'  A  |  P ) '/  '  F ']'").
Reserved Notation "\cup_ ( i 'in' A ) F"
  (at level 41, F at level 41, i, A at level 50,
           format "'[' \cup_ ( i  'in'  A ) '/  '  F ']'").

Reserved Notation "\cap_ i F"
  (at level 41, F at level 41, i at level 0,
           format "'[' \cap_ i '/  '  F ']'").
Reserved Notation "\cap_ ( i <- r | P ) F"
  (at level 41, F at level 41, i, r at level 50,
           format "'[' \cap_ ( i  <-  r  |  P )  F ']'").
Reserved Notation "\cap_ ( i <- r ) F"
  (at level 41, F at level 41, i, r at level 50,
           format "'[' \cap_ ( i  <-  r ) '/  '  F ']'").
Reserved Notation "\cap_ ( m <= i < n | P ) F"
  (at level 41, F at level 41, m, i, n at level 50,
           format "'[' \cap_ ( m  <=  i  <  n  |  P ) '/  '  F ']'").
Reserved Notation "\cap_ ( m <= i < n ) F"
  (at level 41, F at level 41, i, m, n at level 50,
           format "'[' \cap_ ( m  <=  i  <  n ) '/  '  F ']'").
Reserved Notation "\cap_ ( i | P ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cap_ ( i  |  P ) '/  '  F ']'").
Reserved Notation "\cap_ ( i : t | P ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cap_ ( i   :  t   |  P ) '/  '  F ']'").
Reserved Notation "\cap_ ( i : t ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cap_ ( i   :  t ) '/  '  F ']'").
Reserved Notation "\cap_ ( i < n | P ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \cap_ ( i  <  n  |  P ) '/  '  F ']'").
Reserved Notation "\cap_ ( i < n ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \cap_ ( i  <  n ) '/  '  F ']'").
Reserved Notation "\cap_ ( i 'in' A | P ) F"
  (at level 41, F at level 41, i, A at level 50,
           format "'[' \cap_ ( i  'in'  A  |  P ) '/  '  F ']'").
Reserved Notation "\cap_ ( i 'in' A ) F"
  (at level 41, F at level 41, i, A at level 50,
           format "'[' \cap_ ( i  'in'  A ) '/  '  F ']'").

Reserved Notation "\cups_ ( i 'in' P ) F"
  (at level 41, F at level 41, i, P at level 50,
           format "'[' \cups_ ( i  'in'  P ) '/  '  F ']'").
Reserved Notation "\cups_ ( i : T ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \cups_ ( i  :  T ) '/  '  F ']'").
Reserved Notation "\cups_ ( i < n ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \cups_ ( i  <  n ) '/  '  F ']'").
Reserved Notation "\cups_ i F"
  (at level 41, F at level 41, i at level 0,
           format "'[' \cups_ i '/  '  F ']'").
Reserved Notation "\caps_ ( i 'in' P ) F"
  (at level 41, F at level 41, i, P at level 50,
           format "'[' \caps_ ( i  'in'  P ) '/  '  F ']'").
Reserved Notation "\caps_ ( i : T ) F"
  (at level 41, F at level 41, i at level 50,
           format "'[' \caps_ ( i  :  T ) '/  '  F ']'").
Reserved Notation "\caps_ ( i < n ) F"
  (at level 41, F at level 41, i, n at level 50,
           format "'[' \caps_ ( i  <  n ) '/  '  F ']'").
Reserved Notation "\caps_ i F"
  (at level 41, F at level 41, i at level 0,
           format "'[' \caps_ i '/  '  F ']'").

Delimit Scope hspace_scope with HS.

Local Open Scope hspace_scope.
Fact hspace_display : Order.disp_t. Proof. exact: (Order.Disp tt tt). Qed.

Notation "x `<=` y" := (@Order.le hspace_display _ x y) : hspace_scope.
Notation "x `<` y" := (@Order.lt hspace_display _ x y) : hspace_scope.
Notation "x `|` y" := (@Order.join hspace_display _ x y) : hspace_scope.
Notation "x `&` y" := (@Order.meet hspace_display _ x y) : hspace_scope.
Notation "x `=>` y" := (@sasaki_hook hspace_display _ x y) : hspace_scope.
Notation "x `&&` y" := (@sasaki_projection hspace_display _ x y) : hspace_scope.
Notation "x '_|_' y" := (@orthogonal hspace_display _ x y) : hspace_scope.
Notation "x '_C_' y" := (@commute hspace_display _ x y) : hspace_scope.
Notation "`0`" := (@Order.bottom hspace_display _) : hspace_scope.
Notation "`1`" := (@Order.top hspace_display _) : hspace_scope.
Notation "~` x" := (@orthomodular.ocompl hspace_display _ x) (at level 35, right associativity) : hspace_scope.

Notation "\cup_ ( i <- r | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i <- r | P%B) U%HS) : hspace_scope.
Notation "\cup_ ( i <- r ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i <- r) U%HS) : hspace_scope.
Notation "\cup_ ( m <= i < n | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(m <= i < n | P%B) U%HS) : hspace_scope.
Notation "\cup_ ( m <= i < n ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(m <= i < n) U%HS) : hspace_scope.
Notation "\cup_ ( i | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i | P%B) U%HS) : hspace_scope.
Notation "\cup_ i U" :=
  (\big[ @Order.join hspace_display _ /`0`]_i U%HS) : hspace_scope.
Notation "\cup_ ( i : t | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i : t | P%B) U%HS) (only parsing) : hspace_scope.
Notation "\cup_ ( i : t ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i : t) U%HS) (only parsing) : hspace_scope.
Notation "\cup_ ( i < n | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i < n | P%B) U%HS) : hspace_scope.
Notation "\cup_ ( i < n ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i < n) U%HS) : hspace_scope.
Notation "\cup_ ( i 'in' A | P ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i in A | P%B) U%HS) : hspace_scope.
Notation "\cup_ ( i 'in' A ) U" :=
  (\big[ @Order.join hspace_display _ /`0`]_(i in A) U%HS) : hspace_scope.

Notation "\cap_ ( i <- r | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i <- r | P%B) U%HS) : hspace_scope.
Notation "\cap_ ( i <- r ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i <- r) U%HS) : hspace_scope.
Notation "\cap_ ( m <= i < n | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(m <= i < n | P%B) U%HS) : hspace_scope.
Notation "\cap_ ( m <= i < n ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(m <= i < n) U%HS) : hspace_scope.
Notation "\cap_ ( i | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i | P%B) U%HS) : hspace_scope.
Notation "\cap_ i U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_i U%HS) : hspace_scope.
Notation "\cap_ ( i : t | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i : t | P%B) U%HS) (only parsing) : hspace_scope.
Notation "\cap_ ( i : t ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i : t) U%HS) (only parsing) : hspace_scope.
Notation "\cap_ ( i < n | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i < n | P%B) U%HS) : hspace_scope.
Notation "\cap_ ( i < n ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i < n) U%HS) : hspace_scope.
Notation "\cap_ ( i 'in' A | P ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i in A | P%B) U%HS) : hspace_scope.
Notation "\cap_ ( i 'in' A ) U" :=
  (\big[ @Order.meet hspace_display _ /`1`]_(i in A) U%HS) : hspace_scope.

Section HspaceType.
Variable (V : chsType).
(* projection as sub hilbert space *)

Variant hspace := Hspace of 'FP(V).
#[reversible]
Coercion hspace_proj (M : hspace) := let: Hspace M := M in M.

HB.instance Definition _ := Eval hnf in [isNew for hspace_proj].
HB.instance Definition _ := Eval hnf in [Choice of hspace by <:].

Implicit Type (f g h : hspace).

Definition leh_def f g := ((f:'End(V)) <= g).
Definition lth_def f g := (g != f) && (leh_def f g).

Lemma lth_def_def : forall f g, lth_def f g = (g != f) && (leh_def f g).
Proof. by rewrite /leh_def. Qed.

Lemma leh_def_anti : antisymmetric leh_def.
Proof. by move=>x y; rewrite /leh_def -eq_le =>/eqP H; apply /val_inj /val_inj. Qed.

Lemma leh_def_refl : reflexive leh_def.
Proof. by move=>x; rewrite /leh_def lexx. Qed.

Lemma leh_def_trans : transitive leh_def.
Proof. by move=>x y z; rewrite /leh_def; apply le_trans. Qed.

HB.instance Definition _ := Order.isPOrder.Build hspace_display hspace
  lth_def_def leh_def_refl leh_def_anti leh_def_trans.

Lemma hspace_inj : injective hspace_proj. Proof. by exact: val_inj. Qed.

Lemma leh_lef (U W: hspace) : (U `<=` W) = (U%:VF ⊑ W).
Proof. by []. Qed.

End HspaceType.

Bind Scope ring_scope with hspace.

Notation "{ 'hspace' V }" := (hspace V).

HB.lock Definition hspace_of_proj (H : chsType) (P : 'FP(H)) : {hspace H}
  := Hspace P.
Canonical hspace_of_unlockable := Unlockable hspace_of_proj.unlock.

Section HspaceOfProj.
Variable (H : chsType).

Lemma hsE F : (@hspace_of_proj H F)%:VF = F.
Proof. by rewrite hspace_of_proj.unlock/=. Qed.

Lemma hspaceP (A B : {hspace H}) : A =1 B <-> A = B.
Proof. by split=>[eqAB|->//]; apply/val_inj/val_inj=>/=; apply/lfunP. Qed.

Lemma eq_hs (F1 F2 : 'FP(H)) : 
  (F1 =1 F2) -> @hspace_of_proj H F1 = @hspace_of_proj H F2.
Proof. by move=> eq_F; apply/hspaceP => v; rewrite !hsE eq_F. Qed.

End HspaceOfProj.

Notation HSType P := (hspace_of_proj P).

Import VectorInternalTheory.

Section HspacePred.
Variable (H : chsType).
Implicit Type (U V : {hspace H}).

Definition pred_of_hspace U : {pred H} :=
  (fun v => U v == v).
Canonical hspace_predType :=
  @PredType _ {hspace H} (@pred_of_hspace).

Lemma memhE U x : x \in U = (U x == x).
Proof. by []. Qed.

End HspacePred.

Section HspaceSupport.
Variable (T : numClosedFieldType).

Definition boolmx_of m n (M : 'M[T]_(m,n)) : 'M[T]_(m,n) :=
  \matrix_(i,j) (M i j != 0)%:R.
Lemma boolmx_of_bool m n (M : 'M[T]_(m,n)) :
  boolmx_of M \is a boolmx.
Proof. by apply/boolmxP=>i j; rewrite !mxE; case: (M i j != 0); rewrite eqxx// orbT. Qed.

Lemma boolmx_of_map m n (M : 'M[T]_(m,n)) (f : {rmorphism T -> T}) :
  map_mx f (boolmx_of M) = (boolmx_of M).
Proof. by apply/matrixP=>i j; rewrite !mxE; case: (M i j != 0); rewrite ?rmorph0 ?rmorph1. Qed.

Lemma boolmx_of_conj m n (M : 'M[T]_(m,n)) :
  (boolmx_of M)^*m = (boolmx_of M).
Proof. exact: boolmx_of_map. Qed.

Lemma boolmx_of_idem m n (M : 'M[T]_(m,n)) :
  (boolmx_of M) .* (boolmx_of M) = (boolmx_of M).
Proof. apply/boolmx_dmul/boolmx_of_bool. Qed.

Lemma boolmx_of_mulid m n (M : 'M[T]_(m,n)) :
  (boolmx_of M) .* M = M.
Proof.
apply/matrixP=>i j; rewrite !mxE; case: eqP=>[->|_];
by rewrite ?mulr0// mul1r.
Qed.

Lemma boolmx_of_diag m (M : 'rV[T]_m) :
  boolmx_of (diag_mx M) = diag_mx (boolmx_of M).
Proof.
apply/matrixP=>i j; rewrite !mxE.
by case: (i == j); rewrite ?mulr1n// ?mulr0n eqxx.
Qed.

Lemma boolmx_of_inv m n (A : 'M[T]_(m,n)) :
  boolmx_of A = A .^-1 .* A.
Proof.
apply/matrixP=>i j; rewrite !mxE.
by case: eqP=>[->|/eqP P1]; rewrite ?mulr0// mulVf.
Qed.

Lemma svd_d_invC m n (A : 'M[T]_(m,n)) :
  ((svd_d A).^-1)^*m = (svd_d A).^-1.
Proof. 
apply/matrixP=>i j; rewrite !mxE geC0_conj// invr_ge0 -nnegrE.
apply/nnegmxP/svd_diag_nneg/svd_d_svd_diag.
Qed.

Lemma svd_d_conj m n (A : 'M[T]_(m, n)) :
  (svd_d A)^*m = svd_d A.
Proof.
apply/matrixP=>i j; rewrite mxE; apply/CrealP/realmxP/svd_diag_real/svd_d_svd_diag.
Qed.

Lemma svd_d_exdr_mul m n (M N : 'rV[T]_(minn m n)) :
  svd_d_exdr M .* svd_d_exdr N = svd_d_exdr (M .* N).
Proof.
apply/matrixP=>i j; rewrite !mxE !castmxE/= cast_ord_id.
set x := (cast_ord (esym (min_idr m n)) j).
rewrite  -(splitK x); case: (fintype.split x)=>a/=;
by rewrite ?row_mxEl ?row_mxEr mxE// mul0r.
Qed.

Lemma cdiag_diag_mul m n (A B : 'rV[T]_(minn m n)) :
  cdiag_mx A *m diag_mx (svd_d_exdr B) = cdiag_mx (A .* B).
Proof.
rewrite mul_mx_diag; apply/matrixP=>i j.
rewrite mxE !castmxE/= cast_ord_id.
set x := (cast_ord (esym (min_idl m n)) i).
set y := (cast_ord (esym (min_idr m n)) j).
rewrite  -(splitK x) -(splitK y).
case: (fintype.split x)=>a/=; case: (fintype.split y)=>b/=;
rewrite ?block_mxEdl ?block_mxEdr ?block_mxEul ?block_mxEur ?row_mxEl ?row_mxEr;
by rewrite !mxE ?mul0r//; case: eqP=>[->|_]; rewrite ?mulr1n// !mulr0n mul0r.
Qed.

Definition pinvmx_ m n (A : 'M[T]_(m,n)) :=
  (svd_u A) *m cdiag_mx ((svd_d A).^-1) *m (svd_v A)^*t.

Lemma mxrank_cast (R : fieldType) p q p' q' (eqpq : (p = p') * (q = q')) (A : 'M[R]_(p,q)) :
  \rank (castmx eqpq A) = \rank A.
Proof. by case: eqpq=>P Q; case: p' / P; case: q' / Q; rewrite castmx_id. Qed.

Lemma rank_cdiagmx p q (d : 'rV[T]_(minn p q)) :
  \rank (cdiag_mx d) = \rank (diag_mx d).
Proof. by rewrite /cdiag_mx mxrank_cast rank_diag_block_mx mxrank0 addn0. Qed.

Lemma pinvmx_rank m n (A : 'M[T]_(m,n)) :
  \rank (pinvmx_ A) = \rank A.
Proof. 
rewrite /pinvmx_ {4}(svdE A). do 2 rewrite mxrank_mulmxUC ?svd_pE// mxrank_mulUmx ?svd_pE//.
rewrite !rank_cdiagmx !rank_diag_mx; apply eq_bigr=>i _.
by rewrite mxE invr_eq0.
Qed.

Definition cosuppmx m n (A : 'M[T]_(m,n)) :=
  A *m (pinvmx_ A)^*t.

Definition suppmx m n (A : 'M[T]_(m,n)) :=
  (pinvmx_ A)^*t *m A.

Lemma cosuppmx_herm m n (A : 'M[T]_(m,n)) :
  cosuppmx A \is hermmx.
Proof.
apply/hermmxP; rewrite /cosuppmx {1 3}(svdE A) /pinvmx_ !adjmxM !adjmxK !mulmxA.
rewrite !mulmxKtV ?svd_pE =>[//|//|//|//|]; f_equal; rewrite -!mulmxA; f_equal.
by rewrite !cdiag_mx_mull svd_d_invC svd_d_conj dmulmxC.
Qed.

Lemma suppmx_herm m n (A : 'M[T]_(m,n)) :
  suppmx A \is hermmx.
Proof.
apply/hermmxP; rewrite /suppmx {2 4}(svdE A) /pinvmx_ !adjmxM !adjmxK !mulmxA.
rewrite !mulmxKtV ?svd_pE=>[//|//|//|//|]; f_equal; rewrite -!mulmxA; f_equal.
by rewrite !cdiag_mx_mulr svd_d_invC svd_d_conj dmulmxC.
Qed.

Lemma cosuppmx_id m n (A : 'M[T]_(m,n)) :
  cosuppmx A *m A = A.
Proof.
rewrite /cosuppmx {1 3 4}(svdE A) /pinvmx_ !adjmxM !adjmxK !mulmxA.
rewrite !mulmxKtV ?svd_pE=>[//|//|//|//|]; f_equal; rewrite -!mulmxA; f_equal.
by rewrite cdiag_mx_mulr svd_d_invC svd_d_exdr_mul -boolmx_of_inv 
  cdiag_diag_mul dmulmxC boolmx_of_mulid.
Qed.

Lemma suppmx_id m n (A : 'M[T]_(m,n)) :
  A *m suppmx A = A.
Proof. by move: (cosuppmx_id A); rewrite /suppmx mulmxA. Qed.

Lemma cosuppmx_rank m n (A : 'M[T]_(m,n)) :
  \rank (cosuppmx A) = \rank A.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
rewrite /cosuppmx; exact: mxrankM_maxl.
rewrite -{1}(cosuppmx_id A); exact: mxrankM_maxl.
Qed.

Lemma suppmx_rank m n (A : 'M[T]_(m,n)) :
  \rank (suppmx A) = \rank A.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
rewrite /suppmx; exact: mxrankM_maxr.
rewrite -{1}(suppmx_id A); exact: mxrankM_maxr.
Qed.

Lemma cosuppmx_proj m n (A : 'M[T]_(m,n)) :
  cosuppmx A \is projmx.
Proof.
apply/projmxP_id; split; first by apply cosuppmx_herm.
by rewrite {2}/cosuppmx mulmxA cosuppmx_id.
Qed.

Lemma suppmx_proj m n (A : 'M[T]_(m,n)) :
  suppmx A \is projmx.
Proof.
apply/projmxP_id; split; first by apply suppmx_herm.
by rewrite {1}/suppmx -mulmxA suppmx_id.
Qed.

End HspaceSupport.

Section HspaceSupportLf.
Variable (H : chsType).
Implicit Type (G : chsType).

Definition pinvlf G (A : 'Hom(H,G)) := mx2h (pinvmx_ (h2mx A)).

Definition supplf G (A : 'Hom(H,G)) := (pinvlf A)^A \o A.

Definition cosupplf G (A : 'Hom(H,G)) := A \o (pinvlf A)^A.

Lemma pinvlf_rank G (A : 'Hom(H,G)) : \Rank (pinvlf A) = \Rank A.
Proof. rewrite !lfrankE mx2hK; exact: pinvmx_rank. Qed.

Lemma supplf_rank G (A : 'Hom(H,G)) : \Rank (supplf A) = \Rank A.
Proof. by rewrite !lfrankE /supplf h2mx_comp/= -[RHS]suppmx_rank !adj_lfunE !mx2hK. Qed.

Lemma cosupplf_rank G (A : 'Hom(H,G)) : \Rank (cosupplf A) = \Rank A.
Proof. by rewrite !lfrankE /cosupplf h2mx_comp/= -[RHS]cosuppmx_rank !adj_lfunE !mx2hK. Qed.

Lemma suppvlf G (A : 'Hom(H,G)) : A \o supplf A = A.
Proof. apply/h2mx_inj; rewrite/supplf !h2mx_comp !adj_lfunE !mx2hK; exact: suppmx_id. Qed.

Lemma cosupplfv G (A : 'Hom(H,G)) : cosupplf A \o A = A.
Proof. apply/h2mx_inj; rewrite/cosupplf !h2mx_comp !adj_lfunE !mx2hK; exact: cosuppmx_id. Qed.

Lemma supplf_proj G (A : 'Hom(H,G)) : supplf A \is projlf.
Proof. rewrite qualifE /supplf h2mx_comp/= !adj_lfunE !mx2hK; exact: suppmx_proj. Qed.

HB.instance Definition _ G A := @isProjLf.Build H (supplf A) (@supplf_proj G A).

Lemma cosupplf_proj G (A : 'Hom(H,G)) : cosupplf A \is projlf.
Proof. rewrite qualifE /cosupplf h2mx_comp/= !adj_lfunE !mx2hK; exact: cosuppmx_proj. Qed.

HB.instance Definition _ G A := @isProjLf.Build G (cosupplf A) (@cosupplf_proj G A).

End HspaceSupportLf.

Section MatrixExtra.
Variable (R: numClosedFieldType) (m : nat).
Implicit Type (A : 'M[R]_m).

Lemma uintmx_dexp p q (B : 'M[R]_(p,q)) n : B \is a uintmx -> B.^+ n \is a uintmx.
Proof.
move=>/uintmxP P1; apply/uintmxP=>i j; move: (P1 i j); 
  rewrite mxE=>/andP[P2 P3]; apply/andP; split.
rewrite exprn_ge0//. by apply: exprn_ile1.
Qed.

Lemma obsmx_idem_obs A : A \is obsmx -> A *m A \is obsmx.
Proof.
move=>/obsmxP[Ah sA]; move: {+}Ah {+}Ah=>/hermmx_normal/eigen_dec Ad/hermmxP Aa.
apply/obsmxP; split. by apply/hermmxP; rewrite adjmxM -Aa.
have /esym: A^*t *m A = (eigenmx A)^*t^*t *m diag_mx ((spectral_diag A).^+2) *m (eigenmx A)^*t.
rewrite {1 2}Ad !adjmxM adjmxK !mulmxA mulmxKtV// mulmxACA diag_mx_adj diag_mx_dmul.
do ? f_equal; apply/matrixP=>i j; rewrite !mxE -normCKC ger0_norm//.
by apply/nnegmxP/uintmx_nneg.
have P1 : (eigenmx A)^*t \is unitarymx by rewrite trmxC_unitary.
move=>/(spectral_unique P1)[s Ps].
by apply/uintmxP=>i j; rewrite {1 3}Aa -Ps mxE; apply/uintmxP/uintmx_dexp.
Qed.
End MatrixExtra.

Section Projlf.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

Definition dimh U := \Rank U.
Notation "\Dim U" := (dimh U) (at level 10, U at level 8, format "\Dim  U").

Lemma dimh_rank U : \Dim U = \Rank U. Proof. by []. Qed.
Lemma dimh_trlf U : (\Dim U)%:R = \Tr U. 
Proof. by rewrite dimh_rank projlf_trlf// is_projlf. Qed.

Lemma obslf_idem_obs (P : 'End(H)) : P \is obslf -> P \o P \is obslf.
Proof. by rewrite obslf_h2mx=>/obsmx_idem_obs; rewrite obslf_h2mx h2mx_comp. Qed.

Lemma obslf_idem_obsV (P : 'End(H)) : P \is psdlf -> P \o P \is obslf -> P \is obslf.
Proof.
move=>P1/obslfP[_ P2]; apply/obslfP; split=>// u.
rewrite -(@ler_pXn2r _ 2%N)// ?nnegrE// ?ge0_dotp//.
2: rewrite -[[< u; P u >]]ger0_norm. 1,2: by apply/psdlfP.
apply: (le_trans (CauchySchwartz _ _)); rewrite expr2 ler_pM// ?ge0_dotp//.
by rewrite hermlf_dotE ?psdlf_herm// -comp_lfunE.
Qed.

Lemma obslf_norm (P : 'End(H)) x : P \is obslf -> `|P x| <= `|x|.
Proof. by move=>/obslf_bound1/bound1lf_normP/(_ x). Qed.
Lemma obsf_norm (P : 'FO(H)) x : `|P x| <= `|x|.
Proof. apply/obslf_norm/is_obslf. Qed.

(* we focus on projlf *)
Lemma projlf_norm (P : 'End(H)) x : P \is projlf -> `|P x| <= `|x|.
Proof. by move=>P1; apply/obslf_norm/projlf_obs. Qed.

Lemma projf_norm (P : 'FP(H)) x : `|P x| <= `|x|.
Proof. exact: obsf_norm. Qed.

Lemma cplmt_dec (U : 'End(H)) x : x = U x + (cplmt U) x.
Proof. by rewrite /cplmt lfunE/= !lfunE/= addrC addrNK. Qed.

Lemma projf_cplmtMr (P : 'FP(H)) : P \o P^⟂ = 0.
Proof. by rewrite /cplmt comp_lfunDr comp_lfunNr projf_idem comp_lfun1r subrr. Qed.
Lemma projf_cplmtMl (P : 'FP(H)) : P^⟂ \o P = 0.
Proof. by rewrite /cplmt comp_lfunDl comp_lfunNl projf_idem comp_lfun1l subrr. Qed.

Lemma projf_lefCP (P1 P2 : 'FP(H)) : (forall x, P2 x == 0 -> (P1 x == 0)) -> P1%:VF ⊑ P2.
Proof.
move=>H1. apply/lef_dot=>v. rewrite !projf_dot/= ler_pXn2r// ?nnegrE//.
rewrite {1}(cplmt_dec P2 v) linearD/=.
have /H1/eqP-> : (P2 (P2^⟂ v) == 0) by rewrite -comp_lfunE projf_cplmtMr lfunE.
by rewrite addr0 projf_norm.
Qed.

Lemma projf_lefP (P1 P2 : 'FP(H)) : (forall x, P1 x == x -> (P2 x == x)) -> P1%:VF ⊑ P2.
Proof.
move=>H1. rewrite -cplmt_lef; apply/projf_lefCP=>x/=.
by rewrite /cplmt !lfunE/= !lfunE/= subr_eq0 eq_sym=>/H1/eqP->; rewrite subrr.
Qed.

Lemma projf_eqCP (P1 P2 : 'FP(H)) : (forall x, P1 x == 0 = (P2 x == 0)) -> P1 = P2.
Proof. by move=>IH; apply/val_inj/le_anti/andP; split; apply/projf_lefCP=>x; rewrite IH. Qed.

Lemma projf_eqP (P1 P2 : 'FP(H)) : (forall x, P1 x == x = (P2 x == x)) -> P1 = P2.
Proof. by move=>IH; apply/val_inj/le_anti/andP; split; apply/projf_lefP=>x; rewrite IH. Qed.

End Projlf.

Notation "\Dim U" := (dimh U) (at level 10, U at level 8, format "\Dim  U").

Section VS2Proj.
Variable (H : chsType).

#[local] Lemma memvK v (U : {vspace H}) : (v \in U) = (v2r v <= vs2mx U)%MS.
Proof. by rewrite -genmxE. Qed.

Lemma vs2hs_proj (U : {vspace H}) : mx2h (cosuppmx (h2vU *m (vs2mx U)^T)) \is projlf.
Proof. by rewrite qualifE/= mx2hK cosuppmx_proj. Qed.

Definition vs2hs (U : {vspace H}) := HSType (ProjLf_Build (vs2hs_proj U)).

Lemma unitmx_mulmxI (T : comUnitRingType) (n : nat) (A : 'M[T]_n) :
  A \in unitmx -> forall m (B C : 'M_(n,m)), A *m B = A *m C -> B = C.
Proof.
move=>Ua m B C /(f_equal (fun x=> invmx A *m x)).
by rewrite !mulmxA mulVmx// !mul1mx.
Qed.

Lemma memv2h (U : {vspace H}) x : x \in U = (x \in vs2hs U).
Proof. 
rewrite memhE hsE -(can_eq h2cK)/= applyfh mx2hK c2hK memvK; apply/eqb_iff; split.
rewrite /vs2hs; move=>/submxP[D].
rewrite h2cE=>->; rewrite trmx_mul (mulmxA h2vU).
set A := h2vU *m (vs2mx U)^T. by rewrite mulmxA cosuppmx_id.
move=>/eqP; rewrite /cosuppmx h2cE -!mulmxA=>/(unitmx_mulmxI h2vU_unitmx);
move=>/(f_equal trmx); rewrite !trmx_mul !trmxK=>P.
apply/submxP; exists (v2r x *m h2vU^T *m ((pinvmx_ (h2vU *m (vs2mx U)^T))^*t)^T).
by rewrite P.
Qed.

Definition hs2vs (P : {hspace H}) := mx2vs (((invmx h2vU) *m h2mx P)^T).
Lemma vs2hsK : cancel vs2hs hs2vs.
Proof.
move=>U; rewrite /hs2vs/= hsE/=; apply/vspaceP=>x.
rewrite [RHS]memv2h/vs2hs/= memhE hsE mx2hK/= -(can_eq h2cK) applyfh mx2hK c2hK h2cE.
move: (cosuppmx_proj (h2vU *m (vs2mx U)^T))=>/projmxP_id[_] P.
rewrite memvK mx2vsK; apply/eqb_iff; split.
by move=>/submxP[D]->; rewrite !trmx_mul !trmxK !(mulmxA h2vU) mulmxV
  ?h2vU_unitmx =>[//|]; rewrite mul1mx -/(cosuppmx _) mulmxA P.
move=>/eqP P1; apply/submxP; exists (h2vU *m (v2r x)^T)^T.
apply/trmx_inj/(unitmx_mulmxI h2vU_unitmx).
by rewrite -{1}P1 !trmx_mul !trmxK !(mulmxA h2vU) mulmxV ?h2vU_unitmx ?mul1mx.
Qed.

Lemma vs2hs_inj : injective vs2hs.
Proof. exact: (can_inj vs2hsK). Qed.

Lemma memh2v (U : {hspace H}) x : (x \in U) = (x \in hs2vs U).
Proof.
rewrite memhE -(can_eq h2cK) applyfh c2hK /hs2vs memvK h2cE; apply/eqb_iff.
move: (mx2vsK ((invmx h2vU *m h2mx U)^T))=>/eqmxP/andP[P1 P2].
move: (projf_idem U)=>/(f_equal h2mx); rewrite h2mx_comp=>P3.
split=>[/eqP P4|P4].
apply/(submx_trans _ P2)/submxP; exists (h2vU *m (v2r x)^T)^T.
by rewrite -trmx_mul -mulmxA P4 mulmxA mulVmx ?h2vU_unitmx// mul1mx trmxK.
move: (submx_trans P4 P1)=>/submxP[D]->.
by rewrite !trmx_mul !trmxK ![h2vU *m _]mulmxA !mulmxV ?h2vU_unitmx// !mul1mx mulmxA P3.
Qed.

Lemma hs2vs_inj : injective hs2vs.
Proof.
move=>U1 U2 /vspaceP=>P. apply/hspace_inj /projf_eqP=>x.
by move: (P x); rewrite -[X in X = _ -> _]memh2v -[X in _ = X -> _]memh2v.
Qed.

Lemma hs2vsK : cancel hs2vs vs2hs.
Proof. by move=>U; apply/hs2vs_inj/vs2hsK. Qed.

End VS2Proj.


Module HspaceOrthoModularLattice.

Module Import BasicConstruct.

(* this construct will be hide after Orthomodular lattices *)
Section BasicConstruct.
Variable (H : chsType).
Implicit Type (U V: {hspace H}).

Definition hspace0 := HSType (0: 'End(H)).
Definition hspace1 := HSType (\1: 'End(H)).
Definition hscmplt U := HSType (U^⟂).
Definition supph G A := HSType (@supplf H G A).
Definition cosupph G A := HSType (@cosupplf H G A).

Definition cuph U V := supph (U%:VF + V).
Definition caph U V := (hscmplt (cuph (hscmplt U) (hscmplt V))).

Lemma hscmpltE U : (hscmplt U)%:VF = U^⟂.
Proof. by rewrite hsE. Qed.

Lemma hs_vec_dec U x : x = U x + (hscmplt U) x.
Proof. by rewrite hsE/= /cplmt lfunE/= !lfunE/= addrC addrNK. Qed.

End BasicConstruct.
End BasicConstruct.

Notation "P '^⟂'" := (hscmplt P) : hspace_scope.
Notation hs1 := (@hspace1 _).
Notation hs0 := (@hspace0 _).

(* don't export *)
Module Import HspacePredTheory.

Section HspacePredTheory.
Variable (H : chsType).
Implicit Type (U V : {hspace H}) (x y : H).

Lemma memhOE U x : x \in U = ((U^⟂)%HS x == 0).
Proof. 
by rewrite memhE eq_sym -subr_eq0 hsE/= /cplmt lfunE/= !lfunE/=.
Qed.

Lemma memhP U x : reflect (U x = x) (x \in U).
Proof. by rewrite memhE; exact: eqP. Qed.

Lemma memhOP U x : reflect ((U^⟂)%HS x = 0) (x \in U).
Proof. by rewrite memhOE; exact: eqP. Qed.

Lemma memh_dotOE U x : x \in U = ([< x ; (U^⟂)%HS x >] == 0).
Proof. by rewrite memhOE projf_dot expf_eq0/= normr_eq0. Qed.

Lemma memh_dotE U x : x \in U = ([< x ; U x >] == [< x ; x >]).
Proof. by rewrite memh_dotOE hsE/= /cplmt/= lfunE/= !lfunE/= linearBr/= subr_eq0 eq_sym. Qed.  

Lemma memh_dotOP U x : reflect ([< x ; (U^⟂)%HS x >] = 0) (x \in U).
Proof. rewrite memh_dotOE; exact: eqP. Qed.

Lemma memh_dotP U x : reflect ([< x ; U x >] = [< x ; x >]) (x \in U).
Proof. rewrite memh_dotE; exact: eqP. Qed. 

Lemma memh_proj U x : U x \in U.
Proof. by rewrite memhE -comp_lfunE projf_idem. Qed.

Lemma memh_projO U x : (U^⟂)%HS (U x) = 0.
Proof. by apply/memhOP/memh_proj. Qed.

Lemma memh_normE U x : x \in U = (`|U x| == `|x|).
Proof. by rewrite memh_dotE projf_dot dotp_norm eqrXn2//. Qed.

Lemma memh_normOE U x : x \in U = (`|(U^⟂)%HS x| == 0).
Proof. by rewrite memh_dotOE projf_dot expf_eq0/=. Qed.

Lemma memh_normP U x : reflect (`|U x| = `|x|) (x \in U).
Proof. rewrite memh_normE; exact: eqP. Qed.

Lemma memh_normOP U x : reflect (`|(U^⟂)%HS x| = 0) (x \in U).
Proof. rewrite memh_normOE; exact: eqP. Qed.

Lemma lehP U V : 
  reflect (forall x, (x \in U) -> (x \in V)) (U `<=` V).
Proof.
rewrite leh_lef; apply/(iffP idP).
rewrite -cplmt_lef=>/lef_dot P x; rewrite !memh_normOE !hsE/==>/eqP P1; move: (P x).
by rewrite !projf_dot/= ler_pXn2r// ?nnegrE// P1 normr_le0=>/eqP->; rewrite normr0.
move=>P. rewrite -cplmt_lef; apply/lef_dot=>x.
rewrite -!hscmpltE !projf_dot ler_pXn2r// ?nnegrE// (hs_vec_dec U x).
rewrite !linearD/= memh_projO projf_idemE.
move: (P _ (memh_proj U x))=>/memhOP->.
by rewrite ?add0r projf_norm.
Qed.

Lemma lehOP U V : 
  reflect (forall x, (x \in (V^⟂)%HS) -> (x \in (U^⟂)%HS)) (U `<=` V).
Proof. rewrite leh_lef -cplmt_lef -!hscmpltE -leh_lef; exact: lehP. Qed.

Lemma eqhP (U V : {hspace H}) : U =i V <-> U = V.
Proof. by split=>[P|->//]; apply/le_anti/andP; split; apply/lehP=>x; rewrite P. Qed.

Lemma mem0h U : 0 \in U.
Proof. by rewrite memhE linear0. Qed.

Lemma memh1 x : x \in hs1.
Proof. by rewrite memhE hsE/= lfunE. Qed.

Lemma memh0 x : x \in hs0 = (x == 0).
Proof. by rewrite memhE hsE/= lfunE/= eq_sym. Qed.

Lemma le0h U : hs0 `<=` U.
Proof. by apply/lehP=>x; rewrite memh0=>/eqP->; apply/mem0h. Qed.

Lemma leh1 U : U `<=` hs1.
Proof. apply/lehP=>x _; apply/memh1. Qed.

Lemma hsO0 : (hs0^⟂)%HS = hs1 :> {hspace H}.
Proof. by apply/hspaceP=>x; rewrite hsE/=/cplmt !hsE/= subr0. Qed.

Lemma hsO1 : (hs1^⟂)%HS = hs0 :> {hspace H}.
Proof. by apply/hspaceP=>x; rewrite hsE/= /cplmt!hsE/= subrr. Qed.

Lemma hsOK U : ((U^⟂)%HS^⟂)%HS = U.
Proof. by apply/hspaceP=>v; rewrite hsE/= hsE/= cplmtK. Qed.

Lemma hsO_inj : injective (@hscmplt H).
Proof. exact: (can_inj hsOK). Qed.

Lemma hsO_eq U V : (U^⟂)%HS == (V^⟂)%HS = (U == V).
Proof. by rewrite (can_eq hsOK). Qed.

Lemma hsO_eq_sym U V : (U^⟂)%HS == V = (U == (V^⟂)%HS).
Proof. by rewrite -hsO_eq hsOK. Qed.

Lemma lehO U V : (U^⟂)%HS `<=` (V^⟂)%HS = (V `<=` U).
Proof. by apply/eqb_iff; split=>/lehOP; rewrite ?hsOK=>/lehP. Qed.

Lemma lehO_sym U V : (U^⟂)%HS `<=` V = ((V^⟂)%HS `<=` U).
Proof. by rewrite -lehO hsOK. Qed.

Lemma lehO_symV U V : U `<=` (V^⟂)%HS = (V `<=` (U^⟂)%HS).
Proof. by rewrite -lehO hsOK. Qed.

Lemma hs_ortho U x y : x \in U -> y \in (U^⟂)%HS -> [< x ; y >] = 0.
Proof. by move=>/memhP<-/memhP<-; rewrite -hermf_dotE/= memh_projO dot0p. Qed.   

Lemma memhN U v : (- v \in U) = (v \in U). 
Proof. by rewrite !memhE linearN/= eqr_opp. Qed.
Lemma memhD U : {in U &, forall u v, u + v \in U}.
Proof. by move=>u v; rewrite !memhE linearD/==>/eqP->/eqP->. Qed.
Lemma memhB U : {in U &, forall u v, u - v \in U}.
Proof. by move=>u v Pu Pv; rewrite memhD// memhN. Qed.
Lemma memhZ U (c : C) : {in U, forall v, c *: v \in U}.
Proof. by move=>v; rewrite !memhE linearZ/==>/eqP->. Qed.

End HspacePredTheory.
End HspacePredTheory.

(* definition of supph cosupph cuph caph *)
(* note that: hilbert space is not a distrLatticeType !! *)
(* canonical to latticeType bLatticeType tbLatticeType *)
(* complLatticeType oComplLatticeType oModularLatticeType *)

Module Import HspaceSupport.

Section HspaceSupport.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

Lemma supph_rank (G : chsType) (A : 'Hom(H,G)) : 
  \Dim (supph A) = \Rank A.
Proof. by rewrite /dimh hsE/= supplf_rank. Qed.

Lemma cosupph_rank (G : chsType) (A : 'Hom(H,G)) : 
  \Dim (cosupph A) = \Rank A.
Proof. by rewrite /dimh hsE/= cosupplf_rank. Qed.

Lemma supphP (G : chsType) (A : 'Hom(H,G)) x :
  (supph A x == 0) = (A x == 0).
Proof.
apply/eqb_iff; rewrite !eq_iff hsE/=; split.
by rewrite -{2}(suppvlf A) comp_lfunE=>->; rewrite linear0.
by rewrite lfunE/==>->; rewrite linear0.
Qed.

Lemma cosupphP (G K : chsType) (A : 'Hom(H,G)) (B : 'Hom(G,K)) :
  (B \o cosupph A == 0) = (B \o A == 0).
Proof. 
apply/eqb_iff; rewrite !eq_iff hsE/=; split;
[rewrite -{2}(cosupplfv A) | rewrite /cosupplf];
by rewrite comp_lfunA=>->; rewrite comp_lfun0l.
Qed.

Lemma memh_suppOE (G : chsType) (A : 'Hom(H,G)) x : 
  x \in ((supph A)^⟂)%HS = (A x == 0).
Proof. by rewrite memhOE hsOK supphP. Qed.

Lemma supph_projK (E : 'FP(H)) : supph E = HSType E.
Proof. by apply/hsO_inj/eqhP=>x; rewrite memh_suppOE memhOE hsOK hsE. Qed.

Lemma supph_Pid (E : 'FP(H)) : (supph E)%:VF = E.
Proof. by apply/lfunP=>v; move: (supph_projK E)=>/hspaceP/(_ v); rewrite hsE. Qed.

Lemma supph_id U : supph U = U.
Proof. by apply/hsO_inj/eqhP=>x; rewrite memh_suppOE memhOE hsOK. Qed.

Lemma supplfK (A : 'FP(H)) : supplf A = A.
Proof.
move: (supph_projK A); move=>/hspaceP=>P.
by apply/lfunP=>i; move: (P i); rewrite !hsE/=.
Qed.

Lemma projlfD_eq0 (A B : 'FP(H)) x: 
  (A%:VF + B) x == 0 = ((A x == 0) && (B x == 0)).
Proof.
apply/eqb_iff; split=>[/eqP/(f_equal (dotp x))|].
rewrite linear0 lfunE/= dotpDr !projf_dot=>/eqP;
rewrite addr_ss_eq0 ?sqrf_eq0 ?normr_eq0=>[|/andP[]//].
by apply/orP; left; apply/andP; split; rewrite exprn_ge0.
by rewrite lfunE/==>/andP[/eqP->/eqP->]; rewrite addr0 eqxx.
Qed.

Lemma eq_from_hs (G : chsType) U (f g : 'Hom(H,G)) :
  (forall x, x \in U -> f x = g x) -> (forall x, x \in U^⟂ -> f x = g x)
  -> f = g.
Proof.
move=>P1 P2; apply/lfunP=>v; rewrite (hs_vec_dec U v) !linearD/=.
by move: (memh_proj U v) (memh_proj U^⟂ v)=>/P1->/P2->.
Qed.

Lemma leh2v (U V : {hspace H}) : U `<=` V = (hs2vs U <= hs2vs V)%VS.
Proof.
apply/eqb_iff; split. move=>/lehP P; apply/subvP=>i;
rewrite -[in X in X -> _]memh2v -[in X in _ -> X]memh2v; apply P.
move/subvP=>P; apply/lehP=>i;
rewrite [in X in X -> _]memh2v [in X in _ -> X]memh2v; apply P.
Qed.
Lemma subv2h (U V : {vspace H}) : (U <= V)%VS = (vs2hs U `<=` vs2hs V).
Proof. by rewrite leh2v !vs2hsK. Qed.

(* relation to vspace *)
Lemma vs2hs0 : 0%VS = hs2vs (hs0 : {hspace H}).
Proof. by apply/vspaceP=>x; rewrite [RHS]memv2h hs2vsK memv0 memh0. Qed.
Lemma hs2vs0 : (hs0 : {hspace H}) = vs2hs 0%VS.
Proof. by apply/hs2vs_inj; rewrite vs2hsK vs2hs0. Qed.
Lemma vs2hs1 : fullv = hs2vs (hs1 : {hspace H}).
Proof. by apply/vspaceP=>x; rewrite [RHS]memv2h hs2vsK memh1 memvf. Qed.
Lemma hs2vs1 : (hs1 : {hspace H}) = vs2hs fullv.
Proof. by apply/hs2vs_inj; rewrite vs2hsK vs2hs1. Qed.

Lemma cuphP U V W : (cuph U V `<=` W) = (U `<=` W) && (V `<=` W).
Proof.
apply/eqb_iff; split.
- by move=>P1; apply/andP; split; apply: (le_trans _ P1);
  apply/lehOP=>x; rewrite/= memh_suppOE memhOE hsOK projlfD_eq0=>/andP[].
move=>/andP[]/lehOP P1/lehOP P2; apply/lehOP=>x Px; rewrite /cuph memh_suppOE.
by move: (P1 _ Px) (P2 _ Px); rewrite !memhOE !hsOK lfunE/==>/eqP->/eqP->; rewrite addr0.
Qed.

Lemma caphP U V W : (U `<=` caph V W) = (U `<=` V) && (U `<=` W).
Proof. by rewrite /caph lehO_symV cuphP !lehO. Qed.

Lemma cuph2v (U V : {hspace H}) : (cuph U V) = vs2hs (hs2vs U + hs2vs V)%VS.
Proof.
apply/hs2vs_inj/eqP; rewrite eqEsubv vs2hsK; apply/andP; split.
by rewrite subv2h hs2vsK cuphP !leh2v vs2hsK -subv_add.
by rewrite subv_add [X in X && _]subv2h [X in _ && X]subv2h
  [X in (X `<=` _) && _]hs2vsK [X in (_ `<=` X) && _]hs2vsK
  [X in _ && (X `<=` _)]hs2vsK [X in _ && (_ `<=` X)]hs2vsK -cuphP.
Qed.

Lemma addv2h (U V : {vspace H}) : (U + V)%VS = hs2vs (cuph (vs2hs U) (vs2hs V)).
Proof. by rewrite cuph2v !vs2hsK. Qed.

Lemma caph2v (U V : {hspace H}) : (caph U V) = vs2hs (hs2vs U :&: hs2vs V)%VS.
Proof.
apply/hs2vs_inj/eqP; rewrite eqEsubv vs2hsK; apply/andP; split.
by rewrite subv_cap -[X in X && _]leh2v -[X in _ && X]leh2v -caphP.
by rewrite subv2h hs2vsK caphP [X in X && _]leh2v [X in _ && X]leh2v vs2hsK -subv_cap.
Qed.

Lemma capv2h (U V : {vspace H}) : (U :&: V)%VS = hs2vs (caph (vs2hs U) (vs2hs V)).
Proof. by rewrite caph2v !vs2hsK. Qed.

End HspaceSupport.
End HspaceSupport.

Module Import HspaceOrthoModularLattice.

Section Lehs_Alternative.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

Lemma leh_compr U V : U `<=` V = (V \o U == U).
Proof.
apply/eqb_iff; rewrite eq_iff; split.
- move=>/lehP P; apply: (@eq_from_hs _ _ U)=>x Px; rewrite lfunE/=.
  move: {+}Px; rewrite memhE=>/eqP->. 
  by move/P: Px; rewrite memhE=>/eqP->.
  by move: Px; rewrite memhOE hsOK=>/eqP->; rewrite linear0.
move=>P; apply/lehP=>x; rewrite !memhE=>/eqP<-.
by rewrite -comp_lfunE P.
Qed.
Lemma leh_compl U V : U `<=` V = (U \o V == U).
Proof. by rewrite leh_compr -[LHS](can_eq (@adjfK _ _)) adjf_comp !hermf_adjE/=. Qed.

Lemma aux14 U V : U `<=` V -> (V%:VF - U%:VF \is projlf).
Proof.
move=>P; apply/projlfP; split; first by rewrite hermf_adjE.
rewrite comp_lfunDl !comp_lfunDr !comp_lfunNr !comp_lfunNl opprK addrA.
move: P {+}P; rewrite {1}leh_compr leh_compl=>/eqP->/eqP->; 
by rewrite !projf_idem addrNK.
Qed.

Lemma aux45 U V : (V%:VF - U%:VF \is projlf) -> (forall x, [< x ; (V%:VF - U%:VF) x >] >= 0).
Proof.
move=>P x; move: (ge0_dotp ((ProjLf_Build P) x)).
by rewrite -adj_dotEr hermf_adjE/= -comp_lfunE (projf_idem (ProjLf_Build P)).
Qed.

Lemma aux56 U V : (forall x, [< x ; (V%:VF - U%:VF) x >] >= 0) -> (forall x, `|V x| >= `|U x|).
Proof.
by move=>+x; move=>/(_ x); rewrite lfunE/= lfunE/= linearBr/= 
  !projf_dot subr_ge0 ler_pXn2r ?nnegrE// .
Qed.

Lemma aux61 U V : (forall x, `|V x| >= `|U x|) -> U `<=` V.
Proof. 
rewrite -lehO=>P; apply/lehP=>x.
rewrite !memhOE !hsOK -normr_eq0=>/eqP P1.
by move: (P x); rewrite P1 normr_le0.
Qed.

Lemma leh_sub_proj U V : U `<=` V <-> (V%:VF - U%:VF \is projlf).
Proof. by split=>[/aux14|/aux45/aux56/aux61]. Qed.

Lemma leh_sub_dot U V : U `<=` V <-> (forall x, [< x ; (V%:VF - U%:VF) x >] >= 0).
Proof. by split=>[/aux14/aux45|/aux56/aux61]. Qed.

Lemma leh_norm U V : U `<=` V <-> (forall x, `|V x| >= `|U x|).
Proof. by split=>[/aux14/aux45/aux56|/aux61]. Qed.

Lemma supph_sub U V : U `<=` V -> 
  (supph (V%:VF - U%:VF))%:VF = V%:VF - U%:VF.
Proof. by move=>/aux14 P; rewrite (supph_projK (ProjLf_Build P)) hsE. Qed.

End Lehs_Alternative.

Section HspaceOrthoModularLattice.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

(* form branch haven't include meetJoinLeMixin; so do it directly *)
Lemma cuphC : commutative (@cuph H).
Proof. by move=>U V; rewrite /cuph addrC. Qed.
Lemma caphC : commutative (@caph H).
Proof. by move=>U V; rewrite /caph cuphC. Qed.
Lemma cuphA : associative (@cuph H).
Proof. by move=>U V W; rewrite !cuph2v [in LHS]vs2hsK [in RHS]vs2hsK addvA. Qed.
Lemma caphA : associative (@caph H).
Proof. by move=>U V W; rewrite !caph2v [in LHS]vs2hsK [in RHS]vs2hsK capvA. Qed.
Lemma cuphKI V U : caph U (cuph U V) = U.
Proof.
apply/hs2vs_inj/eqP; rewrite caph2v cuph2v !vs2hsK eqEsubv; apply/andP;
  split; first by exact: capvSl.
rewrite subv_cap; apply/andP; split=>//; exact: addvSl.
Qed.
Lemma caphKU V U : cuph U (caph U V) = U.
Proof.
apply/hs2vs_inj/eqP; rewrite caph2v cuph2v !vs2hsK eqEsubv; apply/andP; 
  split; last by exact: addvSl.
rewrite subv_add; apply/andP; split=>//; exact: capvSl.
Qed.
Lemma lehEmeet U V : (U `<=` V) = (caph U V == U).
Proof.
rewrite leh2v -(can_eq (@hs2vsK _)) caph2v vs2hsK.
by apply/eqb_iff; rewrite eq_iff; split=>/capv_idPl.
Qed.

#[export]
HB.instance Definition _ :=
  @Order.POrder_isLattice.Build hspace_display {hspace H}
  (@caph H) (@cuph H) caphC cuphC caphA cuphA cuphKI caphKU lehEmeet.
#[export]
HB.instance Definition _ := @Order.hasBottom.Build hspace_display {hspace H} _ (@le0h H).
#[export]
HB.instance Definition _ := @Order.hasTop.Build hspace_display {hspace H} _ (@leh1 H).

Lemma cupOh U : cuph (U^⟂)%HS U = hs1.
Proof.
apply/eqhP=>x; rewrite !memhOE !hsE/=/cplmt.
by rewrite !hsE/= /cplmt addrNK supplfK/= !subrr.
Qed.

Lemma capOh U : caph (U^⟂)%HS U = hs0.
Proof. by apply/hsO_inj; rewrite hsO0 /caph !hsOK cuphC cupOh. Qed.

Lemma wlehO : {homo (@hscmplt H) : U V /~ U `<=` V}.
Proof. by move=>U V; rewrite lehO. Qed.

#[export]
HB.instance Definition _ := TBLattice_isOrthoLattice.Build hspace_display {hspace H} cupOh capOh (@hsOK H) wlehO.

Lemma hs_orthomodular U V : 
  U `<=` V -> cuph U (caph (U^⟂)%HS V) = V.
Proof.
rewrite cuphC caphC -{3}[V]meetx1 -(joinOx U).
rewrite leh2v=>/(vspace_modr (hs2vs U^⟂))/(f_equal (@vs2hs _)).
rewrite addv2h addv2h [in X in X = _ -> _]capv2h [in X in _ = X -> _]capv2h.
move: (@hs2vsK H); set f1 := (@hs2vs H); set f2 := (@vs2hs H).
by move: f1 f2=>f1 f2 P; rewrite !P.
(* unbelievablly slow: rewrite addv2h addv2h !(hs2vsK, capv2h) *)
Qed.

#[export]
HB.instance Definition _ := hasOrthoModular.Build hspace_display {hspace H} hs_orthomodular.

End HspaceOrthoModularLattice.

Module Exports. HB.reexport. End Exports.

End HspaceOrthoModularLattice.

Module Exports.

Export BasicConstruct.
Export HspaceSupport.
Export HspaceOrthoModularLattice.Exports.
(* Canonical hspace_latticeType.
Canonical hspace_bLatticeType.
Canonical hspacebLatticeType.
Canonical hspace_complLatticeType.
Canonical hspace_oComplLatticeType.
Canonical hspace_oModularLatticeType. *)

(* reformulate the theories in HspacePredTheory and HspaceOrthoModularLattice *)
(* replacing the plain operator to lattice operator *)
Section Theory.
Variable (H : chsType).
Implicit Type (U V W: {hspace H}) (x y : H).

Definition leh_lef := leh_lef.
Definition memhE := memhE.
Definition memhP := memhP.
Definition memh_dotE := memh_dotE.
Definition memh_dotP := memh_dotP.
Definition memh_proj := memh_proj.
Definition memh_normE := memh_normE.
Definition memh_normP := memh_normP.
Definition lehP := lehP.
Definition eqhP := eqhP.
Definition mem0h := mem0h.
Definition memhN := memhN.
Definition memhD := memhD.
Definition memhB := memhB.
Definition memhZ := memhZ.
Definition leh_compr := leh_compr. 
Definition leh_compl := leh_compl. 
Definition leh_sub_proj := leh_sub_proj. 
Definition leh_sub_dot := leh_sub_dot. 
Definition leh_norm := leh_norm. 
Definition supph_sub := supph_sub. 

Lemma hs_vec_dec U x : x = U x + (~` U) x.
Proof. exact: hs_vec_dec. Qed.
Lemma memhOE U x : x \in U = ((~` U) x == 0).
Proof. exact: memhOE. Qed.
Lemma memhOP U x : reflect ((~` U) x = 0) (x \in U).
Proof. exact: memhOP. Qed.
Lemma memh_dotOE U x : x \in U = ([< x ; (~` U) x >] == 0).
Proof. exact: memh_dotOE. Qed.
Lemma memh_dotOP U x : reflect ([< x ; (~` U) x >] = 0) (x \in U).
Proof. exact: memh_dotOP. Qed.
Lemma memh_projO U x : (~` U) (U x) = 0.
Proof. exact: memh_projO. Qed.
Lemma memh_normOE U x : x \in U = (`|(~` U) x| == 0).
Proof. exact: memh_normOE. Qed.
Lemma memh_normOP U x : reflect (`|(~` U) x| = 0) (x \in U).
Proof. exact: memh_normOP. Qed.
Lemma lehOP U V : reflect (forall x, (x \in (~` V)) -> (x \in (~` U))) (U `<=` V).
Proof. exact: lehOP. Qed.
Lemma memh1 x : x \in (`1` : {hspace H}).
Proof. exact: memh1. Qed.
Lemma memh0 x : x \in (`0` : {hspace H}) = (x == 0).
Proof. exact: memh0. Qed.

(* here we rewrite the theory from lattice and others *)
Local Notation cap := (@Order.meet _ {hspace H}) (only parsing).
Local Notation cup := (@Order.join _ {hspace H}) (only parsing).
Local Notation cpl := (@ocompl _ {hspace H}) (only parsing).
Lemma lehh U : U `<=` U. Proof. exact: lexx. Qed.
(* ??? why lexx not work for // *)
(* Hint Extern 0 (_ `<=` _) => solve [apply: lehh] : core. *)
(* Hint Resolve lehh : core. *)
Lemma cuphC : commutative cup. Proof. exact: joinC. Qed.
Lemma caphC : commutative cap. Proof. exact: meetC. Qed.
Lemma cuphA : associative cup. Proof. exact: joinA. Qed.
Lemma caphA : associative cap. Proof. exact: meetA. Qed.
Lemma cuphKI V U : U `&` (U `|` V) = U.  Proof. exact: joinKI. Qed.
Lemma caphKU V U : U `|` (U `&` V) = U.  Proof. exact: meetKU. Qed.
Lemma cuphKIC V U : U `&` (V `|` U) = U. Proof. exact: joinKIC. Qed.
Lemma caphKUC V U : U `|` (V `&` U) = U. Proof. exact: meetKUC. Qed.
Lemma caphUK U V : (U `&` V) `|` V = V.  Proof. exact: meetUK. Qed.
Lemma cuphIK U V : (U `|` V) `&` V = V.  Proof. exact: joinIK. Qed.
Lemma caphUKC U V : (V `&` U) `|` V = V. Proof. exact: meetUKC. Qed.
Lemma cuphIKC U V : (V `|` U) `&` V = V. Proof. exact: joinIKC. Qed.
Lemma lehEcap U V : (U `<=` V) = (U `&` V == U). Proof. exact: leEmeet. Qed.
Lemma lehEcup U V : (U `<=` V) = (U `|` V == V). Proof. exact: leEjoin. Qed.

Lemma caphAC : right_commutative cap. Proof. exact: meetAC. Qed.
Lemma caphCA : left_commutative cap.  Proof. exact: meetCA. Qed.
Lemma caphACA : interchange cap cap.  Proof. exact: meetACA. Qed.
Lemma caphh U : U `&` U = U. Proof. exact: meetxx. Qed.
Lemma caphKI V U : U `&` (U `&` V) = U `&` V.  Proof. exact: meetKI. Qed.
Lemma caphIK V U : (U `&` V) `&` V = U `&` V.  Proof. exact: meetIK. Qed.
Lemma caphKIC V U : U `&` (V `&` U) = U `&` V. Proof. exact: meetKIC. Qed.
Lemma caphIKC V U : V `&` U `&` V = U `&` V.   Proof. exact: meetIKC. Qed.
Lemma lehI U V W : (U `<=` V `&` W) = (U `<=` V) && (U `<=` W).
Proof. exact: lexI. Qed.
Lemma lehIxl U V W : V `<=` U -> V `&` W `<=` U. Proof. exact: leIxl. Qed.
Lemma lehIxr U V W : W `<=` U -> V `&` W `<=` U. Proof. exact: leIxr. Qed.
Lemma lehIx2 U V W : (V `<=` U) || (W `<=` U) -> V `&` W `<=` U.
Proof. exact: leIx2. Qed.
Lemma lehIr U V : V `&` U `<=` U. Proof. exact: leIr. Qed.
Lemma lehIl U V : U `&` V `<=` U. Proof. exact: leIl. Qed.
Lemma caph_idPl {U V} : reflect (U `&` V = U) (U `<=` V).
Proof. exact: meet_idPl. Qed.
Lemma caph_idPr {U V} : reflect (V `&` U = U) (U `<=` V).
Proof. exact: meet_idPr. Qed.
Lemma caphl U V : U `<=` V -> U `&` V = U. Proof. exact: meet_l. Qed.
Lemma caphr U V : V `<=` U -> U `&` V = V. Proof. exact: meet_r. Qed.
Lemma lehIidl U V : (U `<=` U `&` V) = (U `<=` V). Proof. exact: leIidl. Qed.
Lemma lehIidr U V : (U `<=` V `&` U) = (U `<=` V). Proof. exact: leIidr. Qed.
Lemma eq_caphl U V : (U `&` V == U) = (U `<=` V). Proof. exact: eq_meetl. Qed.
Lemma eq_caphr U V : (U `&` V == V) = (V `<=` U). Proof. exact: eq_meetr. Qed.
Lemma lehI2 U V W t : U `<=` W -> V `<=` t -> U `&` V `<=` W `&` t.
Proof. exact: leI2. Qed.
Lemma lehI2l U V W : V `<=` W -> U `&` V `<=` U `&` W.
Proof. move=>P1; apply/lehI2=>[|//]; exact: lexx. Qed.
Lemma lehI2r U V W : V `<=` W -> V `&` U `<=` W `&` U.
Proof. rewrite !(caphC _ U); exact: lehI2l. Qed.

Lemma cuphAC : right_commutative cup. Proof. exact: joinAC. Qed.
Lemma cuphCA : left_commutative cup.  Proof. exact: joinCA. Qed.
Lemma cuphACA : interchange cup cup.  Proof. exact: joinACA. Qed.
Lemma cuphh U : U `|` U = U. Proof. exact: joinxx. Qed.
Lemma cuphKU V U : U `|` (U `|` V) = U `|` V.  Proof. exact: joinKU. Qed.
Lemma cuphUK V U : (U `|` V) `|` V = U `|` V.  Proof. exact: joinUK. Qed.
Lemma cuphKUC V U : U `|` (V `|` U) = U `|` V. Proof. exact: joinKUC. Qed.
Lemma cuphUKC V U : V `|` U `|` V = U `|` V.   Proof. exact: joinUKC. Qed.
Lemma leUh U V W : (U `|` V `<=` W) = (U `<=` W) && (V `<=` W).
Proof. exact: leUx. Qed.
Lemma lehxUl U V W : U `<=` V -> U `<=` V `|` W. Proof. exact: lexUl. Qed.
Lemma lehxUr U V W : U `<=` W -> U `<=` V `|` W. Proof. exact: lexUr. Qed.
Lemma lehxU2 U V W : (U `<=` V) || (U `<=` W) -> U `<=` V `|` W.
Proof. exact: lexU2. Qed.
Lemma lehUr U V : U `<=` V `|` U. Proof. exact: leUr. Qed.
Lemma lehUl U V : U `<=` U `|` V. Proof. exact: leUl. Qed.
Lemma cuph_idPr {U V} : reflect (U `|` V = V) (U `<=` V).
Proof. exact: join_idPr. Qed.
Lemma cuph_idPl {U V} : reflect (V `|` U = V) (U `<=` V).
Proof. exact: join_idPl. Qed.
Lemma cuphl U V : V `<=` U -> U `|` V = U. Proof. exact: join_l. Qed.
Lemma cuphr U V : U `<=` V -> U `|` V = V. Proof. exact: join_r. Qed.
Lemma lehUidl U V : (U `|` V `<=` V) = (U `<=` V). Proof. exact: leUidl. Qed.
Lemma lehUidr U V : (V `|` U `<=` V) = (U `<=` V). Proof. exact: leUidr. Qed.
Lemma eq_cuphl U V : (U `|` V == U) = (V `<=` U). Proof. exact: eq_joinl. Qed.
Lemma eq_cuphr U V : (U `|` V == V) = (U `<=` V). Proof. exact: eq_joinr. Qed.
Lemma lehU2 U V W t : U `<=` W -> V `<=` t -> U `|` V `<=` W `|` t.
Proof. exact: leU2. Qed.
Lemma lehU2l U V W : V `<=` W -> U `|` V `<=` U `|` W.
Proof. move=>P1; apply/lehU2=>[|//]; exact: lexx. Qed.
Lemma lehU2r U V W : V `<=` W -> V `|` U `<=` W `|` U.
Proof. rewrite !(cuphC _ U); exact: lehU2l. Qed.

(* Non-distributive lattice theory with `0` & 1*)
Lemma le0h U : `0` `<=` U. Proof. exact: le0x. Qed.
Hint Resolve le0x : core.
Lemma leh0 U : (U `<=` `0`) = (U == `0`). Proof. exact: lex0. Qed.
Lemma lth0 U : (U `<` `0`) = false. Proof. exact: ltx0. Qed.
Lemma lt0h U : (`0` `<` U) = (U != `0`). Proof. exact: lt0x. Qed.
Lemma cap0h : left_zero  `0` cap.  Proof. exact: meet0x. Qed.
Lemma caph0 : right_zero `0` cap.  Proof. exact: meetx0. Qed.
Lemma cup0h : left_id    `0` cup.  Proof. exact: join0x. Qed.
Lemma cuph0 : right_id   `0` cup.  Proof. exact: joinx0. Qed.
Lemma cuph_eq0 U V : (U `|` V == `0`) = (U == `0`) && (V == `0`).
Proof. exact: join_eq0. Qed.

HB.instance Definition _ := bigop.Monoid.isComLaw.Build {hspace H} `0` (@cuph H) cuphA cuphC cup0h.

Lemma leh1 U : U `<=` `1`. Proof. exact: lex1. Qed.
Hint Resolve leh1 : core.
Lemma caph1 : right_id   `1` cap. Proof. exact: meetx1. Qed.
Lemma cap1h : left_id    `1` cap. Proof. exact: meet1x. Qed.
Lemma cuph1 : right_zero `1` cup. Proof. exact: joinx1. Qed.
Lemma cup1h : left_zero  `1` cup. Proof. exact: join1x. Qed.
Lemma le1h U : (`1` `<=` U) = (U == `1`). Proof. exact: le1x. Qed.
Lemma caph_eq1 U V : (U `&` V == `1`) = (U == `1`) && (V == `1`).
Proof. exact: meet_eq1. Qed.

HB.instance Definition _ := bigop.Monoid.isComLaw.Build {hspace H} `1` (@caph H) caphA caphC cap1h.
HB.instance Definition _ := bigop.Monoid.isMulLaw.Build {hspace H} `0` (@caph H) cap0h caph0.
HB.instance Definition _ := bigop.Monoid.isMulLaw.Build {hspace H} `1` (@cuph H) cup1h cuph1.

Section CuphsCaphs.
Implicit Types (I : finType) (T : eqType).

Lemma cuphs_sup_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) (x : T) :
  x \in r -> P x -> F x `<=` \cup_(i <- r | P i) F i.
Proof. exact: joins_sup_seq. Qed.

Lemma cuphs_min_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) (x : T) U :
  x \in r -> P x -> U `<=` F x -> U `<=` \cup_(i <- r | P i) F i.
Proof. exact: joins_min_seq. Qed.

Lemma cuphs_sup I (j : I) (P : {pred I}) (F : I -> {hspace H}) :
  P j -> F j `<=` \cup_(i | P i) F i.
Proof. exact: joins_sup. Qed.

Lemma cuphs_min I (j : I) U (P : {pred I}) (F : I -> {hspace H}) :
  P j -> U `<=` F j -> U `<=` \cup_(i | P i) F i.
Proof. exact: joins_min. Qed.

Lemma cuphs_le J (r : seq J) (P : {pred J}) (F : J -> {hspace H}) U :
  (forall x : J, P x -> F x `<=` U) -> \cup_(i <- r | P i) F i `<=` U.
Proof. by move=> leFm; elim/big_rec: _=>[//|] i x Px xu; rewrite leUx leFm. Qed.

Lemma cuphsP_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) U :
  reflect (forall x : T, x \in r -> P x -> F x `<=` U)
          (\cup_(i <- r | P i) F i `<=` U).
Proof. exact: joinsP_seq. Qed.

Lemma cuphsP I U (P : {pred I}) (F : I -> {hspace H}) :
  reflect (forall i : I, P i -> F i `<=` U) (\cup_(i | P i) F i `<=` U).
Proof. exact: joinsP. Qed.

Lemma le_cuphs I (A B : {set I}) (F : I -> {hspace H}) :
  A \subset B -> \cup_(i in A) F i `<=` \cup_(i in B) F i.
Proof. exact: le_joins. Qed.

Lemma cuphs_setU I (A B : {set I}) (F : I -> {hspace H}) :
  \cup_(i in (A :|: B)) F i = \cup_(i in A) F i `|` \cup_(i in B) F i.
Proof. exact: joins_setU. Qed.

Lemma cuphs_seq I (r : seq I) (F : I -> {hspace H}) :
  \cup_(i <- r) F i = \cup_(i in r) F i.
Proof. exact: joins_seq. Qed.

Lemma caphs_inf I (j : I) (P : {pred I}) (F : I -> {hspace H}) :
   P j -> \cap_(i | P i) F i `<=` F j.
Proof. exact: meets_inf. Qed.

Lemma caphs_max I (j : I) U (P : {pred I}) (F : I -> {hspace H}) :
   P j -> F j `<=` U -> \cap_(i | P i) F i `<=` U.
Proof. exact: meets_max. Qed.

Lemma caphsP I U (P : {pred I}) (F : I -> {hspace H}) :
   reflect (forall i : I, P i -> U `<=` F i) (U `<=` \cap_(i | P i) F i).
Proof. exact: meetsP. Qed.

Lemma caphs_inf_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) (x : T) :
  x \in r -> P x -> \cap_(i <- r | P i) F i `<=` F x.
Proof. exact: meets_inf_seq. Qed.

Lemma caphs_max_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) (x : T) U :
  x \in r -> P x -> F x `<=` U -> \cap_(i <- r | P i) F i `<=` U.
Proof. exact: meets_max_seq. Qed.

Lemma caphsP_seq T (r : seq T) (P : {pred T}) (F : T -> {hspace H}) U :
  reflect (forall x : T, x \in r -> P x -> U `<=` F x)
          (U `<=` \cap_(x <- r | P x) F x).
Proof. exact: meetsP_seq. Qed.

Lemma le_meets I (A B : {set I}) (F : I -> {hspace H}) :
   A \subset B -> \cap_(i in B) F i `<=` \cap_(i in A) F i.
Proof. exact: le_meets. Qed.

Lemma caphs_setU I (A B : {set I}) (F : I -> {hspace H}) :
   \cap_(i in (A :|: B)) F i = \cap_(i in A) F i `&` \cap_(i in B) F i.
Proof. exact: meets_setU. Qed.

Lemma caphs_seq I (r : seq I) (F : I -> {hspace H}) :
   \cap_(i <- r) F i = \cap_(i in r) F i.
Proof. exact: meets_seq. Qed.

End CuphsCaphs.

Lemma leh_cupl U : {homo (cup U) : x y / x `<=` y}.   Proof. exact: le_joinl. Qed.
Lemma leh_cupr U : {homo (cup^~ U) : x y / x `<=` y}. Proof. exact: le_joinr. Qed.
Lemma leh_capl U : {homo (cap U) : x y / x `<=` y}.   Proof. exact: le_meetl. Qed.
Lemma leh_capr U : {homo (cap^~ U) : x y / x `<=` y}. Proof. exact: le_meetr. Qed.
Lemma lth_cupl U : {homo (cup U) : x y / x `<` y >-> x `<=` y}.
Proof. exact: lt_joinl. Qed.
Lemma lth_cupr U : {homo (cup^~ U) : x y / x `<` y >-> x `<=` y}.
Proof. exact: lt_joinr. Qed.
Lemma lth_capl U : {homo (cap U) : x y / x `<` y >-> x `<=` y}.
Proof. exact: lt_meetl. Qed.
Lemma lth_capr U : {homo (cap^~ U) : x y / x `<` y >-> x `<=` y}.
Proof. exact: lt_meetr. Qed.
Lemma cuphOx U : ~` U `|` U = `1`. Proof. exact: joinOx. Qed.
Lemma caphOx U : ~` U `&` U = `0`. Proof. exact: meetOx. Qed.
Lemma cuphxO U : U `|` ~` U = `1`. Proof. exact: joinxO. Qed.
Lemma caphxO U : U `&` ~` U = `0`. Proof. exact: meetxO. Qed.
Lemma hsO1 : ~` `1` = `0` :> {hspace H}. Proof. exact: ocompl1. Qed.
Lemma hsO0 : ~` `0` = `1` :> {hspace H}. Proof. exact: ocompl0. Qed.
Lemma hsOK : involutive cpl.    Proof. exact: ocomplK. Qed.
Lemma hsO_inj : injective cpl. Proof. exact: ocompl_inj. Qed.
Lemma hsO_eq U V : (~` U) == (~` V) = (U == V). Proof. exact: hsO_eq. Qed.
Lemma hsOx_eq U V : (~` U) == V = (U == (~` V)). Proof. exact: hsO_eq_sym. Qed.
Lemma hsxO_eq U V : U == (~` V) = ((~` U) == V). Proof. by rewrite hsOx_eq. Qed.
Lemma wlehO : {homo cpl : a b /~ a `<=` b}. Proof. exact: leOP. Qed.
Lemma lehO U V : (~` U) `<=` (~` V) = (V `<=` U).  Proof. exact: leO. Qed.
Lemma lehOx U V : (~` U) `<=` V = ((~` V) `<=` U). Proof. exact: leOx. Qed.
Lemma lehxO U V : U `<=` (~` V) = (V `<=` (~` U)). Proof. exact: lexO. Qed.
Lemma hsOU U V : ~` (U `|` V) = ~` U `&` ~` V. Proof. exact: ocomplU. Qed.
Lemma hsOI U V : ~` (U `&` V) = ~` U `|` ~` V. Proof. exact: ocomplI. Qed.
Lemma hsUI U V : (U `|` V) = ~` (~` U `&` ~` V). Proof. by rewrite -hsOU hsOK. Qed.
Lemma hsIU U V : (U `&` V) = ~` (~` U `|` ~` V). Proof. by rewrite -hsOI hsOK. Qed.
Lemma lehxO_disj U V : (U `<=` ~` V) -> (U `&` V = `0`). Proof. exact: lexO_disj. Qed.
Lemma hsUOI U V : U `<=` V -> U `|` ((~` U) `&` V) = V. Proof. exact: le_joinIO. Qed.
Lemma hs_ortho U x y : x \in U -> y \in (~` U) -> [< x ; y >] = 0.
Proof. exact: hs_ortho. Qed.
Lemma caphsO I (r : seq I) (P : pred I) (f : I -> {hspace H}) :
  ~` (\cap_(i <- r | P i) f i) = \cup_(i <- r | P i) ~` (f i).
Proof. by elim/big_rec2: _ =>/= [|i d vs _ eqd]; rewrite ?hsO1// -eqd hsOI. Qed.
Lemma cuphsO I (r : seq I) (P : pred I) (f : I -> {hspace H}) :
  ~` (\cup_(i <- r | P i) f i) = \cap_(i <- r | P i) ~` (f i).
Proof. by elim/big_rec2: _ =>/= [|i d vs _ eqd]; rewrite ?hsO0// -eqd hsOU. Qed.

(* basic construct -> lattice operator *)
Definition hs0E : hspace0 H = `0`.
Proof. by []. Qed.
Definition hs1E : hspace1 H = `1`.
Proof. by []. Qed.
Definition hsOE U : U^⟂ = ~` U.
Proof. by []. Qed.
Definition cuphE U V : cuph U V = U `|` V.
Proof. by []. Qed.
Definition caphE U V : caph U V = U `&` V.
Proof. by []. Qed.
Definition hs2lE := (hs0E, hs1E, hsOE, cuphE, caphE).

(* lattice operator -> lfun operator *)
Lemma hs2lf0E : (`0` : {hspace H})%:VF = 0.
Proof. by rewrite -hs0E hsE. Qed.
Lemma hs2lf1E : (`1` : {hspace H})%:VF = \1.
Proof. by rewrite -hs1E hsE. Qed.
Lemma hs2lfOE U : (~` U)%:VF = cplmt U.
Proof. by rewrite -hsOE hsE. Qed.
Lemma cuph2lfE U V : (U `|` V)%:VF = supplf (U%:VF + V%:VF).
Proof. by rewrite -cuphE hsE. Qed.
Lemma caph2lfE U V : (U `&` V)%:VF = cplmt (supplf (cplmt U%:VF + cplmt V%:VF)).
Proof. by rewrite -caphE /caph /cuph !hsE/=hsE. Qed.
Definition hs2lfE := (hs2lf0E, hs2lf1E, hs2lfOE, cuph2lfE, caph2lfE).

Lemma capOh_sub U V : U `<=` V -> 
  ((~` U) `&` V) = supph (V%:VF - U%:VF).
Proof.
move=>/supph_sub P; rewrite -[LHS]hsOK [X in ~` X]ocomplI hsOK; apply/eqhP=>x.
by rewrite memhOE hsOK memhOE hs2lfE supphP P !hsE/= /cplmt opprB !addrA [_ + \1]addrC.
Qed.
Lemma cuph_lub U V W : U `<=` W -> V `<=` W -> U `|` V `<=` W.
Proof. by move=>P1 P2; rewrite leUx P1 P2. Qed.
Lemma caph_glb U V W : W `<=` U -> W `<=` V -> W `<=` U `&` V.
Proof. by move=>P1 P2; rewrite lexI P1 P2. Qed.

(* extra difinition *)
Definition hline (v : H) := supph [> v ; v <].
Definition spanh (F : finType) (v : F -> H) :=
  supph (\sum_i [> v i ; v i <]).
Definition diffh U V := U `&` (~` (U `&` V)).
Definition kerh (G : chsType) (A : 'Hom(H,G)) := ~` (supph A).
Definition cokerh (G : chsType) (A : 'Hom(H,G)) := ~` (cosupph A).

Lemma kerhE (G : chsType) (A : 'Hom(H,G)) : kerh A = ~` (supph A).
Proof. by []. Qed.
Lemma cokerhE (G : chsType) (A : 'Hom(H,G)) : cokerh A = ~` (cosupph A).
Proof. by []. Qed.
Lemma supphE (G : chsType) (A : 'Hom(H,G)) : supph A = ~` (kerh A).
Proof. by rewrite kerhE hsOK. Qed.
Lemma cosupphE (G : chsType) (A : 'Hom(H,G)) : cosupph A = ~` (cokerh A).
Proof. by rewrite cokerhE ocomplK. Qed.

Lemma memh_suppOE (G : chsType) (A : 'Hom(H,G)) x : 
  x \in ~` (supph A) = (A x == 0).
Proof. exact: memh_suppOE. Qed.

Lemma eq_from_hs (G : chsType) U (f g : 'Hom(H,G)) :
  (forall x, x \in U -> f x = g x) -> (forall x, x \in ~` U -> f x = g x)
  -> f = g.
Proof. exact: eq_from_hs. Qed.

Lemma leh_memOP (U V : {hspace H}) : 
  reflect (forall x, V x == 0 -> U x == 0) (U `<=` V).
Proof.
apply/(iffP (lehOP _ _))=>+ x; move=>/(_ x);
by rewrite !memhOE !hsOK=>P1 P2; apply P1.
Qed.

Lemma leh_memP (U V : {hspace H}) : 
  reflect (forall x, U x == x -> V x == x) (U `<=` V).
Proof.
apply/(iffP (lehP _ _))=>+ x; move=>/(_ x);
by rewrite !memhE =>P1 P2; apply P1.
Qed.

Lemma outp_norm_proj (v : H) : `|v|^-2 *: [> v ; v <] \is projlf.
Proof.
apply/projlfP. rewrite adjfZ adj_outp geC0_conj ?invr_ge0// ?exprn_ge0//; split=>//.
case E: (v == 0). by move: E=>/eqP->; rewrite normr0 expr0n/= invr0 scale0r comp_lfun0l.
by rewrite linearZl/= linearZr/= outp_comp dotp_norm !scalerA -mulrA mulVf 
  ?mulr1// expf_eq0/= normr_eq0 E.
Qed.

Lemma hline_def (v : H) : (hline v) = HSType (ProjLf_Build (outp_norm_proj v)).
Proof.
apply/hsO_inj/eqhP=>x; rewrite !memhOE !hsOK supphP !hsE/=.
rewrite lfunE/= outpE [RHS]scaler_eq0. apply/eqb_iff; split.
by move=>->; rewrite orbT. move/orP=>[|//].
by rewrite invr_eq0 expf_eq0/= normr_eq0=>/eqP->; rewrite scaler0.
Qed.

Lemma hlineP (u v : H) : reflect (exists k : C, u = k *: v) (u \in hline v).
Proof.
apply/(iffP idP); rewrite hline_def memhE hsE/= lfunE/= outpE scalerA.
by move=>/eqP P; exists (`|v| ^- 2 * [< v; u >]); rewrite P.
move=>[k Pk]; rewrite Pk dotpZr dotp_norm mulrC -mulrA.
case E: (v == 0). by move/eqP: E=>->; rewrite !scaler0.
by rewrite mulfV ?mulr1// expf_eq0/= normr_eq0 E.
Qed.

(* relation between hspace <-> vspace *)
Lemma vs2hs0 : 0%VS = hs2vs (`0` : {hspace H}).
Proof. exact : vs2hs0. Qed.
Lemma hs2vs0 : (`0` : {hspace H}) = vs2hs 0%VS.
Proof. exact : hs2vs0. Qed.
Lemma vs2hs1 : fullv = hs2vs (`1` : {hspace H}).
Proof. exact : vs2hs1. Qed.
Lemma hs2vs1 : (`1` : {hspace H}) = vs2hs fullv.
Proof. exact : hs2vs1. Qed.
Lemma cuph2v U V : (U `|` V) = vs2hs (hs2vs U + hs2vs V)%VS.
Proof. exact : cuph2v. Qed.
Lemma addv2h (U V : {vspace H}) : (U + V)%VS = hs2vs ((vs2hs U) `|` (vs2hs V)).
Proof. exact : addv2h. Qed.
Lemma caph2v U V : (U `&` V) = vs2hs (hs2vs U :&: hs2vs V)%VS.
Proof. exact : caph2v. Qed.
Lemma capv2h (U V : {vspace H}) : (U :&: V)%VS = hs2vs ((vs2hs U) `&` (vs2hs V)).
Proof. exact: capv2h. Qed.
Lemma caphs2v I (r : seq I) (P : pred I) (f : I -> {hspace H}) :
  \cap_(i <- r | P i) f i = vs2hs (\bigcap_(i <- r | P i) hs2vs (f i))%VS.
Proof.
elim: r=>[|r x]; first by rewrite !big_nil hs2vs1.
by rewrite !big_cons; case: (P r)=>//->; rewrite caph2v vs2hsK.
Qed.
Lemma cuphs2v I (r : seq I) (P : pred I) (f : I -> {hspace H}) :
  \cup_(i <- r | P i) f i = vs2hs (\sum_(i <- r | P i) hs2vs (f i))%VS.
Proof.
elim: r=>[|r x]; first by rewrite !big_nil hs2vs0.
by rewrite !big_cons; case: (P r)=>//->; rewrite cuph2v vs2hsK.
Qed.
Lemma bigcapv2h I (r : seq I) (P : pred I) (f : I -> {vspace H}) :
  (\bigcap_(i <- r | P i) (f i))%VS = hs2vs (\cap_(i <- r | P i) vs2hs (f i)).
Proof. by rewrite caphs2v vs2hsK; under [RHS]eq_bigr do rewrite vs2hsK. Qed.
Lemma sumv2h I (r : seq I) (P : pred I) (f : I -> {vspace H}) :
  (\sum_(i <- r | P i) (f i))%VS = hs2vs (\cup_(i <- r | P i) vs2hs (f i)).
Proof. by rewrite cuphs2v vs2hsK; under [RHS]eq_bigr do rewrite vs2hsK. Qed.
Lemma dimh2v U : \Dim U = \dim (hs2vs U).
Proof.
by rewrite /dimh /dimv !lfrankE  /hs2vs mx2vsK trmx_mul mxrankMfree 
  ?mxrank_tr// row_free_unit unitmx_tr unitmx_inv h2vU_unitmx.
Qed.
Lemma dimv2h (U : {vspace H}) : \dim U = \Dim (vs2hs U).
Proof. by rewrite dimh2v vs2hsK. Qed. 
Lemma hs2vs_eq U V : (U == V) = (hs2vs U == hs2vs V)%VS.
Proof. by rewrite (can_eq (@hs2vsK _)). Qed.
Lemma vs2hs_eq (U V : {vspace H}) : (U == V)%VS = (vs2hs U == vs2hs V).
Proof. by rewrite (can_eq (@vs2hsK _)). Qed.
Lemma hline2v v : hline v = vs2hs (<[v]>)%VS.
Proof.
apply/eqhP=>x; rewrite -memv2h.
by apply/eqb_iff; split=>[/hlineP P|/vlineP P]; [apply/vlineP|apply/hlineP].
Qed.
Lemma vline2h v : (<[v]>)%VS = hs2vs (hline v).
Proof. by apply/vs2hs_inj; rewrite hs2vsK hline2v. Qed.

End Theory.
Arguments eq_from_hs {H G} U.

Ltac simph2v := do 1 ?[ apply/hs2vs_inj | ]; rewrite ?memh2v ?dimh2v ?hs2vs0 
  ?hs2vs1 ?cuph2v ?caph2v ?hline2v ?caphs2v ?cuphs2v ?leh2v ?hs2vs_eq ?vs2hsK.

Ltac simpv2h := do 1 ?[ apply/vs2hs_inj | ]; rewrite ?memv2h ?dimv2h ?vs2hs0 
  ?vs2hs1 ?addv2h ?capv2h ?vline2h ?bigcapv2h ?sumv2h ?subv2h ?vs2hs_eq ?hs2vsK.

Notation "{ : H }" := (`1` : {hspace H}) (only parsing) : hspace_scope.
Notation "<[ v ]>" := (hline v) : hspace_scope.
Notation "<< X >>" := (spanh X) : hspace_scope.
Notation "U `\` V" := (diffh U V) : hspace_scope.

End Exports.

End HspaceOrthoModularLattice.
Export HspaceOrthoModularLattice.Exports.

Section CoHspace.
Implicit Type (H G : chsType).

Lemma ponb_sum_eq0 G (F : finType) (f : 'PONB(F;G)) (l : F -> C) :
  \sum_i l i *: f i = 0 <-> forall i, l i = 0.
Proof. 
split=>[+ i|P]; last by rewrite big1// =>i _; rewrite P scale0r.
move/(f_equal (dotp (f i))).
rewrite dotp_sumr (bigD1 i)//= big1=>[j/negPf nj|];
by rewrite dotpZr onb_dot 1?eq_sym ?nj?mulr0// eqxx mulr1 linear0 addr0.
Qed.

Lemma cosupph_memOE H G (A : 'Hom(H,G)) x : 
  x \in ~` (cosupph A) = (A^A x == 0).
Proof.
rewrite memhOE hsOK; move: (cosupphP A [>x; x<])=>/esym.
rewrite !outp_compl hermf_adjE/= !outp_eq0.
by case: eqP=>// ->; rewrite !linear0 !eqxx.
Qed.

Lemma cosupph_adj H G (A : 'Hom(H,G)) : 
  cosupph (A^A) = supph A.
Proof.
by apply/hsO_inj/eqhP=>x; rewrite cosupph_memOE memh_suppOE adjfK.
Qed.

Lemma supph_adj H G (A : 'Hom(H,G)) : 
  supph (A^A) = cosupph A.
Proof. by rewrite -cosupph_adj adjfK. Qed.

Lemma cosupplf_adj H G (A : 'Hom(H,G)) : 
  cosupplf A^A = supplf A.
Proof. by apply/lfunP=>x; move: (cosupph_adj A)=>/hspaceP/(_ x); rewrite !hsE/=. Qed.

Lemma supplf_adj H G (A : 'Hom(H,G)) : 
  supplf A^A = cosupplf A.
Proof. by rewrite -cosupplf_adj adjfK. Qed.

Lemma memh_suppP H G (A : 'Hom(H,G)) x : 
  reflect (exists y, x = A^A y) (x \in supph A).
Proof.
apply/(iffP idP)=>[|[y Py]].
rewrite memhE hsE/= -cosupplf_adj /cosupplf lfunE/==>/eqP P1.
exists ((pinvlf A^A)^A x); by rewrite P1.
by rewrite memhE Py -comp_lfunE hsE/= -cosupplf_adj cosupplfv.
Qed.

Lemma memh_cosuppP H G (A : 'Hom(H,G)) x : 
  reflect (exists y, x = A y) (x \in cosupph A).
Proof. by rewrite -supph_adj; apply/(iffP (memh_suppP _ _)); rewrite adjfK. Qed.

Lemma kerh_adj H G (A : 'Hom(H,G)) : 
  kerh A^A = cokerh A.
Proof. by rewrite /kerh supph_adj. Qed.

Lemma cokerh_adj H G (A : 'Hom(H,G)) :
  cokerh A^A = kerh A.
Proof. by rewrite -kerh_adj adjfK. Qed.

Lemma memh_kerE H G (A : 'Hom(H,G)) x : 
  x \in kerh A = (A x == 0).
Proof. exact: memh_suppOE. Qed.

Lemma memh_kerCP H G (A : 'Hom(H,G)) x : 
  reflect (exists y, x = A^A y) (x \in ~` kerh A).
Proof. rewrite /kerh hsOK; exact: memh_suppP. Qed.

Lemma memh_cokerOP H G (A : 'Hom(H,G)) x : 
  reflect (exists y, x = A y) (x \in ~` cokerh A).
Proof. rewrite /cokerh hsOK; exact: memh_cosuppP. Qed.

Lemma cosupph_id H (U : {hspace H}) : cosupph U = U.
Proof. by rewrite -supph_adj hermf_adjE/= supph_id. Qed.

Lemma kerhO H (U : {hspace H}) : kerh U = ~` U.
Proof. by rewrite /kerh supph_id. Qed.
Lemma kerhK H (U : {hspace H}) : kerh (kerh U) = U.
Proof. by rewrite !kerhO hsOK. Qed.
Lemma cokerhO H (U : {hspace H}) : cokerh U = ~` U. 
Proof. by rewrite /cokerh cosupph_id. Qed.
Lemma cokerhK H (U : {hspace H}) : cokerh (cokerh U) = U.
Proof. by rewrite !cokerhO hsOK. Qed.

Lemma supph1 H : supph (\1 : 'End(H)) = `1`.
Proof.
apply/le_anti; rewrite leh1/= -lehO; apply/lehP=>v.
rewrite -kerhE memh_kerE lfunE/==>/eqP->; exact: mem0h.
Qed.

Lemma supph0 H : supph (0 : 'End(H)) = `0`.
Proof.
apply/le_anti; rewrite le0h andbT -lehO; apply/lehP=>v.
by rewrite -kerhE memh_kerE lfunE.
Qed.

Lemma kerh1 H : kerh (\1 : 'End(H)) = `0`.
Proof. by rewrite kerhE supph1 hsO1. Qed.

Lemma kerh0 H : kerh (0 : 'End(H)) = `1`.
Proof. by rewrite kerhE supph0 hsO0. Qed.

End CoHspace.

Section Decomposition.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

Lemma supph_sumoutp (G : chsType) (F : finType) (l : F -> C) 
  (f : 'PONB(F;H)) (g : 'PONB(F;G)) :
  supph (sumoutp l f g) = supph (sumoutp (fun i=>(l i != 0)%:R) f f).
Proof.
apply/hsO_inj/eqhP=>x; rewrite !memh_suppOE.
rewrite !sumoutpE !sum_lfunE; under eq_bigr do rewrite lfunE/= outpE scalerA.
under [in RHS]eq_bigr do rewrite lfunE/= outpE scalerA.
apply/eqb_iff; rewrite !eq_iff !ponb_sum_eq0; split=>P i; move: (P i);
case: eqP=>[->|/eqP/negPf P1]; rewrite ?mul0r// mul1r.
by move=>/eqP; rewrite mulf_eq0 P1/==>/eqP.
by move=>->; rewrite mulr0.
Qed.

Lemma lesupph_sumoutp (G : chsType) (F : finType) (l : F -> C) 
  (f : F -> H) (g : F -> G) :
  supph (sumoutp l f g) `<=` supph (sumoutp (fun=>1) f f).
Proof.
apply/leh_memOP=>x; rewrite !supphP sumoutpE=>/eqP/(f_equal (dotp x))/eqP.
rewrite sum_lfunE dotp_sumr linear0.
under eq_bigr do rewrite scale1r outpE dotpZr -conj_dotp -normCKC.
rewrite psumr_eq0=>[i _|]. by rewrite exprn_ge0.
rewrite -big_all big_andE=>/forallP/= P.
have P1: forall i, [< f i ; x >] = 0 by move=>i; move: (P i); 
  rewrite -conj_dotp norm_conjC expf_eq0/= normr_eq0=>/eqP.
apply/eqP; rewrite sumoutpE sum_lfunE big1// =>i _.
by rewrite lfunE/= outpE P1 scale0r scaler0.
Qed.

Lemma dim_supp_sumoutp (F : finType) (f : 'PONB(F;H)) :
  \Dim (supph (sumoutp (fun=>1) f f)) = #|F|.
Proof.
by rewrite supph_rank sumoutp_rank_eq// =>i; rewrite oner_eq0.
Qed.

End Decomposition.

(* Spectral vectors and outer-product decompositions are supplied by lfpred. *)
Section SpectralHspace.
Variable (H : chsType).

Lemma supph_eigenE (U : 'FH(H)) :
  (supph U)%:VF = sumoutp (fun=>1) (eigvec U) (eigvec U).
Proof.
rewrite {1}eigE_herm supph_sumoutp/=.
suff P: (fun i : 'I_(\Rank U) => (eigval U i != 0)%:R) =1 (fun=>1 : C).
  by rewrite (sumoutp_eq _ _ P) (ProjLf_BuildE (sumoutp_proj (eigvec U))) supph_projK hsE.
by move=>i; rewrite (eigval_neq0P (hermlf_normal (is_hermlf U))).
Qed.

Definition heigen (U : {hspace H}) : 'I_(\Dim U) -> H := (eigvec U).
HB.instance Definition _ U := PONB.on (@heigen U).
HB.instance Definition _ U i := NormalState.on (@heigen U i).

Lemma heigenE (U : {hspace H}) :
  U%:VF = sumoutp (fun=>1) (@heigen U) (@heigen U).
Proof. exact: eigE_proj. Qed.

Lemma hspacelfP (A B : {hspace H}) : A%:VF = B <-> A = B.
Proof. by split=>[/lfunP|/hspaceP] P; [apply/hspaceP=>i|apply/lfunP=>i]. Qed.

Lemma sumoutp_hsO (U : {hspace H}) :
  (~` U) = supph (sumoutp (fun=>1) (ponb_compl (@heigen U))
  (ponb_compl (@heigen U))).
Proof.
apply/hspacelfP; rewrite (ProjLf_BuildE (sumoutp_proj (ponb_compl (@heigen U))))
  supph_projK hs2lfE hsE/= /cplmt.
move: (sumoutp_compl (@heigen U))=>/esym/eqP; rewrite addrC -subr_eq=>/eqP<-.
by rewrite {1}eigE_proj.
Qed.

End SpectralHspace.

Section CopyVspace.
Variable (H : chsType).
Implicit Type (U V W : {hspace H}).

Lemma lehPn {U V} : reflect (exists2 u, u \in U & u \notin V) (~~ (U `<=` V)).
Proof. 
by rewrite leh2v; apply/(iffP (@subvPn _ _ _ _)); 
move=>[u P1 P2]; exists u; rewrite ?memh2v// -memh2v.
Qed.

(* Picking a non-zero vector in a subspace. *)
(* Lemma memv_pick U : vpick U \in U. Proof. by rewrite mem_r2v nz_row_sub. Qed.

Lemma vpick0 U : (vpick U == 0) = (U == 0%VS).
Proof. by  rewrite -memv0 mem_r2v -subv0 /subV vs2mx0 !submx0 nz_row_eq0. Qed. *)

(* Sum of subspaces. *)
Lemma memhU u v U V : u \in U -> v \in V -> u + v \in U `|` V.
Proof. simph2v; exact: memv_add. Qed.
Lemma memhUP {w U V} :
  reflect (exists2 u, u \in U & exists2 v, v \in V & w = u + v)
          (w \in U `|` V).
Proof.
simph2v; apply/(iffP (memv_addP)); move=>[u Pu[v Pv Puv]]; 
by (exists u; last exists v); simph2v=>//; simpv2h=>//.
Qed.

Lemma memh_cupl I r (P : pred I) vs U :
  (forall i, P i -> vs i \in U) -> \sum_(i <- r | P i) vs i \in U.
Proof. by simph2v=>P1; apply/memv_suml=>i/P1; simph2v. Qed.

Lemma memh_cupr I (r : seq I) (P : pred I) (vs : I -> H) (Us : I -> {hspace H}) :
    (forall i, P i -> vs i \in Us i) ->
  \sum_(i <- r | P i) vs i \in (\cup_(i <- r | P i) Us i).
Proof.
move=>Uv; elim: r=>[|r x IH]; first by rewrite !big_nil mem0h.
by rewrite !big_cons; case E: (P r)=>//; apply/memhU=>//; apply Uv.
Qed.

Lemma memh_cupP (I : finType) {P : pred I} {Us : I -> {hspace H}} {v} : 
  reflect (exists2 vs, forall i, P i ->  vs i \in Us i
                     & v = \sum_(i | P i) vs i)
          (v \in \cup_(i | P i) Us i).
Proof.
rewrite memh2v cuphs2v vs2hsK; apply/(iffP memv_sumP); 
by move=>[vs P1 P2]; exists vs=>[i/P1|//]; simph2v.
Qed.

Lemma memhI w U V : (w \in U `&` V) = (w \in U) && (w \in V).
Proof. simph2v; exact: memv_cap. Qed.

Lemma memhIP {w U V} : reflect (w \in U /\ w \in V) (w \in U `&` V).
Proof. simph2v; exact: memv_capP. Qed.

Lemma memh_cap I (r : seq I) (P : pred I) (f : I -> {hspace H}) v :
  (forall i, P i -> v \in f i) -> (v \in \cap_(i <- r | P i) f i).
Proof.
move=>H1; elim: r=>[|a r]; first by rewrite big_nil memh1.
by rewrite big_cons=>H2; case E: (P a)=>//; rewrite memhI H2 H1.
Qed.

Lemma memh_capP (I : finType) (P : pred I) (f : I -> {hspace H}) v :
  reflect (forall i, P i -> v \in f i) (v \in \cap_(i | P i) f i).
Proof.
apply/(iffP idP); last by apply/memh_cap.
by move=>+ i Pi; apply/lehP/caphs_inf.
Qed.

Lemma hs_modl U V W : U `<=` W -> U `|` (V `&` W) = (U `|` V) `&` W.
Proof. simph2v=>P; f_equal; exact: vspace_modl. Qed.

Lemma hs_modr  U V W : W `<=` U -> (U `&` V) `|` W = U `&` (V `|` W).
Proof. by rewrite -!(cuphC W) !(caphC U); apply: hs_modl. Qed.

Lemma diffhE U V : U `\` V =  U `&` (~` (U `&` V)). Proof. by []. Qed.
Lemma leBh U V : U `\` V `<=` U. Proof. exact: lehIl. Qed.
Lemma caphDx U V : (U `\` V) `&` V = `0`.
Proof. by rewrite diffhE caphAC caphxO. Qed.
Lemma caphxD U V : V `&` (U `\` V) = `0`.
Proof. by rewrite caphC caphDx. Qed.
Lemma cuphDI U V : (U `\` V) `|` (U `&` V) = U.
Proof. by rewrite diffhE cuphC [_ `&` ~` _]caphC hsUOI ?lehIl. Qed.
Lemma cuphID U V : (U `&` V) `|` (U `\` V) = U.
Proof. by rewrite cuphC cuphDI. Qed.
Lemma cuphDx U V : (U `\` V) `|` V = U `|` V.
Proof. by rewrite -{2}(cuphDI U V) -cuphA caphUK. Qed.
Lemma cuphxD U V : V `|` (U `\` V) = V `|` U.
Proof. by rewrite !(cuphC V) cuphDx. Qed.

(* Subspace dimension. *)
Lemma dimh0 : \Dim (`0` : {hspace H}) = 0%N.
Proof. by rewrite /dimh hs2lfE ranklf0. Qed.
Lemma dimh1 : \Dim (`1` : {hspace H}) = dim H.
Proof. by rewrite /dimh hs2lfE ranklf1. Qed.
Lemma dimhO (U : {hspace H}) : \Dim (~` U) = (\Dim {:H} - \Dim U)%N.
Proof. by rewrite sumoutp_hsO dim_supp_sumoutp !card_ord dimh1. Qed.
Lemma dimh_le U V : U `<=` V -> (\Dim U <= \Dim V)%N.
Proof. by rewrite leh_compr /dimh=>/eqP<-; exact: ranklfM_maxl. Qed.
Lemma dimhIl U V : (\Dim (U `&` V) <= \Dim U)%N.
Proof. apply/dimh_le; exact: leIl. Qed.
Lemma dimhIr U V : (\Dim (U `&` V) <= \Dim V)%N. 
Proof. apply/dimh_le; exact: leIr. Qed.
Lemma dimhUl U V : (\Dim U <= \Dim (U `|` V))%N.
Proof. apply/dimh_le; exact: leUl. Qed.
Lemma dimhUr U V : (\Dim V <= \Dim (U `|` V))%N.
Proof. apply/dimh_le; exact: leUr. Qed.

Lemma dimh_eq0 U :  (\Dim U == 0%N) = (U == `0`).
Proof. simph2v; exact: dimv_eq0. Qed.
Lemma dim_hline (v : H) : \Dim <[v]> = (v != 0).
Proof. simph2v; exact: dim_vline. Qed.
Lemma dimh_leqif_sup U V : U `<=` V -> (\Dim U <= \Dim V ?= iff (V `<=` U))%N.
Proof. simph2v; exact: dimv_leqif_sup. Qed.
Lemma dimh_leqif_eq U V : U `<=` V -> (\Dim U <= \Dim V ?= iff (U == V))%N.
Proof. simph2v; exact: dimv_leqif_eq. Qed.
Lemma eqhEdim U V : (U == V) = (U `<=` V) && (\Dim V <= \Dim U)%N.
Proof. simph2v; exact: eqEdim. Qed.
Lemma dimhUI U V : (\Dim (U `|` V) + \Dim (U `&` V) = \Dim U + \Dim V)%N.
Proof. simph2v; exact: dimv_sum_cap. Qed.
Lemma dimhU_disjoint U V :
  U `&` V = `0` -> \Dim (U `|` V) = (\Dim U + \Dim V)%N.
Proof. simph2v=>/vs2hs_inj; exact: dimv_disjoint_sum. Qed.
Lemma dimhID U V : (\Dim (U `&` V) + \Dim (U `\` V))%N = \Dim U.
Proof.
rewrite -[in RHS](cuphID U V) dimhU_disjoint//.
by rewrite diffhE caphC -caphA caphOx caph0.
Qed.
Lemma dimhDI U V : (\Dim (U `\` V) + \Dim (U `&` V))%N = \Dim U.
Proof. by rewrite addnC dimhID. Qed.
Lemma dimhU_leqif U V :
  (\Dim (U `|` V) <= \Dim U + \Dim V ?= iff (U `&` V `<=` `0`))%N.
Proof. simph2v; exact: dimv_add_leqif. Qed.
Lemma hsD_eq0 U V : (U `\` V == `0`) = (U `<=` V).
Proof.
rewrite -dimh_eq0 -(eqn_add2l (\Dim (U `&` V))) addn0 dimhID eq_sym.
by rewrite (dimh_leqif_eq (lehIl _ _)) eq_caphl.
Qed.
Lemma dimv_leq_sum I r (P : pred I) (Us : I -> {hspace H}) : 
  (\Dim (\cup_(i <- r | P i) Us i) <= \sum_(i <- r | P i) \Dim (Us i))%N.
Proof.
elim/big_rec2: _ =>/= [|i d vs _ le_vs_d]; first by rewrite dimh0.
by apply: (leq_trans (dimhU_leqif _ _)); rewrite leq_add2l.
Qed.

End CopyVspace.

(* basis, onbasis *)

(* ?? split part to orthomodular lattice ?? *)
(* orthogonal between vector & space , space & space , vector & vector *)
(* commutative , lattice commute <-> projection commute *)
Section ProjectionLattice.
Variable (H : chsType).
End ProjectionLattice.

Section Extra.
Variable (H : chsType).
Implicit Type (u v : H) (U V : {hspace H}).

(* norm and dot compared to 1 *)
(* Lemma hnorm_le1 v : `|v| <= 1 = ([< v ; v >] <= 1).
Proof. by rewrite dotp_norm -{2}(expr1n _ 2%N) ler_pXn2r// nnegrE. Qed.
Lemma hnorm_eq1 v : `|v| == 1 = ([<v ; v>] == 1).
Proof. by rewrite dotp_norm -{2}(expr1n _ 2%N) eqrXn2//. Qed. *)

Lemma memh_line v : v \in <[v]>.
Proof. by apply/hlineP; exists 1; rewrite scale1r. Qed.
Lemma memhZ_line (c : C) v : c *: v \in <[v]>.
Proof. by apply/memhZ/memh_line. Qed.
Lemma memhE_line v U : (v \in U) = (<[v]> `<=` U).
Proof. by simph2v; exact: memvE. Qed.
Lemma hline0 : <[0:H]> = `0`.
Proof. by rewrite hline_def; apply/hspacelfP; rewrite !hsE/= outp0 scaler0. Qed.

Lemma lef_hline v : `|v| <= 1 -> [> v ; v <] ⊑ <[v]>.
Proof.
case E: (v == 0); first by move: E=>/eqP-> _; rewrite outp0 psdf_ge0.
by move=>lv; rewrite hline_def hsE/= lev_pescale// ?outp_ge0// 
  invf_ge1 ?exprn_ile1// exprn_gt0// normr_gt0 E.
Qed.

Lemma lef_outp v U : `|v| <= 1 -> v \in U -> [> v ; v <] ⊑ U.
Proof. move=>/lef_hline; rewrite memhE_line leh_lef; exact: le_trans. Qed.

Lemma hlineD u v : <[u + v]> `<=` <[u]> `|` <[v]>.
Proof. by apply/lehP=>x; move=>/hlineP[k ->]; rewrite scalerDr; apply/memhU; apply/memhZ_line. Qed.
Lemma hlineD_sup u v U : u \in U -> v \in U -> <[u + v]> `<=` U.
Proof. by rewrite -memhE_line; exact: memhD. Qed.
Lemma hlineE u : <[u]> = supph [>u ; u<].
Proof. by []. Qed.
Lemma supphZ (c : C) (A : 'End(H)) : c != 0 -> supph (c *: A) = supph A.
Proof.
by move=>/negPf P; apply/hsO_inj/eqhP=>x; apply/eqb_iff; 
rewrite !memh_suppOE lfunE/= scaler_eq0 P.
Qed.
Lemma hlineZ (c : C) u : c != 0 -> <[c *: u]> = <[u]>.
Proof. 
by move=>P; rewrite !hlineE outpZl outpZr scalerA -normCK; 
  apply/supphZ; rewrite expf_eq0/= normr_eq0.
Qed.
Lemma hline_sum_seq I (r : seq I) (P : pred I) (f : I -> H) U : 
  (forall i, P i -> f i \in U) -> <[\sum_(i <- r | P i) f i]> `<=` U.
Proof.
move=>P1; elim/big_rec : _=>[|x v Px IH]; first by rewrite hline0 le0h.
apply/hlineD_sup. by apply P1. by rewrite memhE_line.
Qed.
Lemma hline_sum (I : finType) (P : pred I) (f : I -> H) U : 
  (forall i, P i -> f i \in U) -> <[\sum_(i | P i) f i]> `<=` U.
Proof. exact: hline_sum_seq. Qed.
Lemma projf_comp_eq0 (U V : 'FP(H)) : U \o V == 0 = (V \o U == 0).
Proof. by rewrite -(inj_eq (@adjf_inj _ _)) linear0 adjf_comp !hermf_adjE/=. Qed.
Lemma projf_comp_eq0P (U V : 'FP(H)) : U \o V = 0 -> (V \o U = 0).
Proof. by move=>/eqP; rewrite projf_comp_eq0=>/eqP. Qed.

Lemma suppU_comp0 (U V : 'FP(H)) : U \o V = 0 -> 
  (supph U `|` supph V)%:VF = U%:VF + V%:VF.
Proof.
move=>P1; have P2: U%:VF + V%:VF \is projlf.
by apply/projlfP; rewrite adjfD !hermf_adjE/= linearDl/= 
  !linearDr/= P1 !projf_idem projf_comp_eq0P// addr0 add0r.
by rewrite hsE/= !supph_projK !hsE (supplfK (ProjLf_Build P2)).
Qed.

Lemma memhUl U V u : u \in U -> u \in U `|` V.
Proof. apply/lehP/lehUl. Qed.
Lemma memhUr U V u : u \in V -> u \in U `|` V.
Proof. apply/lehP/lehUr. Qed.
Lemma memhIl U V u : u \in U `&` V -> u \in U.
Proof. apply/lehP/lehIl. Qed.
Lemma memhIr U V u : u \in U `&` V -> u \in V.
Proof. apply/lehP/lehIr. Qed.

End Extra.

Local Close Scope set_scope.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.

HB.lock
Definition formh U V (u : 'FI(U,V)) (h : {hspace U}) := HSType (formlf u h).

Lemma formh_comp U V W (f1 : 'FI(U,V)) (f2 : 'FI(W,U)) A :
  formh f1 (formh f2 A) = formh (f1 \o f2) A.
Proof.
rewrite formh.unlock; apply/eq_hs/lfunP.
by rewrite -formlf_comp/= hsE formlf_comp.
Qed.

Lemma hseqP U (A B : {hspace U}) :
  reflect (forall x, (x \in A) = (x \in B)) (A == B).
Proof.
apply /(iffP eqP) =>[->//|H].
apply /le_anti /andP; split; apply /lehP =>x; by rewrite H.
Qed.

Lemma psdf_dot_eq0P (U : chsType) (f: 'F+(U)) x :
  [< x; f x >] = 0 -> f x = 0.
Proof.
rewrite eigE_herm  sumoutpE sum_lfunE linear_sum/==> P1.
rewrite big1// =>i _.
suff: [< x; (lfpred.eigval f i *: [> lfpred.eigvec f i; lfpred.eigvec f i <]) x >] = 0.
rewrite lfunE dotpZr/= outpE=>/eqP; rewrite mulf_eq0=>/orP[].
by move=>/eqP->; rewrite scale0r.
by rewrite dotpZr -conj_dotp -normCKC expf_eq0/= normr_eq0=>/eqP->;
  rewrite conjC0 scale0r scaler0.
apply: (psumr_eq0P _ P1)=>//= j _; rewrite lfunE dotpZr mulr_ge0//.
apply/ltW/eigval_psdf.
by rewrite /= outpE dotpZr -conj_dotp -normCKC exprn_ge0.
Qed.

Lemma psdf_dot_eq0E U (f: 'F+(U)) x : [< x; f x >] == 0 = (f x == 0).
Proof.
by apply/eqb_iff;
split=>[/eqP/psdf_dot_eq0P->//|/eqP->]; rewrite linear0.
Qed.

Section formh_extra.
Variable (U V : chsType).

Lemma formhE (u : 'FI(U,V)) (h : {hspace U}) :
  formh u h = formlf u h :> 'End(V).
Proof. by rewrite formh.unlock hsE. Qed.
Lemma memh_form (u : 'FGI(U,V)) (h : {hspace U}) (v : V) :
  (v \in formh u h) = (u^A v \in h).
Proof.
by rewrite !memhE formhE/= -(inj_eq (isof_inj (u := u^A)))
  formlf.unlock -!comp_lfunE !comp_lfunA isofE comp_lfun1l.
Qed.
Lemma memh_formV (u : 'FI(U,V)) (h : {hspace U}) (v : U) :
  (v \in h) = (u v \in formh u h).
Proof.
by rewrite !memhE formhE/= formlf.unlock 
  -comp_lfunE isofK lfunE/= (inj_eq isof_inj).
Qed.
Lemma formh0 (u : 'FI(U,V)) : formh u `0` = `0`.
Proof.
by apply/hspacelfP; rewrite formh.unlock
  !hsE/= !hsE formlf.unlock comp_lfun0r comp_lfun0l.
Qed.
Lemma formhO (u : 'FGI(U,V)) (h : {hspace U}) :
  formh u (~` h) = ~` (formh u h).
Proof.
by apply/eqP/hseqP=>x;
rewrite memh_form !memhOE !ocomplK formh.unlock !hsE/= 
formlf.unlock/= -(inj_eq (isof_inj (u := u))) !lfunE/= lfunE/= linear0.
Qed.
Lemma formh1 (u : 'FGI(U,V)) : formh u `1` = `1`.
Proof. by rewrite -ocompl0 formhO formh0 ocompl0. Qed.
Lemma formhI (u : 'FGI(U,V)) (h1 h2 : {hspace U}) :
  formh u (h1 `&` h2) = formh u h1 `&` formh u h2.
Proof. by apply/eqP/hseqP=>x; rewrite memh_form !memhI !memh_form. Qed.
Lemma formhU (u : 'FGI(U,V)) (h1 h2 : {hspace U}) :
  formh u (h1 `|` h2) = formh u h1 `|` formh u h2.
Proof. by apply/ocompl_inj; rewrite -formhO !ocomplU formhI !formhO. Qed.
Lemma formhJ (u : 'FGI(U,V)) (h1 h2 : {hspace U}) :
  formh u (h1 `&&` h2) = (formh u h1 `&&` formh u h2).
Proof. by rewrite /sasaki_projection formhI formhU formhO. Qed.
Lemma formhH (u : 'FGI(U,V)) (h1 h2 : {hspace U}) :
  formh u (h1 `=>` h2) = (formh u h1 `=>` formh u h2).
Proof. by rewrite /sasaki_hook formhU formhI formhO. Qed.

Lemma formh_le (u : 'FGI(U,V)) P Q :
  formh u P `<=` formh u Q = (P `<=` Q).
Proof.
apply/eqb_iff; split=>/lehP H; apply/lehP=>v.
by move: (H (u v)); rewrite -!memh_formV.
by rewrite !memh_form; apply: H.
Qed.

End formh_extra.

Section hspace_extra.
Variable (U : chsType).

Lemma eigvec_mem (Q : 'FH(U)) i : 
  @lfpred.eigvec _ Q i \in supph Q.
Proof.
apply/memhP; rewrite supph_eigenE sumoutpE sum_lfunE (bigD1 i)//= big1.
by move=>j /negPf nji; rewrite scale1r outpE onb_dot nji scale0r.
by rewrite scale1r outpE onb_dot eqxx scale1r addr0.
Qed.

Lemma heigen_mem (Q : {hspace U}) i : 
  @heigen _ Q i \in Q.
Proof. rewrite -{2}[Q]supph_id; exact: eigvec_mem. Qed.

Lemma supph_le_trlf0P (A : 'End(U)) (Q : {hspace U}) : 
  supph A `<=` Q -> (\Tr (A \o ~` Q) = 0).
Proof.
rewrite -lehO -kerhE => P.
rewrite heigenE sumoutpE linear_sumr linear_sum/= big1// =>i _.
rewrite scale1r outp_compr.
move: P=>/lehP/(_ _ (heigen_mem i)); rewrite memh_kerE=>/eqP->.
by rewrite out0p linear0.
Qed.

Lemma supph_eigenU (A : 'FH(U)) : 
  supph A = \cup_i <[(@lfpred.eigvec _ A i)]>.
Proof.
apply/le_anti/andP; split; apply/lehP=>x.
  rewrite memhE supph_eigenE sumoutpE=>/eqP P; apply/memh_cupP=>/=.
  exists (fun i=> [> lfpred.eigvec A i; lfpred.eigvec A i <] x).
    by move=>i _; rewrite outpE memhZ// memh_line.
    by rewrite -{1}P sum_lfunE; apply eq_bigr=>i _; rewrite scale1r.
move=>/memh_cupP/=[f Pf] ->.
apply/memh_cupl=>i _; move: (Pf i is_true_true).
by apply/lehP; rewrite -memhE_line eigvec_mem.
Qed.

Lemma supph_leP (A : 'FH(U)) (Q : {hspace U}) :
  (forall i, @lfpred.eigvec _ A i \in Q) -> supph A `<=` Q.
Proof.
move=>P; rewrite supph_eigenU; apply/cuphsP=>/=i _.
by rewrite -memhE_line.
Qed.

Lemma supph_trlf0_le (A : 'F+) (Q : {hspace U}) :
  (\Tr (A \o ~` Q) = 0) -> supph A `<=` Q.
Proof.
move=>P; apply/supph_leP=>i; move: P=>/eqP;
rewrite [in X in X -> _](eigE_herm A) 
  sumoutpE linear_sumlz/= linear_sum/=.
under eq_bigr do rewrite linearZl linearZ/= outp_compl outp_trlf adj_dotEl.
rewrite psumr_eq0.
  move=>/=j _; rewrite mulr_ge0//. apply/ltW/eigval_psdf.
  apply/psdlfP/is_psdlf.
move=>/allP/(_ i)/=; rewrite mem_index_enum=>/(_ is_true_true).
by rewrite mulf_eq0 (eigval_eq0P (psdlf_normal (is_psdlf A)))/==>/eqP/psdf_dot_eq0P/eqP; rewrite memhOE.
Qed.

Lemma supp_le_trlfE (A : 'F+) (Q : {hspace U}) :
  (\Tr (A \o ~` Q) == 0) = (supph A `<=` Q).
Proof.
by apply/eqb_iff;
split=>[/eqP/supph_trlf0_le|/supph_le_trlf0P/eqP].
Qed.

Lemma obslf_le_supph (A : 'FO(U)) :
  A%:VF <= supph A.
Proof.
rewrite supph_eigenE [X in X <= _](eigE_herm A) 
  !sumoutpE lev_sum //= =>i _.
apply/lev_pscale2; last by [].
by have /andP[P _] := @eigval_obsf U A i; exact: ltW P.
by apply/psdf_ge0.
by move: (@eigval_obsf U A i)=>/andP[].
Qed.

(* extract subspace from a addcolsed and zclosed predicate *)
Definition Pclosed (s : set U) :=
  0 \in s /\ 
    forall c : C, forall x y : U, x \in s -> y \in s -> c *: x + y \in s.

Lemma Pclosed0 (s : set U) (H : Pclosed s) : (s `\ 0 =set0)%classic -> 
  forall x : U, x \in s = (x \in (`0` : {hspace U})).
Proof.
move=>P x; rewrite memh0.
apply/eqb_iff; split; last first.
by move=>/eqP->; case: H.
case: H=> + _. rewrite !inE=>P0.
move: (setD1K P0)=><-.
rewrite P/==>[[->//|//]].
Qed.

Definition updim (s : set U) n := 
  exists P : {hspace U}, (\Dim P <= n)%N /\ forall x, x \in s -> x \in P.

Lemma updim_dimU (s : set U) : updim s (dim U).
Proof.
exists `1`; split; first by rewrite dimh1.
by move=>x _; rewrite memh1.
Qed.

Definition Pdiff (s : set U) (x : U) :=
  [set y | (y \in s) /\ [< y ; x >] = 0]%classic.
Definition Pjoin (s : set U) (x : U) :=
  [set y | exists z, (z \in s /\ exists c, y = c *: x + z)]%classic.

Lemma Pclosed_diff (s : set U) (x : U) :
  Pclosed s -> Pclosed (Pdiff s x).
Proof.
move=>[] Ps0 Ps; split.
by rewrite inE /Pdiff/= Ps0 dot0p.
move=>c x1 x2; rewrite !inE /Pdiff/==>[[P11 P12] [P21 P22]].
split. by apply/Ps.
by rewrite dotpPl P12 P22 mulr0 addr0.
Qed.

Lemma Pclosed_diff_eq (s : set U) (x : U) :
  x \in s -> Pclosed s -> Pjoin (Pdiff s x) x = s.
Proof.
move=>Px []Ps0 Ps; apply/eq_set=>y; apply/propeqP; split.
move=>[z]; rewrite inE/Pdiff/==>[[[Pz1 Pz2]][c ->]].
by rewrite -in_setE; apply/Ps.
rewrite -in_setE=>Py.
pose c := [< x ; y >] * (([<x ; x >]^-1)^*)%R.
exists ((-c) *: x + y); split; last first.
by exists c; rewrite addrA -scalerDl subrr scale0r add0r.
rewrite inE /Pdiff /=; split; first by apply/Ps.
rewrite /c dotpDl dotpZl rmorphN rmorphM/= conj_dotp mulNr -mulrA conjCK.
case E: (x == 0).
by move: E=>/eqP->; rewrite dotp0 !mul0r addr0 oppr0.
by rewrite mulVf ?mulr1 ?addNr// dotp_eq0 E.
Qed.

Lemma Pdiff_dim (s : set U) (x : U) n :
  x != 0 -> x \in s -> updim s n -> updim (Pdiff s x) n.-1.
Proof.
move=>P1 P2 [V [] P3 P4]; exists (V `\` <[x]>); split.
  rewrite -ltnS; apply: (leq_trans _ (leqSpred _)); move: (dimhID V <[x]>).
  have /eqP-> : V `&` <[ x ]> == <[x]> by rewrite eq_caphr -memhE_line P4.
  by rewrite dim_hline P1 add1n=>->.
move=>v; rewrite /Pdiff /= inE /==> [[P5 P6]].
by rewrite diffhE memhI P4//= ocomplI memhUr// memhOE ocomplK hlineE hsE 
  /supplf lfunE/= outpE -conj_dotp P6 conjC0 scale0r linear0.
Qed.

Fixpoint extract_hspace_rec (s : set U) n : {hspace U} :=
  match n with
  | O => `0`
  | S n => match asboolP (s `\ 0 =set0)%classic with 
           | ReflectT _ => `0`
           | ReflectF _ => let x := xget 0 (s `\ 0)%classic in
                          <[ x ]> `|` extract_hspace_rec (Pdiff s x) n
           end
  end.

Definition extract_hspace (s : set U) := extract_hspace_rec s (dim U).

Lemma extract_correct1 (s : set U) n : Pclosed s ->
  updim s n -> forall x, x \in s = (x \in extract_hspace_rec s n).
Proof.
elim: n s.
  move=>s [] Ps0 Ps [h [Ph]] P x /=.
  apply/eqb_iff; split. 
  by move: Ph=>+/P; rewrite leqn0 dimh_eq0=>/eqP->.
  by rewrite memh0=>/eqP->.
move=>n IH s Ps Ph /= x.
case: asboolP.
by move=>/(Pclosed0 Ps)/(_ x).
move=>/eqP/set0P => P1.
case: xgetP; last by rewrite forallNP.
move=>y _ /= [] + /eqP yneq0; rewrite -in_setE=>Py.
rewrite -{1}(Pclosed_diff_eq Py Ps).
move: (IH _ (Pclosed_diff y Ps) (Pdiff_dim yneq0 Py Ph))=>P2.
apply/eqb_iff; split.
rewrite inE /Pjoin/==>[[x1 [Px1] [c ->]]].
apply/memhU. apply/memhZ_line. by rewrite -P2.
move=>/memhUP [] x1 /hlineP[c ->] [] x2 + ->.
rewrite -P2=>Px2.
rewrite inE/Pjoin/=; exists x2; split=>//.
by exists c.
Qed.

Lemma extract_correct (s : set U) : Pclosed s ->
  forall x, x \in s = (x \in extract_hspace s).
Proof. by move=>/extract_correct1/(_ (updim_dimU s)). Qed.

Lemma caps_pclosed (T : Type) (P : set T) (F : T -> {hspace U}):
  Pclosed [set x : U | forall i, P i -> x \in F i]%classic.
Proof.
split; first (by rewrite inE /= =>??; apply /mem0h);
by move=> c ??; rewrite !inE /= => Hx Hy b Pb;
apply: (memhD (memhZ c (Hx _ Pb)) (Hy _ Pb)).
Qed.

(* TODO : move *)
Lemma memh_Oproj (P : {hspace U}) x : P ((~` P) x) = 0.
Proof. by rewrite -{1}[P]ocomplK memh_projO. Qed.

Lemma shookhE (P Q : {hspace U}) :
  (P `=>` Q) = kerh (P \o (~` Q) \o P).
Proof.
rewrite /sasaki_hook; apply/le_anti/andP; split.
  apply/lehP=>x /memhUP[x1 +] [x2] /memhIP[] + + ->.
  rewrite memhOE ocomplK memhE memhOE memh_kerE=>/eqP P1 /eqP P2 /eqP P3.
  by rewrite linearD/= !lfunE/= P1 linear0 P2 lfunE/= P3 linear0 addr0.
apply/lehP=>x; rewrite memh_kerE (cplmt_dec P x) addrC -hs2lfOE linearD/=.
rewrite !lfunE/= memh_Oproj linear0 add0r projf_idemE=>/eqP P1.
apply/memhU. apply/memh_proj.
apply/memhIP; split; first by apply/memh_proj.
rewrite !comp_lfunE in P1.
by rewrite memh_dotOE -adj_dotEr hermf_adjE P1 dotp0.
Qed.

Lemma sprojhE (P Q : {hspace U}) :
  P `&&` Q = supph (P \o Q \o P).
Proof. by rewrite -{1}[Q]ocomplK -shookO shookhE !ocomplK. Qed.

End hspace_extra.

(* now we can define the infinite join and meet of hspace *)
HB.lock
Definition bigcaph (U : chsType) I (P : set I) (F : I -> {hspace U}) :=
  extract_hspace [set x : U | forall i, P i -> x \in F i].
HB.lock
Definition bigcuph (U : chsType) I (P : set I) (F : I -> {hspace U}) :=
  (~` @bigcaph U I P (fun i => ~` F i))%HS.

Notation "\cups_ ( i 'in' P ) F" :=
  (@bigcuph _ _ P%classic (fun i => F%HS)) : hspace_scope.
Notation "\cups_ ( i : T ) F" :=
  (\cups_(i in @setT T) F)%HS : hspace_scope.
Notation "\cups_ ( i < n ) F" :=
  (\cups_(i in `I_n) F)%HS : hspace_scope.
Notation "\cups_ i F" := (\cups_(i : _) F)%HS : hspace_scope.
Notation "\caps_ ( i 'in' P ) F" :=
  (@bigcaph _ _ P%classic (fun i => F)) : hspace_scope.
Notation "\caps_ ( i : T ) F" :=
  (\caps_(i in @setT T) F)%HS : hspace_scope.
Notation "\caps_ ( i < n ) F" :=
  (\caps_(i in `I_n) F)%HS : hspace_scope.
Notation "\caps_ i F" := (\caps_(i : _) F)%HS : hspace_scope.

Section CapsCups.
Variable (U : chsType).
Local Open Scope order_scope.
Local Open Scope hspace_scope.
Import ComplLatticeSyntax.

Lemma kerh_cp_supp (E : 'CP(U)) (f : 'F+(U)) :
  kerh (E (supph f)) = kerh (E f).
Proof.
apply/eqP/hseqP=>x; rewrite !memh_kerE -!psdf_dot_eq0E/=.
rewrite formso_sumE !soE !sum_lfunE !dotp_sumr !psumr_eq0/=.
1,2: move=>i _; apply/psdlfP/is_psdlf.
apply/eqb_iff; split=>/allP P; apply/allP=>i Pi; move: (P i Pi);
rewrite !formsoE !lfunE/= !lfunE/= -adj_dotEl psdf_dot_eq0E
 -adj_dotEl psdf_dot_eq0E/=.
by rewrite -{2}(suppvlf f) hsE [in X in _ -> X]lfunE/==>/eqP->;
  rewrite linear0.
by rewrite hsE /supplf lfunE/==>/eqP->; rewrite linear0.
Qed.

Lemma supph_cp_supp (E : 'CP(U)) (f : 'F+(U)) :
  supph (E (supph f)) = supph (E f).
Proof. by rewrite supphE kerh_cp_supp -supphE. Qed.

Lemma supphD (f1 f2 : 'F+(U)) :
  supph (f1%:VF + f2) = supph f1 `|` supph f2.
Proof.
apply /le_anti /andP; split;
rewrite -lehO (ocomplU (supph f1) (supph f2)) -!kerhE; apply /lehP =>x;
rewrite (memhI x (kerh f1) (kerh f2)) !memh_kerE;
first by rewrite lfunE /= =>/andP[]/eqP->; rewrite add0r.
rewrite -!psdf_dot_eq0E/= lfunE/= dotpDr paddr_eq0//; apply/psdlfP/is_psdlf.
Qed.

Lemma kerhD (f1 f2 : 'F+(U)) :
  kerh (f1%:VF + f2) = kerh f1 `&` kerh f2.
Proof. by rewrite !kerhE supphD ocomplU. Qed.

Lemma supph_lef (f : 'F+(U)) (g : 'End(U)) :
  f%:VF <= g -> supph f `<=` supph g.
Proof.
rewrite -subv_ge0 -psdlfE =>Pf.
by rewrite -(subrK f%:VF g) (PsdLf_BuildE Pf) supphD lehUr.
Qed.

Lemma kerh_lef (f : 'F+(U)) (g : 'End(U)) :
  f%:VF <= g -> kerh g `<=` kerh f.
Proof. by move=>/supph_lef; rewrite !supphE lehO. Qed.

Section bigtheory.
Variable (I : Type).
Implicit Types (A : {hspace U}) (i : I) (P : set I) (F G : I -> {hspace U}).

Lemma caps_extract P F x: 
  is_true (x \in \caps_(i in P) F i)
    = forall i, P i -> x \in F i.
Proof.
rewrite bigcaph.unlock -extract_correct ?inE //; exact: caps_pclosed.
Qed.

Lemma caps_inf i P F : P i -> \caps_(j in P) F j `<=` F i.
Proof.
by move=> Pi; apply /lehP =>a; rewrite caps_extract; apply.
Qed.

Lemma cups_sup i P F : P i -> F i `<=` \cups_(j in P) F j.
Proof.
by move=> Pi; rewrite -lehO; apply /lehP=> a;
rewrite bigcuph.unlock ocomplK caps_extract; apply.
Qed.

Lemma leh_caps_r P : {homo (fun x : I -> {hspace U} => \caps_(i in P) x i)
  : F G / (forall i, F i `<=` G i) >-> F `<=` G}.
Proof.
move=> p q H; apply /lehP=> a; rewrite !caps_extract => Hx x Px;
apply: lehP _ _ (H x) a (Hx x Px).
Qed.

Lemma leh_cups_r P : {homo (fun x : I -> {hspace U} => \cups_(i in P) x i)
  : F G / (forall i, F i `<=` G i) >-> F `<=` G}.
Proof.
by move=>F G FG; rewrite bigcuph.unlock lehO;
apply/leh_caps_r=>i; rewrite lehO.
Qed.

(* Lemma eqEsubset A B : (A = B) = (A `<=` B /\ B `<=` A).
Proof.
rewrite propeqE; split=> [->//|[AB BA]].
by apply /le_anti/andP.
Qed. *)

Lemma hseq_split (A B : {hspace U}) :
  (forall x, (x \in A) -> (x \in B)) -> (forall x, (x \in B) -> (x \in A))
-> (A = B).
Proof.
by move=> H1 H2; apply /le_anti/andP; split; apply /lehP.
Qed.

Lemma eq_capsr P F G : (forall i, P i -> F i = G i) ->
  \caps_(i in P) F i = \caps_(i in P) G i.
Proof.
move=> H; apply: hseq_split=> x;
rewrite !caps_extract => H0 i Pi.
by rewrite -(H i Pi) (H0 i Pi).
by rewrite (H i Pi) (H0 i Pi).
Qed.

Lemma eq_cupsr P F G : (forall i, P i -> F i = G i) ->
  \cups_(i in P) F i = \cups_(i in P) G i.
Proof.
move=> H; rewrite bigcuph.unlock; f_equal; apply: eq_capsr.
by move=> i Pi; f_equal; apply: H i Pi.
Qed.

Lemma capsO P F :
  ~` (\caps_(i in P) F i) = \cups_(i in P) ~` (F i).
Proof.
by rewrite bigcuph.unlock; f_equal;
apply eq_capsr =>i Pi; rewrite ocomplK.
Qed.

Lemma cupsO P F :
  ~` (\cups_(i in P) F i) = \caps_(i in P) ~` (F i).
Proof.
by rewrite bigcuph.unlock ocomplK.
Qed.

Lemma eq_cupsl P Q F : (P `<=>` Q)%classic ->
  \cups_(i in P) F i = \cups_(i in Q) F i.
Proof. by move=> /seteqP->. Qed.

Lemma eq_capsl P Q F : (P `<=>` Q)%classic ->
  \caps_(i in P) F i = \caps_(i in Q) F i.
Proof. by move=> /seteqP->. Qed.

Lemma eq_cups P Q F G : (P `<=>` Q)%classic -> (forall i, P i -> F i = G i) ->
  \cups_(i in P) F i = \cups_(i in Q) G i.
Proof. by move=> /eq_cupsl<- /eq_cupsr->. Qed.

Lemma eq_caps P Q F G : (P `<=>` Q)%classic -> (forall i, P i -> F i = G i) ->
  \caps_(i in P) F i = \caps_(i in Q) G i.
Proof. by move=> /eq_capsl<- /eq_capsr->. Qed.

Lemma capsI P F G : \caps_(i in P) (F i `&` G i) =
  (\caps_(i in P) F i) `&` (\caps_(i in P) G i).
Proof.
apply: hseq_split=> x; rewrite memhI !caps_extract.
move =>H; apply/andP; split; rewrite caps_extract =>i Pi.
exact: (proj1 (memhIP (H i Pi))).
exact: (proj2 (memhIP (H i Pi))).
move =>/andP; rewrite !caps_extract => [[HF HG] i Pi];
apply /memhIP; split;
[exact: HF i Pi| exact: HG i Pi].
Qed.

Lemma cupsU P F G : \cups_(i in P) (F i `|` G i) =
  (\cups_(i in P) F i) `|` (\cups_(i in P) G i).
Proof.
by rewrite bigcuph.unlock -ocomplI -capsI; f_equal;
apply: eq_capsr=> ??; rewrite ocomplU.
Qed.

Lemma caps_const P A : (P !=set0)%classic -> \caps_(_ in P) A = A.
Proof.
case=> j H; apply: hseq_split=> x;
rewrite caps_extract//; apply; exact: H.
Qed.

Lemma cups_const P A : (P !=set0)%classic -> \cups_(_ in P) A = A.
Proof. 
by move=> H; rewrite bigcuph.unlock caps_const ?ocomplK.
Qed.

Lemma capsIl P F A : (P !=set0)%classic ->
  \caps_(i in P) (F i `&` A) = \caps_(i in P) F i `&` A.
Proof. by move=> PN0; rewrite capsI caps_const. Qed.

Lemma capsIr P F A : (P !=set0)%classic ->
  \caps_(i in P) (A `&` F i) = A `&` \caps_(i in P) F i.
Proof. by move=> PN0; rewrite capsI caps_const. Qed.

Lemma cupsUl P F A : (P !=set0)%classic ->
  \cups_(i in P) (F i `|` A) = \cups_(i in P) F i `|` A.
Proof. by move=> PN0; rewrite cupsU cups_const. Qed.

Lemma cupsUr P F A : (P !=set0)%classic ->
  \cups_(i in P) (A `|` F i) = A `|` \cups_(i in P) F i.
Proof. by move=> PN0; rewrite cupsU cups_const. Qed.

Lemma cups_set0 F : \cups_(i in set0) F i = `0`.
Proof.
rewrite bigcuph.unlock -(ocomplK `0`); f_equal; apply /eqP /hseqP =>a.
suff: a \in \caps_(i in set0) ~` F i by rewrite hsO0 memh1.
by rewrite caps_extract.
Qed.

Lemma cups_set1 F i : \cups_(j in [set i]) F j = F i.
Proof.
rewrite bigcuph.unlock -[RHS]ocomplK; f_equal; apply: hseq_split=> x;
rewrite caps_extract /=; by [move-> | move=>??->].
Qed.

Lemma caps_set0 F : \caps_(i in set0) F i = `1`.
Proof.
by apply: hseq_split=> x; rewrite caps_extract memh1.
Qed.

Lemma caps_set1 F i : \caps_(j in [set i]) F j = F i.
Proof.
by apply: hseq_split=> x; rewrite caps_extract /=;
[move->|move=>??->].
Qed.

Lemma cups0 P F :
  (forall i, P i -> F i = `0`) -> \cups_(i in P) F i = `0`.
Proof.
move=> H; rewrite bigcuph.unlock -[RHS]ocomplK ocompl0; f_equal.
apply /hseq_split =>x; rewrite caps_extract memh1// => _ i Pi.
by rewrite (H i Pi) ocompl0 memh1.
Qed.

Lemma caps0 P F :
  (exists2 i, P i & F i = `0`) -> \caps_(i in P) F i = `0`.
Proof.
move=> [i Pi Fi]; apply: hseq_split=> x; rewrite caps_extract ?memh0;
last by move=> /eqP-> j Pj; apply mem0h.
by move=> H; rewrite -memh0 -Fi (H i Pi).
Qed.

Lemma caps1 P F :
  (forall i, P i -> F i = `1`) -> \caps_(i in P) F i = `1`.
Proof.
move=> H; apply/ocompl_inj; rewrite capsO ocompl1 cups0// => i Pi.
by rewrite (H i Pi) ocompl1.
Qed.

Lemma cupsT P F :
  (exists2 i, P i & F i = `1`) -> \cups_(i in P) F i = `1`.
Proof.
move=> [i Pi Fi]; rewrite bigcuph.unlock -ocompl0; f_equal.
by apply: caps0; exists i; rewrite // Fi ocompl1.
Qed.

Lemma caps1P P F :
  (\caps_(i in P) F i = `1`) <-> forall i, P i -> F i = `1`.
Proof.
split; last exact: caps1; move=> /eqP /hseqP => H i Pi.
apply: hseq_split=> x; first by rewrite memh1.
rewrite -(H x) caps_extract; by apply.
Qed.

Lemma cups0P P F :
  (\cups_(i in P) F i = `0`) <-> forall i, P i -> F i = `0`.
Proof.
rewrite bigcuph.unlock -ocompl1; split.
by move=>/ocompl_inj; rewrite caps1P=> H i Pi; rewrite -(H i Pi) ocomplK.
by move=> H; f_equal; apply hseq_split=> x;
rewrite caps_extract memh1// => _ i Pi; rewrite (H i Pi) ocomplK memh1.
Qed.

Lemma cups_nonempty P F :
  (\cups_(i in P) F i != `0`) <-> exists2 i, P i & F i != `0`.
Proof.
split=> H; [apply: contra_neqP _ H | apply: contraPneq _ H];
rewrite cups0P -forallPNP=> H i Pi.
by apply: contraPeq Logic.I; rewrite notB; apply: H i Pi.
by rewrite (H i Pi) eqxx.
Qed.

Lemma memhB_commute (A B : {hspace U}) :
  (A _C_ B)%O -> forall x, x \in A `|` B -> x - A x \in B.
Proof.
move=> Hc x.
have ->: A `|` B = A `|` (B `&` ~` A) by
  rewrite -commute_char6 in Hc; rewrite -(eqP Hc) joinC.
move=>/memhUP [u Au [v Bv ->]]; move: Bv Au =>/memhIP [];
rewrite (memhOE (~`A) v) ocomplK (memhE A) => Bv /eqP Av /eqP Au.
by rewrite linearD /= Au Av addr0 addrAC addrN add0r.
Qed.

Lemma hsU_capsr F P A :
  (forall i, (A _C_ F i)%O) ->
  A `|` \caps_(i in P) F i = \caps_(i in P) (A `|` F i).
Proof.
move=> Hc; apply: hseq_split=> x.
by move /memhUP=> [u Au [v]];
rewrite !caps_extract=> H Xuv i Pi; rewrite Xuv memhU ?(H i Pi).
rewrite caps_extract=> H; apply /memhUP; exists (A x);
first by rewrite memhE projf_idemE.
exists (x - A x); last by rewrite addrCA addrN addr0.
rewrite caps_extract=> i Pi;
exact: (memhB_commute (Hc i) (H i Pi)).
Qed.

Lemma hsI_cupsr F P A :
  (forall i, (A _C_ F i)%O) ->
  A `&` \cups_(i in P) F i = \cups_(i in P) (A `&` F i).
Proof.
move=> Hc. rewrite bigcuph.unlock -{1}(ocomplK A) -ocomplU hsU_capsr;
first by move=> i; rewrite commuteOO Hc.
by under eq_capsr do rewrite -ocomplI.
Qed.

Lemma hsI_cupsl F P A :
  (forall i, (A _C_ F i)%O) ->
  \cups_(i in P) F i `&` A = \cups_(i in P) (F i `&` A).
Proof.
by move=> Hc; rewrite meetC hsI_cupsr//;
under eq_cupsr do rewrite meetC.
Qed.

Lemma hsU_capsl F P A :
  (forall i, (A _C_ F i)%O) ->
  \caps_(i in P) F i `|` A = \caps_(i in P) (F i `|` A).
Proof.
by move=> Hc; rewrite joinC hsU_capsr//;
under eq_capsr do rewrite joinC.
Qed.

Lemma cups_mkcond P F :
  \cups_(i in P) F i = \cups_i if i \in P then F i else `0`.
Proof.
rewrite bigcuph.unlock; f_equal; apply: hseq_split=> x;
rewrite !caps_extract=>/= H i Pi.
by case HPi: (i \in P); last (by rewrite ocompl0 memh1);
  apply: (H i); rewrite -inE HPi.
by move: (H i Logic.I); rewrite ifT ?inE.
Qed.

Lemma cups_mkcondr P Q F :
  \cups_(i in P `&` Q) F i = \cups_(i in P) if i \in Q then F i else `0`.
Proof.
rewrite cups_mkcond [RHS]cups_mkcond; apply: eq_cupsr => i _.
by rewrite in_setI; case: (i \in P) (i \in Q) => [] [].
Qed.

Lemma cups_mkcondl P Q F :
  \cups_(i in P `&` Q) F i = \cups_(i in Q) if i \in P then F i else `0`.
Proof.
rewrite cups_mkcond [RHS]cups_mkcond; apply: eq_cupsr => i _.
by rewrite in_setI; case: (i \in P) (i \in Q) => [] [].
Qed.

Lemma caps_mkcond F P :
  \caps_(i in P) F i = \caps_i if i \in P then F i else `1`.
Proof.
apply: ocompl_inj; rewrite !capsO cups_mkcond; apply: eq_cupsr => i _.
by case: ifP; rewrite ?hsO1.
Qed.

Lemma caps_mkcondr P Q F :
  \caps_(i in P `&` Q) F i = \caps_(i in P) if i \in Q then F i else `1`.
Proof.
rewrite caps_mkcond [RHS]caps_mkcond; apply: eq_capsr => i _.
by rewrite in_setI; case: (i \in P) (i \in Q) => [] [].
Qed.

Lemma caps_mkcondl P Q F :
  \caps_(i in P `&` Q) F i = \caps_(i in Q) if i \in P then F i else `1`.
Proof.
rewrite caps_mkcond [RHS]caps_mkcond; apply: eq_capsr => i _.
by rewrite in_setI; case: (i \in P) (i \in Q) => [] [].
Qed.

Lemma cups_setU F (X Y : set I) :
  \cups_(i in X `|` Y) F i = \cups_(i in X) F i `|` \cups_(i in Y) F i.
Proof.
rewrite bigcuph.unlock -ocomplI; f_equal; apply: hseq_split=> x.
rewrite caps_extract/= => H; apply /memhIP; split; rewrite caps_extract=> i Pi;
[exact: H i (or_introl Pi) | exact: H i (or_intror Pi)].
move /memhIP; rewrite !caps_extract /= => [[HX HY]] i [Xi|Yi];
[exact: HX | exact: HY].
Qed.

Lemma caps_setU F (X Y : set I) :
  \caps_(i in X `|` Y) F i = \caps_(i in X) F i `&` \caps_(i in Y) F i.
Proof. by apply: ocompl_inj; rewrite !(ocomplI, capsO) cups_setU. Qed.

Lemma cups_setU1 F (x : I) (X : set I) :
  \cups_(i in x |` X) F i = F x `|` \cups_(i in X) F i.
Proof. by rewrite cups_setU cups_set1. Qed.

Lemma caps_setU1 F (x : I) (X : set I) :
  \caps_(i in x |` X) F i = F x `&` \caps_(i in X) F i.
Proof. by rewrite caps_setU caps_set1. Qed.

Lemma cups_setD1 (x : I) F (X : set I) : X x ->
  \cups_(i in X) F i = F x `|` \cups_(i in X `\ x) F i.
Proof. by move=> Xx; rewrite -cups_setU1 setD1K. Qed.

Lemma caps_setD1 (x : I) F (X : set I) : X x ->
  \caps_(i in X) F i = F x `&` \caps_(i in X `\ x) F i.
Proof. by move=> Xx; rewrite -caps_setU1 setD1K. Qed.

(* Lemma cupsDr F (P : set I) A : (P !=set0)%classic ->
  \caps_(i in P) (A `\` F i) = A `\` \cups_(i in P) F i. *)

(* Lemma setD_cupsl F (P : set I) A :
  \cups_(i in P) F i `\` A = \cups_(i in P) (F i `\` A). *)

Lemma caps_setM_dep {J : Type} (F : I -> J -> {hspace U})
    (P : set I) (Q : I -> set J) :
  \caps_(k in P `*`` Q) F k.1 k.2 = \caps_(i in P) \caps_(j in Q i) F i j.
Proof.
apply: hseq_split=> x; rewrite !bigcaph.unlock -!extract_correct ?inE /=;
try exact: caps_pclosed.
move=> H i Pi; rewrite -extract_correct ?inE /=; try (exact: caps_pclosed);
move=> j Qij; exact: H (i, j) (conj Pi Qij).
move=> H ij [Pi Qij]; move: (H ij.1 Pi); rewrite -extract_correct ?inE /=;
first exact: caps_pclosed; by apply.
Qed.

Lemma caps_setM {J : Type} (F : I -> J -> {hspace U}) (P : set I) (Q : set J) :
  \caps_(k in P `*` Q) F k.1 k.2 = \caps_(i in P) \caps_(j in Q) F i j.
Proof. exact: caps_setM_dep. Qed.

Lemma cups_setM_dep {J : Type} (F : I -> J -> {hspace U})
  (P : set I) (Q : I -> set J) :
\cups_(k in P `*`` Q) F k.1 k.2 = \cups_(i in P) \cups_(j in Q i) F i j.
Proof.
rewrite bigcuph.unlock; f_equal; under [RHS]eq_capsr do rewrite ocomplK.
exact: caps_setM_dep.
Qed.

Lemma cups_setM {J : Type} (F : I -> J -> {hspace U}) (P : set I) (Q : set J) :
  \cups_(k in P `*` Q) F k.1 k.2 = \cups_(i in P) \cups_(j in Q) F i j.
Proof. exact: cups_setM_dep. Qed.

Lemma cupsID (Q : set I) F (P : set I) :
  \cups_(i in P) F i =
    (\cups_(i in P `&` Q) F i) `|` (\cups_(i in P `&` ~` Q) F i).
Proof. by rewrite -cups_setU -setIUr setUv setIT. Qed.

Lemma capsID (Q : set I) F (P : set I) :
  \caps_(i in P) F i =
    (\caps_(i in P `&` Q) F i) `&` (\caps_(i in P `&` ~` Q) F i).
Proof. by rewrite -caps_setU -setIUr setUv setIT. Qed.

Lemma caps_lub P F A :
  (forall i, P i -> A `<=` F i) -> A `<=` \caps_(j in P) F j.
Proof.
move=> H; apply /lehP=> x; rewrite caps_extract=> Hx i Pi;
exact: lehP _ _ (H i Pi) x Hx.
Qed.

Lemma cups_glb P F A :
  (forall i, P i -> F i `<=` A) -> \cups_(j in P) F j `<=` A.
Proof.
rewrite bigcuph.unlock -{2}(ocomplK A) lehO=> H;
apply: caps_lub=> i Pi; rewrite lehO; exact: H i Pi.
Qed.

Lemma memh_caps P F v :
  (forall i, P i -> v \in F i) -> (v \in \caps_(i in P) F i).
Proof. by move=>H; rewrite memhE_line; apply/caps_lub=>i /H; rewrite memhE_line. Qed.

Lemma memh_capsP P F v :
  reflect (forall i, P i -> v \in F i) (v \in \caps_(i in P) F i).
Proof.
apply/(iffP idP); last by apply/memh_caps.
by move=>+ i Pi; apply/lehP/caps_inf.
Qed.

Lemma caps_image {aT} (P : set aT) (f : aT -> I) F :
  \caps_(x in f @` P) F x = \caps_(x in P) F (f x).
Proof.
apply: hseq_split=> x; rewrite !bigcaph.unlock -!extract_correct ?inE /=;
try exact: caps_pclosed.
by move=> H a Pa; apply: H; exists a.
by move=> H i [a Pa]<-; apply: H.
Qed.

Lemma cups_image {aT} (P : set aT) (f : aT -> I) F :
  \cups_(x in f @` P) F x = \cups_(x in P) F (f x).
Proof.
rewrite bigcuph.unlock; f_equal; exact: caps_image.
Qed.

Lemma shook_caps F P A : 
  (A `=>` \caps_(i in P) F i) = \caps_(i in P) (A `=>` F i).
Proof.
rewrite /sasaki_hook.
case H0: (P == set0); first by rewrite (eqP H0) !caps_set0 meetx1 joinOx.
rewrite -capsIr; first by apply /set0P; rewrite H0.
by rewrite hsU_capsr// => i; rewrite commuteOx commutexIl.
Qed.

Lemma sproj_cups F P A :
  (A `&&` \cups_(i in P) F i) = \cups_(i in P) (A `&&` F i).
Proof.
rewrite /sasaki_projection.
case H0: (P == set0); first by rewrite (eqP H0) !cups_set0 joinx0 meetxO.
rewrite -cupsUr; first by apply /set0P; rewrite H0.
by rewrite hsI_cupsr// => i; rewrite -commuteOx commutexUl.
Qed.

Lemma supphD_le (A B : 'End(U)) :
  supph (A + B) `<=` supph A `|` supph B.
Proof.
by rewrite -lehO ocomplU; apply/lehP=>x; 
  rewrite memhI !memh_suppOE lfunE/==>/andP[]/eqP->/eqP->; rewrite addr0.
Qed.

Lemma supph_sum_le (r : seq I) (P : pred I) (F : I -> 'End(U)) :
  supph (\sum_(i <- r | P i) F i) `<=` \cup_(i <- r | P i) supph (F i).
Proof.
elim/big_rec2: _ => [|i y1 y2 _ Py]/=; first by rewrite supph0.
by apply/(le_trans (supphD_le _ _))/leU2=>[|//]; apply/lexx.
Qed.

Lemma cuphs_supp_le (r : seq I) F (P : pred I) (E : 'CP(U)) :
  supph (E (\cup_(i <- r | P i) F i)) `<=` \cup_(i <- r | P i) supph (E (F i)).
Proof.
elim/big_rec2: _ => [|i y1 y2 _ Py]/=; first by rewrite hsE linear0 supph0.
rewrite {1}/Order.join /= /cuph /= supph_cp_supp /= linearD /= supphD /=;
apply: leU2 =>[|//]. rewrite lexx//.
Qed.

End bigtheory.

Section supph_cups.
Variable (I : eqType).
Implicit Types (F : I -> {hspace U}) (l : seq I) (i : I) (s P : set I).

Definition left_nonempty F s l :=
  ([set i | (~` (\cup_(j <- l) F j) `&&` F i != `0`)%HS /\ (i \in s)] !=set0)%classic.

Lemma left_nonemptyNP F s l :
  ~ left_nonempty F s l <-> \cups_(j in s) F j `<=` \cup_(j <- l) F j.
Proof.
split.
  rewrite /left_nonempty/= -forallNP/= => IH.
  apply/cups_glb=>i Si.
  move: (IH i); rewrite not_andP inE=>[[|//]].
  by rewrite eq_sproj0 lehO=>/negP; rewrite negbK.
move=>IH; rewrite -forallNP=>i /=.
rewrite eq_sproj0 lehO inE=>[[/negP P1 Si]].
apply/P1/(le_trans (cups_sup _ Si) IH).
Qed.

Fixpoint ohspace_rec (F : I -> {hspace U}) (s: set I) l n :=
  match n with
  | O => l
  | S n =>
    match asboolP (left_nonempty F s l) with
    | ReflectF _ => l
    | ReflectT H => ohspace_rec F s ((projT1 (cid H)) :: l) n
    end
  end.

Definition ohspace F s := ohspace_rec F s nil (dim U).

Lemma ohspace_rec_iterP (F : I -> {hspace U}) (s: set I) l n :
  ohspace_rec F s l n =
    match asboolP (left_nonempty F s l) with
    | ReflectF _ => l
    | ReflectT H =>
      match n with
      | O => l
      | S n => ohspace_rec F s (projT1 (cid H) :: l) n
      end
    end.
Proof.
by case: n; simpl; case: asboolP.
Qed.

Lemma ohspace_rec_iterN (F : I -> {hspace U}) (s: set I) l n :
  ~ left_nonempty F s (ohspace_rec F s l n) ->
    ohspace_rec F s l n.+1 = ohspace_rec F s l n.
Proof.
elim: n l; first by move=> l /=; case: asboolP.
move=> n IH l /=; case: asboolP=> Leftl Fullonxl; last by [].
case: asboolP.
move=> Leftxl; rewrite -[RHS](IH _ Fullonxl) /=;
case: asboolP=> Leftxl2; by rewrite ?(Prop_irrelevance Leftxl Leftxl2).
rewrite ohspace_rec_iterP; by case: asboolP.
Qed.

Lemma ohspace_recE (F : I -> {hspace U}) (s: set I) l n :
  ohspace_rec F s l n.+1 =
  match asboolP (left_nonempty F s l) with
  | ReflectF _ => l
  | ReflectT H => ohspace_rec F s (sval (cid H) :: l) n
  end.
Proof. by []. Qed.

Lemma asboolP_matchE T (P : Prop) (f : P -> T) (g : ~ P -> T) (H : P) :
  match asboolP P with
  | ReflectT H => f H
  | ReflectF H => g H
  end = f H.
Proof. by case: asboolP=>// p; rewrite (Prop_irrelevance H p). Qed.

Lemma ohspace_rec_cats F s l n : 
  exists s1 : seq I, ohspace_rec F s l n = s1 ++ l.
Proof.
elim: n l=>[l |n IH l]/=; first by exists nil; rewrite cat0s.
case: asboolP=>p; last by exists nil; rewrite cat0s.
move: (IH (sval (cid p) :: l))=>[s1->]; exists (rcons s1 (sval (cid p))).
by rewrite cat_rcons.
Qed.

Lemma ohspace_rec_iterE (F : I -> {hspace U}) (s: set I) l n :
  ohspace_rec F s l n.+1 =
    match asboolP (left_nonempty F s (ohspace_rec F s l n)) with
    | ReflectF _ => ohspace_rec F s l n
    | ReflectT H => (projT1 (cid H)) :: ohspace_rec F s l n
    end.
Proof.
elim: n l; first by [].
move=> n IH l.
case: asboolP=>p; last exact: ohspace_rec_iterN.
rewrite ohspace_recE [RHS]/=.
have H : (left_nonempty F s l).
  move: p. move: (ohspace_rec_cats F s l n.+1)=>[s1 ->].
  apply contraPP=>/left_nonemptyNP P1; apply/left_nonemptyNP.
  by rewrite big_cat/=; apply/(le_trans P1)/leUr.
rewrite (asboolP_matchE _ _ H) [X in _ = _ :: X](asboolP_matchE _ _ H) IH.
by case: asboolP; move: p=>/=; 
  rewrite (asboolP_matchE _ _ H)=>p p0//; rewrite (Prop_irrelevance p p0).
Qed.

Lemma ohspace_rec_correct_in F s l n i :
  i \in ohspace_rec F s l n -> i \in s \/ i \in l.
Proof.
elim: n l; first by move=> l /= ->; right.
move => /= n IH l; case: asboolP=> p; last by move->; right.
move => /IH [H|]; first by left.
rewrite inE; move /orP=> [/eqP H | H]; last by right.
by left; move: (projT2 (cid p)); rewrite/= -H=> [[]].
Qed.

Lemma ohspace_correct_in (F : I -> {hspace U}) s (i : I) :
  i \in ohspace F s -> i \in s.
Proof.
rewrite /ohspace.
move /ohspace_rec_correct_in.
by rewrite inE in_nil=> [[]].
Qed.

Lemma le_cupo_cups (F : I -> {hspace U}) (s: set I) l n :
  \cup_(i <- ohspace_rec F s l n) F i <=
    \cups_(j in s) F j `|` \cup_(j <- l) F j.
Proof.
elim: n l; first by move=> l; apply: lehUr.
move=> n IH l /=; case: asboolP=> p; last by rewrite lehUr.
apply: (le_trans (IH _)); rewrite leUh lehUl /= big_cons lehU2//;
move: (projT2 (cid p)) => /= [_].
rewrite inE; apply: cups_sup.
Qed.

Lemma ohspace_rec_dim F s l (H : left_nonempty F s l) :
  (\Dim (\cup_(j <- l) F j) < \Dim (\cup_(j <- projT1 (cid H) :: l) F j))%N.
Proof.
rewrite (ltn_leqif (dimh_leqif_eq _)).
by rewrite big_cons leUr.
apply/negP=>/eqP/esym/eqP; rewrite big_cons -lehEcup.
move: (projT2 (cid H))=>/=[]+ _.
by rewrite eq_sproj0 lehO=>/negP.
Qed.

Lemma left_nonempty_dim_ge F s n l :
  left_nonempty F s (ohspace_rec F s l n) ->
  (n <= \Dim (\cup_(j <- ohspace_rec F s l n) F j))%N.
Proof.
elim: n l=>[l|n IH l]; first by rewrite /= leq0n.
rewrite ohspace_rec_iterE.
case: asboolP=>// P1 P2; apply: (leq_trans _ (ohspace_rec_dim P1)).
by rewrite ltnS; apply: IH.
Qed.

Lemma left_nonemptyN_dimU F s l :
  ~ left_nonempty F s (ohspace_rec F s l (dim U)).
Proof.
move=>P1; move: {+}P1=>/left_nonempty_dim_ge P2.
have P3: (\cup_(j <- ohspace_rec F s l (dim U)) F j) = `1`.
  by apply/eqP; rewrite eqhEdim leh1/= dimh1.
by move: P1=>[x /=]; rewrite P3 ocompl1 sproj0x eqxx=>[[]].
Qed.

(* rewrite from infinite cups to finite cups, *)
(* since we focus on finite-dimensional cases *)
Lemma ohspace_correct (F : I -> {hspace U}) s :
  \cups_(i in s) F i = \cup_(i <- ohspace F s) F i.
Proof.
apply /le_anti /andP; split; last by
move: (le_cupo_cups F s [::] (dim U)); rewrite /ohspace big_nil joinx0.
apply/left_nonemptyNP/left_nonemptyN_dimU.
Qed.

Lemma supph_cups (F : I -> {hspace U}) P (E : 'CP(U)) : 
  supph (E (\cups_(i in P) F i)) = \cups_(i in P) supph (E (F i)).
Proof.
apply /le_anti /andP; split;
last by apply: cups_glb=> i Pi; apply/supph_lef /cp_preserve_order /cups_sup.
rewrite ohspace_correct; apply: (le_trans (cuphs_supp_le _ _ _ _)).
rewrite big_seq; apply: cuphs_le=> x /ohspace_correct_in.
rewrite inE; apply: cups_sup.
Qed.

Lemma kerh_cups (F : I -> {hspace U}) P (E : 'CP(U)) : 
  kerh (E (\cups_(i in P) F i)) = \caps_(i in P) kerh (E (F i)).
Proof.
rewrite kerhE supph_cups cupsO.
by under eq_capsr do rewrite -kerhE.
Qed.

End supph_cups.

Section bigseq.
Variable (T : choiceType).

(* exchange big *)
Lemma caps_exchange I J (F : I -> J -> {hspace U}) P Q :
  \caps_(i in P) \caps_(j in Q) F i j = \caps_(j in Q) \caps_(i in P) F i j.
Proof.
rewrite -caps_setM; apply: hseq_split=> x;
rewrite !bigcaph.unlock -!extract_correct ?inE /=; try exact: caps_pclosed.
move=> H j Qj; rewrite -extract_correct ?inE /=; try (exact: caps_pclosed);
move=> i Pi; exact: H (i, j) (conj Pi Qj).
move=> H ij [Pi Qj]; move: (H ij.2 Qj); rewrite -extract_correct ?inE /=;
first exact: caps_pclosed; by apply.
Qed.

Lemma cups_exchange I J (F : I -> J -> {hspace U}) P Q:
  \cups_(i in P) \cups_(j in Q) F i j = \cups_(j in Q) \cups_(i in P) F i j.
Proof.
rewrite -cups_setM bigcuph.unlock; f_equal;
under [RHS]eq_capsr do rewrite ocomplK.
by rewrite caps_exchange -caps_setM.
Qed.

Lemma caps_seq_cond (s : seq T) (F : T -> {hspace U}) (P : pred T) :
  \caps_(t in [set x | (x \in s) && P x]) (F t) =
  \cap_(t <- s | P t) (F t).
Proof. 
elim: s => [/=|h s ih]; first by rewrite set_nil caps_set0 big_nil.
rewrite big_cons -ih; apply: hseq_split=> u; rewrite caps_extract /=.
- case: ifPn => Ph H;
  try (apply /memhIP; split; first by apply: H; rewrite mem_head);
  rewrite caps_extract=> x /= /andP [sx Px];
  by rewrite H ?Px ?inE ?sx ?orbT.
- case: ifPn =>[Ph /memhIP [Hhu] | /negP Ph];
  rewrite caps_extract /= =>H x /andP [];
  rewrite inE=> /orP [/eqP ->//| xs] Px;
  by rewrite H ?Px ?inE ?xs.
Qed.

Lemma caps_seq (s : seq T) (f : T -> {hspace U}) :
  \caps_(t in [set` s]) (f t) = \cap_(t <- s) (f t).
Proof.
rewrite -(caps_seq_cond s f xpredT); congr (\caps_(t in mkset _) _).
by rewrite funeqE => t; rewrite andbT.
Qed.

Lemma cups_seq_cond (s : seq T) (f : T -> {hspace U}) (P : pred T) :
  \cups_(t in [set x | (x \in s) && P x]) (f t) =
    \cup_(t <- s | P t) (f t).
Proof. by rewrite bigcuph.unlock caps_seq_cond -cuphsO ocomplK. Qed.

Lemma cups_seq (s : seq T) (f : T -> {hspace U}) :
  \cups_(t in [set` s]) (f t) = \cup_(t <- s) (f t).
Proof. by rewrite bigcuph.unlock caps_seq -cuphsO ocomplK. Qed.

End bigseq.

Lemma supplfZ (c : C) (f : 'End(U)) :
  c != 0 -> supplf (c *: f) = supplf f.
Proof.
by rewrite -hsE -[supplf f]hsE -!/(supph _)=>Pc;
apply/hspacelfP/supphZ.
Qed.

Lemma supphZ_le (c : C) (A : 'End(U)) : 
  supph (c *: A) `<=` supph A.
Proof.
case E: (c == 0).
by move: E=>/eqP->; rewrite scale0r supph0 le0h.
by move: E=>/eqP/eqP/supphZ->.
Qed.

Lemma kerhZ_ge (c : C) (A : 'End(U)) : 
  kerh A `<=` kerh (c *: A).
Proof. by rewrite !kerhE lehO supphZ_le. Qed.

(* generalize to U, V *)
Lemma kerhZ (c : C) (f : 'End(U)) :
  c != 0 -> kerh (c *: f) = kerh f.
Proof. by move=>Pc; apply/ocompl_inj; rewrite -!supphE supphZ. Qed.

Lemma hs_neq0_exists (f : {hspace U}) :
  f != `0` -> exists x : 'NS(U), (x : (U : hermitianType)) \in f.
Proof.
rewrite -dimh_eq0 -lt0n=>P1.
have i : 'I_(\Dim f) by case: (\Dim f) P1=>// n _; apply: ord0.
have Hi : [< @heigen U f i ; @heigen U f i >] = 1 by rewrite onb_dot eqxx.
exists (NS_Build Hi). apply/heigen_mem.
Qed.

Lemma hsxO_comp (P : {hspace U}) : P \o ~` P = 0.
Proof. by rewrite !hsE projf_cplmtMr. Qed.
Lemma hsOx_comp (P : {hspace U}) : ~` P \o P = 0.
Proof. by rewrite !hsE projf_cplmtMl. Qed.

End CapsCups.

Lemma heigenUE (U : chsType) (A : {hspace U}) : 
  A = \cup_i <[(@heigen _ A i)]>.
Proof. rewrite -[LHS]supph_id; exact: supph_eigenU. Qed.

Lemma sprojh_memJE (U : chsType) (A B : {hspace U}) (v : U) :
  v \in (A `&&` B) -> B v == 0 = (v == 0).
Proof.
rewrite /sasaki_projection memhI memhE
  => /andP [] /eqP P1 /memhUP =>[[v1 +][v2 + Pv]];
rewrite memhOE ocomplK memhE=>/eqP P3 /eqP P4.
move: P1; rewrite {1}Pv linearD/= P3 add0r=>P5.
by rewrite -{1}P5 -P4 -comp_lfunE -comp_lfunE -[in X in _ \o X](hermf_adjE B) 
  -formsoE -psdf_dot_eq0E/= formsoE !comp_lfunE
  -adj_dotEl psdf_dot_eq0E hermf_adjE P4 P5.
Qed. 

Lemma nonincreaing_nat_lim (f : nat -> nat) :
  (nonincreasing_seq f) -> exists n N, forall i, (N <= i)%N -> (f i = n).
Proof.
set x := f 0%N; have: f 0%N = x by [].
move: x=>x; elim/ltn_ind: x f => i0 IH f P0 Pf.
move: (EM (exists i, f i < i0)%N)=>[[i Pi]|].
pose g j := f (j + i)%N.
have Pg0: (g 0 < i0)%N by rewrite /g add0n.
have : {homo g : n m0 / (n <= m0)%N >-> (m0 <= n)%N}.
  by move=>a b Pab; rewrite /g; apply/Pf; rewrite leq_add2r.
move=>/(IH _ Pg0 g erefl)[] n [] j Pj.
  exists n; exists (i + j)%N => k Pk.
  rewrite -(@subnK i k); first by apply/(leq_trans _ Pk)/leq_addr.
  by rewrite -/(g _) Pj// leq_subRL//; apply/(leq_trans _ Pk)/leq_addr.
rewrite -forallNP=>Pi; exists i0; exists 0%N=>i /Pf.
move: (Pi i)=>/negP; rewrite -leqNgt P0=>P1 P2.
by apply/le_anti/andP.
Qed.

Lemma leh_kerhP (U V : chsType) (f : 'Hom(U,V)) (P : {hspace U}) :
  f \o P = 0 -> P `<=` kerh f.
Proof.
by move=>P1; apply/lehP=>x; rewrite memhE memh_kerE=>/eqP<-;
rewrite -comp_lfunE P1 lfunE.
Qed.

Lemma comp_kerh (U V : chsType) (f : 'Hom(U,V)) : f \o kerh f = 0.
Proof.
by rewrite kerhE !hsE/= !hsE/= /cplmt
  linearBr/= suppvlf comp_lfun1r subrr.
Qed.

Lemma kerh_limn (U : chsType) (f : nat -> 'End(U)) :
  cvgn f -> nondecreasing_seq f -> (forall i, f i \is psdlf) ->
    kerh (limn f) = \caps_(i : nat) kerh (f i).
Proof.
move=>cf nc Pi.
have: [set x : 'End(U) | x \is psdlf]%classic (limn f).
  apply: (@closed_cvg _ _ _ eventually_filter f _ _ _ _)=>//.
  apply closed_psdlf. by apply: nearW=>x/=; apply: Pi.
rewrite/==>Pf.
apply/le_anti/andP; split.
  rewrite -lehO -supphE capsO; apply/cups_glb=>i _.
  rewrite -supphE (PsdLf_BuildE (Pi _)) (PsdLf_BuildE Pf) supph_lef=>[/=|//].
  apply: (nondecreasing_cvgn_lev nc cf).
pose fd i := \Dim (kerh (f i)).
have nfd : nonincreasing_seq fd.
  by move=>m n /nc; rewrite /fd (PsdLf_BuildE (Pi _)) 
    ((PsdLf_BuildE (Pi n)))=>/kerh_lef/dimh_le.
move: (nonincreaing_nat_lim nfd)=>[d [n] Pd].
suff P1 : forall i : nat, (n <= i)%N -> f i \o kerh (f n) = 0.
suff /leh_kerhP : limn f \o kerh (f n) = 0.
  by apply/le_trans; apply: caps_inf.
rewrite -lfun_comp_liml//.
apply: lim_near_cst=>//; by exists n.
move=>i Pn; rewrite -(comp_kerh (f i)); f_equal; apply/eqP.
move: (nc _ _ Pn); rewrite (PsdLf_BuildE (Pi _)) ((PsdLf_BuildE (Pi i))).
move=>/kerh_lef/dimh_leqif_eq/=/leqifP; case: eqP=>[->//|_].
by move: (Pd _ (leqnn n)) (Pd _ Pn); rewrite /fd=>->->; rewrite ltnn.
Qed.



(* Existing theorem names refer to the single spectral construction in lfpred. *)
Definition eigvalU_norm1 := @lfpred.eigenval_unitaryf.
Definition eigenvalU_norm1 := @lfpred.eigenval_unitaryf.
Lemma eigenval_eq0 (H : chsType) (U : 'FH(H)) i : eigval U i == 0 = false.
Proof. by apply/lfpred.eigval_eq0P/hermlf_normal/is_hermlf. Qed.
Lemma eigenval_eq0A (H : chsType) (U : 'End(H)) :
  h2mx U \is normalmx -> forall i, eigval U i == 0 = false.
Proof. by rewrite -normallf_h2mx; exact: lfpred.eigval_eq0P. Qed.
Definition eigenval_herm := @lfpred.eigval_hermf.
Lemma eigenval_neq0 (H : chsType) (U : 'FH(H)) i : eigval U i != 0.
Proof. by apply/lfpred.eigval_neq0P/hermlf_normal/is_hermlf. Qed.
Lemma eigenval_neq0A (H : chsType) (U : 'End(H)) :
  h2mx U \is normalmx -> forall i, eigval U i != 0.
Proof. by rewrite -normallf_h2mx; exact: lfpred.eigval_neq0P. Qed.
Definition eigenval_obs := @lfpred.eigval_obsf.
Definition eigenval_proj := @lfpred.eigval_projf.
Definition eigenval_psd := @lfpred.eigval_psdf.
Definition eigenvec_all_onb := @lfpred.eigenvec_onb.
Definition eigenvec_ponb := @lfpred.eigvec_ponb.
Definition rank_proj1 := @lfpred.proj1f_rank.
Definition trlf_proj1 := @lfpred.proj1f_trlf.
Definition spectralE := @lfpred.eigE_herm.
Definition spectralP := @lfpred.eigP_herm.
Definition spectralPE := @lfpred.eigE_proj.
Definition spectralP1E := @lfpred.eigE_proj1.
Definition spectralUE := @lfpred.eigenE_unitary.
Definition spectral_allE := @lfpred.eigenE_herm.
Definition spectral_allUP := @lfpred.eigenP_unitary.
Definition spectral_allP := @lfpred.eigenP_herm.

Lemma eigenvectP1_ns (H : chsType) (U : 'FP1(H)) :
  [< eigvec_proj1 U ; eigvec_proj1 U >] == 1.
Proof. by apply/eqP; exact: eigvec_proj1_ns. Qed.

Definition eigvectP1_ns := @eigenvectP1_ns.

Lemma spectral_all_trlf (H : chsType) (U : 'End(H)) :
  \Tr (sumoutp (eigenval U) (eigenvec U) (eigenvec U)) = \sum_i eigenval U i.
Proof. exact: sumoutp_trlf. Qed.

Lemma spectral_allPmx (H : chsType) (U : 'End(H)) :
  h2mx U \is normalmx -> U = sumoutp (eigenval U) (eigenvec U) (eigenvec U).
Proof. by rewrite -normallf_h2mx=>/eigenP. Qed.

Lemma spectralPA (H : chsType) (U : 'End(H)) :
  h2mx U \is normalmx -> U = sumoutp (eigval U) (eigvec U) (eigvec U).
Proof. by rewrite -normallf_h2mx=>/eigP. Qed.
