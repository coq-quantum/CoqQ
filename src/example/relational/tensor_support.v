(**md**************************************************************************)
(* # Tensor identities and finite-dimensional channel mathematics             *)
(*                                                                            *)
(* Mathematical support for tensor coordinates, partial traces, channel      *)
(* dilations, and summable operator families.                                 *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*               offdiagonal == Hermitian block embedding of an operator.    *)
(*                   regroup == canonical rearrangement of four tensor       *)
(*                              factors into paired factors.                  *)
(*                associator == the isometry between the two groupings of   *)
(*                              three tensor factors.                         *)
(*       dilation, isometry == an isometric dilation of a quantum channel    *)
(*                              with a finite environment.                    *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(*    offdiagonal_hermitian == the block embedding is Hermitian.              *)
(*        offdiagonal_norm == its trace norm is twice the input trace norm.  *)
(*       linear_tensor_ext == linear maps agreeing on pure operator tensors  *)
(*                              agree on the whole tensor space.              *)
(* regroup_apply, regroup_tensor                                              *)
(*                           == regrouping laws for pure vectors and          *)
(*                              operators.                                    *)
(* ptrace2_discarded_cyclic, ptrace2_discarded_pinch                             *)
(*                           == partial-trace identities on a discarded      *)
(*                              tensor factor.                                *)
(*       stable_hp_bound == a trace-norm bound for a stabilized               *)
(*                              Hermiticity-preserving map.                   *)
(*       dilation_channel == tracing out the dilation environment recovers  *)
(*                              the channel.                                  *)
(* isometric_conjugate_trace == conjugation by an isometry preserves trace.  *)
(*               sandwich_sum == fixed operator sandwiches commute with a   *)
(*                              summable operator sum.                        *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences derive.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd mxnorm hermitian inhabited prodvect tensor tensor2 lfpred purification superop quantum hspace summable qreg qmem.
From quantum.example.relational Require Import cqstate.

Import hermitian tensor2 superop cqstate DefaultQMem.Exports Order.LTheory GRing.Theory Num.Def Num.Theory Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology numFieldNormedType.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope complex_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

(* HermitianBlock *)

Section Block.
Context{H : chsType}.
Let Q : chsType := 'Hs bool.
Let HQ := @default_tchsType H Q.
Definition offdiagonal (X : 'End(H)) : 'End(HQ) :=
  (@tenf H H Q Q HQ HQ X[>''false; ''true<]) +
  (@tenf H H Q Q HQ HQ X^A[>''true; ''false<]).
Lemma offdiagonal_hermitian X : offdiagonal X \is hermlf.
Proof.
apply/hermlfP;
  rewrite/offdiagonal linearD/= !tenf_adj !adj_outp adjfK;
  exact: addrC.
Qed.
Local Notation I := ('I_(dim H) * bool)%type.
Definition block_source_fun (X : 'End(H))(i : I) : HQ :=
  if i.2 then @tenv H Q HQ (svdf_u X i.1)(''true) else @tenv H Q HQ (svdf_v X i.1)(''false).
Definition block_target_fun (X : 'End(H))(i : I) : HQ :=
  if i.2 then @tenv H Q HQ (svdf_v X i.1)(''false) else @tenv H Q HQ (svdf_u X i.1)(''true).
Lemma block_source_dot X i j : [<block_source_fun X i; block_source_fun X j>] = (i == j)%:R.
Proof.
case: i => [i b];
  case: j => [j d];
  case: b;
  case: d;
  rewrite/block_source_fun/= tenv_dot t2tv_dot ?onb_dot/= ?mulr0 ?mulr1 ?andbT ?andbF.
  all : by rewrite xpair_eqE/= ?andbT ?andbF.
Qed.
Lemma block_target_dot X i j : [<block_target_fun X i; block_target_fun X j>] = (i == j)%:R.
Proof.
case: i => [i b];
  case: j => [j d];
  case: b;
  case: d;
  rewrite/block_target_fun/= tenv_dot t2tv_dot ?onb_dot/= ?mulr0 ?mulr1 ?andbT ?andbF.
  all : by rewrite xpair_eqE/= ?andbT ?andbF.
Qed.
Lemma block_card : #|{ : I}| = dim HQ.
Proof.
by rewrite card_prod card_ord card_bool dim_prod /Q - ihb_dim_cast card_bool.
Qed.
Definition block_source X : 'ONB(I; HQ) := ONB_Build (block_source_dot X)block_card.
Definition block_target X : 'ONB(I; HQ) := ONB_Build (block_target_dot X)block_card.
Lemma offdiagonal_svd X :
  offdiagonal X = sumoutp (fun i : I => svdf_d X i.1)(block_source X)(block_target X).
Proof.
apply/(intro_onb (block_source X)) => [[i b]].
rewrite sumoutp_apply.
case: b;
  rewrite/offdiagonal/block_source/block_target/block_source_fun/block_target_fun/= !lfunE/= !tenf_apply !outpE !t2tv_dot/= ?scale0r ?scale1r ?tenv0l ?tenv0r ?add0r ?addr0.
- by rewrite svdf_apply tenvZl tenv0 addr0.
- by rewrite svdf_applyV tenvZl tenv0 add0r.
Qed.
Lemma offdiagonal_norm X : trfnorm (offdiagonal X) = 2 * trfnorm X.
Proof.
rewrite offdiagonal_svd sumoutp_trfnorm pair_bigV/=.
under eq_bigr do rewrite big_bool/=.
by rewrite big_split/= - svdf_d_trfnorm mulr_natl mulr2n.
Qed.
End Block.

(* HPAlgebra *)

Section HPAlgebra.

Section HP.
Context{H K : chsType}(E : 'SO(H, K)).
Hypothesis hp : forall X, E X^A = (E X)^A.
Let Q : chsType := 'Hs bool.
Let HQ := @default_tchsType H Q.
Let KQ := @default_tchsType K Q.
Lemma block_map X :
  @tenso H K Q Q HQ KQ E \:1(offdiagonal X) =
  offdiagonal (E X).
Proof.
by rewrite/offdiagonal linearD/= !tenso_apply !soE hp.
Qed.
End HP.

Lemma tensor_adjoint{H K L : chsType}(E : 'SO(H, K))
  (hp : forall X, E X^A = (E X)^A)(X : 'End(@default_tchsType H L)) :
  @tenso H K L L (@default_tchsType H L)(@default_tchsType K L)E \:1 X^A =
  (@tenso H K L L (@default_tchsType H L)(@default_tchsType K L)E \:1 X)^A.
Proof.
rewrite[X](onb_lfun2 (tenv_onbasis _ hermeb hermeb)(tenv_onbasis _ hermeb hermeb))pair_big/= !linear_sum/=.
apply: eq_bigr => [[[i j][k l]]] _.
by rewrite !linearZ/= /tenv_fun/= - tenf_out tenf_adj !tenso_apply !soE hp tenf_adj.
Qed.
Lemma cp_adjoint{H K : chsType}(E : 'CP(H, K))X : E X^A = (E X)^A.
Proof.
rewrite !krausE linear_sum/=;
  apply: eq_bigr => i _.
by rewrite !adjf_comp adjfK !comp_lfunA.
Qed.

End HPAlgebra.

(* TensorRegrouping *)

Section TensorRegrouping.

Lemma linear_tensor_ext {U V : chsType}{UV : U ⊗ V}{W : lmodType C}
  (f g : {linear 'End(UV) -> W}) :
  (forall(A : 'End(U))(B : 'End(V)), f (@tenf U U V V UV UV A B) = g (@tenf U U V V UV UV A B)) -> f =1 g.
Proof.
move => eqfg X.
rewrite [X](onb_lfun2 (tenv_onbasis UV hermeb hermeb)(tenv_onbasis UV hermeb hermeb)).
rewrite pair_big/= !linear_sum/=;
  apply: eq_bigr => [[[a b][c d]]] _ /=.
by rewrite !linearZ/= /tenv_fun - tenf_out eqfg.
Qed.

Section Regrouping.
Context{H1 K1 H2 K2 : chsType}.
Let HK1 := @default_tchsType H1 K1.
Let HK2 := @default_tchsType H2 K2.
Let HH := @default_tchsType H1 H2.
Let KK := @default_tchsType K1 K2.
Let Source := @default_tchsType HK1 HK2.
Let Target := @default_tchsType HH KK.
Local Notation I := (('I_(dim H1) * 'I_(dim K1)) * ('I_(dim H2) * 'I_(dim K2)))%type.
Definition regroup_source : 'ONB(I; Source) :=
  @tenv_onbasis HK1 HK2 Source _ _
  (@tenv_onbasis H1 K1 HK1 _ _ eb eb)(@tenv_onbasis H2 K2 HK2 _ _ eb eb).
Definition regroup_target_fun (i : I) : Target :=
  @tenv HH KK Target (@tenv H1 H2 HH (eb i.1.1)(eb i.2.1))
  (@tenv K1 K2 KK (eb i.1.2)(eb i.2.2)).
Lemma regroup_target_dot i j : [<regroup_target_fun i; regroup_target_fun j>] = (i == j)%:R.
Proof.
case: i => [[a b][c d]];
  case: j => [[e f][g h]].
rewrite /regroup_target_fun/= !tenv_dot !onb_dot/=.
rewrite - !natrM !mulnb.
by rewrite andbACA.
Qed.
Lemma regroup_target_card : #|{ : I}| = dim Target.
Proof.
by rewrite !card_prod !card_ord !dim_prod mulnACA.
Qed.
Definition regroup_target : 'ONB(I; Target) := ONB_Build regroup_target_dot regroup_target_card.
Definition regroup : 'Hom(Source, Target) := sumoutp (fun _ => 1) regroup_source regroup_target.
Lemma regroup_giso : regroup \is gisolf.
Proof.
apply: sumoutp_giso => i;
  exact: normr1.
Qed.
Lemma regroup_basis i : regroup (regroup_source i) = regroup_target i.
Proof.
by rewrite /regroup sumoutp_apply scale1r.
Qed.
Lemma regroup_apply (u1 : H1)(v1 : K1)(u2 : H2)(v2 : K2) :
  regroup (@tenv HK1 HK2 Source (@tenv H1 K1 HK1 u1 v1)(@tenv H2 K2 HK2 u2 v2)) =
  @tenv HH KK Target (@tenv H1 H2 HH u1 u2)(@tenv K1 K2 KK v1 v2).
Proof.
pose z := @tenv HK1 HK2 Source (@tenv H1 K1 HK1 u1 v1)(@tenv H2 K2 HK2 u2 v2).
pose w := @tenv HH KK Target (@tenv H1 H2 HH u1 u2)(@tenv K1 K2 KK v1 v2).
change (regroup z = w).
rewrite [z](onb_vec regroup_source) [w](onb_vec regroup_target) linear_sum/=.
apply: eq_bigr => [[[a b][c d]]] _.
rewrite linearZ/= regroup_basis /regroup_source /regroup_target /regroup_target_fun /tenv_fun /z /w /= !tenv_dot.
by rewrite mulrACA.
Qed.
Lemma regroup_tensor (A1 : 'End(H1))(B1 : 'End(K1))(A2 : 'End(H2))(B2 : 'End(K2)) :
  regroup \o (@tenf HK1 HK1 HK2 HK2 Source Source
  (@tenf H1 H1 K1 K1 HK1 HK1 A1 B1)(@tenf H2 H2 K2 K2 HK2 HK2 A2 B2)) =
  (@tenf HH HH KK KK Target Target
  (@tenf H1 H1 H2 H2 HH HH A1 A2)(@tenf K1 K1 K2 K2 KK KK B1 B2)) \o regroup.
Proof.
apply/(intro_onb regroup_source) => [[[a b][c d]]].
by rewrite !lfunE/= /regroup_source /tenv_fun/= !tenf_apply !regroup_apply !tenf_apply.
Qed.
Lemma regroup_tensor_conjugate (A1 : 'End(H1))(B1 : 'End(K1))(A2 : 'End(H2))(B2 : 'End(K2)) :
  regroup \o (@tenf HK1 HK1 HK2 HK2 Source Source
  (@tenf H1 H1 K1 K1 HK1 HK1 A1 B1)(@tenf H2 H2 K2 K2 HK2 HK2 A2 B2)) \o regroup^A =
  (@tenf HH HH KK KK Target Target
  (@tenf H1 H1 H2 H2 HH HH A1 A2)(@tenf K1 K1 K2 K2 KK KK B1 B2)).
Proof.
have gr : regroup^A \o regroup = \1 /\ regroup \o regroup^A = \1 := elimT (@gisolfP Source Target regroup) regroup_giso.
have rr := gr.2.
by rewrite regroup_tensor - comp_lfunA rr comp_lfun1r.
Qed.
End Regrouping.

Section Swap.
Context{H K : chsType}.
Let HK := @default_tchsType H K.
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Let Source := @default_tchsType HK HK.
Let Target := @default_tchsType HH KK.
Lemma regroup_swap :
  (@regroup H K H K) \o (@swapf HK HK Source Source) =
  (@tenf HH HH KK KK Target Target (@swapf H H HH HH)(@swapf K K KK KK)) \o (@regroup H K H K).
Proof.
apply/(intro_onb (@regroup_source H K H K)) => [[[a b][c d]]].
rewrite !lfunE/= /regroup_source /tenv_fun /= swapfE.
by rewrite !regroup_apply tenf_apply !swapfE.
Qed.
End Swap.

End TensorRegrouping.

(* DiscardedPinching *)

Section DiscardedPinching.

Lemma linear_tensor_extP {U V : chsType}{UV : U ⊗ V}{W : lmodType C}
  (f g : 'End(UV) -> W) : linear f -> linear g ->
  (forall(A : 'End(U))(B : 'End(V)), f (@tenf U U V V UV UV A B) = g (@tenf U U V V UV UV A B)) -> f =1 g.
Proof.
move => lf lg;
  rewrite (linearlfE lf)(linearlfE lg);
  exact: linear_tensor_ext.
Qed.

Section Discarded.
Context{H K : chsType}.
Let HK := @default_tchsType H K.
Lemma ptrace2_discarded_cyclic (Y : 'End(K))(X : 'End(HK)) :
  @ptracef2 H H K HK HK ((@tenf H H K K HK HK \1 Y) \o X) =
  @ptracef2 H H K HK HK (X \o (@tenf H H K K HK HK \1 Y)).
Proof.
pose f (Z : 'End(HK)) := @ptracef2 H H K HK HK ((@tenf H H K K HK HK \1 Y) \o Z).
pose g (Z : 'End(HK)) := @ptracef2 H H K HK HK (Z \o (@tenf H H K K HK HK \1 Y)).
have ef : f =1 g.
  apply: linear_tensor_extP => [a u v|a u v|u v].
- by rewrite /f comp_lfunDr - comp_lfunZr !linearP.
- by rewrite /g comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /f /g !tenf_comp !comp_lfun1l !comp_lfun1r !ptracef2_tens lftraceC.
  exact: ef X.
Qed.
Lemma ptrace2_discarded_pinch (P : 'FP(K))(X : 'End(HK)) :
  let A := @tenf H H K K HK HK \1 (P : 'End(K)) in
  let B := @tenf H H K K HK HK \1 (cplmt P) in
  @ptracef2 H H K HK HK ((A \o X \o A) + (B \o X \o B)) = @ptracef2 H H K HK HK X.
Proof.
move => A B.
have aa : A \o A = A by rewrite /A tenf_comp comp_lfun1l projf_idem.
have bb : B \o B = B by rewrite /B tenf_comp comp_lfun1l projf_idem.
have ab : A + B = \1 by rewrite /A /B - tenfDr /cplmt addrCA subrr addr0 tenf11.
have pa : @ptracef2 H H K HK HK ((A \o X) \o A) = @ptracef2 H H K HK HK (X \o A).
  rewrite - (comp_lfunA A X A) /A ptrace2_discarded_cyclic - /A.
  by rewrite - (comp_lfunA X A A) aa.
have pb : @ptracef2 H H K HK HK ((B \o X) \o B) = @ptracef2 H H K HK HK (X \o B).
  rewrite - (comp_lfunA B X B) /B ptrace2_discarded_cyclic - /B.
  by rewrite - (comp_lfunA X B B) bb.
change (@ptracef2 H H K HK HK ((A \o X \o A) + (B \o X \o B)) = @ptracef2 H H K HK HK X).
rewrite linearD/= pa pb.
by rewrite - linearD - comp_lfunDr ab comp_lfun1r.
Qed.
Lemma ptrace2_projected_pairing (A : 'End(H))(P : 'FP(K))(X : 'End(HK)) :
  let F := @tenf H H K K HK HK \1 (P : 'End(K)) in
  \Tr(A \o (@ptracef2 H H K HK HK ((F \o X) \o F))) =
  \Tr((@tenf H H K K HK HK A (P : 'End(K))) \o X).
Proof.
move => F.
rewrite - (@ptracef2_comp1l H H H K HK HK HK) - trlf_ptrace2f.
rewrite comp_lfunA.
rewrite (lftraceC ((@tenf H H K K HK HK A \1) \o (F \o X)) F).
rewrite !comp_lfunA /F !tenf_comp comp_lfun1l comp_lfun1r.
by rewrite comp_lfun1r projf_idem.
Qed.
End Discarded.

End DiscardedPinching.

(* TensorAssociator *)

Section Three.
Context{H K V : chsType}.
Let HK := @default_tchsType H K.
Let KV := @default_tchsType K V.
Let Source := @default_tchsType HK V.
Let Target := @default_tchsType H KV.
Local Notation I := (('I_(dim H) * 'I_(dim K)) * 'I_(dim V))%type.
Definition associate_source : 'ONB(I; Source) :=
  @tenv_onbasis HK V Source _ _ (@tenv_onbasis H K HK _ _ eb eb) eb.
Definition associate_target_fun (i : I) : Target :=
  @tenv H KV Target (eb i.1.1)(@tenv K V KV (eb i.1.2)(eb i.2)).
Lemma associate_target_dot i j : [<associate_target_fun i; associate_target_fun j>] = (i == j)%:R.
Proof.
case: i => [[a b]c];
  case: j => [[d e]f].
rewrite /associate_target_fun/= !tenv_dot !onb_dot/= - !natrM !mulnb.
by rewrite andbA.
Qed.
Lemma associate_target_card : #|{ : I}| = dim Target.
Proof.
by rewrite !card_prod !card_ord !dim_prod mulnA.
Qed.
Definition associate_target : 'ONB(I; Target) := ONB_Build associate_target_dot associate_target_card.
Definition associate : 'Hom(Source, Target) := sumoutp (fun _ => 1)associate_source associate_target.
Lemma associate_giso : associate \is gisolf.
Proof.
apply: sumoutp_giso => i;
  exact: normr1.
Qed.
Definition associator : 'FGI(Source, Target) := GisoLf_Build associate_giso.
Lemma associate_basis i : associate (associate_source i) = associate_target i.
Proof.
by rewrite /associate sumoutp_apply scale1r.
Qed.
Lemma associate_apply (u : H)(v : K)(w : V) :
  associate (@tenv HK V Source (@tenv H K HK u v)w) =
  @tenv H KV Target u (@tenv K V KV v w).
Proof.
pose z := @tenv HK V Source (@tenv H K HK u v)w.
pose y := @tenv H KV Target u (@tenv K V KV v w).
change (associate z = y).
rewrite[z](onb_vec associate_source)[y](onb_vec associate_target)linear_sum/=.
apply: eq_bigr => [[[a b]c]] _.
rewrite linearZ/= associate_basis /associate_source /associate_target /associate_target_fun /tenv_fun /z /y/= !tenv_dot.
by rewrite mulrA.
Qed.
Lemma associate_tensor (A : 'End(H))(B : 'End(K))(D : 'End(V)) :
  associate \o (@tenf HK HK V V Source Source (@tenf H H K K HK HK A B)D) =
  (@tenf H H KV KV Target Target A (@tenf K K V V KV KV B D)) \o associate.
Proof.
apply/(intro_onb associate_source) => [[[a b]c]].
by rewrite !lfunE/= /associate_source /tenv_fun/= !tenf_apply !associate_apply !tenf_apply.
Qed.
Lemma associate_conjugate (A : 'End(H))(B : 'End(K))(D : 'End(V)) :
  associate \o (@tenf HK HK V V Source Source (@tenf H H K K HK HK A B)D) \o associate^A =
  @tenf H H KV KV Target Target A (@tenf K K V V KV KV B D).
Proof.
have gg : associate^A \o associate = \1 /\ associate \o associate^A = \1 :=
  elimT (@gisolfP Source Target associate)associate_giso.
by rewrite associate_tensor - comp_lfunA gg.2 comp_lfun1r.
Qed.
Lemma associate_discard (X : 'End(HK))(B : 'End(V)) :
  @ptracef2 H H KV Target Target (associate \o (@tenf HK HK V V Source Source X B) \o associate^A) =
  \Tr B *: (@ptracef2 H H K HK HK X).
Proof.
pose f (Z : 'End(HK)) := @ptracef2 H H KV Target Target (associate \o (@tenf HK HK V V Source Source Z B) \o associate^A).
pose g (Z : 'End(HK)) := \Tr B *: (@ptracef2 H H K HK HK Z).
have eq : f =1 g.
  apply: linear_tensor_extP => [r x y|r x y|A D].
- by rewrite /f linearPl/= comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /g linearP scalerDr !scalerA mulrC.
- by rewrite /f /g associate_conjugate !ptracef2_tens tenf_trlf scalerA mulrC.
  exact: eq X.
Qed.
End Three.

(* TensorSOAssociator *)

Section AssociateSO.
Context{H K L V : chsType}(E : 'SO(H, K)).
Let HL := @default_tchsType H L.
Let KL := @default_tchsType K L.
Let LV := @default_tchsType L V.
Let Source := @default_tchsType HL V.
Let Target := @default_tchsType KL V.
Let SourceA := @default_tchsType H LV.
Let TargetA := @default_tchsType K LV.
Let A := @associator H L V.
Let B := @associator K L V.
Definition assoc_left (X : 'End(Source)) : 'End(TargetA) :=
  formso B (@tenso HL KL V V Source Target (@tenso H K L L HL KL E \:1)\:1 X).
Definition assoc_right (X : 'End(Source)) : 'End(TargetA) :=
  @tenso H K LV LV SourceA TargetA E \:1(formso A X).
Lemma assoc_tenso (X : 'End(Source)) : assoc_left X = assoc_right X.
Proof.
have ext : forall(P : 'End(HL))(D : 'End(V)), assoc_left (@tenf HL HL V V Source Source P D) = assoc_right (@tenf HL HL V V Source Source P D).
  move => P D.
  pose f (Z : 'End(HL)) := assoc_left (@tenf HL HL V V Source Source Z D).
  pose g (Z : 'End(HL)) := assoc_right (@tenf HL HL V V Source Source Z D).
  have eq : f =1 g.
  apply: linear_tensor_extP => [r x y|r x y|X1 X2].
- by rewrite/f/assoc_left linearPl/= !linearP.
- by rewrite/g/assoc_right linearPl/= !linearP.
- by rewrite/f/g/assoc_left/assoc_right !tenso_apply !soE !associate_conjugate !tenso_apply !soE.
  exact: eq P.
  move: X;
    apply: linear_tensor_extP => [r x y|r x y|P D].
- by rewrite/assoc_left !linearP.
- by rewrite/assoc_right !linearP.
- exact: ext.
Qed.
End AssociateSO.

(* HPNormBridge *)

Section StableHP.
Context{H K : chsType}(E : 'SO(H, K)).
Hypothesis hp : forall X, E X^A = (E X)^A.
Let Q : chsType := 'Hs bool.
Let HH := @default_tchsType H H.
Let KH := @default_tchsType K H.
Let HQ := @default_tchsType H Q.
Let HHQ := @default_tchsType HH Q.
Let KHQ := @default_tchsType KH Q.
Let RefIn := @default_tchsType H HQ.
Let RefOut := @default_tchsType K HQ.
Let A := @associator H H Q.
Let B := @associator K H Q.
Let E0 : 'SO(HH, KH) := @tenso H K H H HH KH E \:1.
Let E1 : 'SO(RefIn, RefOut) := @tenso H K HQ HQ RefIn RefOut E \:1.
Lemma stable_hp_bound (X : 'End(HH)) :
  trfnorm (E0 X) <= ipqsonormH 1 1 E0 * trfnorm X.
Proof.
pose Z := offdiagonal X.
have hz : Z \is hermlf := offdiagonal_hermitian X.
pose ZH := HermLf_Build hz.
have wa : formlf A ZH \is hermlf := formlf_herm A ZH.
pose WA := HermLf_Build wa.
have bound := ipqsonormHP 1 1 E1 WA.
have outE : E1 WA = B \o offdiagonal (E0 X) \o B^A.
  rewrite /WA /ZH/= formlfE - formsoE - /(assoc_right E Z).
  rewrite - (assoc_tenso E Z)/assoc_left formsoE.
  by rewrite (block_map (@tensor_adjoint H K H E hp)X).
have inpE : trfnorm WA = 2 * trfnorm X.
  change (trfnorm (formlf A Z) = 2 * trfnorm X).
  by rewrite formlfE schfnormUr schfnormUl /Z offdiagonal_norm.
rewrite outE schfnormUr schfnormUl offdiagonal_norm inpE in bound.
have dims : (dim H <= dim HQ)%N.
  by rewrite/HQ dim_prod/Q - ihb_dim_cast card_bool muln2 - addnn leq_addr.
have eqh : ipqsonormH 1 1 E1 = ipqsonormH 1 1 E0.
  symmetry;
  exact: (@ipsonormH_stable_eq 1 H K E HH KH HQ RefIn RefOut dims).
rewrite eqh in bound.
move: bound;
  rewrite (mulrCA (ipqsonormH 1 1 E0) 2 (trfnorm X)).
by rewrite ler_pM2l//;
  exact: ltr0n.
Qed.
Lemma stable_hp_equal :
  stable_ipsonorm 1 E = ipqsonormH 1 1 E0.
Proof.
rewrite stable_ipsonorm.unlock;
  apply/le_anti/andP;
  split;
  last exact: ipqsonorm_geH.
have[X val] := ipqsonorm_exist 1 1 E0.
rewrite - val.
case nx : (trfnorm X == 0).
  have xz : X = 0 by apply: trfnorm0_eq0;
  exact/eqP.
  by rewrite xz !linear0 !normv0 invr0 mulr0 ipqsonormH_ge0.
have xp : 0 < trfnorm X by rewrite lt0r nx/= normv_ge0.
by rewrite ler_pdivrMr//;
  exact: stable_hp_bound.
Qed.
End StableHP.

(* DiamondReference *)

Section Optimizer.
Context{H K : chsType}(E : 'SO(H, K)).
Hypothesis hp : forall X, E X^A = (E X)^A.
Let HH := @default_tchsType H H.
Let KH := @default_tchsType K H.
Let E0 : 'SO(HH, KH) := @tenso H K H H HH KH E \:1.
Lemma density_optimizer :
  exists rho : 'End(HH), rho \is den1lf /\ trfnorm (E0 rho) = stable_ipsonorm 1 E.
Proof.
have eqh := stable_hp_equal hp.
have[u pu] := ipsonormH_exist_out 1 E0.
case nz : (trfnorm[>u; u<] == 0).
- have hn : ipqsonormH 1 1 E0 = 0 by move: pu;
    rewrite (eqP nz)invr0 mulr0 => <- .
  have ez : E0 = 0 := ipqsonormH0_eq0 hn.
  exists[>default_eb HH;
    default_eb HH<];
    split;
    first exact: is_den1lf.
  by rewrite eqh hn ez soE normv0.
- have tn : 0 < trfnorm[>u;
    u<] by rewrite lt0r nz normv_ge0.
  pose rho := ((trfnorm[>u; u<])^-1)%R *: [>u;
    u<].
  exists rho;
    split.
  + apply/den1lfP;
      split.
    * apply: psdlfZ;
        [by rewrite invr_ge0; exact: normv_ge0|exact: outp_psd].
    * by rewrite/rho linearZ/= - (trfnorm_psd (outp_psd u))mulVf// nz.
  + by rewrite/rho linearZ/= normvZ ger0_norm ?invr_ge0 ?normv_ge0// mulrC pu - eqh.
Qed.
End Optimizer.

(* FiniteStinespring *)

Section Dilation.
Context {H K : chsType}.
Variable E : 'QC(H, K).
Let F := [the finType of 'I_(dim H * dim K)].
Let Env := 'Hs ('I_(dim H * dim K).+1).
Definition env_index (i : 'I_(dim H * dim K)) : 'I_(dim H * dim K).+1 := widen_ord (leqnSn _) i.
Lemma env_index_inj : injective env_index.
Proof.
move => i j h;
  apply/val_inj;
  exact (congr1 (fun k : 'I_(dim H * dim K).+1 => nat_of_ord k) h).
Qed.
Let Out := @default_tchsType K Env.
Let L := krausop E.
Definition value (v : H) : Out := \sum_i @tenv K Env Out (L i v) (''(env_index i)).
Definition dilation : 'Hom(H, Out) := sumoutp (fun _ => 1) hermeb (fun i => value (hermeb i)).
Lemma value_linear : linear value.
Proof.
move => a u v;
  rewrite /value scaler_sumr - big_split.
apply: eq_bigr => i _;
  by rewrite linearP/= tenvPl.
Qed.
Lemma dilationE v : dilation v = value v.
Proof.
rewrite {1}[v](onb_vec hermeb) linear_sum/= /dilation.
under eq_bigr do rewrite linearZ/= sumoutp_apply scale1r.
rewrite {2}[v](onb_vec hermeb) (linearlfE value_linear) linear_sum/=.
apply: eq_bigr => i _;
  rewrite (linearlfE value_linear) linearZ.
reflexivity.
Qed.
Lemma dilation_dot u v : [<dilation u; dilation v>] = [<u; v>].
Proof.
rewrite !dilationE /value dotp_suml;
  under eq_bigr do rewrite dotp_sumr.
transitivity (\sum_i [<L i u; L i v>]).
  apply: eq_bigr => i _.
  under eq_bigr do rewrite tenv_dot t2tv_dot (inj_eq env_index_inj).
  rewrite (bigD1 i)//= eqxx mulr1 big1 ?addr0// => j /negPf ji.
  by rewrite eq_sym ji mulr0.
have tp := eqP (krausop_tp E).
have tv := congr1 (fun f : 'End(H) => [<u; f v>]) tp.
rewrite sum_lfunE dotp_sumr lfunE in tv.
move: tv;
  under eq_bigr do rewrite comp_lfunE adj_dotEr.
by [].
Qed.
Lemma dilation_isometry : dilation \is isolf.
Proof.
apply/isolf_dotP => u;
  exact: dilation_dot.
Qed.
Definition isometry : 'FI(H, Out) := IsoLf_Build dilation_isometry.
Lemma dilation_channel_outp u v : @ptracef2 K K Env Out Out (dilation \o [>u; v<] \o dilation^A) = E [>u; v<].
Proof.
rewrite outp_compr outp_compl adjfK !dilationE /value outp_suml linear_sum/=.
under eq_bigr do rewrite outp_sumr linear_sum/=.
rewrite krausE.
apply: eq_bigr => i _.
under eq_bigr do rewrite ptracef2_outp t2tv_dot (inj_eq env_index_inj).
rewrite (bigD1 i)//= eqxx scale1r big1 ?addr0//.
  move => j /negPf ji;
  by rewrite ji scale0r.
by rewrite outp_compr outp_compl adjfK.
Qed.
Lemma dilation_channel X : @ptracef2 K K Env Out Out (dilation \o X \o dilation^A) = E X.
Proof.
rewrite [X](onb_lfun2 hermeb hermeb) !linear_sum/= !linear_suml !linear_sum/=.
apply: eq_bigr => i _;
  rewrite linear_sumr linear_suml !linear_sum/=.
apply: eq_bigr => j _;
  rewrite - comp_lfunZr - comp_lfunZl linearZ/= linearZ/=.
by rewrite dilation_channel_outp.
Qed.
End Dilation.

Section Four.
Context{H K V W : chsType}{Z : lmodType C}.
Let HK := @default_tchsType H K.
Let VW := @default_tchsType V W.
Let Full := @default_tchsType HK VW.
Lemma linear_four_tensor_ext (f g : 'End(Full) -> Z) : linear f -> linear g ->
  (forall(a : 'End(H))(b : 'End(K))(c : 'End(V))(d : 'End(W)),
  f (@tenf HK HK VW VW Full Full (@tenf H H K K HK HK a b)(@tenf V V W W VW VW c d)) =
  g (@tenf HK HK VW VW Full Full (@tenf H H K K HK HK a b)(@tenf V V W W VW VW c d))) -> f =1 g.
Proof.
move => lf lg eqfg.
apply: linear_tensor_extP => //A B.
pose fa (A : 'End(HK)) := f (@tenf HK HK VW VW Full Full A B).
pose ga (A : 'End(HK)) := g (@tenf HK HK VW VW Full Full A B).
have ea : fa =1 ga.
  apply: linear_tensor_extP => [r x y|r x y|a b].
- by rewrite /fa tenfPl lf.
- by rewrite /ga tenfPl lg.
  pose fb (B : 'End(VW)) := f (@tenf HK HK VW VW Full Full (@tenf H H K K HK HK a b) B).
  pose gb (B : 'End(VW)) := g (@tenf HK HK VW VW Full Full (@tenf H H K K HK HK a b) B).
  have eb : fb =1 gb.
  apply: linear_tensor_extP => [r x y|r x y|c d].
- by rewrite /fb tenfPr lf.
- by rewrite /gb tenfPr lg.
- exact: eqfg.
  exact: eb B.
  exact: ea A.
Qed.
End Four.

(* InverseRegrouping *)

Section Four.
Context{H K V W : chsType}.
Let HK := @default_tchsType H K.
Let VW := @default_tchsType V W.
Let HV := @default_tchsType H V.
Let KW := @default_tchsType K W.
Let Source := @default_tchsType HK VW.
Let Target := @default_tchsType HV KW.
Let U := @regroup H K V W.
Lemma unregroup_giso : U^A \is gisolf.
Proof.
by rewrite gisolf_adj;
  exact: regroup_giso.
Qed.
Definition unregroup : 'FGI(Target, Source) := GisoLf_Build unregroup_giso.
Lemma unregroup_elementary (a : 'End(H))(b : 'End(K))(c : 'End(V))(d : 'End(W)) :
  unregroup \o (@tenf HV HV KW KW Target Target
  (@tenf H H V V HV HV a c)(@tenf K K W W KW KW b d)) \o unregroup^A =
  @tenf HK HK VW VW Source Source
  (@tenf H H K K HK HK a b)(@tenf V V W W VW VW c d).
Proof.
have gg : U^A \o U = \1 /\ U \o U^A = \1 := elimT (@gisolfP Source Target U) regroup_giso.
change (U^A \o (@tenf HV HV KW KW Target Target
  (@tenf H H V V HV HV a c)(@tenf K K W W KW KW b d)) \o (U^A)^A =
  @tenf HK HK VW VW Source Source
  (@tenf H H K K HK HK a b)(@tenf V V W W VW VW c d)).
rewrite adjfK - (@regroup_tensor_conjugate H K V W a b c d).
rewrite - !comp_lfunA gg.1 comp_lfun1r !comp_lfunA gg.1 comp_lfun1l.
reflexivity.
Qed.
End Four.

Section IsometricTrace.
Context{U V : chsType}(f : 'FGI(U, V)).
Lemma conjugate_trace (X : 'End(U)) : \Tr(f \o X \o f^A) = \Tr X.
Proof.
by rewrite lftraceC comp_lfunA gisofEl comp_lfun1l.
Qed.
Lemma conjugate_pairing (A X : 'End(U)) :
  \Tr((f \o A \o f^A) \o (f \o X \o f^A)) = \Tr(A \o X).
Proof.
rewrite - !comp_lfunA (comp_lfunA f^A f (X \o f^A)) gisofEl comp_lfun1l.
rewrite (comp_lfunA A X f^A) (comp_lfunA f (A \o X) f^A).
exact: conjugate_trace.
Qed.
End IsometricTrace.

(* IsometricAlgebra *)

Section Isometry.
Context{U V : chsType}(f : 'FI(U, V)).
Lemma isometric_conjugate_psd (X : 'End(U)) : X \is psdlf -> f \o X \o f^A \is psdlf.
Proof.
move => px;
  rewrite psdlfE;
  exact: gef0_formfV (psdlf_ge0 px).
Qed.
Lemma isometric_conjugate_trace (X : 'End(U)) : \Tr(f \o X \o f^A) = \Tr X.
Proof.
by rewrite lftraceC comp_lfunA isofE comp_lfun1l.
Qed.
Lemma isometric_conjugate_den1 (X : 'End(U)) : X \is den1lf -> f \o X \o f^A \is den1lf.
Proof.
move => dx;
  apply/den1lfP;
  split;
  first exact: isometric_conjugate_psd (den1lf_psd dx).
by rewrite isometric_conjugate_trace (den1lf_trlf dx).
Qed.
Lemma isometric_conjugate_cancel (X : 'End(U)) :
  f^A \o (f \o X \o f^A) \o f = X.
Proof.
by rewrite - !comp_lfunA (comp_lfunA f^A f (X \o (f^A \o f))) !isofE comp_lfun1l comp_lfun1r.
Qed.
Lemma isometric_pairing (A X : 'End(U)) :
  \Tr((f \o A \o f^A) \o (f \o X \o f^A)) = \Tr(A \o X).
Proof.
rewrite - !comp_lfunA (comp_lfunA f^A f (X \o f^A)) isofE comp_lfun1l.
rewrite (comp_lfunA A X f^A) (comp_lfunA f (A \o X) f^A).
exact: isometric_conjugate_trace.
Qed.
End Isometry.

Section Append.
Context{H K : chsType}.
Let HK := @default_tchsType H K.
Variable u : 'NS(K).
Definition append : 'Hom(H, HK) := sumoutp (fun _ => 1)hermeb (fun i => @tenv H K HK (hermeb i)u).
Lemma appendE v : append v = @tenv H K HK v u.
Proof.
rewrite{1}[v](onb_vec hermeb)linear_sum/=.
under eq_bigr do rewrite linearZ/= /append sumoutp_apply scale1r.
rewrite{2}[v](onb_vec hermeb)linear_suml/=.
by apply: eq_bigr => i _;
  rewrite tenvZl.
Qed.
Lemma append_iso : append \is isolf.
Proof.
apply/isolf_dotP => v;
  by rewrite !appendE tenv_dot ns_dot mulr1.
Qed.
Definition append_isometry : 'FI(H, HK) := IsoLf_Build append_iso.
Lemma append_conjugate (X : 'End(H)) :
  append \o X \o append^A = @tenf H H K K HK HK X[>u; u<].
Proof.
rewrite[X](onb_lfun2 hermeb hermeb) pair_big !linear_sumr !linear_suml/=.
apply: eq_bigr => [[i j]] _.
rewrite - comp_lfunZr - comp_lfunZl tenfZl.
congr (_ *: _).
by rewrite outp_compr outp_compl adjfK !appendE tenf_out.
Qed.
End Append.

Section Unassociate.
Context{H K L : chsType}.
Let HK := @default_tchsType H K.
Let KL := @default_tchsType K L.
Let Source := @default_tchsType HK L.
Let Target := @default_tchsType H KL.
Let A := @associator H K L.
Lemma unassociate_giso : A^A \is gisolf.
Proof.
by rewrite gisolf_adj;
  exact: is_gisolf.
Qed.
Definition unassociate : 'FGI(Target, Source) := GisoLf_Build unassociate_giso.
Lemma unassociate_tensor (X : 'End(H))(B : 'End(K))(D : 'End(L)) :
  unassociate \o (@tenf H H KL KL Target Target X (@tenf K K L L KL KL B D)) \o unassociate^A =
  @tenf HK HK L L Source Source (@tenf H H K K HK HK X B)D.
Proof.
change (A^A \o (@tenf H H KL KL Target Target X (@tenf K K L L KL KL B D)) \o (A^A)^A =
  @tenf HK HK L L Source Source (@tenf H H K K HK HK X B)D).
rewrite adjfK - (@associate_conjugate H K L X B D).
exact: isometric_conjugate_cancel.
Qed.
Lemma unassociate_discard (X : 'End(H))(P : 'End(KL)) :
  @ptracef2 HK HK L Source Source (unassociate \o (@tenf H H KL KL Target Target X P) \o unassociate^A) =
  @tenf H H K K HK HK X (@ptracef2 K K L KL KL P).
Proof.
pose f (Z : 'End(KL)) := @ptracef2 HK HK L Source Source (unassociate \o (@tenf H H KL KL Target Target X Z) \o unassociate^A).
pose g (Z : 'End(KL)) := @tenf H H K K HK HK X (@ptracef2 K K L KL KL Z).
have eq : f =1 g.
  apply: linear_tensor_extP => [r x y|r x y|B D].
- by rewrite /f linearPr/= comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /g linearP linearPr.
- by rewrite /f /g unassociate_tensor !ptracef2_tens tenfZr.
  exact: eq P.
Qed.
End Unassociate.

(* RegroupMarginals *)

Section Four.
Context{H K : chsType}.
Let HK := @default_tchsType H K.
Let HH := @default_tchsType H H.
Let KK := @default_tchsType K K.
Let Source := @default_tchsType HK HK.
Let Target := @default_tchsType HH KK.
Let U := @regroup H K H K.
Lemma regroup_retained_left (W : 'End(Source)) :
  @ptracef2 H H H HH HH (@ptracef2 HH HH KK Target Target (U \o W \o U^A)) =
  @ptracef2 H H K HK HK (@ptracef2 HK HK HK Source Source W).
Proof.
pose f (Z : 'End(Source)) := @ptracef2 H H H HH HH (@ptracef2 HH HH KK Target Target (U \o Z \o U^A)).
pose g (Z : 'End(Source)) := @ptracef2 H H K HK HK (@ptracef2 HK HK HK Source Source Z).
have ef : f =1 g.
  apply: linear_four_tensor_ext => [r x y|r x y|a b c d].
- by rewrite /f comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /g !linearP.
- rewrite /f /g /U regroup_tensor_conjugate !ptracef2_tens !tenf_trlf !linearZ/= !ptracef2_tens !scalerA.
    congr (_ *: _);
    ring.
  exact: ef W.
Qed.
Lemma regroup_retained_right (W : 'End(Source)) :
  @ptracef1 H H H HH HH (@ptracef2 HH HH KK Target Target (U \o W \o U^A)) =
  @ptracef2 H H K HK HK (@ptracef1 HK HK HK Source Source W).
Proof.
pose f (Z : 'End(Source)) := @ptracef1 H H H HH HH (@ptracef2 HH HH KK Target Target (U \o Z \o U^A)).
pose g (Z : 'End(Source)) := @ptracef2 H H K HK HK (@ptracef1 HK HK HK Source Source Z).
have ef : f =1 g.
  apply: linear_four_tensor_ext => [r x y|r x y|a b c d].
- by rewrite /f comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl !linearP.
- by rewrite /g !linearP.
- rewrite /f /g /U regroup_tensor_conjugate !ptracef2_tens !ptracef1_tens !tenf_trlf !linearZ/= !ptracef1_tens !ptracef2_tens !scalerA.
    congr (_ *: _);
    ring.
  exact: ef W.
Qed.
End Four.

(* SandwichSeries *)

Section Series.
Context {I : countType}{H : chsType}.
Lemma sandwich_sum (P : 'End(H)) (d : I -> 'End(H)) (sd : summable d) :
  P \o sum d \o P = sum (fun i => P \o d i \o P).
Proof.
have ls : linear (fun X : 'End(H) => P \o X \o P).
  move => c x y;
  by rewrite comp_lfunDr - comp_lfunZr comp_lfunDl - comp_lfunZl.
change ((fun X : 'End(H) => P \o X \o P)(sum (Summable.build sd)) = sum (fun i => P \o d i \o P)).
by rewrite (linearlfE ls) summable_linear_sum.
Qed.
End Series.
