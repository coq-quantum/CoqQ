(**md**************************************************************************)
(* # Extended assertions and classical-quantum expectation                    *)
(*                                                                            *)
(* Effect assertions and extended Hermitian costs share CQ-state expectation *)
(* laws. A finite-domain projector records where an extended cost is finite. *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*       semantic_assertion == effect-valued functions with their pointwise  *)
(*                              order and increasing-chain supremum.         *)
(*         definable_assertion == effect assertions with countable range and *)
(*                              definable fibers.                             *)
(*                     block == a finite-domain projector and an operator.   *)
(*                 assertion == classical-indexed families of blocks.        *)
(*                admissible == Hermitian costs with a common finite lower  *)
(*                              bound on their finite domains.                *)
(*        nonnegative, bounded == nonnegative and uniformly bounded          *)
(*                              subclasses of assertions.                     *)
(*      qualitative_predicate == projector-valued functions.                 *)
(*                 projective == zero cost on the satisfying subspace and   *)
(*                              positive infinity outside it.                 *)
(*                    expect == extended expectation of admissible costs,    *)
(*                              subtracting and restoring a finite lower     *)
(*                              bound.                                        *)
(*       weighted_block_mean == shifted weighted extended costs; the mean    *)
(*                              laws require normalized weights and a common *)
(*                              finite lower bound.                           *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(*            effect_embedding_statement == effects give bounded             *)
(*                              nonnegative assertions.                       *)
(*       block_order_form_statement == order of Hermitian blocks is           *)
(*                              characterized by their extended forms.        *)
(*      block_order_trace_statement == order of Hermitian blocks is           *)
(*                              characterized on positive operator inputs.    *)
(*       projective_zero_statement == zero projective expectation             *)
(*                              characterizes support for well-formed states.*)
(* Shift, scale, sum, pullback, and approximation theories establish their    *)
(* admissibility and expectation laws under the hypotheses stated below.    *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets functions
  cardinality fsbigop.
From mathcomp.analysis Require Import topology normedtype sequences ereal esum derive.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd mxnorm
  hermitian inhabited prodvect tensor tensor2 purification lfpred superop quantum hspace summable qreg qmem cpo.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate tensor_support.

Import hermitian tensor2 superop DefaultQMem.Exports Order.TTheory numFieldNormedType.Exports.
Import Order.LTheory GRing.Theory Num.Def Num.Theory.
Import Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology complex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.
Local Open Scope ring_scope.
Local Open Scope complex_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
(* Classical-quantum assertions and expectation, following Feng and Ying,
   Definitions 3.5 and 3.7. See PROOF_NOTES.md and README.md. *)

(* Approved domain repair, 2026-10-03: limits use all effect-valued
   functions; the paper's countable/definable assertions remain below. *)

Section SemanticAssertions.
Context {I : choiceType} {H : chsType}.

Definition semantic_assertion := I -> 'FO(H).
Definition semantic_le (P Q : semantic_assertion) :=
  forall i, (P i : 'End(H)) ⊑ (Q i : 'End(H)).
Definition semantic_bottom : semantic_assertion := fun _ => (0%:VF : 'FO(H)).
Definition semantic_top : semantic_assertion := fun _ => (\1 : 'FO(H)).
Definition semantic_chain (c : nat -> semantic_assertion) :=
  forall n, semantic_le (c n) (c n.+1).
Definition semantic_sup (c : nat -> semantic_assertion) : semantic_assertion :=
  fun i => LfunCPO.oflub (fun n => c n i).

Lemma semantic_le_refl P : semantic_le P P.
Proof. by move=>i. Qed.

Lemma semantic_le_trans P Q R :
  semantic_le P Q -> semantic_le Q R -> semantic_le P R.
Proof. by move=>PQ QR i; exact: le_trans (PQ i) (QR i). Qed.

Lemma semantic_le_anti P Q : semantic_le P Q -> semantic_le Q P -> P = Q.
Proof.
move=>PQ QP; apply/funext=>i; apply/val_inj/le_anti/andP.
by split; [apply: PQ | apply: QP].
Qed.

Lemma semantic_bottom_le P : semantic_le semantic_bottom P.
Proof. by move=>i; apply: obsf_ge0. Qed.

Lemma semantic_le_top P : semantic_le P semantic_top.
Proof. by move=>i; apply: obsf_le1. Qed.

Lemma semantic_point_chain c : semantic_chain c ->
  forall i, chain (fun n => c n i).
Proof. by move=>inc i n; rewrite leEsub; apply: inc. Qed.

Lemma semantic_sup_upper c : semantic_chain c ->
  forall n, semantic_le (c n) (semantic_sup c).
Proof.
move=>inc n i; move: (LfunCPO.oflub_ub (semantic_point_chain inc i) n).
by rewrite leEsub.
Qed.

Lemma semantic_sup_least c Q : semantic_chain c ->
  (forall n, semantic_le (c n) Q) -> semantic_le (semantic_sup c) Q.
Proof.
move=>inc bound i.
have B : forall n, c n i ⊑ Q i by move=>n; rewrite leEsub; apply: bound.
move: (LfunCPO.oflub_least (semantic_point_chain inc i) B).
by rewrite leEsub.
Qed.

Theorem semantic_omega_cpo :
  (forall P, semantic_le semantic_bottom P) /\
  (forall c, semantic_chain c ->
    (forall n, semantic_le (c n) (semantic_sup c)) /\
    (forall Q, (forall n, semantic_le (c n) Q) -> semantic_le (semantic_sup c) Q)).
Proof.
split; first exact: semantic_bottom_le.
move=>c inc; split.
  exact: semantic_sup_upper inc.
by move=>Q bound; exact: semantic_sup_least inc bound.
Qed.

End SemanticAssertions.

Section Assertions.
Context {I : choiceType} {H : chsType}.
Variable (Formula : Type) (holds : Formula -> I -> Prop).

Record definable_assertion := DefinableAssertion {
  assertion_value : I -> 'FO(H);
  assertion_countable :
    countable [set A | exists i, assertion_value i = A];
  assertion_definable : forall A,
    (exists i, assertion_value i = A) ->
    exists p, forall i, holds p i <-> assertion_value i = A
}.

Coercion assertion_value : definable_assertion >-> Funclass.

Definition assertion_le (P Q : definable_assertion) :=
  forall i, (P i : 'End(H)) ⊑ (Q i : 'End(H)).

Lemma assertion_le_refl (P : definable_assertion) : assertion_le P P.
Proof. by move=>i. Qed.

Lemma assertion_le_trans (P Q R : definable_assertion) :
  assertion_le P Q -> assertion_le Q R -> assertion_le P R.
Proof. by move=>PQ QR i; apply: (le_trans (PQ i) (QR i)). Qed.

End Assertions.

Section Expectation.
Context {I : choiceType} {H : chsType}.
Implicit Type (P Q : I -> 'FO(H)) (rho : {vdistr I -> 'End(H)}).

Definition expect_term P rho i := \Tr (P i \o rho i).

Lemma expect_term_ge0 P rho i : 0 <= expect_term P rho i.
Proof. by apply/trlfM_ge0; [apply: obsf_ge0 | apply: vdistr_ge0]. Qed.

Lemma expect_term_le_trace P rho i : expect_term P rho i <= \Tr (rho i).
Proof.
rewrite /expect_term -{2}(comp_lfun1l (rho i)).
apply/(lef_psdtr (P i) (\1)); first apply: obsf_le1.
by rewrite psdlfE; apply: vdistr_ge0.
Qed.

Lemma expect_term_norm_le P rho i : `|expect_term P rho i| <= `|rho i|.
Proof.
rewrite ger0_norm ?expect_term_ge0// psd_trfnorm.
by rewrite psdlfE; apply: vdistr_ge0.
apply: expect_term_le_trace.
Qed.

Lemma expect_summable P rho : summable (expect_term P rho).
Proof.
apply: psum_ubounded_summable.
move: (summable_bounded (rho : {summable I -> 'End(H)}))=>[M _ BM].
exists M=>J; apply: (le_trans _ (BM J)).
by rewrite /psum; apply: ler_sum=>i _; apply: expect_term_norm_le.
Qed.

Definition effect_expect P rho : C := sum (expect_term P rho).

Lemma expect_ge0 P rho : 0 <= effect_expect P rho.
Proof.
rewrite /effect_expect /sum; apply: etlim_ge.
exact: (summable_cvg (f := Summable.build (expect_summable P rho))).
by move=>J; rewrite /psum; apply: sumr_ge0=>i _; apply: expect_term_ge0.
Qed.

Lemma expect_le_trace P rho : effect_expect P rho <= \Tr (sum rho).
Proof.
rewrite /effect_expect /sum; apply: etlim_le.
exact: (summable_cvg (f := Summable.build (expect_summable P rho))).
move=>J; apply: (le_trans (y := \Tr (psum rho J))).
rewrite /psum linear_sum/=; apply: ler_sum=>i _.
apply: expect_term_le_trace.
by apply/lef_trlf/psum_vdistr_lev_sum.
Qed.

Lemma expect_le1 P rho : effect_expect P rho <= 1.
Proof.
apply: (le_trans (expect_le_trace P rho)).
rewrite -psd_trfnorm; first by rewrite psdlfE; apply: vdistr_sum_ge0.
apply: vdistr_sum_le1.
Qed.

Lemma expect_real P rho : effect_expect P rho \is Num.real.
Proof. apply/ger0_real/expect_ge0. Qed.

Lemma expect_mono P Q rho :
  (forall i, (P i : 'End(H)) ⊑ (Q i : 'End(H))) ->
  effect_expect P rho <= effect_expect Q rho.
Proof.
move=>PQ; rewrite /effect_expect /sum; apply: ler_etlim.
exact: (summable_cvg (f := Summable.build (expect_summable P rho))).
exact: (summable_cvg (f := Summable.build (expect_summable Q rho))).
move=>J; rewrite /psum; apply: ler_sum=>i _.
rewrite /expect_term; move: (PQ (val i))=>/lef_psdtr Pi; apply: Pi.
by rewrite psdlfE; apply: vdistr_ge0.
Qed.

Lemma expect_zero rho : effect_expect (fun _ => (0%:VF : 'FO(H))) rho = 0.
Proof.
rewrite /effect_expect /expect_term.
have -> : (fun i => \Tr (0%:VF \o rho i)) = (fun _ : I => (0 : C)).
  by apply/funext=>i; rewrite comp_lfun0l linear0.
apply: summable_sum_cst0.
Qed.

Lemma expect_identity rho :
  effect_expect (fun _ => (\1 : 'FO(H))) rho = \Tr (sum rho).
Proof.
rewrite /effect_expect /expect_term.
have -> : (fun i => \Tr (\1 \o rho i)) = (@lftrace H \o rho)%FUN.
  by apply/funext=>i; rewrite comp_lfun1l.
symmetry; apply: summable_linear_sumG.
exists 1; split=>// v; rewrite mul1r; apply: trlf_trfnorm.
Qed.

Lemma expect_singleton P rho i :
  (forall j, j != i -> rho j = 0) ->
  effect_expect P rho = \Tr (P i \o rho i).
Proof.
move=>single; rewrite /effect_expect (fin_supp_sum (S := [fset i]%fset)) ?psum1//.
by move=>j; rewrite inE=>/single rj; rewrite /expect_term rj comp_lfun0r linear0.
Qed.

Definition mask (b : pred I) P : I -> 'FO(H) :=
  fun i => if b i then P i else (0%:VF : 'FO(H)).

Definition conditional (b : pred I) P Q : I -> 'FO(H) :=
  fun i => if b i then P i else Q i.

Lemma expect_mask_le (b : pred I) P rho : effect_expect (mask b P) rho <= effect_expect P rho.
Proof.
apply: expect_mono=>i; rewrite /mask; case: (b i)=>//.
apply: obsf_ge0.
Qed.

Lemma expect_mask_true P rho : effect_expect (mask predT P) rho = effect_expect P rho.
Proof. by []. Qed.

Lemma expect_mask_false P rho : effect_expect (mask pred0 P) rho = 0.
Proof. exact: expect_zero. Qed.

Lemma expect_conditional (b : pred I) P Q rho :
  effect_expect (conditional b P Q) rho =
    effect_expect (mask b P) rho + effect_expect (mask (predC b) Q) rho.
Proof.
rewrite /effect_expect -(summable_sumD
  (Summable.build (expect_summable (mask b P) rho))
  (Summable.build (expect_summable (mask (predC b) Q) rho))).
congr (sum _); apply/funext=>i.
by rewrite /= /expect_term /conditional /mask /=;
  case: (b i); rewrite comp_lfun0l linear0 ?add0r ?addr0.
Qed.

Definition complement P : I -> 'FO(H) :=
  fun i => ObsLf_Build (cplmt_obs (P i)).

Lemma expect_complement_sum P rho :
  effect_expect (complement P) rho + effect_expect P rho = \Tr (sum rho).
Proof.
rewrite -(expect_identity rho) /effect_expect -(summable_sumD
  (Summable.build (expect_summable (complement P) rho))
  (Summable.build (expect_summable P rho))).
congr (sum _); apply/funext=>i.
by rewrite /= /expect_term /complement /= /cplmt
  linearBl /= linearB /= subrK.
Qed.

Lemma expect_complement P rho :
  effect_expect (complement P) rho = \Tr (sum rho) - effect_expect P rho.
Proof. by rewrite -(expect_complement_sum P rho) addrK. Qed.

End Expectation.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section Algebra.
Context {I : choiceType} {H : chsType}.

Lemma expect_finite_linear (J : finType) (w : J -> C)
    (F : J -> I -> 'FO(H)) (P : I -> 'FO(H))
    (rho : @state I H) :
  (forall i, (P i : 'End(H)) = \sum_j w j *: (F j i : 'End(H))) ->
  effect_expect P rho = \sum_j w j * effect_expect (F j) rho.
Proof.
move=>PE.
pose terms j := w j *: Summable.build (expect_summable (F j) rho).
have E : expect_term P rho = (\sum_j terms j : {summable I -> C}).
  apply/funext=>i; rewrite summable_sumE /expect_term PE linear_sumlz /= linear_sum /=.
  apply: eq_bigr=>j _; rewrite /terms /= /expect_term.
  by rewrite linearZl /= linearZ /=.
rewrite /effect_expect E summable_sum_sum.
apply: eq_bigr=>j _; by rewrite /terms summable_sumZ.
Qed.

Lemma mask_le (p : pred I) (P Q : I -> 'FO(H)) :
  semantic_le P Q -> semantic_le (mask p P) (mask p Q).
Proof. by move=>PQ i; rewrite /mask; case: (p i)=>//; apply: PQ. Qed.

Lemma mask_or_le (p q : pred I) (P Q : I -> 'FO(H)) :
  semantic_le (mask p P) Q -> semantic_le (mask q P) Q ->
  semantic_le (mask (predU p q) P) Q.
Proof.
move=>pQ qQ i.
change (((if p i || q i then P i else (0%:VF : 'FO(H))) : 'End(H)) ⊑ Q i).
case Ep: (p i)=>/=.
- by move: (pQ i); rewrite /mask Ep.
- case Eq: (q i)=>/=; last exact: obsf_ge0.
  by move: (qQ i); rewrite /mask Eq.
Qed.

Lemma mask_disjoint_sum_le (p q : pred I) (P Q R S : I -> 'FO(H)) :
  (forall i, q i -> ~~ p i) ->
  (forall i, (S i : 'End(H)) = (mask p P i : 'End(H)) + (mask q Q i : 'End(H))) ->
  semantic_le (mask p P) R -> semantic_le (mask q Q) R -> semantic_le S R.
Proof.
move=>disj SE pR qR i; rewrite SE /mask.
case Eq: (q i).
- have Ep : p i = false := negPf (disj i Eq).
  rewrite Ep add0r; by move: (qR i); rewrite /mask Eq.
- rewrite addr0; by move: (pR i); rewrite /mask.
Qed.

End Algebra.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section Pairing.
Context {I : choiceType} {H : chsType}.

Lemma expect_point (P : I -> 'FO(H)) i (rho : 'FD(H)) :
  effect_expect P (point i rho) = \Tr (P i \o rho).
Proof.
rewrite (@expect_singleton I H P (point i rho) i).
  by move=>j /negPf ji; rewrite pointE ji.
by rewrite pointE eqxx.
Qed.

Lemma semantic_le_iff_expect (P Q : I -> 'FO(H)) :
  semantic_le P Q <-> forall rho : @state I H,
    effect_expect P rho <= effect_expect Q rho.
Proof.
split; first by move=>PQ rho; apply: expect_mono.
move=>PQ i; apply/lef_trden=>r.
by move: (PQ (point i r)); rewrite !expect_point.
Qed.

Lemma trace_pair_bound (P : 'FO(H)) (x : 'End(H)) :
  `|\Tr (P \o x)| <= `|x|.
Proof.
apply: (le_trans (trlf_trfnorm _)).
apply: (le_trans (trfnormMr _ _)).
rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r=>//.
exact: bound1f_i2fnorm.
Qed.

Definition pair_term (P : I -> 'FO(H)) (x : {summable I -> 'End(H)}) i :=
  \Tr (P i \o x i).

Lemma pair_term_summable P x : summable (pair_term P x).
Proof.
apply: psum_ubounded_summable.
move: (summable_bounded x)=>[M _ BM].
exists M=>J; apply: (le_trans _ (BM J)).
by rewrite /psum; apply: ler_sum=>i _; apply: trace_pair_bound.
Qed.

Definition pair_terms P x := Summable.build (pair_term_summable P x).
Definition pairing P x := sum (pair_terms P x).

Lemma pair_termsB P x y : pair_terms P (x-y) = pair_terms P x - pair_terms P y.
Proof.
apply/summableP=>i; rewrite summableE /= /pair_term summableE.
by rewrite linearBr /= linearB.
Qed.

Lemma pair_terms_norm P x : `|pair_terms P x| <= `|x|.
Proof.
change (summable_norm (pair_terms P x) <= summable_norm x).
rewrite /summable_norm; apply: ler_etlim.
- exact: summable_norm_is_cvg.
- exact: summable_norm_is_cvg.
- move=>J; rewrite /psum; apply: ler_sum=>i _.
  exact: trace_pair_bound.
Qed.

Lemma pairing_bound P x : `|pairing P x| <= `|x|.
Proof.
apply: (le_trans (summable_sum_ler_norm _)).
change (summable_norm (pair_terms P x) <= summable_norm x).
exact: pair_terms_norm.
Qed.

Lemma pairingB P x y : pairing P (x-y) = pairing P x - pairing P y.
Proof. by rewrite /pairing pair_termsB summable_sumB. Qed.

Lemma pairing_continuous P : continuous (pairing P).
Proof.
move=>x s /= /nbhs_ballP [e egt0 Pb]; apply/nbhs_ballP.
exists e=>// y /= Py; apply: Pb; move: Py.
rewrite -!ball_normE /= -pairingB; apply: le_lt_trans.
exact: pairing_bound.
Qed.

Lemma expect_pairing P (rho : @state I H) :
  effect_expect P rho = pairing P (rho : {summable I -> 'End(H)}).
Proof. by []. Qed.

Lemma expect_cvg P (f : nat -> @state I H) (rho : @state I H) :
  (f n : {summable I -> 'End(H)}) @[n --> \oo] -->
    (rho : {summable I -> 'End(H)}) ->
  effect_expect P (f n) @[n --> \oo] --> effect_expect P rho.
Proof.
move=>Cf; change (pairing P (f n) @[n --> \oo] --> pairing P rho).
apply: continuous_cvg; first exact: pairing_continuous.
exact: Cf.
Qed.

Lemma expect_chain_sup P (f : nat -> @state I H) :
  nondecreasing_seq f ->
  effect_expect P (f n) @[n --> \oo] --> effect_expect P (chain_sup f).
Proof.
move=>inc; apply: expect_cvg.
rewrite /chain_sup vdlimE; exact: chain_converges.
Qed.
End Pairing.

(* Checked definable_assertion examples over unbounded natural-number memory. *)

(* A small, explicit classical formula language, with unbounded memories. *)
Inductive formula :=
| formula_constant of bool
| is_zero
| negate of formula
| conjunction of formula & formula
| disjunction of formula & formula.

Fixpoint formula_eval (p : formula) (n : nat) : bool :=
  match p with
  | formula_constant b => b
  | is_zero => n == 0%N
  | negate p => ~~ formula_eval p n
  | conjunction p q => formula_eval p n && formula_eval q n
  | disjunction p q => formula_eval p n || formula_eval q n
  end.

Section ZeroTest.
Variable (H : chsType) (M : 'FO(H)).

Definition zero_test_value (n : nat) :=
  if n == 0%N then M else (0%:VF : 'FO(H)).

Lemma zero_test_countable :
  countable [set A | exists n, zero_test_value n = A].
Proof.
apply: (sub_countable (B := [set M; (0%:VF : 'FO(H))])).
  apply: subset_card_le=>A [n <-]; rewrite /zero_test_value.
  by case: ifP=>_; [left | right].
apply/finite_set_countable/finite_set2.
Qed.

Lemma zero_test_definable A :
  exists p, forall n, formula_eval p n <-> zero_test_value n = A.
Proof.
exists (disjunction
  (conjunction is_zero (formula_constant (M == A)))
  (conjunction (negate is_zero) (formula_constant ((0%:VF : 'FO(H)) == A)))).
move=>n; rewrite /= /zero_test_value.
by case: (n == 0%N); rewrite /= ?orbF; split=>/eqP.
Qed.

Definition zero_test_assertion :
  @definable_assertion _ H formula (fun p (n : nat) => formula_eval p n) :=
  @DefinableAssertion _ H formula (fun p (n : nat) => formula_eval p n)
    zero_test_value zero_test_countable (fun A _ => zero_test_definable A).

Example zero_test_at_zero : zero_test_assertion 0%N = M.
Proof. by []. Qed.

Example zero_test_at_successor n : zero_test_assertion n.+1 = (0%:VF : 'FO(H)).
Proof. by []. Qed.

Example zero_test_expectation_bound (rho : {vdistr nat -> 'End(H)}) :
  0 <= effect_expect zero_test_assertion rho <= 1.
Proof. by rewrite expect_ge0 expect_le1. Qed.

Example zero_test_single_memory (rho : {vdistr nat -> 'End(H)}) :
  (forall n, n != 0%N -> rho n = 0) ->
  effect_expect zero_test_assertion rho = \Tr (M \o rho 0%N).
Proof. exact: expect_singleton. Qed.

Example empty_guard_expectation (rho : {vdistr nat -> 'End(H)}) :
  effect_expect (mask pred0 zero_test_assertion) rho = 0.
Proof. exact: expect_mask_false. Qed.

Example full_guard_expectation (rho : {vdistr nat -> 'End(H)}) :
  effect_expect (mask predT (fun _ => (\1 : 'FO(H)))) rho = \Tr (sum rho).
Proof. by rewrite expect_mask_true expect_identity. Qed.

End ZeroTest.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Lemma positive_partial_sum (J : choiceType) (H : chsType)
    (f : J -> 'End(H)) :
  summable f -> (forall j, 0%:VF ⊑ f j) ->
  forall A, psum f A ⊑ sum f.
Proof.
move=>sf pf A; apply: lim_gev_near; first exact: norm_bounded_cvg sf.
exists A=>// B /= AB.
rewrite -(fsetUD_sub AB) psumU ?fdisjointXD // levDl.
by apply: sumv_ge0=>j _; apply: pf.
Qed.

Section Series.
Context {I J : choiceType} {H : chsType}.
Variable (w : J -> C) (F : J -> I -> 'FO(H)) (P : I -> 'FO(H)).
Hypothesis w_positive : forall j, 0 <= w j.
Hypothesis series_summable : forall i, summable (fun j => w j *: (F j i : 'End(H))).
Hypothesis series_value : forall i,
  (P i : 'End(H)) = sum (fun j => w j *: (F j i : 'End(H))).
Variable (rho : @state I H).

Definition series_term i j := w j * expect_term (F j) rho i.

Lemma series_term_positive i j : 0 <= series_term i j.
Proof. by apply: mulr_ge0; [apply: w_positive | apply: expect_term_ge0]. Qed.

Lemma series_partial_bound i A :
  psum (fun j => w j *: (F j i : 'End(H))) A ⊑ (P i : 'End(H)).
Proof.
rewrite series_value; apply: positive_partial_sum; first exact: series_summable.
by move=>j; apply: scalev_ge0; [apply: w_positive | apply: obsf_ge0].
Qed.

Lemma series_row_bound i A : psum (fun j => `|series_term i j|) A <= `|rho i|.
Proof.
rewrite /psum.
under eq_bigr do rewrite ger0_norm ?series_term_positive //.
rewrite /series_term /expect_term.
have E j : w j * \Tr (F j i \o rho i) = \Tr ((w j *: (F j i : 'End(H))) \o rho i).
  by rewrite linearZl /= linearZ.
under eq_bigr do rewrite E.
rewrite -linear_sum /= -linear_sumlz /=.
apply: (le_trans (y := expect_term P rho i)).
- apply/(lef_psdtr _ _); first exact: series_partial_bound.
  by rewrite psdlfE vdistr_ge0.
- apply: (le_trans (expect_term_le_trace P rho i)).
  by rewrite psd_trfnorm ?psdlfE ?vdistr_ge0.
Qed.

Lemma series_rectangle : exists B, forall A N,
  psum (fun i => psum (fun j => `|series_term i j|) N) A <= B.
Proof.
exists `|rho : {summable I -> 'End(H)}|=>A N.
apply: (le_trans _ (psum_norm_ler_norm rho A)).
by apply: ler_sum=>i _; apply: series_row_bound.
Qed.

Lemma series_row_value i : sum (series_term i) = expect_term P rho i.
Proof.
rewrite /expect_term series_value /series_term /expect_term.
rewrite (cvg_linearP_sum (f := fun A : 'End(H) => \Tr (A \o rho i))).
- by move=>a x y; rewrite linearPl /= linearP.
- by apply: norm_bounded_cvg; apply: series_summable.
- by apply: eq_sum=>j; rewrite /= linearZl /= linearZ.
Qed.

Lemma series_column_value j : sum (fun i => series_term i j) = w j * effect_expect (F j) rho.
Proof.
change (sum (w j *: Summable.build (expect_summable (F j) rho)) = w j * effect_expect (F j) rho).
by rewrite summable_sumZ.
Qed.

Lemma expect_series : effect_expect P rho = sum (fun j => w j * effect_expect (F j) rho).
Proof.
have E : expect_term P rho = fun i => sum (series_term i).
  by apply/funext=>i; rewrite series_row_value.
rewrite /effect_expect E (pseries2_exchange_lim series_rectangle).
by apply: eq_sum=>j; rewrite series_column_value.
Qed.

Lemma expect_series_summable : summable (fun j => w j * effect_expect (F j) rho).
Proof.
have B : exists B, forall N A,
    psum (fun j => psum (fun i => `|series_term i j|) A) N <= B.
  move: series_rectangle=>[B HB]; exists B=>N A.
  by rewrite /psum exchange_big; apply: HB.
have S := proj1 (proj2 (proj2 (pseries_ubounded_cvg B))).
have E : (fun j => sum (fun i => series_term i j)) = fun j => w j * effect_expect (F j) rho.
  by apply/funext=>j; rewrite series_column_value.
by rewrite E in S.
Qed.
End Series.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section Mixtures.
Context {I J : choiceType} {H : chsType}.
Variable P : J -> 'FO(H).

Lemma pairing_linear : linear (@pairing J H P).
Proof.
move=>a x y.
have E : pair_terms P (a *: x + y) = a *: pair_terms P x + pair_terms P y.
  apply/summableP=>i; rewrite !summableE /= /pair_term !summableE.
  by rewrite linearPr /= linearP.
by rewrite /pairing E summable_sumD summable_sumZ.
Qed.

HB.instance Definition _ := GRing.isLinear.Build C
  {summable J -> 'End(H)} C *:%R (@pairing J H P) pairing_linear.

Lemma expect_mix (w : Distr I) (d : I -> @state J H) :
  effect_expect P (mix w d) = sum (fun i => w i * effect_expect P (d i)).
Proof.
change (pairing P (sum (terms w d)) =
  sum (fun i => w i * effect_expect P (d i))).
have B : exists k : C, 0 < k /\ forall x : {summable J -> 'End(H)},
  `|pairing P x| <= k * `|x|.
  exists 1; split=>// x; rewrite mul1r; exact: pairing_bound.
rewrite (summable_linear_sumG (f := pairing P) (terms w d) B).
apply: eq_sum=>i.
by rewrite /terms /= /term linearZ /= -expect_pairing.
Qed.
End Mixtures.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section Limits.
Context {I : choiceType} {H : chsType}.

Lemma scalar_norm_add (x y : C) :
  0 <= x -> 0 <= y -> `|x+y| = `|x| + `|y|.
Proof. by move=>Hx Hy; rewrite !ger0_norm ?addr_ge0. Qed.

Lemma effect_sup_cvg (f : nat -> 'FO(H)) : chain f ->
  (f n : 'End(H)) @[n --> \oo] --> (LfunCPO.oflub f : 'End(H)).
Proof.
move=>inc.
have Cf := vnondecreasing_is_cvgn (LfunCPO.chainof2f inc)
  (LfunCPO.chainof_ub f).
rewrite /LfunCPO.oflub; case: eqP=>P.
- exact: Cf.
- exfalso; apply: P; exact: LfunCPO.limn_obslf Cf.
Qed.

Lemma semantic_sup_cvg (f : nat -> I -> 'FO(H)) : semantic_chain f ->
  forall i, (f n i : 'End(H)) @[n --> \oo] --> (semantic_sup f i : 'End(H)).
Proof. move=>inc i; apply: effect_sup_cvg; exact: semantic_point_chain. Qed.

Lemma expect_semantic_sup (f : nat -> I -> 'FO(H))
    (rho : @state I H) : semantic_chain f ->
  effect_expect (f n) rho @[n --> \oo] --> effect_expect (semantic_sup f) rho.
Proof.
move=>inc.
pose a := fun n => pair_terms (f n) (rho : {summable I -> 'End(H)}).
pose b := pair_terms (semantic_top : I -> 'FO(H)) (rho : {summable I -> 'End(H)}).
have ia : nondecreasing_seq a.
  move=>m n mn; apply/lesP=>i.
  change (\Tr (f m i \o rho i) <= \Tr (f n i \o rho i)).
  apply/(lef_psdtr (f m i) (f n i)); last by rewrite psdlfE vdistr_ge0.
  exact: (LfunCPO.chainof2f (semantic_point_chain inc i) mn).
have ab : ubounded_by b a.
  move=>n; apply/lesP=>i.
  change (\Tr (f n i \o rho i) <= \Tr (\1 \o rho i)).
  apply/(lef_psdtr (f n i) (\1)); first exact: obsf_le1.
  by rewrite psdlfE vdistr_ge0.
have Ca : cvgn a := snondecreasing_is_cvgn scalar_norm_add ia ab.
have E : limn a = pair_terms (semantic_sup f) (rho : {summable I -> 'End(H)}).
  apply/summableP=>i.
  have C2 : a n i @[n --> \oo] --> \Tr (semantic_sup f i \o rho i).
    change (\Tr (f n i \o rho i) @[n --> \oo] -->
      \Tr (semantic_sup f i \o rho i)).
    apply: continuous_cvg; first exact: trlf_continuous.
    apply: lfun_comp_cvgl; exact: semantic_sup_cvg inc i.
  rewrite -summableE_lim //.
  exact (cvg_lim (@norm_hausdorff _ _) C2).
have Csum := summable_sum_cvg Ca.
rewrite E in Csum; exact: Csum.
Qed.

Definition semantic_decreasing (f : nat -> I -> 'FO(H)) :=
  forall n, semantic_le (f n.+1) (f n).
Definition semantic_inf (f : nat -> I -> 'FO(H)) :=
  complement (semantic_sup (fun n => complement (f n))).

Lemma complement_involutive (P : I -> 'FO(H)) :
  complement (complement P) = P.
Proof.
by apply/funext=>i; apply/val_inj; rewrite /complement /= cplmtK.
Qed.

Lemma complement_chain f : semantic_decreasing f ->
  semantic_chain (fun n => complement (f n)).
Proof. by move=>inc n i; rewrite /complement /= cplmt_lef; apply: inc. Qed.

Lemma semantic_inf_cvg (f : nat -> I -> 'FO(H)) : semantic_decreasing f ->
  forall i, (f n i : 'End(H)) @[n --> \oo] --> (semantic_inf f i : 'End(H)).
Proof.
move=>dec i.
have Cc := semantic_sup_cvg (i := i) (complement_chain dec).
change ((fun n => (f n i : 'End(H))) @ \oo -->
  (\1 - (semantic_sup (fun n => complement (f n)) i : 'End(H))))%classic.
have E n : (f n i : 'End(H)) = \1 - (complement (f n) i : 'End(H)).
  by rewrite /complement /= -/(cplmt (cplmt (f n i))) cplmtK.
under eq_cvg do rewrite E.
apply: cvgB; first exact: cvg_cst.
exact: Cc.
Qed.

Lemma expect_semantic_inf (f : nat -> I -> 'FO(H))
    (rho : @state I H) : semantic_decreasing f ->
  effect_expect (f n) rho @[n --> \oo] --> effect_expect (semantic_inf f) rho.
Proof.
move=>dec; have Cc := expect_semantic_sup (rho := rho) (complement_chain dec).
rewrite /semantic_inf expect_complement.
have E n : effect_expect (f n) rho = \Tr (sum rho) - effect_expect (complement (f n)) rho.
  by rewrite expect_complement opprB addrCA subrr addr0.
under eq_cvg do rewrite E.
apply: cvgB; first exact: cvg_cst.
exact: Cc.
Qed.
End Limits.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section Separation.
Context {I : choiceType} {H : chsType}.

Definition at_store (i : I) (A : 'FO(H)) : I -> 'FO(H) :=
  fun j => if j == i then A else (0%:VF : 'FO(H)).

Lemma pairing_at_store (i : I) (A : 'FO(H)) (x : {summable I -> 'End(H)}) :
  pairing (at_store i A) x = \Tr (A \o x i).
Proof.
rewrite /pairing (fin_supp_sum (S := [fset i]%fset)).
- move=>j; rewrite inE=>/negPf ji.
  by rewrite /pair_terms /= /pair_term /at_store ji comp_lfun0l linear0.
- by rewrite psum1 /pair_terms /= /pair_term /at_store eqxx.
Qed.

Lemma expect_at_store (i : I) (A : 'FO(H)) (d : @state I H) :
  effect_expect (at_store i A) d = \Tr (A \o d i).
Proof. exact: pairing_at_store. Qed.

Lemma expect_state_mono (P : I -> 'FO(H)) (d e : @state I H) :
  d ⊑ e -> effect_expect P d <= effect_expect P e.
Proof.
move=>/levdP Hde; rewrite /effect_expect /sum; apply: ler_etlim.
- exact: (summable_cvg (f := Summable.build (expect_summable P d))).
- exact: (summable_cvg (f := Summable.build (expect_summable P e))).
- move=>J; rewrite /psum; apply: ler_sum=>i _.
  rewrite /expect_term ![\Tr (P _ \o _)]lftraceC.
  move: (Hde (val i))=>/lef_psdtr Htrace; apply: Htrace; exact: is_psdlf.
Qed.

Theorem state_le_iff_expect (d e : @state I H) :
  d ⊑ e <-> forall P : I -> 'FO(H), effect_expect P d <= effect_expect P e.
Proof.
split; first by move=>Hde P; exact: expect_state_mono Hde.
move=>Htest; apply/levdP=>i; apply/lef_trobs=>A.
by move: (Htest (at_store i A)); rewrite !expect_at_store (lftraceC A (d i)) (lftraceC A (e i)).
Qed.

Theorem state_eq_iff_expect (d e : @state I H) :
  d = e <-> forall P : I -> 'FO(H), effect_expect P d = effect_expect P e.
Proof.
split=>[-> //|Htest]; apply/le_anti/andP; split;
  apply/(proj2 (state_le_iff_expect _ _))=>P; by rewrite Htest.
Qed.

Theorem pairing_ext (x y : {summable I -> 'End(H)}) :
  (forall P : I -> 'FO(H), pairing P x = pairing P y) -> x = y.
Proof.
move=>Htest; apply/summableP=>i; apply/eqP; rewrite eq_le; apply/andP; split;
  apply/lef_trobs=>A.
- by move: (Htest (at_store i A)); rewrite !pairing_at_store (lftraceC A (x i)) (lftraceC A (y i))=>->.
- by move: (Htest (at_store i A)); rewrite !pairing_at_store (lftraceC A (x i)) (lftraceC A (y i))=>->.
Qed.
End Separation.

(* Order separation and continuous expectations. See PROOF_NOTES.md. *)

Section States.
Context {I : choiceType} {H : chsType}.
Local Notation state := (@state I H).
Theorem expect_chain_inf (P : I -> 'FO(H)) (f : nat -> state) : nonincreasing_seq f ->
  effect_expect P (f n) @[n --> \oo] --> effect_expect P (chain_inf f).
Proof. move=>Hd; apply: expect_cvg; exact: chain_inf_cvg. Qed.
End States.

(* Relational extended costs. *)

(* The first component is the finite domain's orthogonal projector. The
   second is an ambient operator; its compression is the finite part.
   The product representation has a concrete choiceType for sum selection.
   Hermiticity and uniform bounds are predicates, never assumed fields. *)
Definition block (H : chsType) := ('FP(H) * 'End(H))%type.
Definition Block {H : chsType} (D : 'FP(H)) (A : 'End(H)) : block H := (D, A).
Definition domain {H : chsType} (A : block H) : 'FP(H) := A.1.
Definition finite_part {H : chsType} (A : block H) : 'End(H) := A.2.
Definition assertion (I : Type) (H : chsType) := I -> block H.
Arguments block H : clear implicits.
Arguments assertion I H : clear implicits.
(* Projectors describe the satisfying subspaces of qualitative predicates.
   This is the native projector-family type, not a new semantic carrier. *)
Notation qualitative_predicate I H := (I -> 'FP(H)) (only parsing).

Section Blocks.
Context {H : chsType}.

Definition block_wf (A : block H) : Prop := finite_part A \is hermlf.
Definition compressed (A : block H) : 'End(H) :=
  domain A \o finite_part A \o domain A.
Definition block_lower_bound (A : block H) (m : R) : Prop :=
  (m%:C : C) *: (domain A : 'End(H)) ⊑ compressed A.
Definition block_nonnegative (A : block H) : Prop :=
  block_wf A /\ block_lower_bound A 0.
Definition block_le (A B : block H) : Prop :=
  (domain B \o domain A = (domain B : 'End(H))) /\
  (domain B \o finite_part A \o domain B ⊑ compressed B).
Definition block_equiv (A B : block H) : Prop :=
  block_le A B /\ block_le B A.

Definition block_embed (A : 'End(H)) : block H := Block (\1 : 'FP(H)) A.
Definition block_zero : block H := block_embed 0.
Definition block_infinity : block H := Block (0%:VF : 'FP(H)) 0.
Definition block_shift (r : R) (A : block H) : block H :=
  Block (domain A) (finite_part A + (r%:C : C) *: (\1 : 'End(H))).
Definition block_scale (r : R) (A : block H) : block H :=
  if r == 0 then block_zero
  else Block (domain A) ((r%:C : C) *: finite_part A).
Definition block_add (A B : block H) : block H :=
  Block (caph (HSType (domain A)) (HSType (domain B)))
        (finite_part A + finite_part B).
Definition block_guard (D : 'FP(H)) (A : block H) : block H :=
  block_add (Block D 0) A.

Definition block_form (A : block H) (v : H) : \bar R :=
  if domain A v == v
  then (Re (dotp v (finite_part A v)))%:E
  else +oo%E.
Definition block_expect (A : block H) (rho : 'End(H)) : \bar R :=
  if domain A \o rho \o domain A == rho
  then (Re (\Tr (finite_part A \o rho)))%:E
  else +oo%E.

(* Equality is observational; irrelevant off-domain matrix entries are not
   forced equal. The order has the domain inclusion direction D_B <= D_A. *)

End Blocks.

(* Preimage of the finite domain; this handles non-invertible reset and
   measurement Kraus operators as well as unitaries. *)
Definition block_pullback {H K : chsType}
    (f : 'Hom(H,K)) (A : block K) : block H :=
  Block (kerh (((\1 : 'End(K)) - (domain A : 'End(K))) \o f))
    (f^A \o finite_part A \o f).

(* Extended nonnegative sums use the supremum of finite subsums. They do
   not use Summable.sum on a nonsummable or infinite-valued family. *)
Definition positive_esum {J : countType} (f : J -> \bar R) : \bar R :=
  ereal_sup [set x | exists F : {fset J},
    x = (\sum_(j : F) f (val j))%E].
Definition represents_sum {J : countType} {H : chsType}
    (A : J -> block H) (B : block H) : Prop :=
  block_wf B /\ forall v : H,
    block_form B v = positive_esum (fun j => block_form (A j) v).
Definition sum_block {J : countType} {H : chsType}
    (A : J -> block H) : block H :=
  xget block_infinity [set B | represents_sum A B].

(* A probability row has total mass one. Subtract one common finite lower
   bound before summing, then restore it once. block_scale at weight zero
   gives block_zero even when the corresponding cost is infinite. *)
Definition normalized_weights {J : countType} (w : J -> C) : Prop :=
  (forall j, 0 <= w j) /\ summable w /\ sum w = 1.
Definition weighted_block_mean {J : countType} {H : chsType}
    (m : R) (w : J -> C) (A : J -> block H) : block H :=
  block_shift m (sum_block (fun j =>
    block_scale (Re (w j)) (block_shift (-m) (A j)))).

(* Equal weights on B and -B cancel on every vector. For example,
   B = diag(2,-2) and m = -2 detect an unshifted supremum of finite sums. *)

Section Assertions.
Context {I : countType} {H : chsType}.

Definition lower_bound (P : assertion I H) (m : R) : Prop :=
  forall i, block_lower_bound (P i) m.
Definition lower_bounded (P : assertion I H) : Prop :=
  exists m : R, lower_bound P m.
Definition admissible (P : assertion I H) : Prop :=
  (forall i, block_wf (P i)) /\ lower_bounded P.
Definition nonnegative (P : assertion I H) : Prop :=
  (forall i, block_wf (P i)) /\ lower_bound P 0.
(* Zero on each finite domain and +infinity outside it. Off-domain entries
   of the ambient matrix are immaterial, so use compressed rather than
   requiring its entire finite_part to be zero. *)
Definition qualitative (P : assertion I H) : Prop :=
  (forall i, block_wf (P i)) /\ forall i, compressed (P i) = 0.
Definition bounded (P : assertion I H) : Prop :=
  (forall i, block_wf (P i) /\ (domain (P i) : 'End(H)) = \1) /\
  exists M : R, 0 <= M /\ forall i,
    (- (M%:C : C)) *: (\1 : 'End(H)) ⊑ finite_part (P i) /\
    finite_part (P i) ⊑ (M%:C : C) *: (\1 : 'End(H)).
Definition uniformly_bounded := bounded.
Definition le (P Q : assertion I H) : Prop := forall i, block_le (P i) (Q i).
Definition equiv (P Q : assertion I H) : Prop := le P Q /\ le Q P.

Definition embed (A : I -> 'End(H)) : assertion I H := fun i => block_embed (A i).
Definition zero : assertion I H := fun _ => block_zero.
Definition infinity : assertion I H := fun _ => block_infinity.
Definition constant (r : R) : assertion I H :=
  embed (fun _ => (r%:C : C) *: (\1 : 'End(H))).
Definition effect (A : I -> 'FO(H)) : assertion I H :=
  embed (fun i => (A i : 'End(H))).
Definition guard (g : I -> bool) (P : assertion I H) : assertion I H :=
  fun i => if g i then P i else block_infinity.
Definition projective (D : I -> 'FP(H)) : assertion I H := fun i => Block (D i) 0.
(* Complement acts on native projectors. infinity * B is zero on ker B;
   a satisfying projector D therefore embeds as infinity * D^complement. *)
Definition projector_complement (D : qualitative_predicate I H)
    : qualitative_predicate I H := fun i => (D i)^⟂.
Definition infinite_penalty (B : qualitative_predicate I H) : assertion I H :=
  projective (projector_complement B).
(* Semantic negation is meaningful on the qualitative subclass. This total
   operation chooses its canonical zero/infinity representative, and is not
   subtraction of an extended assertion from the identity. *)
Definition qualitative_complement (P : assertion I H) : assertion I H :=
  projective (fun i => (domain (P i))^⟂).
Definition quantum_guard (D : I -> 'FP(H)) (P : assertion I H) : assertion I H :=
  fun i => block_guard (D i) (P i).
Definition add (P Q : assertion I H) : assertion I H := fun i => block_add (P i) (Q i).
Definition shift (r : R) (P : assertion I H) : assertion I H :=
  fun i => block_shift r (P i).
Definition scale (r : R) (P : assertion I H) : assertion I H :=
  fun i => block_scale r (P i).
Definition positive_sum {J : countType}
    (P : J -> assertion I H) : assertion I H :=
  fun i => sum_block (fun j => P j i).

Lemma projector_complementK : involutive (@projector_complement).
Proof.
move=>D; apply/funext=>i; apply/val_inj=>/=.
exact: cplmtK.
Qed.

Lemma projective_qualitative (D : qualitative_predicate I H) :
  qualitative (projective D).
Proof.
split=>i; first exact: is_hermlf.
by rewrite /compressed /projective /domain /finite_part /=
  comp_lfun0r comp_lfun0l.
Qed.

Lemma qualitative_nonnegative (P : assertion I H) :
  qualitative P -> nonnegative P.
Proof.
move=>[wf eq0]; split=>// i.
by rewrite /block_lower_bound eq0 rmorph0 scale0r.
Qed.

Lemma qualitative_admissible (P : assertion I H) :
  qualitative P -> admissible P.
Proof.
move=>qp; have [wf lb] := qualitative_nonnegative qp.
split=>//; by exists 0.
Qed.

Lemma infinite_penalty_qualitative (B : qualitative_predicate I H) :
  qualitative (infinite_penalty B).
Proof. exact: projective_qualitative. Qed.

Lemma infinite_penalty_complement (D : qualitative_predicate I H) :
  infinite_penalty (projector_complement D) = projective D.
Proof. by rewrite /infinite_penalty projector_complementK. Qed.

Lemma qualitative_canonical_equiv (P : assertion I H) :
  qualitative P -> equiv P (projective (fun i => domain (P i))).
Proof.
move=>[wf eq0]; split=>i; split.
- exact: projf_idem.
- change (compressed (P i) ⊑ compressed (projective (fun j => domain (P j)) i)).
  by rewrite eq0 (proj2 (projective_qualitative (fun j => domain (P j))) i).
- exact: projf_idem.
- change (domain (P i) \o (0 : 'End(H)) \o domain (P i) ⊑ compressed (P i)).
  by rewrite comp_lfun0r comp_lfun0l eq0.
Qed.

Lemma qualitative_complement_closed (P : assertion I H) :
  qualitative (qualitative_complement P).
Proof. exact: projective_qualitative. Qed.

Lemma qualitative_complement_projective (D : qualitative_predicate I H) :
  qualitative_complement (projective D) = infinite_penalty D.
Proof. by []. Qed.

Lemma qualitative_complementK (P : assertion I H) :
  qualitative P -> equiv P (qualitative_complement (qualitative_complement P)).
Proof.
move=>qp; have -> : qualitative_complement (qualitative_complement P) =
    projective (fun i => domain (P i)).
  rewrite /qualitative_complement; congr projective.
  apply/funext=>i; apply/val_inj=>/=; exact: cplmtK.
exact: qualitative_canonical_equiv.
Qed.

Lemma projective_block_form (D : qualitative_predicate I H) i v :
  block_form (projective D i) v =
    if D i v == v then 0%E else +oo%E.
Proof.
rewrite /block_form /projective /domain /finite_part /=.
by rewrite lfunE dotp0.
Qed.

Lemma projective_block_expect (D : qualitative_predicate I H) i rho :
  block_expect (projective D i) rho =
    if D i \o rho \o D i == rho then 0%E else +oo%E.
Proof.
rewrite /block_expect /projective /domain /finite_part /=.
by rewrite comp_lfun0l linear0.
Qed.

Lemma qualitative_block_form (P : assertion I H) i (v : H) :
  qualitative P ->
  block_form (P i) v =
    if domain (P i) v == v then 0%E else +oo%E.
Proof.
move=>[wf hz]; rewrite /block_form.
case he: (domain (P i) v == v)=>//.
have hv := eqP he.
have h := congr1 (fun A : 'End(H) => dotp v (A v)) (hz i).
move: h; rewrite /compressed !comp_lfunE -hermf_dotE hv lfunE dotp0=>->.
by [].
Qed.

Lemma qualitative_block_expect (P : assertion I H) i (rho : 'End(H)) :
  qualitative P ->
  block_expect (P i) rho =
    if domain (P i) \o rho \o domain (P i) == rho
    then 0%E else +oo%E.
Proof.
move=>[wf hz]; rewrite /block_expect.
case he: (domain (P i) \o rho \o domain (P i) == rho)=>//.
have hs := eqP he.
have hl : domain (P i) \o rho = rho.
  move: (congr1 (fun f : 'End(H) => domain (P i) \o f) hs).
  rewrite !comp_lfunA projf_idem hs.
  move=>ee; exact: esym ee.
have hr : rho \o domain (P i) = rho.
  move: (congr1 (fun f : 'End(H) => f \o domain (P i)) hs).
  rewrite -!comp_lfunA projf_idem comp_lfunA hs.
  move=>ee; exact: esym ee.
have h := congr1 (fun A : 'End(H) => \Tr (A \o rho)) (hz i).
move: h; rewrite /compressed -!comp_lfunA hl
  (lftraceC (domain (P i)) (finite_part (P i) \o rho))
  -comp_lfunA hr comp_lfun0l linear0=>->.
by [].
Qed.

Lemma infinite_penalty_block_form (B : qualitative_predicate I H) i (v : H) :
  block_form (infinite_penalty B i) v =
    if B i v == 0 then 0%E else +oo%E.
Proof.
rewrite /infinite_penalty projective_block_form /projector_complement /=.
rewrite /cplmt !lfunE /= !lfunE /=.
by rewrite subr_eq addrC -subr_eq subrr eq_sym.
Qed.

(* The selection is definitional, not a supplied premise. On admissible
   inputs the selected set is inhabited; independence of the selected bound
   is a separate audit target. Behavior outside admissible states/assertions
   is intentionally unspecified by the logic. *)
Definition chosen_lower_bound (P : assertion I H) : R :=
  xget 0 [set m | lower_bound P m].
Definition raw_mass (rho : I -> 'End(H)) : R :=
  Re (sum (fun i => \Tr (rho i))).
Definition state_wf (rho : I -> 'End(H)) : Prop :=
  (forall i, rho i \is psdlf) /\ summable rho /\ raw_mass rho <= 1.
Definition expect_with (m : R) (P : assertion I H)
    (rho : I -> 'End(H)) : \bar R :=
  ((m * raw_mass rho)%:E +
    positive_esum (fun i => block_expect (block_shift (-m) (P i)) (rho i)))%E.
Definition expect (P : assertion I H) (rho : I -> 'End(H)) : \bar R :=
  expect_with (chosen_lower_bound P) P rho.

(* Closed sublevels in the trace-l1 topology express lower semicontinuity
   as the state varies, including at the boundary of a block's domain. *)

(* The approximation/limit targets quantify actual operators; there is no
   uninterpreted truncation constant or assumed convergence field. *)
Definition bounded_approximation (P : assertion I H)
    (A : nat -> assertion I H) : Prop :=
  (forall n, bounded (A n) /\ le (A n) (A n.+1) /\ le (A n) P) /\
  (exists m : R, forall n, lower_bound (A n) m) /\
  forall rho : I -> 'End(H), state_wf rho ->
    expect P rho = ereal_sup [set x | exists n, x = expect (A n) rho].

End Assertions.

Definition reindex {I J : countType} {H : chsType}
    (f : I -> J) (P : assertion J H) : assertion I H := fun i => P (f i).
Definition pullback {I : countType} {H K : chsType}
    (f : I -> 'Hom(H,K)) (P : assertion I K) : assertion I H :=
  fun i => block_pullback (f i) (P i).

(* CemeterySums *)

Section OptionSums.
Context {I : choiceType} {V : completeNormedModType C}.
Definition live_extend (f : I -> V) (x : option I) : V :=
  match x with Some i => f i | None => 0 end.

Lemma some_pcancel : pcancel (@Some I) (@idfun (option I)).
Proof.
by [].
Qed.
Lemma some_ocancel : ocancel (@idfun (option I)) (@Some I).
Proof.
by case.
Qed.

Lemma live_extend_summable (f : I -> V) :
  summable f -> summable (live_extend f).
Proof.
move => sf.
apply/(proj1 (@reindex_summableP
  [the choiceType of option I] I R C V Some idfun
  some_pcancel some_ocancel (live_extend f) _)).
- by case.
- exact: sf.
Qed.

Lemma live_extend_sum (f : I -> V) : summable f ->
  sum (live_extend f) = sum f.
Proof.
move => sf.
apply: (@sum_reindex
  [the choiceType of option I] I R C V Some idfun
  some_pcancel some_ocancel);
  first by case.
exact: sf.
Qed.

Definition option_extend (x : V) (f : I -> V) (o : option I) : V :=
  match o with Some i => f i | None => x end.

Lemma option_extend_summable (x : V) (f : I -> V) :
  summable f -> summable (option_extend x f).
Proof.
move => sf.
have he : option_extend x f =
    (sunit_def None x \+ live_extend f).
  apply/funext;
  case => [i|];
  by rewrite /option_extend /sunit_def /live_extend /= ?add0r ?addr0.
rewrite he;
  apply: summable_funD;
  first exact: summablefP.
exact: live_extend_summable.
Qed.

Lemma option_extend_sum (x : V) (f : I -> V) : summable f ->
  sum (option_extend x f) = x + sum f.
Proof.
move => sf;
  have sl := live_extend_summable sf.
have he : option_extend x f =
    (Summable.build (sunit_summable_subproof None x) + Summable.build sl : {summable option I -> V}).
  apply/funext;
  case => [i|];
  by rewrite summableE /option_extend /sunit_def /live_extend /= ?add0r ?addr0.
by rewrite he summable_sumD sunit_sum /= live_extend_sum.
Qed.

Lemma option_restrict_summable (f : option I -> V) :
  summable f -> summable (fun i => f (Some i)).
Proof.
move => sf.
have se : summable (live_extend (fun i => f (Some i))).
  have he : live_extend (fun i => f (Some i)) =
      (Summable.build sf - Summable.build (sunit_summable_subproof None (f None)) : {summable option I -> V}).
    apply/funext;
    case => [i|];
    by rewrite summableE /sunit_def /live_extend /= ?subr0 ?subrr.
  by rewrite he;
  exact: summablefP.
have hz : forall o : option I, idfun o = None ->
    live_extend (fun i => f (Some i)) o = 0 by case.
exact: (proj2 (@reindex_summableP
  [the choiceType of option I] I R C V Some idfun
  some_pcancel some_ocancel (live_extend (fun i => f (Some i))) hz)) se.
Qed.

End OptionSums.

(* CompactMassLimit *)

Section Compact.
Context {T : ptopologicalType}.
Variables (A : set T) (cost : T -> \bar R) (mass : T -> R).
Variables (a : nat -> R) (b : R) (t : \bar R).
Hypotheses (ca : compact A) (cc : closed [set x | (cost x <= t)%E])
  (cm : continuous mass) (am : nondecreasing_seq a) (ac : a @ \oo --> b)
  (feasible : forall n, exists x, A x /\ (cost x <= t)%E /\ a n <= mass x).
Lemma compact_mass_limit : exists x, A x /\ (cost x <= t)%E /\ b <= mass x.
Proof.
pose B n := A `&` ([set x | (cost x <= t)%E] `&` [set x | a n <= mass x]).
have fam : closed_fam_of A [set : nat] B.
  exists (fun n => [set x | (cost x <= t)%E] `&` [set x | a n <= mass x]) => // n _.
  apply: closedI;
  first exact: cc.
  change (closed (mass @^-1` [set y : R | a n <= y])).
  apply: closed_comp;
  last exact: closed_ge.
  by move => x _;
  exact: cm.
have fi : finI [set : nat] B.
  move => D _;
  pose N := (\max_(n <- D) n)%N.
  have [x[Ax[cx mx]]] := feasible N.
  exists x => n nD;
  split;
  first exact: Ax.
  split;
  first exact: cx.
  apply: (le_trans _ mx);
  apply: am.
  exact: (leq_bigmax_seq n nD (erefl true)).
have [x hx] : (\bigcap_(n in [set : nat]) B n) !=set0.
  have ca1 := ca;
  move: ca1;
  rewrite compact_In0 => ca1;
  exact: ca1 _ _ _ fam fi.
exists x;
  split;
  first exact: (hx 0%N I).1.
split;
  first exact: (hx 0%N I).2.1.
apply: (closed_cvg _ (@closed_le R (mass x)) _ _ ac).
by apply: nearW => n;
  exact: (hx n I).2.2.
Qed.
End Compact.

Section RawStateBridge.
Context {I : countType} {H : chsType}.

Lemma raw_positive_sum (f : I -> 'End(H)) :
  (forall i, f i \is psdlf) -> summable f -> 0%:VF ⊑ sum f.
Proof.
move => positive sf.
apply/lim_gev_near;
  first exact: (summable_cvg (f := Summable.build sf)).
exists fset0 => // A _;
  rewrite /psum sumv_ge0// => i _.
by rewrite - psdlfE;
  apply: positive.
Qed.

Lemma raw_trace_sum (f : I -> 'End(H)) : summable f ->
  sum (fun i => \Tr (f i)) = \Tr (sum f).
Proof.
move => sf.
change (sum (fun i => \Tr ((Summable.build sf) i)) =
  \Tr (sum (Summable.build sf))).
by rewrite summable_linear_sum.
Qed.

Lemma raw_mass_norm (f : I -> 'End(H)) :
  (forall i, f i \is psdlf) -> summable f ->
  (raw_mass f)%:C = `|sum f|.
Proof.
move => positive sf.
have pos : sum f \is psdlf by rewrite psdlfE;
  exact: raw_positive_sum positive sf.
rewrite /raw_mass (raw_trace_sum sf).
rewrite - (psd_trfnorm pos).
exact: RRe_real (normr_real _).
Qed.

Lemma raw_mass_bound_norm (f : I -> 'End(H)) :
  state_wf f -> `|sum f| <= 1.
Proof.
move => [positive [sf bound]].
change (`|sum f| <= (1 : R)%:C).
by rewrite - (raw_mass_norm positive sf) lecR.
Qed.

Definition state_of_wf (f : I -> 'End(H))
  (wf : state_wf f) : @state I H.
Proof.
apply: (VDistr.build (f := Summable.build wf.2.1)).
- by move => i;
    rewrite - psdlfE;
    exact: wf.1.
- exact: raw_mass_bound_norm wf.
Defined.

Lemma state_of_wfE (f : I -> 'End(H))
  (wf : state_wf f) i : state_of_wf wf i = f i.
Proof.
by [].
Qed.

Lemma vdistr_state_wf (d : @state I H) : state_wf d.
Proof.
split;
  first by move => i;
  rewrite psdlfE vdistr_ge0.
split;
  first exact: vdistr_summable.
have bound := mass_le1 d.
rewrite /raw_mass - /(mass d).
by rewrite - (lecR _ 1) RRe_real ?(ger0_real (mass_ge0 d)).
Qed.

End RawStateBridge.

(* FoundationProofs *)

Lemma le_refl_statement (I : countType) (H : chsType)  : (forall P : assertion I H, le P P)%R.
Proof.
move => P i;
  split.
- exact: projf_idem.
- exact: lexx.
Qed.

Lemma le_trans_statement (I : countType) (H : chsType)  : (forall P Q S : assertion I H, le P Q -> le Q S -> le P S)%R.
Proof.
move => P Q S HPQ HQS i.
move: (HPQ i) (HQS i) => [HPQdom HPQop] [HQSdom HQSop].
split.
- by rewrite - {1}HQSdom - comp_lfunA HPQdom HQSdom.
- have Hqs : domain (Q i) \o domain (S i) =
      (domain (S i) : 'End(H)).
    move: (congr1 (fun f : 'End(H) => f^A) HQSdom).
    by rewrite adjf_comp !hermf_adjE.
  have compression (A : 'End(H)) :
      domain (S i) \o
        (domain (Q i) \o A \o domain (Q i)) \o
        domain (S i) =
      domain (S i) \o A \o domain (S i).
    by rewrite !comp_lfunA HQSdom - !comp_lfunA Hqs.
  have Hcompressed := lef_formV (domain (S i)) HPQop.
  rewrite hermf_adjE /compressed !compression in Hcompressed.
  exact: le_trans Hcompressed HQSop.
Qed.

Section Tightness.
Context {I : choiceType} {V : completeNormedModType C}.
Definition select (p : I -> bool) (f : {summable I -> V}) : {summable I -> V}.
Proof.
apply: Summable.build (fun i => if p i then f i else 0) _.
apply: psum_ubounded_summable;
  exists `|f| => A.
apply: (le_trans _ (psum_norm_ler_norm f A)).
rewrite /psum;
  apply: ler_sum => i _.
rewrite /normf /=.
case: (p (val i));
  first exact: lexx.
by rewrite normr0 normr_ge0.
Defined.
Lemma selectE p f i : select p f i = if p i then f i else 0.
Proof.
by [].
Qed.
Definition head (S : {fset I}) f := select (fun i => i \in S) f.
Definition tail (S : {fset I}) f := select (fun i => i \notin S) f.
Lemma head_norm S f : `|head S f| = psum (fun i => `|f i|) S.
Proof.
have hs : forall i, i \notin S -> `|head S f i| = 0.
  by move => i ni;
  rewrite /head selectE (negPf ni) normr0.
rewrite summable_norm_sumE (fin_supp_sum hs).
rewrite /psum;
  apply: eq_bigr => i _.
by rewrite /head selectE (valP i).
Qed.
Lemma tail_norm S f : `|tail S f| = sum (fun i => if i \in S then 0 else `|f i|).
Proof.
rewrite summable_norm_sumE;
  apply: eq_sum => i.
by rewrite /tail selectE;
  case: (i \in S);
  rewrite /= ?normr0.
Qed.
Lemma head_tail S f : f = head S f + tail S f.
Proof.
apply/summableP => i;
  rewrite summableE /head /tail !selectE.
by case: (i \in S);
  rewrite /= ?addr0 ?add0r.
Qed.
Lemma distance_bound S (f g : {summable I -> V}) :
  `|f - g| <= psum (fun i => `|f i - g i|) S + `|tail S f| + `|tail S g|.
Proof.
have -> : f - g = head S (f - g) + (tail S f - tail S g).
  apply/summableP => i;
  rewrite !summableE /head /tail !selectE !summableE.
  by case: (i \in S);
  rewrite /= ?subrr ?subr0 ?addr0 ?add0r.
apply: (le_trans (ler_normD _ _)).
rewrite head_norm;
  apply: (le_trans (lerD (lexx _) (ler_normB _ _))).
by rewrite addrA.
Qed.
Lemma head_distance_continuous (S : {fset I}) (f : I -> V) :
  continuous (fun g : {ptws I -> V} => psum (fun i => `|f i - g i|) S).
Proof.
rewrite /psum;
  apply: sum_continuous => i _ g.
change ((fun h : {ptws I -> V} => `|f (val i) - h (val i)|) @ nbhs g --> `|f (val i) - g (val i)|).
apply: (@continuous_comp _ _ _ (fun h : {ptws I -> V} => f (val i) - h (val i)) (fun x : V => `|x|) g);
  last exact: norm_continuous.
apply: continuousB;
  first exact: cst_continuous.
exact: (@proj_continuous _ _ (val i) g).
Qed.
Definition lift (f : I -> V) : {summable I -> V} :=
  xget 0 [set sf : {summable I -> V} | (sf : I -> V) = f].
Lemma liftE (f : I -> V) : summable f -> (lift f : I -> V) = f.
Proof.
move => sf;
  exact: (@xgetI _ 0 [set g : {summable I -> V} | (g : I -> V) = f]
  (Summable.build sf) (erefl _)).
Qed.
Lemma liftK (f : {summable I -> V}) : lift f = f.
Proof.
apply/summableP => i;
  by rewrite (liftE (summablefP f)).
Qed.
Variable (A : set {ptws I -> V}).
Hypothesis summableA : forall f, A f -> summable f.
Hypothesis uniform_tail : forall eps : C, 0 < eps -> exists S : {fset I},
  forall f, A f -> sum (fun i => if i \in S then 0 else `|f i|) < eps.
Lemma lift_continuous : {within A, continuous lift}.
Proof.
apply/subspace_continuousP => f Af.
apply/cvgrPdist_lt => eps epspos.
have e2pos : 0 < eps / 2 by rewrite divr_gt0.
have e4pos : 0 < eps / 4 by rewrite divr_gt0.
have [S small] := uniform_tail e4pos.
have hc := @head_distance_continuous S f f.
have hc0 : (fun g : {ptws I -> V} => psum (fun i => `|f i - g i|) S) @ nbhs f --> (0 : C).
  have z : psum (fun i => `|f i - f i|) S = 0.
    by rewrite /psum big1 // => i _;
    rewrite subrr normr0.
  rewrite - z.
exact: hc.
have hd : \forall g \near f, psum (fun i => `|f i - g i|) S < eps / 2.
  move/cvgrPdist_lt : hc0 => /(_ _ e2pos);
  apply: filterS => g.
  rewrite sub0r normrN ger0_norm //.
  by rewrite /psum;
  apply: sumr_ge0 => i _;
  exact: normr_ge0.
rewrite near_withinE;
  near_simpl.
apply: (filterS _ hd) => g hh Ag.
have sf := summableA Af;
  have sg := summableA Ag.
apply: (le_lt_trans (distance_bound S (lift f) (lift g))).
rewrite (liftE sf) (liftE sg).
have hf : `|tail S (lift f)| < eps / 4 by rewrite tail_norm (liftE sf);
  exact: @small f Af.
have hg : `|tail S (lift g)| < eps / 4 by rewrite tail_norm (liftE sg);
  exact: @small g Ag.
apply: (lt_le_trans (ltrD (ltrD hh hf) hg)).
have E : eps / 2 + eps / 4 + eps / 4 = eps by field.
by rewrite E.
Qed.
Lemma compact_l1 : compact A -> compact [set f : {summable I -> V} | A f].
Proof.
move => cA.
have eqset : [set f : {summable I -> V} | A f] = lift @` A.
  rewrite predeqE => f;
  split => [Af|[g Ag <- ]].
- exists (f : I -> V);
    first exact: Af.
  exact: liftK.
- change (A (lift g : I -> V)).
    by rewrite (liftE (summableA Ag)).
  rewrite eqset;
    apply: continuous_compact;
    first exact: lift_continuous.
  exact: cA.
Qed.
End Tightness.

(* NatSeriesBridge *)

Section NativeSeries.
Context {V : completeNormedModType C}.
Lemma prefix_summable (f : nat -> V) (M : C) :
  (forall n, \sum_(i < n) `|f i| <= M) -> summable f.
Proof.
move => bnd;
  apply: psum_ubounded_summable;
  exists M => S.
pose N := (\max_(i <- S) i).+1.
pose F := [fset val i | i : 'I_N]%fset.
have sn : (S `<=` F)%fset.
  apply/fsubsetP => i hi;
  apply/imfsetP.
  have ilt : (i < N)%N.
    rewrite /N ltnS;
    exact: leq_bigmax_seq hi (erefl true).
  exists (Ordinal ilt) => //.
have h := @psum_ler nat C (fun i => `|f i|) S F (fun i _ => normr_ge0 _) sn.
apply: (le_trans h).
rewrite /F psum_seq_fsetE big_imfset//=.
- by move => i j _ _;
    exact: val_inj.
- by move: (bnd N);
    rewrite /index_enum - enumT.
Qed.
Lemma prefix_cvg (f : nat -> V) : summable f ->
  (\sum_(i < n) f i) @[n --> \oo] --> sum f.
Proof.
move => sf;
  apply/cvgrPdist_lt => e ep.
have hc := summable_cvg (f := Summable.build sf).
move: hc => /cvgrPdist_lt/(_ e ep) [S _ hs].
pose N := (\max_(i <- S) i).+1.
exists N => // n nn.
pose F := [fset val i | i : 'I_n]%fset.
have sn : (S `<=` F)%fset.
  apply/fsubsetP => i hi;
  apply/imfsetP.
  have ilt : (i < n)%N.
    apply: leq_trans _ nn;
    rewrite /N ltnS;
    exact: leq_bigmax_seq hi (erefl true).
  exists (Ordinal ilt) => //.
have h := hs F sn.
move: h;
  rewrite /F psum_seq_fsetE big_imfset//=.
- by move => i j _ _;
    exact: val_inj.
- by rewrite /index_enum - enumT.
Qed.
End NativeSeries.

Lemma sum_unit (V : completeNormedModType C) (f : unit -> V) : sum f = f tt.
Proof.
rewrite (fin_supp_sum (S := [fset tt]%fset)).
- by move => [];
    rewrite in_fset1 eqxx.
- exact: psum1.
Qed.

Lemma sum_unit_pair (V : completeNormedModType C) (f : unit * unit -> V) : sum f = f (tt, tt).
Proof.
rewrite (fin_supp_sum (S := [fset (tt, tt)]%fset)).
- by move => [[] []];
    rewrite in_fset1 eqxx.
- exact: psum1.
Qed.

Lemma singleton_bounded (I : countType)(H : chsType)(A : 'End(H)) :
  A \is hermlf -> bounded (embed (fun _ : I => A)).
Proof.
move => ha;
  split.
- by move => i;
    split.
- exists(Re(opfnorm A));
    split;
    first by rewrite - lecR (RRe_real (opfnorm_real A));
    exact: opfnorm_ge0.
  move => i;
    rewrite (RRe_real (opfnorm_real A));
    split.
  + exact (hermlf_lb 0 ha).
  + exact (hermlf_ub 0 ha).
Qed.

(* UnitaryBlocks *)

Lemma block_ext{H : chsType}(A B : block H) : domain A = domain B -> finite_part A = finite_part B -> A = B.
Proof.
by case: A => D X;
  case: B => E Y /= => -> -> .
Qed.
Lemma pullback_domainE{H K : chsType}(f : 'Hom(H, K))(A : block K)v :
  (domain (block_pullback f A)v == v) = (domain A (f v) == f v).
Proof.
by rewrite/domain/block_pullback/= - memhE memh_kerE comp_lfunE !lfunE/= lfunE/= lfunE/= subr_eq0 eq_sym.
Qed.
Lemma pullback_compose{H K L : chsType}(f : 'Hom(H, K))(g : 'Hom(K, L))(A : block L) :
  block_pullback f (block_pullback g A) = block_pullback (g \o f)A.
Proof.
apply: block_ext.
- apply: projf_eqP => v;
    by rewrite - !/(domain _) !pullback_domainE comp_lfunE.
- by rewrite/finite_part/block_pullback/= adjf_comp !comp_lfunA.
Qed.
Lemma pullback_identity{H : chsType}(A : block H) : block_pullback (\1 : 'End(H))A = A.
Proof.
apply: block_ext.
- apply: projf_eqP => v;
    by rewrite - !/(domain _) pullback_domainE lfunE.
- by rewrite/block_pullback/= adjf1 comp_lfun1l comp_lfun1r.
Qed.
Lemma isometry_shift{H K : chsType}(u : 'FI(H, K))r (A : block K) :
  block_pullback u (block_shift r A) = block_shift r (block_pullback u A).
Proof.
apply: block_ext;
  first by [].
by rewrite/block_pullback/block_shift/= comp_lfunDr comp_lfunDl - comp_lfunZr - comp_lfunZl comp_lfun1r isofE.
Qed.
Lemma isometry_lower_bound{H K : chsType}(u : 'FI(H, K))(A : block K)m :
  block_lower_bound A m -> block_lower_bound (block_pullback u A)m.
Proof.
move => lb.
pose D := domain A.
pose E := domain (block_pullback u A).
have fd : u \o E = D \o u \o E.
  have h := comp_kerh (((\1 : 'End(K)) - (D : 'End(K))) \o u).
  change ((((\1 : 'End(K)) - (D : 'End(K))) \o u) \o E = 0)in h.
  have hf : ((\1 : 'End(K)) - (D : 'End(K))) \o u = (u : 'Hom(H, K)) - (D \o u) by rewrite comp_lfunDl comp_lfunNl comp_lfun1l.
  by move: h;
  rewrite hf comp_lfunDl comp_lfunNl => /eqP;
  rewrite subr_eq0 => /eqP.
have fa : E \o u^A = E \o u^A \o D.
  move: (congr1 (fun x : 'Hom(H, K) => x^A)fd).
  by rewrite !adjf_comp !hermf_adjE - comp_lfunA.
have right : D \o (u \o E) = u \o E by rewrite comp_lfunA - fd.
have uu : (u \o E)^A \o D \o (u \o E) = E.
  by rewrite - comp_lfunA right adjf_comp hermf_adjE comp_lfunA - [E \o u^A \o u]comp_lfunA isofE comp_lfun1r projf_idem.
have h := lef_form (u \o E)lb.
move: h;
  rewrite/block_lower_bound/compressed - comp_lfunZr - comp_lfunZl uu.
rewrite adjf_comp hermf_adjE !comp_lfunA - fa - !comp_lfunA right !comp_lfunA.
by [].
Qed.
Lemma isometry_admissible{I : countType}{H K : chsType}(u : I -> 'FI(H, K))(P : assertion I K) :
  admissible P -> admissible (fun i => block_pullback (u i)(P i)).
Proof.
move => [wf[m lb]];
  split.
- move => i;
    apply/hermlfP;
    rewrite/block_wf/finite_part/block_pullback/= !adjf_comp adjfK.
  by rewrite (hermlfP _(wf i))comp_lfunA.
- exists m => i;
    exact: isometry_lower_bound (lb i).
Qed.

Local Open Scope hspace_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.

(* AssertionFormsBase *)

Lemma block_zero_trace_statement (H : chsType)  : (forall A : block H, block_expect A 0 = 0%E)%R.
Proof.
by move => A;
  rewrite /block_expect comp_lfun0r comp_lfun0l eqxx comp_lfun0r linear0.
Qed.

Lemma infinity_nonzero_statement (H : chsType)  :
  (forall rho : 'End(H), rho \is psdlf -> rho != 0 ->
  block_expect block_infinity rho = +oo%E)%R.
Proof.
move => rho _ nz;
  rewrite /block_expect /block_infinity /domain /= comp_lfun0l comp_lfun0r.
by rewrite eq_sym (negbTE nz).
Qed.

Lemma admissible_nonnegative_statement (I : countType) (H : chsType)  : (forall P : assertion I H, nonnegative P -> admissible P)%R.
Proof.
by move => P [wf lb];
  split => //;
  exists 0.
Qed.

Lemma admissible_bounded_statement (I : countType) (H : chsType)  : (forall P : assertion I H, bounded P -> admissible P)%R.
Proof.
move => P [pw [M [M0 pm]]];
  split;
  first by move => i;
  exact: (pw i).1.
exists ( - M) => i;
  rewrite /block_lower_bound /compressed (pw i).2 comp_lfun1l comp_lfun1r.
by rewrite rmorphN;
  exact: (pm i).1.
Qed.

Lemma guard_admissible_statement (I : countType) (H : chsType)  :
  (forall (g : I -> bool) (P : assertion I H),
  admissible P -> admissible (guard g P))%R.
Proof.
move => g P [wf [m lb]];
  split.
- move => i;
    rewrite /guard;
    case: (g i) => //;
    exact: is_hermlf.
- exists m => i;
    rewrite /guard;
    case: (g i);
    first exact: lb.
  by rewrite /block_lower_bound /compressed /domain /finite_part /block_infinity /= scaler0 comp_lfun0l comp_lfun0l.
Qed.

Lemma projective_admissible_statement (I : countType) (H : chsType)  : (forall D : I -> 'FP(H), nonnegative (projective D))%R.
Proof.
move => D;
  split;
  first by move => i;
  exact: is_hermlf.
by move => i;
  rewrite /lower_bound /block_lower_bound /compressed /domain /finite_part /projective /= rmorph0 scale0r comp_lfun0r comp_lfun0l.
Qed.

Lemma reindex_admissible_statement (I J : countType) (H : chsType)  :
  (forall (f : I -> J) (P : assertion J H),
  admissible P -> admissible (reindex f P))%R.
Proof.
by move => f P [wf [m lb]];
  split => [i|];
  [exact: wf|exists m => i; exact: lb].
Qed.

Lemma effect_embedding_statement (I : countType) (H : chsType)  : (forall A : I -> 'FO(H), nonnegative (effect A) /\ bounded (effect A))%R.
Proof.
move => A;
  split.
- split;
    first by move => i;
    exact: is_hermlf.
  by move => i;
    rewrite /block_lower_bound /compressed /domain /finite_part /effect /embed /block_embed /= rmorph0 scale0r comp_lfun1l comp_lfun1r;
    exact: obsf_ge0.
- split;
    first by move => i;
    split => //;
    exact: is_hermlf.
  exists 1;
    split => // i;
    rewrite /effect /embed /block_embed /finite_part /= rmorph1 scale1r.
  split;
    last exact: obsf_le1.
  apply: (le_trans _ (obsf_ge0 (A i))).
  by rewrite scaleN1r lefE sub0r opprK;
    exact: is_psdlf.
Qed.

Lemma shift_admissible_statement (I : countType) (H : chsType)  :
  (forall (r : R) (P : assertion I H),
  admissible P -> admissible (shift r P))%R.
Proof.
move => r P [wf [m lb]];
  split.
- move => i;
    apply/hermlfP.
  rewrite /shift /block_shift /finite_part /= adjfD adjfZ adjf1 /= conj_Creal.
  { by apply/complex_realP;
      exists r.
  }
  have hi := hermlfP _ (wf i).
  by rewrite /finite_part in hi;
    rewrite hi.
- exists (m + r) => i;
    rewrite /shift /block_lower_bound /compressed /block_shift /domain /finite_part /=.
  have h := lef_add2rP ((r%:C : C) *: (domain (P i) : 'End(H))) (lb i).
  move: h;
    rewrite rmorphD scalerDl.
  by rewrite comp_lfunDr comp_lfunDl - !comp_lfunZr - !comp_lfunZl comp_lfun1r projf_idem.
Qed.

Lemma block_shift_expect (H : chsType) (r : R) (A : block H) (rho : 'End(H)) :
  block_expect (block_shift r A) rho =
  (block_expect A rho + (r * Re (\Tr rho))%:E)%E.
Proof.
rewrite /block_expect /block_shift /domain /finite_part /=.
case: ifP => d;
  last by rewrite addye.
rewrite comp_lfunDl - comp_lfunZl comp_lfun1l linearD/= linearZ/=.
rewrite raddfD/=;
  congr (EFin (_ + _)).
by case: (\Tr rho) => a b /=;
  rewrite mul0r subr0.
Qed.

Lemma scale_admissible_statement (I : countType) (H : chsType)  :
  (forall (r : R) (P : assertion I H),
  0 <= r -> admissible P -> admissible (scale r P))%R.
Proof.
move => r P r0 [wf [m lb]];
  case rz : (r == 0).
- rewrite (eqP rz);
    split;
    first by move => i;
    rewrite /scale /block_scale eqxx;
    exact: is_hermlf.
  exists 0 => i;
    by rewrite /block_lower_bound /compressed /scale /block_scale eqxx /domain /finite_part /block_zero /block_embed /= rmorph0 scale0r comp_lfun0r comp_lfun0l.
- have rnz : r != 0 by rewrite rz.
  have rpos : 0 < r by rewrite lt_neqAle eq_sym rnz r0.
  split.
  + move => i;
      apply/hermlfP;
      rewrite /scale /block_scale (negbTE rnz) /finite_part /= adjfZ conj_Creal.
    { by apply/complex_realP;
        exists r.
    }
    by rewrite (hermlfP _ (wf i)).
  + exists (r * m) => i;
      rewrite /scale /block_scale (negbTE rnz) /block_lower_bound /compressed /domain /finite_part /=.
    have rp : (0 : C) < r%:C by change ((0%:C : C) < r%:C);
      rewrite ltcR.
    have h := lef_pscale2lP rp (lb i).
    move: h;
      by rewrite /block_lower_bound /compressed scalerA rmorphM - comp_lfunZr - comp_lfunZl.
Qed.

Lemma compress_bound (H : chsType) (E D : 'FP(H)) (a : 'End(H)) (m : R) :
  E \o D = (E : 'End(H)) ->
  m%:C *: (D : 'End(H)) ⊑ D \o a \o D ->
  m%:C *: (E : 'End(H)) ⊑ E \o a \o E.
Proof.
move => ed lb.
have de : D \o E = (E : 'End(H)) by move: (congr1 (fun f : 'End(H) => f^A) ed);
  rewrite adjf_comp !hermf_adjE.
have h := lef_formV E lb.
move: h;
  rewrite hermf_adjE - comp_lfunZr ed - comp_lfunZl projf_idem.
by rewrite !comp_lfunA ed - !comp_lfunA de.
Qed.

Lemma add_admissible_statement (I : countType) (H : chsType)  :
  (forall P Q : assertion I H,
  admissible P -> admissible Q -> admissible (add P Q))%R.
Proof.
move => P Q [pw [m pm]] [qw [n qn]];
  split.
- by move => i;
    apply/hermlfD;
    [exact: pw|exact: qw].
- exists (m + n) => i.
  pose E := caph (HSType (domain (P i))) (HSType (domain (Q i))).
  have ep : E \o domain (P i) = (E : 'End(H)).
    apply/eqP;
    have h := lehIl (HSType (domain (P i))) (HSType (domain (Q i))).
    by move: h;
    rewrite leh_compl !hsE.
  have eq : E \o domain (Q i) = (E : 'End(H)).
    apply/eqP;
    have h := lehIr (HSType (domain (Q i))) (HSType (domain (P i))).
    by move: h;
    rewrite leh_compl !hsE.
  have hp := compress_bound ep (pm i).
  have hq := compress_bound eq (qn i).
  have h1 := lef_add2rP ((n%:C : C) *: (E : 'End(H))) hp.
  have h2 := lef_add2rP (E \o finite_part (P i) \o E) hq.
  rewrite [X in X ⊑ _]addrC [X in _ ⊑ X]addrC in h2.
  have hb := le_trans h1 h2.
  move: hb;
    by rewrite /block_lower_bound /compressed /add /block_add /domain /finite_part /= rmorphD scalerDl comp_lfunDr comp_lfunDl.
Qed.

Lemma quantum_guard_admissible_statement (I : countType) (H : chsType)  :
  (forall (D : I -> 'FP(H)) (P : assertion I H),
  admissible P -> admissible (quantum_guard D P))%R.
Proof.
move => D P ap.
exact: (add_admissible_statement (@admissible_nonnegative_statement I H _ (@projective_admissible_statement I H D)) ap).
Qed.

Lemma block_scale_trace_statement (H : chsType)  :
  (forall (r : R) (A : block H) (rho : 'End(H)),
  0 <= r -> block_wf A -> rho \is psdlf ->
  block_expect (block_scale r A) rho = (r%:E * block_expect A rho)%E)%R.
Proof.
move => r A rho r0 _ _;
  rewrite /block_scale.
case: ifP => [/eqP -> |rnz];
  first by rewrite /block_expect /block_zero /block_embed /domain /finite_part /= comp_lfun1l comp_lfun1r eqxx comp_lfun0l linear0 mul0e.
rewrite /block_expect /domain /finite_part /=.
case: ifP => d.
- rewrite - comp_lfunZl linearZ/=;
    rewrite - EFinM;
    congr EFin.
  by case: (\Tr (finite_part A \o rho)) => a b /=;
    rewrite mul0r subr0.
- have rp : 0 < r by rewrite lt_neqAle eq_sym rnz r0.
  by rewrite /mule/= eqe rnz lte_fin rp.
Qed.

Lemma pullback_nonnegative_statement (I : countType) (H K : chsType)  :
  (forall (f : I -> 'Hom(H,K)) (P : assertion I K),
  nonnegative P -> nonnegative (pullback f P))%R.
Proof.
move => f P [wf lb];
  split.
- move => i;
    apply/hermlfP;
    rewrite /pullback /block_pullback /finite_part /= !adjf_comp adjfK.
  by rewrite (hermlfP _ (wf i)) comp_lfunA.
- move => i;
    rewrite /block_lower_bound /compressed /pullback /block_pullback /domain /finite_part /= rmorph0 scale0r.
  pose D := domain (P i).
  pose E := kerh (((\1 : 'End(K)) - (D : 'End(K))) \o f i).
  have fd : f i \o E = D \o f i \o E.
    have h := comp_kerh (((\1 : 'End(K)) - (D : 'End(K))) \o f i).
    change ((((\1 : 'End(K)) - (D : 'End(K))) \o f i) \o E = 0) in h.
    have hf : ((\1 : 'End(K)) - (D : 'End(K))) \o f i = f i - ((D : 'End(K)) \o f i) by rewrite comp_lfunDl comp_lfunNl comp_lfun1l.
    rewrite hf comp_lfunDl comp_lfunNl in h.
    by move: h => /eqP;
    rewrite subr_eq0 => /eqP.
  have fa : E \o (f i)^A = E \o (f i)^A \o D.
    move: (congr1 (fun x : 'Hom(H, K) => x^A) fd).
    by rewrite !adjf_comp !hermf_adjE - comp_lfunA.
  have h := lef_form (f i \o E) (lb i).
  move: h;
    rewrite /block_lower_bound /compressed rmorph0 scale0r comp_lfun0r comp_lfun0l adjf_comp hermf_adjE.
  have right : D \o (f i \o E) = f i \o E by rewrite comp_lfunA - fd.
  by rewrite !comp_lfunA - fa - !comp_lfunA right !comp_lfunA.
Qed.

Lemma block_shift_nonnegative_bound (H : chsType) (A : block H) (m : R) :
  block_lower_bound A m -> block_lower_bound (block_shift ( - m) A) 0.
Proof.
rewrite /block_lower_bound /compressed /block_shift /domain /finite_part /=.
rewrite rmorph0 scale0r rmorphN scaleNr comp_lfunDr comp_lfunDl comp_lfunNr comp_lfunNl - comp_lfunZr - comp_lfunZl comp_lfun1r projf_idem.
by rewrite subv_ge0.
Qed.

Lemma block_expect_nonnegative (H : chsType) (A : block H) (rho : 'End(H)) :
  block_lower_bound A 0 -> rho \is psdlf -> (0 <= block_expect A rho)%E.
Proof.
move => lb pr;
  rewrite /block_expect.
case: ifP => [supp|];
  last by rewrite leey.
rewrite lee_fin.
have trace_comp : \Tr (finite_part A \o rho) = \Tr (compressed A \o rho).
  rewrite /compressed - !comp_lfunA.
  rewrite (lftraceC (domain A) (finite_part A \o (domain A \o rho))).
  by rewrite - comp_lfunA (eqP supp).
have cp : compressed A \is psdlf by rewrite psdlfE;
  move: lb;
  rewrite /block_lower_bound rmorph0 scale0r.
have pos := psdlf_TrM cp pr.
move: pos;
  rewrite - trace_comp lecE/= => /andP[_].
by [].
Qed.

Lemma block_shift_expect_nonnegative (H : chsType) (A : block H) (m : R) (rho : 'End(H)) :
  block_lower_bound A m -> rho \is psdlf ->
  (0 <= block_expect (block_shift ( - m) A) rho)%E.
Proof.
move => b p;
  exact: (@block_expect_nonnegative H (block_shift ( - m) A) rho (@block_shift_nonnegative_bound H A m b) p).
Qed.

Lemma hermitian_psd_trace_bound (H : chsType) (A rho : 'End(H)) (M : R) :
  A \is hermlf -> rho \is psdlf ->
  - (M%:C : C) *: (\1 : 'End(H)) ⊑ A ->
  A ⊑ (M%:C : C) *: (\1 : 'End(H)) ->
  `|\Tr (A \o rho)| <= (M%:C : C) * \Tr|rho|.
Proof.
move => ha pr al au.
have trreal : \Tr (A \o rho) \is Num.real.
  apply/CrealP;
  rewrite - lftrace_adj adjf_comp (hermlfP _ ha) (hermlfP _ (psdlf_herm pr)).
  exact: lftraceC.
have lo := (lef_psdtr _ _ al) rho pr.
have hi := (lef_psdtr _ _ au) rho pr.
rewrite - !comp_lfunZl comp_lfun1l !linearZ/= in lo hi.
rewrite (real_ler_norml _ trreal) (trfnorm_psd pr).
apply/andP;
  split => //;
  by rewrite - mulNr.
Qed.

Lemma block_order_form_statement (H : chsType)  :
  (forall A B : block H, block_wf A -> block_wf B ->
  (block_le A B <-> forall v, (block_form A v <= block_form B v)%E))%R.
Proof.
move => A B aw bw;
  split.
- move => [ed ab] v;
    rewrite /block_form.
  case eb : (domain B v == v);
    last by rewrite leey.
  have de : domain A \o domain B = (domain B : 'End(H)).
    by move: (congr1 (fun x : 'End(H) => x^A) ed);
    rewrite adjf_comp !hermf_adjE.
  have av : domain A v = v.
    move: (congr1 (fun x : 'End(H) => x v) de).
    by rewrite comp_lfunE (eqP eb).
  rewrite av eqxx lee_fin.
  have xy := (lef_dot _ _).1 ab v.
  rewrite /compressed !comp_lfunE - !hermf_dotE (eqP eb) in xy.
  by move: xy;
    rewrite lecE => /andP[].
- move => h.
  have de : domain A \o domain B = (domain B : 'End(H)).
    apply/lfunP => v;
    rewrite comp_lfunE.
    have hv := h (domain B v).
    rewrite /block_form projf_idemE eqxx in hv.
    case av : (domain A (domain B v) == domain B v) in hv.
  + exact: eqP av.
  + by move: hv;
      rewrite leye_eq.
    have ed : domain B \o domain A = (domain B : 'End(H)).
    by move: (congr1 (fun x : 'End(H) => x^A) de);
      rewrite adjf_comp !hermf_adjE.
    split => //;
      apply/lef_dot => v.
    have av : domain A (domain B v) = domain B v by rewrite - comp_lfunE de.
    have hv := h (domain B v).
    rewrite /block_form av projf_idemE !eqxx lee_fin in hv.
    rewrite /compressed !comp_lfunE - !hermf_dotE.
    have ar := hermlf_dotP _ aw (domain B v).
    have br := hermlf_dotP _ bw (domain B v).
    by rewrite - (RRe_real ar) - (RRe_real br) lecR.
Qed.

Lemma projector_support (H : chsType) (D : 'FP(H)) (rho : 'End(H)) :
  rho \is hermlf ->
  (D \o rho \o D = rho <-> D \o rho = rho).
Proof.
move => hr;
  split.
- move => supp;
    have h := congr1 (fun x : 'End(H) => D \o x) supp.
  move: h;
    rewrite !comp_lfunA projf_idem supp.
  by move => <- .
- move => left.
  have right : rho \o D = rho.
    by move: (congr1 (fun x : 'End(H) => x^A) left);
    rewrite adjf_comp (hermlfP _ hr) hermf_adjE.
  by rewrite left right.
Qed.

Lemma block_expect_outp (H : chsType) (A : block H) (v : H) :
  block_expect A [>v; v<] = block_form A v.
Proof.

have supp : (domain A \o [>v; v<] \o domain A == [>v; v<]) = (domain A v == v).
  apply/eqb_iff;
  rewrite !eq_iff;
  split => [s|dv].
+ have left := (projector_support (domain A) (is_hermlf [>v; v<])).1 s.
    have zz : [>domain A v - v;
    v<] = 0 by rewrite outpBl - outp_compr left subrr.
    move: zz => /eqP;
    rewrite outp_eq0 => /orP[/eqP/subr0_eq//|/eqP -> ].
    by rewrite linear0.
+ by rewrite outp_compr outp_compl hermf_adjE/= dv.
  by rewrite /block_expect /block_form supp outp_compr outp_trlf.
Qed.

Lemma trace_compression (H : chsType) (D : 'FP(H)) (a rho : 'End(H)) :
  D \o rho \o D = rho -> \Tr (D \o a \o D \o rho) = \Tr (a \o rho).
Proof.
move => supp;
  rewrite - !comp_lfunA.
rewrite (lftraceC D (a \o (D \o rho))).
by rewrite - comp_lfunA supp.
Qed.

Lemma block_order_trace_statement (H : chsType)  :
  (forall A B : block H, block_wf A -> block_wf B ->
  (block_le A B <-> forall rho : 'End(H), rho \is psdlf ->
    (block_expect A rho <= block_expect B rho)%E))%R.
Proof.
move => A B aw bw;
  split.
- move => [ed ab] rho pr;
    rewrite /block_expect.
  case bs : (domain B \o rho \o domain B == rho);
    last by rewrite leey.
  have de : domain A \o domain B = (domain B : 'End(H)).
    by move: (congr1 (fun x : 'End(H) => x^A) ed);
    rewrite adjf_comp !hermf_adjE.
  have bl := (projector_support (domain B) (psdlf_herm pr)).1 (eqP bs).
  have al : domain A \o rho = rho.
    by rewrite - {1}bl comp_lfunA de bl.
  have asupp := (projector_support (domain A) (psdlf_herm pr)).2 al.
  rewrite asupp eqxx lee_fin.
  have tr := (lef_psdtr _ _ ab) rho pr.
  rewrite /compressed (trace_compression (finite_part A) (eqP bs)) (trace_compression (finite_part B) (eqP bs)) in tr.
  by move: tr;
    rewrite lecE => /andP[].
- move => h;
    apply: (block_order_form_statement aw bw).2 => v.
  have hv := h [>v;
    v<] (is_psdlf [>v; v<]).
  by rewrite !block_expect_outp in hv.
Qed.

Lemma meet_support (H : chsType) (D E : 'FP(H)) (rho : 'End(H)) :
  rho \is hermlf ->
  ((caph (HSType D) (HSType E)) \o rho \o (caph (HSType D) (HSType E)) == rho) =
  ((D \o rho \o D == rho) && (E \o rho \o E == rho)).
Proof.
move => hr;
  apply/eqb_iff;
  split.
- move => /eqP s;
    have left := (projector_support _ hr).1 s.
  have dl : D \o caph (HSType D) (HSType E) = (caph (HSType D) (HSType E) : 'End(H)).
    apply/eqP;
    by move: (lehIl (HSType D) (HSType E));
    rewrite leh_compr !hsE.
  have el : E \o caph (HSType D) (HSType E) = (caph (HSType D) (HSType E) : 'End(H)).
    apply/eqP;
    by move: (lehIr (HSType E) (HSType D));
    rewrite leh_compr !hsE.
  apply/andP;
    split;
    apply/eqP;
    apply: (projector_support _ hr).2.
  + by rewrite - {1}left comp_lfunA dl left.
  + by rewrite - {1}left comp_lfunA el left.
- move => /andP[/eqP ds /eqP es];
    apply/eqP;
    apply: (projector_support _ hr).2.
  have dl := (projector_support _ hr).1 ds.
  have el := (projector_support _ hr).1 es.
  apply/lfunP => v;
    rewrite comp_lfunE;
    apply/memhP.
  rewrite memhI !memhE !hsE;
    apply/andP;
    split;
    apply/eqP.
  + by rewrite - comp_lfunE dl.
  + by rewrite - comp_lfunE el.
Qed.

Lemma block_add_trace_statement (H : chsType)  :
  (forall (A B : block H) (rho : 'End(H)),
  block_wf A -> block_wf B -> rho \is psdlf ->
  block_expect (block_add A B) rho =
    (block_expect A rho + block_expect B rho)%E)%R.
Proof.
move => A B rho _ _ pr;
  rewrite /block_expect /block_add /domain /finite_part /=.
rewrite (meet_support A.1 B.1 (psdlf_herm pr)).
case da : (A.1 \o rho \o A.1 == rho);
  case db : (B.1 \o rho \o B.1 == rho) => /=.
- by rewrite comp_lfunDl linearD/= raddfD.
- by rewrite addey.
- by rewrite addye.
- by rewrite addye.
Qed.

Lemma form_support (H K : chsType) (D : 'FP(K)) (f : 'Hom(H, K)) :
  (D \o (f \o f^A) \o D == f \o f^A) = (D \o f == f).
Proof.
apply/eqb_iff;
  rewrite !eq_iff;
  split.
- move => s.
  have hr : f \o f^A \is hermlf by apply/hermlfP;
    rewrite adjf_comp adjfK.
  have left := (projector_support D hr).1 s.
  pose C := (~` (HSType D))%HS.
  have cp : C \o D = 0 by rewrite - {1}(hsE D);
    exact: hsOx_comp.
  have cr : C \o (f \o f^A) = 0 by rewrite - {1}left comp_lfunA cp comp_lfun0l.
  have cf : C \o f = 0.
    apply/eqP;
    rewrite - formV_eq0 adjf_comp hermf_adjE !comp_lfunA - (comp_lfunA C f f^A) cr comp_lfun0l.
    by [].
  apply/lfunP => v;
    rewrite comp_lfunE.
  have hz : C (f v) = 0 by rewrite - comp_lfunE cf lfunE.
  have mem : f v \in HSType D by apply/memhOP.
  by move: mem;
    rewrite memhE hsE => /eqP.
- move => df.
  have fd : f^A \o D = f^A.
    by move: (congr1 (fun x : 'Hom(H, K) => x^A) df);
    rewrite adjf_comp hermf_adjE.
  by rewrite comp_lfunA df - comp_lfunA fd.
Qed.

Lemma kernel_range (H K G : chsType) (f : 'Hom(H, K)) (g : 'Hom(G, H)) :
  (kerh f \o g == g) = (f \o g == 0).
Proof.
apply/eqb_iff;
  rewrite !eq_iff;
  split.
- move => s;
    by rewrite - {1}s comp_lfunA comp_kerh comp_lfun0l.
- move => s;
    apply/lfunP => v;
    rewrite comp_lfunE;
    apply/memhP.
  by rewrite memh_kerE - comp_lfunE s lfunE.
Qed.

Lemma pullback_support (H K : chsType) (D : 'FP(K)) (f : 'Hom(H, K)) (rho : 'End(H)) :
  rho \is psdlf ->
  (kerh (((\1 : 'End(K)) - (D : 'End(K))) \o f) \o rho \o
  kerh (((\1 : 'End(K)) - (D : 'End(K))) \o f) == rho) =
  (D \o (f \o rho \o f^A) \o D == f \o rho \o f^A).
Proof.
move => pr;
  have [g rg] := gef0_form (psdlf_ge0 pr).
rewrite rg form_support.
have fg : f \o (g \o g^A) \o f^A = (f \o g) \o (f \o g)^A by rewrite adjf_comp !comp_lfunA.
rewrite fg form_support kernel_range !comp_lfunA.
rewrite comp_lfunDl comp_lfunNl comp_lfun1l comp_lfunDl comp_lfunNl.
by rewrite subr_eq0 eq_sym.
Qed.

Lemma pullback_trace_statement (H K : chsType)  :
  (forall (f : 'Hom(H,K)) (A : block K) (rho : 'End(H)),
  block_wf A -> rho \is psdlf ->
  block_expect (block_pullback f A) rho =
    block_expect A (f \o rho \o f^A))%R.
Proof.
move => f A rho _ pr;
  rewrite /block_expect /block_pullback /domain /finite_part /=.
rewrite (pullback_support A.1 f pr).
case: ifP => // _;
  congr EFin;
  congr Re.
rewrite - !comp_lfunA (lftraceC f^A (A.2 \o (f \o rho))).
by rewrite !comp_lfunA.
Qed.

Lemma block_form_homogeneous (H : chsType) (A : block H) (v : H) (c : C) :
  block_form A (c *: v) =
  (((Normc.normc c)^+2)%:E * block_form A v)%E.
Proof.
case: (c =P 0) => [ -> |cnz].
- by rewrite scale0r /block_form linear0 eqxx linear0 dotp0 Normc.normc0 expr0n mul0e.
- have cn0 : c != 0 by apply/eqP.
  have normpos : 0 < Normc.normc c.
    have h : (0 : C) < `|c| by rewrite normr_gt0.
    change (is_true ((0%:C : C) < (Normc.normc c)%:C)) in h.
    by move: h;
    rewrite ltcR.
  have dom : (domain A (c *: v) == c *: v) = (domain A v == v).
    by rewrite linearZ/= (inj_eq (scalerI cn0)).
  rewrite /block_form dom;
    case: ifP => d.
  + rewrite linearZ/= dotpZl dotpZr mulrA - normCKC.
    rewrite - EFinM;
      congr EFin.
    have normE : `|c|^+2 = ((Normc.normc c)^+2)%:C.
      by rewrite - rmorphXn.
    rewrite normE;
      by case: ([<v; finite_part A v>]) => a b /=;
      rewrite mul0r subr0.
  + by rewrite /mule/= eqe expf_eq0 (negbTE (lt0r_neq0 normpos)) lte_fin (exprn_gt0 2 normpos).
Qed.

Lemma block_order_normalized (H : chsType) (A B : block H) :
  block_wf A -> block_wf B ->
  (forall v : 'NS(H), (block_form A (v : (H : hermitianType)) <= block_form B (v : (H : hermitianType)))%E) -> block_le A B.
Proof.
move => aw bw test;
  apply: (@block_order_form_statement H A B aw bw).2 => v.
case: (v =P 0) => [ -> |vnz].
- by rewrite /block_form !linear0 !eqxx.
- have v0 : v != 0 by apply/eqP.
  have pn : [<normd v;
    normd v>] = 1 by rewrite dotp_norm norm_normd v0 expr1n.
  have hn := test (NS_Build pn).
  change (is_true ((block_form A (normd v) <= block_form B (normd v))%E)) in hn.
  rewrite /normd !block_form_homogeneous in hn.
  have np : 0 < Normc.normc ((`|v| : C)^-1)%R.
    have h : (0 : C) < `|((`|v| : C)^-1)%R| by rewrite normr_gt0 invr_eq0 normr_eq0.
    change (is_true ((0%:C : C) < (Normc.normc ((`|v| : C)^-1)%R)%:C)) in h.
    by move: h;
    rewrite ltcR.
  move: hn;
    rewrite lee_pmul2l // lte_fin exprn_gt0 //.
Qed.

(* AssertionFormsSum *)

Lemma block_form_nonnegative (H : chsType) (A : block H) (v : H) :
  block_lower_bound A 0 -> (0 <= block_form A v)%E.
Proof.
move => lb;
  rewrite - block_expect_outp.
exact: (@block_expect_nonnegative H A [>v; v<] lb (is_psdlf [>v; v<])).
Qed.

Lemma block_form_pullback (H K : chsType) (f : 'Hom(H, K)) (A : block K) (v : H) :
  block_form (block_pullback f A) v = block_form A (f v).
Proof.
rewrite /block_form /block_pullback /domain /finite_part /=.
have dp : (kerh (((\1 : 'End(K)) - (A.1 : 'End(K))) \o f) v == v) = (A.1 (f v) == f v).
  by rewrite - memhE memh_kerE comp_lfunE !lfunE/= !lfunE/= subr_eq0 eq_sym.
rewrite dp !comp_lfunE adj_dotEr.
by [].
Qed.

Lemma represented_nonnegative (J : countType) (H : chsType) (A : J -> block H) (B : block H) :
  represents_sum A B -> block_nonnegative B.
Proof.
move => [wf rep];
  split => //.
rewrite /block_lower_bound rmorph0 scale0r - psdlfE;
  apply/psdlfP => v.
rewrite /compressed !comp_lfunE - hermf_dotE.
have pos : (0 <= positive_esum (fun j => block_form (A j) (domain B v)))%E.
  apply: le_ereal_sup_tmp;
  exists 0;
  last exact: lexx.
  exists fset0;
  by rewrite big_fset0.
rewrite - rep /block_form projf_idemE eqxx lee_fin in pos.
have real := hermlf_dotP _ wf (domain B v).
rewrite - (RRe_real real).
change ((0%:C : C) <= (Re ([<domain B v; finite_part B (domain B v)>]))%:C).
by rewrite lecR.
Qed.

Lemma sum_block_nonnegative (J : countType) (H : chsType) (A : J -> block H) :
  block_nonnegative (sum_block A).
Proof.
rewrite /sum_block;
  case: xgetP => [B _ rep|];
  first exact: represented_nonnegative rep.
move => _;
  split;
  first exact: is_hermlf.
by rewrite /block_lower_bound /compressed /domain /finite_part /block_infinity /= rmorph0 scale0r !comp_lfun0l.
Qed.

Lemma positive_sum_admissible_statement (I : countType) (H : chsType) (J : countType)  :
  (forall P : J -> assertion I H,
  (forall j, nonnegative (P j)) -> nonnegative (positive_sum P))%R.
Proof.
move => P _;
  split => i;
  exact: (sum_block_nonnegative (fun j => P j i)).1 || exact: (sum_block_nonnegative (fun j => P j i)).2.
Qed.

Lemma sum_block_correct_of_exists (J : countType) (H : chsType) (A : J -> block H) :
  (exists B, represents_sum A B) -> represents_sum A (sum_block A).
Proof.
exact: xgetPex.
Qed.

Lemma block_form_add (H : chsType) (A B : block H) (v : H) :
  block_wf A -> block_wf B ->
  block_form (block_add A B) v = (block_form A v + block_form B v)%E.
Proof.
move => aw bw;
  have h := @block_add_trace_statement H A B [>v;
  v<] aw bw (is_psdlf [>v; v<]).
by rewrite !block_expect_outp in h.
Qed.

Lemma block_form_scale (H : chsType) (r : R) (A : block H) (v : H) :
  0 <= r -> block_wf A ->
  block_form (block_scale r A) v = (r%:E * block_form A v)%E.
Proof.
move => r0 aw;
  have h := @block_scale_trace_statement H r A [>v;
  v<] r0 aw (is_psdlf [>v; v<]).
by rewrite !block_expect_outp in h.
Qed.

Lemma block_form_shift (H : chsType) (r : R) (A : block H) (v : H) :
  block_form (block_shift r A) v =
  (block_form A v + (r * Re ([<v; v>]))%:E)%E.
Proof.
have h := @block_shift_expect H r A [>v;
  v<].
by rewrite !block_expect_outp outp_trlf in h.
Qed.

Lemma represents_sum_unique (J : countType) (H : chsType)
  (A : J -> block H) (B D : block H) :
  represents_sum A B -> represents_sum A D -> block_equiv B D.
Proof.
move => [bw be] [dw de];
  split.
- apply: (@block_order_form_statement H B D bw dw).2 => v;
    by rewrite be de.
- apply: (@block_order_form_statement H D B dw bw).2 => v;
    by rewrite be de.
Qed.

(* ExpectationBase *)

Section ExpectationBase.

Local Open Scope ereal_scope.

Lemma positive_esum_ge0 (J : countType) (f : J -> \bar R) :
  0 <= positive_esum f.
Proof.
apply: le_ereal_sup_tmp.
exists 0;
  last exact: lexx.
exists fset0;
  by rewrite big_fset0.
Qed.

Lemma positive_esum_ext (J : countType) (f g : J -> \bar R) :
  f =1 g -> positive_esum f = positive_esum g.
Proof.
move => Hfg;
  have -> : f = g by apply/funext.
by [].
Qed.

Lemma positive_esum0 (J : countType) :
  positive_esum (fun _ : J => 0) = 0.
Proof.
apply/eqP;
  rewrite eq_le positive_esum_ge0 andbT.
apply: ge_ereal_sup => x [F -> ].
by rewrite big1.
Qed.

Lemma positive_esum_mono (J : countType) (f g : J -> \bar R) :
  (forall j, f j <= g j) -> positive_esum f <= positive_esum g.
Proof.
move => Hfg;
  apply: ge_ereal_sup => x [F -> ].
apply: le_ereal_sup_tmp;
  exists (\sum_(j : F) g (val j));
  last first.
- by apply: lee_sum => i _;
    exact: Hfg.
- by exists F.
Qed.

Lemma positive_esum_ge1 (J : countType) (f : J -> \bar R) (j : J) :
  f j <= positive_esum f.
Proof.
apply: le_ereal_sup_tmp;
  exists (f j);
  last exact: lexx.
exists [fset j]%fset;
  by rewrite big_fset1.
Qed.

Lemma positive_esum_pinf (J : countType) (f : J -> \bar R) (j : J) :
  f j = +oo -> positive_esum f = +oo.
Proof.
move => Hj;
  apply/eqP;
  rewrite - leye_eq - Hj.
exact: positive_esum_ge1.
Qed.

Lemma shifted_infinity_expect (H : chsType) (r : R) (rho : 'End(H)) :
  (rho != 0)%R -> block_expect (block_shift r block_infinity) rho = +oo.
Proof.
move => Hnz;
  rewrite /block_expect /block_shift /block_infinity /domain /Block /=.
by rewrite comp_lfun0l comp_lfun0r eq_sym (negPf Hnz).
Qed.

Lemma positive_esum_native (J : countType) (f : J -> \bar R) :
  positive_esum f = PosEsum.pos_esum [set : J] f.
Proof.
rewrite /positive_esum /PosEsum.pos_esum;
  congr (ereal_sup _).
apply/seteqP;
  split.
- move => x [F -> ];
    exists [set` F].
  + by split.
  + by rewrite fsbig_finite// set_fsetK big_seq_fsetE.
- move => x [B [HB _] <- ];
    exists (fset_set B).
  by rewrite fsbig_finite// big_seq_fsetE.
Qed.

Lemma positive_esum_esum (J : countType) (f : J -> \bar R) :
  (forall j, 0 <= f j) -> positive_esum f = esum [set : J] f.
Proof.
by move => Hf;
  rewrite positive_esum_native /PosEsum.pos_esum ge0_esum.
Qed.

Lemma positive_esum_add (J : countType) (f g : J -> \bar R) :
  (forall j, 0 <= f j) -> (forall j, 0 <= g j) ->
  positive_esum (fun j => f j + g j) = positive_esum f + positive_esum g.
Proof.
move => Hf Hg;
  rewrite !positive_esum_native.
by apply: PosEsum.pos_esumD => j _;
  [exact: Hf | exact: Hg].
Qed.

Lemma chosen_lower_boundP (I : countType) (H : chsType)
  (P : assertion I H) : admissible P -> lower_bound P (chosen_lower_bound P).
Proof.
move => [_ Hlb];
  exact: xgetPex Hlb.
Qed.

Lemma expect_neginfty_excluded_statement (I : countType) (H : chsType)  :
  (forall (P : assertion I H) (rho : I -> 'End(H)),
  admissible P -> state_wf rho -> expect P rho <> -oo%E)%R.
Proof.
move => P rho _ _;
  apply/eqP.
rewrite /expect /expect_with adde_eq_ninfty /=.
have Hge := positive_esum_ge0
  (fun i => block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i)).
apply/negP => /eqP Heq.
by move: Hge;
  rewrite Heq.
Qed.

Lemma guard_finite_support_statement (I : countType) (H : chsType)  :
  (forall (g : I -> bool) (P : assertion I H) (rho : I -> 'End(H)),
  admissible P -> state_wf rho -> expect (guard g P) rho <> +oo%E ->
  forall i, g i = false -> rho i = 0)%R.
Proof.
move => g P rho _ _ Hfin i Hi.
apply/eqP;
  apply/negPn/negP => Hnz.
apply: Hfin;
  rewrite /expect /expect_with.
have Hinf : positive_esum
    (fun j => block_expect (block_shift ( - chosen_lower_bound (guard g P))
      (guard g P j)) (rho j)) = +oo.
  apply: (positive_esum_pinf (j := i)).
  by rewrite /guard Hi shifted_infinity_expect.
by rewrite Hinf addey.
Qed.

Local Close Scope ereal_scope.

Lemma nonnegative_sum_sup (J : countType) (f : J -> R) :
  summable f -> (forall j, (0 <= f j)%R) ->
  sum f = etsup (psum_preset f).
Proof.
move => Hs Hf.
have Habs : (fun j => `|(Summable.build Hs) j|%R) = f.
  by apply/funext => j;
  rewrite /= ger0_norm.
have Hc := @summable_norm_cvg J R R _ (Summable.build Hs).
rewrite /normf Habs in Hc.
exact: cvg_lim Hc.
Qed.

Lemma nonnegative_positive_esum (J : countType) (f : J -> R) :
  summable f -> (forall j, (0 <= f j)%R) ->
  positive_esum (fun j => (f j)%:E) = (sum f)%:E.
Proof.
move => Hs Hf;
  rewrite (nonnegative_sum_sup Hs Hf).
have Hset : [set x | exists F : {fset J},
    x = (\sum_(j : F) (f (val j))%:E)%E] = EFin @` (psum_preset f).
  apply/seteqP;
  split.
- move => x [F -> ];
    exists (psum f F);
    first by exists F.
    by rewrite /psum sumEFin.
- move => x [y [F -> ] <- ];
    exists F;
    by rewrite /psum sumEFin.
  rewrite /positive_esum Hset ereal_sup_EFin//.
- have Habs : (fun j => `|f j|%R) = f by apply/funext => j;
    rewrite /= ger0_norm.
  by have [Hne Hub] := has_sup_psum_preset Hs;
    rewrite /normf Habs in Hub.
- exists 0%R;
    exists fset0;
    by rewrite psum0.
Qed.

Lemma real_psum (J : choiceType) (f : J -> C) (F : {fset J}) :
  psum (fun j => Re (f j)) F = Re (psum f F).
Proof.
by rewrite /psum raddf_sum.
Qed.

Lemma trace_weights_summable (J : countType) (H : chsType)
  (rho : J -> 'End(H)) :
  summable rho -> summable (fun j => Re (\Tr (rho j))).
Proof.
move => Hs;
  have [M HM0 HM] := summable_bounded (Summable.build Hs).
apply/summableW;
  exists (Re M) => F.
rewrite - (lecR _ (Re M)) (RRe_real (ger0_real HM0)).
apply: (le_trans _ (HM F));
  rewrite /psum rmorph_sum /=.
apply: ler_sum => j _.
exact: le_trans (normc_ge_Re _) (trfnorm_ge_trlf _).
Qed.

Lemma trace_weight_nonnegative (H : chsType) (rho : 'End(H)) :
  rho \is psdlf -> 0 <= Re (\Tr rho).
Proof.
move => Hpos;
  have Htr := psdlf_trlf Hpos.
by move: Htr;
  rewrite lecE /= => /andP[].
Qed.

Lemma real_sum (J : countType) (f : J -> C) :
  summable f -> sum (fun j => Re (f j)) = Re (sum f).
Proof.
move => Hs;
  apply: cvg_lim;
  first exact: Rhausdorff.
have Hc : psum f @ totally --> sum f.
  exact/cvgP/(summable_cvg (f := Summable.build Hs)).
have Hr : (fun F => Re (psum f F)) @ totally --> Re (sum f).
  apply: continuous_cvg => //;
  exact: re_continuous.
rewrite - (funext (real_psum f)) in Hr.
exact: Hr.
Qed.

Lemma trace_summable (J : countType) (H : chsType) (rho : J -> 'End(H)) :
  summable rho -> summable (fun j => \Tr (rho j)).
Proof.
move => Hs;
  have [M HM0 HM] := summable_bounded (Summable.build Hs).
apply/summableW;
  exists M => F.
apply: (le_trans _ (HM F));
  rewrite /psum.
by apply: ler_sum => j _;
  exact: trfnorm_ge_trlf.
Qed.

Lemma trace_weights_mass (J : countType) (H : chsType) (rho : J -> 'End(H)) :
  summable rho -> sum (fun j => Re (\Tr (rho j))) = raw_mass rho.
Proof.
move => Hs;
  exact: real_sum (trace_summable Hs).
Qed.

Lemma positive_esum_weighted (J : countType) (f : J -> \bar R)
  (w : J -> R) (c : R) :
  (forall j, (0 <= f j)%E) -> (forall j, 0 <= w j) ->
  summable w -> 0 <= c ->
  positive_esum (fun j => (f j + (c * w j)%:E)%E) =
  (positive_esum f + (c * sum w)%:E)%E.
Proof.
move => Hf Hw Hs Hc.
have Hcw0 j : (0 <= (c * w j)%:E)%E by rewrite lee_fin mulr_ge0.
rewrite (positive_esum_add Hf Hcw0).
congr (_ + _)%E.
have Hcw : summable (fun j => c * w j).
  apply/summableW.
  have [M HM] := (proj1 (summableW w)) Hs.
  exists (c * M) => F;
  rewrite /psum.
  under eq_bigr do rewrite normrM ger0_norm//.
  rewrite - mulr_sumr;
  apply: ler_wpM2l => //;
  exact: HM.
have Hcwpos j : 0 <= c * w j by exact: mulr_ge0.
rewrite (nonnegative_positive_esum Hcw Hcwpos).
congr (EFin _).
change (sum (c *: Summable.build Hs) = c * sum (Summable.build Hs)).
exact: summable_sumZ.
Qed.

Lemma positive_esum_scale (J : countType) (f : J -> \bar R) (c : R) :
  (forall j, (0 <= f j)%E) -> 0 <= c ->
  positive_esum (fun j => (c%:E * f j)%E) =
  (c%:E * positive_esum f)%E.
Proof.
move => Hf Hc;
  rewrite !positive_esum_native.
by apply: PosEsum.pos_esumZ;
  [rewrite lee_fin|move => j _; exact: Hf].
Qed.

End ExpectationBase.

(* ExpectationFinite *)

Lemma positive_esum_finType (I : finType) (f : I -> \bar R) :
  (forall i, (0 <= f i)%E) -> positive_esum f = (\sum_i f i)%E.
Proof.
move => Hnn.
have Hfin : finite_set [set : I] := finite_finset.
have Hnon i : [set : I] i -> (0 <= f i)%E by move => _;
  exact: Hnn.
rewrite (positive_esum_esum Hnn) (@esum_fset R I [set : I] f Hfin Hnon).
have HE : [set : I] = [set` enum I].
  by apply/seteqP;
  split => i /=;
  rewrite mem_enum.
rewrite HE - (@fsbig_seq (\bar R) 0%E +%E I (enum I) f (enum_uniq I)).
by rewrite big_enum.
Qed.

Lemma positive_esum_sum (I : countType) (J : finType) (f : I -> J -> \bar R) :
  (forall i j, (0 <= f i j)%E) ->
  positive_esum (fun i => (\sum_j f i j)%E) =
  (\sum_j positive_esum (fun i => f i j))%E.
Proof.
move => Hnn.
have Houter i : (0 <= \sum_j f i j)%E by apply: sume_ge0 => j _;
  exact: Hnn.
rewrite (positive_esum_esum Houter)
  (@exchange_esum_sum R I J [set : I] (index_enum J) predT f (fun i j _ _ => Hnn i j)).
apply: eq_bigr => j _;
  symmetry;
  exact: positive_esum_esum (fun i => Hnn i j).
Qed.

(* ExpectationAlgebra *)

Lemma block_shift_difference (H : chsType) (A : block H) (rho : 'End(H))
  (m n : R) :
  block_expect (block_shift ( - m) A) rho =
  (block_expect (block_shift ( - n) A) rho +
  ((n - m) * Re (\Tr rho))%:E)%E.
Proof.
rewrite !block_shift_expect.
rewrite - addeA - EFinD - mulrDl addrA addNr sub0r.
by [].
Qed.

Lemma expect_with_ordered (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) (m n : R) :
  (forall i, rho i \is psdlf) -> summable rho -> m <= n ->
  (forall i, (0 <= block_expect (block_shift ( - n) (P i)) (rho i))%E) ->
  expect_with m P rho = expect_with n P rho.
Proof.
move => Hpos Hs Hmn Hnn;
  rewrite /expect_with.
have Hseries : positive_esum
    (fun i => block_expect (block_shift ( - m) (P i)) (rho i)) =
    (positive_esum (fun i => block_expect (block_shift ( - n) (P i)) (rho i)) +
      ((n - m) * raw_mass rho)%:E)%E.
  transitivity (positive_esum (fun i =>
    (block_expect (block_shift ( - n) (P i)) (rho i) +
      ((n - m) * Re (\Tr (rho i)))%:E)%E)).
- apply: positive_esum_ext => i;
    exact: block_shift_difference.
- have Hw i := trace_weight_nonnegative (Hpos i).
    have HwS := trace_weights_summable Hs.
    have Hc : 0 <= n - m by rewrite subr_ge0.
    rewrite (@positive_esum_weighted I _ _ (n - m) Hnn Hw HwS Hc).
    by rewrite (trace_weights_mass Hs).
  rewrite Hseries addeCA - EFinD - mulrDl addrCA subrr addr0 addeC.
  by [].
Qed.

Lemma block_shift_add (H : chsType) (A : block H) (r s : R) :
  block_shift r (block_shift s A) = block_shift (r + s) A.
Proof.
rewrite /block_shift /domain /finite_part /= rmorphD scalerDl addrA.
by rewrite addrAC.
Qed.

Lemma block_shift0 (H : chsType) (A : block H) : block_shift 0 A = A.
Proof.
by case: A => D A;
  rewrite /block_shift /domain /finite_part /Block /= rmorph0 scale0r addr0.
Qed.

Lemma lower_bound_shift (I : countType) (H : chsType) (P : assertion I H)
  (m r : R) : lower_bound P m -> lower_bound (shift r P) (m + r).
Proof.
move => lb i;
  rewrite /shift /block_lower_bound /compressed /block_shift /domain /finite_part /=.
have h := lef_add2rP ((r%:C : C) *: (domain (P i) : 'End(H))) (lb i).
move: h;
  rewrite rmorphD scalerDl.
by rewrite comp_lfunDr comp_lfunDl - !comp_lfunZr - !comp_lfunZl comp_lfun1r projf_idem.
Qed.

Lemma expect_with_zero (I : countType) (H : chsType) (P : assertion I H)
  (rho : I -> 'End(H)) :
  expect_with 0 P rho = positive_esum (fun i => block_expect (P i) (rho i)).
Proof.
rewrite /expect_with mul0r add0e.
by apply: positive_esum_ext => i;
  rewrite oppr0 block_shift0.
Qed.

Lemma positive_esum_eq0 (I : countType) (f : I -> \bar R) :
  (forall i, (0 <= f i)%E) ->
  (positive_esum f = 0%E <-> forall i, f i = 0%E).
Proof.
move => Hf;
  split => [Hz i|Hz].
- apply/eqP;
    rewrite eq_le Hf andbT - Hz;
    exact: positive_esum_ge1.
- rewrite (positive_esum_ext Hz);
    exact: positive_esum0.
Qed.

Lemma block_projective_expect (H : chsType) (D : 'FP(H)) (rho : 'End(H)) :
  block_expect (Block D 0) rho =
  (if D \o rho \o D == rho then 0 else +oo)%E.
Proof.
by rewrite /block_expect /domain /finite_part /= comp_lfun0l linear0.
Qed.

Lemma expect_bound_independent_statement (I : countType) (H : chsType)  :
  (forall (P : assertion I H) (rho : I -> 'End(H)) (m n : R),
  admissible P -> state_wf rho -> lower_bound P m -> lower_bound P n ->
  expect_with m P rho = expect_with n P rho)%R.
Proof.
move => P rho m n _ [Hpos [Hs _]] Hm Hn.
case: (lerP m n) => Hmn.
- apply: expect_with_ordered => // i.
  exact: block_shift_expect_nonnegative (Hn i) (Hpos i).
- symmetry;
    apply: expect_with_ordered => //;
    first exact: ltW Hmn.
  move => i;
    exact: block_shift_expect_nonnegative (Hm i) (Hpos i).
Qed.

Lemma expect_reference (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) (m : R) :
  admissible P -> state_wf rho -> lower_bound P m ->
  expect P rho = expect_with m P rho.
Proof.
move => HP Hr Hm.
exact: (@expect_bound_independent_statement I H P rho (chosen_lower_bound P) m HP Hr (chosen_lower_boundP HP) Hm).
Qed.

Lemma expect_nonnegative_sum (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) :
  nonnegative P -> state_wf rho ->
  expect P rho = positive_esum (fun i => block_expect (P i) (rho i)).
Proof.
move => HP Hr;
  rewrite - (expect_with_zero P rho).
apply: expect_reference => //;
  first exact: admissible_nonnegative_statement HP.
exact: HP.2.
Qed.

Lemma expect_nonnegative_statement (I : countType) (H : chsType)  :
  (forall (P : assertion I H) (rho : I -> 'End(H)),
  nonnegative P -> state_wf rho -> (0 <= expect P rho)%E)%R.
Proof.
move => P rho HP Hr;
  rewrite (expect_nonnegative_sum HP Hr).
exact: positive_esum_ge0.
Qed.

Lemma guard_lower_bound (I : countType) (H : chsType) (g : I -> bool)
  (P : assertion I H) (m : R) :
  lower_bound P m -> lower_bound (guard g P) m.
Proof.
move => Hm i;
  rewrite /guard;
  case: (g i);
  first exact: Hm.
by rewrite /block_lower_bound /compressed /block_infinity /domain /finite_part /= scaler0 comp_lfun0l comp_lfun0l.
Qed.

Lemma guard_expect_statement (I : countType) (H : chsType)  :
  (forall (g : I -> bool) (P : assertion I H) (rho : I -> 'End(H)),
  admissible P -> state_wf rho -> (forall i, g i = false -> rho i = 0) ->
  expect (guard g P) rho = expect P rho)%R.
Proof.
move => g P rho HP Hr Hguard.
have Href := expect_reference (guard_admissible_statement g HP) Hr
  (guard_lower_bound g (chosen_lower_boundP HP)).
rewrite Href /expect /expect_with.
congr (_ + _)%E;
  apply: positive_esum_ext => i.
rewrite /guard;
  case Hi : (g i);
  first by [].
by rewrite (Hguard i Hi) !block_zero_trace_statement.
Qed.

Lemma projective_zero_statement (I : countType) (H : chsType)  :
  (forall (D : I -> 'FP(H)) (rho : I -> 'End(H)), state_wf rho ->
  (expect (projective D) rho = 0%E <->
    forall i, D i \o rho i \o D i = rho i))%R.
Proof.
move => D rho Hr;
  rewrite (expect_nonnegative_sum (projective_admissible_statement D) Hr).
have Hnon i : (0 <= block_expect (projective D i) (rho i))%E.
  exact: (@block_expect_nonnegative H (projective D i) (rho i) ((projective_admissible_statement D).2 i) (Hr.1 i)).
rewrite (positive_esum_eq0 Hnon);
  split.
- move => H0 i;
    move: (H0 i);
    rewrite /projective block_projective_expect.
  by case: ifP => [/eqP//|] _;
    move => /eqP.
- move => Hsupp i;
    rewrite /projective block_projective_expect.
  by rewrite Hsupp eqxx.
Qed.

(* ExpectationLinear *)

Lemma expect_shift_statement (I : countType) (H : chsType)  :
  (forall (r : R) (P : assertion I H) (rho : I -> 'End(H)),
  admissible P -> state_wf rho ->
  expect (shift r P) rho = (expect P rho + (r * raw_mass rho)%:E)%E)%R.
Proof.
move => r P rho HP Hr.
have Href := expect_reference (shift_admissible_statement r HP) Hr
  (lower_bound_shift r (chosen_lower_boundP HP)).
rewrite Href /expect /expect_with.
have Hterm i : block_expect
    (block_shift ( - (chosen_lower_bound P + r)) (shift r P i)) (rho i) =
    block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i).
  by rewrite /shift block_shift_add opprD - addrA addNr addr0.
rewrite (positive_esum_ext Hterm) addeAC - EFinD - mulrDl.
by [].
Qed.

Lemma zero_expect (I : countType) (H : chsType) (rho : I -> 'End(H)) :
  state_wf rho -> expect (@zero I H) rho = 0%E.
Proof.
move => Hr.
have Hzero : nonnegative (@zero I H).
  split;
  first by move => i;
  exact: is_hermlf.
  move => i;
  rewrite /lower_bound /block_lower_bound /compressed /zero /block_zero /block_embed /domain /finite_part /= rmorph0 scale0r comp_lfun0r comp_lfun0l.
  by [].
rewrite (expect_nonnegative_sum Hzero Hr).
transitivity (positive_esum (fun _ : I => 0%E));
  last exact: positive_esum0.
apply: positive_esum_ext => i.
by rewrite /zero /block_zero /block_embed /block_expect /domain /finite_part /= comp_lfun1l comp_lfun1r eqxx comp_lfun0l linear0.
Qed.

Lemma lower_bound_scale (I : countType) (H : chsType) (P : assertion I H)
  (m r : R) : 0 <= r -> r != 0 -> lower_bound P m ->
  lower_bound (scale r P) (r * m).
Proof.
move => r0 rnz lb i;
  rewrite /scale /block_scale (negbTE rnz) /block_lower_bound /compressed /domain /finite_part /=.
have rp : (0 : C) < r%:C by change ((0%:C : C) < r%:C);
  rewrite ltcR lt_neqAle eq_sym rnz.
have h := lef_pscale2lP rp (lb i).
move: h;
  by rewrite /block_lower_bound /compressed scalerA rmorphM - comp_lfunZr - comp_lfunZl.
Qed.

Lemma block_shift_scale (H : chsType) (A : block H) (m r : R) : r != 0 ->
  block_shift ( - (r * m)) (block_scale r A) =
  block_scale r (block_shift ( - m) A).
Proof.
move => rnz;
  rewrite /block_shift /block_scale (negbTE rnz) /domain /finite_part /=.
by rewrite scalerDr scalerA !rmorphN rmorphM mulrN.
Qed.

Lemma expect_scale_statement (I : countType) (H : chsType)  :
  (forall (r : R) (P : assertion I H) (rho : I -> 'End(H)),
  0 <= r -> admissible P -> state_wf rho ->
  expect (scale r P) rho = (r%:E * expect P rho)%E)%R.
Proof.
move => r P rho Hr HP Hstate.
case: (eqVneq r 0) => [ -> |Hnz].
- have Hscale : scale 0 P = @zero I H.
    by apply/funext => i;
    rewrite /scale /block_scale eqxx.
  by rewrite Hscale (zero_expect Hstate) mul0e.
- have Href := expect_reference (scale_admissible_statement Hr HP) Hstate
    (lower_bound_scale Hr Hnz (chosen_lower_boundP HP)).
  rewrite Href /expect /expect_with.
  have Hterm i : block_expect
      (block_shift ( - (r * chosen_lower_bound P)) (scale r P i)) (rho i) =
      (r%:E * block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i))%E.
    rewrite /scale block_shift_scale//.
    exact: (@block_scale_trace_statement H r (block_shift ( - chosen_lower_bound P) (P i))
      (rho i) Hr ((shift_admissible_statement ( - chosen_lower_bound P) HP).1 i) (Hstate.1 i)).
  have Hnn i := block_shift_expect_nonnegative (chosen_lower_boundP HP i) (Hstate.1 i).
  rewrite (positive_esum_ext Hterm) (positive_esum_scale Hnn Hr).
  have Hdef : ((chosen_lower_bound P * raw_mass rho)%:E +?
      positive_esum (fun i => block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i)))%E.
    exact: fin_num_adde_defr.
  rewrite (muleDr _ Hdef)//.
  by rewrite - EFinM mulrA.
Qed.

Lemma real_part_summable (J : countType) (f : J -> C) :
  summable f -> summable (fun j => Re (f j)).
Proof.
move => Hs;
  have [M HM0 HM] := summable_bounded (Summable.build Hs).
apply/summableW;
  exists (Re M) => F.
rewrite - (lecR _ (Re M)) (RRe_real (ger0_real HM0)).
apply: (le_trans _ (HM F));
  rewrite /psum rmorph_sum /=.
by apply: ler_sum => j _;
  exact: normc_ge_Re.
Qed.

Lemma bounded_trace_summable (I : countType) (H : chsType)
  (A : I -> 'End(H)) (rho : I -> 'End(H)) :
  bounded (embed A) -> (forall i, rho i \is psdlf) -> summable rho ->
  summable (fun i => \Tr (A i \o rho i)).
Proof.
move => [HA [M [HM0 HMb]]] Hpos Hs.
have [N HN0 HN] := summable_bounded (Summable.build Hs).
apply/summableW;
  exists ((M%:C : C) * N) => F.
apply: (le_trans (y := (M%:C : C) * psum (fun i => `|rho i|) F)).
- rewrite /psum mulr_sumr;
    apply: ler_sum => i _.
  exact: (@hermitian_psd_trace_bound H (A (val i)) (rho (val i)) M
    (HA (val i)).1 (Hpos (val i)) (HMb (val i)).1 (HMb (val i)).2).
- apply: ler_wpM2l;
    last exact: HN.
  change ((0%:C : C) <= M%:C);
    by rewrite lecR.
Qed.

Lemma bounded_expect_statement (I : countType) (H : chsType)  :
  (forall (A : I -> 'End(H)) (rho : I -> 'End(H)),
  bounded (embed A) -> state_wf rho ->
  expect (embed A) rho = (Re (sum (fun i => \Tr (A i \o rho i))))%:E)%R.
Proof.
move => A rho Hb Hstate.
have Hs := bounded_trace_summable Hb Hstate.1 Hstate.2.1.
have Hreal := real_part_summable Hs.
have Hwt := trace_weights_summable Hstate.2.1.
have [HA [M [HM0 HMb]]] := Hb.
have Hlb : lower_bound (embed A) ( - M).
  move => i;
  rewrite /block_lower_bound /compressed /embed /block_embed /domain /finite_part /= comp_lfun1l comp_lfun1r rmorphN.
  exact: (HMb i).1.
have Hcorr : summable (fun i => M * Re (\Tr (rho i))).
  exact: (@summable_funZ I R _ M _ Hwt).
have Hall : summable (fun i => Re (\Tr (A i \o rho i)) +
    M * Re (\Tr (rho i))).
  exact: (@summable_funD I R _ _ _ Hreal Hcorr).
have Hterm i : block_expect (block_shift ( - - M) (embed A i)) (rho i) =
    (Re (\Tr (A i \o rho i)) + M * Re (\Tr (rho i)))%:E.
  by rewrite opprK block_shift_expect /embed /block_embed /block_expect /domain /finite_part /= comp_lfun1l comp_lfun1r eqxx - EFinD.
have Hall0 i : 0 <= Re (\Tr (A i \o rho i)) + M * Re (\Tr (rho i)).
  have h := block_shift_expect_nonnegative (Hlb i) (Hstate.1 i).
  by rewrite Hterm lee_fin in h.
rewrite (expect_reference (admissible_bounded_statement Hb) Hstate Hlb) /expect_with.
rewrite (positive_esum_ext Hterm) (nonnegative_positive_esum Hall Hall0) - EFinD.
congr EFin.
have Hsum : sum (fun i => Re (\Tr (A i \o rho i)) +
    M * Re (\Tr (rho i))) =
    sum (fun i => Re (\Tr (A i \o rho i))) + M * raw_mass rho.
  change (sum (Summable.build Hreal + M *: Summable.build Hwt) =
    sum (fun i => Re (\Tr (A i \o rho i))) + M * raw_mass rho).
  by rewrite summable_sumD summable_sumZ (trace_weights_mass Hstate.2.1).
rewrite Hsum addrCA mulNr addNr addr0.
exact: real_sum Hs.
Qed.

Lemma legacy_expect_statement (I : countType) (H : chsType)  :
  (forall (A : I -> 'FO(H)) (rho : @state I H),
  expect (effect A) rho = (Re (effect_expect A rho))%:E)%R.
Proof.
move => A rho.
have Hstate : state_wf rho.
  split;
  first by move => i;
  rewrite psdlfE vdistr_ge0.
  split;
  first exact: vdistr_summable.
  have bound := mass_le1 rho.
  rewrite /raw_mass - /(mass rho).
  by rewrite - (lecR _ 1) RRe_real ?(ger0_real (mass_ge0 rho)).
exact: bounded_expect_statement (effect_embedding_statement A).2 Hstate.
Qed.

(* AssertionForms *)

Lemma quadratic_parallelogram (H : chsType) (A : 'End(H)) (u v : H) :
  [<u + v; A (u + v)>] + [<u - v; A (u - v)>] =
  2 * ([<u; A u>] + [<v; A v>]).
Proof.
rewrite (linearD A) (linearB A) !dotpDl !dotpDr !dotpNl !dotpNr.
by ring.
Qed.

Lemma block_form_triangle (H : chsType) (A : block H) (u v : H) :
  block_nonnegative A ->
  (block_form A (u + v)%R <= 2%:E * (block_form A u + block_form A v))%E.
Proof.
move => [wf lb];
  rewrite /block_form.
case du : (domain A u == u);
  case dv : (domain A v == v).
- have um : u \in HSType (domain A) by rewrite memhE hsE du.
  have vm : v \in HSType (domain A) by rewrite memhE hsE dv.
  have ds : domain A (u + v) = u + v.
    apply/eqP;
    by move: (memhD um vm);
    rewrite memhE hsE.
  have dm : domain A (u - v) = u - v.
    apply/eqP;
    by move: (memhB um vm);
    rewrite memhE hsE.
  have pos := @block_form_nonnegative H A (u - v) lb.
  rewrite /block_form dm eqxx lee_fin in pos.
  rewrite ds eqxx - EFinD - EFinM lee_fin.
  have para := congr1 (@Re R) (quadratic_parallelogram (finite_part A) u v).
  rewrite raddfD/= in para.
  have pe : Re (2 * ([<u; finite_part A u>] + [<v; finite_part A v>])) =
    2 * (Re ([<u; finite_part A u>]) + Re ([<v; finite_part A v>])).
    by rewrite mulr_natl mulr2n raddfD/= raddfD/= mulr_natl mulr2n.
  rewrite pe in para.
  by rewrite - para lerDl.
- by rewrite addey // muleC gt0_mulye ?leey // lte_fin.
- by rewrite addye // muleC gt0_mulye ?leey // lte_fin.
- by rewrite addye // muleC gt0_mulye ?leey // lte_fin.
Qed.

Section SummedQuadraticForm.
Context (J : countType) (H : chsType) (A : J -> block H).
Hypothesis Apos : forall j, block_nonnegative (A j).
Let q (v : H) := positive_esum (fun j => block_form (A j) v).

Lemma summed_form_ge0 v : (0 <= q v)%E.
Proof.
exact: positive_esum_ge0.
Qed.

Lemma summed_form0 : q 0 = 0%E.
Proof.
have h j : block_form (A j) 0 = 0%E.
  by rewrite /block_form linear0 eqxx linear0 dotp0.
by rewrite /q (@positive_esum_ext J _ _ h) positive_esum0.
Qed.

Lemma summed_form_homogeneous v (c : C) :
  q (c *: v) =
  (((Normc.normc c)^+2)%:E * q v)%E.
Proof.
have h j := @block_form_homogeneous H (A j) v c.
rewrite /q (@positive_esum_ext J _ _ h).
apply: positive_esum_scale;
  last exact: sqr_ge0.
by move => j;
  exact: block_form_nonnegative (proj2 (Apos j)).
Qed.

Lemma summed_form_triangle u v :
  (q (u + v)%R <= 2%:E * (q u + q v))%E.
Proof.
apply: (le_trans (@positive_esum_mono J _ _ (fun j => @block_form_triangle H (A j) u v (Apos j)))).
have hu j : (0 <= block_form (A j) u)%E by exact: block_form_nonnegative (proj2 (Apos j)).
have hv j : (0 <= block_form (A j) v)%E by exact: block_form_nonnegative (proj2 (Apos j)).
have hsum j : (0 <= block_form (A j) u + block_form (A j) v)%E.
  exact: adde_ge0 (hu j) (hv j).
have c : (0 : R) <= 2 by [].
by rewrite (@positive_esum_scale J _ 2 hsum c) (positive_esum_add hu hv).
Qed.

Lemma summed_finite_scale v (c : C) :
  q v \is a fin_num -> q (c *: v) \is a fin_num.
Proof.
move => hv;
  rewrite summed_form_homogeneous fin_numM //.
Qed.

Lemma summed_finite_add u v :
  q u \is a fin_num -> q v \is a fin_num -> q (u + v)%R \is a fin_num.
Proof.
move => hu hv.
have hright : (2%:E * (q u + q v))%E \is a fin_num.
  by apply: fin_numM;
  rewrite // fin_numD hu hv.
apply/fin_numPlt/andP;
  split.
- exact: lt_le_trans (ltNyr 0) (summed_form_ge0 _).
- have /andP[_ hi] := (fin_numPlt _ hright).
  exact: le_lt_trans (summed_form_triangle u v) hi.
Qed.

Lemma summed_finite_closed :
  Pclosed [set v : H | q v \is a fin_num].
Proof.
split;
  first by rewrite inE /= summed_form0.
move => c u v;
  rewrite !inE /= => hu hv.
exact: summed_finite_add (summed_finite_scale c hu) hv.
Qed.

Definition summed_finite_domain :=
  extract_hspace [set v : H | q v \is a fin_num].

Lemma mem_summed_finite_domain v :
  (v \in summed_finite_domain) = (q v \is a fin_num).
Proof.
rewrite /summed_finite_domain - (extract_correct summed_finite_closed).
by apply/eqb_iff;
  rewrite in_setE.
Qed.

Lemma summed_domain_le j :
  (summed_finite_domain `<=` HSType (domain (A j)))%HS.
Proof.
apply/lehP => v;
  rewrite mem_summed_finite_domain => qf.
rewrite memhE hsE.
case dv : (domain (A j) v == v) => //.
have hb := @positive_esum_ge1 J (fun j => block_form (A j) v) j.
rewrite /block_form dv in hb.
have /andP[_ hi] := fin_numPlt _ qf.
have hfalse := le_lt_trans hb hi.
by move: hfalse;
  rewrite ltxx.
Qed.

Definition summed_compressed (j : J) : 'End(H) :=
  summed_finite_domain \o finite_part (A j) \o summed_finite_domain.

Lemma summed_compressed_psd j : summed_compressed j \is psdlf.
Proof.
have ed : summed_finite_domain \o domain (A j) = (summed_finite_domain : 'End(H)).
  apply/eqP;
  by move: (summed_domain_le j);
  rewrite leh_compl hsE.
have h := @compress_bound H summed_finite_domain (domain (A j))
  (finite_part (A j)) 0 ed (proj2 (Apos j)).
by move: h;
  rewrite rmorph0 scale0r - psdlfE.
Qed.

Lemma summed_compressed_dot j v :
  [<v; summed_compressed j v>] =
  [<summed_finite_domain v; finite_part (A j) (summed_finite_domain v)>].
Proof.
by rewrite /summed_compressed !comp_lfunE - hermf_dotE.
Qed.

Lemma summed_compressed_form j v :
  (Re ([<v; summed_compressed j v>]))%:E =
  block_form (A j) (summed_finite_domain v).
Proof.
rewrite summed_compressed_dot /block_form.
have hm := (lehP _ _ (summed_domain_le j)) (summed_finite_domain v) (memh_proj _ _).
by move: hm;
  rewrite memhE hsE => -> .
Qed.

Lemma summed_compressed_partial_bound (F : {fset J}) (v : H) :
  (\sum_(j : F) Re ([<v; summed_compressed (val j) v>])) <=
  fine (q (summed_finite_domain v)).
Proof.
have hu : (\sum_(j : F) block_form (A (val j)) (summed_finite_domain v) <=
    q (summed_finite_domain v))%E.
  apply: le_ereal_sup_tmp.
  exists (\sum_(j : F) block_form (A (val j)) (summed_finite_domain v))%E;
    last exact: lexx.
  by exists F.
have hf : q (summed_finite_domain v) \is a fin_num.
  by rewrite - mem_summed_finite_domain memh_proj.
have hq : q (summed_finite_domain v) =
    (fine (q (summed_finite_domain v)))%:E by rewrite fineK.
rewrite hq in hu.
have forms : (\sum_(j : F) block_form (A (val j)) (summed_finite_domain v))%E =
    (\sum_(j : F) Re ([<v; summed_compressed (val j) v>]))%:E.
  rewrite - sumEFin;
  apply: eq_bigr => j _;
  exact: esym (summed_compressed_form _ _).
by rewrite forms lee_fin in hu.
Qed.

Lemma summed_compressed_norm j :
  `|summed_compressed j| = (Re (\Tr (summed_compressed j)))%:C.
Proof.
rewrite (@psd_trfnorm H (summed_compressed j) (summed_compressed_psd j)).
exact: esym (RRe_real (ger0_real (psdlf_trlf (summed_compressed_psd j)))).
Qed.

Lemma summed_compressed_summable : summable summed_compressed.
Proof.
apply/summableW.
exists ((\sum_i fine (q (summed_finite_domain (eb i)))))%:C => F.
rewrite /psum.
under eq_bigr do rewrite summed_compressed_norm.
rewrite - rmorph_sum lecR.
under eq_bigr do rewrite lftrace.unlock raddf_sum/=.
rewrite exchange_big;
  apply: ler_sum => i _.
exact: summed_compressed_partial_bound.
Qed.

Lemma summed_operator_psd : sum summed_compressed \is psdlf.
Proof.
rewrite psdlfE.
exact: (@raw_positive_sum J H summed_compressed
  summed_compressed_psd summed_compressed_summable).
Qed.

Lemma summed_operator_form v :
  (Re ([<v; (sum summed_compressed) v>]))%:E =
  q (summed_finite_domain v).
Proof.
have hn j : 0 <= Re ([<v; summed_compressed j v>]).
  have h := @psdlfP H (summed_compressed j) (summed_compressed_psd j) v.
  by move: h;
  rewrite lecE/= => /andP[_].
have hs : summable (fun j => [<v; summed_compressed j v>]).
  apply/summableW.
  exists (fine (q (summed_finite_domain v)))%:C => F.
  rewrite /psum.
  under eq_bigr do rewrite ger0_norm ?(psdlfP _ (summed_compressed_psd _) v)//
    - (RRe_real (hermlf_dotP _ (psdlf_herm (summed_compressed_psd _)) v)).
  rewrite - rmorph_sum lecR.
  exact: summed_compressed_partial_bound.
have hr := real_part_summable hs.
have hd : [<v;
  (sum summed_compressed) v>] =
    sum (fun j => [<v; summed_compressed j v>]).
  apply: (cvg_linearP_sum (f := fun T : 'End(H) => [<v; T v>])).
- by move => c T S;
    rewrite !lfunE/= !lfunE/= dotpPr.
- exact: (summable_cvg (f := Summable.build summed_compressed_summable)).
  rewrite hd - (real_sum hs) - (@nonnegative_positive_esum J _ hr hn).
  apply: positive_esum_ext => j;
    exact: summed_compressed_form.
Qed.

Lemma summed_block_represents :
  represents_sum A (Block summed_finite_domain (sum summed_compressed)).
Proof.
split.
- exact: psdlf_herm summed_operator_psd.
- move => v;
    rewrite /block_form /domain /finite_part /=.
  case dv : (summed_finite_domain v == v).
  + by rewrite summed_operator_form (eqP dv).
  + have nf : q v \isn't a fin_num by rewrite - mem_summed_finite_domain memhE dv.
    have ge0 := summed_form_ge0 v.
    case qv : (q v) nf ge0 => [r| |] //.
Qed.

End SummedQuadraticForm.

Lemma sum_block_representation_statement (J : countType) (H : chsType)  :
  (forall A : J -> block H, (forall j, block_nonnegative (A j)) ->
  exists B : block H, represents_sum A B)%R.
Proof.
move => A pos;
  eexists;
  exact: summed_block_represents pos.
Qed.

Lemma sum_block_correct_statement (J : countType) (H : chsType)  :
  (forall A : J -> block H, (forall j, block_nonnegative (A j)) ->
  represents_sum A (sum_block A))%R.
Proof.
move => A pos;
  exact: sum_block_correct_of_exists (sum_block_representation_statement pos).
Qed.

Lemma block_expect_form_sum (H : chsType) (A : block H) (f : 'End(H)) :
  block_expect A (f \o f^A) =
  (\sum_i block_form A (f (eb i)))%E.
Proof.
have supports : (domain A \o f == f) =
    [forall i, domain A (f (eb i)) == f (eb i)].
  apply/eqb_iff;
  split.
- move => /eqP h;
    apply/forallP => i;
    apply/eqP.
    by move: (congr1 (fun T : 'End(H) => T (eb i)) h);
    rewrite comp_lfunE.
- move => /forallP h;
    apply/eqP;
    apply: (proj1 (intro_onb eb _ _)).
    by move => i;
    rewrite comp_lfunE;
    exact/eqP/h.
  rewrite /block_expect form_support supports.
  case hs : [forall i, domain A (f (eb i)) == f (eb i)].
- have he i : domain A (f (eb i)) == f (eb i) by exact: forallP hs i.
  under eq_bigr do rewrite /block_form he.
  rewrite sumEFin;
    congr EFin;
    rewrite - raddf_sum/=.
  congr Re.
  rewrite comp_lfunA (lftraceC (finite_part A \o f) f^A) lftrace.unlock.
  by apply: eq_bigr => i _;
    rewrite !comp_lfunE adj_dotEr.
- have /existsP[i hi] : [exists i, domain A (f (eb i)) != f (eb i)].
    by rewrite - negb_forall hs.
  symmetry;
    apply/eqP.
  have hn j (_ : predT j) : block_form A (f (eb j)) != -oo%E.
    by rewrite /block_form;
    case: ifP.
  rewrite (esum_eqy hn).
  apply/existsP;
    exists i;
    by rewrite andTb /block_form (negbTE hi) eqxx.
Qed.

Lemma sum_block_trace_statement (J : countType) (H : chsType)  :
  (forall (A : J -> block H) (rho : 'End(H)),
  (forall j, block_nonnegative (A j)) -> rho \is psdlf ->
  block_expect (sum_block A) rho =
    positive_esum (fun j => block_expect (A j) rho))%R.
Proof.
move => A rho pos pr.
have p0 : 0%:VF ⊑ rho by rewrite - psdlfE.
have [f -> ] := gef0_form p0.
rewrite block_expect_form_sum.
have rep := (sum_block_correct_statement pos).2.
under eq_bigr do rewrite rep.
have hp j i : (0 <= block_form (A j) (f (eb i)))%E.
  exact: block_form_nonnegative (proj2 (pos j)).
rewrite - (@positive_esum_sum J [the finType of 'I_(dim H)] _ hp).
apply: positive_esum_ext => j;
  exact: esym (block_expect_form_sum (A j) f).
Qed.

(* ExpectationLimits *)

Lemma positive_esum_exchange (I J : countType) (f : I -> J -> \bar R) :
  (forall i j, (0 <= f i j)%E) ->
  positive_esum (fun i => positive_esum (f i)) =
  positive_esum (fun j => positive_esum (fun i => f i j)).
Proof.
move => Hnn.
rewrite (positive_esum_esum (fun i => positive_esum_ge0 (f i))).
rewrite (positive_esum_esum (fun j => positive_esum_ge0 (fun i => f i j))).
have HL i : positive_esum (f i) = esum [set : J] (f i).
  exact: positive_esum_esum (Hnn i).
have HR j : positive_esum (fun i => f i j) = esum [set : I] (fun i => f i j).
  exact: positive_esum_esum (fun i => Hnn i j).
under eq_esum do rewrite HL.
under [RHS]eq_esum do rewrite HR.
exact: exchange_esum.
Qed.

Lemma positive_esum_monotone_sup (I : countType) (f : I -> nat -> \bar R) :
  (forall i n, (0 <= f i n)%E) ->
  (forall i, nondecreasing_seq (f i)) ->
  positive_esum (fun i => ereal_sup (range (f i))) =
  ereal_sup (range (fun n => positive_esum (fun i => f i n))).
Proof.
move => Hnn Hnd.
have Hsup i : (0 <= ereal_sup (range (f i)))%E.
  apply: le_ereal_sup_tmp;
  exists (f i 0%N);
  last exact: Hnn.
  by exists 0%N.
rewrite (positive_esum_esum Hsup).
rewrite (@exchange_esum_ereal_sup R I f Hnn Hnd [set : I]).
have HE : (fun n => esum [set : I] (fun i => f i n)) =
    (fun n => positive_esum (fun i => f i n)).
  apply/funext => n;
  symmetry;
  exact: positive_esum_esum (fun i => Hnn i n).
by rewrite HE.
Qed.

Lemma linear_summable (I : choiceType) (V W : normedVectType C)
  (f : {linear V -> W}) (x : I -> V) :
  summable x -> summable (fun i => f (x i)).
Proof.
move => Hx;
  have [k [Hk Hbound]] := linear_bounded f.
have [M HM0 HM] := summable_bounded (Summable.build Hx).
apply/summableW;
  exists (k * M) => F.
apply: (le_trans (y := k * psum (fun i => `|x i|) F)).
- rewrite /psum mulr_sumr;
    by apply: ler_sum => i _;
    exact: Hbound.
- apply: ler_wpM2l;
    [exact: ltW Hk|exact: HM].
Qed.

(* AssertionFormsMonotone *)

Lemma block_le_form_general (H : chsType) (A B : block H) :
  block_le A B -> forall v, (block_form A v <= block_form B v)%E.
Proof.
move => [ed ab] v;
  rewrite /block_form.
case eb : (domain B v == v);
  last by rewrite leey.
have de : domain A \o domain B = (domain B : 'End(H)).
  by move: (congr1 (fun x : 'End(H) => x^A) ed);
  rewrite adjf_comp !hermf_adjE.
have av : domain A v = v.
  move: (congr1 (fun x : 'End(H) => x v) de).
  by rewrite comp_lfunE (eqP eb).
rewrite av eqxx lee_fin.
have xy := (lef_dot _ _).1 ab v.
rewrite /compressed !comp_lfunE - !hermf_dotE (eqP eb) in xy.
by move: xy;
  rewrite lecE => /andP[].
Qed.

Lemma block_le_hermitian_compression (H : chsType) (A B : block H) :
  block_wf A -> block_le A B -> compressed B \is hermlf.
Proof.
move => ha [dom ord].
have hc : domain B \o finite_part A \o domain B \is hermlf.
  apply/hermlfP;
  by rewrite !adjf_comp !hermf_adjE (hermlfP _ ha) comp_lfunA.
have hd : compressed B - (domain B \o finite_part A \o domain B) \is hermlf.
  apply: psdlf_herm;
  by rewrite psdlfE subv_ge0.
have h := hermlfD hd hc.
by rewrite subrK in h.
Qed.

Lemma block_le_of_real_form (H : chsType) (A B : block H) :
  block_wf A -> compressed B \is hermlf ->
  (forall v, (block_form A v <= block_form B v)%E) -> block_le A B.
Proof.
move => aw bc h.
have de : domain A \o domain B = (domain B : 'End(H)).
  apply/lfunP => v;
  rewrite comp_lfunE.
  have hv := h (domain B v).
  rewrite /block_form projf_idemE eqxx in hv.
  case av : (domain A (domain B v) == domain B v) in hv.
+ exact: eqP av.
+ by move: hv;
    rewrite leye_eq.
  have ed : domain B \o domain A = (domain B : 'End(H)).
  by move: (congr1 (fun x : 'End(H) => x^A) de);
    rewrite adjf_comp !hermf_adjE.
  split => //;
    apply/lef_dot => v.
  have av : domain A (domain B v) = domain B v by rewrite - comp_lfunE de.
  have hv := h (domain B v).
  rewrite /block_form av projf_idemE !eqxx lee_fin in hv.
  rewrite /compressed !comp_lfunE - !hermf_dotE.
  have ar := hermlf_dotP _ aw (domain B v).
  have br := hermlf_dotP _ bc v.
  rewrite /compressed !comp_lfunE - hermf_dotE in br.
  by rewrite - (RRe_real ar) - (RRe_real br) lecR.
Qed.

Section MonotoneForm.
Context (H : chsType) (A : nat -> block H).
Hypothesis Apos : forall n, block_nonnegative (A n).
Hypothesis Amon : forall n, block_le (A n) (A n.+1).
Let q (v : H) := ereal_sup (range (fun n => block_form (A n) v)).

Lemma monotone_form_le n m : (n <= m)%N -> block_le (A n) (A m).
Proof.
move => nm;
  apply: (@block_order_form_statement H (A n) (A m) (Apos n).1 (Apos m).1).2 => v.
have step k : (block_form (A k) v <= block_form (A k.+1) v)%E.
  exact: (@block_order_form_statement H _ _ (Apos k).1 (Apos k.+1).1).1 (Amon k) v.
move/ssrnat.leP : nm => nm;
  elim: m / nm => [//|m nm ih].
exact: le_trans ih (step m).
Qed.

Lemma monotone_form_ub n v : (block_form (A n) v <= q v)%E.
Proof.
apply: ereal_sup_ubound;
  by exists n.
Qed.

Lemma monotone_form_ge0 v : (0 <= q v)%E.
Proof.
exact: le_trans (@block_form_nonnegative H (A 0%N) v (Apos 0%N).2) (monotone_form_ub 0%N v).
Qed.

Lemma monotone_form0 : q 0 = 0%E.
Proof.
rewrite /q;
  have he : (fun n => block_form (A n) 0) = (fun _ : nat => 0%E).
  apply/funext => n;
  by rewrite /block_form linear0 eqxx linear0 dotp0.
have ne : [set : nat]%classic != set0%classic by apply/set0P;
  exists 0%N.
by rewrite he (@ereal_sup_cst R nat 0%E [set : nat]%classic ne).
Qed.

Lemma monotone_form_homogeneous v (c : C) :
  q (c *: v) = (((Normc.normc c)^+2)%:E * q v)%E.
Proof.
have nn n : (0 <= block_form (A n) v)%E by exact: block_form_nonnegative (Apos n).2.
have he : (fun n => block_form (A n) (c *: v)) =
    (fun n => (((Normc.normc c)^+2)%:E * block_form (A n) v)%E).
  apply/funext => n;
  exact: block_form_homogeneous.
rewrite /q he.
have c0 : (0 <= ((Normc.normc c)^+2)%:E)%E by rewrite lee_fin sqr_ge0.
symmetry;
  apply: (ge0_ereal_supZl_range (f := fun (_ : unit) n => block_form (A n) v)
  (fun _ n => nn n) tt c0).
Qed.

Lemma monotone_form_triangle u v :
  (q (u + v)%R <= 2%:E * (q u + q v))%E.
Proof.
apply: ge_ereal_sup => x [n _ <- ].
apply: (le_trans (@block_form_triangle H (A n) u v (Apos n))).
apply: lee_wpmul2l;
  first by rewrite lee_fin.
exact: leeD (monotone_form_ub n u) (monotone_form_ub n v).
Qed.

Lemma monotone_finite_scale v (c : C) :
  q v \is a fin_num -> q (c *: v) \is a fin_num.
Proof.
move => hv;
  rewrite monotone_form_homogeneous fin_numM //.
Qed.

Lemma monotone_finite_add u v :
  q u \is a fin_num -> q v \is a fin_num -> q (u + v)%R \is a fin_num.
Proof.
move => hu hv.
have hright : (2%:E * (q u + q v))%E \is a fin_num.
  by apply: fin_numM;
  rewrite // fin_numD hu hv.
apply/fin_numPlt/andP;
  split.
- exact: lt_le_trans (ltNyr 0) (monotone_form_ge0 _).
- have /andP[_ hi] := (fin_numPlt _ hright).
  exact: le_lt_trans (monotone_form_triangle u v) hi.
Qed.

Lemma monotone_finite_closed : Pclosed [set v : H | q v \is a fin_num].
Proof.
split;
  first by rewrite inE /= monotone_form0.
move => c u v;
  rewrite !inE /= => hu hv.
exact: monotone_finite_add (monotone_finite_scale c hu) hv.
Qed.

Definition monotone_finite_domain :=
  extract_hspace [set v : H | q v \is a fin_num].

Lemma mem_monotone_finite_domain v :
  (v \in monotone_finite_domain) = (q v \is a fin_num).
Proof.
rewrite /monotone_finite_domain - (extract_correct monotone_finite_closed).
by apply/eqb_iff;
  rewrite in_setE.
Qed.

Lemma monotone_domain_le n :
  (monotone_finite_domain `<=` HSType (domain (A n)))%HS.
Proof.
apply/lehP => v;
  rewrite mem_monotone_finite_domain => qf.
rewrite memhE hsE.
case dv : (domain (A n) v == v) => //.
have hb := monotone_form_ub n v.
rewrite /block_form dv in hb.
have /andP[_ hi] := fin_numPlt _ qf.
have hfalse := le_lt_trans hb hi.
by move: hfalse;
  rewrite ltxx.
Qed.

Definition monotone_compressed (n : nat) : 'End(H) :=
  monotone_finite_domain \o finite_part (A n) \o monotone_finite_domain.

Lemma monotone_compressed_psd n : monotone_compressed n \is psdlf.
Proof.
have ed : monotone_finite_domain \o domain (A n) = (monotone_finite_domain : 'End(H)).
  apply/eqP;
  by move: (monotone_domain_le n);
  rewrite leh_compl hsE.
have h := @compress_bound H monotone_finite_domain (domain (A n))
  (finite_part (A n)) 0 ed (proj2 (Apos n)).
by move: h;
  rewrite rmorph0 scale0r - psdlfE.
Qed.

Lemma monotone_compressed_dot n v :
  [<v; monotone_compressed n v>] =
  [<monotone_finite_domain v; finite_part (A n) (monotone_finite_domain v)>].
Proof.
by rewrite /monotone_compressed !comp_lfunE - hermf_dotE.
Qed.

Lemma monotone_compressed_form n v :
  (Re ([<v; monotone_compressed n v>]))%:E =
  block_form (A n) (monotone_finite_domain v).
Proof.
rewrite monotone_compressed_dot /block_form.
have hm := (lehP _ _ (monotone_domain_le n)) (monotone_finite_domain v) (memh_proj _ _).
by move: hm;
  rewrite memhE hsE => -> .
Qed.

Lemma monotone_compressed_le n m : (n <= m)%N ->
  monotone_compressed n ⊑ monotone_compressed m.
Proof.
move => nm;
  apply/lef_dot => v.
have h := (@block_order_form_statement H _ _ (Apos n).1 (Apos m).1).1
  (monotone_form_le nm) (monotone_finite_domain v).
rewrite - !monotone_compressed_form lee_fin in h.
have hn := hermlf_dotP _ (psdlf_herm (monotone_compressed_psd n)) v.
have hm := hermlf_dotP _ (psdlf_herm (monotone_compressed_psd m)) v.
by rewrite - (RRe_real hn) - (RRe_real hm) lecR.
Qed.

Definition monotone_bound :=
  (\sum_i fine (q (monotone_finite_domain (eb i)))).

Lemma monotone_compressed_trace_bound n :
  \Tr (monotone_compressed n) <= monotone_bound%:C.
Proof.
rewrite /monotone_bound rmorph_sum /= lftrace.unlock;
  apply: ler_sum => i _.
have hf : q (monotone_finite_domain (eb i)) \is a fin_num.
  by rewrite - mem_monotone_finite_domain memh_proj.
have h := monotone_form_ub n (monotone_finite_domain (eb i)).
rewrite - monotone_compressed_form - (fineK hf) lee_fin in h.
have hr := hermlf_dotP _ (psdlf_herm (monotone_compressed_psd n)) (eb i).
by rewrite - (RRe_real hr) lecR.
Qed.

Lemma monotone_compressed_bound n :
  monotone_compressed n ⊑ monotone_bound%:C *: (\1 : 'End(H)).
Proof.
apply: (le_trans (psdlf_ub (monotone_compressed_psd n))).
rewrite - subv_ge0 - scalerBl;
  apply: scalev_ge0;
  last exact: lef01.
by rewrite subr_ge0;
  exact: monotone_compressed_trace_bound.
Qed.

Lemma monotone_compressed_cvg : cvgn monotone_compressed.
Proof.
apply: (vnondecreasing_is_cvgn (b := monotone_bound%:C *: (\1 : 'End(H)))).
- by move => n m nm;
    exact: monotone_compressed_le nm.
- exact: monotone_compressed_bound.
Qed.

Definition monotone_operator := limn monotone_compressed.

Lemma monotone_operator_psd : monotone_operator \is psdlf.
Proof.
rewrite psdlfE /monotone_operator.
apply: limn_gev_near;
  first exact: monotone_compressed_cvg.
apply: nearW => n;
  by rewrite - psdlfE;
  exact: monotone_compressed_psd.
Qed.

Lemma monotone_operator_form v :
  (Re ([<v; monotone_operator v>]))%:E = q (monotone_finite_domain v).
Proof.
have hc : (fun n => [<v; monotone_compressed n v>]) @ \oo -->
    [<v;
    monotone_operator v>].
  apply: (linear_cvgP (f := fun T : 'End(H) => [<v; T v>])).
- by move => c T S;
    rewrite !lfunE/= !lfunE/= dotpPr.
- exact: cvgP monotone_compressed_cvg.
  have hr : (fun n => Re ([<v; monotone_compressed n v>])) @ \oo -->
    Re ([<v; monotone_operator v>]).
  apply: continuous_cvg => //;
    exact: re_continuous.
  have he : (fun n => (Re ([<v; monotone_compressed n v>]))%:E) @ \oo -->
    (Re ([<v; monotone_operator v>]))%:E.
  apply: cvg_EFin;
    first by apply: nearW => n.
  exact: hr.
  have hforms : (fun n => (Re ([<v; monotone_compressed n v>]))%:E) =
    (fun n => block_form (A n) (monotone_finite_domain v)).
  apply/funext => n;
    exact: monotone_compressed_form.
  have hm : nondecreasing_seq (fun n => block_form (A n) (monotone_finite_domain v)).
  move => n m nm;
    exact: (@block_order_form_statement H _ _ (Apos n).1 (Apos m).1).1
    (monotone_form_le nm) (monotone_finite_domain v).
  have hs := ereal_nondecreasing_cvgn hm.
  rewrite hforms in he.
  exact: cvg_unique he hs.
Qed.

Definition monotone_block := Block monotone_finite_domain monotone_operator.

Lemma monotone_block_nonnegative : block_nonnegative monotone_block.
Proof.
split;
  first exact: psdlf_herm monotone_operator_psd.
rewrite /block_lower_bound /compressed /monotone_block /domain /finite_part /= rmorph0 scale0r.
apply/lef_dot => v;
  rewrite !comp_lfunE.
rewrite - (@hermf_dotE H monotone_finite_domain v (monotone_operator (monotone_finite_domain v))).
rewrite !lfunE/= ?dotp0 ?dot0p.
exact: (@psdlfP H monotone_operator monotone_operator_psd (monotone_finite_domain v)).
Qed.

Lemma monotone_block_form v : block_form monotone_block v = q v.
Proof.
rewrite /block_form /domain /finite_part /monotone_block /=.
case dv : (monotone_finite_domain v == v).
- by rewrite monotone_operator_form (eqP dv).
- have nf : q v \isn't a fin_num by rewrite - mem_monotone_finite_domain memhE dv.
  have ge0 := monotone_form_ge0 v.
  by case qv : (q v) nf ge0 => [r| |] //.
Qed.

Lemma monotone_block_upper n : block_le (A n) monotone_block.
Proof.
apply: (@block_order_form_statement H _ _ (Apos n).1 monotone_block_nonnegative.1).2 => v.
by rewrite monotone_block_form;
  exact: monotone_form_ub.
Qed.

Lemma monotone_block_least B :
  (forall n, block_le (A n) B) -> block_le monotone_block B.
Proof.
move => hu.
have hc := block_le_hermitian_compression (Apos 0%N).1 (hu 0%N).
apply: (@block_le_of_real_form H monotone_block B monotone_block_nonnegative.1 hc) => v.
rewrite monotone_block_form;
  apply: ge_ereal_sup => x [n _ <- ].
exact: block_le_form_general (hu n) v.
Qed.

Lemma monotone_block_trace (rho : 'End(H)) :
  rho \is psdlf -> block_expect monotone_block rho =
  ereal_sup (range (fun n => block_expect (A n) rho)).
Proof.
move => pr;
  have p0 : 0%:VF ⊑ rho by rewrite - psdlfE.
have [f -> ] := gef0_form p0.
rewrite block_expect_form_sum.
under eq_bigr do rewrite monotone_block_form.
have nn i n : (0 <= block_form (A n) (f (eb i)))%E.
  exact: block_form_nonnegative (Apos n).2.
have hm i : nondecreasing_seq (fun n => block_form (A n) (f (eb i))).
  move => n m nm;
  exact: (@block_order_form_statement H _ _ (Apos n).1 (Apos m).1).1
    (monotone_form_le nm) (f (eb i)).
have qs i : (0 <= q (f (eb i)))%E by exact: monotone_form_ge0.
rewrite - (@positive_esum_finType
  [the finType of 'I_(dim H)] _ qs).
rewrite (@positive_esum_monotone_sup [the countType of 'I_(dim H)] _ nn hm).
congr ereal_sup;
  apply: congr1;
  apply/funext => n.
rewrite (@positive_esum_finType
  [the finType of 'I_(dim H)] _ (fun i => nn i n)).
exact: esym (block_expect_form_sum (A n) f).
Qed.

End MonotoneForm.

Lemma monotone_sup_exists_statement (I : countType) (H : chsType)  :
  (forall P : nat -> assertion I H,
  (forall n, nonnegative (P n) /\ le (P n) (P n.+1)) ->
  exists Q : assertion I H, nonnegative Q /\
    (forall n, le (P n) Q) /\
    (forall S : assertion I H, (forall n, le (P n) S) -> le Q S) /\
    forall rho : I -> 'End(H), state_wf rho ->
      expect Q rho = ereal_sup [set x | exists n, x = expect (P n) rho])%R.
Proof.
move => P hp.
have pp n i : block_nonnegative (P n i) by split;
  [exact: (hp n).1.1|exact: (hp n).1.2].
have pm n i : block_le (P n i) (P n.+1 i) by exact: (hp n).2.
pose Q i := @monotone_block H (fun n => P n i).
have pq : nonnegative Q.
  split => i;
  [exact: (@monotone_block_nonnegative H _ (pp^~ i) (pm^~ i)).1|
    exact: (@monotone_block_nonnegative H _ (pp^~ i) (pm^~ i)).2].
exists Q;
  split;
  first exact: pq.
split.
- by move => n i;
    exact: (@monotone_block_upper H _ (pp^~ i) (pm^~ i) n).
- split.
  + move => S hs i;
      exact: (@monotone_block_least H _ (pp^~ i) (pm^~ i) (S i) (fun n => hs n i)).
  + move => rho hw.
    rewrite (expect_nonnegative_sum pq hw).
    have he i : block_expect (Q i) (rho i) =
      ereal_sup (range (fun n => block_expect (P n i) (rho i))).
      exact: (@monotone_block_trace H _ (pp^~ i) (pm^~ i) (rho i) (hw.1 i)).
    under positive_esum_ext do rewrite he.
    have nn i n : (0 <= block_expect (P n i) (rho i))%E.
      exact: block_expect_nonnegative (pp n i).2 (hw.1 i).
    have nd i : nondecreasing_seq (fun n => block_expect (P n i) (rho i)).
      move => n m nm.
      exact: (@block_order_trace_statement H _ _ (pp n i).1 (pp m i).1).1
        (@monotone_form_le H _ (pp^~ i) (pm^~ i) n m nm) (rho i) (hw.1 i).
    rewrite (@positive_esum_monotone_sup I _ nn nd).
    congr ereal_sup;
      apply/seteqP;
      split.
    * move => x [n _ <- ];
        exists n;
        symmetry.
      exact: expect_nonnegative_sum (hp n).1 hw.
    * move => x [n -> ];
        exists n => //.
      exact: esym (expect_nonnegative_sum (hp n).1 hw).
Qed.

(* AssertionNonnegative *)

Lemma embed_nonnegative (I : countType) (H : chsType) (A : I -> 'End(H)) :
  nonnegative (embed A) <-> forall i, A i \is psdlf.
Proof.
split.
- move => [wa na] i;
    move: (na i).
  by rewrite /lower_bound /block_lower_bound /compressed /embed
    /block_embed /domain /finite_part /= rmorph0 scale0r
    comp_lfun1l comp_lfun1r psdlfE.
- move => pa;
    split.
  + move => i;
      exact: psdlf_herm (pa i).
  + move => i;
      rewrite /lower_bound /block_lower_bound /compressed /embed
      /block_embed /domain /finite_part /= rmorph0 scale0r
      comp_lfun1l comp_lfun1r - psdlfE.
    exact: pa.
Qed.
Lemma add_nonnegative (I : countType) (H : chsType) (P Q : assertion I H) :
  nonnegative P -> nonnegative Q -> nonnegative (add P Q).
Proof.
move => np nq;
  split.
- exact: (add_admissible_statement (admissible_nonnegative_statement np) (admissible_nonnegative_statement nq)).1.
- move => i.
  pose E := caph (HSType (domain (P i))) (HSType (domain (Q i))).
  have ep : E \o domain (P i) = (E : 'End(H)).
    apply/eqP;
    have h := lehIl (HSType (domain (P i))) (HSType (domain (Q i))).
    by move: h;
    rewrite leh_compl !hsE.
  have eq : E \o domain (Q i) = (E : 'End(H)).
    apply/eqP;
    have h := lehIr (HSType (domain (Q i))) (HSType (domain (P i))).
    by move: h;
    rewrite leh_compl !hsE.
  have hp := compress_bound ep (np.2 i).
  have hq := compress_bound eq (nq.2 i).
  have h := levD hp hq.
  move: h;
    rewrite rmorph0 !scale0r add0r.
  by rewrite /block_lower_bound /compressed /add /block_add /domain /finite_part /=
    rmorph0 scale0r comp_lfunDr comp_lfunDl.
Qed.
Lemma guard_nonnegative (I : countType) (H : chsType)
  (D : I -> 'FP(H)) (P : assertion I H) :
  nonnegative P -> nonnegative (quantum_guard D P).
Proof.
exact: add_nonnegative (projective_admissible_statement D).
Qed.
Lemma shift_nonnegative (I : countType) (H : chsType)
  (P : assertion I H) (r : R) :
  0 <= r -> nonnegative P -> nonnegative (shift r P).
Proof.
move => r0 np;
  split;
  first exact: (shift_admissible_statement r (admissible_nonnegative_statement np)).1.
move => i;
  rewrite /block_lower_bound /compressed /shift /block_shift /domain /finite_part /=.
rewrite rmorph0 scale0r comp_lfunDr comp_lfunDl - comp_lfunZr - comp_lfunZl comp_lfun1r projf_idem.
have a : 0%:VF ⊑ compressed (P i) by move: (np.2 i);
  rewrite /block_lower_bound rmorph0 scale0r.
have b : 0%:VF ⊑ r%:C *: (domain (P i) : 'End(H)).
  rewrite - psdlfE;
  apply: psdlfZ;
  last exact: is_psdlf.
  by rewrite lecR.
have h := levD a b;
  by rewrite add0r in h.
Qed.
Lemma scale_nonnegative (I : countType) (H : chsType)
  (P : assertion I H) (r : R) :
  0 <= r -> nonnegative P -> nonnegative (scale r P).
Proof.
move => r0 np;
  split;
  first exact: (scale_admissible_statement r0 (admissible_nonnegative_statement np)).1.
case: (eqVneq r 0) => [ -> |rnz].
- move => i;
    by rewrite /lower_bound /block_lower_bound /compressed /scale /block_scale
    eqxx /block_zero /block_embed /domain /finite_part /= rmorph0 scale0r comp_lfun0r comp_lfun0l.
- have h := lower_bound_scale r0 rnz np.2.
  by rewrite mulr0 in h.
Qed.
Lemma finite_part_nonnegative (I : countType) (H : chsType)
  (P : assertion I H) :
  (forall i, finite_part (P i) \is psdlf) -> nonnegative P.
Proof.
move => fp;
  split;
  first by move => i;
  exact: psdlf_herm (fp i).
move => i;
  rewrite /block_lower_bound rmorph0 scale0r.
have h := lef_formV (domain (P i)) (psdlf_ge0 (fp i)).
by move: h;
  rewrite comp_lfun0r comp_lfun0l hermf_adjE.
Qed.

(* ExpectationOrder *)

Lemma lower_bound_weaken (I : countType) (H : chsType) (P : assertion I H)
  (m n : R) : m <= n -> lower_bound P n -> lower_bound P m.
Proof.
move => Hmn Hlb i;
  apply: (le_trans _ (Hlb i)).
apply: lev_wpscale2r;
  first by rewrite - psdlfE;
  exact: is_psdlf.
by rewrite lecR.
Qed.

Lemma block_shift_order (H : chsType) (A B : block H) (r : R) :
  block_le A B -> block_le (block_shift r A) (block_shift r B).
Proof.
move => [Hdom Hle];
  split;
  first exact: Hdom.
have h := lef_add2rP ((r%:C : C) *: (domain B : 'End(H))) Hle.
move: h;
  by rewrite /compressed /block_shift /domain /finite_part /=
  !comp_lfunDr !comp_lfunDl - !comp_lfunZr - !comp_lfunZl
  !comp_lfun1r !projf_idem.
Qed.

Lemma expect_mono_statement (I : countType) (H : chsType)  :
  (forall (P Q : assertion I H) (rho : I -> 'End(H)),
  admissible P -> admissible Q -> state_wf rho -> le P Q ->
  (expect P rho <= expect Q rho)%E)%R.
Proof.
move => P Q rho HP HQ Hstate Hle.
have [m [Hlbp Hlbq]] : exists m, lower_bound P m /\ lower_bound Q m.
  case: (lerP (chosen_lower_bound P) (chosen_lower_bound Q)) => Hmn.
- exists (chosen_lower_bound P);
    split;
    first exact: chosen_lower_boundP HP.
    exact: lower_bound_weaken Hmn (chosen_lower_boundP HQ).
- exists (chosen_lower_bound Q);
    split;
    last exact: chosen_lower_boundP HQ.
    exact: lower_bound_weaken (ltW Hmn) (chosen_lower_boundP HP).
  rewrite (expect_reference HP Hstate Hlbp) (expect_reference HQ Hstate Hlbq) /expect_with.
  apply: leeD => //;
    apply: positive_esum_mono => i.
  apply: (proj1 (block_order_trace_statement
  ((shift_admissible_statement ( - m) HP).1 i) ((shift_admissible_statement ( - m) HQ).1 i))
    (block_shift_order ( - m) (Hle i))).
  exact: Hstate.1.
Qed.

Lemma lower_bound_add (I : countType) (H : chsType) (P Q : assertion I H)
  (m n : R) : lower_bound P m -> lower_bound Q n ->
  lower_bound (add P Q) (m + n).
Proof.
move => pm qn i.
pose E := caph (HSType (domain (P i))) (HSType (domain (Q i))).
have ep : E \o domain (P i) = (E : 'End(H)).
  apply/eqP;
  have h := lehIl (HSType (domain (P i))) (HSType (domain (Q i))).
  by move: h;
  rewrite leh_compl !hsE.
have eq : E \o domain (Q i) = (E : 'End(H)).
  apply/eqP;
  have h := lehIr (HSType (domain (Q i))) (HSType (domain (P i))).
  by move: h;
  rewrite leh_compl !hsE.
have hp := compress_bound ep (pm i).
have hq := compress_bound eq (qn i).
have h1 := lef_add2rP ((n%:C : C) *: (E : 'End(H))) hp.
have h2 := lef_add2rP (E \o finite_part (P i) \o E) hq.
rewrite [X in X ⊑ _]addrC [X in _ ⊑ X]addrC in h2.
have hb := le_trans h1 h2.
move: hb;
  by rewrite /block_lower_bound /compressed /add /block_add /domain /finite_part /= rmorphD scalerDl comp_lfunDr comp_lfunDl.
Qed.

Lemma block_add_shift (H : chsType) (A B : block H) (m n : R) :
  block_add (block_shift ( - m) A) (block_shift ( - n) B) =
  block_shift ( - (m + n)) (block_add A B).
Proof.
rewrite /block_add /block_shift /domain /finite_part /=.
by rewrite addrACA !rmorphN !rmorphD !scaleNr scalerDl opprD.
Qed.

Lemma expect_add_statement (I : countType) (H : chsType)  :
  (forall (P Q : assertion I H) (rho : I -> 'End(H)),
  admissible P -> admissible Q -> state_wf rho ->
  expect (add P Q) rho = (expect P rho + expect Q rho)%E)%R.
Proof.
move => P Q rho HP HQ Hstate.
pose m := chosen_lower_bound P;
  pose n := chosen_lower_bound Q.
have Hlb := lower_bound_add (chosen_lower_boundP HP) (chosen_lower_boundP HQ).
rewrite (expect_reference (add_admissible_statement HP HQ) Hstate Hlb) /expect /expect_with.
have Hterm i : block_expect (block_shift ( - (m + n)) (add P Q i)) (rho i) =
    (block_expect (block_shift ( - m) (P i)) (rho i) +
      block_expect (block_shift ( - n) (Q i)) (rho i))%E.
  rewrite /add - block_add_shift.
  exact: (@block_add_trace_statement H _ _ _
    ((shift_admissible_statement ( - m) HP).1 i) ((shift_admissible_statement ( - n) HQ).1 i) (Hstate.1 i)).
have Hnp i := block_shift_expect_nonnegative (chosen_lower_boundP HP i) (Hstate.1 i).
have Hnq i := block_shift_expect_nonnegative (chosen_lower_boundP HQ i) (Hstate.1 i).
rewrite (positive_esum_ext Hterm) (positive_esum_add Hnp Hnq).
rewrite addeACA - EFinD - mulrDl.
by [].
Qed.

(* ExpectationApproximation *)

Lemma projector_complement_trace_nonnegative (H : chsType) (D : 'FP(H))
  (rho : 'End(H)) : rho \is psdlf ->
  0 <= Re (\Tr (cplmt D \o rho)).
Proof.
move => Hr;
  have h : \Tr ((0 : 'End(H)) \o rho) <= \Tr (cplmt D \o rho).
  apply/lef_psdtr;
  [exact: obsf_ge0|exact: Hr].
move: h;
  rewrite comp_lfun0l linear0 lecE /= => /andP[];
  by [].
Qed.

Lemma projector_complement_trace_zero (H : chsType) (D : 'FP(H))
  (rho : 'End(H)) : rho \is psdlf ->
  (Re (\Tr (cplmt D \o rho)) = 0 <-> D \o rho \o D = rho).
Proof.
move => Hr;
  pose K := cplmt D.
have Hge : (0 : 'End(H)) ⊑ rho by rewrite - psdlfE.
have HK : K^A = K by rewrite /K /cplmt adjfB adjf1 hermf_adjE.
have Hpos : K \o rho \o K \is psdlf.
  have h := @gef0_formfV H H rho K Hge.
  by move: h;
  rewrite HK - psdlfE.
have Htr : \Tr (K \o rho \o K) = \Tr (K \o rho).
  by rewrite (lftraceC (K \o rho) K) comp_lfunA /K projf_idem.
split => [Hz|Hs].
- have Hzero : K \o rho \o K = 0.
    apply/eqP/trlf0_eq0;
    split;
    first by rewrite - psdlfE.
    rewrite - (RRe_real (ger0_real (psdlf_trlf Hpos))) Htr Hz;
    exact: rmorph0.
  have [g Hg] := gef0_form (Hge).
  have Hgg : (K \o g) \o (K \o g)^A = 0.
    by rewrite adjf_comp HK !comp_lfunA - (comp_lfunA K g g^A) - Hg Hzero.
  have Hkg : K \o g = 0 by apply/eqP;
    rewrite - formV_eq0 Hgg eqxx.
  apply: (projector_support D (psdlf_herm Hr)).2.
  have Hkr : K \o rho = 0 by rewrite Hg comp_lfunA Hkg comp_lfun0l.
  move: Hkr;
    rewrite /K /cplmt comp_lfunDl comp_lfunNl comp_lfun1l.
  by move => /eqP;
    rewrite subr_eq0 eq_sym => /eqP.
- have Hleft := (projector_support D (psdlf_herm Hr)).1 Hs.
  by rewrite /cplmt comp_lfunDl comp_lfunNl comp_lfun1l Hleft subrr linear0 /=.
Qed.

Definition block_cutoff (H : chsType) (n : nat) (A : block H) : 'End(H) :=
  if \Op|compressed A| <= n%:R
  then compressed A + n%:R *: cplmt (domain A) else 0.

Lemma nonnegative_compressed (H : chsType) (A : block H) :
  block_lower_bound A 0 -> compressed A \is psdlf.
Proof.
by rewrite /block_lower_bound rmorph0 scale0r - psdlfE.
Qed.

Lemma block_cutoff_positive (H : chsType) (n : nat) (A : block H) :
  block_lower_bound A 0 -> block_cutoff n A \is psdlf.
Proof.
move => Ha;
  rewrite /block_cutoff;
  case: ifP => _;
  last exact: is_psdlf.
apply: psdlfD;
  first exact: nonnegative_compressed Ha.
apply: psdlfZ;
  [exact: ler0n|exact: is_psdlf].
Qed.

Lemma block_cutoff_bounded (I : countType) (H : chsType) (P : assertion I H) (n : nat) :
  nonnegative P -> bounded (embed (fun i => block_cutoff n (P i))).
Proof.
move => HP;
  split.
- move => i;
    split;
    last by [].
  exact: psdlf_herm (block_cutoff_positive n (HP.2 i)).
- exists (n%:R + n%:R);
    split;
    first by apply: addr_ge0;
    exact: ler0n.
  move => i;
    split.
  + have Hpos := block_cutoff_positive n (HP.2 i).
    rewrite psdlfE in Hpos;
      apply: (le_trans _ Hpos).
    rewrite /embed /block_embed /finite_part /=.
    rewrite lefE sub0r - scaleNr opprK.
    apply: psdlfZ;
      last exact: is_psdlf.
    by rewrite lecR;
      apply: addr_ge0;
      exact: ler0n.
  + rewrite /embed /block_embed /finite_part /= /block_cutoff.
    case: ifP => Hact.
    * have Hupper := hermlf_ub 0 (psdlf_herm (nonnegative_compressed (HP.2 i))).
      have Hnorm : \Op|compressed (P i)| *: (\1 : 'End(H)) <= n%:R *: (\1 : 'End(H)).
        rewrite lefE - scalerBl.
        apply: psdlfZ;
        [by rewrite subr_ge0|exact: is_psdlf].
      have HK := lev_wpscale2l (ler0n C n) (obsf_le1 (cplmt (domain (P i)))).
      have HB := le_trans Hupper Hnorm.
      have HD := levD HB HK.
      have Hnat : ((n%:R + n%:R)%:C : C) = n%:R + n%:R.
        by rewrite rmorphD !rmorph_nat.
      rewrite Hnat scalerDl;
        exact: HD.
    * rewrite - psdlfE;
        apply: psdlfZ;
        last exact: is_psdlf.
      by rewrite lecR;
        apply: addr_ge0;
        exact: ler0n.
Qed.

Lemma block_cutoff_monotone (H : chsType) (A : block H) :
  block_lower_bound A 0 -> forall n k, (n <= k)%N -> block_cutoff n A ⊑ block_cutoff k A.
Proof.
move => Ha n k Hnk;
  rewrite /block_cutoff.
case: ifP => Hn;
  case: ifP => Hk.
- rewrite levD2l lefE - scalerBl;
    apply: psdlfZ;
    last exact: is_psdlf.
  by rewrite subr_ge0 ler_nat.
- have h : \Op|compressed A| <= k%:R.
    have HnkC : (n%:R : C) <= k%:R by rewrite ler_nat.
    exact: le_trans Hn HnkC.
  have contra : true = false := eq_trans (esym h) Hk.
  discriminate contra.
- rewrite - psdlfE;
    apply: psdlfD;
    first exact: nonnegative_compressed Ha.
  apply: psdlfZ;
    [exact: ler0n|exact: is_psdlf].
- exact: lexx.
Qed.

Lemma block_cutoff_below (H : chsType) (A : block H) (n : nat) :
  block_lower_bound A 0 -> block_le (block_embed (block_cutoff n A)) A.
Proof.
move => Ha;
  split;
  first by rewrite /domain /block_embed /= comp_lfun1r.
rewrite /finite_part /block_embed /= /block_cutoff.
case: ifP => _.
- rewrite comp_lfunDr comp_lfunDl - comp_lfunZr - comp_lfunZl
    projf_cplmtMr comp_lfun0l scaler0 addr0 /compressed !comp_lfunA !projf_idem.
  rewrite - !comp_lfunA projf_idem;
    exact: lexx.
- rewrite comp_lfun0r comp_lfun0l - psdlfE;
    exact: nonnegative_compressed Ha.
Qed.

Lemma block_cutoff_eventually (H : chsType) (A : block H) :
  exists N, forall n, (N <= n)%N -> \Op|compressed A| <= n%:R.
Proof.
pose x := Re (\Op|compressed A|).
have Hx : 0 <= x.
  by have h := opfnorm_ge0 (compressed A);
  move: h;
  rewrite lecE /x /= => /andP[].
pose N := Num.bound x.
have HN : x < (N%:R : R) := archi_boundP Hx.
exists N => n Hn.
have Hnr : x <= (n%:R : R).
  have HnR : (N%:R : R) <= n%:R by rewrite ler_nat.
  exact: le_trans (ltW HN) HnR.
rewrite - (RRe_real (opfnorm_real (compressed A))).
have Hnat : (n%:R : C) = (n%:R : R)%:C by rewrite rmorph_nat.
rewrite Hnat lecR;
  exact: Hnr.
Qed.

Lemma block_cutoff_trace_active (H : chsType) (A : block H) (rho : 'End(H)) (n : nat) :
  \Op|compressed A| <= n%:R ->
  Re (\Tr (block_cutoff n A \o rho)) =
  Re (\Tr (compressed A \o rho)) +
  n%:R * Re (\Tr (cplmt (domain A) \o rho)).
Proof.
move => Ha;
  rewrite /block_cutoff Ha comp_lfunDl - comp_lfunZl linearD/= linearZ/= raddfD/=.
have Hnat : (n%:R : C) = (n%:R : R)%:C by rewrite rmorph_nat.
rewrite Hnat.
by case: (\Tr (cplmt (domain A) \o rho)) => a b /=;
  rewrite mul0r subr0.
Qed.

Lemma real_natural_upper (x : R) : exists n, x < (n%:R : R).
Proof.
exists (Num.bound `|x|).
apply: (le_lt_trans (y := `|x|));
  first by rewrite ler_norm.
exact: archi_boundP (normr_ge0 x).
Qed.

Lemma eventually_affine_sup_infinite (f : nat -> R) (b c : R) (N : nat) :
  0 < c -> (forall n, (N <= n)%N -> f n = b + n%:R * c) ->
  ereal_sup (range (fun n => (f n)%:E)) = +oo%E.
Proof.
move => Hc Hf.
have HE : range (fun n => (f n)%:E) = EFin @` range f.
  by apply/seteqP;
  split => x /=;
  [move => [n _ <- ]; exists (f n); first by exists n|move => [y [n _ <- ] <- ]; exists n].
rewrite HE;
  apply: hasNub_ereal_sup.
- move => [M HM].
  have [k Hk] := real_natural_upper ((M - b)/c).
  pose n := maxn N k.
  have HNn : (N <= n)%N := leq_maxl N k.
  have Hkn : (k <= n)%N := leq_maxr N k.
  have HknR : (k%:R : R) <= n%:R by rewrite ler_nat.
  have Hlarge : (M - b)/c < (n%:R : R) := lt_le_trans Hk HknR.
  have Hgt : M < f n.
    rewrite (Hf n HNn) - ltrBlDl;
    by rewrite - ltr_pdivrMr.
  have Hle : f n <= M by apply: HM;
    exists n.
  by move: Hgt;
    rewrite ltNge Hle.
- by exists (f 0%N), 0%N.
Qed.

Lemma finite_translate_sup (f : nat -> \bar R) (c : R) :
  ereal_sup (range (fun n => (c%:E + f n)%E)) =
  (c%:E + ereal_sup (range f))%E.
Proof.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- apply: ge_ereal_sup => x [n _ <- ];
    apply: leeD => //.
  apply: ereal_sup_ubound;
    by exists n.
- rewrite - leeBrDl//;
    apply: ge_ereal_sup => x [n _ <- ].
  rewrite leeBrDl//;
    apply: ereal_sup_ubound;
    by exists n.
Qed.

Lemma block_embed_expect (H : chsType) (A rho : 'End(H)) :
  block_expect (block_embed A) rho = (Re (\Tr (A \o rho)))%:E.
Proof.
by rewrite /block_expect /block_embed /domain /finite_part /= comp_lfun1l comp_lfun1r eqxx.
Qed.

Lemma block_cutoff_trace_monotone (H : chsType) (A : block H) (rho : 'End(H)) :
  block_lower_bound A 0 -> rho \is psdlf ->
  nondecreasing_seq (fun n => (Re (\Tr (block_cutoff n A \o rho)))%:E).
Proof.
move => Ha Hr n k Hnk;
  rewrite lee_fin.
have h : \Tr (block_cutoff n A \o rho) <= \Tr (block_cutoff k A \o rho).
  apply/lef_psdtr;
  [exact: (@block_cutoff_monotone H A Ha n k Hnk)|exact: Hr].
by move: h;
  rewrite lecE /= => /andP[].
Qed.

Lemma block_cutoff_trace_sup (H : chsType) (A : block H) (rho : 'End(H)) :
  block_nonnegative A -> rho \is psdlf ->
  block_expect A rho =
  ereal_sup (range (fun n => (Re (\Tr (block_cutoff n A \o rho)))%:E)).
Proof.
move => [Hwf Ha] Hr.
have Hupper n : ((Re (\Tr (block_cutoff n A \o rho)))%:E <= block_expect A rho)%E.
  have hwf := psdlf_herm (block_cutoff_positive n Ha).
  have h := ((@block_order_trace_statement H (block_embed (block_cutoff n A)) A hwf Hwf).1
    (@block_cutoff_below H A n Ha)) rho Hr.
  by move: h;
  rewrite block_embed_expect.
have [N HN] := block_cutoff_eventually A.
case Hsupp : (domain A \o rho \o domain A == rho).
- have Hs : domain A \o rho \o domain A = rho := eqP Hsupp.
  have Hc := (projector_complement_trace_zero (domain A) Hr).2 Hs.
  apply/eqP;
    rewrite eq_le;
    apply/andP;
    split.
  + apply: le_ereal_sup_tmp;
      exists (Re (\Tr (block_cutoff N A \o rho)))%:E.
    * by exists N.
    * rewrite (block_cutoff_trace_active rho (HN N (leqnn N))) Hc mulr0 addr0
        (@trace_compression H (domain A) (finite_part A) rho Hs) /block_expect Hsupp.
      exact: lexx.
  + apply: ge_ereal_sup => x [n _ <- ];
      exact: Hupper.
- have Hc0 := projector_complement_trace_nonnegative (domain A) Hr.
  have Hcnz : Re (\Tr (cplmt (domain A) \o rho)) != 0.
    apply/eqP => Hz.
    have Hs := (projector_complement_trace_zero (domain A) Hr).1 Hz.
    have Htrue : (domain A \o rho \o domain A == rho) = true by rewrite Hs eqxx.
    have contra : true = false := eq_trans (esym Htrue) Hsupp;
    discriminate contra.
  have Hc : 0 < Re (\Tr (cplmt (domain A) \o rho)).
    by rewrite lt_neqAle eq_sym Hcnz Hc0.
  have Haff n (Hn : (N <= n)%N) :
      Re (\Tr (block_cutoff n A \o rho)) =
      Re (\Tr (compressed A \o rho)) +
      n%:R * Re (\Tr (cplmt (domain A) \o rho)).
    exact: block_cutoff_trace_active (HN n Hn).
  have Hinf := @eventually_affine_sup_infinite
    (fun n => Re (\Tr (block_cutoff n A \o rho)))
    (Re (\Tr (compressed A \o rho)))
    (Re (\Tr (cplmt (domain A) \o rho))) N Hc Haff.
  by rewrite Hinf /block_expect Hsupp.

Qed.

Definition cutoff_assertion (I : countType) (H : chsType)
  (n : nat) (P : assertion I H) : assertion I H :=
  embed (fun i => block_cutoff n (P i)).

Lemma cutoff_nonnegative (I : countType) (H : chsType) (P : assertion I H) (n : nat) :
  nonnegative P -> nonnegative (cutoff_assertion n P).
Proof.
move => HP;
  split => i.
- exact: psdlf_herm (block_cutoff_positive n (HP.2 i)).
- rewrite /cutoff_assertion /embed /block_embed /block_lower_bound /compressed /domain /finite_part /=
    rmorph0 scale0r comp_lfun1l comp_lfun1r - psdlfE.
  exact: (@block_cutoff_positive H n (P i) (HP.2 i)).
Qed.

Lemma cutoff_monotone (I : countType) (H : chsType) (P : assertion I H) :
  nonnegative P -> forall n k, (n <= k)%N -> le (cutoff_assertion n P) (cutoff_assertion k P).
Proof.
move => HP n k Hnk i;
  split;
  first by rewrite /cutoff_assertion /embed /block_embed /domain /= comp_lfun1l.
rewrite /cutoff_assertion /embed /block_embed /domain /finite_part /compressed /= !comp_lfun1l !comp_lfun1r.
exact (@block_cutoff_monotone H (P i) (HP.2 i) n k Hnk).
Qed.

Lemma cutoff_below (I : countType) (H : chsType) (P : assertion I H) (n : nat) :
  nonnegative P -> le (cutoff_assertion n P) P.
Proof.
move => HP i;
  exact: (@block_cutoff_below H (P i) n (HP.2 i)).
Qed.

Lemma cutoff_expect_sup (I : countType) (H : chsType) (P : assertion I H)
  (rho : I -> 'End(H)) : nonnegative P -> state_wf rho ->
  expect P rho = ereal_sup (range (fun n => expect (cutoff_assertion n P) rho)).
Proof.
move => HP Hr;
  rewrite (expect_nonnegative_sum HP Hr).
have Hterm i : block_expect (P i) (rho i) =
    ereal_sup (range (fun n => (Re (\Tr (block_cutoff n (P i) \o rho i)))%:E)).
  exact: block_cutoff_trace_sup (conj (HP.1 i) (HP.2 i)) (Hr.1 i).
rewrite (positive_esum_ext Hterm).
have Hnn i n : (0 <= (Re (\Tr (block_cutoff n (P i) \o rho i)))%:E)%E.
  rewrite - block_embed_expect.
  exact: block_expect_nonnegative ((cutoff_nonnegative n HP).2 i) (Hr.1 i).
have Hnd i : nondecreasing_seq (fun n => (Re (\Tr (block_cutoff n (P i) \o rho i)))%:E).
  exact: block_cutoff_trace_monotone (HP.2 i) (Hr.1 i).
rewrite (positive_esum_monotone_sup Hnn Hnd).
have HE : (fun n => positive_esum (fun i => (Re (\Tr (block_cutoff n (P i) \o rho i)))%:E)) =
    (fun n => expect (cutoff_assertion n P) rho).
  apply/funext => n;
  rewrite (expect_nonnegative_sum (cutoff_nonnegative n HP) Hr).
  apply: positive_esum_ext => i;
  symmetry;
  exact: block_embed_expect.
by rewrite HE.
Qed.

Lemma scalar_identity_mono (H : chsType) (x y : R) :
  x <= y -> (x%:C : C) *: (\1 : 'End(H)) ⊑ (y%:C : C) *: (\1 : 'End(H)).
Proof.
move => Hxy;
  rewrite lefE - scalerBl;
  apply: psdlfZ;
  last exact: is_psdlf.
by rewrite - rmorphB lecR subr_ge0.
Qed.

Lemma bounded_shift (I : countType) (H : chsType) (P : assertion I H) (r : R) :
  bounded P -> bounded (shift r P).
Proof.
move => [Hwf [M [HM Hb]]];
  split.
- move => i;
    split;
    last exact: (Hwf i).2.
  exact: ((shift_admissible_statement r (admissible_bounded_statement (conj Hwf (ex_intro _ M (conj HM Hb))))).1 i).
- exists (M + `|r|);
    split;
    first by apply: addr_ge0 => //;
    exact: normr_ge0.
  move => i.
  have Hrlo : - `|r| <= r.
    rewrite lerNl - (normrN r);
    exact: ler_norm.
  have Hrhi : r <= `|r| := ler_norm r.
  have Hlow := levD (Hb i).1 (@scalar_identity_mono H _ _ Hrlo).
  have Hhigh := levD (Hb i).2 (@scalar_identity_mono H _ _ Hrhi).
  split.
  + move: Hlow;
      rewrite /shift /block_shift /finite_part /= - scalerDl !rmorphN - opprD - rmorphD.
    exact.
  + move: Hhigh;
      rewrite /shift /block_shift /finite_part /= - scalerDl - rmorphD.
    exact.
Qed.

Lemma bounded_approximation_exists_statement (I : countType) (H : chsType)  :
  (forall P : assertion I H, admissible P ->
  exists A : nat -> assertion I H, bounded_approximation P A)%R.
Proof.
move => P HP.
pose m := chosen_lower_bound P.
pose Q := shift ( - m) P.
have HQ : nonnegative Q.
  split;
  first exact: (shift_admissible_statement ( - m) HP).1.
  move => i;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP HP i).
have HQa := admissible_nonnegative_statement HQ.
have Hcancel : shift m Q = P.
  apply/funext => i;
  by rewrite /Q /shift block_shift_add addrN block_shift0.
exists (fun n => shift m (cutoff_assertion n Q));
  split.
- move => n;
    split.
  + exact: bounded_shift (block_cutoff_bounded n HQ).
  + split.
    * move => i;
        exact: block_shift_order m (cutoff_monotone HQ (leqnSn n) i).
    * rewrite - Hcancel => i;
        exact: block_shift_order m (cutoff_below n HQ i).
- split.
  + exists m => n.
    have h := lower_bound_shift m (cutoff_nonnegative n HQ).2.
    by move: h;
      rewrite add0r.
  + move => rho Hr.
    rewrite - Hcancel (expect_shift_statement m HQa Hr) (cutoff_expect_sup HQ Hr) addeC.
    rewrite - finite_translate_sup.
    have HE : (fun n => ((m * raw_mass rho)%:E + expect (cutoff_assertion n Q) rho)%E) =
        (fun n => expect (shift m (cutoff_assertion n Q)) rho).
      apply/funext => n;
      rewrite (expect_shift_statement m (admissible_nonnegative_statement (cutoff_nonnegative n HQ)) Hr).
      exact: addeC.
    rewrite HE.
    congr ereal_sup;
      apply/seteqP;
      split => x.
    * by move => [n _ <- ];
        exists n.
    * by move => [n -> ];
        exists n.
Qed.

(* ExpectationProofs *)

(* ExpectationSeparation *)

Lemma positive_esum_one (I : countType) (i : I) (x : \bar R) :
  (0 <= x)%E -> positive_esum (fun j => if j == i then x else 0%E) = x.
Proof.
move => Hx.
have Hf j : (0 <= (if j == i then x else 0))%E by case: ifP.
rewrite (positive_esum_esum Hf).
transitivity (esum [set : I] (fun j => if i == j then x else 0%E)).
- apply: eq_esum => j _;
    by rewrite eq_sym.
- exact: esum_if_eq_op_set1.
Qed.

Lemma vdistr_wf (I : countType) (H : chsType) (rho : @state I H) :
  state_wf rho.
Proof.
split;
  first by move => i;
  rewrite psdlfE vdistr_ge0.
split;
  first exact: vdistr_summable.
have bound := mass_le1 rho.
rewrite /raw_mass - /(mass rho).
by rewrite - (lecR _ 1) RRe_real ?(ger0_real (mass_ge0 rho)).
Qed.

Lemma extended_expect_point (I : countType) (H : chsType) (P : assertion I H)
  (i : I) (d : 'FD(H)) :
  admissible P -> expect P (point i d) = block_expect (P i) d.
Proof.
move => HP.
have Hstate := vdistr_wf (point i d).
rewrite (expect_reference HP Hstate (chosen_lower_boundP HP)) /expect_with.
have Hterm j : block_expect (block_shift ( - chosen_lower_bound P) (P j))
    (point i d j) =
    if j == i then block_expect (block_shift ( - chosen_lower_bound P) (P i)) d else 0%E.
  rewrite pointE;
  case: eqP => [ -> //|Hji].
  exact: block_zero_trace_statement.
have Hnn := block_shift_expect_nonnegative (chosen_lower_boundP HP i) (is_psdlf d).
rewrite (positive_esum_ext Hterm) (positive_esum_one i Hnn) block_shift_expect.
have Hmass : raw_mass (point i d) = Re (\Tr d).
  by rewrite /raw_mass - /(mass (point i d)) point_mass.
rewrite Hmass addeCA - EFinD - mulrDl addrN mul0r adde0.
by [].
Qed.

Lemma expect_separates_statement (I : countType) (H : chsType)  :
  (forall P Q : assertion I H, admissible P -> admissible Q ->
  (le P Q <-> forall rho : I -> 'End(H),
    state_wf rho -> raw_mass rho = 1 -> (expect P rho <= expect Q rho)%E))%R.
Proof.
move => P Q HP HQ;
  split => [Hle rho Hr _|Htest];
  first exact: expect_mono_statement HP HQ Hr Hle.
move => i;
  apply: (@block_order_normalized H (P i) (Q i) (HP.1 i) (HQ.1 i)) => v.
pose d := ([> v; v <] : 'FD(H)).
have Hmass : raw_mass (point i d) = 1.
  by rewrite /raw_mass - /(mass (point i d)) point_mass /d outp_trlf ns_dot.
have h := Htest (point i d) (vdistr_wf _) Hmass.
move: h;
  rewrite (extended_expect_point _ _ HP) (extended_expect_point _ _ HQ).
by rewrite /d !block_expect_outp.
Qed.

(* ExpectationSums *)

Lemma positive_sum_expect_statement (I : countType) (H : chsType) (J : countType)  :
  (forall (P : J -> assertion I H) (rho : I -> 'End(H)),
  (forall j, nonnegative (P j)) -> state_wf rho ->
  expect (positive_sum P) rho = positive_esum (fun j => expect (P j) rho))%R.
Proof.
move => P rho HP Hr.
rewrite (expect_nonnegative_sum (positive_sum_admissible_statement HP) Hr).
transitivity (positive_esum (fun i => positive_esum (fun j => block_expect (P j i) (rho i)))).
- apply: positive_esum_ext => i;
    exact: sum_block_trace_statement (fun j => conj ((HP j).1 i) ((HP j).2 i)) (Hr.1 i).
- have Hnn i j : (0 <= block_expect (P j i) (rho i))%E.
    exact: block_expect_nonnegative ((HP j).2 i) (Hr.1 i).
  rewrite (@positive_esum_exchange I J _ Hnn).
  apply: positive_esum_ext => j;
    symmetry;
    exact: expect_nonnegative_sum (HP j) Hr.
Qed.

(* ExpectationTopology *)

Lemma expectation_finite_sublevel (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) (a : R) :
  (expect P rho <= a%:E)%E <->
  (forall i, domain (P i) \o rho i \o domain (P i) = rho i) /\
  forall F : {fset I}, chosen_lower_bound P * raw_mass rho +
  \sum_(i : F) Re (\Tr
  (finite_part (block_shift ( - chosen_lower_bound P) (P (val i))) \o rho (val i))) <= a.
Proof.
set m := chosen_lower_bound P;
  rewrite /expect /expect_with - /m.
set f := fun i => block_expect (block_shift ( - m) (P i)) (rho i).
split => [Hle|[Hsupp Hle]].
- have Hsupp i : domain (P i) \o rho i \o domain (P i) = rho i.
    apply/eqP;
    apply/negPn/negP => Hnz.
    have Hinf : positive_esum f = +oo%E.
      apply: (positive_esum_pinf (j := i)).
      by rewrite /f /block_expect /block_shift /domain /finite_part /= (negbTE Hnz).
    by move: Hle;
    rewrite Hinf addey.
  split => // F.
  have Hpart : (\sum_(i : F) f (val i) <= positive_esum f)%E.
    apply: ereal_sup_ubound;
    by exists F.
  have Hterm i : f i = (Re (\Tr
      (finite_part (block_shift ( - m) (P i)) \o rho i)))%:E.
    by rewrite /f /block_expect /block_shift /domain /finite_part /= Hsupp eqxx.
  have h := le_trans (leeD (lexx (m * raw_mass rho)%:E) Hpart) Hle.
  move: h;
    under eq_bigr do rewrite Hterm.
  by rewrite sumEFin - EFinD lee_fin.
- have Hterm i : f i = (Re (\Tr
      (finite_part (block_shift ( - m) (P i)) \o rho i)))%:E.
    by rewrite /f /block_expect /block_shift /domain /finite_part /= Hsupp eqxx.
  rewrite - leeBrDl//.
  apply: ge_ereal_sup => x [F -> ].
  under eq_bigr do rewrite Hterm.
  rewrite sumEFin - EFinB lee_fin.
  by rewrite lerBrDl;
    exact: Hle.
Qed.

Lemma summable_coordinate_continuous (I : countType) (H : chsType) (i : I) :
  continuous (fun rho : {summable I -> 'End(H)} => rho i).
Proof.
move => rho;
  apply: (@summableE_cvg I R C _ _ (nbhs rho) _ idfun rho).
exact: cvg_refl.
Qed.

Lemma raw_mass_sum (I : countType) (H : chsType)
  (rho : {summable I -> 'End(H)}) :
  raw_mass rho = Re (\Tr (sum rho)).
Proof.
by rewrite /raw_mass summable_linear_sum.
Qed.

Lemma raw_mass_continuous (I : countType) (H : chsType) :
  continuous (fun rho : {summable I -> 'End(H)} => raw_mass rho).
Proof.
have Hfun : (fun rho : {summable I -> 'End(H)} => raw_mass rho) =
    (fun rho => Re (\Tr (sum rho))).
  by apply/funext => rho;
  exact: raw_mass_sum.
rewrite Hfun.
apply/continuous_comp_simp;
  last exact: re_continuous.
apply/continuous_comp_simp;
  last exact: trlf_continuous.
exact: summable_sum_continuous.
Qed.

Lemma block_trace_continuous (I : countType) (H : chsType) (i : I) (A : 'End(H)) :
  continuous (fun rho : {summable I -> 'End(H)} => Re (\Tr (A \o rho i))).
Proof.
apply/continuous_comp_simp;
  last exact: re_continuous.
apply/continuous_comp_simp;
  last exact: trlf_continuous.
apply/continuous_comp_simp;
  last exact: linear_continuous.
exact: summable_coordinate_continuous.
Qed.

Lemma block_support_closed (I : countType) (H : chsType) (i : I) (D : 'FP(H)) :
  closed [set rho : {summable I -> 'End(H)} | D \o rho i \o D = rho i].
Proof.
have Hf : continuous (fun rho : {summable I -> 'End(H)} => D \o rho i \o D - rho i).
  move => rho;
  apply: cvgB;
  first exact: nbhs_filter.
  2 : exact: summable_coordinate_continuous.
  have Hmap : continuous (fun A : 'End(H) => D \o A \o D).
    apply: linear_continuousP => a x y.
    by rewrite comp_lfunDr comp_lfunDl - comp_lfunZr - comp_lfunZl.
  have Hleft := continuous_comp_simp (@summable_coordinate_continuous I H i) Hmap.
  exact: Hleft.
have Hclosed : closed [set A : 'End(H) | A = 0].
  apply: closed1;
  exact: norm_hausdorff.
rewrite (_ : [set rho : {summable I -> 'End(H)} | D \o rho i \o D = rho i] =
  (fun rho : {summable I -> 'End(H)} => D \o rho i \o D - rho i) @^-1` [set A : 'End(H) | A = 0]).
  apply/seteqP;
  split => rho /= Hr.
- by rewrite Hr subrr.
- apply/eqP;
    by rewrite - subr_eq0 Hr eqxx.
  exact: (@preimage_closed _ _
    (fun rho : {summable I -> 'End(H)} => D \o rho i \o D - rho i)
    [set A : 'End(H) | A = 0] (fun rho _ => Hf rho) Hclosed).
Qed.

Lemma expectation_partial_continuous (I : countType) (H : chsType)
  (P : assertion I H) (F : {fset I}) :
  continuous (fun rho : {summable I -> 'End(H)} =>
  chosen_lower_bound P * raw_mass rho +
  \sum_(i : F) Re (\Tr
  (finite_part (block_shift ( - chosen_lower_bound P) (P (val i))) \o rho (val i)))).
Proof.
move => rho;
  apply: cvgD;
  first exact: nbhs_filter.
- apply: cvgM;
    first exact: nbhs_filter.
  + apply: cvg_cst;
      exact: nbhs_filter.
  + exact: raw_mass_continuous.
- apply: cvg_sum_apply;
    first exact: nbhs_filter.
  move => i _;
    exact: block_trace_continuous.
Qed.

Lemma expectation_sublevel_finite_closed (I : countType) (H : chsType)
  (P : assertion I H) (a : R) :
  closed [set rho : {summable I -> 'End(H)} | (expect P rho <= a%:E)%E].
Proof.
have HE : [set rho : {summable I -> 'End(H)} | (expect P rho <= a%:E)%E] =
    (\bigcap_(i in [set : I]) [set rho : {summable I -> 'End(H)} | domain (P i) \o rho i \o domain (P i) = rho i]) `&`
    (\bigcap_(F in [set : {fset I}]) [set rho : {summable I -> 'End(H)} |
      chosen_lower_bound P * raw_mass rho +
      \sum_(i : F) Re (\Tr
        (finite_part (block_shift ( - chosen_lower_bound P) (P (val i))) \o rho (val i))) <= a]).
  apply/seteqP;
  split => rho /=.
- move/expectation_finite_sublevel => [Hsupp Hpart];
    split => i _;
    [exact: Hsupp|exact: Hpart].
- move => [Hsupp Hpart];
    apply/expectation_finite_sublevel.
    by split => i;
    [exact: Hsupp|exact: Hpart].
  rewrite HE;
    apply: closedI.
- apply: closed_bigI => i _;
    exact: block_support_closed.
- apply: closed_bigI => F _.
  exact: (@preimage_closed _ _ _ [set x : R | x <= a]
    (fun rho _ => @expectation_partial_continuous I H P F rho) (@closed_le R a)).
Qed.

Lemma expectation_sublevel_closed (I : countType) (H : chsType)
  (P : assertion I H) (a : \bar R) :
  closed [set rho : {summable I -> 'End(H)} | (expect P rho <= a)%E].
Proof.
case: a => [a| |].
- exact: expectation_sublevel_finite_closed.
- have HE : [set rho : {summable I -> 'End(H)} | (expect P rho <= +oo)%E] = setT.
    by apply/seteqP;
    split => rho /=;
    rewrite leey.
  by rewrite HE;
    exact: closedT.
- have HE : [set rho : {summable I -> 'End(H)} | (expect P rho <= -oo)%E] = set0.
    apply/seteqP;
    split => rho //=.
    rewrite leeNy_eq /expect /expect_with adde_eq_ninfty /=.
    have Hge := positive_esum_ge0 (fun i =>
      block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i)).
    move => /eqP Hneg;
    by move: Hge;
    rewrite Hneg.
  by rewrite HE;
    exact: closed0.
Qed.

Lemma positive_expectation_sublevel_closed (I : countType) (H : chsType)
  (P : assertion I H) (a : \bar R) :
  closed [set rho : {summable I -> 'End(H)} |
  (forall i, rho i \is psdlf) /\ (expect P rho <= a)%E].
Proof.
have HE : [set rho : {summable I -> 'End(H)} |
    (forall i, rho i \is psdlf) /\ (expect P rho <= a)%E] =
  (\bigcap_(i in [set : I]) [set rho : {summable I -> 'End(H)} | rho i \is psdlf]) `&`
    [set rho : {summable I -> 'End(H)} | (expect P rho <= a)%E].
  apply/seteqP;
  split => rho /=;
  first by move => [Hpos Hle];
  split => // i _;
  exact: Hpos.
  by move => [Hpos Hle];
  split => // i;
  exact: Hpos.
rewrite HE;
  apply: closedI;
  last exact: expectation_sublevel_closed.
apply: closed_bigI => i _.
exact: (@preimage_closed _ _ (fun rho : {summable I -> 'End(H)} => rho i)
  [set A : 'End(H) | A \is psdlf]
  (fun rho _ => @summable_coordinate_continuous I H i rho) (@closed_psdlf H)).
Qed.

(* ExtendedBackwardPairing *)

Lemma trace_pair_summable (I : countType) (H : chsType)
  (B : 'End(H)) (f : I -> 'End(H)) :
  summable f -> summable (fun i => \Tr (B \o f i)).
Proof.
move => sf;
  have [M M0 Mb] := summable_bounded (Summable.build sf).
apply/summableW;
  exists (\Op|B| * M) => F.
apply: (le_trans (y := \Op|B| * psum (fun i => `|f i|) F)).
- rewrite /psum mulr_sumr;
    apply: ler_sum => i _;
    exact: opfnormM_ge.
- apply: ler_wpM2l;
    [exact: opfnorm_ge0|exact: Mb].
Qed.

Lemma trace_pair_sum (I : countType) (H : chsType)
  (B : 'End(H)) (f : I -> 'End(H)) :
  summable f -> \Tr (B \o sum f) = sum (fun i => \Tr (B \o f i)).
Proof.
move => sf;
  apply: (cvg_linearP_sum (f := fun T : 'End(H) => \Tr (B \o T))).
- by move => a T S;
    rewrite comp_lfunDr - comp_lfunZr linearD/= linearZ.
- exact: (summable_cvg (f := Summable.build sf)).
Qed.

Lemma positive_trace_pair_sum (I : countType) (H : chsType)
  (B : 'End(H)) (f : I -> 'End(H)) :
  B \is psdlf -> (forall i, f i \is psdlf) -> summable f ->
  (Re (\Tr (B \o sum f)))%:E =
  positive_esum (fun i => (Re (\Tr (B \o f i)))%:E).
Proof.
move => pb pf sf;
  have st := trace_pair_summable B sf.
rewrite (trace_pair_sum B sf) - (real_sum st).
symmetry;
  apply: nonnegative_positive_esum;
  first exact: real_part_summable st.
move => i;
  have h : \Tr ((0 : 'End(H)) \o f i) <= \Tr (B \o f i).
  apply/lef_psdtr;
  [by rewrite - psdlfE|exact: pf].
by move: h;
  rewrite comp_lfun0l linear0/= lecE/= => /andP[_].
Qed.

Lemma block_expect_positive_sum (I : countType) (H : chsType)
  (A : block H) (f : I -> 'End(H)) :
  block_nonnegative A -> (forall i, f i \is psdlf) -> summable f ->
  block_expect A (sum f) = positive_esum (fun i => block_expect A (f i)).
Proof.
move => pa pf sf.
have ps : sum f \is psdlf.
  rewrite psdlfE;
  exact: (@raw_positive_sum I H f pf sf).
rewrite (block_cutoff_trace_sup pa ps).
have he n : (Re (\Tr (block_cutoff n A \o sum f)))%:E =
  positive_esum (fun i => (Re (\Tr (block_cutoff n A \o f i)))%:E).
  exact: positive_trace_pair_sum (block_cutoff_positive n pa.2) pf sf.
under eq_fun do rewrite he.
have hi i : block_expect A (f i) =
  ereal_sup (range (fun n => (Re (\Tr (block_cutoff n A \o f i)))%:E)).
  exact: block_cutoff_trace_sup pa (pf i).
under [RHS]positive_esum_ext do rewrite hi.
symmetry;
  apply: positive_esum_monotone_sup.
- move => i n;
    have h : \Tr ((0 : 'End(H)) \o f i) <= \Tr (block_cutoff n A \o f i).
    apply/lef_psdtr.
  + rewrite - psdlfE;
      exact: (@block_cutoff_positive H n A pa.2).
  + exact: pf.
    by move: h;
      rewrite comp_lfun0l linear0/= lecE/= => /andP[_] h;
      rewrite lee_fin.
- move => i;
    exact: block_cutoff_trace_monotone pa.2 (pf i).
Qed.

Lemma block_expect_positive_finsum (I : finType) (H : chsType)
  (A : block H) (f : I -> 'End(H)) :
  block_nonnegative A -> (forall i, f i \is psdlf) ->
  block_expect A (\sum_i f i) = (\sum_i block_expect A (f i))%E.
Proof.
move => pa pf;
  rewrite - fin_dom_sum (@block_expect_positive_sum I H A f pa pf (fin_dom_summable f)).
apply: positive_esum_finType => i.
exact: block_expect_nonnegative pa.2 (pf i).
Qed.

Lemma block_expect_opsum (I : finType) (H K : chsType)
  (A : block K) (f : I -> 'Hom(H, K)) (rho : 'End(H)) :
  block_nonnegative A -> rho \is psdlf ->
  block_expect A (\sum_i (f i \o rho \o (f i)^A)) =
  positive_esum (fun i => block_expect (block_pullback (f i) A) rho).
Proof.
move => pa pr;
  rewrite - fin_dom_sum.
have pf i : f i \o rho \o (f i)^A \is psdlf.
  rewrite psdlfE;
  exact: gef0_formfV (psdlf_ge0 pr).
rewrite (@block_expect_positive_sum I K A _ pa pf (fin_dom_summable _)).
apply: positive_esum_ext => i;
  exact: esym (@pullback_trace_statement H K (f i) A rho pa.1 pr).
Qed.

Lemma block_expect_kraus (H K : chsType) (A : block K)
  (E : 'CP(H, K)) (rho : 'End(H)) :
  block_nonnegative A -> rho \is psdlf ->
  block_expect A (E rho) =
  positive_esum (fun i => block_expect (block_pullback (krausop E i) A) rho).
Proof.
move => pa pr;
  rewrite krausE;
  exact: block_expect_opsum pa pr.
Qed.

(* RawExpectation *)

Lemma expect_reference_raw (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) (m : R) :
  admissible P -> (forall i, rho i \is psdlf) -> summable rho ->
  lower_bound P m -> expect P rho = expect_with m P rho.
Proof.
move => hp pr sr lb;
  rewrite /expect.
case: (lerP (chosen_lower_bound P) m) => hm.
- apply: expect_with_ordered => // i;
    exact: block_shift_expect_nonnegative (lb i) (pr i).
- symmetry;
    apply: expect_with_ordered => //;
    first exact: ltW hm.
  move => i;
    exact: block_shift_expect_nonnegative (chosen_lower_boundP hp i) (pr i).
Qed.

Lemma expect_nonnegative_raw (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) :
  nonnegative P -> (forall i, rho i \is psdlf) -> summable rho ->
  expect P rho = positive_esum (fun i => block_expect (P i) (rho i)).
Proof.
move => hp pr sr;
  rewrite - (expect_with_zero P rho).
exact: expect_reference_raw (admissible_nonnegative_statement hp) pr sr hp.2.
Qed.

Lemma expect_shift_raw (I : countType) (H : chsType)
  (P : assertion I H) (rho : I -> 'End(H)) (r : R) :
  admissible P -> (forall i, rho i \is psdlf) -> summable rho ->
  expect (shift r P) rho = (expect P rho + (r * raw_mass rho)%:E)%E.
Proof.
move => HP pr sr.
have Href := expect_reference_raw (shift_admissible_statement r HP) pr sr
  (lower_bound_shift r (chosen_lower_boundP HP)).
rewrite Href /expect /expect_with.
have Hterm i : block_expect
    (block_shift ( - (chosen_lower_bound P + r)) (shift r P i)) (rho i) =
    block_expect (block_shift ( - chosen_lower_bound P) (P i)) (rho i).
  by rewrite /shift block_shift_add opprD - addrA addNr addr0.
rewrite (positive_esum_ext Hterm) addeAC - EFinD - mulrDl.
by [].
Qed.

Lemma positive_esum_pair (I J : countType) (f : I -> J -> \bar R) :
  (forall i j, (0 <= f i j)%E) ->
  positive_esum (fun ij : I * J => f ij.1 ij.2) =
  positive_esum (fun i => positive_esum (f i)).
Proof.
move => nn.
rewrite (positive_esum_esum (fun ij : I * J => nn ij.1 ij.2)).
rewrite (positive_esum_esum (fun i => positive_esum_ge0 (f i))).
under [RHS]eq_esum do rewrite (positive_esum_esum (nn _)).
rewrite (@esum_esum R I J [set : I] (fun _ => [set : J]) f (fun i j _ _ => nn i j)).
have hset : [set : I] `*`` (fun _ : I => [set : J]) = [set : I * J].
  apply/seteqP;
  split;
  by move => [i j] /=;
  tauto.
by rewrite hset.
Qed.

(* KernelWeakestPreconditions *)

Lemma normalize_observable {H : chsType} (A : 'End(H)) (M : R) :
  0 < M -> ( - (M%:C : C)) *: (\1 : 'End(H)) ⊑ A ->
  A ⊑ (M%:C : C) *: (\1 : 'End(H)) ->
  ((((2 * M)%:C)^-1)%R *: (A + M%:C *: \1)) \is obslf.
Proof.
move => Mpos lower upper.
have cpos : (0 : C) < (2 * M)%:C by rewrite ltcR mulr_gt0.
have scale0 : (0 : C) < (((2 * M)%:C)^-1)%R by rewrite invr_gt0.
have lo : 0%:VF ⊑ A + M%:C *: (\1 : 'End(H)).
  by move: lower;
  rewrite - subv_ge0 scaleNr opprK.
have hi : A + M%:C *: (\1 : 'End(H)) ⊑ (2 * M)%:C *: \1.
  have hh := lef_add2rP (M%:C *: (\1 : 'End(H))) upper.
  move: hh;
  by rewrite - scalerDl - rmorphD - mulr2n - mulr_natl mulrC.
rewrite obslfE;
  apply/andP;
  split.
- apply: scalev_ge0;
    [exact: ltW scale0 | exact: lo].
- have h := lef_pscale2lP scale0 hi.
  have cnz : (2 * M)%:C != (0 : C) := lt0r_neq0 cpos.
  by move: h;
    rewrite scalerA (mulVf cnz) scale1r.
Qed.

Lemma scalar_id_mono {H : chsType} (a b : R) :
  a <= b -> a%:C *: (\1 : 'End(H)) ⊑ b%:C *: \1.
Proof.
move => ab;
  rewrite - subv_ge0 - scalerBl - rmorphB.
apply: scalev_ge0;
  last exact: lef01.
by rewrite lecR subr_ge0.
Qed.

(* Classical updates *)

Lemma expect_sublevel_closed_statement (I : countType) (H : chsType)  :
  (forall (P : assertion I H) (a : \bar R), admissible P ->
  closed [set rho : {summable I -> 'End(H)} |
    state_wf rho /\ (expect P rho <= a)%E])%R.
Proof.
move => P a ap.
pose l1 := {summable I -> 'End(H)}.
have e : [set rho : l1 | state_wf rho /\ (expect P rho <= a)%E] =
  [set rho : l1 | (forall i, rho i \is psdlf) /\ (expect P rho <= a)%E] `&`
  [set rho : l1 | raw_mass rho <= 1].
  rewrite predeqE => rho; split.
  - by move => [[pos [_ bound]] cost]; split => //.
  - move => [[pos cost] bound]; split => //.
    by split => //; split => //; exact: summablefP.
rewrite e; apply: closedI; first exact: positive_expectation_sublevel_closed.
change (closed ((fun rho : l1 => raw_mass rho) @^-1` [set x : R | x <= 1])).
apply: preimage_closed.
- by move => x _; exact: (@raw_mass_continuous I H x).
- exact: closed_le.
Qed.

Lemma shifted_block_wf (H : chsType) (A : block H) m :
  block_wf A -> block_wf (block_shift m A).
Proof.
move => hw; apply/hermlfP.
rewrite /block_shift /finite_part /= adjfD adjfZ adjf1 /= conj_Creal.
  by apply/complex_realP; exists m.
have ha := hermlfP _ hw.
by rewrite /finite_part in ha; rewrite ha.
Qed.

Lemma scaled_block_nonnegative (H : chsType) (A : block H) (r : R) :
  0 <= r -> block_nonnegative A -> block_nonnegative (block_scale r A).
Proof.
move=> r0 b.
have n : @nonnegative unit H (fun _ => A) :=
  conj (fun _ => b.1) (fun _ => b.2).
pose U : countType := Countable.clone unit _.
have scaled := @scale_nonnegative U H (fun _ => A) r r0 n.
exact (conj (scaled.1 tt) (scaled.2 tt)).
Qed.

Section Mean.
Context {J : countType} {H : chsType}.
Variables (w : J -> C) (A : J -> block H).

Let r j := Re (w j).
Let staged m j := block_scale (r j) (block_shift (- m)%R (A j)).

Lemma weighted_block_summands m :
  normalized_weights w -> (forall j, block_wf (A j)) ->
  (forall j, block_lower_bound (A j) m) ->
  forall j, block_nonnegative (staged m j).
Proof.
move => [pos _] wf lb j.
apply: scaled_block_nonnegative.
  by move: (pos j); rewrite lecE /= => /andP[].
exact: (conj (shifted_block_wf (-m) (wf j)) (block_shift_nonnegative_bound (lb j))).
Qed.

Lemma weighted_block_mean_lower_bound_statement  :
  (forall m,
  normalized_weights w -> (forall j, block_wf (A j)) ->
  (forall j, block_lower_bound (A j) m) ->
  block_wf (weighted_block_mean m w A) /\
  block_lower_bound (weighted_block_mean m w A) m)%R.
Proof.
move => m nw aw ab.
have nn := sum_block_nonnegative (staged m).
split; first exact: shifted_block_wf m nn.1.
move: (lef_add2rP ((m%:C : C) *: (domain (sum_block (staged m)) : 'End(H))) nn.2).
rewrite /weighted_block_mean /block_lower_bound /compressed rmorph0 scale0r add0r.
by rewrite /block_shift /domain /finite_part /= comp_lfunDr comp_lfunDl
  - !comp_lfunZr - !comp_lfunZl comp_lfun1r projf_idem.
Qed.

Lemma weighted_block_mean_trace_statement  :
  (forall m (rho : 'End(H)),
  normalized_weights w -> (forall j, block_wf (A j)) ->
  (forall j, block_lower_bound (A j) m) -> rho \is psdlf ->
  block_expect (weighted_block_mean m w A) rho =
    ((m * Re (\Tr rho))%:E + positive_esum (fun j =>
      ((Re (w j))%:E * block_expect (block_shift (-m) (A j)) rho)%E))%E)%R.
Proof.
move => m rho nw aw ab ps.
have nn := weighted_block_summands nw aw ab.
rewrite /weighted_block_mean block_shift_expect (sum_block_trace_statement nn ps) addeC.
congr (_ + _)%E.
apply: positive_esum_ext => j.
have r0 : 0 <= r j by move: (nw.1 j); rewrite lecE /= => /andP[].
exact: (@block_scale_trace_statement H (r j) (block_shift (- m)%R (A j)) rho r0 (shifted_block_wf (-m) (aw j)) ps).
Qed.

Local Lemma weighted_shift_term m n (rho : 'End(H)) j :
  0 <= r j ->
  ((r j)%:E * block_expect (block_shift (- m)%R (A j)) rho =
   (r j)%:E * block_expect (block_shift (- n)%R (A j)) rho +
   (((n - m) * Re (\Tr rho)) * r j)%R%:E)%E.
Proof.
move => r0; rewrite (block_shift_difference (A j) rho m n).
have hd : (block_expect (block_shift (- n)%R (A j)) rho +? ((n - m) * Re (\Tr rho))%R%:E)%E.
  by rewrite adde_defC; exact: fin_num_adde_defr.
by rewrite (muleDr _ hd) // -EFinM mulrC.
Qed.

Local Lemma weighted_block_mean_trace_mono_bound m n :
  normalized_weights w -> (forall j, block_wf (A j)) -> m <= n ->
  (forall j, block_lower_bound (A j) m) -> (forall j, block_lower_bound (A j) n) ->
  forall rho, rho \is psdlf ->
  block_expect (weighted_block_mean m w A) rho = block_expect (weighted_block_mean n w A) rho.
Proof.
move => nw wf mn bm bn rho ps.
have r0 j : 0 <= r j by move: (nw.1 j); rewrite lecE /= => /andP[].
have sR : summable r := real_part_summable nw.2.1.
have one : sum r = 1 by rewrite (real_sum nw.2.1) nw.2.2.
have p j : (0 <= (r j)%:E * block_expect (block_shift (- n)%R (A j)) rho)%E.
  apply: mule_ge0; first by rewrite lee_fin.
  exact: block_shift_expect_nonnegative (bn j) ps.
have b : 0 <= (n - m) * Re (\Tr rho).
  apply: mulr_ge0; first by rewrite subr_ge0.
  exact: trace_weight_nonnegative ps.
rewrite (weighted_block_mean_trace_statement nw wf bm ps) (weighted_block_mean_trace_statement nw wf bn ps).
rewrite (positive_esum_ext (fun j => weighted_shift_term m n rho (r0 j))).
rewrite (positive_esum_weighted p r0 sR b) one mulr1.
by rewrite addeCA -EFinD -mulrDl addrCA subrr addr0 addeC.
Qed.

Lemma weighted_block_mean_bound_independence_statement  :
  (forall m n,
  normalized_weights w -> (forall j, block_wf (A j)) ->
  (forall j, block_lower_bound (A j) m) ->
  (forall j, block_lower_bound (A j) n) ->
  block_equiv (weighted_block_mean m w A) (weighted_block_mean n w A))%R.
Proof.
move => m n nw wf bm bn.
have wm := (weighted_block_mean_lower_bound_statement nw wf bm).1.
have wn := (weighted_block_mean_lower_bound_statement nw wf bn).1.
have et rho (ps : rho \is psdlf) :
  block_expect (weighted_block_mean m w A) rho = block_expect (weighted_block_mean n w A) rho.
  case: (lerP m n) => [mn | nm].
  - exact: weighted_block_mean_trace_mono_bound nw wf mn bm bn rho ps.
  - symmetry; exact: weighted_block_mean_trace_mono_bound nw wf (ltW nm) bn bm rho ps.
split.
- apply: (proj2 (block_order_trace_statement wm wn)) => rho ps; by rewrite (et rho ps).
- apply: (proj2 (block_order_trace_statement wn wm)) => rho ps; by rewrite (et rho ps).
Qed.

Lemma weighted_block_mean_nonnegative_statement  :
  (forall m,
  normalized_weights w -> (forall j, block_nonnegative (A j)) ->
  (forall j, block_lower_bound (A j) m) ->
  block_equiv (weighted_block_mean m w A)
    (sum_block (fun j => block_scale (Re (w j)) (A j))))%R.
Proof.
move => m nw nn bm.
have eqv := weighted_block_mean_bound_independence_statement nw (fun j => (nn j).1) bm (fun j => (nn j).2).
have e0 : weighted_block_mean 0 w A = sum_block (fun j => block_scale (r j) (A j)).
  rewrite /weighted_block_mean block_shift0 oppr0.
  congr (sum_block _).
  by apply/funext => j; rewrite block_shift0.
by move: eqv; rewrite e0.
Qed.

End Mean.

Lemma weighted_block_mean_dirac_statement (J : countType) (H : chsType) (A : J -> block H)  :
  (forall m (i : J),
  (forall j, block_wf (A j)) -> (forall j, block_lower_bound (A j) m) ->
  block_equiv (weighted_block_mean m (fun j => if j == i then 1 else 0) A) (A i))%R.
Proof.
move => m i aw lb.
pose w : J -> C := fun j => if j == i then 1 else 0.
have nw : normalized_weights w.
  split; first by move => j; rewrite /w; case: ifP => _; rewrite ?ler01.
  change (summable (sunit_def i (1 : C)) /\ sum (sunit_def i (1 : C)) = 1).
  split; first exact: sunit_summable_subproof.
  exact: sunit_sum.
have bw := (weighted_block_mean_lower_bound_statement nw aw lb).1.
have trace_eq rho (pr : rho \is psdlf) :
    block_expect (weighted_block_mean m w A) rho = block_expect (A i) rho.
  rewrite (weighted_block_mean_trace_statement nw aw lb pr).
  have e j : ((Re (w j))%:E * block_expect (block_shift (- m)%R (A j)) rho)%E =
    if j == i then block_expect (block_shift (- m)%R (A i)) rho else 0%E.
    rewrite /w; by case: eqP => [ -> | _] /=; rewrite ?mul1e ?mul0e.
  have h0 := block_shift_expect_nonnegative (lb i) pr.
  rewrite (positive_esum_ext e) (positive_esum_one i h0).
  by rewrite (block_shift_expect (- m)%R) addeCA -EFinD -mulrDl addrN mul0r adde0.
change (block_equiv (weighted_block_mean m w A) (A i)).
split.
- apply: (proj2 (block_order_trace_statement bw (aw i))) => rho pr; by rewrite (trace_eq rho pr).
- apply: (proj2 (block_order_trace_statement (aw i) bw)) => rho pr; by rewrite (trace_eq rho pr).
Qed.

(* Operator domains under cancellation *)

Lemma weighted_block_mean_cancellation_statement (H : chsType)  :
  (forall (B : 'End(H)) m, B \is hermlf ->
  block_lower_bound (block_embed B) m -> block_lower_bound (block_embed (- B)) m ->
  block_equiv (weighted_block_mean m (fun _ : bool => ((2 : C)^-1)%R)
    (fun b : bool => block_embed (if b then B else - B)))
    block_zero)%R.
Proof.
move => B m hB bp bn.
pose w : bool -> C := fun _ => ((2 : C)^-1)%R.
pose A : bool -> block H := fun b => block_embed (if b then B else - B).
have hw : ((2 : C)^-1)%R = (((2 : R)^-1)%R%:C : C).
  have two : (2 : C) != 0 by rewrite pnatr_eq0.
  apply: (mulfI two).
  have et : ((2 : R)%:C : C) = (2 : C) by rewrite rmorph_nat.
  by rewrite (mulfV two) -{1}et -rmorphM mulfV ?pnatr_eq0 ?rmorph1.
have aw b : block_wf (A b) by case: b; rewrite /A /block_wf /finite_part /= ?hermlfN.
have ab b : block_lower_bound (A b) m by case: b.
have half : ((2 : R)^-1)%R + ((2 : R)^-1)%R = 1.
  have two : (2 : R) != 0 by rewrite pnatr_eq0.
  have hh := mulr_natr ((2 : R)^-1)%R 2.
  by rewrite mulr2n (mulVf two) in hh; symmetry.
have nw : normalized_weights w.
  split; first by move => j; rewrite /w invr_ge0 ler0n.
  split.
  - apply: fin_suppf_summable.
    exact: (sub_finite_set (B := [set : bool]) (fun _ _ => I) finite_finset).
  - have hz i : i \notin ([fset true] `|` [fset false])%fset -> w i = 0.
      by case: i; rewrite !inE.
    have dj : [disjoint [fset true] & [fset false]]%fset.
      by apply/fdisjointP => b; case: b; rewrite !inE.
    by rewrite (fin_supp_sum hz) (psumU _ dj) !psum1 /w !hw -rmorphD half rmorph1.
have wf := (weighted_block_mean_lower_bound_statement nw aw ab).1.
have zw : block_wf (block_zero : block H) by exact: is_hermlf.
have trace_eq rho (pr : rho \is psdlf) :
    block_expect (weighted_block_mean m w A) rho = block_expect block_zero rho.
  have hp b : (((0 : R)%:E) <= (Re (w b))%:E *
      block_expect (block_shift (- m)%R (A b)) rho)%E.
    apply: mule_ge0.
      rewrite lee_fin /w hw /=.
      by rewrite invr_ge0 ler0n.
    exact: block_shift_expect_nonnegative (ab b) pr.
  rewrite (weighted_block_mean_trace_statement nw aw ab pr) (positive_esum_finType hp) big_bool.
  rewrite /w hw /= /A /= !(block_shift_expect (- m)%R) !block_embed_expect.
  rewrite comp_lfunNl linearN /= raddfN.
  congr EFin.
  set x := Re (\Tr rho).
  set y := Re (\Tr (B \o rho)).
  have calc : m * x + (((2 : R)^-1)%R * (y + - m * x) +
      ((2 : R)^-1)%R * (- y + - m * x)) =
    (1 - (((2 : R)^-1)%R + ((2 : R)^-1)%R)) * (m * x) by ring.
  change (m * x + (((2 : R)^-1)%R * (y + - m*x) +
    ((2 : R)^-1)%R * (- y + - m*x)) = Re (\Tr ((0 : 'End(H)) \o rho))).
  by rewrite calc half subrr mul0r comp_lfun0l linear0.
change (block_equiv (weighted_block_mean m w A) block_zero).
split.
- apply: (proj2 (block_order_trace_statement wf zw)) => rho pr; by rewrite (trace_eq rho pr).
- apply: (proj2 (block_order_trace_statement zw wf)) => rho pr; by rewrite (trace_eq rho pr).
Qed.

Local Close Scope hspace_scope.
