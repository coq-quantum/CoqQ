(**md**************************************************************************)
(* # Admissible partial-cost relational proof system                          *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*                 derives == relational derivability for admissible costs.   *)
(*         DPartialDuality == rule using all feasible partial dual tests.     *)
(*            DConsequence == consequence for admissible assertions.          *)
(*      kernel_test_bounds == cost bounds on feasible kernel dual tests.      *)
(*        partial_backward == signed backward transformer using termination  *)
(*                            effects to restore the chosen lower bound.      *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* core_soundness_statement                                                   *)
(*                        == derivability implies valid_partial.              *)
(* core_completeness_statement                                                *)
(*                        == every valid_partial judgment is derivable in     *)
(*                           the infinitary duality core.                     *)
(* partial_split_duality_statement                                            *)
(*                        == feasible split-postcondition tests suffice for   *)
(*                           admissible partial-cost validity.                *)
(*                                                                            *)
(* Derived rules cover sequencing, sampling, instruments, loops, frames and   *)
(* structural reasoning, with transfers from the specialized calculi.         *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences esum derive.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 purification lfpred superop quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate.
From quantum.example.relational Require Import language assertion semantics coupling.
From quantum.example.relational Require Import relational_judgment LICS26 LICS25 POPL20_expectation
  POPL20_projection.

Import cqstate language semantics coupling LICS26 LICS25 POPL20_expectation
  POPL20_projection DefaultQMem.Exports Order.TTheory Order.LTheory GRing.Theory Num.Def Num.Theory
  Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology numFieldNormedType.Exports
  complex assertion relational_judgment hermitian tensor2.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

Local Notation store := (Countable.clone cmem _).
Local Notation eval := esem.

Local Open Scope complex_scope.
Local Open Scope hspace_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation S := ((Countable.clone cmem _)).
Local Notation H := Hq.
Local Notation J := Hjoint.
Local Notation IJ := ([the countType of (S * S)%type]).

(* The infinitary duality rule checks assertion order for every feasible
   dual test. Each test provides a lower bound on the optimal output cost. *)
Inductive derives : assertion -> command -> command -> assertion -> Prop :=
| DPartialDuality P Q c1 c2 :
    admissible P -> admissible Q ->
    (forall A B lambda, partial_dual_feasible Q A B lambda ->
      le (partial_dual_pre c1 c2 A B lambda) P) ->
    derives P c1 c2 Q
| DConsequence P P' Q Q' c1 c2 :
    admissible P' -> admissible Q' -> le P P' -> le Q' Q ->
    derives P c1 c2 Q -> derives P' c1 c2 Q'.

Section KernelTests.
Context {I J : countType} {H K : chsType}.
Local Notation js := (@joint_family I J H K).
Variables (G : js -> Prop) (P Q : assertion.assertion (I * J)%type (tensor_space H K)).
Variables (E : semType I I H H) (F : semType J J K K).

(* Every feasible partial-transport dual objective on the two kernel outputs
   is bounded by the input cost, under the given input predicate. *)
Definition kernel_test_bounds : Prop :=
  admissible P /\ admissible Q /\ forall g : js, normalized g -> G g ->
  forall A B l, partial_transport_feasible Q A B l ->
    (partial_transport_dual_value
       (run_kernel (fun s t => E s t) (@marginal_left I J H K g))
       (run_kernel (fun s t => F s t) (@marginal_right I J H K g))
       A B l <= assertion.expect P g)%E.

End KernelTests.

(* At finite-cost inputs only, exact output mass cancels the qOTL shift.
   Without this restriction use the defect-priced core tests. *)
Definition finite_pre_mass_preserved P c1 c2 : Prop :=
  forall g, normalized g -> (expect P g < +oo)%E ->
    mass (run c1 (left g)) = 1 /\ mass (run c2 (right g)) = 1.

(* Correct signed product backward transformer without AST.  The lower
   bound is restored against the termination effect, not a constant I.
   The constant-shift version uses the bound-sign or preservation test below. *)
Definition partial_backward (c1 c2 : command) (Q : assertion) : assertion :=
  let m := chosen_lower_bound Q in
  add (positive_backward c1 c2 (shift (-m) Q))
      (embed (fun st => m%:C *:
         joint_wp c1 c2 (fun _ => (\1 : 'End(Hjoint))) st)).

(* Uniform bounds are sufficient for these raw adjoints to be summable.
   A pointwise summability hypothesis also accepts finite-valued unbounded
   observables whenever each input-store sum exists. *)
Definition joint_wp_integrable c1 c2 (B : joint_observable) : Prop :=
  forall st : store * store, summable (fun uv : store * store =>
    tensor_map (dualso (denote c1 st.1 uv.1)) (dualso (denote c2 st.2 uv.2)) (B uv)).

(* Compare one execution with a unary input cost on every normalized state. *)
Definition unary_cost_bound (A : unary_observable) c (B : unary_observable) :=
  admissible (unary_embed A) /\ admissible (unary_embed B) /\
  forall d, normalized d ->
    (unary_expect (unary_embed B) (run c d) <= unary_expect (unary_embed A) d)%E.

(* Use a maximal-mass product coupling. Only the average cost of the
   larger marginal needs a sign, and only when the two output masses differ. *)
Definition split_mass_condition c1 c2 (B1 B2 : unary_observable) : Prop :=
  forall g, normalized g ->
    let d := run c1 (left g) in let e := run c2 (right g) in
    (mass e < mass d -> (0 <= unary_expect (unary_embed B1) d)%E) /\
    (mass d < mass e -> (0 <= unary_expect (unary_embed B2) e)%E).

Definition unary_wp_integrable c (B : unary_observable) : Prop :=
  forall s, summable (fun t => (denote c s t)^*o (B t)).

(* Current guard-true mass after n completed bodies. Immediate loss by a
   body can make this tail vanish even for a loop which fails AST. *)
Fixpoint active_at (b : bexpr) (body : command) (n : nat) (d : unary_state) : unary_state :=
  if n is k.+1 then classical_guard b (run body (active_at b body k d))
  else classical_guard b d.
Definition vanishing_active_tail (b : bexpr) (body : command) : Prop :=
  forall d : unary_state, normalized d -> forall e : R, 0 < e ->
    exists n, mass (active_at b body n d) < e.

(* A cost-valid first witness can be selected inside the next side condition
   after normalization. Zero is handled separately by the budget law. *)
Definition passes_intermediate_side (G D : side_condition) (P : assertion) (c1 c2 : command) (Q : assertion) : Prop :=
  forall g, normalized g -> G g -> exists h,
    partial_witness c1 c2 g h /\ (expect Q h <= expect P g)%E /\
    (mass h <> 0 -> D (scale_state ((mass h)^-1) h)).

(* Pulling back the identity through one outcome kernel gives the bounded
   observable for the probability of that outcome. *)
Definition outcome_effect {O : finType} (M : O -> semantics.kernel) (o : O)
    : unary_observable := fun s => sum (fun t => ((M o) s t)^*o (\1 : 'End(Hq))).

(* None represents the inactive side of a one-sided loop. *)
Definition measured_loop_realizes (m : option (bool -> semantics.kernel))
    (b l : command) : Prop :=
  match m with
  | Some M => complete_instrument M /\ loop_realizes l M b
  | None => b = Skip /\ l = Skip
  end.

(* An inactive side may split its unchanged marginal between the two branches. *)
Definition guard_partition (m : option (bool -> semantics.kernel))
    (d x y : unary_state) : Prop :=
  match m with
  | Some M => x = apply_kernel (M false) d /\ y = apply_kernel (M true) d
  | None => forall s, x s + y s = d s
  end.

(* Arbitrarily late finite cuts have arbitrarily small remaining live mass. *)
Definition live_decay (K : semantics.kernel) (b : command) (d : unary_state) : Prop :=
  forall (eps : R) (k0 : nat), 0 < eps -> exists n,
    (k0 <= n)%N /\ mass (live_state K b n d) <= eps.

Section PrimaryCoupledSampling.

Variables (t u : cType) (x : cvar t) (y : cvar u).
Variables (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)).
Variables (O1 O2 : countType).
Variables (value_left : O1 -> eval_ctype t) (value_right : O2 -> eval_ctype u).

(* Use pushforward marginals, so multiple indices may name one runtime value. *)
Definition sample_pushforward_law
    (kappa : store -> store -> (O1 * O2)%type -> C) : Prop :=
  forall s r, (forall o, 0 <= kappa s r o) /\ summable (kappa s r) /\
    (forall v, sum (fun o : O1 * O2 =>
      if pselect (value_left o.1 = v) then kappa s r o else 0) = esem p s v) /\
    (forall w, sum (fun o : O1 * O2 =>
      if pselect (value_right o.2 = w) then kappa s r o else 0) = esem q r w).

End PrimaryCoupledSampling.

(* Factorwise side conditions are tested where kernel_partial_under can
   actually be applied: on the normalized active factors of nonzero terms. *)
Definition normalized_frame_factors {I J : countType} {H K V W : chsType}
    (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
                  tensor_space (tensor_space H V) (tensor_space K W)))
    (G : ((I * J)%type -> 'End(tensor_space H K)) -> Prop)
    (g : (I * J)%type -> 'End(tensor_space (tensor_space H V) (tensor_space K W))) :=
  exists (O : countType) (a : O -> (I * J)%type -> 'End(tensor_space H K))
    (b : O -> 'End(tensor_space V W)),
    (forall o, state_wf (a o) /\ b o \is denlf /\
      (mass (a o) <> 0 -> Re (\Tr (b o)) <> 0 ->
       G (scale_state ((mass (a o))^-1) (a o)))) /\
    summable (fun o => mass (a o) * Re (\Tr (b o))) /\
    (forall st, g st = sum (fun o => framed_operator U (a o st) (b o))).

(* Blockwise support in the projector supplied at each classical index. *)
Definition kernel_supported {I : Type} {H : chsType}
    (X : I -> 'FP(H)) (g : I -> 'End(H)) : Prop :=
  forall i, X i \o g i \o X i = g i.

(* Support of the regrouped tensor factors. *)
Definition framed_projective_cost {H K V W : chsType}
    (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
                  tensor_space (tensor_space H V) (tensor_space K W)))
    (X : (store * store)%type -> 'FP(tensor_space H K))
    (Cframe : 'FP(tensor_space V W))
    : assertion.assertion (store * store)%type
        (tensor_space (tensor_space H V) (tensor_space K W)) :=
  fun st => Block (kerh ((\1 - tensor_op (X st) Cframe) \o U^A)) 0.
Definition projective_frame_decomposition {H K V W : chsType}
    (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
                  tensor_space (tensor_space H V) (tensor_space K W)))
    (X : (store * store)%type -> 'FP(tensor_space H K))
    (Cframe : 'FP(tensor_space V W))
    (g : (store * store)%type ->
      'End(tensor_space (tensor_space H V) (tensor_space K W))) : Prop :=
  exists (O : countType)
    (a : O -> (store * store)%type -> 'End(tensor_space H K))
    (b : O -> 'End(tensor_space V W)),
    (forall o, state_wf (a o) /\ kernel_supported X (a o) /\
      b o \is denlf /\ Cframe \o b o \o Cframe = b o) /\
    summable (fun o => mass (a o) * Re (\Tr (b o))) /\
    sum (fun o => mass (a o) * Re (\Tr (b o))) <= 1 /\
    (forall st, g st = sum (fun o => framed_operator U (a o st) (b o))).

Lemma partial_dual_pre_admissible_statement :
  forall c1 c2 A B lambda, unary_bounded A -> unary_bounded B ->
    admissible (partial_dual_pre c1 c2 A B lambda).
Proof.
move => c1 c2 A B lambda bA bB.
exact: admissible_bounded_statement (@partial_dual_pre_bounded c1 c2 A B lambda bA bB).
Qed.

(* This statement is about the raw output states of the two runs. *)
Lemma normalized_run_marginals_wf_statement :
  forall c1 c2 g, normalized g ->
    state_wf (run c1 (left g)) /\ state_wf (run c2 (right g)).
Proof.
move => c1 c2 g ng.
have [l r] := @marginals_wf_statement _ _ Hq Hq g ng.1.
split.
- exact: (@run_preserves_state_statement c1 (left g) l).
- exact: (@run_preserves_state_statement c2 (right g) r).
Qed.

Lemma partial_dual_weak_bound_statement :
  forall Q d e h A B lambda, admissible Q ->
    partial_dual_feasible Q A B lambda -> partial_coupling 1 d e h ->
    (partial_dual_value d e A B lambda <= expect Q h)%E.
Proof.
move => Q d e h A B lambda aq [ba [bb [na [nb [l0 order]]]]] wh.
exact: partial_weak_duality aq ba bb na nb l0 order wh.
Qed.

(* Assertion order and the normal form of dual-test derivations. *)

Lemma assertion_order_reflexive {I : countType} {H : chsType} :
  (fun (I : countType) (H : chsType) => forall P : assertion.assertion I H, (@le I H) P P) I H.
Proof.
move => P i; rewrite /block_le /compressed projf_idem.
by split => //; apply: le_refl.
Qed.

Lemma assertion_order_transitive {I : countType} {H : chsType} :
  (fun (I : countType) (H : chsType) => forall P Q S : assertion.assertion I H, (@le I H) P Q -> (@le I H) Q S -> (@le I H) P S) I H.
Proof.
move => P Q S PQ QS i.
have [EQP HPQ] := PQ i.
have [ESQ HQS] := QS i.
have EQS : domain (Q i) \o domain (S i) = (domain (S i) : 'End(H)).
  by move: (f_equal (fun x : 'End(H) => x^A) ESQ); rewrite adjf_comp !hermf_adjE.
split.
- transitivity ((domain (S i) \o domain (Q i)) \o domain (P i)).
    by rewrite ESQ.
  by rewrite -comp_lfunA EQP ESQ.
- have compress (A : 'End(H)) :
    domain (S i) \o (domain (Q i) \o A \o domain (Q i)) \o domain (S i) =
      domain (S i) \o A \o domain (S i).
    by rewrite !comp_lfunA ESQ -(comp_lfunA (domain (S i) \o A)) EQS.
  move: (lef_formV (domain (S i)) HPQ).
  rewrite hermf_adjE /compressed !compress.
  move => compressedPQ; exact: (le_trans compressedPQ HQS).
Qed.

Lemma feasible_weaken Q Q' A B lambda :
  le Q' Q ->
  partial_dual_feasible Q' A B lambda ->
  partial_dual_feasible Q A B lambda.
Proof.
move => QQ' [HA [HB [NA [NB [HL HQ']]]]].
exact (conj HA (conj HB (conj NA (conj NB (conj HL
  (assertion_order_transitive HQ' QQ')))))).
Qed.

(* It suffices to check only the split posts furnished by partial-feasible tests. *)
Lemma derives_iff_test_bounds P c1 c2 Q :
  derives P c1 c2 Q <->
  admissible P /\ admissible Q /\
  forall A B lambda, partial_dual_feasible Q A B lambda ->
    le (partial_dual_pre c1 c2 A B lambda) P.
Proof.
split.
- move => D; elim: D.
  + move => P0 Q0 d1 d2 HP HQ all_tests.
    exact (conj HP (conj HQ all_tests)).
  + move => P0 P1 Q0 Q1 d1 d2 HP1 HQ1 HP HQ _ [_ [_ all_tests]].
    refine (conj HP1 (conj HQ1 _)).
    move => A B lambda Htest.
    have Hbase := all_tests A B lambda (feasible_weaken HQ Htest).
    exact: (assertion_order_transitive Hbase HP).
- move => [HP [HQ all_bounds]].
  exact: (DPartialDuality HP HQ all_bounds).
Qed.

(* The case may depend on the normalized input. This includes finite convex
   preconditions and binary convexity with both endpoint weights allowed. *)
Lemma precondition_cases_statement :
  forall (Z : Type)
    (G : side_condition) (D : Z -> side_condition)
    (P : assertion) (A : Z -> assertion) Q c1 c2,
  admissible P -> admissible Q ->
  (forall z, partial_under (D z) (A z) c1 c2 Q) ->
  (forall g, normalized g -> G g ->
     exists z, D z g /\ (expect (A z) g <= expect P g)%E) ->
  partial_under G P c1 c2 Q.
Proof.
move => Z G D P A Q c1 c2 HP HQ premises select.
refine (conj HP (conj HQ _)).
move => g ng allowed.
have [z [Dz cmp]] := select g ng allowed.
have [_ [_ H]] := premises z.
have [h [hw hc]] := H g ng Dz.
exact (ex_intro _ h (conj hw (le_trans hc cmp))).
Qed.

Lemma weaken_side_statement :
  forall G D P Q c1 c2,
  side_implies D G -> partial_under G P c1 c2 Q -> partial_under D P c1 c2 Q.
Proof.
move => G D P Q c1 c2 implies [ap [aq vp]].
split;
  first exact: ap.
split;
  first exact: aq.
move => g ng dg.
exact: vp g ng (implies g dg).
Qed.

Lemma derives_normal_form_statement :
  forall P c1 c2 Q,
  derives P c1 c2 Q <->
  admissible P /\ admissible Q /\
  forall A B lambda, partial_dual_feasible Q A B lambda ->
    le (partial_dual_pre c1 c2 A B lambda) P.
Proof. exact: derives_iff_test_bounds. Qed.

(* Core soundness and completeness. *)

Lemma core_completeness_statement :
  forall P c1 c2 Q,
  valid_partial P c1 c2 Q -> derives P c1 c2 Q.
Proof.
move => P c1 c2 Q vp;
  have [ap [aq _]] := vp.
apply: (@DPartialDuality P Q c1 c2 ap aq).
exact: (proj1 (@partial_dual_characterization_statement P Q c1 c2 ap aq) vp).
Qed.
Lemma core_soundness_statement :
  forall P c1 c2 Q,
  derives P c1 c2 Q -> valid_partial P c1 c2 Q.
Proof.
move => P c1 c2 Q deriv;
  elim: deriv.
- move => P0 Q0 a b ap aq tests.
  exact: (proj2 (@partial_dual_characterization_statement P0 Q0 a b ap aq) tests).
- move => P0 P1 Q0 Q1 a b ap1 aq1 pre post deriv IH.
  have [ap0 [aq0 vp]] := IH.
  split;
    first exact: ap1.
  split;
    first exact: aq1.
  move => g ng.
  have [out [pw cost]] := vp g ng.
  exists out;
    split;
    first exact: pw.
  exact: (le_trans (expect_mono_statement aq1 aq0 pw.2.2.2.1 post)
    (le_trans cost (expect_mono_statement ap0 ap1 ng.1 pre))).
Qed.
Lemma core_sound_complete_statement :
  forall P c1 c2 Q,
  derives P c1 c2 Q <-> valid_partial P c1 c2 Q.
Proof.
move => P c1 c2 Q;
  split;
  [exact: core_soundness_statement | exact: core_completeness_statement].
Qed.

Lemma kernel_run_wf {S T : countType} {V : chsType}
    (E : semType S T V V) (d : S -> 'End(V)) :
  state_wf d -> state_wf (run_kernel (fun s t => E s t) d).
Proof.
move => [positive [sd mass_d]].
pose x := Summable.build sd.
have mass_norm : sum (fun i => \Tr (d i)) = `|x : {summable _ -> 'End(V)}|.
  rewrite summable_norm_sumE; apply: eq_sum => i.
  by rewrite psd_trfnorm //; exact: positive.
have norm_le1 : `|x : {summable _ -> 'End(V)}| <= 1.
  move: mass_d; rewrite /raw_mass mass_norm.
  move => hr; rewrite -(RRe_real (normr_real _)).
  by change ((Re `|x|)%:C <= (1 : R)%:C); rewrite lecR.
have sum_bound : `|sum x| <= 1.
  apply: (le_trans (summable_sum_ler_norm x)).
  by rewrite -summable_norm_sumE.
have pos_x : forall i, 0%:VF ⊑ x i by move => i; rewrite -psdlfE; exact: positive.
pose packed := @VDistr.build _ _ _ x pos_x sum_bound.
pose out := apply E packed.
change (state_wf (out : T -> 'End(V))).
split; first by move => s; rewrite psdlfE; apply: vdistr_ge0.
split; first exact: summablefP.
move: (mass_le1 out); rewrite lecE => /andP[_ h].
exact h.
Qed.

Section KernelTests.
Context {I J : countType} {H K : chsType}.
Local Notation js := (@joint_family I J H K).
Variables (G : js -> Prop) (P Q : assertion.assertion (I * J)%type (tensor_space H K)).
Variables (E : semType I I H H) (F : semType J J K K).

Theorem kernel_partial_under_iff_tests :
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  (@partial_transport I J H K) Q 1 d e = ereal_sup [set v | exists A B lambda,
    (@partial_transport_feasible I J H K) Q A B lambda /\ v = (@partial_transport_dual_value I J H K) d e A B lambda]) I J H K ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  exists g, (@partial_coupling I J H K) 1 d e g /\
    assertion.expect Q g = (@partial_transport I J H K) Q 1 d e) I J H K ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> state_wf ((@marginal_left I J H K) g) /\ state_wf ((@marginal_right I J H K) g)) I J H K ->
  (kernel_partial_under G P E F Q <-> @kernel_test_bounds I J H K G P Q E F).
Proof.
move => dual attain marg; split.
- move => [HP [HQ good]]; split => //; split => //.
  move => g ng Gg A B l feas; have [h [ch cost]] := good g ng Gg.
  have [_ [wd [we _]]] := ch.
  apply: (le_trans _ cost).
  apply: (le_trans (y := partial_transport Q 1
    (run_kernel (fun s t => E s t) (@marginal_left I J H K g))
    (run_kernel (fun s t => F s t) (@marginal_right I J H K g)))); last first.
    apply: ereal_inf_lbound; exists h; by split.
  rewrite (dual Q _ _ HQ wd we); apply: ereal_sup_ubound.
  by exists A, B, l.
- move => [HP [HQ tests]]; split => //; split => //.
  move => g ng Gg; have [wgL wgR] := marg g ng.1.
  have wd := kernel_run_wf E wgL.
  have we := kernel_run_wf F wgR.
  have [h [ch opt]] := attain Q _ _ HQ wd we.
  exists h; split; first exact ch.
  rewrite opt (dual Q _ _ HQ wd we); apply/ereal_supP => v [A [B [l [f -> ]]]].
  exact: (tests g ng Gg A B l f).
Qed.
End KernelTests.

Theorem partial_under_iff_pulled_back_tests :
  ((fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  (@partial_transport I J H K) Q 1 d e = ereal_sup [set v | exists A B lambda,
    (@partial_transport_feasible I J H K) Q A B lambda /\ v = (@partial_transport_dual_value I J H K) d e A B lambda]) store store Hq Hq) -> ((fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  exists g, (@partial_coupling I J H K) 1 d e g /\
    assertion.expect Q g = (@partial_transport I J H K) Q 1 d e) store store Hq Hq) ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> state_wf ((@marginal_left I J H K) g) /\ state_wf ((@marginal_right I J H K) g)) store store Hq Hq -> (forall c1 c2 A B lambda g,
  unary_bounded A -> unary_bounded B -> normalized g ->
  expect (partial_dual_pre c1 c2 A B lambda) g =
    partial_dual_value (run c1 (left g)) (run c2 (right g)) A B lambda) ->
  forall G P c1 c2 Q, partial_under G P c1 c2 Q <->
    admissible P /\ admissible Q /\ forall g, normalized g -> G g ->
    forall A B l, partial_dual_feasible Q A B l ->
      (expect (partial_dual_pre c1 c2 A B l) g <= expect P g)%E.
Proof.
move => dual attain marg pair G P c1 c2 Q.
have equivalent := @kernel_partial_under_iff_tests store store Hq Hq
  G P Q (denote c1) (denote c2) dual attain marg.
split.
- move => valid; have [HP [HQ bounds]] := (proj1 equivalent valid).
  refine (conj HP (conj HQ _)).
  move => g ng Gg A B l f; have [HA [HB _]] := f.
  rewrite (pair c1 c2 A B l g HA HB ng).
  exact (bounds g ng Gg A B l f).
- move => [HP [HQ tests]]; apply (proj2 equivalent); refine (conj HP (conj HQ _)).
  move => g ng Gg A B l f; have [HA [HB _]] := f.
  have bound := tests g ng Gg A B l f.
  rewrite (pair c1 c2 A B l g HA HB ng) in bound.
  exact bound.
Qed.

Lemma consequence_under_from_monotonicity :
  (fun (I : countType) (H : chsType) => forall (P Q : assertion.assertion I H) (rho : I -> 'End(H)),
  (@admissible I H) P -> (@admissible I H) Q -> (@state_wf I H) rho -> (@le I H) P Q ->
  ((@assertion.expect I H) P rho <= (@assertion.expect I H) Q rho)%E) (store * store)%type Hjoint -> (forall (G D : side_condition) (P P' Q Q' : relational_judgment.assertion) c1 c2,
  side_implies D G -> admissible P' -> admissible Q' ->
  le P P' -> le Q' Q -> partial_under G P c1 c2 Q ->
  partial_under D P' c1 c2 Q').
Proof.
move => mono G D P P' Q Q' c1 c2 GD HP' HQ' PP' Q'Q [HP [HQ premise]].
refine (conj HP' (conj HQ' _)).
move => g ng Dg; have [h [hw hc]] := premise g ng (GD g Dg).
have [_ [_ [_ [wh _]]]] := hw.
have pre := mono P P' g HP HP' ng.1 PP'.
have post := mono Q' Q h HQ' HQ wh Q'Q.
exact (ex_intro _ h (conj hw (le_trans post (le_trans hc pre)))).
Qed.

Lemma kernel_partial_under_tests_statement {I J : countType} {H K : chsType}
    G P Q E F  :
  kernel_partial_under G P E F Q <-> (@kernel_test_bounds I J H K G P Q E F).
Proof.
exact: (@kernel_partial_under_iff_tests I J H K G P Q E F
  (@partial_transport_duality_statement I J H K)
  (@partial_transport_attained_statement I J H K)
  (@marginals_wf_statement I J H K)).
Qed.

Lemma partial_under_tests_statement :
  forall G P c1 c2 Q,
  partial_under G P c1 c2 Q <->
    admissible P /\ admissible Q /\ forall g, normalized g -> G g ->
    forall A B l, partial_dual_feasible Q A B l ->
      (expect (partial_dual_pre c1 c2 A B l) g <= expect P g)%E.
Proof.
exact: (partial_under_iff_pulled_back_tests admissible_partial_duality_statement
  admissible_partial_attainment_statement (@marginals_wf_statement S S Hq Hq) partial_dual_pre_pairing_statement).
Qed.

Lemma consequence_under_statement :
  forall (G D : side_condition) (P P' Q Q' : assertion) c1 c2,
  side_implies D G -> admissible P' -> admissible Q' ->
  le P P' -> le Q' Q -> partial_under G P c1 c2 Q ->
  partial_under D P' c1 c2 Q'.
Proof. exact: (consequence_under_from_monotonicity (@expect_mono_statement _ _)). Qed.

Lemma partial_split_duality_statement :
  forall P c1 c2 Q, admissible P -> admissible Q ->
    (forall A B l, partial_dual_feasible Q A B l ->
      valid_partial P c1 c2 (shift l (split A B))) -> valid_partial P c1 c2 Q.
Proof.
move => P c d Q ap aq tests.
apply: (proj2 (@partial_dual_characterization_statement P Q c d ap aq)) => A B l feasible.
have bs := bounded_split feasible.1 feasible.2.1.
have ads := shift_admissible_statement l (admissible_bounded_statement bs).
have fs : partial_dual_feasible (shift l (split A B)) A B l.
  exact (conj feasible.1 (conj feasible.2.1 (conj feasible.2.2.1
    (conj feasible.2.2.2.1 (conj feasible.2.2.2.2.1 (le_refl_statement _)))))).
exact: (proj1 (@partial_dual_characterization_statement P (shift l (split A B)) c d ap ads)
  (tests A B l feasible) A B l fs).
Qed.

Section GeneralBackward.

Local Notation J := [the countType of (cmem * cmem)%type].
Local Notation H := Hjoint.
Lemma joint_wp_real_scale c1 c2 (A : joint_observable) (m : R) :
  joint_bounded A ->
  joint_wp c1 c2 (fun i => m%:C *: A i) =
  (fun i => m%:C *: joint_wp c1 c2 A i).
Proof.
move => ba;
  apply/funext => i;
  rewrite !joint_wpE.
have [M [mp bounds]] := bounded_positive_bound ba.
have ss := @bounded_wp_row_summable J J H (joint_kernel c1 c2) A M mp bounds i.
under eq_sum do rewrite linearZ/=.
change (sum (m%:C *: Summable.build ss) = m%:C *: sum (Summable.build ss)).
exact: summable_sumZ.
Qed.
Definition termination_correction c1 c2 (m : R) : assertion :=
  assertion.embed (fun st => m%:C *:
  joint_wp c1 c2 (fun _ => (\1 : 'End(H))) st).
Lemma termination_correctionE c1 c2 m : termination_correction c1 c2 m =
  assertion.embed (joint_wp c1 c2 (fun _ => m%:C *: (\1 : 'End(H)))).
Proof.
have btop : joint_bounded (fun _ => (\1 : 'End(H))).
  have b := constant_observable_bounded J H 1.
  by rewrite rmorph1 scale1r in b.
by rewrite /termination_correction (@joint_wp_real_scale c1 c2 _ m btop).
Qed.
Lemma termination_correction_bounded c1 c2 m :
  bounded (termination_correction c1 c2 m).
Proof.
rewrite termination_correctionE;
  apply: joint_wp_bounded.
exact: constant_observable_bounded J H m.
Qed.
Lemma shifted_nonnegative (Q : assertion) :
  admissible Q ->
  nonnegative (shift ( - chosen_lower_bound Q) Q).
Proof.
move => aq;
  split;
  first exact: (shift_admissible_statement ( - chosen_lower_bound Q) aq).1.
move => st;
  exact: block_shift_nonnegative_bound (chosen_lower_boundP aq st).
Qed.
Lemma partial_backward_admissible_statement :
  forall c1 c2 Q,
  admissible Q -> admissible (partial_backward c1 c2 Q).
Proof.
move => c1 c2 Q aq;
  apply: add_admissible_statement.
- exact: admissible_nonnegative_statement (positive_backward_unconditionally_nonnegative c1 c2 _).
- exact: admissible_bounded_statement (termination_correction_bounded c1 c2 _).
Qed.
Lemma termination_correction_pairing c1 c2 m g : state_wf g ->
  assertion.expect (termination_correction c1 c2 m) g =
  (m * mass (joint_run c1 c2 g))%:E.
Proof.
move => wg;
  rewrite termination_correctionE.
have b := constant_observable_bounded J H m.
have pair := @joint_wp_duality_statement c1 c2 (fun _ => m%:C *: (\1 : 'End(H))) g b wg.
change (assertion.expect (assertion.embed (joint_wp c1 c2
  (fun _ => m%:C *: (\1 : 'End(H))))) g =
  assertion.expect (assertion.embed (fun _ => m%:C *: (\1 : 'End(H))))
  (joint_run c1 c2 g)) in pair.
rewrite pair.
rewrite /expect (bounded_expect_statement b (joint_run_wf c1 c2 wg)).
congr EFin;
  exact: (@reward_constant J H m (joint_run c1 c2 g)
  (joint_run_wf c1 c2 wg).2.1).
Qed.
Lemma partial_backward_pairing c1 c2 Q g :
  admissible Q -> state_wf g ->
  assertion.expect (partial_backward c1 c2 Q) g =
  assertion.expect Q (joint_run c1 c2 g).
Proof.
move => aq wg;
  pose m := chosen_lower_bound Q.
pose Q0 := shift ( - m) Q.
have nq : nonnegative Q0 := shifted_nonnegative aq.
have np := positive_backward_unconditionally_nonnegative c1 c2 Q0.
have ac := admissible_bounded_statement (termination_correction_bounded c1 c2 m).
have cancel : shift m Q0 = Q.
  by apply/funext => i;
  rewrite /shift /Q0 block_shift_add addrN block_shift0.
change (assertion.expect (add (positive_backward c1 c2 Q0)
  (termination_correction c1 c2 m)) g = assertion.expect Q (joint_run c1 c2 g)).
rewrite (expect_add_statement (admissible_nonnegative_statement np) ac wg)
  (@positive_backward_pairing c1 c2 Q0 g nq wg) (termination_correction_pairing c1 c2 m wg).
have h := expect_shift_statement m (admissible_nonnegative_statement nq) (joint_run_wf c1 c2 wg).
by rewrite cancel in h;
  rewrite h.
Qed.
Lemma product_backward_statement :
  forall c1 c2 Q,
  admissible Q -> valid_partial (partial_backward c1 c2 Q) c1 c2 Q.
Proof.
move => c1 c2 Q aq;
  split;
  first exact: @partial_backward_admissible_statement c1 c2 Q aq.
split;
  first exact: aq.
move => g ng;
  exists (joint_run c1 c2 g);
  split.
- exact: @joint_run_partial_witness c1 c2 g ng.
- by rewrite /expect (@partial_backward_pairing c1 c2 Q g aq ng.1).
Qed.
Lemma one_sided_left_statement :
  forall c Q,
  admissible Q -> valid_partial (partial_backward c Skip Q) c Skip Q.
Proof.
move => c Q aq;
  exact: @product_backward_statement c Skip Q aq.
Qed.
Lemma one_sided_right_statement :
  forall c Q,
  admissible Q -> valid_partial (partial_backward Skip c Q) Skip c Q.
Proof.
move => c Q aq;
  exact: @product_backward_statement Skip c Q aq.
Qed.

End GeneralBackward.

(* Abort and sequential composition. *)

Lemma abort_left_statement :
  forall c Q,
  admissible Q -> valid_partial zero Abort c Q.
Proof.
move => c Q aq;
  split;
  first exact: admissible_nonnegative_statement zero_nonnegative.
split;
  first exact: aq.
move => g ng;
  exists (fun => 0);
  split.
- rewrite /partial_witness program_run_abort.
  have [wl wr] := marginals_wf_statement ng.1.
  exact: partial_zero_left (run_preserves_state_statement c wr).
- by rewrite /expect expect_zero_state (zero_expect ng.1).
Qed.
Lemma abort_right_statement :
  forall c Q,
  admissible Q -> valid_partial zero c Abort Q.
Proof.
move => c Q aq;
  split;
  first exact: admissible_nonnegative_statement zero_nonnegative.
split;
  first exact: aq.
move => g ng;
  exists (fun => 0);
  split.
- rewrite /partial_witness program_run_abort.
  have [wl wr] := marginals_wf_statement ng.1.
  exact: partial_zero_right (run_preserves_state_statement c wl).
- by rewrite /expect expect_zero_state (zero_expect ng.1).
Qed.
Lemma sequence_statement :
  forall P Q T c1 c2 d1 d2,
  valid_partial P c1 c2 Q -> valid_partial Q d1 d2 T ->
  valid_partial P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => P Q T c1 c2 d1 d2 [ap [aq v]] w.
have [_ [admT _]] := w.
split;
  first exact: ap.
split;
  first exact: admT.
move => g ng;
  have [mid [pm cm]] := v g ng.
have [out [po co]] := admissible_partial_normalization w pm.
exists out;
  split;
  last exact: le_trans co cm.
have [wl wr] := marginals_wf_statement ng.1.
by rewrite /partial_witness (run_sequence c1 d1 wl) (run_sequence c2 d2 wr).
Qed.

(* Structural rules on admissible assertions. *)

Lemma skip_statement :
  forall P,
  admissible P -> valid_partial P Skip Skip P.
Proof.
move => P ap.
split; first exact: ap.
split; first exact: ap.
move => g ng; exists g.
exact: conj (skip_partial_witness ng) (lexx _).
Qed.
Lemma consequence_statement :
  forall P P' Q Q' c1 c2,
  admissible P' -> admissible Q' -> le P P' -> le Q' Q ->
  valid_partial P c1 c2 Q -> valid_partial P' c1 c2 Q'.
Proof.
move => P P' Q Q' c1 c2 ap' aq' pre post [ap [aq vp]].
split;
  first exact: ap'.
split;
  first exact: aq'.
move => g ng;
  have [out [pw cost]] := vp g ng.
exists out;
  split;
  first exact: pw.
exact: (le_trans (expect_mono_statement aq' aq pw.2.2.2.1 post)
  (le_trans cost (expect_mono_statement ap ap' ng.1 pre))).
Qed.
Lemma partial_scale_forward P Q c1 c2 (r : R) :
  0 <= r -> valid_partial P c1 c2 Q ->
  valid_partial (scale r P) c1 c2 (scale r Q).
Proof.
move => r0 [ap [aq vp]];
  split;
  first exact: scale_admissible_statement r0 ap.
split;
  first exact: scale_admissible_statement r0 aq.
move => g ng;
  have [out [pw cost]] := vp g ng.
exists out;
  split;
  first exact: pw.
exact: expectation_scale_le r0 ap aq ng.1 pw.2.2.2.1 cost.
Qed.
Lemma convex_precondition_statement :
  forall P1 P2 Q c1 c2 (r : R),
  0 <= r -> r <= 1 ->
  valid_partial P1 c1 c2 Q -> valid_partial P2 c1 c2 Q ->
  valid_partial (add (scale r P1) (scale (1-r) P2)) c1 c2 Q.
Proof.
move => P1 P2 Q c1 c2 r r0 r1 [ap1 [aq vp1]] [ap2 [_ vp2]].
have s0 : 0 <= 1 - r by rewrite subr_ge0.
split;
  first exact: add_admissible_statement (scale_admissible_statement r0 ap1) (scale_admissible_statement s0 ap2).
split;
  first exact: aq.
move => g ng.
have avg := expectation_convex_above_min r0 r1 ap1 ap2 ng.1.
case: (leP (expect P1 g) (expect P2 g)) => cmp.
- have [out [pw cost]] := vp1 g ng;
    exists out;
    split;
    first exact: pw.
  rewrite minEle cmp in avg;
    exact: le_trans cost avg.
- have [out [pw cost]] := vp2 g ng;
    exists out;
    split;
    first exact: pw.
  rewrite minEle (lt_geF cmp) in avg;
    exact: le_trans cost avg.
Qed.

(* Symmetry of the two program executions. *)

Lemma symmetry_forward P Q c1 c2 : valid_partial P c1 c2 Q ->
  valid_partial (swap_assertion P) c2 c1 (swap_assertion Q).
Proof.
move => [ap [aq v]].
split;
  first exact: swap_admissible ap.
split;
  first exact: swap_admissible aq.
move => g ng;
  have [out [pw cost]] := v (swap_state g) (swap_normalized ng).
exists (swap_state out);
  split.
- have h := swap_partial pw;
    by rewrite swap_stateK in h.
- rewrite /expect (swap_expect (swap_wf pw.2.2.2.1) aq)
    swap_stateK (swap_expect ng.1 ap).
  exact: cost.
Qed.
Lemma symmetry_statement :
  forall P Q c1 c2,
  valid_partial P c1 c2 Q <->
  valid_partial (swap_assertion P) c2 c1 (swap_assertion Q).
Proof.
move => P Q c1 c2;
  split;
  first exact: symmetry_forward.
move => v;
  have h := symmetry_forward v;
  by rewrite !swap_assertionK in h.
Qed.

(* Sequencing with partial budgets *)

Lemma partial_budget_statement :
  forall (P Q : assertion) c1 c2,
  admissible P -> admissible Q ->
  (valid_partial P c1 c2 Q <-> forall b d e g,
    partial_coupling b d e g -> exists h,
    partial_coupling b (run c1 d) (run c2 e) h /\ (expect Q h <= expect P g)%E).
Proof.
move => P Q c d ap aq; split; last first.
  move => budget; split => //; split => // g ng.
  have [wl wr] := marginals_wf_statement ng.1.
  have ex : exact_coupling (left g) (right g) g := conj wl (conj wr (conj ng.1 (conj erefl erefl))).
  have pc := exact_is_partial ex.
  exact: (budget 1 (left g) (right g) g pc).
move => [_ [_ v]] b dl dr g [b0 [wd [we [wg [md [me [ml [mr defect]]]]]]]].
have [wl wr] := marginals_wf_statement wg.
have [massl massr] := marginals_mass_statement wg.
have wcd := run_preserves_state_statement c wd.
have wde := run_preserves_state_statement d we.
have mbd := le_trans (run_mass_le c wd) md.
have mbe := le_trans (run_mass_le d we) me.
have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz | mnz].
- pose z := fun _ : S * S => (0 : 'End(Hjoint)).
  have wz : state_wf z := vdistr_state_wf (@bottom [the countType of (S * S)%type] Hjoint).
  have [zl zr] := @marginals_zero S S Hq Hq.
  exists z; split.
  + split; first exact b0.
    split; first exact wcd.
    split; first exact wde.
    split; first exact wz.
    split; first exact mbd.
    split; first exact mbe.
    split; first by rewrite /z zl => i; rewrite -psdlfE; exact: wcd.1.
    split; first by rewrite /z zr => i; rewrite -psdlfE; exact: wde.1.
    rewrite /z mass_zero_state addr0.
    have bound : mass dl + mass dr <= b by move: defect; rewrite mz addr0.
    exact: (le_trans (lerD (run_mass_le c wd) (run_mass_le d we)) bound).
  + by rewrite (raw_mass0 wg mz) /z /expect !expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have [out [po cost]] := v n nn.
  have back : scale_state (mass g) n = g.
    by apply/funext => i; rewrite /scale_state /n scalerA -rmorphM mulfV // rmorph1 scale1r.
  pose res := scale_state (mass g) out.
  have scaled := @partial_coupling_scale _ _ Hq Hq
    (mass g) _ _ out m0 wg.2.2 po.
  have [wnl wnr] := marginals_wf_statement nn.1.
  have [ln rn] := @marginals_scale S S Hq Hq (mass g) n nn.1.
  rewrite -(@run_scale c _ (mass g) wnl) -(@run_scale d _ (mass g) wnr) in scaled.
  change (partial_coupling (mass g) (run c (scale_state (mass g) (marginal_left n)))
    (run d (scale_state (mass g) (marginal_right n))) res) in scaled.
  rewrite -ln -rn back in scaled.
  have rd := @run_residual_mass c _ _ wl wd ml.
  have re := @run_residual_mass d _ _ wr we mr.
  rewrite /left /right in rd re.
  rewrite massl in rd; rewrite massr in re.
  have residual : (mass (run c dl) - mass (run c (left g))) +
    (mass (run d dr) - mass (run d (right g))) <= b - mass g.
    apply: (le_trans (lerD rd re)).
    have h := lerD defect (lexx (- (mass g + mass g))).
    have el : mass dl + mass dr + - (mass g + mass g) =
      (mass dl - mass g) + (mass dr - mass g) by ring.
    have er : (b + mass g) + - (mass g + mass g) = b - mass g by ring.
    by move: h; rewrite el er.
  exists res; split.
  + exact: (partial_enlarge_budget scaled wcd wde b0 mbd mbe
      (run_mono c wl wd ml) (run_mono d wr we mr) residual).
  + have mE : (0 <= (mass g)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l mE cost.
    rewrite -(@expect_state_scale _ _ (mass g) Q out m0 aq po.2.2.2.1)
      -(@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
    exact: h.
Qed.

Lemma valid_partial_substate P Q c d :
  valid_partial P c d Q -> forall g, state_wf g ->
  exists out, partial_coupling (mass g) (run c (left g)) (run d (right g)) out /\
    (assertion.expect Q out <= assertion.expect P g)%E.
Proof.
move => v g wg.
have [wl wr] := marginals_wf_statement wg.
have [ml mr] := marginals_mass_statement wg.
have pc : partial_coupling (mass g) (left g) (right g) g.
  split; first exact: raw_mass_ge0 wg.
  split => //; split => //; split => //.
  rewrite /left /right ml mr.
  repeat split; move => *; exact: lexx.
exact ((proj1 (@partial_budget_statement P Q c d v.1 v.2.1)) v (mass g) (left g) (right g) g pc).
Qed.

Lemma sequence_under_statement :
  forall (G D : side_condition) (P Q T : assertion) c1 c2 d1 d2,
  admissible P -> passes_intermediate_side G D P c1 c2 Q ->
  partial_under D Q d1 d2 T ->
  partial_under G P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => G D P Q T c1 c2 d1 d2 ap selected [aq [aT second]].
split; first exact: ap.
split; first exact: aT.
move => g ng gg.
have [mid [pm [costmid guardmid]]] := selected g ng gg.
have [wd [we [wm [md [me [ml [mr defect]]]]]]] := pm.2.
have [wl wr] := marginals_wf_statement wm.
have [massl massr] := marginals_mass_statement wm.
have [wgl wgr] := marginals_wf_statement ng.1.
rewrite /partial_witness (@run_sequence c1 d1 _ wgl) (@run_sequence c2 d2 _ wgr).
case: (eqVneq (mass mid) 0) => [mz | mnz].
- pose z := fun _ : S * S => (0 : 'End(Hjoint)).
  have wz : state_wf z := vdistr_state_wf (@bottom [the countType of (S * S)%type] Hjoint).
  have [zl zr] := @marginals_zero S S Hq Hq.
  have wld := run_preserves_state_statement d1 wd.
  have wrd := run_preserves_state_statement d2 we.
  exists z; split.
  + split; first exact: ler01.
    split; first exact: wld.
    split; first exact: wrd.
    split; first exact: wz.
    split; first exact: wld.2.2.
    split; first exact: wrd.2.2.
    split; first by rewrite /z zl => i; rewrite -psdlfE; exact: wld.1.
    split; first by rewrite /z zr => i; rewrite -psdlfE; exact: wrd.1.
    rewrite /z mass_zero_state addr0.
    have bound : mass (run c1 (left g)) + mass (run c2 (right g)) <= 1.
      by move: defect; rewrite mz addr0.
    exact: (le_trans (lerD (run_mass_le d1 wd) (run_mass_le d2 we)) bound).
  + move: costmid; by rewrite (raw_mass0 wm mz) /z /expect !expect_zero_state.
- have m0 := raw_mass_ge0 wm.
  have mp : 0 < mass mid by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass mid)^-1)%R mid.
  have nn : normalized n := normalize_state wm mp.
  have [out [po co]] := second n nn (guardmid (elimN eqP mnz)).
  have back : scale_state (mass mid) n = mid.
    by apply/funext => i; rewrite /scale_state /n scalerA -rmorphM mulfV // rmorph1 scale1r.
  pose res := scale_state (mass mid) out.
  have scaled := @partial_coupling_scale _ _ Hq Hq
    (mass mid) _ _ out m0 wm.2.2 po.
  have [wnl wnr] := marginals_wf_statement nn.1.
  have [ln rn] := @marginals_scale S S Hq Hq (mass mid) n nn.1.
  rewrite -(@run_scale d1 _ (mass mid) wnl) -(@run_scale d2 _ (mass mid) wnr) in scaled.
  change (partial_coupling (mass mid) (run d1 (scale_state (mass mid) (marginal_left n)))
    (run d2 (scale_state (mass mid) (marginal_right n))) res) in scaled.
  rewrite -ln -rn back in scaled.
  have rd := run_residual_mass d1 wl wd ml.
  have re := run_residual_mass d2 wr we mr.
  rewrite /left /right in rd re.
  rewrite massl in rd; rewrite massr in re.
  have residual : (mass (run d1 (run c1 (left g))) - mass (run d1 (left mid))) +
    (mass (run d2 (run c2 (right g))) - mass (run d2 (right mid))) <= 1 - mass mid.
    apply: (le_trans (lerD rd re)).
    have h := lerD defect (lexx (- (mass mid + mass mid))).
    have el : mass (run c1 (left g)) + mass (run c2 (right g)) + - (mass mid + mass mid) =
      (mass (run c1 (left g)) - mass mid) + (mass (run c2 (right g)) - mass mid) by ring.
    have er : (1 + mass mid) + - (mass mid + mass mid) = 1 - mass mid by ring.
    by move: h; rewrite el er.
  exists res; split.
  + exact: (partial_enlarge scaled (run_preserves_state_statement d1 wd) (run_preserves_state_statement d2 we)
      (run_mono d1 wl wd ml) (run_mono d2 wr we mr) residual).
  + have mE : (0 <= (mass mid)%:E)%E by rewrite lee_fin.
    have h := lee_wpmul2l mE co.
    rewrite -(@expect_state_scale _ _ (mass mid) T out m0 aT po.2.2.2.1)
      -(@expect_state_scale _ _ (mass mid) Q n m0 aq nn.1) back in h.
    exact: le_trans h costmid.
Qed.

(* coupling_entails tests exact intermediate witnesses. First-stage AST
   supplies a normalized exact witness satisfying the second side condition. *)
Lemma sequence_side_statement :
  forall G D P Q T c1 c2 d1 d2,
  ast c1 -> ast c2 ->
  partial_under G P c1 c2 Q -> partial_under D Q d1 d2 T ->
  coupling_entails G D c1 c2 ->
  partial_under G P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => G D P Q T c1 c2 d1 d2 ast1 ast2 [ap [aq first]] next entail.
apply: (@sequence_under_statement G D P Q T c1 c2 d1 d2 ap _ next).
move => g ng gg; have [mid [pm cost]] := first g ng gg.
have [ln rn] := normalized_marginals ng.
have ex : exact_witness c1 c2 g mid.
  exact: (proj1 (@partial_exact_normalized_statement _ _ Hq Hq _ _ mid
    (run_normalized ast1 ln) (run_normalized ast2 rn)) pm).
have norm := exact_witness_normalized ast1 ast2 ng ex.
exists mid; split => //; split => // _.
have same : scale_state ((mass mid)^-1)%R mid = mid.
  by apply/funext => st; rewrite /scale_state norm.2 invr1 rmorph1 scale1r.
by rewrite same; exact: entail g mid ng.1 gg ex.
Qed.

Lemma adapted_cq_projective_frame_statement :
  forall
  (H K V W : chsType)
  (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
                  tensor_space (tensor_space H V) (tensor_space K W)))
  (E : semType store store H H) (F : semType store store K K)
  (Efull : semType store store (tensor_space H V) (tensor_space H V))
  (Ffull : semType store store (tensor_space K W) (tensor_space K W))
  (X Y : (store * store)%type -> 'FP(tensor_space H K))
  (Cframe : 'FP(tensor_space V W)),
  frame_identification U ->
  kernel_partial_under (fun _ => True) (projective X) E F (projective Y) ->
  (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
  (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
  kernel_partial_under (projective_frame_decomposition U X Cframe)
    (framed_projective_cost U X Cframe) Efull Ffull
    (framed_projective_cost U Y Cframe).
Proof.
move => H K V W U E F Efull Ffull X Y Cframe idU valid eE eF.
pose S := Countable.clone cmem _.
pose pf (Z : (S * S)%type -> 'FP(tensor_space H K)) st :
    'FP(tensor_space (tensor_space H V) (tensor_space K W)) :=
  kerh ((\1 - tensor_op (Z st) Cframe) \o U^A).
have pre_ad := admissible_nonnegative_statement (projective_admissible_statement (pf X)).
have post_ad := admissible_nonnegative_statement (projective_admissible_statement (pf Y)).
split; first exact: pre_ad.
split; first exact: post_ad.
move => g ng [O [a [b [wab [sm [mb gE]]]]]].
have wa o := (wab o).1.
have wb o := (wab o).2.2.1.
have components o : exists r, partial_coupling (mass (a o)) (apply_kernel E (marginal_left (a o)))
    (apply_kernel F (marginal_right (a o))) r /\ kernel_supported Y r.
  have [r [pc cost]] := factor_partial_witness valid (wa o) (fun _ => I).
  have wr := pc.2.2.2.1.
  exists r; split => //.
  have zx := (proj2 (@projective_zero_statement _ _ X (a o) (wa o))) (wab o).2.1.
  have nn := expect_nonnegative_statement (projective_admissible_statement Y) wr.
  have zy : assertion.expect (projective Y) r = 0%E by apply/eqP; rewrite eq_le nn andbT; rewrite zx in cost.
  exact: (proj1 (@projective_zero_statement _ _ Y r wr)) zy.
have [r hr] := choice components.
pose af o st := frame U (a o st) (b o).
pose rf o st := frame U (r o st) (b o).
have wfa o := frame_wf U (wa o) (wb o).
have part o := framed_component_witness idU eE eF (wa o) (wb o) (hr o).1.
have sf : summable (fun o => mass (af o)).
  exact: (@mass_summable O _ H K V W U a b wa wb sm).
pose out := frame_output_series part sf.
have po := frame_output_series_partial wfa part sf ng gE.
exists out; split; first exact: po.
have wo := po.2.2.2.1.
have support st o : pf Y st \o rf o st \o pf Y st = rf o st.
  apply/(proj2 (@framed_kernel_support H K V W U (Y st) Cframe (rf o st) ((part o).2.2.2.1.1 st))).
  change ((frame U (Y st) Cframe \o frame U (r o st) (b o)) \o frame U (Y st) Cframe = rf o st).
  by rewrite !frame_comp ((hr o).2 st) (wab o).2.2.2.
have sfout : summable (fun o => mass (rf o)) := frame_output_series_summable part sf.
have wrf o := (part o).2.2.2.1.
have pts := frame_terms_summable (fun o => (wrf o).1) (fun o => (wrf o).2.1) sfout.
have support_out st : pf Y st \o out st \o pf Y st = out st.
  have sn := @point_summable O _ _ rf (fun o => (wrf o).2.1) pts st.
  have out_at : out st = sum (fun o => rf o st) by exact: outputE.
  rewrite out_at (tensor_support.sandwich_sum (pf Y st) sn).
  by under eq_sum do rewrite (support st _).
change ((assertion.expect (projective (pf Y)) out <=
  assertion.expect (projective (pf X)) g)%E).
have hy := (proj2 (@projective_zero_statement _ _ (pf Y) out wo)) support_out.
rewrite hy.
exact: expect_nonnegative_statement (projective_admissible_statement (pf X)) ng.1.
Qed.

Local Lemma shift_with_loss (x y : \bar R) (a b c : R) :
  a + b = c -> (x <= y)%E ->
  ((x + a%:E) + b%:E <= y + c%:E)%E.
Proof.
move => <- cmp; rewrite -addeA -EFinD.
exact: (leeD cmp (lexx _)).
Qed.

Local Lemma cancel_cost_shift (x y : \bar R) (a b c : R) :
  a + b = c -> ((x + a%:E) + b%:E <= y + c%:E)%E ->
  (x <= y)%E.
Proof.
by move => <- ; rewrite -addeA -EFinD leeD2rE.
Qed.

Local Lemma rewrite_cost_bounds (x y u v : \bar R) :
  x = u -> y = v -> (x <= y)%E -> (u <= v)%E.
Proof. by move => -> -> . Qed.

Local Lemma common_lower_bound (p q : R) :
  let m := Num.min 0 (Num.min p q) in m <= p /\ m <= q /\ 0 <= -m.
Proof.
split; first by rewrite !ge_min lexx !orbT.
split; first by rewrite !ge_min lexx !orbT.
by rewrite oppr_ge0 ge_min lexx.
Qed.

Lemma separable_frame_statement :
  forall
  (I J : countType) (H K V W : chsType)
  (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
                  tensor_space (tensor_space H V) (tensor_space K W)))
  (G : ((I * J)%type -> 'End(tensor_space H K)) -> Prop)
  (E : semType I I H H) (F : semType J J K K)
  (Efull : semType I I (tensor_space H V) (tensor_space H V))
  (Ffull : semType J J (tensor_space K W) (tensor_space K W))
  (A B : (I * J)%type -> 'End(tensor_space H K))
  (Cframe : 'End(tensor_space V W)),
  frame_identification U -> Cframe \is psdlf ->
  (Cframe \is obslf \/ (kernel_ast E /\ kernel_ast F)) ->
  kernel_partial_under G (kernel_complement A) E F (kernel_complement B) ->
  (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
  (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
  kernel_partial_under (normalized_frame_factors U G)
    (kernel_complement (fun st => framed_operator U (A st) Cframe))
    Efull Ffull
    (kernel_complement (fun st => framed_operator U (B st) Cframe)).
Proof.
move => I J H K V W U G E F Efull Ffull A B Cframe idU pC preserves valid eE eF.
pose Full := tensor_space (tensor_space H V) (tensor_space K W).
pose Ac := tensor_space H K.
pose Sp := tensor_space V W.
pose P := kernel_complement A.
pose Q := kernel_complement B.
pose Pfull := kernel_complement (fun st => frame U (A st) Cframe).
pose Qfull := kernel_complement (fun st => frame U (B st) Cframe).
have aP := valid.1.
have aQ := valid.2.1.
have aPf : admissible Pfull := signed_frame_admissible U pC aP.
have aQf : admissible Qfull := signed_frame_admissible U pC aQ.
split; first exact: aPf.
split; first exact: aQf.
move => g ng [O [a [b [wf [sm eqg]]]]].
pose af o st := frame U (a o st) (b o).
have waf o : state_wf (af o) := frame_wf U (wf o).1 (wf o).2.1.
have sa : summable (fun o => mass (af o)) :=
  mass_summable U (fun o => (wf o).1) (fun o => (wf o).2.1) sm.
have components o : exists rf : I * J -> 'End(Full),
  partial_coupling (mass (af o)) (apply_kernel Efull (marginal_left (af o)))
    (apply_kernel Ffull (marginal_right (af o))) rf /\
    (assertion.expect Qfull rf <= assertion.expect Pfull (af o))%E.
  have wa := (wf o).1; have db := (wf o).2.1.
  have q0 : 0 <= Re (\Tr (b o)) := trace_weight_nonnegative (denlf_psd db).
  case: (eqVneq (Re (\Tr (b o))) 0) => [z | nz].
  - have bz : b o = 0.
      apply/eqP/trlf0_eq0; split.
        by rewrite -psdlfE; exact: denlf_psd db.
      rewrite -(RRe_real (ger0_real (psdlf_trlf (denlf_psd db)))).
      by rewrite z rmorph0.
    have az : af o = (fun => 0) by apply/funext => st; rewrite /af bz /frame /framed_operator tenf0 !comp_lfun0r comp_lfun0l.
    have [zl zr] := @marginals_zero I J (tensor_space H V) (tensor_space K W).
    have [wl wr] := marginals_wf_statement (waf o); rewrite az zl zr in wl wr.
    have wz := waf o; rewrite az in wz.
    exists (fun => 0); split; last by rewrite az !expect_zero_state.
    rewrite az mass_zero_state zl zr /apply_kernel !kernel_run_zero.
    split => //; split => //; split => //; split => //.
    rewrite !mass_zero_state.
    by split => //; split => //; split; [rewrite zl | split; [rewrite zr | rewrite add0r]].
  - have nz' : Re (\Tr (b o)) <> 0 by apply/eqP.
    have [r [budget cost]] := factor_partial_witness valid wa (fun ne => (wf o).2.2 ne nz').
    exists (fun st => frame U (r st) (b o)); split.
      exact (@framed_component_witness I J H K V W U idU E F Efull Ffull
        eE eF (a o) r (b o) wa db budget).
    have wr := budget.2.2.2.1.
    have [ml mr] := marginals_mass_statement wr.
    have [al ar] := marginals_mass_statement wa.
    have ms : mass r <= mass (a o).
      rewrite -ml.
      have hd := state_le_mass (marginals_wf_statement wr).1 budget.2.1 budget.2.2.2.2.2.2.1.
      exact: le_trans hd budget.2.2.2.2.1.
    pose w := Re (\Tr (Cframe \o b o)).
    have w0 : 0 <= w.
      by move: (psdlf_TrM pC (denlf_psd db)); rewrite lecE /= => /andP[].
    pose q := Re (\Tr (b o)).
    have payP : assertion.expect Pfull (af o) =
        (w%:E * assertion.expect P (a o) + ((q - w) * mass (a o))%:E)%E :=
      signed_frame_expectation U pC aP wa db.
    have payQ : assertion.expect Qfull (fun st => frame U (r st) (b o)) =
        (w%:E * assertion.expect Q r + ((q - w) * mass r)%:E)%E :=
      signed_frame_expectation U pC aQ wr db.
    rewrite payQ payP.
    have wE : (0 <= w%:E)%E by rewrite lee_fin.
    refine (leeD (@lee_wpmul2l R w%:E wE _ _ cost) _).
    rewrite lee_fin.
    case: preserves => [bound | [astE astF]].
    * apply: ler_wpM2l; last exact: ms.
      rewrite subr_ge0.
      have h := trace_upper bound (denlf_psd db).
      by move: h; rewrite lecE /= => /andP[].
    * have md : mass (apply_kernel E (marginal_left (a o))) = mass (a o).
        by rewrite (astE _ (marginals_wf_statement wa).1) al.
      have me : mass (apply_kernel F (marginal_right (a o))) = mass (a o).
        by rewrite (astF _ (marginals_wf_statement wa).2) ar.
      have both := budget.2.2.2.2.2.2.2.2.
      rewrite md me lerD2l in both.
      have eqmass : mass r = mass (a o).
        apply: le_anti; by apply/andP.
      by rewrite eqmass.
have [rf hr] := choice components.
have pc o := (hr o).1.
pose out := frame_output_series pc sa.
have cpl := frame_output_series_partial waf pc sa ng eqg.
exists out; split; first exact: cpl.
have wfout o := (pc o).2.2.2.1.
have so := frame_output_series_summable pc sa.
have wo := cpl.2.2.2.1.
have outE i : out i = sum (fun o => rf o i) by exact: outputE.
pose m := Num.min 0 (Num.min (chosen_lower_bound Pfull) (chosen_lower_bound Qfull)).
have [ml [mr m0]] := common_lower_bound
  (chosen_lower_bound Pfull) (chosen_lower_bound Qfull).
have lP := lower_bound_weaken ml (chosen_lower_boundP aPf).
have lQ := lower_bound_weaken mr (chosen_lower_boundP aQf).
pose loss o := mass (af o) - mass (rf o).
have loss0 o : 0 <= loss o by rewrite /loss subr_ge0; exact: frame_output_mass_le pc o.
have byin o : loss o <= mass (af o).
  by rewrite /loss lerBlDl lerDr; exact: raw_mass_ge0 (wfout o).
have sloss : summable loss := summable_dom sa loss0 byin.
have loss_sum : sum loss = 1 - mass out.
  have hh := real_sum_add so sloss.
  have er : (fun o => mass (rf o) + loss o) = (fun o => mass (af o)).
    by apply/funext => o; rewrite /loss addrC subrK.
  rewrite er (frame_input_series_mass waf sa ng eqg) in hh.
  have md : mass out = sum (fun o => mass (rf o)).
    exact: output_mass.
  by apply/eqP; rewrite eq_sym md subr_eq (addrC (sum loss)) hh.
have eP := shifted_series_expectation waf ng.1 sa eqg aPf lP.
have eQ := shifted_series_expectation wfout wo so outE aQf lQ.
have nn : nonnegative (shift (- m) Qfull).
  split; first exact: (shift_admissible_statement (- m) aQf).1.
  move => i; exact: block_shift_nonnegative_bound (lQ i).
have hc o : (0 <= assertion.expect (shift (- m) Qfull) (rf o))%E := expect_nonnegative_statement nn (wfout o).
have cmp o :
  (assertion.expect (shift (- m) Qfull) (rf o) + ((- m) * loss o)%R%:E <=
    assertion.expect (shift (- m) Pfull) (af o))%E.
  have hrma : (- m) * mass (rf o) + (- m) * loss o = (- m) * mass (af o) by rewrite /loss; ring.
  have hQ := expect_shift_statement (- m) aQf (wfout o).
  have hP := expect_shift_statement (- m) aPf (waf o).
  exact (@rewrite_cost_bounds _ _ _ _
    (esym (congr1 (fun v => (v + ((- m) * loss o)%:E)%E) hQ))
    (esym hP) (shift_with_loss hrma (hr o).2)).
have sGC : (positive_esum (fun o => (assertion.expect (shift (- m) Qfull) (rf o) +
    ((- m) * loss o)%R%:E)%E) <= assertion.expect (shift (- m) Pfull) g)%E.
  exact (@rewrite_cost_bounds _ _ _ _ erefl eP (positive_esum_mono cmp)).
have horig : (- m) * mass out + (- m) * (1 - mass out) = - m by ring.
have hQ := expect_shift_statement (- m) aQf wo.
have hqloss := congr1 (fun v => ((- m) * v)%:E) loss_sum.
have hP := expect_shift_statement (- m) aPf ng.1.
have hplen : ((- m) * mass g)%:E = (-m)%:E by rewrite ng.2 mulr1.
have qe := eq_trans (positive_esum_weighted hc loss0 sloss m0)
  (f_equal2 +%E (eq_trans eQ hQ) hqloss).
have pe := eq_trans hP (congr1 (fun v => (assertion.expect Pfull g + v)%E) hplen).
exact (cancel_cost_shift horig (@rewrite_cost_bounds _ _ _ _ qe pe sGC)).
Qed.

Lemma ordinary_product_wp_statement :
  forall c1 c2 B,
  admissible (embed B) -> joint_wp_integrable c1 c2 B ->
  valid_partial (backward c1 c2 B) c1 c2 (embed B).
Proof.
move => c1 c2 B aB integrable.
pose K := joint_kernel c1 c2.
have branch st uv : (K st uv)^*o (B uv) =
    tensor_map (dualso (denote c1 st.1 uv.1)) (dualso (denote c2 st.2 uv.2)) (B uv).
  by rewrite /K /joint_kernel product_kernelE dualso_tens.
have int : integrable_wp K B.
  move => st; have row := integrable st.
  suff h : (fun uv => (K st uv)^*o (B uv)) =
    (fun uv => tensor_map (dualso (denote c1 st.1 uv.1)) (dualso (denote c2 st.2 uv.2)) (B uv)).
    by rewrite h.
  by apply/funext => uv; apply: branch.
have [aW pairing] := signed_matrix_wp_pair aB int.
have wpE : backward c1 c2 B = assertion.embed (matrix_wp K B).
  by apply/funext => st; rewrite /backward /assertion.embed /matrix_wp joint_wpE.
split; first by rewrite wpE.
split; first exact: aB.
move => g ng.
exists (joint_run c1 c2 g); split; first exact: joint_run_partial_witness ng.
rewrite wpE /expect (pairing g ng.1) (joint_runE c1 c2 ng.1).
exact: lexx.
Qed.

(* Submarginal characterization of split costs *)

Lemma split_positive_pairing (A B : unary_observable) (g : joint_state) :
  nonnegative (unary_embed A) -> nonnegative (unary_embed B) -> state_wf g ->
  (expect (split A B) g =
   unary_expect (unary_embed A) (left g) + unary_expect (unary_embed B) (right g))%E.
Proof.
move => na nb wg.
have [wl wr] := marginals_wf_statement wg.
have pa := (proj1 (embed_nonnegative A)) na.
have pb := (proj1 (embed_nonnegative B)) nb.
pose L := fun st : S * S => tensor_op (A st.1) (\1 : 'End(Hq)).
pose T := fun st : S * S => tensor_op (\1 : 'End(Hq)) (B st.2).
have nL : nonnegative (embed L).
  apply/(proj2 (embed_nonnegative L)); move => [i j].
  exact: (@tenf_psd Hq Hq Hjoint (A i) \1 (pa i) (is_psdlf (\1 : 'End(Hq)))).
have nT : nonnegative (embed T).
  apply/(proj2 (embed_nonnegative T)); move => [i j].
  exact: (@tenf_psd Hq Hq Hjoint \1 (B j) (is_psdlf (\1 : 'End(Hq))) (pb j)).
have add_split : split A B = add (assertion.embed L) (assertion.embed T).
  apply/funext => st.
  apply: block_ext; last by [].
  change ((\1 : 'FP(Hjoint)) =
    (caph (HSType (\1 : 'FP(Hjoint))) (HSType (\1 : 'FP(Hjoint))))%:VF).
  rewrite caphE caphh.
  apply: projf_eqP => v.
  by rewrite hsE.
rewrite add_split /expect /unary_expect
  (expect_add_statement (admissible_nonnegative_statement nL) (admissible_nonnegative_statement nT) wg).
congr (_ + _)%E.
- rewrite (expect_nonnegative_sum nL wg) (expect_nonnegative_sum na wl).
  have obs i j :
      block_expect (assertion.embed L (i, j)) (g (i, j)) =
      block_expect (unary_embed A i) (trace_right (g (i, j))).
    by rewrite /block_expect /assertion.embed /unary_embed /block_embed /domain /finite_part /L /= !comp_lfun1r !comp_lfun1l !eqxx left_pair.
  have obs_pair : (fun ij => block_expect (assertion.embed L ij) (g ij)) =1
      (fun ij => block_expect (unary_embed A ij.1) (trace_right (g (ij.1, ij.2)))).
    by move => [i j]; exact: (obs i j).
  have nn i j : (0 <= block_expect (unary_embed A i) (trace_right (g (i, j))))%E.
    exact: block_expect_nonnegative (na.2 i) (ptrace_left_positive (wg.1 (i, j))).
  have pair_l := eq_trans (@positive_esum_ext [the countType of (S * S)%type] _ _ obs_pair)
    (@coupling.positive_esum_pair S S _ nn).
  rewrite pair_l.
  apply: positive_esum_ext => i; symmetry.
  apply: block_expect_positive_sum; first exact: conj (na.1 i) (na.2 i).
  + by move => j; apply: ptrace_left_positive; exact: wg.1.
  + exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 i).
- rewrite (expect_nonnegative_sum nT wg) (expect_nonnegative_sum nb wr).
  have obs i j :
      block_expect (assertion.embed T (i, j)) (g (i, j)) =
      block_expect (unary_embed B j) (trace_left (g (i, j))).
    by rewrite /block_expect /assertion.embed /unary_embed /block_embed /domain /finite_part /T /= !comp_lfun1r !comp_lfun1l !eqxx right_pair.
  have obs_pair : (fun ij => block_expect (assertion.embed T ij) (g ij)) =1
      (fun ij => block_expect (unary_embed B ij.2) (trace_left (g (ij.1, ij.2)))).
    by move => [i j]; exact: (obs i j).
  have nn i j : (0 <= block_expect (unary_embed B j) (trace_left (g (i, j))))%E.
    exact: block_expect_nonnegative (nb.2 j) (ptrace_right_positive (wg.1 (i, j))).
  have pair_r := eq_trans (@positive_esum_ext [the countType of (S * S)%type] _ _ obs_pair)
    (eq_trans (@coupling.positive_esum_pair S S _ nn) (@positive_esum_exchange S S _ nn)).
  rewrite pair_r.
  apply: positive_esum_ext => j; symmetry.
  apply: block_expect_positive_sum; first exact: conj (nb.1 j) (nb.2 j).
  + by move => i; apply: ptrace_right_positive; exact: wg.1.
  + exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 j).
Qed.

Local Lemma cancel_pair_shifts (x y : \bar R) (a b n n1 n2 : R) :
  n1 = n -> n2 = n ->
  ((x + ((-a) * n1)%:E) + (y + ((-b) * n2)%:E) +
    ((a+b) * n)%:E = x + y)%E.
Proof.
move => -> -> .
have z : (-a) * n + (-b) * n + (a+b) * n = 0 by ring.
rewrite (addeACA x ((-a) * n)%:E y ((-b) * n)%:E).
rewrite -(addeA (x + y)%E (((-a) * n)%:E + ((-b) * n)%:E)%E ((a+b) * n)%:E).
by rewrite -!EFinD z adde0.
Qed.

Lemma split_signed_pairing (A B : unary_observable) :
  admissible (unary_embed A) -> admissible (unary_embed B) ->
  admissible (split A B) /\ forall g : joint_state, state_wf g ->
  (expect (split A B) g =
   unary_expect (unary_embed A) (left g) + unary_expect (unary_embed B) (right g))%E.
Proof.
move => aA aB.
pose a := chosen_lower_bound (unary_embed A).
pose b := chosen_lower_bound (unary_embed B).
pose X := fun i => A i + (-a)%:C *: (\1 : 'End(Hq)).
pose Y := fun i => B i + (-b)%:C *: (\1 : 'End(Hq)).
have nX : nonnegative (unary_embed X).
  change (nonnegative (shift (-a) (unary_embed A))).
  split; first exact: (shift_admissible_statement (-a) aA).1.
  by move => i; exact: block_shift_nonnegative_bound (chosen_lower_boundP aA i).
have nY : nonnegative (unary_embed Y).
  change (nonnegative (shift (-b) (unary_embed B))).
  split; first exact: (shift_admissible_statement (-b) aB).1.
  by move => i; exact: block_shift_nonnegative_bound (chosen_lower_boundP aB i).
have asplit := admissible_nonnegative_statement (split_nonnegative nX nY).
have restore : shift (a+b) (split X Y) = split A B.
  apply/funext => [[i j]].
  rewrite /shift /split /embed /assertion.embed
    /block_shift /block_embed /finite_part /domain /=.
  congr block_embed.
  rewrite /split_raw /transport_split /X /Y /= tenfDl tenfDr tenfZl tenfZr !tenf11.
  by rewrite addrACA -addrA -!scalerDl -!rmorphD -opprD addNr rmorph0 scale0r addr0.
split; first by rewrite -restore; exact: shift_admissible_statement.
move => g wg.
have [wl wr] := marginals_wf_statement wg.
have [ml mr] := marginals_mass_statement wg.
have ml' : mass (left g) = mass g := ml.
have mr' : mass (right g) = mass g := mr.
pose f P := assertion.expect P g.
change (f (split A B) =
  (unary_expect (unary_embed A) (left g) + unary_expect (unary_embed B) (right g))%E).
refine (eq_trans (congr1 f (esym restore)) _).
refine (eq_trans (expect_shift_statement (a+b) asplit wg) _).
have pair := split_positive_pairing nX nY wg.
change (f (split X Y) = (unary_expect (unary_embed X) (left g) +
  unary_expect (unary_embed Y) (right g))%E) in pair.
refine (eq_trans (congr1 (fun v => (v + ((a+b) * mass g)%:E)%E) pair) _).
have sx : unary_expect (unary_embed X) (left g) =
  (unary_expect (unary_embed A) (left g) + ((-a) * mass (left g))%:E)%E.
  exact: (expect_shift_statement (-a) aA wl).
have sy : unary_expect (unary_embed Y) (right g) =
  (unary_expect (unary_embed B) (right g) + ((-b) * mass (right g))%:E)%E.
  exact: (expect_shift_statement (-b) aB wr).
refine (eq_trans (congr1 (fun v => (v + ((a+b) * mass g)%:E)%E)
  (f_equal2 +%E sx sy)) _).
exact (cancel_pair_shifts _ _ a b ml' mr').
Qed.

(* Split costs only see the two submarginals. Any such pair with
   equal trace is realized by a normalized tensor product (or zero). *)
Lemma split_submarginal_characterization_statement :
  forall P c1 c2 B1 B2,
  admissible P -> admissible (unary_embed B1) -> admissible (unary_embed B2) ->
  (valid_partial P c1 c2 (split B1 B2) <->
   forall g, normalized g ->
     let d := run c1 (left g) in let e := run c2 (right g) in
     exists dl er : unary_state,
       state_wf dl /\ state_wf er /\ state_le dl d /\ state_le er e /\
       mass dl = mass er /\ mass d + mass e <= 1 + mass dl /\
       (unary_expect (unary_embed B1) dl + unary_expect (unary_embed B2) er <=
        expect P g)%E).
Proof.
move => P c d B1 B2 ap a1 a2.
have [aq pair] := split_signed_pairing a1 a2.
split.
- move => [_ [_ v]] g ng.
  have [h [ph cost]] := v g ng.
  have wg := ph.2.2.2.1.
  have [wl wr] := marginals_wf_statement wg.
  have [ml mr] := marginals_mass_statement wg.
  exists (left h), (right h).
  split; first exact: wl.
  split; first exact: wr.
  split; first exact: ph.2.2.2.2.2.2.1.
  split; first exact: ph.2.2.2.2.2.2.2.1.
  split; first by rewrite /left /right ml mr.
  split; first by rewrite /left ml; exact: ph.2.2.2.2.2.2.2.2.
  by rewrite - (pair _ wg).
- move => v; split => //; split => // g ng.
  have [l [r [wl [wr [ld [re [lm [ml paid]]]]]]]] := v g ng.
  have [h [wd [we [wh [el er]]]]] := proj2 (exact_exists_statement wl wr) lm.
  have [ml0 _] := marginals_mass_statement wh.
  exists h; split; last by rewrite (pair _ wh) /left /right el er.
  have [lg rg] := marginals_wf_statement ng.1.
  have wd0 := run_preserves_state_statement c lg.
  have we0 := run_preserves_state_statement d rg.
  split; first exact: ler01.
  split; first exact: wd0.
  split; first exact: we0.
  split; first exact: wh.
  split; first exact: wd0.2.2.
  split; first exact: we0.2.2.
  split; first by rewrite el.
  split; first by rewrite er.
  by rewrite -ml0 el.
Qed.

(* Lifting split costs *)

Local Lemma mass_ratio (small large : R) :
  0 <= small -> small < large ->
  0 <= small / large /\ small / large <= 1 /\ (small / large) * large = small.
Proof.
move => s0 sl.
have lp := le_lt_trans s0 sl.
have ln : large != 0 by rewrite (gt_eqF lp).
split; first exact: divr_ge0 s0 (ltW lp).
split.
- by rewrite (@ler_pdivrMr R large 1 small lp) mul1r; exact: ltW sl.
- by rewrite divfK.
Qed.

Local Lemma scale_down (d : unary_state) (t : R) :
  state_wf d -> t <= 1 -> state_le (scale_state t d) d.
Proof.
move => wd t1 i.
have h : (t%:C : C) <= 1.
  change ((t%:C : C) <= ((1 : R)%:C : C)).
  by rewrite lecR.
have sh := lev_wpscale2r (psdlf_ge0 (wd.1 i)) h.
by move: sh; rewrite scale1r.
Qed.

Local Lemma scale_nonnegative_upper (t : R) (x : \bar R) :
  t <= 1 -> (0 <= x)%E -> (t%:E * x <= x)%E.
Proof.
move => t1 x0.
have h : (t%:E <= 1)%E by rewrite lee_fin.
by move: (lee_wpmul2r x0 h); rewrite mul1e.
Qed.

Local Lemma rescale_cost (A : unary_observable) (d : unary_state) (small : R) :
  admissible (unary_embed A) -> state_wf d -> 0 <= small -> small < mass d ->
  (0 <= unary_expect (unary_embed A) d)%E ->
  exists h, state_wf h /\ state_le h d /\ mass h = small /\
    (unary_expect (unary_embed A) h <= unary_expect (unary_embed A) d)%E.
Proof.
move => aa wd s0 sd cost0.
pose t := small / mass d.
have [t0 [t1 mt]] := mass_ratio s0 sd.
have tbound : t * mass d <= 1 :=
  eq_ind_r (fun x : R => x <= 1) (le_trans (ltW sd) wd.2.2) mt.
exists (scale_state t d).
split; first exact: (scale_state_wf t0 wd tbound).
split; first exact: (scale_down wd t1).
split.
- exact (eq_trans (@raw_mass_scale S Hq t d t0 wd.1 wd.2.1) mt).
- rewrite /unary_expect (expect_state_scale t0 aa wd).
  exact: scale_nonnegative_upper t1 cost0.
Qed.

Lemma split_lift_statement :
  forall A1 A2 B1 B2 c1 c2,
  unary_cost_bound A1 c1 B1 -> unary_cost_bound A2 c2 B2 ->
  split_mass_condition c1 c2 B1 B2 ->
  valid_partial (split A1 A2) c1 c2 (split B1 B2).
Proof.
move => A1 A2 B1 B2 c d [a1 [b1 H1]] [a2 [b2 H2]] larger.
have wa := (split_signed_pairing a1 a2).1.
apply/(proj2 (@split_submarginal_characterization_statement (split A1 A2) c d B1 B2 wa b1 b2)).
move => g ng.
pose l := run c (left g).
pose r := run d (right g).
have [nl nr] := normalized_marginals ng.
have wl : state_wf l := run_preserves_state_statement c nl.1.
have wr : state_wf r := run_preserves_state_statement d nr.1.
pose x := unary_expect (unary_embed B1) l.
pose y := unary_expect (unary_embed B2) r.
have paid : (x + y <= expect (split A1 A2) g)%E.
  rewrite ((split_signed_pairing a1 a2).2 _ ng.1).
  exact: leeD (H1 _ nl) (H2 _ nr).
have [signl signr] := larger g ng.
change (exists l' r' : unary_state, state_wf l' /\ state_wf r' /\
  state_le l' l /\ state_le r' r /\ mass l' = mass r' /\
  mass l + mass r <= 1 + mass l' /\
  (unary_expect (unary_embed B1) l' + unary_expect (unary_embed B2) r' <=
   expect (split A1 A2) g)%E).
case: (ltgtP (mass l) (mass r)) => [lr | rl | eq].
- have [r' [wr' [dr [eqm cmp]]]] := rescale_cost b2 wr (raw_mass_ge0 wl) lr (signr lr).
  exists l, r'; split; first exact: wl.
  split; first exact: wr'.
  split; first by move => s.
  split; first exact: dr.
  split; first exact: esym eqm.
  split; first by rewrite [1 + mass l]addrC lerD2l; exact: wr.2.2.
  exact: (le_trans (leeD (lexx _) cmp) paid).
- have [l' [wl' [dl [eqm cmp]]]] := rescale_cost b1 wl (raw_mass_ge0 wr) rl (signl rl).
  exists l', r; split; first exact: wl'.
  split; first exact: wr.
  split; first exact: dl.
  split; first by move => s.
  split; first exact: eqm.
  split; first by rewrite eqm lerD2r; exact: wl.2.2.
  exact: (le_trans (leeD cmp (lexx _)) paid).
- exists l, r; split; first exact: wl.
  split; first exact: wr.
  split; first by move => s.
  split; first by move => s.
  split; first exact: eq.
  split; last exact: paid.
  by rewrite [1 + mass l]addrC lerD2l; exact: wr.2.2.
Qed.

(* Weakest preconditions for split assertions *)

Local Lemma unary_adjoint c B :
  admissible (unary_embed B) -> unary_wp_integrable c B ->
  admissible (unary_embed (wp c B)) /\ forall d, state_wf d ->
  unary_expect (unary_embed (wp c B)) d = unary_expect (unary_embed B) (run c d).
Proof.
exact: (@signed_matrix_wp_pair S S Hq (denote c) B).
Qed.

Lemma split_wp_statement :
  forall B1 B2 c1 c2,
  admissible (unary_embed B1) -> admissible (unary_embed B2) ->
  unary_wp_integrable c1 B1 -> unary_wp_integrable c2 B2 ->
  split_mass_condition c1 c2 B1 B2 ->
  valid_partial (split_wp c1 c2 B1 B2) c1 c2 (split B1 B2).
Proof.
move => B1 B2 c1 c2 a1 a2 i1 i2 sign.
have [p1 e1] := unary_adjoint a1 i1.
have [p2 e2] := unary_adjoint a2 i2.
apply: (@split_lift_statement (wp c1 B1) (wp c2 B2) B1 B2 c1 c2 _ _ sign).
- split; first exact: p1.
  split; first exact: a1.
  by move => d nd; rewrite (e1 d nd.1).
- split; first exact: p2.
  split; first exact: a2.
  by move => d nd; rewrite (e2 d nd.1).
Qed.

Local Lemma admissible_nonpositive_bounded (A : unary_observable) :
  admissible (unary_embed A) -> nonpositive_observable A -> unary_bounded A.
Proof.
move => [aw [m hm]] nonpos.
split.
- move => i; split; last by [].
  exact: aw i.
- exists `|m|; split; first exact: normr_ge0.
  move => i; split.
  + have lm : - `|m| <= m := lerNnormlW (lexx `|m|).
    have lower := (lower_bound_weaken lm hm) i.
    by move: lower; rewrite /block_lower_bound /compressed /domain /finite_part /unary_embed /assertion.embed /block_embed /= !comp_lfun1l !comp_lfun1r rmorphN scaleNr.
  + apply: le_trans (nonpos i) _.
    have up := @scalar_identity_mono Hq 0 `|m| (normr_ge0 m).
    by move: up; rewrite rmorph0 scale0r.
Qed.

Local Lemma opposite_total_left c d (g h : joint_state) :
  normalized g -> ast d -> partial_witness c d g h ->
  left h = run c (left g).
Proof.
move => ng astR pw.
have wl := (marginals_wf_statement pw.2.2.2.1).1.
have ld := pw.2.2.2.2.2.2.1.
have ed : mass (run d (right g)) = 1 := (run_normalized astR (normalized_marginals ng).2).2.
have em : mass (left h) = mass h := (marginals_mass_statement pw.2.2.2.1).1.
have hh : mass (run c (left g)) + mass (run d (right g)) <= 1 + mass h :=
  pw.2.2.2.2.2.2.2.2.
have better : mass (run c (left g)) <= mass (left h).
  move: hh; by rewrite ed -em [mass (run c (left g)) + 1]addrC lerD2l.
apply: (state_le_mass_eq wl pw.2.1 ld).
apply: le_anti; apply/andP.
exact: conj (state_le_mass wl pw.2.1 ld) better.
Qed.

Local Lemma opposite_total_right c d (g h : joint_state) :
  normalized g -> ast c -> partial_witness c d g h ->
  right h = run d (right g).
Proof.
move => ng astL pw.
have wr := (marginals_wf_statement pw.2.2.2.1).2.
have rd := pw.2.2.2.2.2.2.2.1.
have ec : mass (run c (left g)) = 1 := (run_normalized astL (normalized_marginals ng).1).2.
have em : mass (right h) = mass h := (marginals_mass_statement pw.2.2.2.1).2.
have hh : mass (run c (left g)) + mass (run d (right g)) <= 1 + mass h :=
  pw.2.2.2.2.2.2.2.2.
have better : mass (run d (right g)) <= mass (right h).
  move: hh; by rewrite ec -em lerD2l.
apply: (state_le_mass_eq wr pw.2.2.1 rd).
apply: le_anti; apply/andP.
exact: conj (state_le_mass wr pw.2.2.1 rd) better.
Qed.

(* Each potentially deficient output marginal can discard PSD cost. A
   trace-preserving opposite endpoint forces this marginal to be exact. *)
Lemma split_characterization_statement :
  forall P c1 c2 B1 B2,
  admissible P -> admissible (unary_embed B1) -> admissible (unary_embed B2) ->
  unary_wp_integrable c1 B1 -> unary_wp_integrable c2 B2 ->
  split_mass_condition c1 c2 B1 B2 ->
  (ast c2 \/ nonpositive_observable B1) ->
  (ast c1 \/ nonpositive_observable B2) ->
  (valid_partial P c1 c2 (split B1 B2) <-> le (split_wp c1 c2 B1 B2) P).
Proof.
move => P c d A B ap aa ab ai bi sign needL needR.
have [apost pairing] := split_signed_pairing aa ab.
have [aw1 ew1] := unary_adjoint aa ai.
have [aw2 ew2] := unary_adjoint ab bi.
have [apre wppair] := split_signed_pairing aw1 aw2.
split.
- move => [_ [_ valid]].
  apply/(proj2 (expect_separates_statement apre ap)) => g wg mg.
  have ng : normalized g := conj wg mg.
  have [h [pw cmp]] := valid g ng.
  have [wl wr] := marginals_wf_statement wg.
  have [vl vr] := marginals_wf_statement pw.2.2.2.1.
  have leftcmp :
    (unary_expect (unary_embed A) (run c (left g)) <= unary_expect (unary_embed A) (left h))%E.
    case: needL => [ac | nonpos].
    + by rewrite (opposite_total_left ng ac pw).
    + exact: (nonpositive_expect_state_order (admissible_nonpositive_bounded aa nonpos)
        nonpos vl pw.2.1 pw.2.2.2.2.2.2.1).
  have rightcmp :
    (unary_expect (unary_embed B) (run d (right g)) <= unary_expect (unary_embed B) (right h))%E.
    case: needR => [ad | nonpos].
    + by rewrite (opposite_total_right ng ad pw).
    + exact: (nonpositive_expect_state_order (admissible_nonpositive_bounded ab nonpos)
        nonpos vr pw.2.2.1 pw.2.2.2.2.2.2.2.1).
  change (expect (split_wp c d A B) g <= expect P g)%E.
  rewrite (wppair _ wg) (ew1 _ wl) (ew2 _ wr).
  apply: (le_trans (leeD leftcmp rightcmp)).
  by rewrite -(pairing _ pw.2.2.2.1).
- move => ent.
  have [_ [_ valid]] := @split_wp_statement A B c d aa ab ai bi sign.
  split; first exact: ap.
  split; first exact: apost.
  move => g ng; have [h [pw cmp]] := valid g ng.
  exists h; split; first exact: pw.
  exact: (le_trans cmp (expect_mono_statement apre ap ng.1 ent)).
Qed.

(* Measurement weakest preconditions *)

Section OutcomeAgreement.
Context {O : finType}.
Variable (M N : O -> semantics.kernel).
Variables (c d : command).
Local Notation BM := (fun o => wp c (outcome_effect M o)).
Local Notation BN := (fun o => wp d (outcome_effect N o)).

Lemma outcome_effect_bounded (E : O -> semantics.kernel) o : unary_bounded (outcome_effect E o).
Proof.
have eqwp : outcome_effect E o = (fun s => (semantics.wp (E o) semantic_top s : 'End(Hq))).
  by apply/funext => s; rewrite /outcome_effect wpE.
rewrite eqwp.
exact: (effect_cost (fun s => is_obslf (semantics.wp (E o) semantic_top s))).2.
Qed.

Lemma observe_run_effect (E : O -> semantics.kernel) o (k : command) (u : unary_state) :
  state_wf u -> unary_expect (unary_embed (wp k (outcome_effect E o))) u =
    (mass (apply_kernel (E o) (run k u)))%:E.
Proof.
move => wf.
rewrite (wp_duality_statement k (outcome_effect_bounded E o) wf).
pose z := state_of_wf (run_preserves_state_statement k wf).
have h := @kernel_mass_wp S S Hq (E o) z.
have bound := @legacy_expect_statement S Hq (semantics.wp (E o) semantic_top) z.
have hw : unary_embed (outcome_effect E o) =
    assertion.effect (semantics.wp (E o) semantic_top).
  by apply/funext => s; rewrite /unary_embed /outcome_effect /assertion.effect /assertion.embed wpE.
rewrite /unary_expect hw.
change (assertion.expect (assertion.effect (semantics.wp (E o) semantic_top)) z =
  (Re (cqstate.mass (apply (E o) z)))%:E).
by rewrite bound h.
Qed.

Local Lemma negated_observable_bounded (A : unary_observable) :
  unary_bounded A -> unary_bounded (fun s => - A s).
Proof.
move => ba.
have h := @affine_observable_bounded S Hq A 0 ba.
have same : (fun s : S => (0 : R)%:C *: (\1 : 'End(Hq)) - A s) = (fun s => - A s).
  by apply/funext => s; rewrite rmorph0 scale0r sub0r.
exact (eq_rect _ (fun X => bounded (assertion.embed X)) h _ same).
Qed.

Lemma split_observation_difference o (g : joint_state) :
  state_wf g ->
  expect (split (BM o) (fun s => - BN o s)) g =
  ((mass (apply_kernel (M o) (run c (left g))) -
    mass (apply_kernel (N o) (run d (right g))))%:E)%E.
Proof.
move => wf.
have [wl wr] := marginals_wf_statement wf.
have l := wp_bounded_statement c (outcome_effect_bounded M o).
have r := wp_bounded_statement d (outcome_effect_bounded N o).
have nr := negated_observable_bounded r.
rewrite (split_pairing_statement l nr wf).
rewrite (observe_run_effect M o c wl).
have neg :
    unary_expect (unary_embed (fun s => - BN o s)) (right g) =
    (- mass (apply_kernel (N o) (run d (right g))))%:E.
  rewrite /unary_expect (bounded_expect_statement nr wr).
  have h := observe_run_effect N o d wr.
  rewrite /unary_expect (bounded_expect_statement r wr) in h.
  rewrite /unary_embed in h *.
  under eq_sum do rewrite comp_lfunNl linearN.
  have sm := bounded_trace_summable r wr.1 wr.2.1.
  change ((Re (sum (- Summable.build sm)))%:E =
    (- mass (apply_kernel (N o) (run d (right g))))%:E).
  rewrite summable_sumN raddfN.
  exact (congr1 (fun x : R => (- x)%:E) (EFin_inj h)).
by rewrite neg -EFinD.
Qed.

Lemma measurement_agreement_wp_instance :
  (forall d0 e0, normalized d0 -> normalized e0 ->
    measurement_agreement M N (run c d0) (run d e0)) <->
  forall o st, split_raw (BM o) (fun s => - BN o s) st = 0.
Proof.
split.
- move => eqm o.
  pose Z := split (BM o) (fun s => - BN o s).
  have bl := wp_bounded_statement c (outcome_effect_bounded M o).
  have br := wp_bounded_statement d (outcome_effect_bounded N o).
  have bn := negated_observable_bounded br.
  have ad := admissible_bounded_statement (bounded_split bl bn).
  have az := admissible_nonnegative_statement zero_nonnegative.
  have obs g : normalized g -> assertion.expect Z g = 0%E.
    move => ng.
    have [nl nr] := normalized_marginals ng.
    have h : mass (apply_kernel (M o) (run c (left g))) =
        mass (apply_kernel (N o) (run d (right g))) := eqm _ _ nl nr o.
    change (expect Z g = 0%E).
    by rewrite /Z (split_observation_difference o ng.1) h subrr.
  have le1 : le Z zero.
    apply/(proj2 (expect_separates_statement ad az)) => g wg mg.
    by rewrite zero_expect // (obs _ (conj wg mg)).
  have le2 : le zero Z.
    apply/(proj2 (expect_separates_statement az ad)) => g wg mg.
    by rewrite zero_expect // (obs _ (conj wg mg)).
  move => st.
  apply: le_anti.
  apply/andP; split.
  + move: (le1 st).2.
    by rewrite /Z /split /embed /assertion.embed /zero /block_zero
      /block_embed /compressed /domain /finite_part /= !comp_lfun1l !comp_lfun1r.
  + move: (le2 st).2.
    by rewrite /Z /split /embed /assertion.embed /zero /block_zero
      /block_embed /compressed /domain /finite_part /= !comp_lfun1l !comp_lfun1r.
- move => same u v nu nv o.
  have [g ec] := (proj2 (exact_exists_statement nu.1 nv.1)) (eq_trans nu.2 (esym nv.2)).
  have raw : split (BM o) (fun s => - BN o s) = zero.
    by apply/funext => st; rewrite /split /embed /assertion.embed same.
  have compare := split_observation_difference o ec.2.2.1.
  rewrite raw /expect (zero_expect ec.2.2.1)
    /left /right ec.2.2.2.1 ec.2.2.2.2 in compare.
  by move/eqP : (EFin_inj (esym compare)); rewrite subr_eq0 => /eqP.
Qed.
End OutcomeAgreement.

Lemma measurement_agreement_wp_statement :
  forall (O : finType)
    (M N : O -> kernel) c1 c2,
  (forall d e, normalized d -> normalized e ->
     measurement_agreement M N (run c1 d) (run c2 e)) <->
  forall o st, split_raw (wp c1 (outcome_effect M o))
    (fun s => - wp c2 (outcome_effect N o) s) st = 0.
Proof. move => O M N c d; exact (@measurement_agreement_wp_instance O M N c d). Qed.

Lemma primary_lics25_partial_case_left_from_finite :
  (forall (O : finType)
    (G : side_condition) (P Q : assertion) (A : O -> assertion)
    (b1 b2 : O -> command) c1 c2,
  admissible P -> admissible Q ->
  (forall i, valid_partial (A i) (b1 i) (b2 i) Q) ->
  (forall g, normalized g -> G g -> expect P g <> +oo%E ->
    exists u : O -> joint_state,
      (forall i, state_wf (u i)) /\
      (\sum_i mass (u i) <= 1) /\
      sum_unary (fun i => run (b1 i) (left (u i))) = run c1 (left g) /\
      sum_unary (fun i => run (b2 i) (right (u i))) = run c2 (right g) /\
      (\sum_i expect (A i) (u i) <= expect P g)%E) ->
  partial_under G P c1 c2 Q) -> (forall (O : finType)
  (M : O -> kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  (complete_instrument M -> case_realizes c M body ->
  admissible P -> admissible Q ->
  (forall o, valid_partial (A o) (body o) d Q) ->
  (forall g, normalized g -> expect P g <> +oo%E ->
    (\sum_o expect (A o) (lift_left (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q)).
Proof.
move => finite O M body c d P Q A complete realizes ap aq branches budget.
have v := @finite O true_side P Q A (body) (fun _ => d) c d ap aq branches.
have rules : partial_under true_side P c d Q.
  apply: v => g ng _ finite_pre.
  pose mid o := lift_left (M o) g.
  have wf o : state_wf (mid o) := lift_left_wf (M o) ng.1.
  have idle := @instrument_left_idle O M complete g ng.1.
  have mass_mid : (\sum_o mass (mid o)) = 1.
    have eq : (\sum_o mass (mid o)) = \sum_o mass (right (mid o)).
      by apply: eq_bigr => o _; exact: (esym (marginals_mass_statement (wf o)).2).
    rewrite eq -(raw_mass_finite (fun o => (marginals_wf_statement (wf o)).2.2.1)) idle.
    by rewrite (marginals_mass_statement ng.1).2 ng.2.
  exists mid; split; first exact: wf.
  split; first by rewrite mass_mid.
  split.
  - rewrite (realizes _ (marginals_wf_statement ng.1).1).
    apply/funext => s; apply: eq_bigr => o _.
    by rewrite /mid (@lift_left_marginal (M o) g ng.1).
  - split.
  + rewrite /sum_unary -(run_finite d (fun o => (marginals_wf_statement (wf o)).2)) idle.
    by [].
  + exact: budget g ng finite_pre.
have [_ [_ valid]] := rules.
exact: (conj ap (conj aq (fun g ng => valid g ng I))).
Qed.

Lemma primary_lics25_partial_case_right_from_finite :
  (forall (O : finType)
    (G : side_condition) (P Q : assertion) (A : O -> assertion)
    (b1 b2 : O -> command) c1 c2,
  admissible P -> admissible Q ->
  (forall i, valid_partial (A i) (b1 i) (b2 i) Q) ->
  (forall g, normalized g -> G g -> expect P g <> +oo%E ->
    exists u : O -> joint_state,
      (forall i, state_wf (u i)) /\
      (\sum_i mass (u i) <= 1) /\
      sum_unary (fun i => run (b1 i) (left (u i))) = run c1 (left g) /\
      sum_unary (fun i => run (b2 i) (right (u i))) = run c2 (right g) /\
      (\sum_i expect (A i) (u i) <= expect P g)%E) ->
  partial_under G P c1 c2 Q) -> (forall (O : finType)
  (M : O -> kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  (complete_instrument M -> case_realizes d M body ->
  admissible P -> admissible Q ->
  (forall o, valid_partial (A o) c (body o) Q) ->
  (forall g, normalized g -> expect P g <> +oo%E ->
    (\sum_o expect (A o) (lift_right (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q)).
Proof.
move => finite O M body c d P Q A complete realizes ap aq branches budget.
have v := @finite O true_side P Q A (fun _ => c) (body) c d ap aq branches.
have rules : partial_under true_side P c d Q.
  apply: v => g ng _ finite_pre.
  pose mid o := lift_right (M o) g.
  have wf o : state_wf (mid o) := lift_right_wf (M o) ng.1.
  have idle := @instrument_right_idle O M complete g ng.1.
  have mass_mid : (\sum_o mass (mid o)) = 1.
    have eq : (\sum_o mass (mid o)) = \sum_o mass (left (mid o)).
      by apply: eq_bigr => o _; exact: (esym (marginals_mass_statement (wf o)).1).
    rewrite eq -(raw_mass_finite (fun o => (marginals_wf_statement (wf o)).1.2.1)) idle.
    by rewrite (marginals_mass_statement ng.1).1 ng.2.
  exists mid; split; first exact: wf.
  split; first by rewrite mass_mid.
  split.
  - rewrite /sum_unary -(run_finite c (fun o => (marginals_wf_statement (wf o)).1)) idle.
    by [].
  - split.
  + rewrite (realizes _ (marginals_wf_statement ng.1).2).
    apply/funext => s; apply: eq_bigr => o _.
    by rewrite /mid (@lift_right_marginal (M o) g ng.1).
  + exact: budget g ng finite_pre.
have [_ [_ valid]] := rules.
exact: (conj ap (conj aq (fun g ng => valid g ng I))).
Qed.

Lemma primary_lics25_partial_case_coupled_from_finite :
  (forall (O : finType)
    (G : side_condition) (P Q : assertion) (A : O -> assertion)
    (b1 b2 : O -> command) c1 c2,
  admissible P -> admissible Q ->
  (forall i, valid_partial (A i) (b1 i) (b2 i) Q) ->
  (forall g, normalized g -> G g -> expect P g <> +oo%E ->
    exists u : O -> joint_state,
      (forall i, state_wf (u i)) /\
      (\sum_i mass (u i) <= 1) /\
      sum_unary (fun i => run (b1 i) (left (u i))) = run c1 (left g) /\
      sum_unary (fun i => run (b2 i) (right (u i))) = run c2 (right g) /\
      (\sum_i expect (A i) (u i) <= expect P g)%E) ->
  partial_under G P c1 c2 Q) -> (forall (O : finType) G
  (M N : O -> kernel) (b1 b2 : O -> command) c1 c2 P Q A,
  (complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  admissible P -> admissible Q ->
  cost_measurement_property G M N P A ->
  (forall o, valid_partial (A o) (b1 o) (b2 o) Q) -> partial_under G P c1 c2 Q)).
Proof.
move => finite O G M N b1 b2 c1 c2 P Q A cm cn rc1 rc2 ap aq meas branches.
apply: (@finite O G P Q A b1 b2 c1 c2 ap aq branches).
move => g ng gg fin; have [u [hu cost]] := meas g ng gg fin.
have wf o := (hu o).2.2.1.
have [wl wr] := marginals_wf_statement ng.1.
have mu : \sum_o mass (u o) = 1.
  have em o : mass (u o) = mass (apply_kernel (M o) (left g))
    by rewrite -(marginals_mass_statement (wf o)).1 (hu o).2.2.2.1.
  under eq_bigr do rewrite em.
  rewrite -(raw_mass_finite (fun o => (hu o).1.2.1)).
  have hm := cm _ wl.
  by rewrite hm (marginals_mass_statement ng.1).1 ng.2.
exists u; split; first exact: wf.
split; first by rewrite mu.
split.
- rewrite (rc1 _ wl); apply/funext => st; apply: eq_bigr => o _.
  by rewrite /left (hu o).2.2.2.1.
- split; last exact: cost.
  rewrite (rc2 _ wr); apply/funext => st; apply: eq_bigr => o _.
  by rewrite /right (hu o).2.2.2.2.
Qed.

Lemma admissible_from_guard_cover (a b : S * S -> bool) (P : assertion) :
  (forall st, a st || b st) ->
  admissible (guard a P) -> admissible (guard b P) -> admissible P.
Proof.
move => cover [wa [ma la]] [wb [mb lb]].
split.
- move => st; have := cover st.
  case ea : (a st) => /=.
  + by move => _; have := wa st; rewrite /guard ea.
  + move => eb; move: (wb st); by rewrite /guard eb.
- exists (Num.min ma mb) => st.
  suff la' : lower_bound (guard a P) (Num.min ma mb).
    suff lb' : lower_bound (guard b P) (Num.min ma mb).
      have := cover st; case ea : (a st) => /=.
      + by move => _; have := la' st; rewrite /guard ea.
      + move => eb; move: (lb' st); by rewrite /guard eb.
    apply: lower_bound_weaken lb.
    by rewrite ge_min lexx orbT.
  apply: lower_bound_weaken la.
  by rewrite ge_min lexx.
Qed.

Lemma conditional_left_statement :
  forall b ct cf d P Q,
  valid_partial (guard (fun st => eval b st.1) P) ct d Q ->
  valid_partial (guard (fun st => ~~ eval b st.1) P) cf d Q ->
  valid_partial P (Conditional b ct cf) d Q.
Proof.
move => b ct cf d P Q vt vf.
pose bt := fun st : S * S => esem b st.1.
have ap : admissible P.
  apply: (@admissible_from_guard_cover bt (fun st => ~~ bt st) P _ vt.1 vf.1).
  by move => st; rewrite orbN.
have aq := vt.2.1.
split; first exact: ap.
split; first exact: aq.
move => g ng.
pose gt := coupling.mask bt g.
pose gf := coupling.mask (fun st => ~~ bt st) g.
have wt : state_wf gt := @restrict_wf _ Hjoint bt g ng.1.
have wf : state_wf gf := @restrict_wf _ Hjoint (fun st => ~~ bt st) g ng.1.
have [ot [et kt]] := valid_partial_substate vt wt.
have [of_ [ef kf]] := valid_partial_substate vf wf.
have wot := et.2.2.2.1.
have wof := ef.2.2.2.1.
have eg : (fun st => gt st + gf st) = g := restrict_complement bt g.
have [mgl mgr] := @marginals_add S S Hq Hq gt gf wt.2.1 wf.2.1.
have [wlg wrg] := @marginals_wf_statement S S Hq Hq g ng.1.
have [wlt wrt] := @marginals_wf_statement S S Hq Hq gt wt.
have [wlf wrf] := @marginals_wf_statement S S Hq Hq gf wf.
have el : run (Conditional b ct cf) (left g) =
    (fun s => run ct (left gt) s + run cf (left gf) s).
  rewrite (@run_conditional b ct cf _ wlg) /gt /gf /bt !left_restrict.
  by rewrite (@left_restrict (fun s => ~~ esem b s) g).
have er : run d (right g) = (fun s => run d (right gt) s + run d (right gf) s).
  have egR : right g = (fun s => right gt s + right gf s) by rewrite -eg /right mgr.
  by rewrite egR (@run_add d _ _ wrt wrf).
have wcl := run_preserves_state_statement (Conditional b ct cf) wlg.
have wcr := run_preserves_state_statement d wrg.
exists (fun st => ot st + of_ st); split.
- rewrite /partial_witness el er.
  have he := @partial_add S S Hq Hq _ _ _ _ _ _ _ _ et ef.
  rewrite el in wcl; rewrite er in wcr.
  have hm : mass gt + mass gf = 1 by rewrite -(raw_mass_add wt.2.1 wf.2.1) eg; exact: ng.2.
  by rewrite -hm; exact: he wcl wcr.
- have st i : bt i = false -> gt i = 0 by move => hi; rewrite /gt /coupling.mask hi.
  have sf i : (~~ bt i) = false -> gf i = 0 by move => hi; rewrite /gf /coupling.mask hi.
  move: kt kf; rewrite /expect.
  rewrite (@guard_expect_statement _ Hjoint bt P gt ap wt st)
    (@guard_expect_statement _ Hjoint (fun st => ~~ bt st) P gf ap wf sf) => kt kf.
  rewrite /expect (expect_add_state aq wot.1 wof.1 wot.2.1 wof.2.1)
    -eg (expect_add_state ap wt.1 wf.1 wt.2.1 wf.2.1).
  exact: leeD kt kf.
Qed.

Lemma conditional_right_statement :
  forall b ct cf c P Q,
  valid_partial (guard (fun st => eval b st.2) P) c ct Q ->
  valid_partial (guard (fun st => ~~ eval b st.2) P) c cf Q ->
  valid_partial P c (Conditional b ct cf) Q.
Proof.
move => b ct cf d P Q vt vf.
pose bt := fun st : S * S => esem b st.2.
have ap : admissible P.
  apply: (@admissible_from_guard_cover bt (fun st => ~~ bt st) P _ vt.1 vf.1).
  by move => st; rewrite orbN.
have aq := vt.2.1.
split; first exact: ap.
split; first exact: aq.
move => g ng.
pose gt := coupling.mask bt g.
pose gf := coupling.mask (fun st => ~~ bt st) g.
have wt : state_wf gt := @restrict_wf _ Hjoint bt g ng.1.
have wf : state_wf gf := @restrict_wf _ Hjoint (fun st => ~~ bt st) g ng.1.
have [ot [et kt]] := valid_partial_substate vt wt.
have [of_ [ef kf]] := valid_partial_substate vf wf.
have wot := et.2.2.2.1.
have wof := ef.2.2.2.1.
have eg : (fun st => gt st + gf st) = g := restrict_complement bt g.
have [mgl mgr] := @marginals_add S S Hq Hq gt gf wt.2.1 wf.2.1.
have [wlg wrg] := @marginals_wf_statement S S Hq Hq g ng.1.
have [wlt wrt] := @marginals_wf_statement S S Hq Hq gt wt.
have [wlf wrf] := @marginals_wf_statement S S Hq Hq gf wf.
have er : run (Conditional b ct cf) (right g) =
    (fun s => run ct (right gt) s + run cf (right gf) s).
  rewrite (@run_conditional b ct cf _ wrg) /gt /gf /bt !right_restrict.
  by rewrite (@right_restrict (fun s => ~~ esem b s) g).
have el : run d (left g) = (fun s => run d (left gt) s + run d (left gf) s).
  have egL : left g = (fun s => left gt s + left gf s) by rewrite -eg /left mgl.
  by rewrite egL (@run_add d _ _ wlt wlf).
have wcl := run_preserves_state_statement d wlg.
have wcr := run_preserves_state_statement (Conditional b ct cf) wrg.
exists (fun st => ot st + of_ st); split.
- rewrite /partial_witness el er.
  have he := @partial_add S S Hq Hq _ _ _ _ _ _ _ _ et ef.
  rewrite el in wcl; rewrite er in wcr.
  have hm : mass gt + mass gf = 1 by rewrite -(raw_mass_add wt.2.1 wf.2.1) eg; exact: ng.2.
  by rewrite -hm; exact: he wcl wcr.
- have st i : bt i = false -> gt i = 0 by move => hi; rewrite /gt /coupling.mask hi.
  have sf i : (~~ bt i) = false -> gf i = 0 by move => hi; rewrite /gf /coupling.mask hi.
  move: kt kf; rewrite /expect.
  rewrite (@guard_expect_statement _ Hjoint bt P gt ap wt st)
    (@guard_expect_statement _ Hjoint (fun st => ~~ bt st) P gf ap wf sf) => kt kf.
  rewrite /expect (expect_add_state aq wot.1 wof.1 wot.2.1 wof.2.1)
    -eg (expect_add_state ap wt.1 wf.1 wt.2.1 wf.2.1).
  exact: leeD kt kf.
Qed.

Lemma false_guard_partial (P Q : assertion) c d :
  admissible (guard (fun _ => false) P) -> admissible Q ->
  valid_partial (guard (fun _ => false) P) c d Q.
Proof.
move => ap aq; split => //; split => // g ng.
exists (joint_run c d g); split; first exact: joint_run_partial_witness ng.
have inf : expect (guard (fun _ => false) P) g = +oo%E.
  case: (eqVneq (expect (guard (fun _ => false) P) g) +oo%E) => // /eqP finite.
  have hs := @guard_finite_support_statement _ Hjoint (fun _ => false)
    (guard (fun _ => false) P) g ap ng.1.
  have same : guard (fun _ => false) (guard (fun _ => false) P) = guard (fun _ => false) P by [].
  rewrite same in hs.
  have gz : g = (fun _ => 0) by apply/funext => st; exact: hs finite st erefl.
  have bad := ng.2.
  by rewrite gz mass_zero_state in bad; move/eqP : bad; rewrite eq_sym oner_eq0.
by rewrite inf leey.
Qed.

Lemma conditional_four_way_statement :
  forall b1 b2 ct1 cf1 ct2 cf2 P Q,
  (forall i j, valid_partial (guard (branch_guard b1 b2 i j) P) (choose_branch i ct1 cf1) (choose_branch j ct2 cf2) Q) ->
  valid_partial P (Conditional b1 ct1 cf1) (Conditional b2 ct2 cf2) Q.
Proof.
move => b1 b2 ct1 cf1 ct2 cf2 P Q rules.
apply: (@conditional_left_statement b1 ct1 cf1 (Conditional b2 ct2 cf2) P Q).
- apply: (@conditional_right_statement b2 ct2 cf2 ct1 (guard (fun st => esem b1 st.1) P) Q).
  + have e : guard (fun st => esem b2 st.2) (guard (fun st => esem b1 st.1) P) =
      guard (branch_guard b1 b2 true true) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules true true.
  + have e : guard (fun st => ~~esem b2 st.2) (guard (fun st => esem b1 st.1) P) =
      guard (branch_guard b1 b2 true false) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules true false.
- apply: (@conditional_right_statement b2 ct2 cf2 cf1 (guard (fun st => ~~esem b1 st.1) P) Q).
  + have e : guard (fun st => esem b2 st.2) (guard (fun st => ~~esem b1 st.1) P) =
      guard (branch_guard b1 b2 false true) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules false true.
  + have e : guard (fun st => ~~esem b2 st.2) (guard (fun st => ~~esem b1 st.1) P) =
      guard (branch_guard b1 b2 false false) P.
      apply/funext => st;
      rewrite /guard /branch_guard /=.
      by case: (esem b1 st.1);
      case: (esem b2 st.2).
    rewrite e;
      exact: rules false false.
Qed.

Lemma conditional_sync_statement :
  forall b1 b2 ct1 cf1 ct2 cf2 P Q,
  valid_partial (guard (guards_active b1 b2) P) ct1 ct2 Q ->
  valid_partial (guard (guards_exit b1 b2) P) cf1 cf2 Q ->
  valid_partial (guard (LICS26.guards_agree b1 b2) P) (Conditional b1 ct1 cf1) (Conditional b2 ct2 cf2) Q.
Proof.
move => b1 b2 ct1 cf1 ct2 cf2 P Q vt vf.
have empty : admissible (guard (fun _ => false) P).
  have a := @guard_admissible_statement [the countType of (S * S)%type] Hjoint
    (fun _ => false) (guard (guards_active b1 b2) P) vt.1.
  exact a.
apply: (@conditional_four_way_statement b1 b2 ct1 cf1 ct2 cf2
  (guard (LICS26.guards_agree b1 b2) P) Q).
move => i j;
  case: i;
  case: j.
- have e : guard (branch_guard b1 b2 true true)
    (guard (LICS26.guards_agree b1 b2) P) = guard (guards_active b1 b2) P.
    apply/funext => st;
    rewrite /guard /branch_guard /LICS26.guards_agree /guards_active /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: vt.
- have e : guard (branch_guard b1 b2 true false)
    (guard (LICS26.guards_agree b1 b2) P) = guard (fun _ => false) P.
    apply/funext => st;
    rewrite /guard /branch_guard /LICS26.guards_agree /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e; exact: (@false_guard_partial P Q ct1 cf2 empty vt.2.1).
- have e : guard (branch_guard b1 b2 false true)
    (guard (LICS26.guards_agree b1 b2) P) = guard (fun _ => false) P.
    apply/funext => st;
    rewrite /guard /branch_guard /LICS26.guards_agree /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e; exact: (@false_guard_partial P Q cf1 ct2 empty vt.2.1).
- have e : guard (branch_guard b1 b2 false false)
    (guard (LICS26.guards_agree b1 b2) P) = guard (guards_exit b1 b2) P.
    apply/funext => st;
    rewrite /guard /branch_guard /LICS26.guards_agree /guards_exit /=.
    by case: (esem b1 st.1);
    case: (esem b2 st.2).
  rewrite e;
    exact: vf.
Qed.

Lemma expect_finite_signed_sum (O : finType) (I : countType) (H : chsType)
    (Q : assertion.assertion I H) (g : O -> I -> 'End(H)) :
  admissible Q -> (forall o, state_wf (g o)) ->
  (\sum_o mass (g o) <= 1) ->
  assertion.expect Q (fun i => \sum_o g o i) =
    (\sum_o assertion.expect Q (g o))%E.
Proof.
move => aq wf _.
pose f (s : seq O) i := \sum_(o <- s) g o i.
have aggregate (s : seq O) :
  (forall i, f s i \is psdlf) /\ summable (f s) /\
  assertion.expect Q (f s) = (\sum_(o <- s) assertion.expect Q (g o))%E.
  elim: s => [|o s [ps [ss eqs]]].
  - have f0 : f [::] = (fun _ => 0) by apply/funext => i; rewrite /f big_nil.
    rewrite f0 /f big_nil; split; first by move => i; exact: is_psdlf.
    split; first exact: summable_zero_subproof.
    exact: expect_zero_state.
  - have fo : f (o :: s) = (fun i => g o i + f s i).
      by apply/funext => i; rewrite /f big_cons.
    rewrite fo; split; first by move => i; exact: psdlfD ((wf o).1 i) (ps i).
    split; first exact: summable_funD (wf o).2.1 ss.
    by rewrite (expect_add_state aq (wf o).1 ps (wf o).2.1 ss) eqs big_cons.
exact: (aggregate (index_enum O)).2.2.
Qed.

(* Finite case assembly. The decomposition is checked before the branch
   judgments are applied. It may split an idle marginal across outcomes. *)
Lemma finite_case_statement :
  forall (O : finType)
    (G : side_condition) (P Q : assertion) (A : O -> assertion)
    (b1 b2 : O -> command) c1 c2,
  admissible P -> admissible Q ->
  (forall i, valid_partial (A i) (b1 i) (b2 i) Q) ->
  (forall g, normalized g -> G g -> expect P g <> +oo%E ->
    exists u : O -> joint_state,
      (forall i, state_wf (u i)) /\
      (\sum_i mass (u i) <= 1) /\
      sum_unary (fun i => run (b1 i) (left (u i))) = run c1 (left g) /\
      sum_unary (fun i => run (b2 i) (right (u i))) = run c2 (right g) /\
      (\sum_i expect (A i) (u i) <= expect P g)%E) ->
  partial_under G P c1 c2 Q.
Proof.
move => O G P Q A b1 b2 c d ap aq branches decomp.
split; first exact: ap.
split; first exact: aq.
move => g ng gg.
case: (eqVneq (expect P g) +oo%E) => [inf | fin].
  exists (joint_run c d g); split; first exact: joint_run_partial_witness ng.
  by rewrite inf leey.
have [u [wf [bnd [exl [exr cost]]]]] := decomp g ng gg (elimN eqP fin).
have exist_out i := valid_partial_substate (branches i) (wf i).
have [out outP] := choice exist_out.
pose d1 := fun i => run (b1 i) (left (u i)).
pose d2 := fun i => run (b2 i) (right (u i)).
have [wl wr] := marginals_wf_statement ng.1.
have wd : state_wf (fun s => \sum_i d1 i s).
  exact: (eq_ind_r state_wf (run_preserves_state_statement c wl) exl).
have we : state_wf (fun s => \sum_i d2 i s).
  exact: (eq_ind_r state_wf (run_preserves_state_statement d wr) exr).
have po i := (outP i).1.
have wo i := (po i).2.2.2.1.
have base := @finite_partial_budget O S S Hq Hq (fun i => mass (u i))
  d1 d2 out po wd we _ erefl.
have enlarged : partial_coupling 1 (run c (left g)) (run d (right g)) (fun st => \sum_i out i st).
  rewrite -exl -exr.
  apply: (partial_enlarge_budget base wd we ler01 wd.2.2 we.2.2).
  - by move => s.
  - by move => s.
  by rewrite !subrr add0r subr_ge0.
exists (fun st => \sum_i out i st); split; first exact: enlarged.
have mo : \sum_i mass (out i) <= 1.
  by rewrite -(raw_mass_finite (fun o => (wo o).2.1)); exact: enlarged.2.2.2.1.2.2.
rewrite /expect (expect_finite_signed_sum aq wo mo).
apply: (le_trans _ cost).
apply: lee_sum => i _.
exact: (outP i).2.
Qed.

Lemma primary_lics25_partial_case_left_statement :
  forall (O : finType)
  (M : O -> kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  (complete_instrument M -> case_realizes c M body ->
  admissible P -> admissible Q ->
  (forall o, valid_partial (A o) (body o) d Q) ->
  (forall g, normalized g -> expect P g <> +oo%E ->
    (\sum_o expect (A o) (lift_left (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q).
Proof. exact: (primary_lics25_partial_case_left_from_finite finite_case_statement). Qed.

Lemma primary_lics25_partial_case_right_statement :
  forall (O : finType)
  (M : O -> kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  (complete_instrument M -> case_realizes d M body ->
  admissible P -> admissible Q ->
  (forall o, valid_partial (A o) c (body o) Q) ->
  (forall g, normalized g -> expect P g <> +oo%E ->
    (\sum_o expect (A o) (lift_right (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q).
Proof. exact: (primary_lics25_partial_case_right_from_finite finite_case_statement). Qed.

Lemma primary_lics25_partial_case_coupled_statement :
  forall (O : finType) G
  (M N : O -> kernel) (b1 b2 : O -> command) c1 c2 P Q A,
  (complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  admissible P -> admissible Q ->
  cost_measurement_property G M N P A ->
  (forall o, valid_partial (A o) (b1 o) (b2 o) Q) -> partial_under G P c1 c2 Q).
Proof. exact: (primary_lics25_partial_case_coupled_from_finite finite_case_statement). Qed.

Lemma right_before_left (K L : kernel) (g : joint_state) (wg : state_wf g) :
  lift_left K (lift_right L g) = mid K L wg.
Proof.
pose first := product_kernel (@skip_sem S Hq) L.
pose second := product_kernel K (@skip_sem S Hq).
have comp : product_kernel K L = slet first second.
  apply/semtypeP => [[s t]]; apply/vdistrP => [[u v]].
  change (superop.tenso Hjoint Hjoint (K s u) (L t v) =
    sum (fun ij : (S * S)%type => second ij (u, v) :o first (s, t) ij)).
  rewrite (fin_supp_sum (S := [fset (s, v)]%fset)).
  - move => [i j]; rewrite in_fset1 xpair_eqE /first /second !product_kernelE !skip_semE /= (eq_sym v j).
    case: (i == s); case: (j == v) => // _.
    + by rewrite superop.tenso0 comp_so0l.
    + by rewrite superop.ten0so comp_so0r.
    + by rewrite superop.ten0so comp_so0r.
  - rewrite psum1 /first /second !product_kernelE !skip_semE /= !eqxx.
    by rewrite superop.tenso_comp comp_so1l comp_so1r.
rewrite /mid comp apply_sequence (lift_left_apply _ (lift_right_wf L wg)).
have eq_first : apply first (state_of_wf wg) = state_of_wf (lift_right_wf L wg).
  apply/vdistrP => st.
  exact: (esym (congr1 (fun h : joint_state => h st) (lift_right_apply L wg))).
by rewrite eq_first.
Qed.

Definition guard_kernel (b : bexpr) (i : bool) : semantics.kernel :=
  denote (if i then Conditional b Skip Abort else Conditional b Abort Skip).

Lemma guard_kernelE b i (d : unary_state) : state_wf d ->
  apply_kernel (guard_kernel b i) d = coupling.mask (fun s => esem b s == i) d.
Proof.
move => wd.
have mt := @restrict_wf S Hq (esem b) d wd.
have mf := @restrict_wf S Hq (fun s => ~~ esem b s) d wd.
case: i.
- change (run (Conditional b Skip Abort) d = coupling.mask (fun s => esem b s == true) d).
  rewrite (@run_conditional b Skip Abort d wd) (run_skip mt) program_run_abort.
  by apply/funext => s; rewrite addr0 /coupling.mask eqb_id.
- change (run (Conditional b Abort Skip) d = coupling.mask (fun s => esem b s == false) d).
  rewrite (@run_conditional b Abort Skip d wd) (run_skip mf) program_run_abort.
  by apply/funext => s; rewrite add0r /coupling.mask; case: (esem b s).
Qed.

Lemma guard_kernel_complete b : complete_instrument (guard_kernel b).
Proof.
move => d wd.
have h : sum_unary (fun i : bool => apply_kernel (guard_kernel b i) d) = d.
  apply/funext => s.
  rewrite /sum_unary big_bool /= !guard_kernelE // /coupling.mask eqb_id.
  by case: (esem b s); rewrite ?addr0 ?add0r.
by rewrite h.
Qed.

Lemma guard_cut_unroll b c n d : state_wf d ->
  unaryLoopCuts_cut (guard_kernel b) c n d = run (unroll b c n) d.
Proof.
elim: n d => [d wd | n ih d wd].
- exact: esym (program_run_abort d).
- rewrite (@run_unrollS b c n d wd).
  change ((fun s => exit (guard_kernel b) d s +
    unaryLoopCuts_cut (guard_kernel b) c n (unaryLoopCuts_next (guard_kernel b) c d) s) =
    (fun s => coupling.mask (fun u => ~~ esem b u) d s +
      run (unroll b c n) (run c (coupling.mask (esem b) d)) s)).
  rewrite (ih _ (@unaryLoopCuts_next_wf (guard_kernel b) c d wd)) /exit /unaryLoopCuts_next !guard_kernelE //.
  have et : (fun s : S => esem b s == true) = esem b by apply/funext => s; rewrite eqb_id.
  have ef : (fun s : S => esem b s == false) = (fun s => ~~ esem b s) by apply/funext => s; case: (esem b s).
  by rewrite et ef.
Qed.

Lemma guard_while_realizes b c : loop_realizes (While b c) (guard_kernel b) c.
Proof.
move => d wd.
pose M := guard_kernel b.
have cm := guard_kernel_complete b.
pose L := @limit M c cm d wd.
have hc := @output_cvg S Hq state_wf (@exit M) (@unaryLoopCuts_next M c)
  (fun _ h => h) (@unaryLoopCuts_next_wf M c) (@exit_wf M) (@mass_split M c cm) d wd.
have hr := @model_unroll_apply_cvg b c (state_of_wf wd).
have same n : (apply (@denote (unroll b c n)) (state_of_wf wd) : {summable S -> 'End(Hq)}) =
  (state_of_wf (@positiveExitLimits_cut_wf S Hq state_wf (@exit M) (@unaryLoopCuts_next M c)
    (fun _ h => h) (@unaryLoopCuts_next_wf M c) (@exit_wf M) (@mass_split M c cm) n d wd) : {summable S -> 'End(Hq)}).
  apply/summableP => s.
  change (run (unroll b c n) d s = unaryLoopCuts_cut M c n d s).
  by rewrite (guard_cut_unroll b c n wd).
have fsame := funext same.
rewrite fsame in hr.
have lim : (apply (@denote (While b c)) (state_of_wf wd) : {summable S -> 'End(Hq)}) =
    (L : {summable S -> 'End(Hq)}).
  exact: cvg_unique hr hc.
have hser := @output_series S Hq state_wf (@exit M) (@unaryLoopCuts_next M c)
  (fun _ h => h) (@unaryLoopCuts_next_wf M c) (@exit_wf M) (@mass_split M c cm) d wd.
have ss := @terms_summable S Hq state_wf (@exit M) (@unaryLoopCuts_next M c)
  (fun _ h => h) (@unaryLoopCuts_next_wf M c) (@exit_wf M) (@mass_split M c cm) d wd.
apply/funext => s.
move: (congr1 (fun f : {summable S -> 'End(Hq)} => f s) lim) => he.
change (run (While b c) d s = L s) in he.
rewrite he.
change ((L : {summable S -> 'End(Hq)}) s = loop_output M c d s).
rewrite /L /limit hser (sum_summableE s (summable_cvg (f := Summable.build ss))) /loop_output.
apply: eq_sum => i.
change (apply_kernel (M false) (iter i (@unaryLoopCuts_next M c) d) s =
  apply_kernel (M false) (live_state (M true) c i d) s).
by rewrite iter_live.
Qed.

Lemma instrument_live_wf M c n d : state_wf d -> state_wf (live_state (M true) c n d).
Proof.
move => wd; have ss := @unary_iter_wf M c n d wd.
by rewrite iter_live in ss.
Qed.

Lemma instrument_live_mass_decreases M c d : state_wf d ->
  nonincreasing_seq (fun n => mass (live_state (M true) c n d)).
Proof.
move => wd; apply/nonincreasing_seqP => n.
have wn := @instrument_live_wf M c n d wd.
change (mass (run c (apply_kernel (M true) (live_state (M true) c n d))) <= mass (live_state (M true) c n d)).
exact: le_trans (run_mass_le c (apply_kernel_wf (M true) wn)) (apply_mass_le (M true) wn).
Qed.

Lemma guard_active_live b c n d : state_wf d ->
  apply_kernel (guard_kernel b true) (live_state (guard_kernel b true) c n d) = active_at b c n d.
Proof.
move => wd; elim: n => [| n ih].
- by rewrite /= guard_kernelE //; apply/funext => s; rewrite /classical_guard /coupling.mask eqb_id.
- change (apply_kernel (guard_kernel b true)
    (run c (apply_kernel (guard_kernel b true) (live_state (guard_kernel b true) c n d))) =
    classical_guard b (run c (active_at b c n d))).
  have wn := @instrument_live_wf (guard_kernel b) c n d wd.
  rewrite (guard_kernelE b true (run_preserves_state_statement c (apply_kernel_wf (guard_kernel b true) wn))) ih.
  by apply/funext => s; rewrite /classical_guard /coupling.mask eqb_id.
Qed.

Lemma guard_decay b c d : vanishing_active_tail b c -> normalized d -> live_decay (guard_kernel b true) c d.
Proof.
move => tail nd eps k0 pe.
have [n hn] := tail d nd eps pe.
pose k := maxn n.+1 k0.
exists k; split; first exact: leq_maxr _ _.
have decrease := @instrument_live_mass_decreases (guard_kernel b) c d nd.1.
apply: (le_trans (decrease n.+1 k (leq_maxl _ _))).
have wn := @instrument_live_wf (guard_kernel b) c n d nd.1.
have mc := run_mass_le c (apply_kernel_wf (guard_kernel b true) wn).
apply/ltW; apply: (le_lt_trans mc).
by rewrite (guard_active_live b c n nd.1).
Qed.

Lemma instrument_exit_small M c d : complete_instrument M -> state_wf d ->
  forall eps k0, 0 < eps -> exists n, (k0 <= n)%N /\
  mass (apply_kernel (M false) (live_state (M true) c n d)) <= eps.
Proof.
move => cm wd eps k0 ep.
pose f n := mass (live_state (M true) c n d).
have inc := @instrument_live_mass_decreases M c d wd.
have lb : has_lbound (range f).
  exists 0 => x [n _ <- ]; exact: (raw_mass_ge0 (@instrument_live_wf M c n d wd)).
have cvg := nonincreasing_cvgn inc lb.
have cvgS : (fun n => f n.+1) @ \oo --> inf (f @` setT).
  by move: cvg; rewrite -cvg_shiftS.
have cvg0 : (fun n => f n - f n.+1) @ \oo --> 0.
  by rewrite -[X in _ --> X](subrr (inf (f @` setT))); exact: cvgB cvg cvgS.
have [k _ tail] := cvgr_lt 0 cvg0 eps ep.
pose n := maxn k k0.
exists n; split; first exact: leq_maxr _ _.
apply/ltW; apply: (le_lt_trans _ (tail n (leq_maxl _ _))).
change (mass (apply_kernel (M false) (live_state (M true) c n d)) <= f n - f n.+1).
rewrite lerBrDr.
exact (@mass_split M c cm _ (@instrument_live_wf M c n d wd)).
Qed.

Section MeasuredCost.
Local Notation store := (Countable.clone cmem _).
Local Notation Hj := Hjoint.

Lemma expect_floor (I : countType) (H : chsType)
    (P : assertion.assertion I H) (g : I -> 'End(H)) :
  ((chosen_lower_bound P * mass g)%:E <= assertion.expect P g)%E.
Proof.
rewrite /assertion.expect /expect_with.
by move: (leeD (lexx ((chosen_lower_bound P * mass g)%:E))
  (positive_esum_ge0 (fun i => block_expect (block_shift (- chosen_lower_bound P) (P i)) (g i))));
  rewrite adde0.
Qed.

Lemma signed_cost_measurement_substate (O : finType)
  (M N : O -> kernel)
  (P : @assertion) (Q : O -> @assertion) :
  admissible P -> (forall o, admissible (Q o)) ->
  cost_measurement_property true_side M N P Q ->
  forall g, state_wf g -> expect P g <> +oo%E ->
  exists out : O -> @joint_state,
  (forall o, exact_coupling
  (apply_kernel (M o) (left g))
  (apply_kernel (N o) (right g)) (out o)) /\
  (\sum_o expect (Q o) (out o) <= expect P g)%E.
Proof.
move => ap aq meas g wg fg;
  have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : (store * store)%type => (0 : 'End(Hj))).
    exact: vdistr_state_wf (@bottom [the countType of (store * store)%type] Hj).
  have [zl zr] := @marginals_zero store store Hq Hq.
  have [wl wr] := marginals_wf_statement wz;
    rewrite zl zr in wl wr.
  exists (fun _ _ => 0);
    split.
  + move => o;
      rewrite gz /left /right zl zr !apply_kernel_zero.
    split;
      first exact: wl.
    split;
      first exact: wr.
    split;
      first exact: wz.
    exact: conj zl zr.
  + by rewrite gz /expect !expect_zero_state big1// => o _;
      rewrite expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mnz m0.
  pose n := scale_state ((mass g)^-1)%R g.
  have nn : normalized n := normalize_state wg mp.
  have back : scale_state (mass g) n = g.
    by apply/funext => i;
    rewrite /scale_state /n scalerA - rmorphM mulfV// rmorph1 scale1r.
  have fn : expect P n <> +oo%E.
    move => en;
    rewrite /expect in en;
    apply: fg.
    have e := @expect_state_scale _ _ (mass g) P n m0 ap nn.1.
    have mep : (0 < (mass g)%:E)%E by rewrite lte_fin.
    by rewrite back en (gt0_muley mep) in e.
  have [out [ec cost]] := meas n nn I fn.
  pose out' o := scale_state (mass g) (out o).
  have ec' o : exact_coupling
    (apply_kernel (M o) (left g))
    (apply_kernel (N o) (right g)) (out' o).
    have h := @exact_coupling_scale store store Hq Hq
      (mass g) _ _ (out o) m0 wg.2.2 (ec o).
    have [ln rn] := @marginals_scale store store Hq Hq (mass g) n nn.1.
    rewrite - (@apply_kernel_scale _ _ _ (M o) _ (mass g) (marginals_wf_statement nn.1).1)
      - (@apply_kernel_scale _ _ _ (N o) _ (mass g) (marginals_wf_statement nn.1).2) in h.
    change (exact_coupling
      (apply_kernel (M o) (scale_state (mass g) (marginal_left n)))
      (apply_kernel (N o) (scale_state (mass g) (marginal_right n))) (out' o)) in h.
    by rewrite - ln - rn back in h.
  exists out';
    split;
    first exact: ec'.
  have me0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
  have h := lee_wpmul2l me0 cost.
  have dist : ((mass g)%:E * (\sum_o expect (Q o) (out o)) =
    \sum_o (mass g)%:E * expect (Q o) (out o))%E.
    apply: fin_num_sume_distrr; first exact: fin_numE.
    move => i j _ _.
    have pos o : (-oo < expect (Q o) (out o))%E.
      rewrite lt_neqAle leNye andbT eq_sym.
      apply/eqP.
      exact: (@expect_neginfty_excluded_statement _ _ (Q o) (out o) (aq o) (ec o).2.2.1).
    exact: (ltninfty_adde_def (pos i) (pos j)).
  rewrite dist in h.
  have es : (\sum_o (mass g)%:E * expect (Q o) (out o) =
    \sum_o expect (Q o) (out' o))%E.
    apply: eq_bigr => o _;
    exact: esym (@expect_state_scale _ _ (mass g) (Q o) (out o) m0 (aq o) (ec o).2.2.1).
  rewrite es in h.
  rewrite - (@expect_state_scale _ _ (mass g) P n m0 ap nn.1) back in h.
  exact: h.
Qed.
End MeasuredCost.

Lemma small_mass_cost (P : assertion) g eps :
  state_wf g -> mass g <= eps / (1 + `|chosen_lower_bound P|) ->
  ((-eps)%:E <= expect P g)%E.
Proof.
move => wg small.
pose m := chosen_lower_bound P.
pose b := `|m|.
have bp : 0 < 1 + b by rewrite ltr_wpDr ?normr_ge0 ?ltr01.
have g0 := raw_mass_ge0 wg.
have mb : -b <= m.
  by move: (ler_norm (-m)); rewrite normrN -lerNl.
have eh : mass g * (1 + b) <= eps by move: small; rewrite (ler_pdivlMr _ _ bp).
have hm : b * mass g <= eps.
  apply: (le_trans (y := mass g * (1 + b)) _ eh).
  by rewrite mulrDr mulr1 [mass g * b]mulrC lerDr.
have first : -eps <= -b * mass g by rewrite mulNr lerN2.
have second := ler_wpM2r g0 mb.
apply: (le_trans _ (expect_floor P g)).
by rewrite lee_fin; exact: le_trans first second.
Qed.

Lemma measured_tail_left M b (I : assertion) (g : joint_state) :
  state_wf g -> (nonnegative I \/ live_decay (M true) b (left g)) ->
  forall (eps : R) k0, 0 < eps -> exists n, (k0 <= n)%N /\
  forall h, state_wf h -> state_le (left h) (live_state (M true) b n (left g)) ->
    ((-eps)%:E <= expect I h)%E.
Proof.
move => wg [nn | decay] eps k0 ep.
- exists k0; split; first exact: leqnn.
  move => h wh _.
  apply: (le_trans _ (expect_nonnegative_statement nn wh)).
  by rewrite lee_fin oppr_le0 ltW.
- have bpos : 0 < 1 + `|chosen_lower_bound I| by rewrite ltr_wpDr ?normr_ge0 ?ltr01.
  have [n [later small]] := decay _ k0 (divr_gt0 ep bpos).
  exists n; split; first exact: later.
  move => h wh dom; apply: (@small_mass_cost I h eps wh).
  have [w1 _] := marginals_wf_statement wh.
  have w2 := @unary_iter_wf M b n (left g) (marginals_wf_statement wg).1.
  rewrite iter_live in w2.
  have m := state_le_mass w1 w2 dom.
  rewrite (marginals_mass_statement wh).1 in m.
  exact: le_trans m small.
Qed.

Lemma measured_tail_right M b (I : assertion) (g : joint_state) :
  state_wf g -> (nonnegative I \/ live_decay (M true) b (right g)) ->
  forall (eps : R) k0, 0 < eps -> exists n, (k0 <= n)%N /\
  forall h, state_wf h -> state_le (right h) (live_state (M true) b n (right g)) ->
    ((-eps)%:E <= expect I h)%E.
Proof.
move => wg [nn | decay] eps k0 ep.
- exists k0; split; first exact: leqnn.
  move => h wh _.
  apply: (le_trans _ (expect_nonnegative_statement nn wh)).
  by rewrite lee_fin oppr_le0 ltW.
- have bpos : 0 < 1 + `|chosen_lower_bound I| by rewrite ltr_wpDr ?normr_ge0 ?ltr01.
  have [n [later small]] := decay _ k0 (divr_gt0 ep bpos).
  exists n; split; first exact: later.
  move => h wh dom; apply: (@small_mass_cost I h eps wh).
  have [_ w1] := marginals_wf_statement wh.
  have w2 := @unary_iter_wf M b n (right g) (marginals_wf_statement wg).2.
  rewrite iter_live in w2.
  have m := state_le_mass w1 w2 dom.
  rewrite (marginals_mass_statement wh).2 in m.
  exact: le_trans m small.
Qed.

Lemma measured_live_order_left M b n (g h y k : joint_state) :
  state_wf g -> state_wf h -> state_wf y ->
  left y = apply_kernel (M true) (left h) ->
  state_le (left h) (live_state (M true) b n (left g)) ->
  state_le (left k) (run b (left y)) ->
  state_le (left k) (live_state (M true) b n.+1 (left g)).
Proof.
move => wg wh wy ey hh kh.
have wgL := (marginals_wf_statement wg).1.
have wl := @unary_iter_wf M b n (left g) wgL.
rewrite iter_live in wl.
have whL := (marginals_wf_statement wh).1.
have a := @apply_mono S S H (M true) _ _ whL wl hh.
have v := @run_mono b _ _ (apply_kernel_wf (M true) whL) (apply_kernel_wf (M true) wl) a.
have h' : state_le (left k) (run b (apply_kernel (M true) (left h))).
  exact (eq_ind (left y) (fun x => state_le (left k) (run b x)) kh _ ey).
exact (@state_trans S H _ _ _ h' v).
Qed.

Lemma measured_live_order_right M b n (g h y k : joint_state) :
  state_wf g -> state_wf h -> state_wf y ->
  right y = apply_kernel (M true) (right h) ->
  state_le (right h) (live_state (M true) b n (right g)) ->
  state_le (right k) (run b (right y)) ->
  state_le (right k) (live_state (M true) b n.+1 (right g)).
Proof.
move => wg wh wy ey hh kh.
have wgR := (marginals_wf_statement wg).2.
have wl := @unary_iter_wf M b n (right g) wgR.
rewrite iter_live in wl.
have whR := (marginals_wf_statement wh).2.
have a := @apply_mono S S H (M true) _ _ whR wl hh.
have v := @run_mono b _ _ (apply_kernel_wf (M true) whR) (apply_kernel_wf (M true) wl) a.
have h' : state_le (right k) (run b (apply_kernel (M true) (right h))).
  exact (eq_ind (right y) (fun x => state_le (right k) (run b x)) kh _ ey).
exact (@state_trans S H _ _ _ h' v).
Qed.

Section InstrumentPrefixes.
Local Notation S := (Countable.clone cmem _).
Local Notation H := Hq.
Local Notation Hj := Hjoint.
Local Notation zero_joint := (fun _ : S * S => (0 : 'End(Hj))).

Definition realized_prefix (M : option (bool -> semantics.kernel)) body n (d : unary_state) : unary_state :=
  if M is Some E then unaryLoopCuts_cut E body n d else d.

Lemma prefix_wf M body loop n d :
  measured_loop_realizes M body loop -> state_wf d -> state_wf (realized_prefix M body n d).
Proof. by case: M => [E [cm _] | _] wd //; exact: (@unaryLoopCuts_cut_wf E body cm n d wd). Qed.

Lemma prefix_mass M body loop n d :
  measured_loop_realizes M body loop -> state_wf d -> mass (realized_prefix M body n d) <= mass d.
Proof. by case: M => [E [cm _] | _] wd //; exact: (@unaryLoopCuts_cut_mass E body cm n d wd). Qed.

Lemma prefix_dom M body loop n d e :
  measured_loop_realizes M body loop -> state_wf d -> state_wf e -> state_le d e ->
  state_le (realized_prefix M body n d) (realized_prefix M body n e).
Proof.
case: M => [E _ | _] wd we de.
- exact (@cut_mono E body n d e wd we de).
- exact de.
Qed.

Lemma prefix_residual M body loop n d e :
  measured_loop_realizes M body loop -> state_wf d -> state_wf e -> state_le d e ->
  mass (realized_prefix M body n e) - mass (realized_prefix M body n d) <= mass e - mass d.
Proof. by case: M => [E [cm _] | _] wd we de //; exact: (@cut_residual_mass E body cm n d e wd we de). Qed.

Lemma prefix_step M body loop n d x y :
  measured_loop_realizes M body loop -> state_wf y ->
  guard_partition M d x y ->
  (fun s => x s + realized_prefix M body n (run body y) s) =
  realized_prefix M body n.+1 d.
Proof.
case: M => [E _ _ [ -> -> ] | [ -> _] wy partition].
- by [].
- rewrite /realized_prefix run_skip //; exact: funext partition.
Qed.

Lemma prefix_partition_mass M body loop d x y :
  measured_loop_realizes M body loop ->
  state_wf d -> state_wf x -> state_wf y -> guard_partition M d x y ->
  mass x + mass y = mass d.
Proof.
case: M => [E [cm _] wd _ _ [ -> -> ] | _ wd wx wy part].
- exact: (@instrument_mass E cm d wd).
- by rewrite -(raw_mass_add wx.2.1 wy.2.1) (funext part).
Qed.

Lemma prefix_limit_le M body loop n d :
  measured_loop_realizes M body loop -> state_wf d ->
  state_le (realized_prefix M body n d) (run loop d).
Proof.
case: M => [E [cm re] wd | [_ -> ] wd].
- exact: (@cut_run_le E body loop cm re n d wd).
- by rewrite (run_skip wd); move => s.
Qed.

Lemma prefix_mass_increasing M body loop d :
  measured_loop_realizes M body loop -> state_wf d ->
  nondecreasing_seq (fun n => mass (realized_prefix M body n d)).
Proof.
case: M => [E [cm _] wd | _ _].
- exact: (@cut_mass_nondecreasing E body cm d wd).
- by move => n m _.
Qed.

Lemma prefix_mass_cvg M body loop d :
  measured_loop_realizes M body loop -> state_wf d ->
  (fun n => mass (realized_prefix M body n d)) @ \oo --> mass (run loop d).
Proof.
case: M => [E [cm re] wd | [_ -> ] wd].
- exact: (@cut_mass_run_cvg E body loop cm re d wd).
- rewrite (@run_skip d wd).
  change ((fun _ : nat => mass d) @ \oo --> mass d).
  exact: cvg_cst.
Qed.

Local Lemma prefix_zero_budget M N b1 b2 d e :
  M <> None \/ N <> None -> mass d = mass e -> 0 <= mass d ->
  mass (realized_prefix M b1 0 d) + mass (realized_prefix N b2 0 e) <= mass d.
Proof.
case: M N => [U|] [V|] active equal nonneg /=.
- by rewrite !mass_zero_state add0r.
- by rewrite mass_zero_state add0r equal.
- by rewrite mass_zero_state addr0.
- by exfalso; case: active => h; exact: h erefl.
Qed.

Variables (M N : option (bool -> semantics.kernel)) (b1 b2 l1 l2 : command).
Hypotheses (running : M <> None \/ N <> None)
  (lm : measured_loop_realizes M b1 l1) (rm : measured_loop_realizes N b2 l2).
Local Notation CL := (realized_prefix M b1).
Local Notation CR := (realized_prefix N b2).

Lemma prefix_zero_coupling (g : joint_state) : state_wf g ->
  partial_coupling (mass g) (CL 0 (left g)) (CR 0 (right g)) zero_joint.
Proof.
move => wg.
have [wl wr] := marginals_wf_statement wg.
have [ml0 mr0] := marginals_mass_statement wg.
have [zl zr] := @marginals_zero S S H H.
have wl0 := @prefix_wf M b1 l1 0%N (left g) lm wl.
have wr0 := @prefix_wf N b2 l2 0%N (right g) rm wr.
have bl := @prefix_mass M b1 l1 0%N (left g) lm wl.
have br := @prefix_mass N b2 l2 0%N (right g) rm wr.
change (mass (left g) = mass g) in ml0.
change (mass (right g) = mass g) in mr0.
rewrite ml0 in bl; rewrite mr0 in br.
split; first exact: raw_mass_ge0 wg.
split; first exact: wl0.
split; first exact: wr0.
split; first exact: vdistr_state_wf (@bottom [the countType of (S * S)%type] Hj).
split; first exact: bl.
split; first exact: br.
split; first by rewrite zl => s; rewrite -psdlfE; exact: wl0.1.
split; first by rewrite zr => s; rewrite -psdlfE; exact: wr0.1.
rewrite mass_zero_state addr0.
rewrite -ml0.
exact (@prefix_zero_budget M N b1 b2 (left g) (right g) running
  (etrans ml0 (esym mr0)) (raw_mass_ge0 wl)).
Qed.

Variables (P Q : assertion) (T : nat -> joint_state -> Prop).
Hypothesis aq : admissible Q.
Hypothesis cert_step : forall t h, state_wf h -> T t h -> expect P h <> +oo%E ->
  exists x y k : joint_state,
  state_wf x /\ state_wf y /\
  guard_partition M (left h) (left x) (left y) /\
  guard_partition N (right h) (right x) (right y) /\
  partial_coupling (mass y) (run b1 (left y)) (run b2 (right y)) k /\
  T t.+1 k /\
  (expect Q x + expect P k <= expect P h)%E.

Lemma prefix_step_assembly n (g x y k h : joint_state) :
  state_wf g -> state_wf x -> state_wf y ->
  guard_partition M (left g) (left x) (left y) ->
  guard_partition N (right g) (right x) (right y) ->
  partial_coupling (mass y) (run b1 (left y)) (run b2 (right y)) k ->
  partial_coupling (mass k) (CL n (left k)) (CR n (right k)) h ->
  partial_coupling (mass g) (CL n.+1 (left g)) (CR n.+1 (right g)) (fun st => x st + h st).
Proof.
move => wg wx wy partL partR body rest.
have [wgL wgR] := marginals_wf_statement wg.
have [wxL wxR] := marginals_wf_statement wx.
have [wyL wyR] := marginals_wf_statement wy.
have wk := body.2.2.2.1.
have [wkL wkR] := marginals_wf_statement wk.
have [massL massR] := marginals_mass_statement wk.
pose d := run b1 (left y); pose e := run b2 (right y).
have wd : state_wf d := body.2.1.
have we : state_wf e := body.2.2.1.
have ld : state_le (left k) d := body.2.2.2.2.2.2.1.
have re : state_le (right k) e := body.2.2.2.2.2.2.2.1.
have w1 := @prefix_wf M b1 l1 n d lm wd.
have w2 := @prefix_wf N b2 l2 n e rm we.
have l := @prefix_residual M b1 l1 n (left k) d lm wkL wd ld.
have r := @prefix_residual N b2 l2 n (right k) e rm wkR we re.
have extras := lerD l r.
rewrite /left /right in extras.
rewrite massL massR in extras.
have residual := le_trans extras (residual_inequality body.2.2.2.2.2.2.2.2).
have extra := @partial_enlarge_budget S S H H (mass k) (mass y)
    (CL n (left k)) (CL n d) (CR n (right k)) (CR n e) h
    rest w1 w2 (raw_mass_ge0 wy)
    (le_trans (@prefix_mass M b1 l1 n d lm wd) body.2.2.2.2.1)
    (le_trans (@prefix_mass N b2 l2 n e rm we) body.2.2.2.2.2.1)
    (@prefix_dom M b1 l1 n (left k) d lm wkL wd ld)
    (@prefix_dom N b2 l2 n (right k) e rm wkR we re) residual.
have p0 : partial_coupling (mass x) (left x) (right x) x.
  apply (@exact_partial_mass S S H H (left x) (right x) x).
  exact (conj wxL (conj wxR (conj wx (conj erefl erefl)))).
have eql := @prefix_step M b1 l1 n (left g) (left x) (left y) lm wyL partL.
have eqr := @prefix_step N b2 l2 n (right g) (right x) (right y) rm wyR partR.
have wfSumL : state_wf (fun s => left x s + CL n d s).
  by rewrite eql; exact (@prefix_wf M b1 l1 n.+1 (left g) lm wgL).
have wfSumR : state_wf (fun s => right x s + CR n e s).
  by rewrite eqr; exact (@prefix_wf N b2 l2 n.+1 (right g) rm wgR).
have p := partial_add p0 extra wfSumL wfSumR.
rewrite eql eqr in p.
have sum_mass : mass x + mass y = mass g.
  have m := @prefix_partition_mass M b1 l1 (left g) (left x) (left y) lm wgL wxL wyL partL.
  rewrite /left in m.
  by rewrite (marginals_mass_statement wx).1 (marginals_mass_statement wy).1 (marginals_mass_statement wg).1 in m.
by rewrite sum_mass in p.
Qed.

Lemma measured_cut_cost n t (g : joint_state) (eps : R) :
  state_wf g -> T t g -> expect P g <> +oo%E ->
  (forall h, state_wf h -> T (t + n)%N h -> ((-eps)%:E <= expect P h)%E) ->
  exists h, partial_coupling (mass g) (CL n (left g)) (CR n (right g)) h /\
    (expect Q h <= expect P g + eps%:E)%E.
Proof.
elim: n t g => [t g wg hold _ late | n ih t g wg hold finite late].
- exists zero_joint; split; first exact: prefix_zero_coupling wg.
  have lb := late g wg.
  rewrite addn0 in lb.
  have bound := leeD (lb hold) (lexx eps%:E).
  rewrite /expect expect_zero_state.
  by move: bound; rewrite -EFinD addNr.
- have [x [y [k [wx [wy [px [py [pk [hk cost]]]]]]]]] := @cert_step t g wg hold finite.
  have wk := pk.2.2.2.1.
  have fk : expect P k <> +oo%E.
    have nx : expect Q x != -oo%E.
      by apply/eqP; exact: (@expect_neginfty_excluded_statement _ _ Q x aq wx).
    by move => inf; move: cost; rewrite inf (addey nx) leye_eq => /eqP; exact: finite.
  have tail : forall h, state_wf h -> T (t.+1 + n)%N h -> ((-eps)%:E <= expect P h)%E.
    by move => h wh ht; apply: late wh _; rewrite addnS -addSn.
  have [h [ph ch]] := ih t.+1 k wk hk fk tail.
  exists (fun st => x st + h st); split.
  + exact (@prefix_step_assembly n g x y k h wg wx wy px py pk ph).
  + have wh := ph.2.2.2.1.
    rewrite /expect (expect_add_state aq wx.1 wh.1 wx.2.1 wh.2.1).
    apply: (le_trans (leeD (lexx _) ch)).
    by rewrite addeA; exact: leeD cost (lexx _).
Qed.
End InstrumentPrefixes.

(* The auxiliary predicate H tracks the live *subnormalized* coupling.
   Tail lower control concerns its remaining invariant cost, which can be
   signed. The certificate uses one guard split and one body application. *)
Lemma measured_loop_statement :
  forall M N b1 b2 l1 l2
    (G : side_condition) (I Q : assertion),
  (M <> None \/ N <> None) ->
  measured_loop_realizes M b1 l1 -> measured_loop_realizes N b2 l2 ->
  admissible I -> admissible Q ->
  (forall g, normalized g -> G g -> expect I g <> +oo%E ->
    exists H : nat -> joint_state -> Prop,
      H 0%N g /\
      (forall n h, state_wf h -> H n h -> expect I h <> +oo%E ->
        exists x y k : joint_state,
          state_wf x /\ state_wf y /\
          guard_partition M (left h) (left x) (left y) /\
          guard_partition N (right h) (right x) (right y) /\
          partial_coupling (mass y) (run b1 (left y)) (run b2 (right y)) k /\
          H n.+1 k /\ (expect Q x + expect I k <= expect I h)%E) /\
      (forall (eps : R) (k0 : nat), 0 < eps -> exists n, (k0 <= n)%N /\ forall h, state_wf h ->
         H n h -> ((-eps)%:E <= expect I h)%E)) ->
  partial_under G I l1 l2 Q.
Proof.
move => M N b1 b2 l1 l2 G P Q running realL realR ap aq cert.
split; first exact: ap.
split; first exact: aq.
move => g ng gg.
case: (eqVneq (expect P g) +oo%E) => [inf | fin].
  exists (joint_run l1 l2 g); split; first exact: (@joint_run_partial_witness l1 l2 g ng).
  by rewrite inf leey.
have fg : expect P g <> +oo%E := elimN eqP fin.
have [T [start [step late]]] := cert g ng gg fg.
have [wl wr] := marginals_wf_statement ng.1.
pose A n := mass (realized_prefix M b1 n (left g)) + mass (realized_prefix N b2 n (right g)) - 1.
have incL := @prefix_mass_increasing M b1 l1 (left g) realL wl.
have incR := @prefix_mass_increasing N b2 l2 (right g) realR wr.
have inc : nondecreasing_seq A.
  by move => i j ij; rewrite /A lerD2r; exact: lerD (incL i j ij) (incR i j ij).
have cvg : A @ \oo --> (mass (run l1 (left g)) + mass (run l2 (right g)) - 1).
  apply: cvgB; last exact: cvg_cst.
  exact: cvgD (@prefix_mass_cvg M b1 l1 (left g) realL wl)
    (@prefix_mass_cvg N b2 l2 (right g) realR wr).
have wd := run_preserves_state_statement l1 wl.
have we := run_preserves_state_statement l2 wr.
apply: (@partial_prefix_limit _ _ Hq Hq _ _ Q (expect P g) A wd we aq inc cvg).
move => eps ep k.
have [n [kn paid]] := late eps k ep.
have paid0 h : state_wf h -> T (0 + n)%N h -> ((-eps)%:E <= expect P h)%E.
  by rewrite add0n; exact: paid h.
have [out [w co]] := @measured_cut_cost M N b1 b2 l1 l2
  running realL realR P Q T aq step n 0%N g eps ng.1 start fg paid0.
have wo := w.2.2.2.1.
have ld : state_le (left out) (run l1 (left g)).
  move => s; exact: le_trans (w.2.2.2.2.2.2.1 s) (@prefix_limit_le M b1 l1 n (left g) realL wl s).
have rd : state_le (right out) (run l2 (right g)).
  move => s; exact: le_trans (w.2.2.2.2.2.2.2.1 s) (@prefix_limit_le N b2 l2 n (right g) realR wr s).
exists (Summable.build wo.2.1); split.
- exact: marginals_finite_dominated wo ld rd.
split; first exact: co.
change (A k <= mass out).
apply: (le_trans (inc k n kn)).
rewrite ng.2 in w.
rewrite /A lerBlDr (addrC (mass out) 1).
exact: w.2.2.2.2.2.2.2.2.
Qed.

Lemma exit_cost_bound P Q (e : S * S -> bool) g :
  admissible P -> admissible Q -> le Q (guard e P) ->
  state_wf g ->
  (expect Q (coupling.mask e g) <= expect P (coupling.mask e g))%E.
Proof.
move => ap aq leQ wg.
pose x := coupling.mask e g.
have wx := @restrict_wf IJ J e g wg.
have sx st : e st = false -> x st = 0 by move => he; rewrite /x /coupling.mask he.
rewrite /expect -(@guard_expect_statement IJ J e P x ap wx sx).
exact: (@expect_mono_statement IJ J Q (guard e P) x aq (guard_admissible_statement e ap) wx leQ).
Qed.

Lemma active_exit_costs P Q (a e : S * S -> bool) (g : joint_state) :
  admissible P -> admissible Q -> le Q (guard e P) ->
  state_wf g -> (fun st => coupling.mask e g st + coupling.mask a g st) = g ->
  (expect Q (coupling.mask e g) +
   expect (guard a P) (coupling.mask a g) <= expect P g)%E.
Proof.
move => ap aq leQ wg partition.
pose x := coupling.mask e g; pose y := coupling.mask a g.
have wx := @restrict_wf IJ J e g wg.
have wy := @restrict_wf IJ J a g wg.
have sy st : a st = false -> y st = 0 by move => he; rewrite /y /coupling.mask he.
have ax := @exit_cost_bound P Q e g ap aq leQ wg.
have ec : assertion.expect P g = (assertion.expect P x + assertion.expect P y)%E.
  rewrite -{1}partition.
  exact: (@expect_add_state IJ J P x y ap wx.1 wy.1 wx.2.1 wy.2.1).
rewrite /expect ec (@guard_expect_statement IJ J a P y ap wy sy).
exact: leeD ax (lexx _).
Qed.

Lemma nonnegative_active_tail P (a e : S * S -> bool) (g : joint_state) eps :
  admissible P -> nonnegative (guard a P) -> state_wf g ->
  (fun st => coupling.mask e g st + coupling.mask a g st) = g ->
  mass (coupling.mask e g) <= eps / (1 + `|chosen_lower_bound P|) ->
  ((-eps)%:E <= expect P g)%E.
Proof.
move => ap np wg partition small.
pose x := coupling.mask e g; pose y := coupling.mask a g.
have wx := @restrict_wf IJ J e g wg.
have wy := @restrict_wf IJ J a g wg.
have sy st : a st = false -> y st = 0 by move => he; rewrite /y /coupling.mask he.
have px := @small_mass_cost P x eps wx small.
have py := expect_nonnegative_statement np wy.
change (is_true (0 <= assertion.expect (guard a P) y)%E) in py.
rewrite (@guard_expect_statement IJ J a P y ap wy sy) in py.
have ec : assertion.expect P g = (assertion.expect P x + assertion.expect P y)%E.
  rewrite -{1}partition.
  exact: (@expect_add_state IJ J P x y ap wx.1 wy.1 wx.2.1 wy.2.1).
rewrite /expect ec.
by move: (leeD px py); rewrite adde0.
Qed.

Lemma guard_mask_left b i g : state_wf g ->
  left (coupling.mask (fun st => esem b st.1 == i) g) = apply_kernel (guard_kernel b i) (left g).
Proof.
move => wg.
by rewrite (@left_restrict (fun s => esem b s == i) g) (guard_kernelE b i (marginals_wf_statement wg).1).
Qed.

Lemma guard_mask_right b i g : state_wf g ->
  right (coupling.mask (fun st => esem b st.2 == i) g) = apply_kernel (guard_kernel b i) (right g).
Proof.
move => wg.
by rewrite (@right_restrict (fun s => esem b s == i) g) (guard_kernelE b i (marginals_wf_statement wg).2).
Qed.

Lemma classical_tail_left P b c (a e : S * S -> bool) g :
  normalized g -> admissible P ->
  (nonnegative (guard a P) \/ vanishing_active_tail b c) ->
  (forall h, state_wf h -> expect P h <> +oo%E ->
    (fun st => coupling.mask e h st + coupling.mask a h st) = h /\
    left (coupling.mask e h) = apply_kernel (guard_kernel b false) (left h)) ->
  forall eps k0, 0 < eps -> exists n, (k0 <= n)%N /\
  forall h, state_wf h -> state_le (left h) (live_state (guard_kernel b true) c n (left g)) ->
    ((-eps)%:E <= expect P h)%E.
Proof.
move => ng ap [np | decay] part eps k0 ep.
- have wn := (normalized_marginals ng).1.
  have bpos : 0 < 1 + `|chosen_lower_bound P| by rewrite ltr_wpDr ?normr_ge0 ?ltr01.
  have [n [later sm]] := @instrument_exit_small (guard_kernel b) c (left g)
    (guard_kernel_complete b) wn.1 _ k0 (divr_gt0 ep bpos).
  exists n; split => // h wh dom.
  case: (eqVneq (expect P h) +oo%E) => [inf | fin]; first by rewrite inf leey.
  have [splitE exitE] := part h wh (elimN eqP fin).
  apply: (@nonnegative_active_tail P a e h eps ap np wh splitE).
  pose x := coupling.mask e h.
  have wx := @restrict_wf IJ J e h wh.
  have wl := @instrument_live_wf (guard_kernel b) c n (left g) wn.1.
  have act := @apply_mono S S H (guard_kernel b false) _ _ (marginals_wf_statement wh).1 wl dom.
  have bound := state_le_mass (apply_kernel_wf (guard_kernel b false) (marginals_wf_statement wh).1)
    (apply_kernel_wf (guard_kernel b false) wl) act.
  rewrite -exitE (marginals_mass_statement wx).1 in bound.
  exact: le_trans bound sm.
- exact: (@measured_tail_left (guard_kernel b) c P g ng.1
    (or_intror (@guard_decay b c (left g) decay (normalized_marginals ng).1)) eps k0 ep).
Qed.

Lemma classical_tail_right P b c (a e : S * S -> bool) g :
  normalized g -> admissible P ->
  (nonnegative (guard a P) \/ vanishing_active_tail b c) ->
  (forall h, state_wf h -> expect P h <> +oo%E ->
    (fun st => coupling.mask e h st + coupling.mask a h st) = h /\
    right (coupling.mask e h) = apply_kernel (guard_kernel b false) (right h)) ->
  forall eps k0, 0 < eps -> exists n, (k0 <= n)%N /\
  forall h, state_wf h -> state_le (right h) (live_state (guard_kernel b true) c n (right g)) ->
    ((-eps)%:E <= expect P h)%E.
Proof.
move => ng ap [np | decay] part eps k0 ep.
- have wn := (normalized_marginals ng).2.
  have bpos : 0 < 1 + `|chosen_lower_bound P| by rewrite ltr_wpDr ?normr_ge0 ?ltr01.
  have [n [later sm]] := @instrument_exit_small (guard_kernel b) c (right g)
    (guard_kernel_complete b) wn.1 _ k0 (divr_gt0 ep bpos).
  exists n; split => // h wh dom.
  case: (eqVneq (expect P h) +oo%E) => [inf | fin]; first by rewrite inf leey.
  have [splitE exitE] := part h wh (elimN eqP fin).
  apply: (@nonnegative_active_tail P a e h eps ap np wh splitE).
  pose x := coupling.mask e h.
  have wx := @restrict_wf IJ J e h wh.
  have wl := @instrument_live_wf (guard_kernel b) c n (right g) wn.1.
  have act := @apply_mono S S H (guard_kernel b false) _ _ (marginals_wf_statement wh).2 wl dom.
  have bound := state_le_mass (apply_kernel_wf (guard_kernel b false) (marginals_wf_statement wh).2)
    (apply_kernel_wf (guard_kernel b false) wl) act.
  rewrite -exitE (marginals_mass_statement wx).2 in bound.
  exact: le_trans bound sm.
- exact: (@measured_tail_right (guard_kernel b) c P g ng.1
    (or_intror (@guard_decay b c (right g) decay (normalized_marginals ng).2)) eps k0 ep).
Qed.

Lemma guard_complement_partition (a : S * S -> bool) (h : joint_state) :
  (fun st => coupling.mask (fun v => ~~ a v) h st + coupling.mask a h st) = h.
Proof. by apply/funext => st; rewrite /coupling.mask; case: (a st); rewrite ?addr0 ?add0r. Qed.

Lemma while_left_statement :
  forall b c Inv Q,
  admissible Q ->
  (nonnegative (guard (fun st => eval b st.1) Inv) \/ vanishing_active_tail b c) ->
  valid_partial (guard (fun st => eval b st.1) Inv) c Skip Inv ->
  le Q (guard (fun st => ~~ eval b st.1) Inv) ->
  valid_partial Inv (While b c) Skip Q.
Proof.
move => b c I Q aq safe body leQ.
pose a (st : (S * S)%type) := esem b st.1.
pose e (st : (S * S)%type) := ~~ a st.
pose M := guard_kernel b.
have ai := body.2.1.
have act : Some M <> None by discriminate.
have rl : measured_loop_realizes (Some M) c (While b c) :=
  conj (guard_kernel_complete b) (guard_while_realizes b c).
have rs : measured_loop_realizes None Skip Skip := conj erefl erefl.
have sem := @measured_loop_statement (Some M) None c Skip (While b c) Skip true_side I Q
  (or_introl act) rl rs ai aq.
have et : (fun st : S * S => esem b st.1 == true) = a by apply/funext => st; rewrite eqb_id.
have ef : (fun st : S * S => esem b st.1 == false) = e by apply/funext => st; rewrite /e /a; case: (esem b st.1).
have part h (wh : state_wf h) :
    left (coupling.mask e h) = apply_kernel (M false) (left h) /\
    left (coupling.mask a h) = apply_kernel (M true) (left h).
  split; [rewrite -ef; exact (@guard_mask_left b false h wh) |
          rewrite -et; exact (@guard_mask_left b true h wh)].
apply: (proj1 (@partial_under_true_statement I Q (While b c) Skip)).
apply: sem => g ng _ fg.
pose T n h := state_le (left h) (live_state (M true) c n (left g)).
exists T; split; first by move => st.
split; last first.
  apply: (@classical_tail_left I b c a e g ng ai safe).
  by move => h wh _; exact: conj (guard_complement_partition a h) (part h wh).1.
move => n h wh track fh.
pose x := coupling.mask e h.
pose y := coupling.mask a h.
have wx := @restrict_wf IJ J e h wh.
have wy := @restrict_wf IJ J a h wh.
have [k [pk ck]] := valid_partial_substate body wy.
have splitE := guard_complement_partition a h.
have ea := @active_exit_costs I Q a e h ai aq leQ wh splitE.
exists x, y, k; split; first exact: wx.
split; first exact: wy.
split; first exact: part h wh.
split.
  have rhs := (@marginals_add S S H H x y wx.2.1 wy.2.1).2.
  change (right (fun st => x st + y st) = (fun st => right x st + right y st)) in rhs.
  move => st.
  exact (eq_trans (esym (congr1 (fun f : S -> 'End(H) => f st) rhs))
    (congr1 (fun d : S * S -> 'End(J) => right d st) splitE)).
split; first exact: pk.
split.
- exact: (@measured_live_order_left M c n g h y k ng.1 wh wy (part h wh).2 track pk.2.2.2.2.2.2.1).
- exact: le_trans (leeD (lexx _) ck) ea.
Qed.

Lemma while_right_statement :
  forall b c Inv Q,
  admissible Q ->
  (nonnegative (guard (fun st => eval b st.2) Inv) \/ vanishing_active_tail b c) ->
  valid_partial (guard (fun st => eval b st.2) Inv) Skip c Inv ->
  le Q (guard (fun st => ~~ eval b st.2) Inv) ->
  valid_partial Inv Skip (While b c) Q.
Proof.
move => b c I Q aq safe body leQ.
pose a (st : (S * S)%type) := esem b st.2.
pose e (st : (S * S)%type) := ~~ a st.
pose M := guard_kernel b.
have ai := body.2.1.
have act : Some M <> None by discriminate.
have rl : measured_loop_realizes (Some M) c (While b c) :=
  conj (guard_kernel_complete b) (guard_while_realizes b c).
have rs : measured_loop_realizes None Skip Skip := conj erefl erefl.
have sem := @measured_loop_statement None (Some M) Skip c Skip (While b c) true_side I Q
  (or_intror act) rs rl ai aq.
have et : (fun st : S * S => esem b st.2 == true) = a by apply/funext => st; rewrite eqb_id.
have ef : (fun st : S * S => esem b st.2 == false) = e by apply/funext => st; rewrite /e /a; case: (esem b st.2).
have part h (wh : state_wf h) :
    right (coupling.mask e h) = apply_kernel (M false) (right h) /\
    right (coupling.mask a h) = apply_kernel (M true) (right h).
  split; [rewrite -ef; exact (@guard_mask_right b false h wh) |
          rewrite -et; exact (@guard_mask_right b true h wh)].
apply: (proj1 (@partial_under_true_statement I Q Skip (While b c))).
apply: sem => g ng _ fg.
pose T n h := state_le (right h) (live_state (M true) c n (right g)).
exists T; split; first by move => st.
split; last first.
  apply: (@classical_tail_right I b c a e g ng ai safe).
  by move => h wh _; exact: conj (guard_complement_partition a h) (part h wh).1.
move => n h wh track fh.
pose x := coupling.mask e h.
pose y := coupling.mask a h.
have wx := @restrict_wf IJ J e h wh.
have wy := @restrict_wf IJ J a h wh.
have [k [pk ck]] := valid_partial_substate body wy.
have splitE := guard_complement_partition a h.
have ea := @active_exit_costs I Q a e h ai aq leQ wh splitE.
exists x, y, k; split; first exact: wx.
split; first exact: wy.
split.
  have lhs := (@marginals_add S S H H x y wx.2.1 wy.2.1).1.
  change (left (fun st => x st + y st) = (fun st => left x st + left y st)) in lhs.
  move => st.
  exact (eq_trans (esym (congr1 (fun f : S -> 'End(H) => f st) lhs))
    (congr1 (fun d : S * S -> 'End(J) => left d st) splitE)).
split; first exact: part h wh.
split; first exact: pk.
split.
- exact: (@measured_live_order_right M c n g h y k ng.1 wh wy (part h wh).2 track pk.2.2.2.2.2.2.2.1).
- exact: le_trans (leeD (lexx _) ck) ea.
Qed.

Lemma while_sync_statement :
  forall b1 b2 c1 c2 Inv,
  (nonnegative (guard (guards_active b1 b2) Inv) \/
   vanishing_active_tail b1 c1 \/ vanishing_active_tail b2 c2) ->
  valid_partial (guard (guards_active b1 b2) Inv) c1 c2 (guard (LICS26.guards_agree b1 b2) Inv) ->
  valid_partial (guard (LICS26.guards_agree b1 b2) Inv) (While b1 c1) (While b2 c2) (guard (guards_exit b1 b2) Inv).
Proof.
move => b1 b2 c1 c2 Inv safe body.
pose agree := LICS26.guards_agree b1 b2.
pose a := guards_active b1 b2.
pose e := guards_exit b1 b2.
pose I := guard agree Inv.
pose Q := guard e Inv.
pose M := guard_kernel b1.
pose N := guard_kernel b2.
have ai : admissible I := body.2.1.
have ag : guard agree I = I.
  by apply/funext => st; rewrite /I /guard; case: (agree st).
have aa : guard a I = guard a Inv.
  by apply/funext => st; rewrite /I /a /agree /guards_active /LICS26.guards_agree /guard; case: (esem b1 st.1); case: (esem b2 st.2).
have qe : guard e I = Q.
  by apply/funext => st; rewrite /I /Q /e /agree /guards_exit /LICS26.guards_agree /guard; case: (esem b1 st.1); case: (esem b2 st.2).
have aq : admissible Q := eq_ind _ admissible (@guard_admissible_statement IJ J e I ai) _ qe.
have support h (wh : state_wf h) : expect I h <> +oo%E ->
  forall st, agree st = false -> h st = 0.
  move => fh; apply: (@guard_finite_support_statement IJ J agree I h ai wh).
  by rewrite ag.
have part h (wh : state_wf h) (fh : expect I h <> +oo%E) :
  (fun st => coupling.mask e h st + coupling.mask a h st) = h /\
  guard_partition (Some M) (left h) (left (coupling.mask e h)) (left (coupling.mask a h)) /\
  guard_partition (Some N) (right h) (right (coupling.mask e h)) (right (coupling.mask a h)).
  have sh := support h wh fh.
  split.
  - have he := @active_exit_partition b1 b2 h sh.
    apply/funext => st.
    exact (eq_trans (addrC (coupling.mask e h st) (coupling.mask a h st))
      (congr1 (fun f : S * S -> 'End(J) => f st) he)).
  have etL : (fun st : S * S => esem b1 st.1 == true) = (fun st => esem b1 st.1)
    by apply/funext => st; rewrite eqb_id.
  have efL : (fun st : S * S => esem b1 st.1 == false) = (fun st => ~~ esem b1 st.1)
    by apply/funext => st; case: (esem b1 st.1).
  have etR : (fun st : S * S => esem b2 st.2 == true) = (fun st => esem b2 st.2)
    by apply/funext => st; rewrite eqb_id.
  have efR : (fun st : S * S => esem b2 st.2 == false) = (fun st => ~~ esem b2 st.2)
    by apply/funext => st; case: (esem b2 st.2).
  split; split.
  - rewrite /e (@exit_mask_left b1 b2 h sh) -efL; exact (@guard_mask_left b1 false h wh).
  - rewrite /a (@active_mask_left b1 b2 h sh) -etL; exact (@guard_mask_left b1 true h wh).
  - rewrite /e (@exit_mask_right b1 b2 h sh) -efR; exact (@guard_mask_right b2 false h wh).
  - rewrite /a (@active_mask_right b1 b2 h sh) -etR; exact (@guard_mask_right b2 true h wh).
have act : Some M <> None by discriminate.
have rl : measured_loop_realizes (Some M) c1 (While b1 c1) :=
  conj (guard_kernel_complete b1) (guard_while_realizes b1 c1).
have rr : measured_loop_realizes (Some N) c2 (While b2 c2) :=
  conj (guard_kernel_complete b2) (guard_while_realizes b2 c2).
have sem := @measured_loop_statement (Some M) (Some N) c1 c2 (While b1 c1) (While b2 c2) true_side I Q
  (or_introl act) rl rr ai aq.
apply: (proj1 (@partial_under_true_statement I Q (While b1 c1) (While b2 c2))).
apply: sem => g ng _ fg.
pose T n h := state_le (left h) (live_state (M true) c1 n (left g)) /\
              state_le (right h) (live_state (N true) c2 n (right g)).
exists T; split; first by split => st.
split; last first.
  move => eps k ep.
  have safe' : (nonnegative (guard a I) \/ vanishing_active_tail b1 c1) \/
    (nonnegative (guard a I) \/ vanishing_active_tail b2 c2).
    by rewrite aa; case: safe => [ap | [v | v]]; [left; left | left; right | right; right].
  case: safe' => s.
  - have ex h wh fh := (conj (part h wh fh).1 (part h wh fh).2.1.1).
    have [n [kn bound]] := @classical_tail_left I b1 c1 a e g ng ai s ex eps k ep.
    by exists n; split => // h wh ht; exact: bound h wh ht.1.
  - have ex h wh fh := (conj (part h wh fh).1 (part h wh fh).2.2.1).
    have [n [kn bound]] := @classical_tail_right I b2 c2 a e g ng ai s ex eps k ep.
    by exists n; split => // h wh ht; exact: bound h wh ht.2.
move => n h wh track fh.
pose x := coupling.mask e h; pose y := coupling.mask a h.
have wx := @restrict_wf IJ J e h wh.
have wy := @restrict_wf IJ J a h wh.
have [k [pk ck]] := valid_partial_substate body wy.
have [splitE [ml mr]] := part h wh fh.
have leQ : le Q (guard e I) by rewrite qe; exact: le_refl_statement.
have ea := @active_exit_costs I Q a e h ai aq leQ wh splitE.
exists x, y, k; split; first exact: wx.
split; first exact: wy.
split; first exact: ml.
split; first exact: mr.
split; first exact: pk.
split.
- split.
  + exact: (@measured_live_order_left M c1 n g h y k ng.1 wh wy ml.2 track.1 pk.2.2.2.2.2.2.1).
  + exact: (@measured_live_order_right N c2 n g h y k ng.1 wh wy mr.2 track.2 pk.2.2.2.2.2.2.2.1).
- apply: (le_trans (leeD (lexx _) ck)).
  change (expect Q x + expect (guard a Inv) y <= expect I h)%E.
  by rewrite -aa; exact: ea.
Qed.

Section LiftScaling.
Variable K : semantics.kernel.

Lemma local_lift_scale_left r g : 0 <= r -> r <= 1 -> state_wf g ->
  lift_left K (scale_state r g) = scale_state r (lift_left K g).
Proof.
move => r0 r1 wg.
have bound : r * mass g <= 1 := @mulr_ile1 _ r (mass g) r0 (raw_mass_ge0 wg) r1 wg.2.2.
have wr := @scale_state_wf _ J r g r0 wg bound.
pose L := product_kernel K (@skip_sem S H).
have h1 : lift_left K (scale_state r g) = apply_kernel L (scale_state r g) := @lift_left_apply K _ wr.
have h2 : lift_left K g = apply_kernel L g := @lift_left_apply K g wg.
exact (eq_trans h1 (eq_trans (@apply_kernel_scale _ _ J L g r wg)
  (esym (congr1 (scale_state r) h2)))).
Qed.

Lemma local_lift_scale_right r g : 0 <= r -> r <= 1 -> state_wf g ->
  lift_right K (scale_state r g) = scale_state r (lift_right K g).
Proof.
move => r0 r1 wg.
have bound : r * mass g <= 1 := @mulr_ile1 _ r (mass g) r0 (raw_mass_ge0 wg) r1 wg.2.2.
have wr := @scale_state_wf _ J r g r0 wg bound.
pose L := product_kernel (@skip_sem S H) K.
have h1 : lift_right K (scale_state r g) = apply_kernel L (scale_state r g) := @lift_right_apply K _ wr.
have h2 : lift_right K g = apply_kernel L g := @lift_right_apply K g wg.
exact (eq_trans h1 (eq_trans (@apply_kernel_scale _ _ J L g r wg)
  (esym (congr1 (scale_state r) h2)))).
Qed.
End LiftScaling.

Lemma substate_exit_cost (I A Q : assertion) (x y : joint_state -> joint_state) :
  admissible I -> admissible A -> admissible Q ->
  (forall g, state_wf g -> state_wf (x g)) ->
  (forall g, state_wf g -> state_wf (y g)) ->
  (forall r g, 0 <= r -> r <= 1 -> state_wf g -> x (scale_state r g) = scale_state r (x g)) ->
  (forall r g, 0 <= r -> r <= 1 -> state_wf g -> y (scale_state r g) = scale_state r (y g)) ->
  (forall g, normalized g -> expect I g <> +oo%E ->
    (expect Q (x g) + expect A (y g) <= expect I g)%E) ->
  forall g, state_wf g -> expect I g <> +oo%E ->
    (expect Q (x g) + expect A (y g) <= expect I g)%E.
Proof.
move => ai aa aq wx wy sx sy on_normalized g wg fg.
case: (eqVneq (mass g) 0) => [gz | gn].
- have gz' := raw_mass0 wg gz.
  have x0 := sx 0 g (lexx 0) ler01 wg.
  have y0 := sy 0 g (lexx 0) ler01 wg.
  have scale_zero (v : joint_state) : scale_state 0 v = (fun _ => 0).
    by apply/funext => s; rewrite /scale_state rmorph0 scale0r.
  have scale_g : scale_state 0 g = g by rewrite scale_zero gz'.
  rewrite scale_g (scale_zero (x g)) in x0.
  rewrite scale_g (scale_zero (y g)) in y0.
  change (assertion.expect Q (x g) + assertion.expect A (y g) <= assertion.expect I g)%E.
  have ex := eq_trans (congr1 (assertion.expect Q) x0) (@expect_zero_state _ J Q).
  have ey := eq_trans (congr1 (assertion.expect A) y0) (@expect_zero_state _ J A).
  have eg := eq_trans (congr1 (assertion.expect I) gz') (@expect_zero_state _ J I).
  have hs := eq_trans (congr2 adde ex ey) (add0e 0%E).
  exact (eq_ind_r (fun r => (r <= assertion.expect I g)%E)
    (eq_ind_r (fun r => (0 <= r)%E) (lexx 0%E) eg) hs).
- have m0 := raw_mass_ge0 wg.
  have mp : 0 < mass g by rewrite lt_neqAle eq_sym gn m0.
  pose g1 := scale_state (mass g)^-1 g.
  have n1 := normalize_state wg mp.
  have back : scale_state (mass g) g1 = g.
    by apply/funext => s; rewrite /g1 /scale_state scalerA -rmorphM mulfV // rmorph1 scale1r.
  have es := @expect_state_scale _ J (mass g) I g1 m0 ai n1.1.
  have emp : (0 < (mass g)%:E)%E by rewrite lte_fin.
  have en : expect I g1 <> +oo%E.
    move => inf; apply: fg.
    have einfo : assertion.expect I g1 = +oo%E := inf.
    by rewrite /expect -back es einfo (gt0_muley emp).
  have cost := on_normalized g1 n1 en.
  have e0 : (0 <= (mass g)%:E)%E by rewrite lee_fin.
  have result := lee_wpmul2l e0 cost.
  change (assertion.expect Q (x g) + assertion.expect A (y g) <= assertion.expect I g)%E.
  move: result; rewrite /expect -es back.
  have add_ok : (assertion.expect Q (x g1) +? assertion.expect A (y g1))%E.
    apply: ltninfty_adde_def; rewrite /in_mem /= ltNye; apply/eqP.
    + exact: (@expect_neginfty_excluded_statement _ J Q _ aq (wx _ n1.1)).
    + exact: (@expect_neginfty_excluded_statement _ J A _ aa (wy _ n1.1)).
  have ef : (mass g)%:E \is a fin_num by rewrite fin_numE.
  rewrite (muleDr ef add_ok).
  rewrite -(@expect_state_scale _ J (mass g) Q (x g1) m0 aq (wx _ n1.1))
    -(@expect_state_scale _ J (mass g) A (y g1) m0 aa (wy _ n1.1))
    -(sx _ _ m0 wg.2.2 n1.1) -(sy _ _ m0 wg.2.2 n1.1) back.
  exact: id.
Qed.

(* Instrument-specific views discharge the decomposition and tracker premises. *)
Lemma primary_lics25_partial_loop_left_statement :
  forall M body loop P I A,
  (complete_instrument M -> loop_realizes loop M body ->
  admissible P ->
  (nonnegative I \/ forall g, normalized g -> expect I g <> +oo%E ->
    live_decay (M true) body (left g)) ->
  valid_partial A body Skip I ->
  (forall g, normalized g -> expect I g <> +oo%E ->
    (expect P (lift_left (M false) g) + expect A (lift_left (M true) g)
       <= expect I g)%E) -> valid_partial I loop Skip P).
Proof.
move => M b l Q I A cm rl aq safe step meas.
have ai := step.2.1; have aa := step.1.
have act : Some M <> None by discriminate.
have sem := @measured_loop_statement (Some M) None b Skip l Skip true_side I Q
  (or_introl act) (conj cm rl) (conj erefl erefl) ai aq.
apply: (proj1 (@partial_under_true_statement I Q l Skip)).
apply: sem => g ng _ finite.
pose tracker n h := state_le (left h) (live_state (M true) b n (left g)).
exists tracker; split; first by move => s.
split; last first.
  apply: measured_tail_left ng.1 _.
  by case: safe => h; [left | right; exact: h g ng finite].
move => n h wh track fh.
pose x := lift_left (M false) h; pose y := lift_left (M true) h.
have wx := lift_left_wf (M false) wh; have wy := lift_left_wf (M true) wh.
have [k [pk costk]] := valid_partial_substate step wy.
exists x, y, k; split; first exact: wx.
split; first exact: wy.
split; first exact: conj (lift_left_marginal (M false) wh) (lift_left_marginal (M true) wh).
split.
  move => s.
  have he := congr1 (fun f : S -> 'End(H) => f s) (@instrument_left_idle [the finType of (bool : Type)] M cm h wh).
  by move: he; rewrite big_bool /= addrC.
split; first exact: pk.
split.
- exact: (measured_live_order_left ng.1 wh wy (lift_left_marginal (M true) wh) track pk.2.2.2.2.2.2.1).
- apply: (le_trans (leeD (lexx _) costk)).
  apply: (@substate_exit_cost I A Q (lift_left (M false)) (lift_left (M true)) ai aa aq
    (@lift_left_wf (M false)) (@lift_left_wf (M true))
    (@local_lift_scale_left (M false)) (@local_lift_scale_left (M true)) meas h wh fh).
Qed.

Lemma primary_lics25_partial_loop_right_statement :
  forall M body loop P I A,
  (complete_instrument M -> loop_realizes loop M body ->
  admissible P ->
  (nonnegative I \/ forall g, normalized g -> expect I g <> +oo%E ->
    live_decay (M true) body (right g)) ->
  valid_partial A Skip body I ->
  (forall g, normalized g -> expect I g <> +oo%E ->
    (expect P (lift_right (M false) g) + expect A (lift_right (M true) g)
       <= expect I g)%E) -> valid_partial I Skip loop P).
Proof.
move => M b l Q I A cm rl aq safe step meas.
have ai := step.2.1; have aa := step.1.
have act : Some M <> None by discriminate.
have sem := @measured_loop_statement None (Some M) Skip b Skip l true_side I Q
  (or_intror act) (conj erefl erefl) (conj cm rl) ai aq.
apply: (proj1 (@partial_under_true_statement I Q Skip l)).
apply: sem => g ng _ finite.
pose tracker n h := state_le (right h) (live_state (M true) b n (right g)).
exists tracker; split; first by move => s.
split; last first.
  apply: measured_tail_right ng.1 _.
  by case: safe => h; [left | right; exact: h g ng finite].
move => n h wh track fh.
pose x := lift_right (M false) h; pose y := lift_right (M true) h.
have wx := lift_right_wf (M false) wh; have wy := lift_right_wf (M true) wh.
have [k [pk costk]] := valid_partial_substate step wy.
exists x, y, k; split; first exact: wx.
split; first exact: wy.
split.
  move => s.
  have he := congr1 (fun f : S -> 'End(H) => f s) (@instrument_right_idle [the finType of (bool : Type)] M cm h wh).
  by move: he; rewrite big_bool /= addrC.
split; first exact: conj (lift_right_marginal (M false) wh) (lift_right_marginal (M true) wh).
split; first exact: pk.
split.
- exact: (measured_live_order_right ng.1 wh wy (lift_right_marginal (M true) wh) track pk.2.2.2.2.2.2.2.1).
- apply: (le_trans (leeD (lexx _) costk)).
  apply: (@substate_exit_cost I A Q (lift_right (M false)) (lift_right (M true)) ai aa aq
    (@lift_right_wf (M false)) (@lift_right_wf (M true))
    (@local_lift_scale_right (M false)) (@local_lift_scale_right (M true)) meas h wh fh).
Qed.

Lemma primary_lics25_partial_loop_coupled_statement :
  forall M N b1 b2 l1 l2 I Q A,
  (complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  admissible Q ->
  (nonnegative I \/ forall g, normalized g -> expect I g <> +oo%E ->
    live_decay (M true) b1 (left g) \/ live_decay (N true) b2 (right g)) ->
  cost_measurement_property true_side M N I (fun o => if o then A else Q) ->
  valid_partial A b1 b2 I -> valid_partial I l1 l2 Q).
Proof.
move => M N b1 b2 l1 l2 I Q A cm cn rl rr aq safe meas step.
have ai := step.2.1; have aa := step.1.
have act : Some M <> None by discriminate.
have sem := @measured_loop_statement (Some M) (Some N) b1 b2 l1 l2 true_side I Q
  (or_introl act) (conj cm rl) (conj cn rr) ai aq.
apply: (proj1 (@partial_under_true_statement I Q l1 l2)).
apply: sem => g ng _ finite.
pose tracker n h := state_le (left h) (live_state (M true) b1 n (left g)) /\
                    state_le (right h) (live_state (N true) b2 n (right g)).
exists tracker; split; first by split => s.
split; last first.
  move => eps k0 ep.
  have tails : (nonnegative I \/ live_decay (M true) b1 (left g)) \/
      (nonnegative I \/ live_decay (N true) b2 (right g)).
    case: safe => [nn | hl]; first by left; left.
    by case: (hl g ng finite) => dh; [left; right | right; right].
  case: tails => decay.
  - have [n [later hb]] := @measured_tail_left M b1 I g ng.1 decay eps k0 ep.
    exists n; split => // h wh track; exact: hb h wh track.1.
  - have [n [later hb]] := @measured_tail_right N b2 I g ng.1 decay eps k0 ep.
    exists n; split => // h wh track; exact: hb h wh track.2.
move => n h wh track fh.
have adm o : admissible (if o : bool then A else Q) by case: o.
have [v [ec cost]] := @signed_cost_measurement_substate [the finType of (bool : Type)] M N I _ ai adm meas h wh fh.
pose x := v false; pose y := v true.
have wy := (ec true).2.2.1.
have [k [pk cw]] := valid_partial_substate step wy.
exists x, y, k; split; first exact: (ec false).2.2.1.
split; first exact: wy.
split; first exact: conj (ec false).2.2.2.1 (ec true).2.2.2.1.
split; first exact: conj (ec false).2.2.2.2 (ec true).2.2.2.2.
split; first exact: pk.
split.
- split.
  + exact: (measured_live_order_left ng.1 wh wy (ec true).2.2.2.1 track.1 pk.2.2.2.2.2.2.1).
  + exact: (measured_live_order_right ng.1 wh wy (ec true).2.2.2.2 track.2 pk.2.2.2.2.2.2.2.1).
- apply: (le_trans (leeD (lexx _) cw)).
  by move: cost; rewrite big_bool /= addeC.
Qed.

Definition branch_cost (A Q FT TF : assertion) (ij : (bool * bool)%type) :=
  if ij.1 then (if ij.2 then A else TF) else (if ij.2 then FT else Q).

Section IndependentGuard.
Variables (M N : bool -> semantics.kernel).

Definition guard_branch (g : joint_state) (wg : state_wf g) (ij : (bool * bool)%type) : joint_state :=
  mid (M ij.1) (N ij.2) wg.

Lemma guard_branch_wf (g : joint_state) (wg : state_wf g) ij : state_wf (guard_branch wg ij).
Proof. exact: mid_wf. Qed.

Section BranchCosts.
Variables (I A Q FT TF : assertion).
Local Notation B := (branch_cost A Q FT TF).
Hypotheses (ai : admissible I) (ab : forall ij, admissible (B ij)).
Hypothesis measured : forall h, normalized h -> expect I h <> +oo%E ->
  let g := fun o t => lift_left (M o) (lift_right (N t) h) in
  (expect Q (g false false) + expect A (g true true) +
   expect FT (g false true) + expect TF (g true false) <=
   expect I h)%E.

Lemma independent_guard_cost (g : joint_state) (wg : state_wf g) :
  expect I g <> +oo%E ->
  (\sum_ij expect (B ij) (guard_branch wg ij) <= expect I g)%E.
Proof.
move => finite.
have g0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz | mz].
- have gz := raw_mass0 wg mz.
  have zero_ij ij : guard_branch wg ij = (fun _ => 0).
    change (apply_kernel (product_kernel (M ij.1) (N ij.2)) g = (fun _ : S * S => (0 : 'End(J)))).
    by rewrite gz apply_kernel_zero.
  have zI : expect I g = 0%E.
    by rewrite /expect gz expect_zero_state.
  rewrite zI /expect.
  by rewrite big1 // => ij _; rewrite zero_ij expect_zero_state.
- have mp : 0 < mass g by rewrite lt_neqAle eq_sym mz g0.
  pose a := mass g.
  pose g1 := scale_state a^-1 g.
  have n1 : normalized g1 := normalize_state wg mp.
  have back : scale_state a g1 = g by apply/funext => s; rewrite /g1 /scale_state scalerA -rmorphM mulfV // rmorph1 scale1r.
  have ei := @expect_state_scale IJ J a I g1 g0 ai n1.1.
  rewrite back in ei.
  have aE : (0 < a%:E)%E by rewrite lte_fin.
  have fi : expect I g1 <> +oo%E.
    move => pinf; apply: finite.
    have einfo : assertion.expect I g1 = +oo%E := pinf.
    by rewrite /expect ei einfo (gt0_muley aE).
  have h := @measured g1 n1 fi.
  have row o t := @right_before_left (M o) (N t) g1 n1.1.
  rewrite /= !row in h.
  pose z (o t : bool) := assertion.expect (B (o, t)) (guard_branch n1.1 (o, t)).
  have h' : (z false false + z true true + z false true + z true false <= assertion.expect I g1)%E := h.
  have hn : (\sum_ij assertion.expect (B ij) (guard_branch n1.1 ij) <= assertion.expect I g1)%E.
    rewrite pair_bigV !big_bool.
    change (z true true + z true false + (z false true + z false false) <= assertion.expect I g1)%E.
    have rearrange (ra rq rft rtf : \bar R) :
      (ra + rtf + (rft + rq) = rq + ra + rft + rtf)%E.
      by rewrite (addeC ra rtf) addeACA (addeC rtf rft) (addeC ra rq)
        (addeC (rft + rtf)%E (rq + ra)%E) addeA.
    exact (eq_ind_r (fun r => is_true (r <= assertion.expect I g1)%E) h'
      (rearrange (z true true) (z false false) (z false true) (z true false))).
  have e0 : (0 <= a%:E)%E by rewrite lee_fin.
  have paid := lee_wpmul2l e0 hn.
  have mult : (a%:E * (\sum_ij assertion.expect (B ij) (guard_branch n1.1 ij)) =
      \sum_ij a%:E * assertion.expect (B ij) (guard_branch n1.1 ij))%E.
    apply: fin_num_sume_distrr; first by rewrite fin_numE.
    move => i j _ _.
    have pos o : (-oo < assertion.expect (B o) (guard_branch n1.1 o))%E.
      rewrite ltNye; apply/eqP.
      exact: (@expect_neginfty_excluded_statement IJ J _ _ (ab o) (guard_branch_wf n1.1 o)).
    exact: (ltninfty_adde_def (pos i) (pos j)).
  have ei_branch ij : (a%:E * assertion.expect (B ij) (guard_branch n1.1 ij))%E =
      assertion.expect (B ij) (guard_branch wg ij).
    rewrite -(@expect_state_scale IJ J a _ _ g0 (ab ij) (guard_branch_wf n1.1 ij)).
    congr (assertion.expect _ _).
    change (scale_state a (apply_kernel (product_kernel (M ij.1) (N ij.2)) g1) =
      apply_kernel (product_kernel (M ij.1) (N ij.2)) g).
    by rewrite -(@apply_kernel_scale IJ IJ J (product_kernel (M ij.1) (N ij.2)) g1 a n1.1) back.
  have big_eq : (\sum_ij a%:E * assertion.expect (B ij) (guard_branch n1.1 ij))%E =
      (\sum_ij assertion.expect (B ij) (guard_branch wg ij))%E.
    by apply: eq_bigr => ij _; exact: ei_branch.
  by move: paid; rewrite mult big_eq -ei.
Qed.

End BranchCosts.

Variables (b1 b2 : command).
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N).

Lemma independent_live_left n (g h : joint_state) (wh : state_wf h) (wg : state_wf g) :
  state_le (left h) (live_state (M true) b1 n (left g)) ->
  state_le (left (guard_branch wh (true, true)))
    (apply_kernel (M true) (live_state (M true) b1 n (left g))).
Proof.
move => hl.
apply: (@state_trans S H _ (apply_kernel (M true) (left h)) _).
- exact: (@measured_left M N cn h wh true true).
- have wl := @unary_iter_wf M b1 n (left g) (marginals_wf_statement wg).1.
  rewrite iter_live in wl.
  exact: (@apply_mono S S H (M true) _ _ (marginals_wf_statement wh).1 wl hl).
Qed.

Lemma independent_live_right n (g h : joint_state) (wh : state_wf h) (wg : state_wf g) :
  state_le (right h) (live_state (N true) b2 n (right g)) ->
  state_le (right (guard_branch wh (true, true)))
    (apply_kernel (N true) (live_state (N true) b2 n (right g))).
Proof.
move => hr.
apply: (@state_trans S H _ (apply_kernel (N true) (right h)) _).
- exact: (@measured_right M N cm h wh true true).
- have wr := @unary_iter_wf N b2 n (right g) (marginals_wf_statement wg).2.
  rewrite iter_live in wr.
  exact: (@apply_mono S S H (N true) _ _ (marginals_wf_statement wh).2 wr hr).
Qed.

End IndependentGuard.

Lemma continuation_enlargement M N b1 b2 l1 l2 y k dl dr h :
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  partial_coupling (mass y) (run b1 (left y)) (run b2 (right y)) k ->
  partial_coupling (mass k) dl dr h ->
  state_le dl (run l1 (left k)) -> state_le dr (run l2 (right k)) ->
  exists d e,
    partial_coupling (mass y) d e h /\
    (forall n, state_le (unaryLoopCuts_cut M b1 n (left k)) dl ->
       state_le (unaryLoopCuts_cut M b1 n (run b1 (left y))) d) /\
    (forall n, state_le (unaryLoopCuts_cut N b2 n (right k)) dr ->
       state_le (unaryLoopCuts_cut N b2 n (run b2 (right y))) e) /\
    state_le d (run l1 (run b1 (left y))) /\ state_le e (run l2 (run b2 (right y))).
Proof.
move => cm cn rl rr pk ph hl hr.
have [wkl wkr] := marginals_wf_statement pk.2.2.2.1.
pose ul := run b1 (left y); pose ur := run b2 (right y).
have wul : state_wf ul := pk.2.1.
have wur : state_wf ur := pk.2.2.1.
have dkl : state_le (left k) ul := pk.2.2.2.2.2.2.1.
have dkr : state_le (right k) ur := pk.2.2.2.2.2.2.2.1.
pose uL := fun s => ul s - left k s.
pose uR := fun s => ur s - right k s.
have wL : state_wf uL := residual_wf wul wkl dkl.
have wR : state_wf uR := residual_wf wur wkr dkr.
pose d := fun s => dl s + run l1 uL s.
pose e := fun s => dr s + run l2 uR s.
have eL : (fun s => left k s + uL s) = ul by apply/funext => s; rewrite addrC subrK.
have eR : (fun s => right k s + uR s) = ur by apply/funext => s; rewrite addrC subrK.
have runL := @run_add l1 (left k) uL wkl wL.
have runR := @run_add l2 (right k) uR wkr wR.
rewrite eL in runL; rewrite eR in runR.
have leL : state_le d (run l1 ul).
  move => s; rewrite runL /d.
  exact: levD (hl s) (lexx _).
have leR : state_le e (run l2 ur).
  move => s; rewrite runR /e.
  exact: levD (hr s) (lexx _).
have swL := run_preserves_state_statement l1 wL.
have swR := run_preserves_state_statement l2 wR.
have sL := run_preserves_state_statement l1 wul.
have sR := run_preserves_state_statement l2 wur.
have wd : state_wf d.
  have sd : summable d := summable_funD ph.2.1.2.1 swL.2.1.
  split; first by move => s; exact: psdlfD (ph.2.1.1 s) (swL.1 s).
  exact: conj sd (le_trans (raw_mass_mono_summable sd sL.2.1 leL) sL.2.2).
have we : state_wf e.
  have se : summable e := summable_funD ph.2.2.1.2.1 swR.2.1.
  split; first by move => s; exact: psdlfD (ph.2.2.1.1 s) (swR.1 s).
  exact: conj se (le_trans (raw_mass_mono_summable se sR.2.1 leR) sR.2.2).
have [kl kr] := marginals_mass_statement pk.2.2.2.1.
have extraL : mass d - mass dl <= mass ul - mass k.
  rewrite /d (raw_mass_add ph.2.1.2.1 swL.2.1) addrAC subrr add0r.
  apply: (le_trans (run_mass_le l1 wL)).
  by rewrite /uL (coupling.raw_mass_difference wkl.2.1 wul.2.1) kl.
have extraR : mass e - mass dr <= mass ur - mass k.
  rewrite /e (raw_mass_add ph.2.2.1.2.1 swR.2.1) addrAC subrr add0r.
  apply: (le_trans (run_mass_le l2 wR)).
  by rewrite /uR (coupling.raw_mass_difference wkr.2.1 wur.2.1) kr.
exists d, e; split.
- apply: (@partial_enlarge_budget S S H H _ _ dl d dr e h ph wd we pk.1).
  + exact: le_trans (state_le_mass wd sL leL) (le_trans (run_mass_le l1 wul) pk.2.2.2.2.1).
  + exact: le_trans (state_le_mass we sR leR) (le_trans (run_mass_le l2 wur) pk.2.2.2.2.2.1).
  + by move => s; rewrite /d -subv_ge0 addrAC subrr add0r -psdlfE; exact: swL.1.
  + by move => s; rewrite /e -subv_ge0 addrAC subrr add0r -psdlfE; exact: swR.1.
  + exact: le_trans (lerD extraL extraR) (residual_inequality pk.2.2.2.2.2.2.2.2).
- split; last split; last exact: conj leL leR.
  + move => n le.
    change (state_le (unaryLoopCuts_cut M b1 n ul) d).
    rewrite -eL (@cut_add M b1 n _ _ wkl wL) => s.
    exact: levD (le s) (@cut_run_le M b1 l1 cm rl n uL wL s).
  + move => n le.
    change (state_le (unaryLoopCuts_cut N b2 n ur) e).
    rewrite -eR (@cut_add N b2 n _ _ wkr wR) => s.
    exact: levD (le s) (@cut_run_le N b2 l2 cn rr n uR wR s).
Qed.

Lemma independent_sum_left (V : zmodType) (a b c d : V) :
  (a + b) + (c + d) = (d + c) + (b + a).
Proof. by rewrite (addrC a b) (addrC c d) (addrC (b + a) (d + c)). Qed.

Lemma independent_sum_right (V : zmodType) (a b c d : V) :
  (a + b) + (c + d) = (d + b) + (c + a).
Proof. exact: (eq_trans (addrACA a b c d) (independent_sum_left a c b d)). Qed.

Lemma independent_bool_sum (V : zmodType) (f : bool -> V) :
  \sum_i f i = f false + f true.
Proof. by rewrite big_bool addrC. Qed.

Lemma independent_pair_sum (V : zmodType) (f : (bool * bool)%type -> V) :
  \sum_ij f ij = (f (true, true) + f (true, false)) + (f (false, true) + f (false, false)).
Proof. by rewrite pair_bigV /= !big_bool. Qed.

Lemma no_positive_infinite_branch (T : realType) (O : finType) (f : O -> \bar T)
    (a : \bar T) (i : O) :
  (forall j, f j != -oo%E) ->
  (\sum_j f j <= a)%E -> a <> +oo%E -> f i <> +oo%E.
Proof.
move => finite_negative cost finite_total inf.
apply: finite_total; apply/eqP; rewrite -leye_eq.
have si : (\sum_j f j)%E = +oo%E.
  apply (proj2 (@esum_eqyP T O (index_enum O) xpredT f (fun j _ => finite_negative j))).
  exists i; split; [exact: mem_index_enum | done | exact: inf].
by move: cost; rewrite si.
Qed.

Lemma extra_cost_once (T : realType) (O : finType) (j : O) (a : \bar T) :
  (\sum_i (if i == j then a else 0))%E = a.
Proof.
rewrite (bigD1 j) //= eqxx.
have e : (\sum_(i | i != j) (if i == j then a else 0))%E = 0%E.
  apply: big1 => i neq.
  by rewrite (negbTE neq).
by rewrite e adde0.
Qed.

Lemma finite_cost_budget_once (T : realType) (O : finType) (f g : O -> \bar T)
    (j : O) (eps a : \bar T) :
  (forall i, (f i <= g i + (if i == j then eps else 0))%E) ->
  (\sum_i g i <= a)%E ->
  (\sum_i f i <= a + eps)%E.
Proof.
move => branch budget.
have bs : (\sum_i f i <= \sum_i (g i + (if i == j then eps else 0)))%E.
  by apply: lee_sum => i _; exact: branch.
rewrite big_split /= (@extra_cost_once T O j eps) in bs.
exact: (le_trans bs (leeD budget (lexx eps))).
Qed.

Section IndependentExecution.
Variables (M N : bool -> semantics.kernel) (b1 b2 l1 l2 : command).
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N)
  (rl : loop_realizes l1 M b1) (rr : loop_realizes l2 N b2).

Local Notation selected_branch := (@guard_branch M N _).

Local Notation selected_branch_wf := (@guard_branch_wf M N _).

Lemma guard_mass_partition g (wg : state_wf g) :
  \sum_ij mass (selected_branch wg ij) = mass g.
Proof.
rewrite pair_bigV /=.
exact: (@mids_mass [the finType of (bool : Type)] [the finType of (bool : Type)] M N cm cn g wg).
Qed.

Definition full_left (o : bool) (d : unary_state) := if o then run l1 (run b1 d) else d.
Definition full_right (o : bool) (d : unary_state) := if o then run l2 (run b2 d) else d.
Definition cut_left n (o : bool) (d : unary_state) := if o then unaryLoopCuts_cut M b1 n (run b1 d) else d.
Definition cut_right n (o : bool) (d : unary_state) := if o then unaryLoopCuts_cut N b2 n (run b2 d) else d.

Lemma full_left_wf o d : state_wf d -> state_wf (full_left o d).
Proof. by case: o => // wf; exact: (run_preserves_state_statement l1 (run_preserves_state_statement b1 wf)). Qed.
Lemma full_right_wf o d : state_wf d -> state_wf (full_right o d).
Proof. by case: o => // wf; exact: (run_preserves_state_statement l2 (run_preserves_state_statement b2 wf)). Qed.

Lemma cut_left_full n o d : state_wf d -> state_le (cut_left n o d) (full_left o d).
Proof. by case: o => [wd | _ s] //; exact: (@cut_run_le M b1 l1 cm rl n _ (run_preserves_state_statement b1 wd)). Qed.
Lemma cut_right_full n o d : state_wf d -> state_le (cut_right n o d) (full_right o d).
Proof. by case: o => [wd | _ s] //; exact: (@cut_run_le N b2 l2 cn rr n _ (run_preserves_state_statement b2 wd)). Qed.

Lemma full_left_partition g (wg : state_wf g) :
  (fun s => \sum_ij full_left ij.1 (left (selected_branch wg ij)) s) = run l1 (left g).
Proof.
have left_split o := @mids_left [the finType of (bool : Type)] (M o) N cn g wg.
have left_split2 o : (fun s => left (selected_branch wg (o, false)) s + left (selected_branch wg (o, true)) s) =
    apply_kernel (M o) (left g).
  apply/funext => s.
  exact (eq_trans (esym (@independent_bool_sum [the zmodType of 'End(H)]
    (fun t => left (selected_branch wg (o, t)) s)))
    (congr1 (fun f : S -> 'End(H) => f s) (left_split o))).
have wf o t := (marginals_wf_statement (selected_branch_wf wg (o, t))).1.
have body_split := @run_add b1 (left (selected_branch wg (true, false)))
  (left (selected_branch wg (true, true))) (wf true false) (wf true true).
have in_body := congr1 (run b1) (left_split2 true).
have split_body := eq_trans (esym in_body) body_split.
have loop_split := @run_add l1 _ _ (run_preserves_state_statement b1 (wf true false)) (run_preserves_state_statement b1 (wf true true)).
have split_next := eq_trans (congr1 (run l1) split_body) loop_split.
apply/funext => s.
refine (eq_trans (@independent_pair_sum [the zmodType of 'End(H)]
  (fun ij => full_left ij.1 (left (selected_branch wg ij)) s)) _).
rewrite (@loop_unfold M b1 l1 cm rl (left g) (marginals_wf_statement wg).1) /exit /unaryLoopCuts_next.
have ea := congr1 (fun f : S -> 'End(H) => f s) (esym (left_split2 false)).
have eb := congr1 (fun f : S -> 'End(H) => f s) split_next.
exact (eq_trans (independent_sum_left _ _ _ _) (esym (congr2 +%R ea eb))).
Qed.

Lemma full_right_partition g (wg : state_wf g) :
  (fun s => \sum_ij full_right ij.2 (right (selected_branch wg ij)) s) = run l2 (right g).
Proof.
have right_split t := @mids_right [the finType of (bool : Type)] M (N t) cm g wg.
have right_split2 t : (fun s => right (selected_branch wg (false, t)) s + right (selected_branch wg (true, t)) s) =
    apply_kernel (N t) (right g).
  apply/funext => s.
  exact (eq_trans (esym (@independent_bool_sum [the zmodType of 'End(H)]
    (fun o => right (selected_branch wg (o, t)) s)))
    (congr1 (fun f : S -> 'End(H) => f s) (right_split t))).
have wf o t := (marginals_wf_statement (selected_branch_wf wg (o, t))).2.
have body_split := @run_add b2 (right (selected_branch wg (false, true)))
  (right (selected_branch wg (true, true))) (wf false true) (wf true true).
have in_body := congr1 (run b2) (right_split2 true).
have split_body := eq_trans (esym in_body) body_split.
have loop_split := @run_add l2 _ _ (run_preserves_state_statement b2 (wf false true)) (run_preserves_state_statement b2 (wf true true)).
have split_next := eq_trans (congr1 (run l2) split_body) loop_split.
apply/funext => s.
refine (eq_trans (@independent_pair_sum [the zmodType of 'End(H)]
  (fun ij => full_right ij.2 (right (selected_branch wg ij)) s)) _).
rewrite (@loop_unfold N b2 l2 cn rr (right g) (marginals_wf_statement wg).2) /exit /unaryLoopCuts_next.
have ea := congr1 (fun f : S -> 'End(H) => f s) (esym (right_split2 false)).
have eb := congr1 (fun f : S -> 'End(H) => f s) split_next.
exact (eq_trans (independent_sum_right _ _ _ _) (esym (congr2 +%R ea eb))).
Qed.

Lemma cut_left_partition n g (wg : state_wf g) :
  (fun s => \sum_ij cut_left n ij.1 (left (selected_branch wg ij)) s) = unaryLoopCuts_cut M b1 n.+1 (left g).
Proof.
have left_split o := @mids_left [the finType of (bool : Type)] (M o) N cn g wg.
have left_split2 o : (fun s => left (selected_branch wg (o, false)) s + left (selected_branch wg (o, true)) s) =
    apply_kernel (M o) (left g).
  apply/funext => s.
  exact (eq_trans (esym (@independent_bool_sum [the zmodType of 'End(H)]
    (fun t => left (selected_branch wg (o, t)) s)))
    (congr1 (fun f : S -> 'End(H) => f s) (left_split o))).
have wf o t := (marginals_wf_statement (selected_branch_wf wg (o, t))).1.
have body_split := @run_add b1 (left (selected_branch wg (true, false)))
  (left (selected_branch wg (true, true))) (wf true false) (wf true true).
have in_body := congr1 (run b1) (left_split2 true).
have split_body := eq_trans (esym in_body) body_split.
have loop_split := @cut_add M b1 n _ _ (run_preserves_state_statement b1 (wf true false)) (run_preserves_state_statement b1 (wf true true)).
have split_next := eq_trans (congr1 (unaryLoopCuts_cut M b1 n) split_body) loop_split.
apply/funext => s.
refine (eq_trans (@independent_pair_sum [the zmodType of 'End(H)]
  (fun ij => cut_left n ij.1 (left (selected_branch wg ij)) s)) _).
match goal with |- ?lhs = _ =>
  change (lhs = apply_kernel (M false) (left g) s +
    unaryLoopCuts_cut M b1 n (run b1 (apply_kernel (M true) (left g))) s)
end.
have ea := congr1 (fun f : S -> 'End(H) => f s) (esym (left_split2 false)).
have eb := congr1 (fun f : S -> 'End(H) => f s) split_next.
exact (eq_trans (independent_sum_left _ _ _ _) (esym (congr2 +%R ea eb))).
Qed.

Lemma cut_right_partition n g (wg : state_wf g) :
  (fun s => \sum_ij cut_right n ij.2 (right (selected_branch wg ij)) s) = unaryLoopCuts_cut N b2 n.+1 (right g).
Proof.
have right_split t := @mids_right [the finType of (bool : Type)] M (N t) cm g wg.
have right_split2 t : (fun s => right (selected_branch wg (false, t)) s + right (selected_branch wg (true, t)) s) =
    apply_kernel (N t) (right g).
  apply/funext => s.
  exact (eq_trans (esym (@independent_bool_sum [the zmodType of 'End(H)]
    (fun o => right (selected_branch wg (o, t)) s)))
    (congr1 (fun f : S -> 'End(H) => f s) (right_split t))).
have wf o t := (marginals_wf_statement (selected_branch_wf wg (o, t))).2.
have body_split := @run_add b2 (right (selected_branch wg (false, true)))
  (right (selected_branch wg (true, true))) (wf false true) (wf true true).
have in_body := congr1 (run b2) (right_split2 true).
have split_body := eq_trans (esym in_body) body_split.
have loop_split := @cut_add N b2 n _ _ (run_preserves_state_statement b2 (wf false true)) (run_preserves_state_statement b2 (wf true true)).
have split_next := eq_trans (congr1 (unaryLoopCuts_cut N b2 n) split_body) loop_split.
apply/funext => s.
refine (eq_trans (@independent_pair_sum [the zmodType of 'End(H)]
  (fun ij => cut_right n ij.2 (right (selected_branch wg ij)) s)) _).
match goal with |- ?lhs = _ =>
  change (lhs = apply_kernel (N false) (right g) s +
    unaryLoopCuts_cut N b2 n (run b2 (apply_kernel (N true) (right g))) s)
end.
have ea := congr1 (fun f : S -> 'End(H) => f s) (esym (right_split2 false)).
have eb := congr1 (fun f : S -> 'End(H) => f s) split_next.
exact (eq_trans (independent_sum_right _ _ _ _) (esym (congr2 +%R ea eb))).
Qed.

Variables (I A Q FT TF : assertion).
Hypotheses (step : valid_partial A b1 b2 I)
  (late_left : valid_partial FT Skip (Sequence b2 l2) Q)
  (late_right : valid_partial TF (Sequence b1 l1) Skip Q).

Local Notation selected_cost := (branch_cost A Q FT TF).

Lemma branch_cost_adm ij : admissible (selected_cost ij).
Proof.
by case: ij => [[|] [|]]; [exact: step.1 | exact: late_right.1 |
  exact: late_left.1 | exact: late_left.2.1].
Qed.

Hypothesis measured : forall h, normalized h -> expect I h <> +oo%E ->
  let g := fun o t => lift_left (M o) (lift_right (N t) h) in
  (expect Q (g false false) + expect A (g true true) +
   expect FT (g false true) + expect TF (g true false) <=
   expect I h)%E.

Lemma independent_cut_joint (g0 : joint_state) (wg0 : state_wf g0) eps n t h
    (wh : state_wf h) :
  expect I h <> +oo%E ->
  state_le (left h) (live_state (M true) b1 t (left g0)) ->
  state_le (right h) (live_state (N true) b2 t (right g0)) ->
  (forall g, state_wf g ->
    state_le (left g) (live_state (M true) b1 (t + n)%N (left g0)) ->
    state_le (right g) (live_state (N true) b2 (t + n)%N (right g0)) ->
    ((-eps)%:E <= expect I g)%E) ->
  exists d e out, partial_coupling (mass h) d e out /\
    state_le (unaryLoopCuts_cut M b1 n (left h)) d /\
    state_le (unaryLoopCuts_cut N b2 n (right h)) e /\
    state_le d (run l1 (left h)) /\ state_le e (run l2 (right h)) /\
    (expect Q out <= expect I h + eps%:E)%E.
Proof.
elim: n t h wh => [t h wh _ hl hr tail | n ih t h wh fh hl hr tail].
- exists (fun _ => 0), (fun _ => 0), (fun _ => 0).
  split; first exact: (@partial_zero S S H H (mass h) (raw_mass_ge0 wh)).
  split; first by move => s.
  split; first by move => s.
  have [wl wr] := marginals_wf_statement wh.
  split; first by move => s; rewrite -psdlfE; exact: (run_preserves_state_statement l1 wl).1.
  split; first by move => s; rewrite -psdlfE; exact: (run_preserves_state_statement l2 wr).1.
  rewrite addn0 in tail.
  have lower : ((-eps)%:E <= assertion.expect I h)%E := tail h wh hl hr.
  have paid := leeD lower (lexx eps%:E).
  change (assertion.expect Q (fun _ => (0 : 'End(J))%R) <= assertion.expect I h + eps%:E)%E.
  rewrite expect_zero_state.
  by move: paid; rewrite -EFinD addNr.
- pose v := selected_branch wh.
  have wv := selected_branch_wf wh.
  have hc := @independent_guard_cost M N I A Q FT TF
    step.2.1 branch_cost_adm measured h wh fh.
  have ny a : expect (selected_cost a) (v a) != -oo%E.
    apply/eqP; exact: (@expect_neginfty_excluded_statement IJ J _ _ (branch_cost_adm a) (wv a)).
  have finite_ij (ij : (bool * bool)%type) := @no_positive_infinite_branch R _
    (fun a => expect (selected_cost a) (v a)) (expect I h) ij ny hc fh.
  have [k [pk ck]] := valid_partial_substate step (wv (true, true)).
  have wk := pk.2.2.2.1.
  have fk : expect I k <> +oo%E.
    move => inf; apply: (finite_ij (true, true)); apply/eqP; rewrite -leye_eq.
    have einfo : assertion.expect I k = +oo%E := inf.
    by move: ck; rewrite einfo.
  have kl : state_le (left k) (live_state (M true) b1 t.+1 (left g0)).
    have p := @unary_iter_wf M b1 t (left g0) (marginals_wf_statement wg0).1.
    rewrite iter_live in p.
    have sub := @independent_live_left M N b1 cn t g0 h wh wg0 hl.
    have run_le := @run_mono b1 _ _ (marginals_wf_statement (wv (true, true))).1
      (apply_kernel_wf (M true) p) sub.
    exact (@state_trans S H _ _ _ pk.2.2.2.2.2.2.1 run_le).
  have kr : state_le (right k) (live_state (N true) b2 t.+1 (right g0)).
    have p := @unary_iter_wf N b2 t (right g0) (marginals_wf_statement wg0).2.
    rewrite iter_live in p.
    have sub := @independent_live_right M N b2 cm t g0 h wh wg0 hr.
    have run_le := @run_mono b2 _ _ (marginals_wf_statement (wv (true, true))).2
      (apply_kernel_wf (N true) p) sub.
    exact (@state_trans S H _ _ _ pk.2.2.2.2.2.2.2.1 run_le).
  have later : forall g, state_wf g ->
      state_le (left g) (live_state (M true) b1 (t.+1 + n)%N (left g0)) ->
      state_le (right g) (live_state (N true) b2 (t.+1 + n)%N (right g0)) ->
      ((-eps)%:E <= expect I g)%E.
    by move => g wg; rewrite addSn -addnS; exact (tail g wg).
  have [dl [dr [z [pz [lowL [lowR [highL [highR cz]]]]]]]] := ih t.+1 k wk fk kl kr later.
  have [dl' [dr' [pz' [lowL' [lowR' [highL' highR']]]]]] :=
     continuation_enlargement cm cn rl rr pk pz highL highR.
  have ecost := le_trans cz (leeD ck (lexx eps%:E)).
  pose extra (ij : (bool * bool)%type) : \bar R := if ij == (true, true) then eps%:E else 0%E.
  have branches : forall ij : (bool * bool)%type, exists d e out, partial_coupling (mass (v ij)) d e out /\
      state_le (cut_left n ij.1 (left (v ij))) d /\
      state_le (cut_right n ij.2 (right (v ij))) e /\
      state_le d (full_left ij.1 (left (v ij))) /\
      state_le e (full_right ij.2 (right (v ij))) /\
      (expect Q out <= expect (selected_cost ij) (v ij) + extra ij)%E.
    move => [o p]; case: o; case: p.
    + exists dl', dr', z; exact: (conj pz' (conj (lowL' n lowL) (conj (lowR' n lowR)
         (conj highL' (conj highR' ecost))))).
    + have [l r] := marginals_wf_statement (wv (true, false)).
      have [o [po co]] := valid_partial_substate late_right (wv (true, false)).
      rewrite (@run_skip _ r) (@run_sequence b1 l1 _ l) in po.
      exists (run l1 (run b1 (left (v (true, false))))), (right (v (true, false))), o.
      split; first exact po.
      split; first exact: cut_left_full l.
      split; first by move => s.
      split; first by move => s.
      split; first by move => s.
      by rewrite /extra /branch_cost /= adde0.
    + have [l r] := marginals_wf_statement (wv (false, true)).
      have [o [po co]] := valid_partial_substate late_left (wv (false, true)).
      rewrite (@run_skip _ l) (@run_sequence b2 l2 _ r) in po.
      exists (left (v (false, true))), (run l2 (run b2 (right (v (false, true))))), o.
      split; first exact po.
      split; first by move => s.
      split; first exact: cut_right_full r.
      split; first by move => s.
      split; first by move => s.
      by rewrite /extra /branch_cost /= adde0.
    + have wf := wv (false, false).
      have [l r] := marginals_wf_statement wf.
      exists (left (v (false, false))), (right (v (false, false))), (v (false, false)).
      have ex : exact_coupling (left (v (false, false))) (right (v (false, false))) (v (false, false))
      := conj l (conj r (conj wf (conj erefl erefl))).
    split; first exact: exact_partial_mass ex.
      split; first by move => s.
      split; first by move => s.
      split; first by move => s.
      split; first by move => s.
    pose price := assertion.expect Q (v (false, false)).
    change (price <= price + 0)%E.
    exact (eq_ind_r (fun x => (price <= x)%E) (lexx price) (adde0 price)).
  have [d fitted] := choice branches.
  have [e accepted] := choice fitted.
  have [o branch_ok] := choice accepted.
  pose D := fun s => \sum_ij d ij s.
  pose E := fun s => \sum_ij e ij s.
  pose O := fun s => \sum_ij o ij s.
  have p ij := (branch_ok ij).1.
  have sd : summable D := finite_summable (fun ij => (p ij).2.1.2.1).
  have se : summable E := finite_summable (fun ij => (p ij).2.2.1.2.1).
  have kld : state_le D (run l1 (left h)).
    rewrite -(@full_left_partition h wh) => s.
    apply: lev_sum => ij _; exact: (branch_ok ij).2.2.2.1 s.
  have krd : state_le E (run l2 (right h)).
    rewrite -(@full_right_partition h wh) => s.
    apply: lev_sum => ij _; exact: (branch_ok ij).2.2.2.2.1 s.
  have wld := run_preserves_state_statement l1 (marginals_wf_statement wh).1.
  have wrd := run_preserves_state_statement l2 (marginals_wf_statement wh).2.
  have wd : state_wf D.
    split; first by exact: (@finite_positive _ S H d (fun ij => (p ij).2.1.1)).
    exact: conj sd (le_trans (raw_mass_mono_summable sd wld.2.1 kld) wld.2.2).
  have we : state_wf E.
    split; first by exact: (@finite_positive _ S H e (fun ij => (p ij).2.2.1.1)).
    exact: conj se (le_trans (raw_mass_mono_summable se wrd.2.1 krd) wrd.2.2).
  have pc := @finite_partial_budget _ S S H H _ _ _ _ p wd we _ (guard_mass_partition wh).
  exists D, E, O; split; first exact: pc.
  split.
    rewrite -(@cut_left_partition n h wh) => s.
    apply: lev_sum => ij _; exact: (branch_ok ij).2.1 s.
  split.
    rewrite -(@cut_right_partition n h wh) => s.
    apply: lev_sum => ij _; exact: (branch_ok ij).2.2.1 s.
  split; first exact: kld.
  split; first exact: krd.
  have wo ij := (p ij).2.2.2.1.
  have hm : \sum_ij mass (o ij) <= 1.
    by rewrite -(raw_mass_finite (fun ij => (wo ij).2.1)); exact: pc.2.2.2.1.2.2.
  rewrite /expect (expect_finite_signed_sum late_left.2.1 wo hm).
  have paid ij : (assertion.expect Q (o ij) <=
      assertion.expect (selected_cost ij) (v ij) + extra ij)%E := (branch_ok ij).2.2.2.2.2.
  exact (@finite_cost_budget_once R _ (fun ij => assertion.expect Q (o ij))
    (fun ij => assertion.expect (selected_cost ij) (v ij)) (true, true) eps%:E
    (assertion.expect I h) paid hc).
Qed.
End IndependentExecution.

(* Independent guards have two off-diagonal outcomes. The continuing side
   finishes alone there. These two one-sided premises permit unbounded Q. *)
Lemma independent_loop_statement :
  forall M N b1 b2 l1 l2
    (I A Q FT TF : assertion),
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  valid_partial A b1 b2 I ->
  valid_partial FT Skip (Sequence b2 l2) Q ->
  valid_partial TF (Sequence b1 l1) Skip Q ->
  (forall h, normalized h -> expect I h <> +oo%E ->
    let g := fun o t => lift_left (M o) (lift_right (N t) h) in
    (expect Q (g false false) + expect A (g true true) +
       expect FT (g false true) + expect TF (g true false) <= expect I h)%E) ->
  (forall g, normalized g -> expect I g <> +oo%E ->
    forall (eps : R) (k0 : nat), 0 < eps -> exists n, (k0 <= n)%N /\ forall h, state_wf h ->
    state_le (left h) (live_state (M true) b1 n (left g)) ->
    state_le (right h) (live_state (N true) b2 n (right g)) ->
    ((-eps)%:E <= expect I h)%E) ->
  valid_partial I l1 l2 Q.
Proof.
move => M N b1 b2 l1 l2 I A Q FT TF cm cn rl rr body fl fr meas safe.
split; first exact: body.2.1.
split; first exact: fl.2.1.
move => g ng.
case: (eqVneq (expect I g) +oo%E) => [inf | fin].
  exists (joint_run l1 l2 g); split; first exact (@joint_run_partial_witness l1 l2 g ng).
  by change (expect Q (joint_run l1 l2 g) <= expect I g)%E; rewrite inf leey.
have fi : expect I g <> +oo%E := elimN eqP fin.
have [wl wr] := marginals_wf_statement ng.1.
pose cl n := unaryLoopCuts_cut M b1 n (left g).
pose cr n := unaryLoopCuts_cut N b2 n (right g).
pose m n := mass (cl n) + mass (cr n) - 1.
have wl_n n := @unaryLoopCuts_cut_wf M b1 cm n _ wl.
have wr_n n := @unaryLoopCuts_cut_wf N b2 cn n _ wr.
have il := @cut_mass_nondecreasing M b1 cm (left g) wl.
have ir := @cut_mass_nondecreasing N b2 cn (right g) wr.
have inc : nondecreasing_seq m by move => i j ij; rewrite /m lerD2r; exact: lerD (il i j ij) (ir i j ij).
have cvg : m @ \oo --> (mass (run l1 (left g)) + mass (run l2 (right g)) - 1).
  apply: cvgB; last exact: cvg_cst.
  exact: cvgD (@cut_mass_run_cvg M b1 l1 cm rl (left g) wl)
    (@cut_mass_run_cvg N b2 l2 cn rr (right g) wr).
have wd := run_preserves_state_statement l1 wl.
have we := run_preserves_state_statement l2 wr.
apply: (@partial_prefix_limit _ _ H H _ _ Q (expect I g) m wd we fl.2.1 inc cvg).
move => eps ep n.
have [k [nk test]] := safe g ng fi eps n ep.
have tail h : state_wf h ->
    state_le (left h) (live_state (M true) b1 (0 + k)%N (left g)) ->
    state_le (right h) (live_state (N true) b2 (0 + k)%N (right g)) ->
    ((-eps)%:E <= expect I h)%E.
  by rewrite add0n; exact: test h.
have sameL : state_le (left g) (live_state (M true) b1 0 (left g)) by move => s.
have sameR : state_le (right g) (live_state (N true) b2 0 (right g)) by move => s.
have [d [e [out [pc [bd [be [dl [dr cost]]]]]]]] :=
  @independent_cut_joint M N b1 b2 l1 l2 cm cn rl rr I A Q FT TF body fl fr meas
  g ng.1 eps k 0%N g ng.1 fi sameL sameR tail.
have wo := pc.2.2.2.1.
have ld : state_le (left out) (run l1 (left g)).
  exact (@state_trans S H _ _ _ pc.2.2.2.2.2.2.1 dl).
have rd : state_le (right out) (run l2 (right g)).
  exact (@state_trans S H _ _ _ pc.2.2.2.2.2.2.2.1 dr).
exists (Summable.build wo.2.1); split.
- exact: marginals_finite_dominated wo ld rd.
split; first exact: cost.
change (m n <= mass out).
apply: (le_trans (inc n k nk)).
rewrite ng.2 in pc.
rewrite /m lerBlDr (addrC (mass out) 1).
apply: (le_trans (lerD (state_le_mass (wl_n k) pc.2.1 bd)
    (state_le_mass (wr_n k) pc.2.2.1 be))).
exact: pc.2.2.2.2.2.2.2.2.
Qed.

Local Lemma kernel_pair_pullback_bounded (K L : kernel)
    (A : joint_observable) (M : R) :
  0 < M ->
  (forall j, ( - (M%:C : C)) *: (\1 : 'End(Hjoint)) ⊑ A j /\ A j ⊑ M%:C *: (\1 : 'End(Hjoint))) ->
  forall st, kernel_pullback_left K (kernel_pullback_right L A) st =
    sum (fun uv => ((product_kernel K L) st uv)^*o (A uv)).
Proof.
move => m0 bound st.
rewrite (sum_curry (@bounded_wp_row_summable _ _ Hjoint (product_kernel K L) A M m0 bound st)).
apply: eq_sum => u; rewrite /kernel_pullback_right.
have rs : summable (fun v => tensor_map (\:1 : 'SO(Hq)) (dualso (L st.2 v)) (A (u, v))).
  have sf := @bounded_wp_row_summable _ _ Hjoint
    (product_kernel (@skip_sem S Hq) L) A M m0 bound (u, st.2).
  have inj : injective (fun v : S => (u, v)) by move => v w [].
  have h := summable_injective_restrict inj sf.
  have e : (fun v : S => ((product_kernel (@skip_sem S Hq) L) (u, st.2) (u, v))^*o (A (u, v))) =
    (fun v => tensor_map (\:1 : 'SO(Hq)) (dualso (L st.2 v)) (A (u, v))).
    by apply/funext => v; rewrite product_kernelE skip_semE eqxx dualso_tens dualso1.
  by rewrite e in h.
rewrite (cvg_linearP_sum (f := fun X : 'End(Hjoint) => tensor_map (dualso (K st.1 u)) (\:1 : 'SO(Hq)) X)).
- by move => a x y; rewrite linearP.
- exact: norm_bounded_cvg rs.
- apply: eq_sum => v; rewrite product_kernelE dualso_tens.
  change (tensor_map (dualso (K st.1 u)) (\:1 : 'SO(Hq))
    (tensor_map (\:1 : 'SO(Hq)) (dualso (L st.2 v)) (A (u, v))) =
    tensor_map (dualso (K st.1 u)) (dualso (L st.2 v)) (A (u, v))).
  by rewrite -comp_soE superop.tenso_comp comp_so1l comp_so1r.
Qed.

Local Lemma bounded_kernel_pair_pullback (K L : kernel) (A : joint_observable) :
  joint_bounded A -> joint_bounded (kernel_pullback_left K (kernel_pullback_right L A)).
Proof.
move => b.
have [M [m0 bm]] := bounded_positive_bound b.
split.
- move => st; split; last by [].
  change (kernel_pullback_left K (kernel_pullback_right L A) st \is hermlf).
  rewrite (kernel_pair_pullback_bounded K L m0 bm).
  exact: (@bounded_wp_hermitian _ _ Hjoint (product_kernel K L) A M m0 bm st).
- exists (2 * M); split; first by rewrite mulr_ge0 ?(ltW m0).
  move => st.
  change ((- (2*M)%:C) *: (\1 : 'End(Hjoint)) ⊑ kernel_pullback_left K (kernel_pullback_right L A) st /\
    kernel_pullback_left K (kernel_pullback_right L A) st ⊑ (2*M)%:C *: (\1 : 'End(Hjoint))).
  rewrite (kernel_pair_pullback_bounded K L m0 bm).
  exact: (@bounded_wp_limits _ _ Hjoint (product_kernel K L) A M m0 bm st).
Qed.

Local Lemma bounded_kernel_pair_pairing (K L : kernel) (A : joint_observable) g :
  joint_bounded A -> forall wg : state_wf g,
  reward_expect (kernel_pullback_left K (kernel_pullback_right L A)) g = reward_expect A (mid K L wg).
Proof.
move => b wg.
have [M [m0 bm]] := bounded_positive_bound b.
have hermA uv : A uv \is hermlf := (b.1 uv).1.
have h := @bounded_kernel_pairing _ _ Hjoint (product_kernel K L) A (state_of_wf wg) M m0 hermA bm.
rewrite /reward_expect /mid.
under eq_sum do rewrite (kernel_pair_pullback_bounded K L m0 bm).
exact (congr1 (fun z : C => Re z) h).
Qed.

Local Lemma bounded_finite_observable_sum (O : finType) (A : O -> joint_observable) :
  (forall o, joint_bounded (A o)) -> joint_bounded (fun st => \sum_o A o st).
Proof.
move => b.
have [n bounds] := choice (fun o => bounded_positive_bound (b o)).
split.
- move => st; split; last by [].
  change ((\sum_o A o st) \is hermlf).
  apply/hermlfP; rewrite linear_sum/=.
  by apply: eq_bigr => o _; exact: (hermlf_adjE ((b o).1 st).1).
- exists (\sum_o n o); split; first by apply: sumr_ge0 => o _; exact: ltW (bounds o).1.
  move => st.
  change ((- (\sum_o n o)%:C) *: (\1 : 'End(Hjoint)) ⊑ \sum_o A o st /\
    \sum_o A o st ⊑ (\sum_o n o)%:C *: (\1 : 'End(Hjoint))).
  rewrite -rmorphN -sumrN !rmorph_sum !scaler_suml; split;
    apply: lev_sum => o _.
  + by rewrite rmorphN; exact: ((bounds o).2 st).1.
  + exact: ((bounds o).2 st).2.
Qed.

Local Lemma bounded_complement (A : joint_observable) :
  joint_bounded A -> joint_bounded (complement A).
Proof.
move => b.
have h := @affine_observable_bounded _ Hjoint A 1 b.
by move: h; rewrite rmorph1 scale1r.
Qed.

Local Lemma bounded_complement_cost (A : joint_observable) g :
  joint_bounded A -> state_wf g ->
  expect (embed (complement A)) g = (raw_mass g - reward_expect A g)%:E.
Proof.
move => b wg.
rewrite /expect (bounded_expect_statement (bounded_complement b) wg).
have ta := bounded_trace_summable b wg.1 wg.2.1.
have tg := trace_summable wg.2.1.
have eqtrace : (fun i => \Tr (complement A i \o g i)) =
    (fun i => \Tr(g i) - \Tr(A i \o g i)).
  by apply/funext => i; rewrite /complement comp_lfunDl comp_lfunNl comp_lfun1l linearB.
rewrite eqtrace.
change ((Re (sum (Summable.build tg - Summable.build ta)))%:E =
  (raw_mass g - reward_expect A g)%:E).
by rewrite summable_sumB raddfB.
Qed.

Local Lemma bounded_reward_sum (O : finType) (A : O -> joint_observable) g :
  (forall o, joint_bounded (A o)) -> state_wf g ->
  reward_expect (fun st => \sum_o A o st) g = \sum_o reward_expect (A o) g.
Proof.
move => bh wg; rewrite /reward_expect.
under eq_sum do rewrite linear_suml/= linear_sum/=.
rewrite (raw_sum_finite (fun o => bounded_trace_summable (bh o) wg.1 wg.2.1)).
exact: raddf_sum.
Qed.

Local Lemma constant_one_expect (g : joint_state) : state_wf g ->
  expect (constant 1) g = (raw_mass g)%:E.
Proof.
move => wg.
rewrite /expect (bounded_expect_statement (@constant_observable_bounded _ Hjoint 1) wg).
exact: (congr1 (fun r : R => r%:E) (eq_trans (reward_constant 1 wg.2.1) (mul1r _))).
Qed.

Lemma primary_popl20_reward_rqpd_case_independent_from_finite :
  (forall (O : finType)
    (G : side_condition) (P Q : assertion) (A : O -> assertion)
    (b1 b2 : O -> command) c1 c2,
  admissible P -> admissible Q ->
  (forall i, valid_partial (A i) (b1 i) (b2 i) Q) ->
  (forall g, normalized g -> G g -> expect P g <> +oo%E ->
    exists u : O -> joint_state,
      (forall i, state_wf (u i)) /\
      (\sum_i mass (u i) <= 1) /\
      sum_unary (fun i => run (b1 i) (left (u i))) = run c1 (left g) /\
      sum_unary (fun i => run (b2 i) (right (u i))) = run c2 (right g) /\
      (\sum_i expect (A i) (u i) <= expect P g)%E) ->
  partial_under G P c1 c2 Q) -> (forall (O T : finType)
  (selected : O -> T -> bool) (M : O -> kernel)
  (N : T -> kernel) (b1 : O -> command) (b2 : T -> command)
  c1 c2 A B,
  (forall o t, (selected o t) -> joint_bounded (A o t)) ->
  (complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  admissible (embed (complement B)) ->
  ((exists o t, ~~ selected o t) -> le (embed (complement B)) (constant 1)) ->
  (forall o t, selected o t -> valid_partial (embed (complement (A o t))) (b1 o) (b2 t) (embed (complement B))) ->
  valid_partial (embed (complement (independent_pre selected M N A))) c1 c2 (embed (complement B)))).
Proof.
move => finite O T selected M N b1 b2 c1 c2 A B ba cm cn rc1 rc2 aq miss branches.
pose OT := [the finType of (O * T)%type].
pose reward0 (ot : OT) : joint_observable :=
  if selected ot.1 ot.2 then A ot.1 ot.2 else fun _ => 0.
pose term0 (ot : OT) : joint_observable :=
  if selected ot.1 ot.2 then kernel_pullback_left (M ot.1) (kernel_pullback_right (N ot.2) (A ot.1 ot.2))
  else fun _ => 0.
pose Q := embed (complement B).
pose E := fun ot : OT => embed (complement (reward0 ot)).
pose P := embed (complement (independent_pre selected M N A)).
have zbound : joint_bounded (fun _ => 0).
  have bz := @constant_observable_bounded [the countType of (S*S)%type] Hjoint 0.
  have e : (fun _ : (S*S)%type => (0 : 'End(Hjoint))) = fun _ => (0 : R)%:C *: (\1 : 'End(Hjoint)).
    by apply/funext => i; rewrite rmorph0 scale0r.
  by rewrite e.
have pick (k : bool) (X : joint_observable) : (k -> joint_bounded X) ->
    joint_bounded (if k then X else fun _ => 0).
  by case: k => b; [exact: b isT | exact: zbound].
have b0 ot : joint_bounded (reward0 ot) := @pick (selected ot.1 ot.2) (A ot.1 ot.2) (ba ot.1 ot.2).
have bt ot : joint_bounded (term0 ot) := @pick (selected ot.1 ot.2)
  (kernel_pullback_left (M ot.1) (kernel_pullback_right (N ot.2) (A ot.1 ot.2)))
  (fun so => @bounded_kernel_pair_pullback (M ot.1) (N ot.2) (A ot.1 ot.2) (ba ot.1 ot.2 so)).
have ep : independent_pre selected M N A = fun st => \sum_ot term0 ot st.
  apply/funext => st; rewrite /independent_pre pair_bigV.
  apply: eq_bigr => o _; apply: eq_bigr => t _.
  by rewrite /term0 /=; case: (selected o t).
have bp : joint_bounded (independent_pre selected M N A).
  by rewrite ep; exact: bounded_finite_observable_sum bt.
have ap : admissible P := admissible_bounded_statement (bounded_complement bp).
have valid ot : valid_partial (E ot) (b1 ot.1) (b2 ot.2) Q.
  rewrite /E /reward0; case s : (selected ot.1 ot.2); first exact: branches ot.1 ot.2 s.
  have ec : embed (complement (fun _ => 0)) = constant 1.
    by apply/funext => st; rewrite /complement /constant /embed /embed /assertion.embed /block_embed subr0 rmorph1 scale1r.
  rewrite ec; split.
  - exact: admissible_bounded_statement (@constant_observable_bounded [the countType of (S*S)%type] Hjoint 1).
  - split; first exact: aq.
    move => g ng.
    pose out := joint_run (b1 ot.1) (b2 ot.2) g.
    have po : partial_witness (b1 ot.1) (b2 ot.2) g out :=
      @joint_run_partial_witness (b1 ot.1) (b2 ot.2) g ng.
    exists out; split; first exact: po.
    have ord := miss (ex_intro _ ot.1 (ex_intro _ ot.2 (negbT s))).
    have bc := @constant_observable_bounded [the countType of (S*S)%type] Hjoint 1.
    have ac : admissible (constant 1 : assertion) := admissible_bounded_statement bc.
    have wo := po.2.2.2.1.
    have mono := @expect_mono_statement _ _ Q (constant 1) out aq ac wo ord.
    apply: (le_trans mono).
    change ((expect (constant 1) out <= expect (constant 1) g)%E).
    rewrite (constant_one_expect wo) (constant_one_expect ng.1) ng.2 lee_fin.
    exact: wo.2.2.
have v := @finite OT true_side P Q E (fun ot => b1 ot.1) (fun ot => b2 ot.2) c1 c2 ap aq valid.
have under : partial_under true_side P c1 c2 Q.
  apply: v => g ng _ fin.
  pose middle (ot : OT) := mid (M ot.1) (N ot.2) ng.1.
  have wm ot : state_wf (middle ot) := mid_wf (M ot.1) (N ot.2) ng.1.
  have mm : \sum_ot raw_mass (middle ot) = raw_mass g.
    rewrite pair_bigV; exact (@mids_mass O T M N cm cn g ng.1).
  exists middle; split; first exact: wm.
  split; first by rewrite mm ng.2.
  split.
  - rewrite (rc1 _ (marginals_wf_statement ng.1).1); apply/funext => s; rewrite /sum_unary pair_bigV /=.
    apply: eq_bigr => o _.
    have h := @run_finite T (b1 o) (fun t => left (middle (o, t))) (fun t => (marginals_wf_statement (wm (o, t))).1).
    have e := @mids_left T (M o) N cn g ng.1.
    by rewrite -(congr1 (fun f : S -> 'End(Hq) => f s) h) e.
  - split.
    + rewrite (rc2 _ (marginals_wf_statement ng.1).2); apply/funext => s; rewrite /sum_unary pair_bigV /= exchange_big.
      apply: eq_bigr => t _.
      have h := @run_finite O (b2 t) (fun o => right (middle (o, t))) (fun o => (marginals_wf_statement (wm (o, t))).2).
      have e := @mids_right O M (N t) cm g ng.1.
      by rewrite -(congr1 (fun f : S -> 'End(Hq) => f s) h) e.
    + rewrite /P (bounded_complement_cost bp ng.1) ep (bounded_reward_sum bt ng.1).
      have branch_cost : (\sum_ot expect (E ot) (middle ot))%E =
          (\sum_ot (raw_mass (middle ot) - reward_expect (reward0 ot) (middle ot))%:E)%E.
        by apply: eq_bigr => ot _; exact: (bounded_complement_cost (b0 ot) (wm ot)).
      rewrite branch_cost sumEFin sumrB mm lee_fin.
      have cost ot : reward_expect (term0 ot) g = reward_expect (reward0 ot) (middle ot).
        rewrite /term0 /reward0; case s : (selected ot.1 ot.2).
        - exact (@bounded_kernel_pair_pairing (M ot.1) (N ot.2) (A ot.1 ot.2) g
            (ba ot.1 ot.2 s) ng.1).
        - have zero_price (h : joint_state) : reward_expect (fun _ => 0) h = 0.
            rewrite /reward_expect.
            under eq_sum do rewrite comp_lfun0l linear0.
            by rewrite summable_sum_cst0 /=.
          by rewrite !zero_price.
      have summed_cost : \sum_ot reward_expect (term0 ot) g =
          \sum_ot reward_expect (reward0 ot) (middle ot).
        by apply: eq_bigr => ot _; exact: cost.
      by rewrite summed_cost.
have [_ [_ steps]] := under.
exact: (conj ap (conj aq (fun g ng => steps g ng I))).
Qed.

Lemma primary_popl20_reward_rqpd_case_independent_statement :
  forall (O T : finType)
  (selected : O -> T -> bool) (M : O -> kernel)
  (N : T -> kernel) (b1 : O -> command) (b2 : T -> command)
  c1 c2 A B,
  (forall o t, (selected o t) -> joint_bounded (A o t)) ->
  (complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  admissible (embed (complement B)) ->
  ((exists o t, ~~ selected o t) -> le (embed (complement B)) (constant 1)) ->
  (forall o t, selected o t -> valid_partial (embed (complement (A o t))) (b1 o) (b2 t) (embed (complement B))) ->
  valid_partial (embed (complement (independent_pre selected M N A))) c1 c2 (embed (complement B))).
Proof. exact (primary_popl20_reward_rqpd_case_independent_from_finite finite_case_statement). Qed.

Local Lemma diagonal_loop_pre (M N : bool -> kernel) (A B : joint_observable) :
  independent_loop_pre M N A B =
  independent_pre (fun (o t : bool) => o == t) M N (fun o _ => if o then B else A).
Proof.
apply/funext => st.
by rewrite /independent_loop_pre /independent_pre !big_bool /= !addr0 !add0r addrC.
Qed.

Local Lemma diagonal_cost (m00 m11 m01 m10 ra rb : R) :
  m00 - ra + (m11 - rb) + m01 + m10 = (m11 + m10) + (m01 + m00) - (rb + ra).
Proof. by ring. Qed.

Local Lemma post_complement_trivial (A : joint_observable) c d : effect A ->
  valid_partial (constant 1) c d (embed (complement A)).
Proof.
move => ea; have ce := complement_effect ea; have bec := (effect_cost ce).2.
split; first exact: admissible_nonnegative_statement (constant_nonnegative ler01).
split; first exact: admissible_bounded_statement bec.
move => g ng.
pose out := joint_run c d g.
have po : partial_witness c d g out := @joint_run_partial_witness c d g ng.
have wo := po.2.2.2.1.
exists out; split; first exact: po.
rewrite (constant_one_expect ng.1) ng.2 /expect (bounded_expect_statement bec wo) lee_fin.
exact: (le_trans (@reward_mass _ Hjoint (complement A) out ce wo) wo.2.2).
Qed.

Lemma primary_popl20_reward_rqpd_loop_independent_from_independent :
  (forall M N b1 b2 l1 l2
    (I A Q FT TF : assertion),
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  valid_partial A b1 b2 I ->
  valid_partial FT Skip (Sequence b2 l2) Q ->
  valid_partial TF (Sequence b1 l1) Skip Q ->
  (forall h, normalized h -> expect I h <> +oo%E ->
    let g := fun o t => lift_left (M o) (lift_right (N t) h) in
    (expect Q (g false false) + expect A (g true true) +
       expect FT (g false true) + expect TF (g true false) <= expect I h)%E) ->
  (forall g, normalized g -> expect I g <> +oo%E ->
    forall (eps : R) (k0 : nat), 0 < eps -> exists n, (k0 <= n)%N /\ forall h, state_wf h ->
    state_le (left h) (live_state (M true) b1 n (left g)) ->
    state_le (right h) (live_state (N true) b2 n (right g)) ->
    ((-eps)%:E <= expect I h)%E) ->
  valid_partial I l1 l2 Q) -> (forall M N body1 body2 loop1 loop2 A B,
  (effect B) ->
  (complete_instrument M -> complete_instrument N ->
  loop_realizes loop1 M body1 -> loop_realizes loop2 N body2 ->
  effect A ->
  valid_partial (embed (complement B)) body1 body2 (embed (complement (independent_loop_pre M N A B))) ->
  valid_partial (embed (complement (independent_loop_pre M N A B))) loop1 loop2 (embed (complement A)))).
Proof.
move => rule M N b1 b2 l1 l2 A B eb cm cn rl1 rl2 ea body.
pose J := independent_loop_pre M N A B.
pose P := embed (complement J).
pose Q := embed (complement A).
have eW (o t : bool) : o == t -> effect (if o then B else A).
  by case: o.
have ej : effect J.
  rewrite /J diagonal_loop_pre.
  exact (@pre_effect [the finType of (bool : Type)] [the finType of (bool : Type)]
    (fun o t => o == t) M N (fun o _ => if o then B else A) eW cm cn).
apply: (@rule M N b1 b2 l1 l2 P (embed (complement B)) Q (constant 1) (constant 1)
  cm cn rl1 rl2 body (post_complement_trivial Skip (Sequence b2 l2) ea)
  (post_complement_trivial (Sequence b1 l1) Skip ea)).
- move => g [wg mg] _ /=.
  pose m o t := mid (M o) (N t) wg.
  have wm o t : state_wf (m o t) := mid_wf (M o) (N t) wg.
  have hm o t : lift_left (M o) (lift_right (N t) g) = m o t := right_before_left (M o) (N t) wg.
  rewrite !hm (constant_one_expect (wm false true)) (constant_one_expect (wm true false)).
  rewrite /P /Q (bounded_complement_cost (effect_bounded ej) wg)
    (bounded_complement_cost (effect_bounded ea) (wm false false))
    (bounded_complement_cost (effect_bounded eb) (wm true true)).
  rewrite -!EFinD lee_fin.
  have total := @mids_mass [the finType of (bool : Type)] [the finType of (bool : Type)] M N cm cn g wg.
  rewrite !big_bool /= in total.
  have rewJ : reward_expect J g = reward_expect B (m true true) + reward_expect A (m false false).
    rewrite /J diagonal_loop_pre.
    rewrite (@pre_pairing [the finType of (bool : Type)] [the finType of (bool : Type)]
      (fun o t => o == t) M N (fun o _ => if o then B else A) eW g wg).
    rewrite !big_bool.
    change ((reward_expect B (m true true) + 0) + (0 + reward_expect A (m false false)) =
      reward_expect B (m true true) + reward_expect A (m false false)).
    by rewrite addr0 add0r.
  pose m00 := raw_mass (m false false).
  pose m01 := raw_mass (m false true).
  pose m10 := raw_mass (m true false).
  pose m11 := raw_mass (m true true).
  pose ra := reward_expect A (m false false).
  pose rb := reward_expect B (m true true).
  change (m00 - ra + (m11 - rb) + m01 + m10 <= raw_mass g - reward_expect J g).
  change ((m11 + m10) + (m01 + m00) = raw_mass g) in total.
  change (reward_expect J g = rb + ra) in rewJ.
  rewrite rewJ.
  have eq := diagonal_cost m00 m11 m01 m10 ra rb.
  exact: (eq_ind_r (fun v : R => is_true (v <= raw_mass g - (rb + ra)))
    (lexx _) (eq_trans eq (congr1 (fun v => v - (rb + ra)) total))).
- move => g ng _ eps k0 heps.
  exists k0; split; first exact: leqnn.
  move => h wh _ _.
  apply: le_trans (expect_nonnegative_statement (effect_cost (complement_effect ej)).1 wh).
  by rewrite lee_fin oppr_le0; exact: ltW heps.
Qed.

Lemma primary_popl20_reward_rqpd_loop_independent_statement :
  forall M N body1 body2 loop1 loop2 A B,
  (effect B) ->
  (complete_instrument M -> complete_instrument N ->
  loop_realizes loop1 M body1 -> loop_realizes loop2 N body2 ->
  effect A ->
  valid_partial (embed (complement B)) body1 body2 (embed (complement (independent_loop_pre M N A B))) ->
  valid_partial (embed (complement (independent_loop_pre M N A B))) loop1 loop2 (embed (complement A))).
Proof.
exact (primary_popl20_reward_rqpd_loop_independent_from_independent independent_loop_statement).
Qed.

(* Translations from the source calculi *)

(* Transfers from the source calculi. The proof arguments for these targets
   use the forward interpretation of their source judgments. *)
Lemma lics25_derivation_adaptation_statement :
  forall P Q c1 c2,
  partial_derives P c1 c2 Q -> derives P c1 c2 Q.
Proof.
move => P Q c1 c2 d;
  apply: core_completeness_statement.
exact: (partial_calculus_soundness_statement d).2.2.
Qed.
Lemma popl20_expectation_derivation_adaptation_statement :
  forall A B c1 c2,
  rqpd_derives true_side A c1 c2 B ->
  derives (embed (complement A)) c1 c2 (embed (complement B)).
Proof.
move => A B c1 c2 d;
  apply: core_completeness_statement;
  apply: rqpd_to_partial_statement.
apply: rqpd_valid_from_under.
exact: rqpd_calculus_soundness_statement d.
Qed.
Lemma popl20_projection_derivation_adaptation_statement :
  forall X Y c1 c2,
  projective_derives X c1 c2 Y ->
  derives (projective X) c1 c2 (projective Y).
Proof.
move => X Y c1 c2 d; apply: core_completeness_statement.
exact: (projective_to_partial_statement (projective_calculus_soundness_statement d)).
Qed.

Lemma reward_calculus_under_statement :
  forall G A B c1 c2,
  rqpd_derives G A c1 c2 B ->
  partial_under G (embed (complement A)) c1 c2 (embed (complement B)).
Proof. by move => G A B c d der; apply: rqpd_under_to_partial_statement; exact: rqpd_calculus_soundness_statement. Qed.

Lemma projective_calculus_statement :
  forall X Y c1 c2,
  projective_derives X c1 c2 Y ->
  valid_partial (projective X) c1 c2 (projective Y).
Proof. by move => X Y c d der; apply: projective_to_partial_statement; exact: projective_calculus_soundness_statement. Qed.

Lemma lics25_side_derivation_adaptation_statement :
  forall G P Q c1 c2,
  partial_derives_under G P c1 c2 Q -> partial_under G P c1 c2 Q.
Proof.
move => G P Q c d der.
have [np [nq valid]] := partial_conditioned_soundness_statement der.
exact: (conj (admissible_nonnegative_statement np) (conj (admissible_nonnegative_statement nq) valid)).
Qed.

Lemma popl20_reward_kernel_derivation_adaptation_statement :
  forall H K G A E F B, @rqpd_kernel_derives H K G A E F B ->
  kernel_partial_under G (kernel_complement A) E F (kernel_complement B).
Proof.
move => H K G A E F B der.
have [ab v] := rqpd_kernel_soundness_statement der.
exact: (@kernel_reward_partial S S H K G A B E F (fun st => (ab st).1) (fun st => (ab st).2) v).
Qed.

Lemma popl20_projective_kernel_derivation_adaptation_statement :
  forall H K G X E F Y, @projective_kernel_derives H K G X E F Y ->
  kernel_partial_under G (projective X) E F (projective Y).
Proof.
move => H K G X E F Y der.
have ax := admissible_nonnegative_statement (projective_admissible_statement X).
have ay := admissible_nonnegative_statement (projective_admissible_statement Y).
split; first exact: ax.
split; first exact: ay.
move => g ng gg.
have [ez|ei] := @projective_expect_cases _ _ X g ng.1.
- have sx := (proj1 (@projective_zero_statement _ _ X g ng.1)) ez.
  have [out [ec sy]] := projective_kernel_soundness_statement der ng.1 gg sx.
  exists out; split; first exact: exact_is_partial ec.
  by rewrite ez ((proj2 (@projective_zero_statement _ _ Y out ec.2.2.1)) sy).
- have [gl gr] := marginals_wf_statement ng.1.
  have wd := relational_judgment.kernel_run_wf E gl.
  have we := relational_judgment.kernel_run_wf F gr.
  have [out pc] := partial_exists_statement wd we.
  exists out; split; first exact: pc.
  by rewrite ei leey.
Qed.

Lemma lics26_derivation_adaptation_statement :
  forall P Q c1 c2,
  LICS26.derives P c1 c2 Q -> derives P c1 c2 Q.
Proof.
move => P Q c1 c2 d;
  apply: core_completeness_statement.
exact: (LICS26.core_soundness_statement d).2.2.
Qed.

(* Primitive commands *)
Lemma primary_lics26_assign_left_extended_statement :
  forall t (x : cvar t) e Q,
  admissible Q -> valid_partial (extended_backward (Assign x e) Skip Q) (Assign x e) Skip Q.
Proof.
move => t x e Q h0.
exact: (@assign_left_extended_statement t x e Q h0).2.2.
Qed.

Lemma primary_lics26_assign_right_extended_statement :
  forall t (x : cvar t) e Q,
  admissible Q -> valid_partial (extended_backward Skip (Assign x e) Q) Skip (Assign x e) Q.
Proof.
move => t x e Q h0.
exact: (@assign_right_extended_statement t x e Q h0).2.2.
Qed.

Lemma primary_lics26_random_left_extended_statement :
  forall t (x : cvar t) p Q,
  admissible Q -> valid_partial (extended_backward (Random x p) Skip Q) (Random x p) Skip Q.
Proof.
move => t x p Q h0.
exact: (@random_left_extended_statement t x p Q h0).2.2.
Qed.

Lemma primary_lics26_random_right_extended_statement :
  forall t (x : cvar t) p Q,
  admissible Q -> valid_partial (extended_backward Skip (Random x p) Q) Skip (Random x p) Q.
Proof.
move => t x p Q h0.
exact: (@random_right_extended_statement t x p Q h0).2.2.
Qed.

Lemma primary_lics26_initialize_left_extended_statement :
  forall u (q : wf_qreg u) phi Q,
  admissible Q -> valid_partial (extended_backward (Initialize q phi) Skip Q) (Initialize q phi) Skip Q.
Proof.
move => u q phi Q h0.
exact: (@initialize_left_extended_statement u q phi Q h0).2.2.
Qed.

Lemma primary_lics26_initialize_right_extended_statement :
  forall u (q : wf_qreg u) phi Q,
  admissible Q -> valid_partial (extended_backward Skip (Initialize q phi) Q) Skip (Initialize q phi) Q.
Proof.
move => u q phi Q h0.
exact: (@initialize_right_extended_statement u q phi Q h0).2.2.
Qed.

Lemma primary_lics26_unitary_left_extended_statement :
  forall u (q : wf_qreg u) U Q,
  admissible Q -> valid_partial (extended_backward (Unitary q U) Skip Q) (Unitary q U) Skip Q.
Proof.
move => u q U Q h0.
exact: (@unitary_left_extended_statement u q U Q h0).2.2.
Qed.

Lemma primary_lics26_unitary_right_extended_statement :
  forall u (q : wf_qreg u) U Q,
  admissible Q -> valid_partial (extended_backward Skip (Unitary q U) Q) Skip (Unitary q U) Q.
Proof.
move => u q U Q h0.
exact: (@unitary_right_extended_statement u q U Q h0).2.2.
Qed.

Lemma primary_lics26_measure_left_extended_statement :
  forall t u (x : cvar (QType t)) (q : wf_qreg u) M Q,
  admissible Q -> valid_partial (extended_backward (Measure x q M) Skip Q) (Measure x q M) Skip Q.
Proof.
move => t u x q M Q h0.
exact: (@measure_left_extended_statement t u x q M Q h0).2.2.
Qed.

Lemma primary_lics26_measure_right_extended_statement :
  forall t u (x : cvar (QType t)) (q : wf_qreg u) M Q,
  admissible Q -> valid_partial (extended_backward Skip (Measure x q M) Q) Skip (Measure x q M) Q.
Proof.
move => t u x q M Q h0.
exact: (@measure_right_extended_statement t u x q M Q h0).2.2.
Qed.

Lemma primary_lics26_assignment_substitution_left_statement :
  forall t
  (x : cvar t) e Q, admissible Q ->
  valid_partial (reindex (assign_update_left x e) Q) (Assign x e) Skip Q.
Proof.
move => t x e Q h0.
exact: (@assignment_substitution_left_statement t x e Q h0).2.2.
Qed.

Lemma primary_lics26_assignment_substitution_right_statement :
  forall t
  (x : cvar t) e Q, admissible Q ->
  valid_partial (reindex (assign_update_right x e) Q) Skip (Assign x e) Q.
Proof.
move => t x e Q h0.
exact: (@assignment_substitution_right_statement t x e Q h0).2.2.
Qed.

Lemma nonnegative_scale_statement :
  forall P Q c1 c2 (r : R),
  0 <= r -> valid_partial P c1 c2 Q ->
  valid_partial (scale r P) c1 c2 (scale r Q).
Proof. exact: partial_scale_forward. Qed.

(* Consequence and transport rules *)

(* A finite shift changes the cost of a witness of mass t by r*t. *)
Lemma shift_forward_statement :
  forall P Q c1 c2 (r : R),
  (0 <= r \/ finite_pre_mass_preserved P c1 c2) ->
  valid_partial P c1 c2 Q -> valid_partial (shift r P) c1 c2 (shift r Q).
Proof.
move => P Q c d r condition [ap [aq v]].
split; first exact: (@shift_admissible_statement [the countType of (S * S)%type] Hjoint r P ap).
split; first exact: (@shift_admissible_statement [the countType of (S * S)%type] Hjoint r Q aq).
move => g ng; have [h [ph cost]] := v g ng.
exists h; split; first exact: ph.
rewrite /expect (expect_shift_statement r aq ph.2.2.2.1)
  (expect_shift_statement r ap ng.1) ng.2 mulr1.
case: condition => [r0 | pre].
- have mh : mass h <= 1 := ph.2.2.2.1.2.2.
  have bound : r * mass h <= r by move: (ler_wpM2l r0 mh); rewrite mulr1.
  have ext : ((r * mass h)%:E <= r%:E)%E by rewrite lee_fin.
  exact: leeD cost ext.
- case inf : (expect P g == +oo%E).
  + have einfo : assertion.expect P g = +oo%E := eqP inf.
    by rewrite einfo addye // leey.
  have fin : (expect P g < +oo)%E by rewrite lt_neqAle inf leey.
  have [ml mr] := pre g ng fin.
  have hg : mass h = 1.
    apply/eqP; rewrite eq_le ph.2.2.2.1.2.2 /=.
    have hdef := ph.2.2.2.2.2.2.2.2.
    change (is_true (mass (run c (left g)) + mass (run d (right g)) <= 1 + mass h)) in hdef.
    by move: hdef; rewrite ml mr lerD2l.
  rewrite hg mulr1; exact: leeD cost (lexx _).
Qed.

Theorem signed_transport_validity_from_attainment :
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> state_wf ((@marginal_left I J H K) g) /\ state_wf ((@marginal_right I J H K) g)) store store Hq Hq ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> mass ((@marginal_left I J H K) g) = mass g /\ mass ((@marginal_right I J H K) g) = mass g) store store Hq Hq ->
  (forall c d,
  state_wf d -> state_wf (run c d)) ->
  ((fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  exists g, (@partial_coupling I J H K) 1 d e g /\
    assertion.expect Q g = (@partial_transport I J H K) Q 1 d e) store store Hq Hq) ->
  (forall (P Q : assertion) c1 c2,
  admissible P -> admissible Q ->
  (valid_partial P c1 c2 Q <-> forall d e, normalized d -> normalized e ->
    (partial_transport Q 1 (run c1 d) (run c2 e) <= transport P d e)%E)).
Proof.
move => marginals masses runs_wf attain P Q c1 c2 aP aQ; split.
- move => [_ [_ valid]] d e nd ne.
  apply/ereal_infP => cost [g [[wd [we [wg [left_d right_e]]]] -> ]].
  have mass_g : mass g = 1.
    by rewrite -(masses g wg).1 left_d nd.2.
  have [out [coupled bound]] := valid g (conj wg mass_g).
  rewrite /partial_witness /left /right left_d right_e in coupled.
  apply: (le_trans (y := assertion.expect Q out) _ bound).
  apply: ereal_inf_lbound.
  by exists out.
- move => comparison; split => //; split => //.
  move => g ng.
  have [wl wr] := marginals g ng.1.
  have [ml mr] := masses g ng.1.
  have norm_l : normalized (left g) := conj wl (eq_trans ml ng.2).
  have norm_r : normalized (right g) := conj wr (eq_trans mr ng.2).
  have input_coupling : exact_coupling (left g) (right g) g.
    exact (conj wl (conj wr (conj ng.1 (conj erefl erefl)))).
  have [out [coupled optimal]] := attain Q _ _ aQ
    (runs_wf c1 _ wl) (runs_wf c2 _ wr).
  exists out; split; first exact coupled.
  change (assertion.expect Q out <= assertion.expect P g)%E.
  rewrite optimal; apply: (le_trans (comparison _ _ norm_l norm_r)).
  apply: ereal_inf_lbound.
  by exists g.
Qed.

Lemma partial_transport_validity_statement :
  forall (P Q : assertion) c1 c2,
  admissible P -> admissible Q ->
  (valid_partial P c1 c2 Q <-> forall d e, normalized d -> normalized e ->
    (partial_transport Q 1 (run c1 d) (run c2 e) <= transport P d e)%E).
Proof.
exact: (signed_transport_validity_from_attainment (@marginals_wf_statement S S Hq Hq)
  (@marginals_mass_statement S S Hq Hq) run_preserves_state_statement admissible_partial_attainment_statement).
Qed.

Lemma product_bound_statement :
  forall P Q c1 c2,
  admissible P -> admissible Q ->
  (forall st (v : Hjoint), normalized (point_state st (outp v v)) ->
    (expect Q (joint_run c1 c2 (point_state st (outp v v))) <=
     expect P (point_state st (outp v v)))%E) ->
  valid_partial P c1 c2 Q.
Proof.
move => P Q c1 c2 ap aq point_bounds.
apply: (@consequence_statement (partial_backward c1 c2 Q) P Q Q c1 c2 ap aq _ _ (product_backward_statement c1 c2 aq)).
- have aw := partial_backward_admissible_statement c1 c2 aq.
  move => st.
  apply: (@block_order_normalized Hjoint _ _ (aw.1 st) (ap.1 st)) => v.
  pose g := point_state st (outp v v).
  have denv : outp v v \is den1lf by exact: is_den1lf.
  have ng : normalized g := point_normalized st denv.
  have bounds := point_bounds st (v : (Hjoint : hermitianType)) ng.
  change (is_true (assertion.expect Q (joint_run c1 c2 g) <= assertion.expect P g)%E) in bounds.
  rewrite - (partial_backward_pairing c1 c2 aq ng.1) in bounds.
  have pv : outp v v \is psdlf by exact: is_psdlf.
  by move: bounds; rewrite /g (expect_point_raw st aw pv) (expect_point_raw st ap pv) !block_expect_outp.
- exact: le_refl_statement.
Qed.

Lemma constant_backward_statement :
  forall c1 c2 Q,
  admissible Q ->
  (0 <= chosen_lower_bound Q \/
   finite_pre_mass_preserved (extended_backward c1 c2 Q) c1 c2) ->
  valid_partial (extended_backward c1 c2 Q) c1 c2 Q.
Proof.
move => c1 c2 Q aq condition.
pose m := chosen_lower_bound Q.
pose Q0 := shift (-m) Q.
pose W := positive_backward c1 c2 Q0.
have n0 := shifted_nonnegative aq.
have aW := admissible_nonnegative_statement (positive_backward_unconditionally_nonnegative c1 c2 Q0).
change (valid_partial (shift m W) c1 c2 Q).
split; first exact: (@shift_admissible_statement [the countType of (S * S)%type] Hjoint m W aW).
split; first exact: aq.
move => g ng.
pose h := joint_run c1 c2 g.
have ph : partial_witness c1 c2 g h := @joint_run_partial_witness c1 c2 g ng.
exists h; split; first exact: ph.
case test : (expect (shift m W) g == +oo%E).
  have einf : assertion.expect (shift m W) g = +oo%E := eqP test.
  by change (assertion.expect Q h <= assertion.expect (shift m W) g)%E; rewrite einf leey.
have fi : (expect (shift m W) g < +oo)%E by rewrite lt_neqAle test leey.
have back : shift m Q0 = Q.
  by apply/funext => st; rewrite /Q0 /shift block_shift_add addrN block_shift0.
have lhs := eq_trans (congr1 (fun P => assertion.expect P h) (esym back))
  (expect_shift_statement m (admissible_nonnegative_statement n0) ph.2.2.2.1).
have rhs := expect_shift_statement m aW ng.1.
have pairing : assertion.expect W g = assertion.expect Q0 h := positive_backward_pairing c1 c2 n0 ng.1.
have le_mass : m * mass h <= m * mass g.
  rewrite ng.2.
  case: condition => [m0 | mass_ok].
  - have mh : mass h <= 1 := ph.2.2.2.1.2.2.
    exact (ler_wpM2l m0 mh).
  - have [ml mr] := mass_ok g ng fi.
    have mb := ph.2.2.2.2.2.2.2.2.
    change (is_true (mass (run c1 (left g)) + mass (run c2 (right g)) <= 1 + mass h)) in mb.
    rewrite ml mr lerD2l in mb.
    have e : mass h = 1 by apply/le_anti/andP; exact: conj ph.2.2.2.1.2.2 mb.
    by rewrite e.
have cost : (assertion.expect Q0 h + (m * mass h)%:E <= assertion.expect Q0 h + (m * mass g)%:E)%E.
  apply: leeD (lexx _) _; by rewrite lee_fin.
have rhs' := eq_trans rhs (congr1 (fun q => (q + (m * mass g)%:E)%E) pairing).
change (assertion.expect Q h <= assertion.expect (shift m W) g)%E.
refine (eq_ind_r (fun x => (x <= assertion.expect (shift m W) g)%E) _ lhs).
exact (eq_ind_r (fun x => (assertion.expect Q0 h + (m * mass h)%:E <= x)%E) cost rhs').
Qed.

(* Shifted transport and measurement tests *)

(* Bounded potentials can be re-centered to satisfy the positive-test format.
   The last equation is an identity of costs, independent of the programs. *)
Definition positive_test_coordinates : Prop := forall Q X Y,
  dual_feasible Q X Y -> exists A B n,
    positive_dual Q A B n /\
    positive_split_post A B n = shift n%:R (split X Y).

Lemma drop_finite_shift (x y : \bar R) (r : R) :
  (x + r%:E <= y + r%:E)%E -> (x <= y)%E.
Proof.
by rewrite leeD2rE.
Qed.

(* Use the exact normalized transport problem only on finite-pre-cost inputs.
   On an infinite-pre-cost input the two outputs may have arbitrary masses. *)
Theorem shifted_positive_from_exact_transport :
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> state_wf ((@marginal_left I J H K) g) /\ state_wf ((@marginal_right I J H K) g)) store store Hq Hq ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall (g : (@joint_family I J H K)),
  state_wf g -> mass ((@marginal_left I J H K) g) = mass g /\ mass ((@marginal_right I J H K) g) = mass g) store store Hq Hq ->
  (forall c d,
  state_wf d -> state_wf (run c d)) ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall d e,
  state_wf d -> state_wf e -> exists g, (@partial_coupling I J H K) 1 d e g) store store Hq Hq ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall d e g,
  normalized d -> normalized e ->
  ((@partial_coupling I J H K) 1 d e g <-> (@exact_coupling I J H K) d e g)) store store Hq Hq ->
  ((fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> normalized d -> normalized e ->
  (@transport I J H K) Q d e = ereal_sup [set v | exists A B, (@transport_feasible I J H K) Q A B /\
    v = (assertion.expect (assertion.embed A) d + assertion.expect (assertion.embed B) e)%E]) store store Hq Hq) ->
  (fun (I : countType) (J : countType) (H : chsType) (K : chsType) => forall Q d e,
  admissible Q -> state_wf d -> state_wf e -> mass d = mass e ->
  exists g, (@exact_coupling I J H K) d e g /\ assertion.expect Q g = (@transport I J H K) Q d e) store store Hq Hq ->
  (forall A B g,
  unary_bounded A -> unary_bounded B -> state_wf g ->
  expect (split A B) g =
    (unary_expect (unary_embed A) (left g) + unary_expect (unary_embed B) (right g))%E) ->
  (fun (I : countType) (H : chsType) => forall (r : R) (P : assertion.assertion I H) (rho : I -> 'End(H)),
  (@admissible I H) P -> (@state_wf I H) rho ->
  (@assertion.expect I H) ((@shift I H) r P) rho = ((@assertion.expect I H) P rho + (r * (@raw_mass I H) rho)%:E)%E) (store * store)%type Hjoint ->
  (forall X Y, unary_bounded X -> unary_bounded Y -> admissible (split X Y)) ->
  positive_test_coordinates ->
  (forall (P Q : relational_judgment.assertion) c1 c2,
  admissible P -> admissible Q ->
  finite_pre_mass_preserved P c1 c2 ->
  (forall A B n, positive_dual Q A B n ->
    valid_partial (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
  valid_partial P c1 c2 Q).
Proof.
move => marginals masses runs_wf feasible exact_iff dual attain pairing shifted split_adm coords.
move => P Q c1 c2 aP aQ preserve pos_tests.
split => //; split => //; move => g ng.
pose d := run c1 (left g); pose e := run c2 (right g).
have [wl wr] := marginals g ng.1.
have wd : state_wf d := runs_wf c1 _ wl.
have we : state_wf e := runs_wf c2 _ wr.
case Epre : (assertion.expect P g == +oo%E).
- have [h ph] := feasible d e wd we.
  exists h; split; first exact ph.
  have pinf : expect P g = +oo%E := eqP Epre.
  by change (assertion.expect Q h <= expect P g)%E; rewrite pinf leey.
- have finite : (assertion.expect P g < +oo)%E by rewrite lt_neqAle Epre leey.
  have [md me] := preserve g ng finite.
  have nd : normalized d := conj wd md.
  have ne : normalized e := conj we me.
  have [opt [eo minimum]] := attain Q d e aQ wd we (eq_trans md (esym me)).
  exists opt; split; first exact: (proj2 (exact_iff d e opt nd ne) eo).
  change (assertion.expect Q opt <= assertion.expect P g)%E.
  rewrite minimum (dual Q d e aQ nd ne).
  apply/ereal_supP => value [X [Y [fXY -> ]]].
  have [A [B [n [f eqpost]]]] := coords Q X Y fXY.
  have [_ [_ valid]] := pos_tests A B n f.
  have [h [partial pay]] := valid g ng.
  have eh := proj1 (exact_iff d e h nd ne) partial.
  have wh := eh.2.2.1.
  have ml : left h = d := eh.2.2.2.1.
  have mr : right h = e := eh.2.2.2.2.
  have mh : mass h = 1.
    have mlmass : mass (left h) = mass h := (masses h wh).1.
    by rewrite -mlmass ml md.
  have bX := fXY.1; have bY := fXY.2.1.
  have aS := split_adm X Y bX bY.
  rewrite eqpost in pay.
  rewrite /expect in pay.
  rewrite (shifted _ _ _ aS wh) (shifted _ _ _ aP ng.1) mh ng.2 !mulr1 in pay.
  have hs := drop_finite_shift pay.
  have hp := pairing X Y h bX bY wh.
  change (assertion.expect (split X Y) h =
    (unary_expect (unary_embed X) (left h) + unary_expect (unary_embed Y) (right h))%E) in hp.
  by rewrite hp ml mr in hs.
Qed.

Lemma shifted_positive_duality_statement :
  forall (P Q : assertion) c1 c2,
  admissible P -> admissible Q ->
  finite_pre_mass_preserved P c1 c2 ->
  (forall A B n, positive_dual Q A B n ->
    valid_partial (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
  valid_partial P c1 c2 Q.
Proof.
apply: shifted_positive_from_exact_transport.
- exact: (@marginals_wf_statement S S Hq Hq).
- exact: (@marginals_mass_statement S S Hq Hq).
- exact: run_preserves_state_statement.
- exact: (@partial_exists_statement S S Hq Hq).
- exact: (@partial_exact_normalized_statement S S Hq Hq).
- exact: cq_transport_duality_statement.
- exact: (@transport_attained_statement S S Hq Hq).
- exact: split_pairing_statement.
- exact: (@expect_shift_statement _ _).
- by move => X Y bX bY; apply: admissible_bounded_statement; exact: bounded_split.
- move => Q X Y feasible.
  have [A [B [n [pos same]]]] := positive_dual_representation feasible.
  exists A, B, n; split => //.
  by rewrite positive_split_shift same.
Qed.

Lemma measurement_shifted_tests_ast_statement :
  forall (O : finType)
  (M N : O -> kernel) c1 c2,
  complete_instrument M -> complete_instrument N -> ast c1 -> ast c2 ->
  ((forall d e, normalized d -> normalized e ->
      measurement_agreement M N (run c1 d) (run c2 e)) <->
   forall Y Z n, measurement_test_feasible Y Z n ->
     valid_partial (constant n%:R) c1 c2 (split (measurement_pullback M Y)
         (fun s => n%:R *: (\1 : 'End(Hq)) - measurement_pullback N Z s))).
Proof.
move => O M N c d cm cn ac ad.
have same := @measurement_entailment_encoding_statement O M N c d cm cn ac ad.
split.
- move => h Y Z n f; exact: ((proj1 same) h Y Z n f).2.2.
- move => h; apply: (proj2 same) => Y Z n f.
  split.
  + exact: constant_nonnegative (ler0n R n).
  + split; last exact: h Y Z n f.
    exact: (@test_nonnegative O M N Y Z n cn f).
Qed.

Lemma positive_backward_partial_statement :
  forall c1 c2 Q,
  nonnegative Q -> valid_partial (positive_backward c1 c2 Q) c1 c2 Q.
Proof. exact: positive_backward_partial. Qed.

Lemma coupled_sampling_statement (t : cType) (u : cType) (x : cvar t) (y : cvar u) (p : ndexpr (eval_ctype t)) (q : ndexpr (eval_ctype u)) (O1 : countType) (O2 : countType) (value_left : O1 -> eval_ctype t) (value_right : O2 -> eval_ctype u) :
  forall kappa
    (a b : (store * store)%type -> bool) Q,
  (@sample_pushforward_law t u p q O1 O2 value_left value_right) kappa -> admissible Q ->
  (forall st (vw : O1 * O2), a st -> kappa st.1 st.2 vw != 0 ->
      b ((@sample_update t u x y O1 O2 value_left value_right) vw st)) ->
  valid_partial (guard a ((@sample_pre t u x y O1 O2 value_left value_right) kappa Q))
    (Random x p) (Random y q) (guard b Q).
Proof. exact: coupled_sampling. Qed.
