From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences esum derive convex.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 purification lfpred superop quantum hspace summable qreg qmem.
From quantum.dirac Require Import hstensor.
From quantum.example.relational Require Import cqstate language assertion semantics coupling
  relational_judgment LICS26.

Import hermitian tensor2 superop lfpred numFieldNormedType.Exports cqstate language assertion
  semantics coupling relational_judgment DefaultQMem.Exports Order.TTheory Order.LTheory
  GRing.Theory Num.Def Num.Theory Summable.Exports VDistr.Exports ExtNumTopology
  quantum.HermitianTopology complex.

(**md**************************************************************************)
(* # Nonnegative partial-cost relational program logic                        *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*               valid_partial == the local nonnegative partial-cost          *)
(*                                judgment.                                   *)
(*       positive_dual Q A B n == bounded positive tests with split A (-B)    *)
(*                                below Q.                                    *)
(*         positive_split_post == the shifted split assertion for positive    *)
(*                                dual tests.                                 *)
(*            structural_equiv == declared congruence and sequencing          *)
(*                                identities.                                 *)
(*   translated_source_program == programs in the source primitive, case and  *)
(*                                loop fragment.                              *)
(*             partial_derives == the unconditional syntactic proof system.   *)
(*       partial_derives_under == derivations with an input-coupling side     *)
(*                                condition.                                  *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* partial_calculus_soundness_statement                                       *)
(*                             == every partial_derives judgment is           *)
(*                                semantically valid.                         *)
(* partial_calculus_split_completeness_statement                              *)
(*                             == split completeness for translated AST       *)
(*                                programs and bounded nonnegative unary      *)
(*                                post-observables.                           *)
(* partial_calculus_bounded_completeness_statement                            *)
(*                             == bounded-post completeness for translated    *)
(*                                AST programs.                               *)
(* partial_conditioned_soundness_statement                                    *)
(*                             == soundness of derivations carrying side      *)
(*                                conditions.                                 *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.
Local Notation store := (Countable.clone cmem _).
Local Notation valid_partial := valid_partial_nonnegative (only parsing).
Local Notation S := (Countable.clone cmem _).
Local Definition measurement_event_probability
    (M : unary_observable) (d : unary_state) : R :=
  Re (sum (fun s => \Tr (M s \o d s))).

Definition positive_dual (Q : assertion) (A B : unary_observable) (n : nat) : Prop :=
  unary_bounded A /\ unary_bounded B /\
  (forall s, 0%:VF ⊑ A s /\ 0%:VF ⊑ B s /\ B s ⊑ n%:R *: (\1 : 'End(Hq))) /\
  le (split A (fun s => - B s)) Q.

Definition positive_split_post (A B : unary_observable) (n : nat) : assertion :=
  split A (fun s => n%:R *: (\1 : 'End(Hq)) - B s).

Definition cost_measurement_property {O : finType} (G : side_condition)
    (M N : O -> semantics.kernel) (P : assertion) (Q : O -> assertion) : Prop :=
  forall g, normalized g -> G g -> expect P g <> +oo%E ->
  exists out : O -> joint_state,
    (forall o, exact_coupling
      (apply_kernel (M o) (left g)) (apply_kernel (N o) (right g)) (out o)) /\
    (\sum_o expect (Q o) (out o) <= expect P g)%E.

Definition cost_measurement_transport_property {O : finType} (G : marginal_condition)
    (M N : O -> semantics.kernel) (P : assertion) (Q : O -> assertion) : Prop :=
  forall d e, normalized d -> normalized e -> G d e ->
  transport P d e <> +oo%E ->
  exists out : O -> joint_state,
    (forall o, exact_coupling
      (apply_kernel (M o) d) (apply_kernel (N o) e) (out o)) /\
    (\sum_o expect (Q o) (out o) <= transport P d e)%E.

Definition measurement_pullback {O : finType}
    (M : O -> semantics.kernel) (A : O -> unary_observable) : unary_observable :=
  fun s => \sum_o sum (fun t => ((M o) s t)^*o (A o t)).

Definition measurement_test_feasible {O : finType}
    (Y Z : O -> unary_observable) (n : nat) : Prop :=
  (forall o, unary_bounded (Y o) /\ unary_bounded (Z o)) /\
  (forall o s, 0%:VF ⊑ Y o s /\ 0%:VF ⊑ Z o s /\
    Z o s ⊑ n%:R *: (\1 : 'End(Hq))) /\
  forall o j st,
    split_raw (Y o) (fun s => - Z j s) st ⊑
      (if o == j then 0 else (\1 : 'End(Hjoint))).

Definition source_measurement {O : finType} (M : O -> semantics.kernel) : Prop :=
  exists K : O -> 'End(Hq),
    (\sum_o ((K o)^A \o K o) = \1) /\
    forall o s t x, M o s t x =
      if s == t then K o \o x \o (K o)^A else 0.

Inductive structural_equiv : command -> command -> Prop :=
| SE_refl c : structural_equiv c c
| SE_sym c d : structural_equiv c d -> structural_equiv d c
| SE_trans c d e : structural_equiv c d -> structural_equiv d e -> structural_equiv c e
| SE_skip_left c : structural_equiv (Sequence Skip c) c
| SE_skip_right c : structural_equiv (Sequence c Skip) c
| SE_associate c d e :
    structural_equiv (Sequence (Sequence c d) e) (Sequence c (Sequence d e))
| SE_sequence c c' d d' : structural_equiv c c' -> structural_equiv d d' ->
    structural_equiv (Sequence c d) (Sequence c' d')
| SE_conditional b c c' d d' : structural_equiv c c' -> structural_equiv d d' ->
    structural_equiv (Conditional b c d) (Conditional b c' d')
| SE_while b c c' : structural_equiv c c' ->
    structural_equiv (While b c) (While b c').

Inductive source_primitive : command -> Prop :=
| SP_initialize u (q : wf_qreg u) :
    source_primitive (Initialize q (cst_ (zero_state u)))
| SP_unitary u (q : wf_qreg u) (U : 'FU('Ht u)) :
    source_primitive (Unitary q (cst_ U)).

Inductive translated_source_program : command -> Prop :=
| TSP_skip : translated_source_program Skip
| TSP_abort : translated_source_program Abort
| TSP_primitive c : source_primitive c -> translated_source_program c
| TSP_sequence c d : translated_source_program c -> translated_source_program d ->
    translated_source_program (Sequence c d)
| TSP_case (O : finType) (M : O -> semantics.kernel) (body : O -> command) c :
    source_measurement M -> complete_instrument M -> case_realizes c M body ->
    (forall o, translated_source_program (body o)) -> translated_source_program c
| TSP_loop (M : bool -> semantics.kernel) body loop :
    source_measurement M -> complete_instrument M -> loop_realizes loop M body ->
    translated_source_program body -> translated_source_program loop.

Inductive partial_derives : assertion -> command -> command -> assertion -> Prop :=
| PD_skip P : nonnegative P -> partial_derives P Skip Skip P
| PD_abort_left c Q : nonnegative Q ->
    partial_derives zero Abort c Q
| PD_abort_right c Q : nonnegative Q ->
    partial_derives zero c Abort Q
| PD_primitive_left c Q : source_primitive c -> nonnegative Q ->
    partial_derives (positive_backward c Skip Q) c Skip Q
| PD_primitive_right c Q : source_primitive c -> nonnegative Q ->
    partial_derives (positive_backward Skip c Q) Skip c Q
| PD_sequence P Q T c1 c2 d1 d2 :
    partial_derives P c1 c2 Q -> partial_derives Q d1 d2 T ->
    partial_derives P (Sequence c1 d1) (Sequence c2 d2) T
| PD_rewrite P Q c1 c2 d1 d2 :
    structural_equiv c1 d1 -> structural_equiv c2 d2 ->
    partial_derives P c1 c2 Q -> partial_derives P d1 d2 Q
| PD_consequence P P' Q Q' c1 c2 :
    nonnegative P' -> nonnegative Q' ->
    le P P' -> le Q' Q ->
    partial_derives P c1 c2 Q -> partial_derives P' c1 c2 Q'
| PD_duality P Q c1 c2 :
    nonnegative P -> nonnegative Q ->
    bounded Q -> ast c1 -> ast c2 ->
    (forall A B n, positive_dual Q A B n ->
      partial_derives (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
    partial_derives P c1 c2 Q
| PD_case_left (O : finType) (M : O -> semantics.kernel)
    (body : O -> command) c P Q (A : O -> assertion) :
    source_measurement M -> complete_instrument M -> case_realizes c M body ->
    nonnegative P -> nonnegative Q ->
    (forall o, partial_derives (A o) (body o) Skip Q) ->
    (forall g, normalized g ->
      (\sum_o expect (A o) (lift_left (M o) g) <= expect P g)%E) ->
    partial_derives P c Skip Q
| PD_case_right (O : finType) (M : O -> semantics.kernel)
    (body : O -> command) c P Q (A : O -> assertion) :
    source_measurement M -> complete_instrument M -> case_realizes c M body ->
    nonnegative P -> nonnegative Q ->
    (forall o, partial_derives (A o) Skip (body o) Q) ->
    (forall g, normalized g ->
      (\sum_o expect (A o) (lift_right (M o) g) <= expect P g)%E) ->
    partial_derives P Skip c Q
| PD_loop_left M body loop P I A :
    source_measurement M -> complete_instrument M -> loop_realizes loop M body ->
    nonnegative P -> nonnegative I ->
    partial_derives A body Skip I ->
    (forall g, state_wf g ->
      (expect P (lift_left (M false) g) + expect A (lift_left (M true) g)
         <= expect I g)%E) -> partial_derives I loop Skip P
| PD_loop_right M body loop P I A :
    source_measurement M -> complete_instrument M -> loop_realizes loop M body ->
    nonnegative P -> nonnegative I ->
    partial_derives A Skip body I ->
    (forall g, state_wf g ->
      (expect P (lift_right (M false) g) + expect A (lift_right (M true) g)
         <= expect I g)%E) -> partial_derives I Skip loop P.

Definition partial_sound (D : assertion -> command -> command -> assertion -> Prop) : Prop :=
  forall P c1 c2 Q, D P c1 c2 Q -> valid_partial P c1 c2 Q.

Definition partial_split_complete (D : assertion -> command -> command -> assertion -> Prop) : Prop :=
  forall P A B c1 c2,
  translated_source_program c1 -> translated_source_program c2 -> ast c1 -> ast c2 ->
  unary_bounded A -> unary_bounded B ->
  nonnegative (unary_embed A) -> nonnegative (unary_embed B) ->
  valid_partial P c1 c2 (split A B) -> D P c1 c2 (split A B).

Definition partial_bounded_complete (D : assertion -> command -> command -> assertion -> Prop) : Prop :=
  forall P Q c1 c2,
  translated_source_program c1 -> translated_source_program c2 ->
  ast c1 -> ast c2 -> bounded Q ->
  valid_partial P c1 c2 Q -> D P c1 c2 Q.

(* Lemmas VI.4 and VI.5 concern syntactic derivations. An AST
   hypothesis on a compound command imposes no AST hypothesis on its parts. *)

(* Figure 2 extends the unconditional calculus with a side predicate. The
   sequence rule transfers it through an exact first-stage coupling. *)
Inductive partial_derives_under : side_condition -> assertion -> command ->
    command -> assertion -> Prop :=
| PDU_base G P c d Q :
    partial_derives P c d Q -> partial_derives_under G P c d Q
| PDU_weaken G D P c d Q :
    side_implies D G -> partial_derives_under G P c d Q ->
    partial_derives_under D P c d Q
| PDU_case (O : finType) G (M N : O -> semantics.kernel)
    (b1 b2 : O -> command) c1 c2 P Q A :
    complete_instrument M -> complete_instrument N ->
    case_realizes c1 M b1 -> case_realizes c2 N b2 ->
    nonnegative P -> nonnegative Q -> cost_measurement_property G M N P A ->
    (forall o, partial_derives_under true_side (A o) (b1 o) (b2 o) Q) ->
    partial_derives_under G P c1 c2 Q
| PDU_loop M N b1 b2 l1 l2 I Q A :
    complete_instrument M -> complete_instrument N ->
    loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
    nonnegative I -> nonnegative Q ->
    cost_measurement_property true_side M N I (fun o => if o then A else Q) ->
    partial_derives_under true_side A b1 b2 I ->
    partial_derives_under true_side I l1 l2 Q
| PDU_sequence G D P Q T c1 c2 d1 d2 :
    ast c1 -> ast c2 -> coupling_entails G D c1 c2 ->
    partial_derives_under G P c1 c2 Q -> partial_derives_under D Q d1 d2 T ->
    partial_derives_under G P (Sequence c1 d1) (Sequence c2 d2) T.

Lemma cost_measurement_subnormalized (O : finType)
  (M N : O -> kernel)
  (P : @assertion) (Q : O -> @assertion) :
  nonnegative P -> (forall o, nonnegative (Q o)) ->
  cost_measurement_property true_side M N P Q ->
  forall g, state_wf g -> expect P g <> +oo%E ->
  exists out : O -> @joint_state,
  (forall o, exact_coupling
  (apply_kernel (M o) (left g))
  (apply_kernel (N o) (right g)) (out o)) /\
  (\sum_o expect (Q o) (out o) <= expect P g)%E.
Proof.
move => np nq meas g wg fg;
  have m0 := raw_mass_ge0 wg.
case: (eqVneq (mass g) 0) => [mz|mnz].
- have gz : g = fun => 0 := raw_mass0 wg mz.
  have wz : state_wf (fun _ : (store * store)%type => (0 : 'End(Hjoint))).
    exact: vdistr_state_wf (@bottom [the countType of (store * store)%type] Hjoint).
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
    have e := @expect_state_scale _ _ (mass g) P n m0 (admissible_nonnegative_statement np) nn.1.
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
    apply: ge0_sume_distrr => o _;
    exact: expect_nonnegative_statement (nq o) (ec o).2.2.1.
  rewrite dist in h.
  have es : (\sum_o (mass g)%:E * expect (Q o) (out o) =
    \sum_o expect (Q o) (out' o))%E.
    apply: eq_bigr => o _;
    exact: esym (@expect_state_scale _ _ (mass g) (Q o) (out o) m0 (admissible_nonnegative_statement (nq o)) (ec o).2.2.1).
  rewrite es in h.
  rewrite - (@expect_state_scale _ _ (mass g) P n m0 (admissible_nonnegative_statement np) nn.1) back in h.
  exact: h.
Qed.

(* PartialCoupledCuts *)

Section PartialCoupledCuts.

Let H := Hq.
Variables (M N : bool -> kernel)(b1 b2 : command).
Variables (Inv Q A : @assertion).
Hypotheses (cm : complete_instrument M)(cn : complete_instrument N)
  (ni : nonnegative Inv)(nq : nonnegative Q)
  (meas : cost_measurement_property true_side M N Inv (fun o => if o then A else Q))
  (body : valid_partial_nonnegative A b1 b2 Inv).
Let na := body.1.
Let cl n d := @unaryLoopCuts_cut M b1 n d.
Let cr n d := @unaryLoopCuts_cut N b2 n d.
Lemma coupled_cuts n : forall g, state_wf g -> expect Inv g <> +oo%E ->
  exists out, partial_coupling (raw_mass g)
  (cl n (left g))(cr n (right g)) out /\
  (expect Q out <= expect Inv g)%E.
Proof.
elim: n => [g wg fg|n IH g wg fg].
- exists(fun _ => 0);
    split.
  + exact: partial_zero (raw_mass_ge0 wg).
  + rewrite /expect expect_zero_state;
      exact: expect_nonnegative_statement ni wg.
- have nb (o : bool) : nonnegative (if o then A else Q) by case: o;
    [exact: na | exact: nq].
  have [h[ec cost]] := @cost_measurement_subnormalized bool M N Inv (fun o => if o then A else Q) ni nb meas g wg fg.
  rewrite big_bool in cost.
  have wg0 : state_wf (h false) := (ec false).2.2.1.
  have wg1 : state_wf (h true) := (ec true).2.2.1.
  have zQ : (0 <= expect Q (h false))%E := expect_nonnegative_statement nq wg0.
  have zA : (0 <= expect A (h true))%E := expect_nonnegative_statement na wg1.
  have a_le : (expect A (h true) <= expect Inv g)%E.
    apply: (le_trans _ cost);
    have hh := leeD (lexx (expect A (h true))) zQ;
    by rewrite adde0 in hh.
  have fa : expect A (h true) <> +oo%E.
    move => e;
    apply: fg;
    apply/eqP;
    rewrite - leye_eq;
    by move: a_le;
    rewrite e.
  have [k[pk ck]] := @partial_subnormalized_budget A Inv b1 b2 body (h true) wg1.
  have wk : state_wf k := pk.2.2.2.1.
  have fk : expect Inv k <> +oo%E.
    move => e;
    apply: fa;
    apply/eqP;
    rewrite - leye_eq;
    by move: ck;
    rewrite e.
  have [out[po co]] := IH k wk fk.
  have [wkl wkr] := @marginals_wf_statement S S H H k wk.
  pose d := run b1 (apply_kernel (M true)(left g)).
  pose e := run b2 (apply_kernel (N true)(right g)).
  have pd : partial_coupling (raw_mass (h true)) d e k.
    by rewrite /d /e - (ec true).2.2.2.1 - (ec true).2.2.2.2.
  have wd : state_wf d := pd.2.1.
  have we : state_wf e := pd.2.2.1.
  have ld : state_le (left k)d := pd.2.2.2.2.2.2.1.
  have re : state_le (right k)e := pd.2.2.2.2.2.2.2.1.
  have lc := @cut_mono M b1 n _ _ wkl wd ld.
  have rc := @cut_mono N b2 n _ _ wkr we re.
  have lr := @cut_residual_mass M b1 cm n _ _ wkl wd ld.
  have rr := @cut_residual_mass N b2 cn n _ _ wkr we re.
  have [mk1 mk2] := @marginals_mass_statement S S H H k wk.
  change (raw_mass (left k) = raw_mass k)in mk1.
  change (raw_mass (right k) = raw_mass k)in mk2.
  have residual : (raw_mass (cl n d) - raw_mass (cl n (left k))) +
    (raw_mass (cr n e) - raw_mass (cr n (right k))) <= raw_mass (h true) - raw_mass k.
    have h1 := lerD lr rr;
    rewrite mk1 mk2 in h1.
    apply: (le_trans h1).
    exact: residual_inequality pd.2.2.2.2.2.2.2.2.
  have lmass : raw_mass (cl n d) <= raw_mass (h true) := le_trans (@unaryLoopCuts_cut_mass M b1 cm n d wd)pd.2.2.2.2.1.
  have runbound : raw_mass e <= raw_mass (h true) := pd.2.2.2.2.2.1.
  have rmass : raw_mass (cr n e) <= raw_mass (h true).
    exact: (le_trans (@unaryLoopCuts_cut_mass N b2 cn n e we) runbound).
  have pen := @partial_enlarge_budget S S H H (raw_mass k)(raw_mass (h true))
    (cl n (left k))(cl n d)(cr n (right k))(cr n e) out
    po (@unaryLoopCuts_cut_wf M b1 cm n d wd)(@unaryLoopCuts_cut_wf N b2 cn n e we)
    (raw_mass_ge0 wg1) lmass rmass lc rc residual.
  pose result st := h false st + out st.
  have [wl wr] := @marginals_wf_statement S S H H g wg.
  have eql : (fun s => left (h false)s + cl n d s) = cl n.+1(left g).
    by rewrite /left (ec false).2.2.2.1 /cl /unaryLoopCuts_cut /d /unaryLoopCuts_next /exit.
  have eqr : (fun s => right (h false)s + cr n e s) = cr n.+1(right g).
    by rewrite /right (ec false).2.2.2.2 /cr /unaryLoopCuts_cut /e /unaryLoopCuts_next /exit.
  have wa : state_wf (fun s => left (h false)s + cl n d s).
    rewrite eql;
    exact: (@unaryLoopCuts_cut_wf M b1 cm n.+1 _ wl).
  have wb : state_wf (fun s => right (h false)s + cr n e s).
    rewrite eqr;
    exact: (@unaryLoopCuts_cut_wf N b2 cn n.+1 _ wr).
  have pc0 := exact_partial_mass (ec false).
  rewrite - (ec false).2.2.2.1 - (ec false).2.2.2.2 in pc0.
  have pc := partial_add pc0 pen wa wb.
  have [hm _] := @marginals_mass_statement S S H H (h true) wg1.
  have [hm0 _] := @marginals_mass_statement S S H H (h false) wg0.
  have mass : raw_mass (h false) + raw_mass (h true) = raw_mass g.
    rewrite - hm - hm0 (ec true).2.2.2.1 (ec false).2.2.2.1.
    rewrite - ((@marginals_mass_statement S S H H g wg).1).
    change (raw_mass (apply_kernel (M false)(left g)) + raw_mass (apply_kernel (M true)(left g)) = raw_mass (left g)).
    rewrite - (@instrument_mass M cm (left g)wl).
    by rewrite /exit.

  rewrite mass eql eqr in pc.
  exists result;
    split;
    first exact: pc.
  rewrite /result /expect (expect_add_state_positive nq wg0.1 po.2.2.2.1.1 wg0.2.1 po.2.2.2.1.2.1).
  apply: (le_trans _ cost);
    rewrite addeC.
  exact: leeD (le_trans co ck) (lexx _).
Qed.

End PartialCoupledCuts.

(* PartialBackwardRules *)

Lemma nonnegative_backward_partial_statement :
  forall Q c1 c2,
  nonnegative Q ->
  valid_partial (positive_backward c1 c2 Q) c1 c2 Q.
Proof.
move => Q c1 c2 nq;
  split;
  first exact: positive_backward_unconditionally_nonnegative c1 c2 Q.
split;
  first exact: nq.
exact: positive_backward_partial nq.
Qed.

Lemma bounded_backward_partial_statement :
  forall A c1 c2,
  joint_bounded A -> nonnegative (embed A) ->
  valid_partial (embed (joint_wp c1 c2 A)) c1 c2 (embed A).
Proof.
move => A c1 c2 ba na.
split;
  first exact: (@joint_wp_nonnegative c1 c2 A ba na).
split;
  first exact: na.
split;
  first exact: admissible_nonnegative_statement (@joint_wp_nonnegative c1 c2 A ba na).
split;
  first exact: admissible_nonnegative_statement na.
move => g ng;
  exists (joint_run c1 c2 g);
  split.
- exact: @joint_run_partial_witness c1 c2 g ng.
- by rewrite - (@joint_wp_duality_statement c1 c2 A g ba ng.1).
Qed.

Lemma partial_ast_backward_left_statement :
  forall A c,
  ast c -> joint_bounded A -> nonnegative (embed A) ->
  valid_partial (embed (joint_wp c Skip A)) c Skip (embed A).
Proof.
move => A c ac ba na;
  exact: bounded_backward_partial_statement ba na.
Qed.

Lemma partial_ast_backward_right_statement :
  forall A c,
  ast c -> joint_bounded A -> nonnegative (embed A) ->
  valid_partial (embed (joint_wp Skip c A)) Skip c (embed A).
Proof.
move => A c ac ba na;
  exact: bounded_backward_partial_statement ba na.
Qed.

(* PartialNormalization *)

Lemma partial_normalization_statement :
  forall P Q c1 c2,
  valid_partial P c1 c2 Q -> forall d e g,
  partial_coupling 1 d e g ->
  exists out, partial_coupling 1 (run c1 d) (run c2 e) out /\
    (expect Q out <= expect P g)%E.
Proof.
move => P Q c1 c2 [_ [_ valid]];
  exact: admissible_partial_normalization valid.
Qed.

(* PartialRules *)

Lemma partial_sequence_statement :
  forall P Q T c1 c2 d1 d2,
  valid_partial P c1 c2 Q -> valid_partial Q d1 d2 T ->
  valid_partial P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => P Q T c1 c2 d1 d2 [np [nq [ap [aq v]]]] w.
have [_ [nt _]] := w.
split;
  first exact: np.
split;
  first exact: nt.
split;
  first exact: ap.
split;
  first exact: admissible_nonnegative_statement nt.
move => g ng;
  have [mid [pm cm]] := v g ng.
have [out [po co]] := @partial_normalization_statement Q T d1 d2 w _ _ mid pm.
exists out;
  split;
  last exact: le_trans co cm.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
by rewrite /partial_witness
  (run_sequence c1 d1 wl)
  (run_sequence c2 d2 wr).
Qed.

Lemma partial_transport_validity_statement :
  forall P Q c1 c2,
  nonnegative P -> nonnegative Q ->
  (valid_partial P c1 c2 Q <-> forall d e,
    normalized d -> normalized e ->
    (partial_transport Q 1 (run c1 d) (run c2 e) <=
     transport P d e)%E).
Proof.
move => P Q c1 c2 np nq;
  split.
- move => [_ [_ [_ [_ v]]]] d e nd ne.
  have [g [eg cg]] := @transport_attained_statement _ _ Hq Hq P d e
    (admissible_nonnegative_statement np) nd.1 ne.1 (eq_trans nd.2 (esym ne.2)).
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    have [ml _] := @marginals_mass_statement _ _ Hq Hq g eg.2.2.1.
    by rewrite - ml eg.2.2.2.1 nd.2.
  have [out [po co]] := v g ng.
  rewrite /partial_witness /left /right eg.2.2.2.1 eg.2.2.2.2 in po.
  apply: (le_trans (y := expect Q out)).
    apply: ereal_inf_lbound;
    by exists out.
  by rewrite - cg;
    exact: co.
- move => h;
    split;
    first exact: np.
  split;
    first exact: nq.
  split;
    first exact: admissible_nonnegative_statement np.
  split;
    first exact: admissible_nonnegative_statement nq.
  move => g ng;
    have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
  have [out [po co]] := @partial_transport_attained_statement _ _ Hq Hq
    Q (run c1 (left g)) (run c2 (right g)) (admissible_nonnegative_statement nq)
    (run_preserves_state_statement c1 nl.1) (run_preserves_state_statement c2 nr.1).
  exists out;
    split;
    first exact: po.
  rewrite /expect co;
    apply: (le_trans (h _ _ nl nr)).
  apply: ereal_inf_lbound;
    exists g;
    split;
    last by [].
  exact: (conj nl.1 (conj nr.1 (conj ng.1 (conj (erefl _) (erefl _))))).
Qed.

Lemma partial_abort_left_statement :
  forall c Q,
  nonnegative Q -> valid_partial zero Abort c Q.
Proof.
move => c Q nq;
  split;
  first exact: zero_nonnegative.
split;
  first exact: nq.
split;
  first exact: admissible_nonnegative_statement zero_nonnegative.
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng;
  exists (fun => 0);
  split.
- rewrite /partial_witness program_run_abort.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
  exact: partial_zero_left (run_preserves_state_statement c wr).
- by rewrite /expect expect_zero_state
    (zero_expect ng.1).
Qed.

Lemma partial_abort_right_statement :
  forall c Q,
  nonnegative Q -> valid_partial zero c Abort Q.
Proof.
move => c Q nq;
  split;
  first exact: zero_nonnegative.
split;
  first exact: nq.
split;
  first exact: admissible_nonnegative_statement zero_nonnegative.
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng;
  exists (fun => 0);
  split.
- rewrite /partial_witness program_run_abort.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
  exact: partial_zero_right (run_preserves_state_statement c wl).
- by rewrite /expect expect_zero_state
    (zero_expect ng.1).
Qed.

(* StructuralRulesProofs *)

Lemma partial_skip_statement :
  forall P,
  nonnegative P -> valid_partial P Skip Skip P.
Proof.
move => P np;
  split => //;
  split => //.
split;
  first exact: admissible_nonnegative_statement np.
split;
  first exact: admissible_nonnegative_statement np.
move => g ng;
  exists g;
  split;
  [exact: skip_partial_witness ng | exact: lexx].
Qed.

Lemma partial_consequence_statement :
  forall P P' Q Q' c1 c2,
  nonnegative P' -> nonnegative Q' ->
  le P P' -> le Q' Q ->
  valid_partial P c1 c2 Q -> valid_partial P' c1 c2 Q'.
Proof.
move => P P' Q Q' c1 c2 np' nq' PP' Q'Q [np [nq [ap [aq valid]]]].
split;
  first exact: np'.
split;
  first exact: nq'.
split;
  first exact: admissible_nonnegative_statement np'.
split;
  first exact: admissible_nonnegative_statement nq'.
move => g ng;
  have [out [pw cost]] := valid g ng.
exists out;
  split;
  first exact: pw.
have mpre := @expect_mono_statement _ _ P P' g ap
  (admissible_nonnegative_statement np') ng.1 PP'.
have mpost := @expect_mono_statement _ _ Q' Q out
  (admissible_nonnegative_statement nq') aq pw.2.2.2.1 Q'Q.
exact: (le_trans mpost (le_trans cost mpre)).
Qed.

(* StructuralDenotation *)

Lemma structural_denotation c d : structural_equiv c d ->
  denote c = denote d.
Proof.
move => e;
  elim: e => {c d}.
- by [].
- by move => c d _ -> .
- by move => c d e _ -> _ -> .
- exact: denote_skip_left.
- exact: denote_skip_right.
- exact: denote_sequenceA.
- by move => c c' d d' _ ec _ ed;
    rewrite /= ec ed.
- by move => b c c' d d' _ ec _ ed;
    rewrite /= ec ed.
- by move => b c c' _ ec;
    rewrite /= ec.
Qed.

Lemma structural_run c d : structural_equiv c d ->
  forall rho, @run c rho = run d rho.
Proof.
move => e rho;
  apply/funext => i;
  rewrite /run /run_kernel (structural_denotation e).
by [].
Qed.

Lemma partial_rewrite (P Q : @assertion) c1 c2 d1 d2 :
  structural_equiv c1 d1 -> structural_equiv c2 d2 ->
  valid_partial_nonnegative P c1 c2 Q -> valid_partial_nonnegative P d1 d2 Q.
Proof.
move => e1 e2 [np [nq [ap [aq valid]]]].
split;
  first exact: np.
split;
  first exact: nq.
split;
  first exact: ap.
split;
  first exact: aq.
move => g ng;
  have [out [pw cost]] := valid g ng.
exists out;
  split;
  last exact: cost.
by move: pw;
  rewrite /partial_witness (structural_run e1) (structural_run e2).
Qed.

(* PartialCalculusBridge *)

Lemma partial_soundness_from_rules :
  (forall P Q c1 c2,
  nonnegative P -> nonnegative Q ->
  bounded Q -> ast c1 -> ast c2 ->
  (forall A B n, positive_dual Q A B n ->
     valid_partial (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
  valid_partial P c1 c2 Q) ->
  (forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  complete_instrument M -> case_realizes c M body ->
  nonnegative P -> nonnegative Q ->
  (forall o, valid_partial (A o) (body o) d Q) ->
  (forall g, normalized g ->
    (\sum_o expect (A o) (lift_left (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q) ->
  (forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  complete_instrument M -> case_realizes d M body ->
  nonnegative P -> nonnegative Q ->
  (forall o, valid_partial (A o) c (body o) Q) ->
  (forall g, normalized g ->
    (\sum_o expect (A o) (lift_right (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q) ->
  (forall M body loop P I A,
  complete_instrument M -> loop_realizes loop M body ->
  nonnegative P -> nonnegative I ->
  valid_partial A body Skip I ->
  (forall g, state_wf g ->
    (expect P (lift_left (M false) g) + expect A (lift_left (M true) g)
       <= expect I g)%E) -> valid_partial I loop Skip P) ->
  (forall M body loop P I A,
  complete_instrument M -> loop_realizes loop M body ->
  nonnegative P -> nonnegative I ->
  valid_partial A Skip body I ->
  (forall g, state_wf g ->
    (expect P (lift_right (M false) g) + expect A (lift_right (M true) g)
       <= expect I g)%E) -> valid_partial I Skip loop P) ->
  (partial_sound partial_derives).
Proof.
move => duality caseleft caseright loopleft loopright P c1 c2 Q derivation.
elim: derivation => {P c1 c2 Q}.
- move => P np;
    exact: partial_skip_statement np.
- move => c Q nq;
    exact: partial_abort_left_statement nq.
- move => c Q nq;
    exact: partial_abort_right_statement nq.
- move => c Q primitive nq;
    exact: nonnegative_backward_partial_statement nq.
- move => c Q primitive nq;
    exact: nonnegative_backward_partial_statement nq.
- move => P Q T c1 c2 d1 d2 _ h1 _ h2;
    exact: partial_sequence_statement h1 h2.
- move => P Q c1 c2 d1 d2 e1 e2 _ h;
    exact: partial_rewrite e1 e2 h.
- move => P P' Q Q' c1 c2 np nq pre post _ h;
    exact: partial_consequence_statement np nq pre post h.
- move => P Q c1 c2 np nq bq ac1 ac2 _ tests;
    exact: duality np nq bq ac1 ac2 tests.
- move => O M body c P Q A source cm rc np nq _ branches cost.
  exact: caseleft cm rc np nq branches cost.
- move => O M body c P Q A source cm rc np nq _ branches cost.
  exact: caseright cm rc np nq branches cost.
- move => M body loop P I A source cm rl np ni _ bodyproof inv.
  exact: loopleft cm rl np ni bodyproof inv.
- move => M body loop P I A source cm rl np ni _ bodyproof inv.
  exact: loopright cm rl np ni bodyproof inv.
Qed.

(* ShiftedDualityBridge *)

Lemma shiftedDualityBridge_observable_shift_bounded (I : countType) (H : chsType)
  (X : I -> 'End(H)) (k : R) : bounded (assertion.embed X) ->
  bounded (assertion.embed (fun i => X i + k%:C *: \1)).
Proof.
move => [hx [M [m0 mb]]];
  split.
- move => i;
    split;
    last by [].
  apply: hermlfD;
    first exact: (hx i).1.
  apply/hermlfP;
    rewrite adjfZ adjf1 conj_Creal//.
  by apply/complex_realP;
    exists k.
- exists (M + `|k|);
    split;
    first by rewrite addr_ge0// normr_ge0.
  move => i;
    split.
  + have hh := levD (mb i).1 (@scalar_identity_mono H _ _ (lerNnormlW (lexx `|k|))).
    rewrite rmorphN - scalerDl - opprD - rmorphD in hh.
    exact: hh.
  + have hh := levD (mb i).2 (@scalar_identity_mono H _ _ (ler_norm k)).
    by move: hh;
      rewrite - scalerDl - rmorphD.
Qed.

Lemma split_balanced_shift (X Y : @unary_observable) (k : R) :
  split (fun s => X s + k%:C *: \1) (fun s => - (k%:C *: \1 - Y s)) = split X Y.
Proof.
apply/funext => [[s t]];
  rewrite /split /embed /split_raw /transport_split /assertion.embed /=.
congr block_embed.
rewrite opprB tenfDl tenfBr !tenfZl !tenfZr !tenf11.
by rewrite addrA addrAC addrK.
Qed.

Lemma positive_split_shift (A B : @unary_observable) (n : nat) :
  positive_split_post A B n = shift n%:R (split A (fun s => - B s)).
Proof.
apply/funext => [[s t]];
  rewrite /positive_split_post /split /embed /split_raw /transport_split /assertion.embed
  /shift /block_shift /block_embed /domain /finite_part /=.
congr block_embed.
rewrite tenfBr tenfNr tenfZr tenf11 rmorph_nat.
by rewrite addrA addrAC.
Qed.

Lemma positive_dual_representation Q (X Y : @unary_observable) :
  dual_feasible Q X Y -> exists A B n,
  positive_dual Q A B n /\
  split A (fun s => - B s) = split X Y.
Proof.
move => [bx [byx feasible]].
have [_ [M [m0 mb]]] := bx.
have [_ [N [n0 nb]]] := byx.
pose k := M + N.
pose A := fun s => X s + k%:C *: (\1 : 'End(Hq)).
pose B := fun s => k%:C *: (\1 : 'End(Hq)) - Y s.
have bA := shiftedDualityBridge_observable_shift_bounded k bx.
have bB := affine_observable_bounded k byx.
have [n upper] := real_natural_upper (k + N).
have equality : split A (fun s => - B s) = split X Y := split_balanced_shift X Y k.
exists A, B, n;
  split;
  last exact: equality.
split;
  first exact: bA.
split;
  first exact: bB.
split;
  last by rewrite equality.
move => s;
  split.
- have low : - (k%:C : C) *: (\1 : 'End(Hq)) ⊑ X s.
    apply: (le_trans _ (mb s).1).
    rewrite !scaleNr levN2;
    apply: scalar_identity_mono.
    by rewrite /k lerDl.
  have hh := levD low (lexx (k%:C *: (\1 : 'End(Hq)))).
  by move: hh;
    rewrite scaleNr addNr.
- split.
  + rewrite /B subv_ge0.
    apply: (le_trans (nb s).2);
      apply: scalar_identity_mono.
    by rewrite /k lerDr.
  + have h := levB (lexx (k%:C *: (\1 : 'End(Hq)))) (nb s).1.
    have bound : k%:C *: (\1 : 'End(Hq)) - - (N%:C : C) *: \1 = (k + N)%:C *: \1.
      by rewrite scaleNr opprK - scalerDl - rmorphD.
    rewrite bound in h.
    have hu := @scalar_identity_mono Hq (k + N) (n%:R : R) (ltW upper).
    rewrite rmorph_nat in hu.
    exact: (le_trans h hu).
Qed.

Lemma shifted_duality_from_duality :
  (forall P c1 c2 Q, admissible P -> admissible Q -> ast c1 -> ast c2 ->
    (forall B1 B2, feasible_split Q B1 B2 -> valid P c1 c2 (split B1 B2)) ->
    valid P c1 c2 Q) ->
  (forall P Q c1 c2,
  nonnegative P -> nonnegative Q ->
  bounded Q -> ast c1 -> ast c2 ->
  (forall A B n, positive_dual Q A B n ->
     valid_partial (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
  valid_partial P c1 c2 Q).
Proof.
move => duality P Q c1 c2 np nq bq ac1 ac2 tests.
have ap := admissible_nonnegative_statement np.
have aq := admissible_nonnegative_statement nq.
have valid : valid P c1 c2 Q.
  apply: (duality P c1 c2 Q ap aq ac1 ac2).
  move => X Y feasible.
  have [A [B [n [positive equality]]]] := positive_dual_representation feasible.
  have vp := tests A B n positive.
  have boundedpost := bounded_split feasible.1 feasible.2.1.
  have postshift : valid (shift n%:R P) c1 c2 (shift n%:R (split X Y)).
  split;
  first exact: ac1.
  split;
  first exact: ac2.
      split;
      first exact: (@shift_admissible_statement _ _ n%:R P ap).
  split;
  first exact: (@shift_admissible_statement _ _ n%:R (split X Y) (admissible_bounded_statement boundedpost)).
  move => g ng.
  have [out [pw cost]] := vp.2.2.2.2 g ng.
  have [nl nr] := normalized_marginals ng.
  have ew := proj1 (@partial_exact_normalized_statement _ _ Hq Hq _ _ out
    (@run_normalized c1 _ ac1 nl)
    (@run_normalized c2 _ ac2 nr)) pw.
  exists out;
  split;
  first exact: pw.
  by move: cost;
  rewrite positive_split_shift equality.
  exact: (proj2 (@constant_shift_statement P (split X Y) c1 c2 n%:R) postshift).
split;
  first exact: np.
split;
  first exact: nq.
exact: valid.2.2.
Qed.

(* SemanticCharacterizations *)

Lemma shifted_duality_statement :
  forall P Q c1 c2,
  nonnegative P -> nonnegative Q ->
  bounded Q -> ast c1 -> ast c2 ->
  (forall A B n, positive_dual Q A B n ->
     valid_partial (shift n%:R P) c1 c2 (positive_split_post A B n)) ->
  valid_partial P c1 c2 Q.
Proof.
exact: (@shifted_duality_from_duality (@duality_rule_statement)).
Qed.

(* PartialOneSidedCases *)

Lemma partial_case_left_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  complete_instrument M -> case_realizes c M body ->
  nonnegative P -> nonnegative Q ->
  (forall o, valid_partial (A o) (body o) d Q) ->
  (forall g, normalized g ->
    (\sum_o expect (A o) (lift_left (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q.
Proof.
move => O M body c d P Q A cm rc np nq branches meas.
have [oi _] := complete_instrument_inhabited cm.
split;
  first exact: np.
split;
  first exact: nq.
split;
  first exact: admissible_nonnegative_statement np.
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng;
  case: (eqVneq (expect P g) +oo%E) => [inf|fin].
- exists(joint_run c d g);
    split.
  + exact: (@joint_run_partial_witness c d g ng).
  + by rewrite inf leey.
- pose mid o := lift_left (M o) g.
  have wmid o : state_wf (mid o) := lift_left_wf (M o) ng.1.
  pose post o (h : @joint_state) := partial_coupling (mass (mid o))
    (run (body o) (left (mid o)))
    (run d (right (mid o))) h /\
    (expect Q h <= expect (A o) (mid o))%E.
  pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h|post o h].
  have ho o : post o (out o).
    rewrite /out;
    apply: xgetPex;
    exact: (@partial_subnormalized_budget (A o) Q (body o) d (branches o) (mid o) (wmid o)).
  have wl := @run_preserves_state_statement c _ (marginals_wf_statement ng.1).1.
  have wr := @run_preserves_state_statement d _ (marginals_wf_statement ng.1).2.
  have hl := rc _ (marginals_wf_statement ng.1).1.
  rewrite /sum_unary in hl.
  have hleft : (fun s => \sum_o run (body o) (left (mid o)) s) = run c (left g).
    rewrite hl;
    apply/funext => s;
    apply: eq_bigr => o _;
    by rewrite /mid (@lift_left_marginal (M o) g ng.1).
  have idle : (fun s => \sum_o right (mid o) s) = right g := instrument_left_idle cm ng.1.
  have hright : (fun s => \sum_o run d (right (mid o)) s) = run d (right g).
    rewrite - (run_finite d (fun o => (marginals_wf_statement (wmid o)).2)) idle;
    reflexivity.
  have mass : \sum_o mass (mid o) = 1.
    have mm o := (@marginals_mass_statement store store Hq Hq (mid o) (wmid o)).2.
    have em : (\sum_o raw_mass (mid o)) = \sum_o raw_mass (right (mid o)).
    apply: eq_bigr => o _;
    symmetry;
    exact: mm o.
    rewrite em - (raw_mass_finite (fun o => (marginals_wf_statement (wmid o)).2.2.1)) idle.
    by rewrite (@marginals_mass_statement store store Hq Hq g ng.1).2 ng.2.
  have wl' : state_wf (fun s => \sum_o run (body o) (left (mid o)) s) by rewrite hleft.
  have wr' : state_wf (fun s => \sum_o run d (right (mid o)) s) by rewrite hright.
  have total := finite_partial_coupling (fun o => (ho o).1) wl' wr' mass.
  exists(fun st => \sum_o out o st);
    split.
  + by rewrite /partial_witness - hleft - hright.
  + rewrite /expect (expect_finite_state_sum nq (fun o => (ho o).1.2.2.2.1)).
    apply: (le_trans (y := (\sum_o expect (A o) (mid o))%E));
      last exact: meas g ng.
    apply: lee_sum => o _;
      exact: (ho o).2.
Qed.

Lemma partial_case_right_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d
  (P Q : assertion) (A : O -> assertion),
  complete_instrument M -> case_realizes d M body ->
  nonnegative P -> nonnegative Q ->
  (forall o, valid_partial (A o) c (body o) Q) ->
  (forall g, normalized g ->
    (\sum_o expect (A o) (lift_right (M o) g) <= expect P g)%E) ->
  valid_partial P c d Q.
Proof.
move => O M body c d P Q A cm rc np nq branches meas.
have [oi _] := complete_instrument_inhabited cm.
split;
  first exact: np.
split;
  first exact: nq.
split;
  first exact: admissible_nonnegative_statement np.
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng;
  case: (eqVneq (expect P g) +oo%E) => [inf|fin].
- exists(joint_run c d g);
    split.
  + exact: (@joint_run_partial_witness c d g ng).
  + by rewrite inf leey.
- pose mid o := lift_right (M o) g.
  have wmid o : state_wf (mid o) := lift_right_wf (M o) ng.1.
  pose post o (h : @joint_state) := partial_coupling (mass (mid o))
    (run c (left (mid o)))
    (run (body o) (right (mid o))) h /\
    (expect Q h <= expect (A o) (mid o))%E.
  pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h|post o h].
  have ho o : post o (out o).
    rewrite /out;
    apply: xgetPex;
    exact: (@partial_subnormalized_budget (A o) Q c (body o) (branches o) (mid o) (wmid o)).
  have wl := @run_preserves_state_statement c _ (marginals_wf_statement ng.1).1.
  have wr := @run_preserves_state_statement d _ (marginals_wf_statement ng.1).2.
  have hr := rc _ (marginals_wf_statement ng.1).2.
  rewrite /sum_unary in hr.
  have hright : (fun s => \sum_o run (body o) (right (mid o)) s) = run d (right g).
    rewrite hr;
    apply/funext => s;
    apply: eq_bigr => o _;
    by rewrite /mid (@lift_right_marginal (M o) g ng.1).
  have idle : (fun s => \sum_o left (mid o) s) = left g := instrument_right_idle cm ng.1.
  have hleft : (fun s => \sum_o run c (left (mid o)) s) = run c (left g).
    rewrite - (run_finite c (fun o => (marginals_wf_statement (wmid o)).1)) idle;
    reflexivity.
  have mass : \sum_o mass (mid o) = 1.
    have mm o := (@marginals_mass_statement store store Hq Hq (mid o) (wmid o)).1.
    have em : (\sum_o raw_mass (mid o)) = \sum_o raw_mass (left (mid o)).
    apply: eq_bigr => o _;
    symmetry;
    exact: mm o.
    rewrite em - (raw_mass_finite (fun o => (marginals_wf_statement (wmid o)).1.2.1)) idle.
    by rewrite (@marginals_mass_statement store store Hq Hq g ng.1).1 ng.2.
  have wl' : state_wf (fun s => \sum_o run c (left (mid o)) s) by rewrite hleft.
  have wr' : state_wf (fun s => \sum_o run (body o) (right (mid o)) s) by rewrite hright.
  have total := finite_partial_coupling (fun o => (ho o).1) wl' wr' mass.
  exists(fun st => \sum_o out o st);
    split.
  + by rewrite /partial_witness - hleft - hright.
  + rewrite /expect (expect_finite_state_sum nq (fun o => (ho o).1.2.2.2.1)).
    apply: (le_trans (y := (\sum_o expect (A o) (mid o))%E));
      last exact: meas g ng.
    apply: lee_sum => o _;
      exact: (ho o).2.
Qed.

(* CostSequenceSide *)

Lemma cost_sequence_side_statement :
  forall G D P Q T c1 c2 d1 d2,
  ast c1 -> ast c2 -> cost_under G P c1 c2 Q ->
  cost_under D Q d1 d2 T -> coupling_entails G D c1 c2 ->
  cost_under G P (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => G D P Q T c1 c2 d1 d2 ac1 ac2
  [np [nq v]] [_ [nt w]] entails.
split;
  first exact: np.
split;
  first exact: nt.
move => g ng gg.
have [mid [em cm]] := v g ng gg.
have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
have el := run_normalized ac1 nl;
  have er := run_normalized ac2 nr.
have em' : exact_witness c1 c2 g mid :=
  proj1 (@partial_exact_normalized_statement _ _ Hq Hq _ _ mid el er) em.
have nm := @exact_witness_normalized c1 c2 g mid ac1 ac2 ng em'.
have dm := entails g mid ng.1 gg em'.
have [out [eo co]] := w mid nm dm.
exists out;
  split;
  last exact: le_trans co cm.
have [wl wr] := @marginals_wf_statement _ _ Hq Hq g ng.1.
rewrite /partial_witness
  (run_sequence c1 d1 wl) (run_sequence c2 d2 wr)
  - em'.2.2.2.1 - em'.2.2.2.2.
exact: eo.
Qed.

(* MeasurementProperty *)

Lemma measurement_property_equivalence_statement :
  forall (O : finType) G (M N : O -> semantics.kernel) P Q,
  nonnegative P -> (forall o, nonnegative (Q o)) ->
  (cost_measurement_property (marginal_side G) M N P Q <->
   cost_measurement_transport_property G M N P Q).
Proof.
move => O G M N P Q np nq;
  split.
- move => prop d e nd ne gg finite.
  have [g [eg cg]] := @transport_attained_statement _ _ Hq Hq P d e
    (admissible_nonnegative_statement np) nd.1 ne.1 (eq_trans nd.2 (esym ne.2)).
  have ng : normalized g.
    split;
    first exact: eg.2.2.1.
    have [ml _] := @marginals_mass_statement _ _ Hq Hq g eg.2.2.1.
    by rewrite - ml eg.2.2.2.1 nd.2.
  have side : marginal_side G g.
    by rewrite /marginal_side /left /right eg.2.2.2.1 eg.2.2.2.2.
  have fin : expect P g <> +oo%E by rewrite /expect cg.
  have [out [eo co]] := prop g ng side fin.
  exists out;
    split.
  + move => o;
      have h := eo o.
    by rewrite /left /right eg.2.2.2.1 eg.2.2.2.2 in h.
  + by rewrite - cg.
- move => prop g ng gg finite.
  have [nl nr] := @normalized_marginals _ _ Hq Hq g ng.
  have bound : (transport P (left g) (right g) <= expect P g)%E.
    apply: ereal_inf_lbound;
    exists g;
    split;
    last by [].
    split;
    first exact: nl.1.
    split;
    first exact: nr.1.
    split;
    first exact: ng.1.
    by split.
  have fin : transport P (left g) (right g) <> +oo%E.
    move => eq;
    rewrite eq in bound.
    have eq' : expect P g = +oo%E by apply/eqP;
    rewrite - leye_eq.
    exact: finite eq'.
  have [out [eo co]] := prop _ _ nl nr gg fin.
  exists out;
    split;
    first exact: eo.
  exact: le_trans co bound.
Qed.

(* PartialMeasurementCases *)

Lemma partial_case_coupled_statement :
  forall (O : finType) G
  (M N : O -> semantics.kernel) (b1 b2 : O -> command) c1 c2 P Q A,
  complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  nonnegative P -> nonnegative Q ->
  cost_measurement_property G M N P A ->
  (forall o, valid_partial (A o) (b1 o) (b2 o) Q) -> cost_under G P c1 c2 Q.
Proof.
move => O G M N b1 b2 c1 c2 P Q A cm cn rc1 rc2 np nq meas branches.
split;
  first exact: np.
split;
  first exact: nq.
move => g ng gg;
  case: (eqVneq (expect P g) +oo%E) => [inf|fin].
- exists(joint_run c1 c2 g);
    split.
  + exact: (@joint_run_partial_witness c1 c2 g ng).
  + by rewrite inf leey.
- have finite : expect P g <> +oo%E by move => eq;
    move: fin;
    rewrite eq eqxx.
  have [mid [hm cost]] := meas g ng gg finite.
  pose post o (h : @joint_state) := partial_coupling (mass (mid o))
    (run (b1 o) (left (mid o)))
    (run (b2 o) (right (mid o))) h /\
    (expect Q h <= expect (A o) (mid o))%E.
  pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h|post o h].
  have ho o : post o (out o).
    rewrite /out;
    apply: xgetPex;
    exact: (@partial_subnormalized_budget (A o) Q (b1 o) (b2 o) (branches o) (mid o) (hm o).2.2.1).
  have wl := @run_preserves_state_statement c1 _ (marginals_wf_statement ng.1).1.
  have wr := @run_preserves_state_statement c2 _ (marginals_wf_statement ng.1).2.
  have pc o : partial_coupling (mass (mid o))
    (run (b1 o) (apply_kernel (M o) (left g)))
    (run (b2 o) (apply_kernel (N o) (right g))) (out o).
    have h := (ho o).1.
    by rewrite /left /right (hm o).2.2.2.1 (hm o).2.2.2.2 in h.
  have hl := rc1 _ (marginals_wf_statement ng.1).1.
  have hr := rc2 _ (marginals_wf_statement ng.1).2.
  rewrite /sum_unary in hl hr.
  rewrite hl in wl;
    rewrite hr in wr.
  have mass : \sum_o mass (mid o) = 1.
    have hmarg o := (@marginals_mass_statement _ _ Hq Hq (mid o) (hm o).2.2.1).1.
    have hmass : forall o, mass (mid o) = mass (apply_kernel (M o) (left g)).
      move => o;
      by rewrite - (hmarg o) (hm o).2.2.2.1.
    under eq_bigr do rewrite hmass.
    rewrite - (raw_mass_finite (fun o => (hm o).1.2.1)).
    have h := cm (left g) (marginals_wf_statement ng.1).1.
    change (mass (fun s => \sum_o apply_kernel (M o) (left g) s) = mass (left g)) in h.
    by rewrite h (@marginals_mass_statement _ _ Hq Hq g ng.1).1 ng.2.
  have total := finite_partial_coupling pc wl wr mass.
  exists(fun st => \sum_o out o st);
    split.
  + by rewrite /partial_witness hl hr.
  + rewrite /expect (expect_finite_state_sum nq (fun o => (ho o).1.2.2.2.1)).
    apply: (le_trans (y := (\sum_o expect (A o) (mid o))%E));
      last exact: cost.
    apply: lee_sum => o _;
      exact: (ho o).2.
Qed.

Lemma expect_finite_state (O : finType)(I : countType)(H : chsType)(Q : assertion.assertion I H)(g : O -> I -> 'End(H)) :
  nonnegative Q -> (forall o, state_wf (g o)) ->
  assertion.expect Q (fun i => \sum_o g o i) = (\sum_o assertion.expect Q (g o))%E.
Proof.
move => nq wg.
have pg := finite_positive (fun o => (wg o).1).
have sg := finite_summable (fun o => (wg o).2.1).
rewrite (expect_nonnegative_raw nq pg sg).
under eq_fun do rewrite (@block_expect_positive_finsum O H _ _
  (conj (nq.1 _)(nq.2 _))(fun o => (wg o).1 _)).
have nn i o : (0 <= block_expect (Q i) (g o i))%E := block_expect_nonnegative (nq.2 i) ((wg o).1 i).
rewrite (positive_esum_sum nn).
apply: eq_bigr => o _;
  symmetry;
  exact: expect_nonnegative_sum nq (wg o).
Qed.

Section SkipLifts.

Let H := Hq.
Lemma strengthen_pre (P P' Q : @assertion)c1 c2 :
  nonnegative P -> nonnegative P' -> nonnegative Q ->
  (forall g, normalized g -> (expect P g <= expect P' g)%E) ->
  partial_derives P c1 c2 Q -> partial_derives P' c1 c2 Q.
Proof.
move => np np' nq test pd;
  apply: (@PD_consequence P P' Q Q c1 c2 np' nq _ _ pd).
- apply: (proj2 (@expect_separates_statement _ _ P P' (admissible_nonnegative_statement np)(admissible_nonnegative_statement np'))) => g wg mg.
  exact: test g (conj wg mg).
- move => i;
    split;
    [exact: projf_idem|exact: lexx].
Qed.

Lemma skip_left g : lift_left (@skip_sem S H)g = g.
Proof.
apply/funext => [[u v]];
  rewrite /lift_left.
under eq_sum do rewrite skip_semE.
rewrite (fin_supp_sum (S := [fset u]%fset)).
- move => s;
    rewrite in_fset1 => ns;
    by rewrite eq_sym (negbTE ns) ten0so soE.
- by rewrite psum1 eqxx tenso11 soE.
Qed.

Lemma skip_right g : lift_right (@skip_sem S H)g = g.
Proof.
apply/funext => [[u v]];
  rewrite /lift_right.
under eq_sum do rewrite skip_semE.
rewrite (fin_supp_sum (S := [fset v]%fset)).
- move => s;
    rewrite in_fset1 => ns;
    by rewrite eq_sym (negbTE ns) tenso0 soE.
- by rewrite psum1 eqxx tenso11 soE.
Qed.

End SkipLifts.

Local Lemma positive_left_pairing c Q g :
  nonnegative Q -> state_wf g ->
  expect (positive_backward (c) Skip Q) g = expect Q (lift_left (denote c) g).
Proof.
move => nq wg.
by rewrite /expect (positive_backward_pairing c Skip nq wg) (joint_run_left c wg).
Qed.

Lemma positive_left_derivation c : translated_source_program c ->
  forall Q, nonnegative Q -> partial_derives (positive_backward (c) Skip Q) (c) Skip Q.
Proof.
move => tc; elim: tc => {c} [| |c sp|c d tc ic td id|O M bs c sm cm rc tb ib|M b l sm cm rl tb ib] Q nq.
- apply: (@strengthen_pre Q _ Q Skip Skip nq (positive_backward_unconditionally_nonnegative Skip Skip Q) nq).
  + move => g ng; by rewrite (positive_left_pairing Skip nq ng.1) skip_kernel skip_left lexx.
  + exact: PD_skip.
- apply: (@strengthen_pre zero _ Q (Abort) Skip zero_nonnegative (positive_backward_unconditionally_nonnegative (Abort) Skip Q) nq).
  + move => g ng; rewrite /expect (zero_expect ng.1).
    exact: expect_nonnegative_statement (positive_backward_unconditionally_nonnegative (Abort) Skip Q) ng.1.
  + exact: PD_abort_left.
- exact: PD_primitive_left sp nq.
- pose R0 := positive_backward (d) Skip Q.
  have nr := positive_backward_unconditionally_nonnegative (d) Skip Q.
  have seq := @PD_sequence _ _ _ (c) Skip (d) Skip (ic R0 nr) (id Q nq).
  have rew : partial_derives (positive_backward (c) Skip R0) (Sequence c d) Skip Q.
    exact: (@PD_rewrite _ _ (Sequence c d) (Sequence Skip Skip) (Sequence c d) Skip
      (SE_refl _) (SE_skip_left _) seq).
  apply: (@strengthen_pre _ _ Q (Sequence c d) Skip
    (positive_backward_unconditionally_nonnegative (c) Skip R0)
    (positive_backward_unconditionally_nonnegative (Sequence c d) Skip Q) nq _ rew).
  move => g ng.
  by rewrite (positive_left_pairing c nr ng.1) /R0
    (positive_left_pairing d nq (lift_left_wf _ ng.1))
    (positive_left_pairing (Sequence c d) nq ng.1) (model_sequence c d) (lift_left_sequence _ _ ng.1) lexx.
- apply: (@PD_case_left O M bs c (positive_backward (c) Skip Q) Q
    (fun o => positive_backward (bs o) Skip Q)
    sm cm rc (positive_backward_unconditionally_nonnegative (c) Skip Q) nq).
  + exact: (fun o => ib o Q nq).
  + move => g ng.
    rewrite (positive_left_pairing c nq ng.1) (case_left ng.1 rc) /expect
      (expect_finite_state nq (fun o => lift_left_wf (denote (bs o)) (lift_left_wf (M o) ng.1))).
    apply: lee_sum => o _.
    have pairing := positive_left_pairing (bs o) nq (lift_left_wf (M o) ng.1).
    by rewrite /expect in pairing; rewrite pairing.
- pose R0 := positive_backward (l) Skip Q.
  have nr := positive_backward_unconditionally_nonnegative (l) Skip Q.
  apply: (@PD_loop_left M b l Q R0 (positive_backward (b) Skip R0)
    sm cm rl nq nr (ib R0 nr)).
  move => g wg.
  have wt := lift_left_wf (M true) wg.
  have wf := lift_left_wf (M false) wg.
  have wb := lift_left_wf (denote b) wt.
  have wl := lift_left_wf (denote l) wb.
  by rewrite (positive_left_pairing b nr wt) /R0
    (positive_left_pairing l nq wb) (positive_left_pairing l nq wg)
    (loop_left wg cm rl) /expect (expect_add_state_positive nq wf.1 wl.1 wf.2.1 wl.2.1) lexx.
Qed.

Lemma partial_wp_left_derivability_statement :
  forall c Q,
  translated_source_program c -> ast c -> nonnegative Q ->
  partial_derives (positive_backward c Skip Q) c Skip Q.
Proof. by move => c Q tc _ nq; exact (@positive_left_derivation c tc Q nq). Qed.

Local Lemma positive_right_pairing c Q g :
  nonnegative Q -> state_wf g ->
  expect (positive_backward Skip (c) Q) g = expect Q (lift_right (denote c) g).
Proof.
move => nq wg.
by rewrite /expect (positive_backward_pairing Skip c nq wg) (joint_run_right c wg).
Qed.

Lemma positive_right_derivation c : translated_source_program c ->
  forall Q, nonnegative Q -> partial_derives (positive_backward Skip (c) Q) Skip (c) Q.
Proof.
move => tc; elim: tc => {c} [| |c sp|c d tc ic td id|O M bs c sm cm rc tb ib|M b l sm cm rl tb ib] Q nq.
- apply: (@strengthen_pre Q _ Q Skip Skip nq (positive_backward_unconditionally_nonnegative Skip Skip Q) nq).
  + move => g ng; by rewrite (positive_right_pairing Skip nq ng.1) skip_kernel skip_right lexx.
  + exact: PD_skip.
- apply: (@strengthen_pre zero _ Q Skip (Abort) zero_nonnegative (positive_backward_unconditionally_nonnegative Skip (Abort) Q) nq).
  + move => g ng; rewrite /expect (zero_expect ng.1).
    exact: expect_nonnegative_statement (positive_backward_unconditionally_nonnegative Skip (Abort) Q) ng.1.
  + exact: PD_abort_right.
- exact: PD_primitive_right sp nq.
- pose R0 := positive_backward Skip (d) Q.
  have nr := positive_backward_unconditionally_nonnegative Skip (d) Q.
  have seq := @PD_sequence _ _ _ Skip (c) Skip (d) (ic R0 nr) (id Q nq).
  have rew : partial_derives (positive_backward Skip (c) R0) Skip (Sequence c d) Q.
    exact: (@PD_rewrite _ _ (Sequence Skip Skip) (Sequence c d) Skip (Sequence c d)
      (SE_skip_left _) (SE_refl _) seq).
  apply: (@strengthen_pre _ _ Q Skip (Sequence c d)
    (positive_backward_unconditionally_nonnegative Skip (c) R0)
    (positive_backward_unconditionally_nonnegative Skip (Sequence c d) Q) nq _ rew).
  move => g ng.
  by rewrite (positive_right_pairing c nr ng.1) /R0
    (positive_right_pairing d nq (lift_right_wf _ ng.1))
    (positive_right_pairing (Sequence c d) nq ng.1) (model_sequence c d) (lift_right_sequence _ _ ng.1) lexx.
- apply: (@PD_case_right O M bs c (positive_backward Skip (c) Q) Q
    (fun o => positive_backward Skip (bs o) Q)
    sm cm rc (positive_backward_unconditionally_nonnegative Skip (c) Q) nq).
  + exact: (fun o => ib o Q nq).
  + move => g ng.
    rewrite (positive_right_pairing c nq ng.1) (case_right ng.1 rc) /expect
      (expect_finite_state nq (fun o => lift_right_wf (denote (bs o)) (lift_right_wf (M o) ng.1))).
    apply: lee_sum => o _.
    have pairing := positive_right_pairing (bs o) nq (lift_right_wf (M o) ng.1).
    by rewrite /expect in pairing; rewrite pairing.
- pose R0 := positive_backward Skip (l) Q.
  have nr := positive_backward_unconditionally_nonnegative Skip (l) Q.
  apply: (@PD_loop_right M b l Q R0 (positive_backward Skip (b) R0)
    sm cm rl nq nr (ib R0 nr)).
  move => g wg.
  have wt := lift_right_wf (M true) wg.
  have wf := lift_right_wf (M false) wg.
  have wb := lift_right_wf (denote b) wt.
  have wl := lift_right_wf (denote l) wb.
  by rewrite (positive_right_pairing b nr wt) /R0
    (positive_right_pairing l nq wb) (positive_right_pairing l nq wg)
    (loop_right wg cm rl) /expect (expect_add_state_positive nq wf.1 wl.1 wf.2.1 wl.2.1) lexx.
Qed.

Lemma partial_wp_right_derivability_statement :
  forall c Q,
  translated_source_program c -> ast c -> nonnegative Q ->
  partial_derives (positive_backward Skip c Q) Skip c Q.
Proof. by move => c Q tc _ nq; exact (@positive_right_derivation c tc Q nq). Qed.

Local Lemma product_serial (c d : command) (g : joint_state) :
  state_wf g -> joint_run c d g = lift_right (denote d) (lift_left (denote c) g).
Proof.
move => wg.
pose L := product_kernel (denote c) (@skip_sem S Hq).
pose K := product_kernel (@skip_sem S Hq) (denote d).
have eq : joint_kernel c d = slet L K.
  apply/semtypeP => [[s t]]; apply/vdistrP => [[u v]].
  change (tenso Hjoint Hjoint (denote c s u) (denote d t v) =
    sum (fun ij : (S * S)%type => K ij (u, v) :o L (s, t) ij)).
  rewrite (fin_supp_sum (S := [fset (u, t)]%fset)).
  - move => [i j]; rewrite in_fset1 xpair_eqE /L /K !product_kernelE !skip_semE /= (eq_sym u i).
    case: (i == u); case: (j == t) => // _.
    + by rewrite tenso0 comp_so0r.
    + by rewrite ten0so comp_so0l.
    + by rewrite ten0so comp_so0l.
  - rewrite psum1 /L /K !product_kernelE !skip_semE /= !eqxx.
    by rewrite tenso_comp comp_so1l comp_so1r.
rewrite (joint_runE c d wg) eq apply_sequence.
rewrite (lift_right_apply _ (lift_left_wf (denote c) wg)).
have el : apply L (state_of_wf wg) = state_of_wf (lift_left_wf (denote c) wg).
  apply/vdistrP => st.
  exact: (esym (congr1 (fun h : joint_state => h st) (lift_left_apply (denote c) wg))).
by rewrite el.
Qed.

Lemma partial_wp_derivability_statement :
  forall c d Q,
  translated_source_program c -> translated_source_program d ->
  ast c -> ast d -> nonnegative Q ->
  partial_derives (positive_backward c d Q) c d Q.
Proof.
move => c d Q tc td _ _ nq.
pose R0 := positive_backward Skip d Q.
have nr := positive_backward_unconditionally_nonnegative Skip d Q.
have nc := positive_backward_unconditionally_nonnegative c Skip R0.
have nt := positive_backward_unconditionally_nonnegative c d Q.
have dl := @positive_left_derivation c tc R0 nr.
have dr := @positive_right_derivation d td Q nq.
have seq := @PD_sequence _ _ _ c Skip Skip d dl dr.
have final : partial_derives (positive_backward c Skip R0) c d Q.
  exact: (@PD_rewrite _ _ (Sequence c Skip) (Sequence Skip d) c d
    (SE_skip_right c) (SE_skip_left d) seq).
apply: (@strengthen_pre _ _ Q c d nc nt nq _ final).
move => g ng.
by rewrite (positive_left_pairing c nr ng.1) /R0
  (positive_right_pairing d nq (lift_left_wf _ ng.1))
  /expect (positive_backward_pairing c d nq ng.1) (product_serial c d ng.1) lexx.
Qed.

(* PrivacyApplications *)

Lemma split_event_expect (A B : @unary_observable) g :
  unary_bounded A -> unary_bounded B -> state_wf g ->
  expect (split A B) g =
  (measurement_event_probability A (left g) +
  measurement_event_probability B (right g))%:E.
Proof.
move => ba bb wg;
  have[wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
rewrite (@split_pairing_statement A B g ba bb wg)
  /unary_expect /expect /unary_embed /left /right.
by rewrite (bounded_expect_statement ba wl) (bounded_expect_statement bb wr) - EFinD.
Qed.

Lemma constant_expect (r : R) (g : @joint_state) : normalized g ->
  expect (constant r) g = r%:E.
Proof.
move => ng;
  rewrite /expect (bounded_expect_statement (constant_observable_bounded _ _ r) ng.1).
change ((coupling.reward (fun _ => r%:C *: (\1 : 'End(Hjoint))) g)%:E = r%:E).
by rewrite (reward_constant r ng.1.2.1) ng.2 mulr1.
Qed.

(* MeasurementFoundation *)

Lemma finite_observable_bounded (O : finType)(I : countType)(H : chsType)
  (A : O -> I -> 'End(H)) :
  (forall o, bounded (assertion.embed(A o))) ->
  bounded (assertion.embed(fun i => \sum_o A o i)).
Proof.
move => ba.
pose MM := fun ix : O => proj1_sig (cid (bounded_positive_bound (ba ix))).
have bounds (o : O) : 0 < MM o /\ forall i, - (MM o)%:C *: (\1 : 'End(H)) ⊑ A o i /\
  A o i ⊑ (MM o)%:C *: (\1 : 'End(H)) := proj2_sig (cid (bounded_positive_bound (ba o))).
split.
- move => i;
    split;
    last by[].
  apply: hermlf_sum => o _;
    exact: ((ba o).1 i).1.
- exists (\sum_o MM o);
    split.
  + apply: sumr_ge0 => o _;
      exact: ltW (bounds o).1.
  + move => i;
      rewrite rmorph_sum scaleNr !scaler_suml - sumrN.
    split;
      apply: lev_sum => o _.
    * rewrite - scaleNr;
        exact ((bounds o).2 i).1.
    * exact ((bounds o).2 i).2.
Qed.

Lemma kernel_bounded (I J : countType)(H : chsType)(K : semType I J H H)(A : J -> 'End(H)) :
  bounded (assertion.embed A) ->
  bounded (assertion.embed(fun i => sum (fun j => (K i j)^*o(A j)))).
Proof.
move => ba;
  have[M[mp bd]] := bounded_positive_bound ba.
split.
- move => i;
    split;
    last by[].
  exact: (@bounded_wp_hermitian I J H K A M mp bd i).
- exists(2 * M);
    split;
    first by rewrite mulr_ge0// ?ler0n;
    exact: ltW mp.
  move => i;
    exact: (@bounded_wp_limits I J H K A M mp bd i).
Qed.

Lemma kernel_positive (I J : countType)(H : chsType)(K : semType I J H H)(A : J -> 'End(H)) :
  bounded (assertion.embed A) ->
  (forall j, A j \is psdlf) -> forall i, sum (fun j => (K i j)^*o(A j)) \is psdlf.
Proof.
move => ba pa i;
  have[M[mp bd]] := bounded_positive_bound ba.
rewrite psdlfE;
  apply: raw_positive_sum.
- move => j;
    rewrite psdlfE;
    apply: cp_ge0;
    by rewrite - psdlfE;
    exact: pa.
- exact: (@bounded_wp_row_summable I J H K A M mp bd i).
Qed.

Lemma operator_sum_mono (I : choiceType)(H : chsType)(f g : I -> 'End(H)) :
  summable f -> summable g -> (forall i, f i ⊑ g i) -> sum f ⊑ sum g.
Proof.
move => sf sg bound;
  rewrite /sum;
  apply: lev_lim.
- exact: norm_bounded_cvg sf.
- exact: norm_bounded_cvg sg.
- move => F;
    apply: lev_sum => i _;
    exact: bound.
Qed.

Lemma kernel_bounded_pairing (I J : countType)(H : chsType)(K : semType I J H H)
  (A : J -> 'End(H))(d : I -> 'End(H)) :
  bounded (assertion.embed A) -> state_wf d ->
  Re (sum (fun i => \Tr(sum (fun j => (K i j)^*o(A j)) \o d i))) =
  Re (sum (fun j => \Tr(A j \o apply_kernel K d j))).
Proof.
move => ba wd;
  have[M[mp bd]] := bounded_positive_bound ba.
congr Re;
  exact: (@bounded_kernel_pairing I J H K A (state_of_wf wd)
  M mp (fun j => (ba.1 j).1) bd).
Qed.

Section MeasurementNegation.

Local Notation H := Hq.
Lemma event_negative (A : @unary_observable) d :
  unary_bounded A -> state_wf d ->
  measurement_event_probability (fun s => - A s)d =
  - measurement_event_probability A d.
Proof.
move => ba wd;
  rewrite /measurement_event_probability.
have sf := bounded_trace_summable ba wd.1 wd.2.1.
have ef : (fun s => \Tr(( - A s) \o d s)) = - Summable.build sf.
  by apply/funext => s;
  rewrite summableE comp_lfunNl linearN.
by rewrite ef summable_sumN raddfN.
Qed.

Lemma measurement_pullback_bounded (O : finType)(M : O -> semType S S H H)
  (A : O -> @unary_observable) :
  (forall o, unary_bounded (A o)) ->
  unary_bounded (measurement_pullback M A).
Proof.
move => ba;
  apply: finite_observable_bounded => o;
  exact: kernel_bounded (ba o).
Qed.

Lemma measurement_pullback_positive (O : finType)(M : O -> semType S S H H)
  (A : O -> @unary_observable) :
  (forall o, unary_bounded (A o)) ->
  (forall o s, A o s \is psdlf) -> forall s,
  measurement_pullback M A s \is psdlf.
Proof.
move => ba pa s;
  rewrite /measurement_pullback;
  apply: psdlf_sum => o _;
  exact: (@kernel_positive S S H (M o)(A o)(ba o)(pa o)s).
Qed.

Lemma measurement_pullback_constant (O : finType)(M : O -> semType S S H H)(r : R) :
  complete_instrument M ->
  measurement_pullback M (fun _ _ => r%:C *: (\1 : 'End(H))) =
  (fun _ => r%:C *: (\1 : 'End(H))).
Proof.
move => cm;
  apply/funext => s;
  rewrite /measurement_pullback.
have ee (o : O) : sum (fun t => (M o s t)^*o(r%:C *: (\1 : 'End(H)))) =
  r%:C *: (semantics.wp(M o)semantic_top s : 'End(H)).
  under eq_sum do rewrite linearZ/=.
  exact: raw_sumZ _ (term_summable (M o)semantic_top s).
under eq_bigr do rewrite ee.
by rewrite - scaler_sumr (complete_instrument_wp cm).
Qed.

Lemma measurement_pullback_upper (O : finType)(M : O -> semType S S H H)
  (A : O -> @unary_observable)(r : R) :
  complete_instrument M -> (forall o, unary_bounded (A o)) ->
  (forall o s, A o s ⊑ r%:C *: (\1 : 'End(H))) -> forall s,
  measurement_pullback M A s ⊑ r%:C *: (\1 : 'End(H)).
Proof.
move => cm ba upper s.
have eq := congr1 (fun f => f s)(measurement_pullback_constant r cm).
rewrite - eq /measurement_pullback;
  apply: lev_sum => o _.
have[ma[mp mb]] := bounded_positive_bound (ba o).
apply: operator_sum_mono.
- exact: (@bounded_wp_row_summable S S H (M o)(A o)ma mp mb s).
- have ee : (fun t => (M o s t)^*o(r%:C *: (\1 : 'End(H)))) =
    (fun t => r%:C *: (M o s t)^*o(\1 : 'End(H))).
    by apply/funext => t;
    rewrite linearZ.
  rewrite ee;
    exact: summable_funZ _ (term_summable (M o)semantic_top s).
- move => t;
    apply: cp_preserve_order;
    exact: upper.
Qed.

Lemma diagonal_test_order (Y Z : @unary_observable) d e :
  unary_bounded Y -> unary_bounded Z ->
  state_wf d -> state_wf e -> mass d = mass e ->
  (forall st, split_raw Y (fun s => - Z s)st ⊑ (0 : 'End(Hjoint))) ->
  measurement_event_probability Y d <= measurement_event_probability Z e.
Proof.
move => byy bz wd we masses bound.
pose g := product_coupling d e.
have eg := product_coupling_statement wd we masses.
have nb : unary_bounded (fun s => - Z s).
  have eq0 : (fun s : S => (0 : R)%:C *: (\1 : 'End(H)) - Z s) = (fun s => - Z s).
  by apply/funext => s;
  rewrite rmorph0 scale0r sub0r.
  by rewrite - eq0;
  exact: affine_observable_bounded 0 bz.
have bs := split_bounded byy nb.
have sf := bounded_trace_summable bs eg.2.2.1.1 eg.2.2.1.2.1.
have ord : sum (fun st => \Tr(split_raw Y (fun s => - Z s)st \o g st)) <= 0.
  rewrite - (summable_sum_cst0 (I := [the countType of(S * S)%type])(V := C)).
  apply: summable_sum_le;
  [exact: sf|exact: summable_zero_subproof|].
  move => st;
  have h := lef_psdtr _ _ (bound st)(g st)(eg.2.2.1.1 st).
  by move: h;
  rewrite comp_lfun0l linear0.
have realord : measurement_event_probability Y d -
  measurement_event_probability Z e <= 0.
  have ordR := ord;
  rewrite lecE in ordR;
  move/andP : ordR => [_].
  rewrite (split_trace_pairing byy nb eg.2.2.1)raddfD.
  change ((measurement_event_probability Y (marginal_left g) +
  measurement_event_probability (fun s => - Z s)(marginal_right g) <= 0) ->
  measurement_event_probability Y d - measurement_event_probability Z e <= 0).
  by rewrite (event_negative bz (marginals_wf_statement eg.2.2.1).2)
  eg.2.2.2.1 eg.2.2.2.2.
by move: realord;
  rewrite subr_le0.
Qed.

Lemma measurement_pairing (O : finType)(M : O -> semType S S H H)
  (A : O -> @unary_observable)(d : @unary_state) :
  (forall o, unary_bounded (A o)) -> state_wf d ->
  measurement_event_probability (measurement_pullback M A)d =
  \sum_o measurement_event_probability (A o)(apply_kernel (M o)d).
Proof.
move => ba wd;
  rewrite /measurement_event_probability /measurement_pullback.
under eq_sum do rewrite linear_suml/= linear_sum/=.
rewrite (raw_sum_finite (fun o => bounded_trace_summable (kernel_bounded (M o)(ba o))wd.1 wd.2.1))raddf_sum.
apply: eq_bigr => o _.
exact: (@kernel_bounded_pairing S S H (M o)(A o)d (ba o)wd).
Qed.

End MeasurementNegation.

(* MeasurementEntailment *)

Lemma test_nonnegative (O : finType)(M N : O -> semType S S Hq Hq)Y Z n :
  complete_instrument N -> measurement_test_feasible Y Z n ->
  nonnegative (split (measurement_pullback M Y)
  (fun s => n%:R *: (\1 : 'End(Hq)) - measurement_pullback N Z s)).
Proof.
move => cn[bd[pos tests]];
  apply/(proj2 (embed_positive _)) => st.
apply: psdlfD.
- apply: tenf_psd;
    last exact: is_psdlf.
  apply: measurement_pullback_positive => o;
    first exact: (bd o).1.
  move => s;
    by rewrite psdlfE;
    exact: (pos o s).1.
- apply: tenf_psd;
    first exact: is_psdlf.
  rewrite psdlfE subv_ge0.
  have upper : forall o s, Z o s ⊑ (n%:R : R)%:C *: (\1 : 'End(Hq)).
    move => o s;
    by rewrite rmorph_nat;
    exact: (pos o s).2.2.
  have h := @measurement_pullback_upper O N Z n%:R cn (fun o => (bd o).2) upper st.2.
  by move: h;
    rewrite rmorph_nat.
Qed.

Lemma measurement_post_expect (O : finType)(M N : O -> semType S S Hq Hq)Y Z n
  (g : @joint_state) :
  (forall o, unary_bounded (Y o) /\ unary_bounded (Z o)) ->
  normalized g ->
  expect (split (measurement_pullback M Y)
  (fun s => n%:R *: (\1 : 'End(Hq)) - measurement_pullback N Z s))g =
  ((\sum_o measurement_event_probability (Y o)(apply_kernel (M o)(left g))) +
  n%:R - (\sum_o measurement_event_probability (Z o)(apply_kernel (N o)(right g))))%:E.
Proof.
move => bd ng.
have byy := measurement_pullback_bounded M (fun o => (bd o).1).
have bz := measurement_pullback_bounded N (fun o => (bd o).2).
have[nl nr] := normalized_marginals ng.
have split_eq := split_event_expect byy (affine_observable_bounded n%:R bz)ng.1.
rewrite rmorph_nat in split_eq.
rewrite split_eq.
have aff : measurement_event_probability (fun s => n%:R *: (\1 : 'End(Hq)) -
  measurement_pullback N Z s)(right g) =
  n%:R * mass (right g) -
  measurement_event_probability (measurement_pullback N Z)(right g).
  have h := reward_affine n%:R bz nr.1.1 nr.1.2.1.
  by move: h;
  rewrite rmorph_nat.
rewrite aff nr.2 mulr1 (@measurement_pairing O M Y (left g)(fun o => (bd o).1)nl.1)
  (@measurement_pairing O N Z (right g)(fun o => (bd o).2)nr.1).
by rewrite addrA.
Qed.

Lemma measurement_entailment_encoding_statement :
  forall (O : finType)
  (M N : O -> semantics.kernel) c1 c2,
  complete_instrument M -> complete_instrument N -> ast c1 -> ast c2 ->
  ((forall d e, normalized d -> normalized e ->
      measurement_agreement M N (run c1 d) (run c2 e)) <->
   forall Y Z n, measurement_test_feasible Y Z n ->
     valid_partial (constant n%:R) c1 c2
       (split (measurement_pullback M Y)
         (fun s => n%:R *: (\1 : 'End(Hq)) - measurement_pullback N Z s))).
Proof.
move => O M N c1 c2 cm cn ac1 ac2;
  split.
- move => agree Y Z n tf.
  have[bd[pos tests]] := tf.
  have np : nonnegative (@constant [the countType of(S * S)%type]Hjoint n%:R).
  apply/(proj2 (embed_positive _)) => st;
    apply: psdlfZ;
    last exact: is_psdlf.
  by rewrite lecR ler0n.
  have nq := @test_nonnegative O M N Y Z n cn tf.
  split;
    first exact: np.
  split;
    first exact: nq.
  apply/(proj1 (@ast_exact_partial_statement _ _ c1 c2 np nq ac1 ac2)).
    split;
    first exact: admissible_nonnegative_statement np.
  split;
    first exact: admissible_nonnegative_statement nq.
  move => g ng;
    have[out ew] := normalized_output_witness ac1 ac2 ng.
  have no := exact_witness_normalized ac1 ac2 ng ew.
  exists out;
    split;
    first exact: ew.
  rewrite (@measurement_post_expect O M N Y Z n out bd no)(constant_expect _ ng)lee_fin.
  have[nl nr] := normalized_marginals ng.
  have al := run_normalized ac1 nl;
    have ar := run_normalized ac2 nr.
  have ag := agree _ _ nl nr.
  have order (o : O) : measurement_event_probability (Y o)(apply_kernel (M o)(run c1 (left g))) <=
  measurement_event_probability (Z o)(apply_kernel (N o)(run c2 (right g))).
  apply: diagonal_test_order.
- exact: (bd o).1.
- exact: (bd o).2.
- exact: (@apply_kernel_wf (M o) _ al.1).
- exact: (@apply_kernel_wf (N o) _ ar.1).
- exact: ag.
- move => st;
    have h := tests o o st;
    by move: h;
    rewrite eqxx.
  rewrite /left /right ew.2.2.2.1 ew.2.2.2.2.
  have hh : (\sum_o measurement_event_probability (Y o)(apply_kernel (M o)(run c1 (left g)))) <=
  (\sum_o measurement_event_probability (Z o)(apply_kernel (N o)(run c2 (right g)))).
  apply: ler_sum => o _;
    exact: order.
  have alg : forall x y r : R, (x + r - y <= r) = (x <= y).
  move => x y r;
    have ee : x + r - y - r = x - y by ring.
  by rewrite - [x + r - y <= r]subr_le0 - [x <= y]subr_le0 ee.
  rewrite alg;
    exact: hh.
- move => tests d e nd ne.
  have rd := run_normalized ac1 nd;
    have re := run_normalized ac2 ne.
  have outcome_lower (o : O) : mass (apply_kernel (M o)(run c1 d)) <=
  mass (apply_kernel (N o)(run c2 e)).
  pose T := fun (j : O)(_ : S) => (j == o)%:R *: (\1 : 'End(Hq)).
  have bt j : unary_bounded (T j).
    have h := constant_observable_bounded S Hq ((j == o)%:R : R).
    by move: h;
    rewrite /T rmorph_nat.
  have tf : measurement_test_feasible T T 1.
    split;
    first by move => j;
    split;
    exact: bt.
    split.
  + move => j s;
      rewrite /T;
      case: (j == o);
      rewrite /= ?scale0r ?scale1r.
    * split;
        first exact: lef01.
        split;
        [exact: lef01|exact: lexx].
    * split;
        first exact: lexx.
        split;
        [exact: lexx|exact: lef01].
  + move => j k st;
      rewrite /split_raw /transport_split /T tenfNr tenfZl tenfZr !tenf11 - scaleNr - scalerDl.
      case jk : (j == k).
    * move/eqP : jk => -> ;
        by rewrite subrr scale0r.
    *
      case: (j == o);
        case: (k == o);
        rewrite /= ?scale0r ?scale1r ?addNr ?addr0 ?add0r ?subr0.
        1 : by rewrite subrr scale0r;
        exact: lef01.
        1 : by rewrite scale1r;
        exact: lexx.
        1 : rewrite scaleN1r;
        apply: (le_trans _ (@lef01 Hjoint));
        by rewrite - [leRHS]oppr0 levN2 lef01.
        1 : by rewrite oppr0 scale0r;
        exact: lef01.
      have vp := tests T T 1 tf.
      have vex := proj2 (@ast_exact_partial_statement _ _ c1 c2 vp.1 vp.2.1 ac1 ac2)vp.2.2.
      pose g := product_coupling d e.
      have eg := product_coupling_statement nd.1 ne.1(eq_trans nd.2(esym ne.2)).
      have ng : normalized g.
      split;
        first exact: eg.2.2.1.
      by rewrite - (left_marginal_mass eg.2.2.1.1 eg.2.2.1.2.1)eg.2.2.2.1 nd.2.
      have[out[ew cost]] := vex.2.2 g ng.
      have no := exact_witness_normalized ac1 ac2 ng ew.
      rewrite (@measurement_post_expect O M N T T 1 out (fun j => conj (bt j)(bt j))no)(constant_expect _ ng)lee_fin in cost.
      rewrite /left /right ew.2.2.2.1 ew.2.2.2.2 in cost.
      rewrite /left /right eg.2.2.2.1 eg.2.2.2.2 in cost.
      have select (K : O -> semType S S Hq Hq)(x : @unary_state)(wx : state_wf x) :
      (\sum_j measurement_event_probability (T j)(apply_kernel (K j)x)) =
      mass (apply_kernel (K o)x).
      have eq (j : O) : measurement_event_probability (T j)(apply_kernel (K j)x) =
      (j == o)%:R * mass (apply_kernel (K j)x).
      have h := reward_constant ((j == o)%:R : R) (apply_kernel_wf (K j) wx).2.1.
      by move: h;
        rewrite /T rmorph_nat.
      under eq_bigr do rewrite eq.
      rewrite (bigD1 o)// eqxx mul1r.
      have rest : (\sum_(j | j != o)(j == o)%:R * mass (apply_kernel (K j)x)) = 0.
      apply: big1 => j jo;
        by rewrite (negbTE jo)mul0r.
      rewrite rest.
      change (mass (apply_kernel (K o)x) + (0 : R) = mass (apply_kernel (K o)x)).
      exact: addr0.
      rewrite (select M _ rd.1)(select N _ re.1) in cost.
      have alg : forall x y : R, (x + 1 - y <= 1) = (x <= y).
      move => x y;
        have ee : x + 1 - y - 1 = x - y by ring.
      by rewrite - [x + 1 - y <= 1]subr_le0 - [x <= y]subr_le0 ee.
      by move: cost;
        rewrite alg.
      have sumM : (\sum_o mass (apply_kernel (M o)(run c1 d))) = 1.
      have h := cm _ rd.1;
        rewrite /sum_unary
      (raw_mass_finite (fun o => (apply_kernel_wf (M o) rd.1).2.1))rd.2 in h;
        exact: h.
      have sumN : (\sum_o mass (apply_kernel (N o)(run c2 e))) = 1.
      have h := cn _ re.1;
        rewrite /sum_unary
      (raw_mass_finite (fun o => (apply_kernel_wf (N o) re.1).2.1))re.2 in h;
        exact: h.
      have sz : (\sum_o (mass (apply_kernel (N o)(run c2 e)) -
      mass (apply_kernel (M o)(run c1 d)))) = 0.
      by rewrite sumrB sumM sumN subrr.
      have nn : forall o : O, true -> 0 <= mass (apply_kernel (N o)(run c2 e)) -
      mass (apply_kernel (M o)(run c1 d)).
      move => o _;
        by rewrite subr_ge0;
        exact: outcome_lower.
      move => o;
        have h := psumr_eq0P nn sz (i := o) isT.
      by move/eqP : h;
        rewrite subr_eq0 eq_sym => /eqP.
Qed.

Lemma partial_calculus_split_completeness_statement :
  partial_split_complete partial_derives.
Proof.
move => P A B c d tc td ac ad ba bb na nb [np [_ [_ [_ valid]]]].
pose Q := split A B.
have nq : nonnegative Q := split_nonnegative na nb.
have pre : nonnegative (positive_backward c d Q) :=
  positive_backward_unconditionally_nonnegative c d Q.
apply: (@strengthen_pre _ P Q c d pre np nq _
  (@partial_wp_derivability_statement c d Q tc td ac ad nq)).
move => g ng.
have [h [ph pay]] := valid g ng.
have [nl nr] := normalized_marginals ng.
have wh : exact_witness c d g h := (proj1 (@partial_exact_normalized_statement _ _ Hq Hq _ _ h
  (run_normalized ac nl) (run_normalized ad nr))) ph.
have ew := @joint_witness_sub c d g ac ad ng.1.
have eqpay := @split_witness_pairing A B c d g h ba bb wh ng.1.
have eqrun := @split_witness_pairing A B c d g (joint_run c d g) ba bb ew ng.1.
rewrite /expect (positive_backward_pairing c d nq ng.1).
change (expect Q (joint_run c d g) <= expect P g)%E.
by rewrite /Q eqrun -eqpay.
Qed.

(* PartialBoundedCompleteness *)

Lemma shift_nonnegative (P : @assertion)(r : R) : 0 <= r -> nonnegative P -> nonnegative (shift r P).
Proof.
move => r0 np;
  split;
  first exact: (shift_admissible_statement r (admissible_nonnegative_statement np)).1.
move => i;
  rewrite /block_lower_bound /compressed /shift /block_shift /domain /finite_part /=.
rewrite rmorph0 scale0r comp_lfunDr comp_lfunDl - comp_lfunZr - comp_lfunZl comp_lfun1r projf_idem.
have a : 0%:VF ⊑ compressed(P i) by move: (np.2 i);
  rewrite /block_lower_bound rmorph0 scale0r.
have b : 0%:VF ⊑ r%:C *: (domain (P i) : 'End(Hjoint)).
  rewrite - psdlfE;
  apply: psdlfZ;
  last exact: is_psdlf.
  by rewrite lecR.
have h := levD a b;
  by rewrite add0r in h.
Qed.

Lemma positive_split_nonnegative Q A B n : @positive_dual Q A B n ->
  nonnegative (positive_split_post A B n).
Proof.
move => [ba[bb[pos feasible]]];
  apply: split_nonnegative.
- apply/(proj2 (embed_positive _)) => s;
    by rewrite psdlfE;
    exact: (pos s).1.
- apply/(proj2 (embed_positive _)) => s;
    rewrite psdlfE subv_ge0.
  exact: (pos s).2.2.
Qed.

Lemma positive_test_valid (P Q : @assertion)c1 c2 (A B : @unary_observable)n :
  @ast c1 -> @ast c2 -> bounded Q ->
  @valid_partial_nonnegative P c1 c2 Q -> @positive_dual Q A B n ->
  @valid_partial_nonnegative (shift n%:R P)c1 c2 (positive_split_post A B n).
Proof.
move => ac1 ac2 bq vp pd.
have np := vp.1;
  have nq := vp.2.1.
have np' := shift_nonnegative (ler0n R n)np.
have nq' := positive_split_nonnegative pd.
have ba := pd.1;
  have bb := pd.2.1.
have bc : unary_bounded (fun s => n%:R *: (\1 : 'End(Hq)) - B s).
  have h := affine_observable_bounded n%:R bb.
  by move: h;
  rewrite rmorph_nat.
have bs := bounded_split ba bc.
have aq' : admissible (positive_split_post A B n) := admissible_bounded_statement bs.
have feasible := pd.2.2.2.
have ap := admissible_nonnegative_statement np.
have aq := admissible_nonnegative_statement nq.
have sf : le (positive_split_post A B n)(shift n%:R Q).
  rewrite positive_split_shift => i;
  exact: block_shift_order _ (feasible i).
have vex := proj2 (@ast_exact_partial_statement P Q c1 c2 np nq ac1 ac2)vp.2.2.
split;
  first exact: np'.
split;
  first exact: nq'.
split;
  first exact: admissible_nonnegative_statement np'.
split;
  first exact: admissible_nonnegative_statement nq'.
move => g ng;
  have[out[ew cost]] := vex.2.2 g ng.
have no := exact_witness_normalized ac1 ac2 ng ew.
exists out;
  split.
- have [nl nr] := normalized_marginals ng.
  exact: proj2 (@partial_exact_normalized_statement _ _ Hq Hq _ _ out
    (@run_normalized c1 _ ac1 nl)(@run_normalized c2 _ ac2 nr))ew.
- have mono : (expect (positive_split_post A B n)out <= expect (shift n%:R Q)out)%E.
    exact: (@expect_mono_statement [the countType of((Countable.clone cmem _) * (Countable.clone cmem _))%type] Hjoint (positive_split_post A B n)(shift n%:R Q)out aq' (shift_admissible_statement n%:R aq)no.1 sf).
  apply: (le_trans mono).
  change (expect (shift n%:R Q)out <= expect (shift n%:R P)g)%E.
  rewrite /expect (expect_shift_statement _ aq no.1)(expect_shift_statement _ ap ng.1)no.2 ng.2.
  exact: leeD cost (lexx _).
Qed.

Lemma partial_calculus_bounded_completeness_statement :
  partial_bounded_complete partial_derives.
Proof.
move => P Q c1 c2 tc1 tc2 ac1 ac2 bq vp.
apply: (@PD_duality P Q c1 c2 vp.1 vp.2.1 bq ac1 ac2) => A B n pd.
have v := positive_test_valid ac1 ac2 bq vp pd.
have bc : unary_bounded (fun s => n%:R *: (\1 : 'End(Hq)) - B s).
  have h := affine_observable_bounded n%:R pd.2.1.
  by move: h;
  rewrite rmorph_nat.
apply: (@partial_calculus_split_completeness_statement (shift n%:R P) A (fun s => n%:R *: (\1 : 'End(Hq)) - B s)c1 c2 tc1 tc2 ac1 ac2 pd.1 bc).
- apply/(proj2 (embed_positive _)) => s;
    by rewrite psdlfE;
    exact: (pd.2.2.1 s).1.
- apply/(proj2 (embed_positive _)) => s;
    rewrite psdlfE subv_ge0.
  exact: (pd.2.2.1 s).2.2.
- exact: v.
Qed.

(* PartialOneSidedLoops *)

Lemma partial_loop_left_statement :
  forall M body loop P I A,
  complete_instrument M -> loop_realizes loop M body ->
  nonnegative P -> nonnegative I ->
  valid_partial A body Skip I ->
  (forall g, state_wf g ->
    (expect P (lift_left (M false) g) + expect A (lift_left (M true) g)
       <= expect I g)%E) -> valid_partial I loop Skip P.
Proof.
move => M b loop P Inv A cm rl np ni body meas.
split;
  first exact: ni.
split;
  first exact: np.
split;
  first exact: admissible_nonnegative_statement ni.
split;
  first exact: admissible_nonnegative_statement np.
move => g ng;
  have wg := ng.1.
pose Good := @partialLeftLoopStep_good.
pose exitf := @partialLeftLoopStep_terminated M.
pose step := @partialLeftLoopStep_next M b Inv A.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.
have sg h : Good h -> Good (step h) := @partialLeftLoopStep_next_good M b Inv A body h.
have ew h : Good h -> state_wf (exitf h) := @partialLeftLoopStep_terminated_wf M h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @partialLeftLoopStep_exit_next_mass M b Inv A cm body h.
have gg : Good g := wg.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have ea : left out = run loop (left g).
  have he := @output_linear_series _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@left_summable store store Hq Hq : {linear _ -> _})
    (@left_summable_contraction store store Hq Hq) g gg.
  have ss := @linear_terms_summable _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@left_summable store store Hq Hq : {linear _ -> _})
    (@left_summable_contraction store store Hq Hq) g gg.
  apply/funext => s.
  change (left_summable out s = run loop (left g) s).
  rewrite he (sum_summableE s (summable_cvg (f := Summable.build ss))).
  rewrite (@rl _ (marginals_wf_statement wg).1) /loop_output.
  apply: eq_sum => k.
  change (left (exitf (iter k step g)) s = apply_kernel (M false) (live_state (M true) b k (left g)) s).
  by rewrite (@partialLeftLoopStep_terminated_iter_marginal M b Inv A body k g gg).
have ci n h : Good h -> state_le (right (cuts n h)) (right h).
  elim: n h => [h hh s|n IH h hh s].
- have [zl zr] := @marginals_zero store store Hq Hq.
    change (marginal_right (fun _ : store * store => (0 : 'End(Hjoint))) s ⊑ right h s).
    rewrite zr - psdlfE;
    exact: (marginals_wf_statement hh).2.1.
- have wc := @positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n (step h) (sg h hh).
    have [ml mr] := @marginals_add store store Hq Hq (exitf h) (cuts n (step h)) (ew h hh).2.1 wc.2.1.
    change (marginal_right (fun st => exitf h st + cuts n (step h) st) s ⊑ right h s).
    rewrite mr.
    apply: (le_trans (levD (lexx _) (IH _ (sg h hh) s))).
    exact: @partialLeftLoopStep_idle_partition M b Inv A cm body h hh s.
  have io : state_le (right out) (right g).
  move => s;
    have hc := @output_cvg _ _ Good exitf step gwf sg ew ms g gg.
  have cr : (right_summable (state_of_wf (@positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n g gg)) s) @[n --> \oo] --> right_summable out s.
    apply: summableE_cvg;
    apply: continuous_cvg _ hc;
    exact: right_summable_continuous.
  apply: (closed_cvg _ (@closed_lef Hq (right g s)) _ _ cr).
  apply: nearW => n;
    rewrite right_summableE;
    exact: ci n g gg s.
  have [wl wr] := marginals_wf_statement wg.
  have wactive := @run_preserves_state_statement loop _ wl.
  have coststep h : Good h -> (expect P (exitf h) + expect Inv (step h) <= expect Inv h)%E :=
  @partialLeftLoopStep_cost_step M b P Inv A body meas h.
  have cost := @output_cost _ _ Good exitf step gwf sg ew ms Inv P ni np coststep g gg.
  exists out;
    split;
    last exact: cost.
  rewrite /partial_witness (@run_skip _ wr).
  split;
    first exact: ler01.
  split;
    first exact: wactive.
  split;
    first exact: wr.
  split;
    first exact: wo.
  split;
    first exact: wactive.2.2.
  split;
    first exact: wr.2.2.
  split;
    first by rewrite - ea => s.
  split;
    first exact: io.
  have [ol or] := marginals_mass_statement wo;
    have [il ir] := marginals_mass_statement wg.
  change (raw_mass (run loop (left g)) + raw_mass (right g) <= 1 + raw_mass out).
  rewrite - ea /left ol /right ir ng.2 addrC;
    exact: lexx.
Qed.

Lemma partial_loop_right_statement :
  forall M body loop P I A,
  complete_instrument M -> loop_realizes loop M body ->
  nonnegative P -> nonnegative I ->
  valid_partial A Skip body I ->
  (forall g, state_wf g ->
    (expect P (lift_right (M false) g) + expect A (lift_right (M true) g)
       <= expect I g)%E) -> valid_partial I Skip loop P.
Proof.
move => M b loop P Inv A cm rl np ni body meas.
split;
  first exact: ni.
split;
  first exact: np.
split;
  first exact: admissible_nonnegative_statement ni.
split;
  first exact: admissible_nonnegative_statement np.
move => g ng;
  have wg := ng.1.
pose Good := @partialRightLoopStep_good.
pose exitf := @partialRightLoopStep_terminated M.
pose step := @partialRightLoopStep_next M b Inv A.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.
have sg h : Good h -> Good (step h) := @partialRightLoopStep_next_good M b Inv A body h.
have ew h : Good h -> state_wf (exitf h) := @partialRightLoopStep_terminated_wf M h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @partialRightLoopStep_exit_next_mass M b Inv A cm body h.
have gg : Good g := wg.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have ea : right out = run loop (right g).
  have he := @output_linear_series _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@right_summable store store Hq Hq : {linear _ -> _})
    (@right_summable_contraction store store Hq Hq) g gg.
  have ss := @linear_terms_summable _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@right_summable store store Hq Hq : {linear _ -> _})
    (@right_summable_contraction store store Hq Hq) g gg.
  apply/funext => s.
  change (right_summable out s = run loop (right g) s).
  rewrite he (sum_summableE s (summable_cvg (f := Summable.build ss))).
  rewrite (@rl _ (marginals_wf_statement wg).2) /loop_output.
  apply: eq_sum => k.
  change (right (exitf (iter k step g)) s = apply_kernel (M false) (live_state (M true) b k (right g)) s).
  by rewrite (@partialRightLoopStep_terminated_iter_marginal M b Inv A body k g gg).
have ci n h : Good h -> state_le (left (cuts n h)) (left h).
  elim: n h => [h hh s|n IH h hh s].
- have [zl zr] := @marginals_zero store store Hq Hq.
    change (marginal_left (fun _ : store * store => (0 : 'End(Hjoint))) s ⊑ left h s).
    rewrite zl - psdlfE;
    exact: (marginals_wf_statement hh).1.1.
- have wc := @positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n (step h) (sg h hh).
    have [ml mr] := @marginals_add store store Hq Hq (exitf h) (cuts n (step h)) (ew h hh).2.1 wc.2.1.
    change (marginal_left (fun st => exitf h st + cuts n (step h) st) s ⊑ left h s).
    rewrite ml.
    apply: (le_trans (levD (lexx _) (IH _ (sg h hh) s))).
    exact: @partialRightLoopStep_idle_partition M b Inv A cm body h hh s.
  have io : state_le (left out) (left g).
  move => s;
    have hc := @output_cvg _ _ Good exitf step gwf sg ew ms g gg.
  have cr : (left_summable (state_of_wf (@positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n g gg)) s) @[n --> \oo] --> left_summable out s.
    apply: summableE_cvg;
    apply: continuous_cvg _ hc;
    exact: left_summable_continuous.
  apply: (closed_cvg _ (@closed_lef Hq (left g s)) _ _ cr).
  apply: nearW => n;
    rewrite left_summableE;
    exact: ci n g gg s.
  have [wl wr] := marginals_wf_statement wg.
  have wactive := @run_preserves_state_statement loop _ wr.
  have coststep h : Good h -> (expect P (exitf h) + expect Inv (step h) <= expect Inv h)%E :=
  @partialRightLoopStep_cost_step M b P Inv A body meas h.
  have cost := @output_cost _ _ Good exitf step gwf sg ew ms Inv P ni np coststep g gg.
  exists out;
    split;
    last exact: cost.
  rewrite /partial_witness (@run_skip _ wl).
  split;
    first exact: ler01.
  split;
    first exact: wl.
  split;
    first exact: wactive.
  split;
    first exact: wo.
  split;
    first exact: wl.2.2.
  split;
    first exact: wactive.2.2.
  split;
    first exact: io.
  split;
    first by rewrite - ea => s.
  have [ol or] := marginals_mass_statement wo;
    have [il ir] := marginals_mass_statement wg.
  change (raw_mass (left g) + raw_mass (run loop (right g)) <= 1 + raw_mass out).
  rewrite - ea /right or /left il ng.2;
    exact: lexx.
Qed.

(* PartialCalculus *)

Lemma partial_calculus_soundness_statement :
  partial_sound partial_derives.
Proof.
exact: (@partial_soundness_from_rules
  (@shifted_duality_statement)
  (@partial_case_left_statement)
  (@partial_case_right_statement)
  (@partial_loop_left_statement)
  (@partial_loop_right_statement)).
Qed.

(* PartialCoupledLoop *)

Section PartialCoupledLoop.

Let H := Hq.
Lemma partial_loop_coupled_statement :
  forall M N b1 b2 l1 l2 I Q A,
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  nonnegative I -> nonnegative Q ->
  cost_measurement_property true_side M N I (fun o => if o then A else Q) ->
  valid_partial A b1 b2 I -> valid_partial I l1 l2 Q.
Proof.
move => M N b1 b2 l1 l2 Inv Q A cm cn rl rr ni nq meas body.
split;
  first exact: ni.
split;
  first exact: nq.
split;
  first exact: admissible_nonnegative_statement ni.
split;
  first exact: admissible_nonnegative_statement nq.
move => g ng.
case: (eqVneq (expect Inv g) +oo%E) => [gi|fg].
- pose out := joint_run l1 l2 g.
  have po := @joint_run_partial_witness l1 l2 g ng.
  exists out;
    split;
    first exact: po.
  by rewrite gi leey.
- have fgp : expect Inv g <> +oo%E by exact/eqP.
  have [wl wr] := @marginals_wf_statement S S H H g ng.1.
  pose d := run l1 (left g).
  pose e := run l2 (right g).
  have wd : state_wf d := @run_preserves_state_statement l1 _ wl.
  have we : state_wf e := @run_preserves_state_statement l2 _ wr.
  pose a n := raw_mass (@unaryLoopCuts_cut M b1 n (left g)) + raw_mass (@unaryLoopCuts_cut N b2 n (right g)) - 1.
  pose budget := raw_mass d + raw_mass e - 1.
  have am : nondecreasing_seq a.
    move => n m nm;
    apply: lerB;
    last exact: lexx.
    exact: lerD (@cut_mass_nondecreasing M b1 cm _ wl n m nm) (@cut_mass_nondecreasing N b2 cn _ wr n m nm).
  have ac : a @ \oo --> budget.
    apply: cvgB.
  + apply: cvgD.
    * exact: (@cut_mass_run_cvg M b1 l1 cm rl _ wl).
    * exact: (@cut_mass_run_cvg N b2 l2 cn rr _ wr).
  + exact: cvg_cst.
    have feasible n : exists x : {summable (S * S)%type -> 'End(Hjoint)},
    finite_dominated d e x /\ (assertion.expect Q x <= expect Inv g)%E /\ a n <= raw_mass x.
    have [out[po cost]] := @coupled_cuts M N b1 b2 Inv Q A cm cn ni nq meas body n g ng.1 fgp.
    rewrite ng.2 in po.
    have wo : state_wf out := po.2.2.2.1.
    have ld : state_le (left out)d.
    move => s;
      exact: le_trans (po.2.2.2.2.2.2.1 s)(@cut_run_le M b1 l1 cm rl _ _ wl s).
    have re : state_le (right out)e.
    move => s;
      exact: le_trans (po.2.2.2.2.2.2.2.1 s)(@cut_run_le N b2 l2 cn rr _ _ wr s).
    exists(Summable.build wo.2.1);
      split.
  + exact: marginals_finite_dominated wo ld re.
  + split;
      first exact: cost.
      rewrite /a lerBlDr (addrC (raw_mass out) 1);
      exact: po.2.2.2.2.2.2.2.2.
    have [out[fd[cost mass]]] := @compact_mass_limit
    [the ptopologicalType of {summable (S * S)%type -> 'End(Hjoint)}]
    [set x|finite_dominated d e x] (fun x => assertion.expect Q x) (fun x => raw_mass x) a budget (expect Inv g)
    (@compact_dominated_l1 S S H H d e wd we) (@expectation_sublevel_closed [the countType of(S * S)%type] Hjoint Q (expect Inv g))
    (@raw_mass_continuous [the countType of(S * S)%type] Hjoint) am ac feasible.
    exists out;
      split;
      last exact: cost.
    change (partial_coupling 1 d e out).
    have h : ([set x : {summable (S * S)%type -> 'End(Hjoint)}|partial_coupling 1 d e x])out.
    rewrite (@partial_feasible_set S S H H d e wd we);
      exact: conj fd mass.
    exact: h.
Qed.

End PartialCoupledLoop.

Lemma partial_conditioned_soundness_statement :
  forall G P c d Q,
  partial_derives_under G P c d Q -> cost_under G P c d Q.
Proof.
move => G P c d Q D; elim: D => {G P c d Q}.
- move => G P c d Q dg.
  have [np [nq [_ [_ valid]]]] := @partial_calculus_soundness_statement P c d Q dg.
  split; first exact: np.
  split; first exact: nq.
  by move => g ng _; exact: valid g ng.
- move => G D P c d Q incl _ [np [nq valid]].
  split; first exact: np.
  split; first exact: nq.
  exact: (fun g ng dg => valid g ng (incl g dg)).
- move => O G M N b1 b2 c1 c2 P Q A cm cn rc1 rc2 np nq meas _ steps.
  apply: (@partial_case_coupled_statement O G M N b1 b2 c1 c2 P Q A cm cn rc1 rc2 np nq meas).
  move => o; have [na [nb valid]] := steps o.
  exact: (conj na (conj nb (conj (admissible_nonnegative_statement na)
    (conj (admissible_nonnegative_statement nb) (fun g ng => valid g ng I))))).
- move => M N b1 b2 l1 l2 I0 Q A cm cn rl1 rl2 ni nq meas _ [na [ni' valid]].
  have step : valid_partial_nonnegative A b1 b2 I0 :=
    conj na (conj ni' (conj (admissible_nonnegative_statement na)
      (conj (admissible_nonnegative_statement ni') (fun g ng => valid g ng I)))).
  have [_ [_ [_ [_ loop]]]] := @partial_loop_coupled_statement M N b1 b2 l1 l2 I0 Q A cm cn rl1 rl2 ni nq meas step.
  exact: (conj ni (conj nq (fun g ng _ => loop g ng))).
- move => G D P Q T c1 c2 d1 d2 ac1 ac2 entails _ first _ second.
  exact: (@cost_sequence_side_statement G D P Q T c1 c2 d1 d2 ac1 ac2 first second entails).
Qed.
